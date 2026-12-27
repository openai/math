module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Map.Here

/-!
# Sparse products

For a uniformly bounded below family with only finitely many factors active
in each degree, the product sheaf is computed on stalks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {I : Type} {D : I → Sheaf X}

structure Sparse (D : I → Sheaf X) : Prop where
  bdd : ∃ k, ∀ i, (D i).GE k
  finite (k) : ∃ s : Finset I, ∀ i ∉ s, ∀ x, ((D i).stalk x).Vanishes k

namespace Sparse

theorem of_slope {D : ℕ → Sheaf X} (h : ∃ k, ∀ i, (D i).GE (k+i)) : Sparse D := by
  obtain ⟨k,h⟩ := h
  exact ⟨⟨k, fun i x => (h i x).mono (by omega)⟩,
    fun n => ⟨Finset.range (n-k+1).toNat, fun i hi x =>
      h i x (by rw [Finset.mem_range] at hi; omega)⟩⟩

abbrev Cell (D : I → Sheaf X) (x : X) := DG.prodAll fun i => (D i).stalk x

variable {w v : ∀ x, Cell D x}

structure Ok (x : X) (w : ∀ x, Cell D x) : Prop where
  good (i : I) : (D i).Good x (fun z => w z i)
  support : ∃ s : Finset I, ∀ᶠ z in 𝓝 x, ∀ i ∉ s, w z i = 0

namespace Ok

theorem zero : Ok (D:=D) x 0 :=
  ⟨fun i => (D i).good_zero x,∅,.of_forall fun _ _ _ => rfl⟩

theorem add (h : Ok x w) (k : Ok x v) : Ok x (w+v) := by
  classical
  obtain ⟨s,hs⟩ := h.support
  obtain ⟨t,ht⟩ := k.support
  refine ⟨fun i => (h.good i).add (k.good i),s ∪ t,?_⟩
  filter_upwards [hs,ht] with z a b i hi
  simp only [Finset.mem_union,not_or] at hi
  simp [a i hi.1,b i hi.2]

theorem of (h : Ok x w) (g : ∀ i, (D i).Good x (fun z => v z i))
    (e : ∀ z i, w z i = 0 → v z i = 0) : Ok x v :=
  let ⟨s,t⟩ := h.support
  ⟨g,s,t.mono fun z a i b => e z i (a i b)⟩

theorem congr (h : Ok x w) (e : ∀ᶠ z in 𝓝 x, w z = v z) : Ok x v :=
  let ⟨s,t⟩ := h.support
  ⟨fun i => (h.good i).congr (e.mono fun _ a => DFunLike.congr_fun a i),
    s,(e.and t).mono fun _ a => a.1 ▸ a.2⟩

theorem eventually (h : Ok x w) : ∀ᶠ z in 𝓝 x, Ok z w := by
  obtain ⟨s,t⟩ := h.support
  have ev : ∀ᶠ z in 𝓝 x, ∀ i ∈ s, (D i).Good z (fun z => w z i) :=
    (eventually_all_finset s).mpr fun i _ => (h.good i).eventually
  filter_upwards [ev,eventually_eventually_nhds.mpr t] with z a b
  refine ⟨fun i => ?_,s,b⟩
  by_cases m : i ∈ s
  · exact a i m
  · exact ((D i).good_zero z).congr (b.mono fun _ e => (e i m).symm)

theorem eq_zero (h : Ok x w) (e : w x = 0) : ∀ᶠ z in 𝓝 x, w z = 0 := by
  obtain ⟨s,t⟩ := h.support
  have ev : ∀ᶠ z in 𝓝 x, ∀ i ∈ s, w z i = 0 :=
    (eventually_all_finset s).mpr fun i _ =>
      (h.good i).eq_zero (DFunLike.congr_fun e i)
  filter_upwards [ev,t] with z a b
  exact DG.prodAll.ext fun i => by_cases (a i) (b i)

end Ok

variable (d : Sparse D)

include d in
theorem support (j : DG.Joint (Cell D) w) : ∃ s : Finset I, ∀ i ∉ s, ∀ x, w x i = 0 := by
  classical
  apply j.of_deg
  · intro k w dw
    obtain ⟨s,h⟩ := d.finite k
    exact ⟨s,fun i hi x => h i hi x ((DG.prodAll.deg_iff _).mp (dw x) i)⟩
  · rintro a b ⟨s,h⟩ ⟨t,k⟩
    refine ⟨s ∪ t,fun i hi x => ?_⟩
    simp only [Finset.mem_union,not_or] at hi
    simp [h i hi.1,k i hi.2]

include d in
theorem ok_joint (g : ∀ i, (D i).Good x (fun z => w z i)) (j : DG.Joint (Cell D) w) :
    Ok x w :=
  let ⟨s,t⟩ := d.support j
  ⟨g,s,.of_forall fun z i hi => t i hi z⟩

include d in
theorem realize (a : Cell D x) : ∃ w, Ok x w ∧ w x = a := by
  induction a using DG.induction with
  | deg k a da =>
    choose v g dv e using fun i => (D i).realize_deg ((DG.prodAll.deg_iff _).mp da i)
    let w (z) : Cell D z :=
      DG.prodAll.mk (fun i => v i z) (DG.joint_of_deg k fun i => dv i z)
    exact ⟨w,d.ok_joint g (DG.joint_of_deg k fun z =>
      (DG.prodAll.deg_iff _).mpr (fun i => dv i z)),DG.prodAll.ext e⟩
  | add a b u v =>
    obtain ⟨_,g,rfl⟩ := u
    obtain ⟨_,h,rfl⟩ := v
    exact ⟨_,g.add h,rfl⟩

/-- Product sheaf of a sparse family. -/
@[instance_reducible] def product (d : Sparse D) : Sheaf X where
  stalk := Cell D
  Good := Ok
  good_congr := Ok.congr
  good_eventually := Ok.eventually
  good_zero _ := Ok.zero
  good_add := Ok.add
  good_neg h := h.of (fun i => (h.good i).neg) (fun z i e => by simp [e])
  good_part h n := h.of (fun i => (h.good i).part n) (fun z i e => by simp [e])
  good_d h := h.of (fun i => (h.good i).d) (fun z i e => by simp [e])
  separated := Ok.eq_zero
  realize := d.realize
  bdd :=
    let ⟨k,h⟩ := d.bdd
    ⟨k,fun x => DG.prodAll.ge fun i => h i x⟩

instance : DFunLike (d.product.stalk x) I (fun i => ((D i).stalk x).carrier) :=
  (inferInstance : DFunLike (Cell D x) _ _)

theorem ext {a b : d.product.stalk x} (h : ∀ i, a i = b i) : a = b :=
  DFunLike.ext _ _ h

def eval (i) : d.product.Hom (D i) :=
  ⟨fun _ => DG.prodAll.eval _ i,fun g => Ok.good g i⟩

@[simp] theorem eval_apply (i x a) : (d.eval i).here x a = a i := rfl

theorem good_joint {w : ∀ z, d.product.stalk z}
    (g : ∀ i, (D i).Good x (fun z => w z i)) (j : DG.Joint d.product.stalk w) :
    d.product.Good x w :=
  d.ok_joint g j

theorem good_deg {w : ∀ z, d.product.stalk z} (k)
    (g : ∀ i, (D i).Good x (fun z => w z i))
    (dw : ∀ z, (d.product.stalk z).Deg k (w z)) :
    d.product.Good x w :=
  d.good_joint g (DG.joint_of_deg k dw)

variable {B : Sheaf Y} {f : CMap X Y}

def lift (u : ∀ i, B.Map f (D i) j) : B.Map f d.product j where
  at_ x := DG.prodAll.lift fun i => u i x
  good' {x w} g := by
    obtain ⟨v,j,h,e⟩ := g.joint
    exact (d.good_joint (fun i => (u i).good h)
      ((j.comp f).map fun z => DG.prodAll.lift fun i => u i z)).congr
        (((f.tendsto x).eventually e).mono fun _ => congrArg _)

@[simp] theorem lift_apply (u : ∀ i, B.Map f (D i) j) (x b i) :
    (d.lift u).getHere x b i = u i x b := rfl

section
variable (a b : d.product.stalk x)

@[simp] theorem zero_apply (i) : (0 : d.product.stalk x) i = 0 := rfl
@[simp] theorem add_apply (i) : (a+b) i = a i + b i := rfl
@[simp] theorem neg_apply (i) : (-a) i = -(a i) := rfl
@[simp] theorem sub_apply (i) : (a-b) i = a i - b i := rfl

@[simp] theorem d_apply (i) : (d.product.stalk x).d a i = ((D i).stalk x).d (a i) := rfl
@[simp] theorem part_apply (k i) :
    (d.product.stalk x).part k a i = ((D i).stalk x).part k (a i) := rfl

theorem deg_iff : (d.product.stalk x).Deg j a ↔ ∀ i, ((D i).stalk x).Deg j (a i) :=
  DG.prodAll.deg_iff _

end

theorem glue (r : ∀ i z, (D i).stalk z)
    (g : ∀ i z, (D i).Good z (r i))
    (deg : ∀ i z, ((D i).stalk z).Deg j (r i z)) :
    ∃ w, (∀ z, d.product.Good z w) ∧
      (∀ z, (d.product.stalk z).Deg j (w z)) ∧ ∀ z i, w z i = r i z := by
  let w (z) : d.product.stalk z := DG.prodAll.mk _ (DG.joint_of_deg j fun i => deg i z)
  have dw (z) : (d.product.stalk z).Deg j (w z) :=
    (d.deg_iff _).mpr fun i => deg i z
  exact ⟨w,fun z => d.good_deg j (fun i => g i z) dw,dw,fun _ _ => rfl⟩

end Sparse

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
