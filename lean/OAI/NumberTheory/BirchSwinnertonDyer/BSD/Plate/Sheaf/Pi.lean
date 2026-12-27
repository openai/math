module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Map.Here

/-!
# Finite products of sheaves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Sheaf
open Filter
open scoped Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {f : CMap Y X} {D : Sheaf X} {E : Sheaf Y} {x : X} {y : Y} {k : ℤ}
  {I : Type} {A : I → Sheaf X} {B : I → Sheaf Y}
  {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}

section
variable [Finite I]

/-- Finite product, computed pointwise. -/
@[instance_reducible] def pi (A : I → Sheaf X) : Sheaf X where
  stalk x := DG.pi (fun i => (A i).stalk x)
  Good x s := ∀ i, (A i).Good x (fun z => s z i)
  good_congr h e i := (h i).congr (e.mono fun _ E => congrFun E i)
  good_eventually h := eventually_all.mpr fun i => (h i).eventually
  good_zero _ i := (A i).good_zero _
  good_add h k i := (h i).add (k i)
  good_neg h i := (h i).neg
  good_part h _ i := (h i).part _
  good_d h i := (h i).d
  separated h z :=
    (eventually_all.mpr fun i => (h i).eq_zero (congrFun z i)).mono fun _ => funext
  realize a := by
    choose s hs es using fun i => (A i).realize (a i)
    exact ⟨fun x i => s i x, hs, funext es⟩
  bdd := by
    choose k hk using fun i => (A i).exists_ge
    obtain ⟨n, hn⟩ := (Set.finite_range k).bddBelow
    exact ⟨n, fun x => DG.pi.ge fun i => (hk i x).mono (hn (Set.mem_range_self i))⟩

instance pi_module [∀ i x, Module R ((A i).stalk x)] : Module R ((pi A).stalk x) :=
  (inferInstance : Module R (DG.pi fun i => (A i).stalk x))

theorem pi_linear [∀ i x, Module R ((A i).stalk x)] [∀ i, (A i).Linear R] :
    (pi A).Linear R where
  stalk x := (inferInstance : (DG.pi fun i => (A i).stalk x).Linear R)
  smul h r i := (h i).smul r

instance [∀ i x, Module R ((A i).stalk x)] [∀ i, (A i).Linear R]
    {n : ∀ x, Module R ((pi A).stalk x)}
    [e : Same (fun _ => pi_module) n] :
    @Linear _ _ (pi A) R _ n := by
  obtain rfl := e.eq
  exact pi_linear

namespace pi

theorem stalk_ext {a b : (pi A).stalk x} (h : ∀ i, a i = b i) : a = b :=
  funext h

theorem good_iff {s} :
    (pi A).Good x s ↔ ∀ i, (A i).Good x (fun z => s z i) := Iff.rfl

theorem ge (h : ∀ i, (A i).GE k) : (pi A).GE k :=
  fun x => DG.pi.ge (fun i => h i x)

theorem le (h : ∀ i, (A i).LE k) : (pi A).LE k :=
  fun x => DG.pi.le (fun i => h i x)

theorem single_deg (h : ∀ i, (A i).Single k) : (pi A).Single k :=
  fun x => DG.pi.single_deg (fun i => h i x)

def eval (A : I → Sheaf X) (i : I) : (pi A).Hom (A i) where
  at_ _ := DG.pi.eval _ i
  good' h := h i

@[simp] theorem eval_apply (i x a) : (eval A i).getHere x a = a i := rfl

theorem eval_linear [∀ i x, Module R ((A i).stalk x)] (i) : (eval A i).Linear R :=
  fun _ _ _ => rfl

def lift (u : ∀ i, D.Map f (B i) k) : D.Map f (pi B) k where
  at_ y := DG.pi.lift fun i => u i y
  good' h i := (u i).good h

@[simp] theorem lift_apply (u : ∀ i, D.Map f (B i) k) (y a i) :
    (lift u).getHere y a i = u i y a := rfl

theorem lift_semilinear [∀ x, Module R (D.stalk x)] [∀ i y, Module S ((B i).stalk y)]
    {u : ∀ i, D.Map f (B i) k} (h : ∀ i, (u i).Semilinear σ) :
    (lift u).Semilinear σ :=
  fun y r a => stalk_ext fun i => h i y r a

def single (A : I → Sheaf X) (i : I) : (A i).Hom (pi A) where
  at_ x := DG.pi.single (fun j => (A j).stalk x) i
  good' := by
    intro x s h j
    by_cases e : j = i
    · subst j; exact h.congr (Eventually.of_forall fun _ => by symm; exact DG.pi.single_same ..)
    · exact ((A j).good_zero _).congr (Eventually.of_forall fun _ => by symm; exact DG.pi.single_ne e _)

@[simp] theorem single_same (i x a) : (single A i).getHere x a i = a :=
  DG.pi.single_same ..

theorem single_ne {i j} (h : j ≠ i) (x a) : (single A i).getHere x a j = 0 :=
  DG.pi.single_ne h _

theorem single_linear [∀ i x, Module R ((A i).stalk x)] (i) : (single A i).Linear R :=
  fun x => DG.pi.single_linear (A := fun j => (A j).stalk x) (R := R) i

theorem single_injective (i) : (single A i).Injective :=
  fun _ => DG.pi.single_injective i

theorem eval_surjective (i) : (eval A i).Surjective :=
  fun _ => DG.pi.eval_surjective i

@[simp] theorem diag (i) :
    (eval A i).comp (single A i) = (A i).id :=
  Map.ext fun x => DG.Hom.ext (single_same i x)

theorem off {i j} (h : j ≠ i) :
    (eval A j).comp (single A i) = 0 :=
  Map.ext fun x => DG.Hom.ext (single_ne h x)

def desc (u : ∀ i, (A i).Map f E k) : (pi A).Map f E k :=
  letI := Fintype.ofFinite I
  ∑ i, (u i).composeRight (eval A i)

theorem desc_stalk (u : ∀ i, (A i).Map f E k) (y) :
    desc u y = DG.pi.desc (fun i => u i y) :=
  Map.sum_apply ..

@[simp] theorem desc_single (u : ∀ i, (A i).Map f E k) (i y a) :
    (desc u).getHere y ((single A i).getHere (no_index (f y)) a) = u i y a := by
  change desc u y _ = _
  rw [desc_stalk]; exact DG.pi.desc_single ..

theorem desc_semilinear [∀ i x, Module R ((A i).stalk x)] [∀ y, Module S (E.stalk y)]
    {u : ∀ i, (A i).Map f E k} (h : ∀ i, (u i).Semilinear σ) :
    (desc u).Semilinear σ := by
  intro y
  rw [desc_stalk]; exact DG.pi.desc_semilinear (fun i => h i y)

def map (u : ∀ i, (A i).Map f (B i) k) : (pi A).Map f (pi B) k :=
  lift fun i => (u i).composeRight (eval A i)

@[simp] theorem map_apply (u : ∀ i, (A i).Map f (B i) k) (y a i) :
    (map u).getHere y a i = u i y (a i) := rfl

theorem map_semilinear [∀ i x, Module R ((A i).stalk x)] [∀ i y, Module S ((B i).stalk y)]
    {u : ∀ i, (A i).Map f (B i) k} (h : ∀ i, (u i).Semilinear σ) :
    (map u).Semilinear σ :=
  fun y r a => stalk_ext fun i => h i y r (a i)

theorem map_injective {u : ∀ i, (A i).Map f (B i) k} (h : ∀ i, (u i).Injective) :
    (map u).Injective :=
  fun y => DG.pi.map_injective fun i => h i y

theorem map_surjective {u : ∀ i, (A i).Map f (B i) k} (h : ∀ i, (u i).Surjective) :
    (map u).Surjective :=
  fun y => DG.pi.map_surjective fun i => h i y

section
variable (a b : (pi A).stalk x)

@[simp] theorem zero_apply (i) : (0 : (pi A).stalk x) i = 0 := rfl
@[simp] theorem add_apply (i) : (a+b) i = a i + b i := rfl
@[simp] theorem neg_apply (i) : (-a) i = -a i := rfl
@[simp] theorem sub_apply (i) : (a-b) i = a i - b i := rfl
@[simp] theorem nsmul_apply (n : ℕ) (i) : (n • a) i = n • a i := rfl
@[simp] theorem smul_apply [∀ i x, Module R ((A i).stalk x)] (r : R) (i) :
    (r • a) i = r • a i := rfl

@[simp] theorem d_apply (i) : ((pi A).stalk x).d a i = ((A i).stalk x).d (a i) := rfl
@[simp] theorem part_apply (k i) : ((pi A).stalk x).part k a i = ((A i).stalk x).part k (a i) := rfl

theorem deg_iff : ((pi A).stalk x).Deg k a ↔ ∀ i, ((A i).stalk x).Deg k (a i) :=
  funext_iff

theorem cycle_iff : ((pi A).stalk x).Cycle a ↔ ∀ i, ((A i).stalk x).Cycle (a i) :=
  funext_iff

end

end pi
end

namespace pi
variable [Fintype I]

theorem sum_single (a : (pi A).stalk x) :
    ∑ i, single A i x (a i) = a :=
  DG.pi.sum_single _

theorem total (A : I → Sheaf X) :
    ∑ i, (single A i).comp (eval A i) = (pi A).id := by
  apply Map.ext; intro x; apply DG.Hom.ext; intro a
  rw [Map.sum_apply, DG.Hom.sum_apply]
  exact sum_single a

theorem desc_apply (u : ∀ i, (A i).Map f E k) (y a) :
    desc u y a = ∑ i, u i y (a i) := by
  rw [desc_stalk]; exact DG.pi.desc_apply ..

end pi

end Sheaf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
