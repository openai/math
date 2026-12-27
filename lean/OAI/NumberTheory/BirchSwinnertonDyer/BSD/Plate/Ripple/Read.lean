module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Snow

/-! # Finite-variable tape calculus -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple

open Function Cord
open scoped TensorProduct

universe u

variable {G : Mesh}

structure Board (G : Mesh) where
  Index : Type u
  coord : Index → Rise G

namespace Board
variable (B : Board G)

/-- Assignment of augmentation-one values (actual paths not required). -/
abbrev Tape (v) := ∀ i, (B.coord i).level v

abbrev Arrow (X Y : Cord G) := ∀ v, B.Tape v → X v →ₗ[ℚ] Y v

/-- Motivated dependence on finitely many variables. Tested against
any single augmented variable which supplies those coordinates. -/
def Views (X : Cord G) (x : ∀ v, B.Tape v → X v) : Prop :=
  ∃ s : Finset B.Index, ∀ R : Lens B.Tape,
    (∀ i ∈ s, R.Play (B.coord i).V (fun _ p => (p i).val)) → R.Play X x

lemma index (i : B.Index) : B.Views (B.coord i).V (fun _ p => (p i).val) :=
  ⟨{i}, fun _ h => h i (Finset.mem_singleton_self i)⟩

variable {X Y Z U : Cord G}

lemma fixed {x} (hx : X.Fixed x) : B.Views X (fun v _ => x v) :=
  ⟨∅, fun R _ => R.fixed hx⟩

variable {B}

lemma Views.post {x f} (hx : B.Views X x) (hf : X.Hom Y f) :
    B.Views Y (fun v p => f v (x v p)) :=
  let ⟨s,h⟩ := hx
  ⟨s, fun R k => (h R k).post hf⟩

lemma Views.add {x y} (hx : B.Views X x) (hy : B.Views X y) :
    B.Views X (fun v p => x v p + y v p) := by
  classical
  obtain ⟨s,h⟩ := hx
  obtain ⟨t,j⟩ := hy
  exact ⟨s ∪ t,fun R k => (h R (fun _ l => k _ (Finset.mem_union_left _ l))).add
    (j R (fun _ l => k _ (Finset.mem_union_right _ l)))⟩

lemma Views.pair {x y f} (hx : B.Views X x) (hy : B.Views Y y) (hf : X.Pair Y Z f) :
    B.Views Z (fun v p => f v (x v p) (y v p)) := by
  classical
  obtain ⟨s,h⟩ := hx
  obtain ⟨t,j⟩ := hy
  exact ⟨s ∪ t,fun R k => (h R (fun _ l => k _ (Finset.mem_union_left _ l))).pair
    (j R (fun _ l => k _ (Finset.mem_union_right _ l))) hf⟩

lemma embed {f} (hf : X.Hom Y f) (inj : ∀ v, Injective (f v)) {x}
    (h : B.Views Y (fun v p => f v (x v p))) : B.Views X x :=
  let ⟨s,k⟩ := h
  ⟨s, fun R j => Lens.of_embedding hf inj (k R j)⟩


variable (B)
def Reads (X Y : Cord G) (f : B.Arrow X Y) : Prop :=
  B.Views (X.homObj Y) f

lemma hom {f} (hf : X.Hom Y f) : B.Reads X Y (fun v _ => f v) :=
  B.fixed hf.fixed_map

lemma read_zero (X Y : Cord G) : B.Reads X Y (fun _ _ => 0) :=
  B.hom (hom_zero _ _)

variable {B}
namespace Reads

lemma add {f g} (hf : B.Reads X Y f) (hg : B.Reads X Y g) :
    B.Reads X Y (fun v p => f v p + g v p) :=
  Views.add hf hg

lemma smul {f} (hf : B.Reads X Y f) (a : ℚ) : B.Reads X Y (fun v p => a • f v p) :=
  Views.post hf ((hom_id _).smul a)

lemma sub {f g} (hf : B.Reads X Y f) (hg : B.Reads X Y g) :
    B.Reads X Y (fun v p => f v p - g v p) := by
  simpa only [sub_eq_add_neg,neg_one_smul] using hf.add (hg.smul (-1))

lemma sum {ι : Type*} (s : Finset ι) {f : ι → B.Arrow X Y} (hf : ∀ i, B.Reads X Y (f i)) :
    B.Reads X Y (fun v p => ∑ i ∈ s, f i v p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact B.read_zero _ _
  | @insert i _ hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih

lemma comp {f g} (hf : B.Reads Y Z f) (hg : B.Reads X Y g) :
    B.Reads X Z (fun v p => f v p ∘ₗ g v p) :=
  Views.pair hf hg (pair_comp X Y Z)

lemma pre {f g} (hf : B.Reads Y Z f) (hg : X.Hom Y g) :
    B.Reads X Z (fun v p => f v p ∘ₗ g v) :=
  hf.comp (B.hom hg)

lemma post {f g} (hf : B.Reads X Y f) (hg : Y.Hom Z g) :
    B.Reads X Z (fun v p => g v ∘ₗ f v p) :=
  (B.hom hg).comp hf

lemma congr {f g} (hf : B.Reads X Y f) (e : ∀ v p x, f v p x = g v p x) : B.Reads X Y g :=
  (show f = g from funext fun v => funext fun p => LinearMap.ext (e v p)) ▸ hf

lemma tensor {f g} (hf : B.Reads X Y f) (hg : B.Reads U Z g) :
    B.Reads (X.tensor U) (Y.tensor Z) (fun v p => TensorProduct.map (f v p) (g v p)) := by
  have a := ((pair_eval X Y).lift.tensor (pair_eval U Z).lift).comp
    (over_interchange (X.homObj Y) (U.homObj Z) X U)
  refine congr (show B.Reads _ _ _ from Views.pair hf hg a.curry.curry.curry) fun v p t => ?_
  change X v ⊗[ℚ] U v at t
  induction t with
  | add _ _ i j => rw [map_add,map_add,i,j]
  | tmul => rfl

end Reads

lemma mono {j} (hj : Y.Hom Z j) (inj : ∀ v, Injective (j v))
    {f : B.Arrow X Y} (h : B.Reads X Z (fun v p => j v ∘ₗ f v p)) : B.Reads X Y f := by
  refine embed ((pair_comp X Y Z).left hj.fixed_map) (fun v x y e => ?_) h
  exact LinearMap.ext fun z => inj v (congrArg (fun f : X v →ₗ[ℚ] Z v => f z) e)

lemma epi {j} (hj : X.Hom Y j) (surj : ∀ v, Surjective (j v))
    {f : B.Arrow Y Z} (h : B.Reads X Z (fun v p => f v p ∘ₗ j v)) : B.Reads Y Z f := by
  refine embed (hj.lcomp Z) (fun v x y e => LinearMap.ext fun z => ?_) h
  obtain ⟨t,rfl⟩ := surj v z
  exact congrArg (fun f : X v →ₗ[ℚ] Z v => f t) e

lemma descend {j} (hj : X.Hom Y j) (surj : ∀ v, Surjective (j v))
    {f} (hf : B.Reads X Z f) (ker : ∀ v p x, j v x = 0 → f v p x = 0) :
    ∃ g, B.Reads Y Z g ∧ ∀ v p x, g v p (j v x) = f v p x := by
  choose u e using fun v => (j v).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (surj v))
  have d v p x : f v p (u v (j v x)) = f v p x := by
    rw [← sub_eq_zero,← map_sub]
    apply ker
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun (e v) _)
  exact ⟨(fun v p => f v p ∘ₗ u v), epi hj surj (hf.congr fun v p x => (d v p x).symm), d⟩

lemma Reads.restrict {s} {f} (hf : B.Reads X Y f) (hs : Y.Stable s)
    (mem : ∀ v p x, f v p x ∈ s v) :
    B.Reads X (Y.sub _ hs) (fun v p => (f v p).codRestrict _ (mem v p)) :=
  mono hs.subtype (fun _ => Subtype.val_injective) hf

end Board

/-! ## Multilinear realization -/


namespace Rise
variable (A B : Rise G)

def empty (G : Mesh) : Rise G where
  V := unit G
  ε _ := LinearMap.id
  hom := hom_id _
  sat _ := ⟨(1:ℚ),rfl⟩

@[instance_reducible]
def times : Rise G where
  V := A.V.tensor B.V
  ε v := (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ TensorProduct.map (A.ε v) (B.ε v)
  hom := (over_lid (unit G)).comp (A.hom.tensor B.hom)
  sat v := by
    obtain ⟨x,h⟩ := A.sat v
    obtain ⟨y,k⟩ := B.sat v
    refine ⟨x ⊗ₜ[ℚ] y, ?_⟩
    change A.ε v x * B.ε v y = 1
    rw [h, k, mul_one]

/-- Marginal. -/
def fst (v) : (A.times B).V v →ₗ[ℚ] A.V v :=
  (TensorProduct.rid ℚ _).toLinearMap ∘ₗ (B.ε v).lTensor _

def snd (v) : (A.times B).V v →ₗ[ℚ] B.V v :=
  (TensorProduct.lid ℚ _).toLinearMap ∘ₗ (A.ε v).rTensor _

lemma hom_fst : (A.times B).V.Hom A.V (A.fst B) :=
  (over_rid _).comp (B.hom.lTensor _)

lemma hom_snd : (A.times B).V.Hom B.V (A.snd B) :=
  (over_lid _).comp (A.hom.rTensor _)

variable {v : G.V}

lemma ε_times (x : A.V v) (y : B.V v) :
    (A.times B).ε v (x ⊗ₜ[ℚ] y) = A.ε v x * B.ε v y := by
  rfl

lemma fst_tmul (x : A.V v) (y : B.V v) : A.fst B v (x ⊗ₜ[ℚ] y) = B.ε v y • x := by
  rfl

lemma snd_tmul (x : A.V v) (y : B.V v) : A.snd B v (x ⊗ₜ[ℚ] y) = A.ε v x • y := by
  rfl

lemma fst_aug (x) : A.ε v (A.fst B v x) = (A.times B).ε v x := by
  change A.V v ⊗[ℚ] B.V v at x
  induction x with
  | add _ _ i j => simp only [map_add, i, j]
  | tmul => rw [ε_times,fst_tmul,map_smul,smul_eq_mul,mul_comm]

lemma snd_aug (x) : B.ε v (A.snd B v x) = (A.times B).ε v x := by
  change A.V v ⊗[ℚ] B.V v at x
  induction x with
  | add _ _ i j => simp only [map_add, i, j]
  | tmul => rw [ε_times,snd_tmul,map_smul,smul_eq_mul]

end Rise

namespace Board
variable (B : Board G) {v : G.V}

@[instance_reducible] def joint : List B.Index → Rise G
  | [] => Rise.empty G
  | i::l => (B.coord i).times (joint l)

/-- Product tape point. -/
def send : ∀ l, B.Tape v → (B.joint l).V v
  | [], _ => (1:ℚ)
  | i::l, p => (p i).val ⊗ₜ[ℚ] send l p

lemma send_cons (i l) (p : B.Tape v) :
    B.send (i::l) p = (p i).val ⊗ₜ[ℚ] B.send l p := rfl

lemma send_aug (l) (p : B.Tape v) : (B.joint l).ε v (B.send l p) = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change ((B.coord i).times (B.joint l)).ε v ((p i).val ⊗ₜ[ℚ] B.send l p) = _
    rw [Rise.ε_times,(p i).property,ih,mul_one]

lemma marginal (l : List B.Index) (i) (h : i ∈ l) :
    ∃ f, (B.joint l).V.Hom (B.coord i).V f ∧
      (∀ v x, (B.coord i).ε v (f v x) = (B.joint l).ε v x) ∧
      ∀ v p, f v (B.send l p) = (p i).val := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rcases List.mem_cons.mp h with rfl|k
    · refine ⟨_,(B.coord i).hom_fst (B.joint l), fun _ x => Rise.fst_aug _ _ x, fun v p => ?_⟩
      rw [send_cons]
      exact ((B.coord i).fst_tmul (B.joint l) (p i).val (B.send l p)).trans (by
        rw [send_aug, one_smul])
    obtain ⟨f,r,e,a⟩ := ih k
    refine ⟨_,r.comp ((B.coord j).hom_snd _),fun v x => (e v _).trans (Rise.snd_aug _ _ x),
      fun v p => ?_⟩
    rw [LinearMap.comp_apply, send_cons]
    change f v ((B.coord j).ε v (p j).val • B.send l p) = _
    rw [(p j).property, one_smul, a]

variable {B} {X : Cord G}

/-- Homogenized in every variable. -/
lemma Views.multi {x} (hx : B.Views X x) :
    ∃ l n f, ((B.joint l).power n).Hom X f ∧
      ∀ v p, f v ((B.joint l).diag n (B.send l p)) = x v p := by
  classical
  obtain ⟨s,h⟩ := hx
  let l := s.toList
  choose F r a e using fun i (hi : i ∈ s) =>
    B.marginal l i (Finset.mem_toList.mpr hi)
  let L : Lens B.Tape := {
    A := B.joint l
    relates := fun v b p => ∀ i (hi : i ∈ s), F i hi v b.val = (p i).val
    total := fun v b => by
      refine ⟨(fun i => if hi : i ∈ s then ⟨F i hi v b.val, (a i hi v _).trans b.property⟩
        else Classical.ofNonempty), fun i hi => ?_⟩
      simp only [_root_.dite_eq_left hi]
  }
  obtain ⟨n,f,g,k⟩ := h L (fun i hi => L.linear (r i hi) (fun _ _ _ u => u i hi))
  exact ⟨l,n,f,g, fun v p => k v ⟨_,B.send_aug l p⟩ p (fun i hi => e i hi v p)⟩

end Board
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple
