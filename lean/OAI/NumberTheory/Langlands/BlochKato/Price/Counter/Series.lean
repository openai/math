module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Hom

/-!
# Polynomial extension of a pre-room
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

namespace Series
open Finsupp
variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable (C : Pre O K s)

abbrev Poly := ℕ →₀ C.V

def tensor : Poly C →ₗ[K] Poly C →ₗ[K] Poly C :=
  lsum K fun d =>
    (lsum K fun e =>
      (LinearMap.llcomp K _ _ _ (lsingle (d+e))).comp C.t.flip).flip

lemma tensor_single (d x e y) :
    tensor C (single d x) (single e y) = single (d+e) (C.t x y) := by
  rw [tensor, lsum_single, LinearMap.flip_apply, lsum_single]
  rfl

abbrev base : Base O K s where
  S := C.S
  V := Poly C
  act i := {
    toFun := fun a => mapRange.linearMap (C.act i a)
    map_add' := fun a b => LinearMap.ext fun x => Finsupp.ext fun n =>
      DFunLike.congr_fun (map_add (C.act i) a b) (x n)
    map_smul' := fun r a => LinearMap.ext fun x => Finsupp.ext fun n =>
      DFunLike.congr_fun ((C.act i).map_smulₛₗ r a) (x n)
  }
  law i a b := LinearMap.ext fun x => Finsupp.ext fun n => (C.act_act i a b (x n)).symm
  commute h a b := LinearMap.ext fun x => Finsupp.ext fun n => C.act_comm h a b (x n)
  u := single 0 C.u
  t := tensor C

local notation "B" => base C

lemma act_single (i a d x) :
    (B).act i a (single d x) = single d (C.act i a x) :=
  mapRange_single (hf := map_zero _)

lemma op_at (p a x n) : (B).op p a x n = C.op p a (x n) := by
  classical
  induction p using Finset.induction_on with
  | empty => simp
  | @insert i p h ih =>
    rw [(B).op_insert h, C.op_insert h]
    exact congrArg (C.act i (a i)) ih

lemma op_single (p a d x) :
    (B).op p a (single d x) = single d (C.op p a x) := by
  ext n
  rw [op_at, single_apply, single_apply]
  split <;> simp

lemma t_single (d x e y) :
    (B).t (single d x) (single e y) = single (d+e) (C.t x y) :=
  tensor_single ..

lemma scope {p x} (hx : (B).On p x) (d) : C.On p (x d) :=
  fun _ _ => DFunLike.congr_fun (hx _ ‹_›) d

@[elab_as_elim]
lemma lift {motive : Poly C → Prop} (x : Poly C)
    (zero : motive 0)
    (add : ∀ v w, motive v → motive w → motive (v+w))
    (cell : ∀ d, motive (single d (x d))) :
    motive x := by
  rw [← sum_single x]
  unfold Finsupp.sum
  induction x.support using Finset.induction_on with
  | empty => simpa
  | @insert i p h ih =>
    rw [Finset.sum_insert h]
    exact add _ _ (cell i) ih

local macro "lift_degree " C:ident x:ident d:ident : tactic =>
  `(tactic| refine lift $C $x (by simp only [map_zero, LinearMap.zero_apply]) (by
      intro v w h k
      simp only [map_add, LinearMap.add_apply]
      exact congrArg₂ (· + ·) h k)
    fun $d => ?_)

lemma assoc (p : Finset s) (a b c : (B).Maps) (x y z)
    (hx : (B).On p x) (hy : (B).On p y) (hz : (B).On p z) :
    (B).op p (fun i => (C.S i).A (a i) (b i) (c i)) ((B).t ((B).t x y) z) =
    (B).t ((B).op p a x) ((B).t ((B).op p b y) ((B).op p c z)) := by
  lift_degree C x d
  lift_degree C y e
  lift_degree C z f
  rw [t_single, t_single, op_single, op_single, op_single, op_single, t_single, t_single,
    add_assoc, C.valid.assoc _ _ _ _ (scope C hx d) (scope C hy e) (scope C hz f)]

lemma unit : (B).u = single 0 C.u := rfl

lemma valid [Finite s] : (B).Valid where
  localize x := by
    let := Fintype.ofFinite s
    exact ⟨Finset.univ, fun i h => (h (Finset.mem_univ i)).elim⟩
  support i x := by
    obtain ⟨a, h, e⟩ := C.seat C.valid.support i (fun d : x.support => x d)
    refine ⟨a, h, Finsupp.ext fun d => ?_⟩
    change C.act i a (x d) = _
    by_cases hd : x d = 0
    · rw [hd, map_zero]
    exact e ⟨d, Finsupp.mem_support_iff.mpr hd⟩
  eu i := by rw [unit, act_single]; exact congrArg _ (C.valid.eu i)
  nat i a b x y := by
    lift_degree C x d
    lift_degree C y e
    rw [t_single, act_single, act_single, act_single, t_single]
    exact congrArg _ (C.valid.nat i a b _ _)
  left p a x hx := by
    lift_degree C x d
    rw [unit, t_single, op_single, op_single, zero_add]
    exact congrArg _ (C.valid.left p a (scope C hx d))
  right p a x hx := by
    lift_degree C x d
    rw [unit, t_single, op_single, op_single, add_zero]
    exact congrArg _ (C.valid.right p a (scope C hx d))
  braid p a b x y hx hy := by
    lift_degree C x d
    lift_degree C y e
    rw [t_single, op_single, op_single, op_single, t_single, add_comm d]
    exact congrArg _ (C.valid.braid p a b (scope C hx d) (scope C hy e))
  assoc p a b c x y z := assoc C p a b c x y z

variable [Finite s]

abbrev pre : Pre O K s where
  toBase := B
  valid := valid C
  frame := C.frame

def hom : C.Hom (pre C) where
  incl := subset_rfl
  site _ := .id _
  map := Finsupp.lsingle 0
  act i a x := (act_single C i a 0 x).symm
  outside {i} h := (h i.property).elim
  u := rfl
  t x y := (t_single C 0 x 0 y).symm

end Series

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
