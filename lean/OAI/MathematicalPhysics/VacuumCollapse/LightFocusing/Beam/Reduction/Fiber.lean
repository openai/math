module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Field
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierArray

/-!
# Fiber operators

Time-independent maps between arrays built from constant matrices.
With compatibility on rotations these will give order-zero operators
respecting packing; this file records purely algebraic facts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Fiber

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching

open SmoothBranching.CEFE SmoothBranching.Micro

variable (E F G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma lin_fst : IsLinearMap ℝ (Prod.fst : E × F → E) := (LinearMap.fst ℝ E F).isLinear

lemma lin_snd : IsLinearMap ℝ (Prod.snd : E × F → F) := (LinearMap.snd ℝ E F).isLinear

lemma lin_inl : IsLinearMap ℝ (fun x : E => (x, (0 : F))) := (LinearMap.inl ℝ E F).isLinear

lemma lin_inr : IsLinearMap ℝ (fun x : F => ((0 : E), x)) := (LinearMap.inr ℝ E F).isLinear

lemma lin_tail : IsLinearMap ℝ (tail : Frm E → _) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma lin_time : IsLinearMap ℝ (fun x : E => join x 0) :=
  ⟨fun _ _ => tail_ext rfl (by rw [(lin_tail E).map_add, tail_join, tail_join, tail_join, add_zero]),
    fun _ _ => tail_ext rfl (by rw [(lin_tail E).map_smul, tail_join, tail_join, smul_zero])⟩

lemma lin_space : IsLinearMap ℝ (fun x : Sp3 E => join 0 x) := by
  constructor
  · intro x y
    exact tail_ext (add_zero _).symm (by rw [(lin_tail E).map_add, tail_join, tail_join, tail_join])
  · intro c x
    exact tail_ext (smul_zero c).symm (by rw [(lin_tail E).map_smul, tail_join, tail_join])

section
variable [Turns E] [Turns F]

variable {E F} in
structure Natural (f : E → F) : Prop where
  linear : IsLinearMap ℝ f
  turn (R) : IsTurn R → ∀ x, rotate R (f x) = f (rotate R x)

lemma nat_fst : Natural (Prod.fst : E × F → E) := ⟨lin_fst E F, fun _ _ _ => rfl⟩

lemma nat_snd : Natural (Prod.snd : E × F → F) := ⟨lin_snd E F, fun _ _ _ => rfl⟩

lemma nat_inl : Natural (fun x : E => (x, (0 : F))) :=
  ⟨lin_inl E F, fun _ _ _ => by rw [rotate_prod, map_zero]⟩

lemma nat_inr : Natural (fun x : F => ((0 : E), x)) :=
  ⟨lin_inr E F, fun _ _ _ => by rw [rotate_prod, map_zero]⟩

lemma nat_time : Natural (fun x : E => join x 0) :=
  ⟨lin_time E, fun _ _ _ => by rw [rotate_join, map_zero]⟩

lemma nat_space : Natural (fun x : Sp3 E => join 0 x) :=
  ⟨lin_space E, fun _ _ _ => by rw [rotate_join, map_zero]⟩

end

variable [Axis E] [Axis F] [Axis G]

variable {E F} in
def onFiber (f : E → F) : FOp 3 (Idx E) (Idx F) :=
  mmulOp (fun _ => mtx f)

abbrev inl := onFiber (fun x : E => (x, (0 : F)))
abbrev inr := onFiber (fun x : F => ((0 : E), x))
abbrev fst := onFiber (Prod.fst : E × F → E)
abbrev snd := onFiber (Prod.snd : E × F → F)
abbrev tempus := onFiber (fun x : E => join x 0)
abbrev spatium := onFiber (fun x : Sp3 E => join 0 x)
abbrev takeTail := onFiber (tail : Frm E → _)

variable {E F G}

lemma comp {g : F → G} (hg : IsLinearMap ℝ g) (f : E → F) (u) :
    onFiber g (onFiber f u) = onFiber (fun x => g (f x)) u := by
  rw [onFiber, onFiber, onFiber, ← LinearMap.comp_apply, mmulOp_comp, mtx_mul hg]

lemma identity (u) : onFiber (fun x : E => x) u = u := by
  classical
  rw [onFiber, mtx_id]
  exact LinearMap.congr_fun mmulOp_one _

lemma add (f g : E → F) (u) :
    onFiber (fun x => f x + g x) u = onFiber f u + onFiber g u :=
  vecAt_ext fun _ => by rw [map_add]; simp only [onFiber, vecAt_mmulOp, mtx_add, Matrix.add_mulVec]

lemma zero (u) : onFiber (fun _ : E => (0 : F)) u = 0 := by
  simpa using Fiber.add (fun _ : E => (0 : F)) (fun _ => 0) u

lemma fst_inl (u) : fst E F (inl E F u) = u :=
  (comp (lin_fst E F) ..).trans (identity _)

lemma snd_inr (u) : snd E F (inr E F u) = u :=
  (comp (lin_snd E F) ..).trans (identity _)

lemma fst_inr (u) : fst E F (inr E F u) = 0 :=
  (comp (lin_fst E F) ..).trans (zero _)

lemma snd_inl (u) : snd E F (inl E F u) = 0 :=
  (comp (lin_snd E F) ..).trans (zero _)

lemma split (u) : inl E F (fst E F u) + inr E F (snd E F u) = u := by
  unfold inl inr fst snd
  rw [comp (lin_inl ..), comp (lin_inr ..), ← add]
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using identity u

lemma tail_time (u) : takeTail E (tempus E u) = 0 := by
  unfold takeTail tempus
  rw [comp (lin_tail E)]
  simp only [tail_join, zero]

lemma tail_space (u) : takeTail E (spatium E u) = u := by
  unfold takeTail spatium
  rw [comp (lin_tail E)]
  simp only [tail_join, identity]

variable (Y : Mfd 3) [Pack Y]

lemma fst_store (f : V 3 → E × F) :
    fst E F (store Y f) = store Y (fun x => (f x).1) :=
  mmul_store Y (lin_fst ..) f

lemma snd_store (f : V 3 → E × F) :
    snd E F (store Y f) = store Y (fun x => (f x).2) :=
  mmul_store Y (lin_snd ..) f

lemma store_prod (f : V 3 → E) (g : V 3 → F) :
    store Y (fun x => (f x, g x)) = inl E F (store Y f) + inr E F (store Y g) := by
  rw [← split (store Y (fun x => (f x, g x))), fst_store, snd_store]

lemma tail_store (f : V 3 → Frm E) :
    takeTail E (store Y f) = store Y (fun x => tail (f x)) :=
  mmul_store Y (lin_tail E) f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Fiber
