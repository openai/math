module

public import OAI.NumberTheory.Langlands.EN.CapBasic
public import OAI.NumberTheory.Langlands.LabelFinite
import Mathlib.Tactic.LinearCombination

/-!
# The table argument (EA)

Paper 7 `Wflag:lem:EN1-EA`. Variant: we store *permutations* in
a dirty table, simplifying the commutator. The auxiliary labels
may be very large. The resulting displacement bound has constant
4 instead of 16.

To apply a permutation `π_{f(a)}` to a fresh letter, use a second
fresh letter `b` and write this as `e_{b,b'}` where `b' = b + f(a)`.
Permutations controlled by `b` only cost nothing; permutations
controlled by `b'` cost at most twice the shear displacement of
`f`, by conjugation.

Introduce a table `d` (fresh as well). First apply `d[b]⁻¹` to the
target. Then update each row `j` to `e_{j,b'} ∘ d[j]`. Then apply
the new row `b` to the target and finally undo the table update.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K}

/-- A property of a kit: the commutator word of the table construction
can be realized by allowed gates. -/
@[expose] def Tables (K : LabelKit) : Prop :=
  ∀ {B C : Lab K} (e : FiberGate (B.prod B) C C),
    ∃ (D : Lab K) (r u : FiberGate B (C.prod D) (C.prod D)),
      ∀ b b' p, r.fiber b (u.fiber b' p) =
        u.fiber b' (e.fiber (b,b') (r.fiber b p).1, (r.fiber b p).2)

lemma tables_finiteKit : Tables finiteKit := by
  intro B C e
  let D := Lab.ofFinite (B → C ≃ C)
  let r (b : B) : C × D ≃ C × D := {
    toFun := fun (c,d) => (d b c, d)
    invFun := fun (c,d) => ((d b).symm c, d)
    left_inv := fun _ => Prod.ext (Equiv.symm_apply_apply ..) rfl
    right_inv := fun _ => Prod.ext (Equiv.apply_symm_apply ..) rfl
  }
  let up (b' : B) : D ≃ D := {
    toFun := fun d b => (d b).trans (e.fiber (b,b'))
    invFun := fun d b => (d b).trans (e.fiber (b,b')).symm
    left_inv := fun _ => funext fun _ => Equiv.ext fun _ => Equiv.symm_apply_apply ..
    right_inv := fun _ => funext fun _ => Equiv.ext fun _ => Equiv.apply_symm_apply ..
  }
  exact ⟨D, ⟨r, trivial⟩, ⟨fun b' => (Equiv.refl C).prodCongr (up b'), trivial⟩,
    fun _ _ _ => rfl⟩

/-- A family of "fresh" states compatible with gates on each label and
tensor products. -/
structure Fresh (z : ∀ A, State G A) : Prop where
  prod (A B) : z (A.prod B) = z A ⊗ₑ z B
  fixed {A} (g : Gate A A) : push g (z A) = z A

lemma fresh_anchor (G : Geo K) (t : ℝ) : Fresh (fun A => anchor G A t) :=
  ⟨fun _ _ => anchor_prod .., fun _ => push_anchor ..⟩

private lemma conj_bound {A : Lab K} (s u v : Gate A A) (hc : ∀ p, u (s p) = s (v p))
    {x : State G A} (hu : displacement u x = 0) :
    displacement v x ≤ 2 * displacement s x := by
  have e : s.trans u = v.trans s := Gate.ext hc
  have e' : v = (s.trans u).trans s.symm := by
    rw [e]; exact Gate.ext fun _ => (s.symm_apply_apply _).symm
  rw [e']
  have h := displacement_trans_le s u x
  rw [hu, add_zero] at h
  rw [two_mul]
  exact (displacement_trans_le ..).trans (add_le_add h (displacement_symm s x).le)

/-- Quantitative control, with any compatible family of fresh states. -/
lemma Tables.bound (h : Tables K) {z : ∀ A, State G A} (hz : Fresh z)
    {A C : Lab K} (B : ALab K) (f : Map A B.lab) (x : State G A) (e : FiberGate B.lab C C) :
    displacement (e.pull f).gate (x ⊗ₑ z C) ≤ 4 * disp B f x (z B.lab) := by
  let diff : Map (B.lab.prod B.lab) B.lab := ⟨_, IsMap.sub B (.snd ..) (.fst ..)⟩
  obtain ⟨D,r,u,hru⟩ := h (e.pull diff)
  let w := (x ⊗ₑ z B.lab) ⊗ₑ z (C.prod D)
  have hfree (g : FiberGate B.lab (C.prod D) (C.prod D)) :
      displacement (g.pull (.snd A _)).gate w = 0 := by
    refine ((Carries.assoc x _ _).displacement_eq (f := (Gate.refl _).prod g.gate)
      (fun _ => rfl)).trans ?_
    rw [displacement_refl_prod, ← hz.prod]
    exact displacement_eq_zero.mpr (hz.fixed _)
  let g : Map (A.prod B.lab) B.lab := (Map.snd ..).comp (shear B f).toMap
  let R := (r.pull (.snd A _)).gate
  let U := (u.pull g).gate
  have hR : displacement R w = 0 := hfree r
  have hU : displacement U w ≤ 2 * disp B f x (z B.lab) := by
    rw [disp, ← displacement_prod_refl (shear B f) _ (z (C.prod D))]
    refine conj_bound _ _ _ ?_ (hfree u)
    intro _; rfl

  let T := (R.symm.trans U).trans (R.symm.symm.trans U.symm)
  have hT (a : A) (b : B) (p) :
      T ((a,b), p) = ((a,b), e.fiber (f a) p.1, p.2) := by
    obtain ⟨q,rfl⟩ := (r.fiber b).surjective p
    change U.symm (R (U (R.symm (R ((a,b), q))))) = _
    rw [R.symm_apply_apply]
    apply U.toEquiv.injective
    change U (U.symm _) = U _
    rw [U.apply_symm_apply]
    have he := hru b (b + (f a : B)) q
    have hd : diff (b, b + (f a : B)) = f a := add_sub_cancel_left ..
    rw [FiberGate.pull_fiber, hd] at he
    exact Prod.ext rfl he

  have hshuffle : Carries (.shuffle ..) w ((x ⊗ₑ z C) ⊗ₑ z B.lab ⊗ₑ z D) := by
    unfold w
    rw [hz.prod C D]
    exact push_shuffle ..
  have he : displacement T w = displacement (e.pull f).gate (x ⊗ₑ z C) := by
    rw [← displacement_prod_refl (e.pull f).gate _ (z B.lab ⊗ₑ z D)]
    apply hshuffle.displacement_eq
    rintro ⟨⟨a,b⟩,p⟩
    rw [hT]
    rfl
  rw [← he]
  apply (displacement_commutator_le R.symm U w).trans
  rw [displacement_symm, hR, zero_add]
  linear_combination 2 * hU

lemma Tables.control (h : Tables K) (G : Geo K) : Control G := by
  constructor
  intro A B C f x t e
  exact (h.bound (fresh_anchor G t) B f x e).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (disp_nonneg ..))

lemma control_finiteKit (G : Geo finiteKit) : Control G :=
  tables_finiteKit.control G

/-- It suffices to prove control at temperature zero. -/
lemma control_of_zero (G : Geo K)
    (h : ∀ {A} (B : ALab K) {C} (f : Map A B.lab) (x : State G A) (e : FiberGate B.lab C C),
      displacement (e.pull f).gate (x ⊗ₑ 0) ≤ 16 * disp B f x 0) :
    Control G := by
  constructor
  intro A B C f x t e
  obtain ⟨x,rfl⟩ := warm_surjective t x
  unfold anchor
  rw [disp_warm, ← warm_tens, displacement_warm]
  exact h B f x e

lemma control_of_embedding {H : Geo K} [Control H] (i : ∀ A, State G A → State H A)
    (di : ∀ {A} (x y : State G A), dist (i _ x) (i _ y) = dist x y)
    (gate : ∀ {A} (e : Gate A A) x, i _ (push e x) = push e (i _ x))
    (pad : ∀ {A} (x : State G A) (C : Lab K), i (A.prod C) (x ⊗ₑ 0) = i _ x ⊗ₑ 0) :
    Control G := by
  apply control_of_zero
  intro A B C f x e
  have h := Control.bound B f (i _ x) 0 e
  unfold disp displacement at *
  rw [← di, gate, ← di (push (shear ..) _), gate, pad, pad]
  simpa only [anchor_zero] using h

end OAI.NumberTheory.Langlands.EN
