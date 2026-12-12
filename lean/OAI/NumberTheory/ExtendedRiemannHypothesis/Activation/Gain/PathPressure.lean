module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Path
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Reindex

/-!
# Pressure cost of paths

Path steps (auxiliary masks), even in the presence of some parallel masks,
increase pressure by at least their dummy, at most their dummy plus their fee.
The dummy is shared across prices. This lets us compare pressures in the extended
system instead of the original, up to the path cost.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Path

/-! ### Gap arithmetic -/

private def Gap (d ε : ℝ) (a b : EReal) : Prop :=
  a + ↑d ≤ b ∧ b ≤ a + ↑d + ↑ε

private lemma Gap.refl {ε : ℝ} (h : 0 ≤ ε) (a : EReal) : Gap 0 ε a a := by
  rw [Gap, EReal.coe_zero, add_zero]
  exact ⟨le_rfl, le_add_of_nonneg_right (by exact_mod_cast h)⟩

private lemma Gap.trans {d ε d' ε' : ℝ} {a b c : EReal}
    (h : Gap d ε a b) (h' : Gap d' ε' b c) :
    Gap (d + d') (ε + ε') a c := by
  rw [Gap, EReal.coe_add, EReal.coe_add, ← add_assoc]
  refine ⟨(add_le_add_left h.1 _).trans h'.1, h'.2.trans ?_⟩
  exact (add_le_add_left (add_le_add_left h.2 _) _).trans_eq (by ac_rfl)

private lemma Gap.sub {d ε : ℝ} {a b : EReal}
    (h : Gap d ε a b) (c : EReal) :
    Gap d ε (a - c) (b - c) := by
  rw [Gap, sub_eq_add_neg, sub_eq_add_neg, add_right_comm a, add_right_comm (a + _)]
  exact ⟨add_le_add_left h.1 _, add_le_add_left h.2 _⟩

private lemma Gap.compare {d ε : ℝ} {a b a' b' C : EReal}
    (h : Gap d ε a b) (h' : Gap d ε a' b') (hb : b ≤ b' + C) :
    a ≤ a' + (↑ε + C) := by
  have : a + (d : EReal) ≤ a' + (↑ε + C) + (d : EReal) :=
    h.1.trans (hb.trans ((add_le_add_left h'.2 _).trans_eq (by ac_rfl)))
  simpa only [EReal.add_sub_cancel_right] using EReal.sub_le_of_le_add this

/-! ### Uniform cost -/

variable {R L X Y : Type} [CommRing R] [Finite L]
variable {K : Type} [Field K]

/-- Step cost sandwich. -/
private lemma mask_bound [Mask.Law] [Finite X] (T : Bose R L X) (P : Pricing R K)
    {t : ℝ} (ht : 0 < t) (M : Mask) {z : Signal R L X} {g : PL} {ε : ℝ}
    (hr : T.Read z g) (h : M.profile 0 < g 0)
    (bound : ∫ x, (M.profile x - g x)⁺ ∂bose t ≤ ε) :
    Gap (M.dummy t) ε (T.press P t) ((T.mask M z).press P t) := by
  have lo := Mask.Law.lower T P ht 1 M z
  have hi := Mask.Law.upper T P ht 1 M hr h
  rw [map_one] at lo hi
  exact ⟨lo, hi.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr bound) _)⟩

private lemma uniform [Mask.Law] [hx : Finite X] [hy : Finite Y]
    {t : ℝ} (ht : 0 < t) {T : Bose R L X} {U : Bose R L Y}
    {e : X → Y} {ε : ℝ} (path : T.Path U e ε) :
    ∃ d, ∀ {K : Type} [Field K] (P : Pricing R K),
      Gap d ε (T.press P t) (U.press P t) ∧
      ∀ {α : Type} [Finite α] (M : α → Mask) (x : α → Signal R L X),
        Gap d ε (T.normPress P t M x)
          (U.normPress P t M (fun i => Signal.rename e (x i))) := by
  revert hx hy
  induction path with
  | refl _ h =>
    intro _ _
    refine ⟨0, fun P => ⟨.refl h _, fun M x => ?_⟩⟩
    simp only [Signal.rename_id]
    exact .refl h _
  | @mask X T M z g ε hr h hb =>
    intro _ _
    refine ⟨M.dummy t, fun P => ⟨mask_bound T P ht M hr h (hb t ht), fun N x => ?_⟩⟩
    have hc := T.press_masks_mask_comm P ht 1 N x M z
    simp only [map_one] at hc
    simp only [normPress, map_one, ← hc]
    exact (mask_bound _ P ht M ((T.embeds_masks N x).read hr) h (hb t ht)).sub _
  | trans path _ ih ih' =>
    intro _ _
    have := path.finite
    obtain ⟨d, hd⟩ := ih
    obtain ⟨d', hd'⟩ := ih'
    refine ⟨d + d', fun P => ⟨(hd P).1.trans (hd' P).1, fun M x => ?_⟩⟩
    simp_rw [← Signal.rename_rename]
    exact ((hd P).2 M x).trans ((hd' P).2 M _)

variable [Mask.Law] [Finite X] [Finite Y] {α : Type} [Finite α]
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {ε t : ℝ}

/-- To bound the cost of a mask family, it suffices to bound the cost after a path of
auxiliary steps and add the path cost. -/
public lemma normPress_le (path : T.Path U e ε) (ht : 0 < t)
    {P : Pricing R K} {M : α → Mask} {x : α → Signal R L X} {C : EReal}
    (h : U.normPress P t M (fun i => Signal.rename e (x i)) ≤ U.press P t + C) :
    T.normPress P t M x ≤ T.press P t + (↑ε + C) := by
  obtain ⟨d, hd⟩ := uniform ht path
  exact ((hd P).2 M x).compare (hd P).1 h

/-- Likewise comparing two prices and two mask families. -/
public lemma compare (path : T.Path U e ε) (ht : 0 < t)
    {P Q : Pricing R K} {M N : α → Mask} {x : α → Signal R L X} {C : EReal}
    (h : U.normPress P t M (fun i => Signal.rename e (x i)) ≤
      U.normPress Q t N (fun i => Signal.rename e (x i)) + C) :
    T.normPress P t M x ≤ T.normPress Q t N x + (↑ε + C) := by
  obtain ⟨d, hd⟩ := uniform ht path
  exact ((hd P).2 M x).compare ((hd Q).2 N x) h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Path
