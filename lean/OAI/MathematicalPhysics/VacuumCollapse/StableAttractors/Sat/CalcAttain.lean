module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds

/-!
# Attaining power bounds

Compactness at the endpoint. In particular: if an internal quantity on a
Sat locus can achieve a lower bound of every exponent less than b, then it
can achieve a lower bound of exponent b (`Sat.attain_lo`); likewise for
upper bounds. Useful also to satisfy Sat conditions at exponent zero by
testing at positive or negative powers (`Sat.large_unit`, `Sat.small_unit`).

For the related principle for monads of standard filters see Calc.Spillover.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat

set_option autoImplicit false
public section
open scoped Tactic

section

variable {X : ℋ (Type*)} {E : ℋ (Type*)} [∀ [Cur], Norm E] {P : (ℋ X) → Prop}

-- Adapted from the Second quartic argument.

/-- Compactness on a Sat locus for a monotone family of conditions indexed by
accuracy ε. -/
theorem compact_eps (hp : Sat P) {Q : ℝ → (ℋ X) → Prop}
    (hs : ∀ e, Sat (Q e)) (hm : Monotone Q)
    (h : ∀ e, 0 < e → ∃ x : ℋ X, P x ∧ Q e x) :
    ∃ x : ℋ X, P x ∧ ∀ e, 0 < e → Q e x := by
  obtain ⟨x, hx, hq⟩ := hp.compact_nat_in (fun i => hs (1/(i+1))) (fun n => by
    obtain ⟨x, hx, hq⟩ := h (1/(n+1)) (by positivity)
    exact ⟨x, hx, fun i hi => hm (by gcongr) x hq⟩)
  refine ⟨x, hx, fun e he => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  exact hm hn.le x (hq n)

/-- On a Sat locus, a lower bound attainable up to arbitrarily small exponent
loss is attained. -/
theorem attain_lo (hp : Sat P) (K : Scale) (b : ℝ) (f : ℋ (X → E))
    (h : ∀ c, c < b → ∃ x : ℋ X, P x ∧ K.Lo c (f x)) :
    ∃ x : ℋ X, P x ∧ K.Lo b (f x) := by
  obtain ⟨x, hx, hlo⟩ := hp.compact_eps (Q := fun e x => K.Lo (b-e) (f x))
    (by intro; sati)
    (fun _ _ he _ hlo => hlo.mono (sub_le_sub_left he _))
    (fun _ he => h _ (sub_lt_self _ he))
  refine ⟨x, hx, .close (fun c hc => ?_)⟩
  simpa only [sub_sub_cancel] using hlo _ (sub_pos.mpr hc)

/-- Likewise for upper bounds. -/
theorem attain_bd (hp : Sat P) (K : Scale) (b : ℝ) (f : ℋ (X → E))
    (h : ∀ c, b < c → ∃ x : ℋ X, P x ∧ K.Bd c (f x)) :
    ∃ x : ℋ X, P x ∧ K.Bd b (f x) := by
  obtain ⟨x, hx, hbd⟩ := hp.compact_eps (Q := fun e x => K.Bd (b+e) (f x))
    (by intro; sati)
    (fun _ _ he _ hbd => hbd.mono (add_le_add_right he _))
    (fun _ he => h _ (lt_add_of_pos_right _ he))
  refine ⟨x, hx, .close (fun c hc => ?_)⟩
  simpa only [add_sub_cancel] using hbd _ (sub_pos.mpr hc)

end

variable {P : (ℋ ℝ) → Prop}

/-- To satisfy a Sat condition by a positive scalar of exponent zero,
test at negative powers. -/
theorem small_unit (hp : Sat P) (K : Scale)
    (h : ∀ a : ℝ, a < 0 → P (K.val ^ a)) :
    ∃ δ : ℋ ℝ, K.Lo 0 δ ∧ Ev (0 < δ ∧ δ ≤ 1) ∧ P δ := by
  have hs : Sat fun δ : ℋ ℝ => Ev (0 < δ ∧ δ ≤ 1) ∧ P δ := by sati
  obtain ⟨δ, hh, hlo⟩ := hs.attain_lo K 0 id (fun a ha => by
    refine ⟨_, ⟨Ev.all ?_, h a ha⟩, (K.pow_mag a).lo⟩
    exact ⟨Real.rpow_pos_of_pos K.pos _, Real.rpow_le_one_of_one_le_of_nonpos K.one_lt.le ha.le⟩)
  exact ⟨δ, hlo, hh⟩

/-- Likewise, testing at positive powers. -/
theorem large_unit (hp : Sat P) (K : Scale)
    (h : ∀ a : ℝ, 0 < a → P (K.val ^ a)) :
    ∃ r : ℋ ℝ, K.Bd 0 r ∧ Ev (1 ≤ r) ∧ P r := by
  have hs : Sat fun r : ℋ ℝ => Ev (1 ≤ r) ∧ P r := by sati
  obtain ⟨r, hh, hbd⟩ := hs.attain_bd K 0 id (fun a ha =>
    ⟨_, ⟨Ev.all (Real.one_le_rpow K.one_lt.le ha.le), h a ha⟩, (K.pow_mag a).bd⟩)
  exact ⟨r, hbd, hh⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat
