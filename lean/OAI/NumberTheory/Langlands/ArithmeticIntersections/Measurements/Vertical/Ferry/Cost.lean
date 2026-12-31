module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Sale.Operations

/-!
# Absorption and robust price comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L M : Type}

variable [Finite L] [Finite M]
variable {c : LocalScene p N} {S : Sale o c.s p N L}
variable {z z' x x' y : Probe c.D.data L} {d d' : ℝ}

namespace Compares

lemma of_le (h : z ≤ x.shift d) : Compares c S z x d := by
  intro _ _ g _ _ _ _ _ _ r
  rw [← Probe.mul_shift, ← Probe.pull_shift]
  exact mul_le_mul' le_rfl (Probe.pull_mono g h)

lemma mono (h : Compares c S z x d) (hd : d ≤ d') : Compares c S z x d' :=
  fun _ _ g _ hg hs hp _ hu =>
    (h g hg hs hp hu).trans (Probe.shift_mono le_rfl (by exact_mod_cast hd))

lemma trans (h : Compares c S z x d) (k : Compares c S x y d') :
    Compares c S z y (d + d') := by
  intro _ _ g _ hg hs hp _ hu r
  rw [EReal.coe_add]
  exact Probe.le_shift_trans (h g hg hs hp hu) (k g hg hs hp hu)

lemma mul_right (h : Compares c S z x d) (y) : Compares c S (z * y) (x * y) d := by
  intro _ _ g _ hg hs hp _ hu r
  rw [Probe.pull_mul, Probe.pull_mul, ← mul_assoc, ← mul_assoc, ← Probe.shift_mul]
  exact mul_le_mul' (h g hg hs hp hu) le_rfl

lemma mul (h : Compares c S z x d) (k : Compares c S z' x' d') :
    Compares c S (z * z') (x * x') (d + d') := by
  refine (h.mul_right _).trans ?_
  rw [mul_comm, mul_comm x]
  exact k.mul_right _

lemma pull (h : Compares c S z x d) (g : M → L) :
    Compares c (S.pull g) (z.pull g) (x.pull g) d := by
  intro _ _ f _ hg hs hp _ hu
  rw [Sale.kit_pull, ← Kit.pull_comp] at hs
  simpa only [Stamp.pull_comp, Probe.pull_comp, Sale.pull] using h (g ∘ f) hg hs hp hu

variable [Process] [Helpers]

lemma standalone (h : Compares c S z x d) :
    landed c S * z ≤ (landed c S * x).shift d := by
  have h' := h id (S.kit_good _) (by simp) (S.good.paginated _) Extra.one
  dsimp only at h'
  rw [show S.pin.pull id = S.pin from rfl, Probe.pull_id, Probe.pull_id,
    bill_same (S.kit_good _) ((S.legal _).pair Stamp.legal_one) (.pair_one _)] at h'
  simp only [landed, Probe.shift_mul, Probe.shift_shift]
  rw [add_comm, ← Probe.shift_shift]
  exact Probe.shift_mono h' le_rfl

end Compares

lemma Absorbs.standalone [Process] [Helpers] (h : Absorbs c S z d) :
    landed c S * z ≤ (landed c S).shift d := by
  simpa only [mul_one] using Compares.standalone h

/-- Testing comparisons by *prices* in *literal* contexts. -/
lemma compares_iff :
    Compares c S z x d ↔
      ∀ ⦃M : Type⦄ [Finite M] (g : M → L) (P : Page c.s p N M), P.Good →
        (S.page.pull g).Sub P → ∀ U, Extra o P.osc U → ∀ b,
        let r := total c (c.D.ofTrial b) (P.kit c.frame) ((S.pin.pull g).pair U)
        (r * z.pull g).price ≤ (r * x.pull g).price + d := by
  constructor
  · intro h _ _ g P hp hs U hu b
    dsimp only [total]
    have hs' := hs.kit c.frame
    rw [Page.kit_pull] at hs'
    rw [mul_assoc, mul_assoc, ← Probe.price_shift, ← Probe.mul_shift]
    exact Probe.price_mono (mul_le_mul' le_rfl (h g (hp.kit _) hs' (hp.paginated _) hu))
  · intro h M _ g H hg hs hp U hu
    obtain ⟨P,hg',hs',rfl⟩ := Page.extension (S.good.pull g)
      (by rw [Page.kit_pull]; exact hs) hg hp
    dsimp only
    refine c.D.le_iff.mpr fun b => ?_
    rw [mul_comm _ (c.D.ofTrial b), Probe.shift_mul, mul_comm _ (c.D.ofTrial b),
      Probe.price_shift, ← mul_assoc, ← mul_assoc]
    exact h g P hg' hs' U hu b

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
