module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgePulse

/-!
# Pixel: split pulse estimates

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]


variable {P F G : Profile K} {l : LieQuotient K} {A H L r : ℝ} {Y : Pin}

lemma web_bound (f : Gentle F) :
    ∀ᶠ l : LieQuotient K in atTop, ∀ᶠ a : ℝ in atTop, Bound l a a a F := by
  filter_upwards [f.eventually] with l g
  obtain ⟨_,_,_,h⟩ := g
  filter_upwards [eventually_ge_atTop _,eventually_ge_atTop _,eventually_ge_atTop _] with a x y z
  exact h.mono x y z

/-- Pointwise rather than topological separation. -/
def Dry (F G : Profile K) : Prop := ∀ z, 0 < F z → ¬ 0 < G z

lemma Dry.smul (d : Dry F G) (a b : ℝ≥0) : Dry (a • F) (b • G) :=
  fun _ h g => d _ (pos_of_mul_pos_right h a.coe_nonneg) (pos_of_mul_pos_right g b.coe_nonneg)

lemma Dry.inf (d : Dry F G) : F ⊓ G = 0 := by
  ext z
  exact le_antisymm (not_lt.mp fun p => d z (lt_min_iff.mp p).1 (lt_min_iff.mp p).2)
    (Profile.nonneg_apply ..)

lemma halves : (1/2 : ℝ≥0) + 1/2 = 1 := by norm_num


def PairBill (F G : Profile K) (Y : Pin) : Prop :=
  Shield ((2 : ℝ≥0) • F) ((2 : ℝ≥0) • G) Y

lemma pulseWeb {a b : ℝ≥0}
    (p : Gentle P) (f : Gentle F) (g : Gentle G) (d : Dry F G) (y : 0 ≤ Y)
    (h : Shield F G Y) (ab : a + b = 1) (R : Rates K) :
    ∃ r, R.catalog.PulseGuard (P + a • F, 0) (P + b • G, 0)
      (P, Pi.single true (Pole.pin K Y)) r := by
  obtain ⟨_,u,v,w⟩ := ((web_bound p).and ((web_bound f).and (web_bound g))).exists
  obtain ⟨_,u,v,w⟩ := (u.and (v.and w)).exists
  exact ⟨_,Rates.pulse_split_bound ab u v w d.inf y h le_rfl⟩

lemma PairBill.web (h : PairBill F G Y)
    (p : Gentle P) (f : Gentle F) (g : Gentle G) (d : Dry F G) (y : 0 ≤ Y) (R : Rates K) :
    ∃ r, R.catalog.PulseGuard (P + F, 0) (P + G, 0)
      (P, Pi.single true (Pole.pin K Y)) r := by
  simpa [smul_smul] using pulseWeb p (f.smul _) (g.smul _) (d.smul _ _) y h halves R


lemma pulse_inv {a b : ℝ≥0}
    (f : Gentle F) (g : Gentle G) (d : Dry F G) (y : 0 ≤ Y)
    (h : Shield (a⁻¹ • F) (b⁻¹ • G) Y)
    (ha : 0 < a) (hb : 0 < b) (ab : a + b = 1) (R : Rates K) :
    ∃ r, R.catalog.PulseGuard (F, 0) (G, 0) (0, Pi.single true (Pole.pin K Y)) r := by
  simpa [smul_smul,ha.ne',hb.ne'] using
    pulseWeb Gentle.zero (f.smul _) (g.smul _) (d.smul _ _) y h ab R

lemma PairBill.fork {R : Rates K} (h : PairBill F G Y)
    (f : Bound l A H L F) (g : Bound l A H L G) (d : Dry F G) (y : 0 ≤ Y)
    (u : R.toll l A (2*H) L + Pin.width Y ≤ r) :
    R.catalog.PulseGuard (F, 0) (G, 0) (0, Pi.single true (Pole.pin K Y)) r := by
  simpa [smul_smul] using Rates.pulse_split_bound (R := R) (r := r) halves
    (Bound.zero l f.one_le le_rfl f.one_le_lip)
    (f.smul _) (g.smul _) (d.smul _ _).inf y h (by simpa using u)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
