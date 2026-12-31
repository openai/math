module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge
public import OAI.NumberTheory.Langlands.GField.Toll
public import OAI.NumberTheory.Langlands.GField.Qi
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin.Purse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

/-!
# Coarse mask budget

Guard for splitting a seam in two by finite color. For use in ENV.
Fees in durations, not valuation units. Constants are loose here. A different,
asymmetric estimate for the Kummer product will use a sharp leading term.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

@[expose] def Seam.QiColor (e : Seam K) : Prop :=
  ∃ σ, e.MonoHue GField.qi σ

/-- Explicit budget (no waiver at infinity). -/
def maskPin (F : GField) (b : ℝ) : Pin :=
  Pin.purse (fun p => 4*b * (logPrime p * F.toll p)) (by
    filter_upwards [F.eventually_toll] with _ hp; simp [hp]) (8*b)

lemma maskPin_finite (F : GField) (b : ℝ) {x : PinPoint} {v}
    (hx : x.rational = .finite v) :
    maskPin F b x = 4*b * (logPrime v.p * F.toll v.p) :=
  Pin.purse_finite _ _ _ hx

lemma maskPin_infinite (F : GField) (b : ℝ) {x : PinPoint} {v}
    (hx : x.rational = .infinite v) :
    maskPin F b x = 8*b :=
  Pin.purse_infinite _ _ _ hx

lemma maskPin_nonneg (F : GField) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ maskPin F b := by
  refine Pin.purse_nonneg _ _ _ (fun p => ?_) (by positivity)
  have hp : 0 < logPrime p := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  have := F.toll_nonneg p
  positivity

structure MaskCost (e : Seam K) (F : GField) (b : ℝ) (g : Pin) : Prop where
  nonneg : 0 ≤ g
  finite {x : PinPoint} {v} : x.rational = .finite v →
    4*b * (logPrime v.p * F.toll v.p) ≤ g x
  infinite : (∀ {x : PinPoint} {v}, x.rational = .infinite v → 8*b ≤ g x) ∨
    (GField.qi ≤ F ∧ e.QiColor)

lemma maskCost_maskPin (e : Seam K) (F : GField) {b : ℝ} (hb : 0 ≤ b) :
    MaskCost e F b (maskPin F b) where
  nonneg := maskPin_nonneg F hb
  finite h := (maskPin_finite F b h).ge
  infinite := Or.inl fun h => (maskPin_infinite F b h).ge

variable [MeasurableSpace K] [BorelSpace K] {R : Type} [Ring R]

structure MaskCostly (A : Fabric R (Paint K)) : Prop where
  guard {i j : ℕ} (hij : i ≠ j) {e : Seam K} {l h b : ℝ} (he : e.Sash l h b)
    (F : GField) (S : Set F.G) {g : Pin} (hg : MaskCost e F b g) :
    A.Guard {seam i j (e.tint (F.rgb S)), seam i j (e.tint (F.rgb S)ᶜ)}
      (mark i (Pole.pin K g))

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
