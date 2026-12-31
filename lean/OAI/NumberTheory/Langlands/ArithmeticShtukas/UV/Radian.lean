module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Torch

/-!
# UV yaw latch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Supply Emission Cuisine Tide Filter
open scoped Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {T : Theme I} {x : Years K T}

/-- One rational positive yaw latch at a unary palette.
The latch will turn a point-lit horizontal campaign into
an effective recipe at widths strictly through the bay. -/
structure Radian (x : Years K T) where
  t : XP.Narrow x
  a : ℚ
  b : ℚ
  cents : ℝ

namespace Radian

variable (r : Radian x)

def duo (F : Face) (m : T.Records) : Duplex (x.lamp m) ℚ :=
  XP.Torches.duo r.t F r.a m

def plate (m : T.Records) : Plate (x.lamp m) :=
  fun i => (r.t i).cut (m i) r.b false

variable {F : Face}

/-- Eligibility, without requiring `Tide.Primed` at this level. -/
structure OK (U : UFrame I) (m : T.Records) (p : x.Buttons) (σ : Bay F) (d : ℕ) :
    Prop where
  pos : 0 < r.b
  rat : r.b / (r.a : ℝ) ≤ σ.bound
  lit : XP.Torches.LitUp r.t U F r.a m d
  joins : ∀ᶠ i in U.f, (r.t i).Joins F (m i) (p i)
  fee {w A n} : σ.Wide w → OrdMark (m.station U F) w A n →
    Tendsto (plateQuote (m.station U F) ⊤ (r.plate m) A n) U.f (𝓝 r.cents)

lemma live_of_ratio {σ : Bay F} (s : σ.Sound) {a b : ℚ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : b / (a : ℝ) ≤ σ.bound) {w : Qty} (hw : σ.Wide w) :
    XP.Live F a w b := by
  refine ⟨hw.1, hb, ?_⟩
  have k : (b : ℝ) ≤ (a : ℝ) * w σ.hub :=
    (div_le_iff₀' (by exact_mod_cast ha : 0 < (a : ℝ))).mp (h.trans hw.2.le)
  have k' : b ≤ a * w σ.hub := by exact_mod_cast k
  exact k'.trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := w) (fun c _ => hw.1.nonneg c) s.mem) ha.le)

lemma OK.live {r : Radian x} {U m p} {σ : Bay F} {d}
    (h : r.OK U m p σ d) (s : σ.Sound)
    {w} (hw : σ.Wide w) : XP.Live F r.a w r.b :=
  live_of_ratio s h.lit.pos h.pos.le h.rat hw

end Radian

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
