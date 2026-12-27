module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.DecayExp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Constructing smooth seams

Raw and balanced constructors, decay in raw units, multiplication by a smooth time
window. Also the characterization of `Smooth` on compact profiles by ordinary fibre
smoothness (`Profile.Smooth.contDiff`, `.of_compact`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open scoped ContDiff
open P1

variable {a : ℝ}

namespace Profile

private lemma finite_range_raw {f : TimeAxis → ℝ} {F : Level}
    (h : Function.FactorsThrough f F.resTime) :
    (Set.range (fun g t => f ⟨t, g⟩)).Finite := by
  refine (Set.finite_range (fun g t => f (F.liftTime ⟨t, g⟩))).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨F.res g, funext fun _ => h (F.resTime_liftTime _)⟩

private lemma compact_raw_decay {f : TimeAxis → ℝ}
    (hl : ∃ F : Level, Function.FactorsThrough f F.resTime)
    (hs : ∀ g, ContDiff ℝ ∞ (fun t => f ⟨t, g⟩))
    (hc : ∃ L, ∀ z, f z ≠ 0 → |z.t| ≤ L) (a : ℝ) :
    P1.HasDecay a (fun g t => f ⟨t, g⟩) := by
  obtain ⟨F, hl⟩ := hl
  obtain ⟨L, hc⟩ := hc
  refine .of_compact (finite_range_raw hl) hs (fun g => ?_)
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun _ ht => abs_le.mp (hc _ ht))

def rawFibers (p : Profile) (g : GQ) (t : ℝ) : ℝ := p ⟨t, g⟩

private lemma decay_exp_half {u : GQ → ℝ → ℝ} (h : P1.HasDecay a u)
    {c b : ℝ} (hc : |c| = 1 / 2) (hb : b = a - 1 / 2) :
    P1.HasDecay b ((fun _ t => Real.exp (c * t)) * u) ∧
    ∀ k, P1.decayNorm b k ((fun _ t => Real.exp (c * t)) * u) ≤
      3 ^ k * P1.decayNorm a k u := by
  have : b = -|c| + a := by rw [hc, hb]; ring
  rw [this]
  refine ⟨(P1.HasDecay.exp c).mul h, fun k => ((P1.HasDecay.exp c).norm_mul h k).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (P1.decayNorm_nonneg ..)
  refine (mul_le_mul_of_nonneg_left (P1.HasDecay.norm_exp c k) (by positivity)).trans ?_
  rw [← mul_pow, hc]
  norm_num

private lemma signal_eq (p : Profile) :
    p.signal = (fun _ t => Real.exp (1 / 2 * t)) * p.rawFibers := by
  ext g t
  change Real.exp (t / 2) * _ = Real.exp (1 / 2 * t) * _
  rw [show 1 / 2 * t = t / 2 by ring]
  rfl

lemma rawFibers_eq (p : Profile) :
    p.rawFibers = (fun _ t => Real.exp (-(1 / 2) * t)) * p.signal := by
  ext g t
  rw [signal_eq]
  simp [← mul_assoc, ← Real.exp_add]

variable {p : Profile}

lemma HasDecay.of_raw (h : P1.HasDecay (a + 1 / 2) p.rawFibers) : p.HasDecay a := by
  rw [HasDecay, signal_eq]
  exact (decay_exp_half h (by norm_num) (by ring)).1

lemma decayNorm_le_raw (h : P1.HasDecay (a + 1 / 2) p.rawFibers) (k : ℕ) :
    p.decayNorm a k ≤ 3 ^ k * P1.decayNorm (a + 1 / 2) k p.rawFibers := by
  rw [decayNorm, signal_eq]
  exact (decay_exp_half h (by norm_num) (by ring)).2 k

lemma HasDecay.rawFibers (h : p.HasDecay a) : P1.HasDecay (a - 1 / 2) p.rawFibers := by
  rw [rawFibers_eq]
  exact (decay_exp_half h.decay (by norm_num) rfl).1

lemma HasDecay.norm_rawFibers (h : p.HasDecay a) (k : ℕ) :
    P1.decayNorm (a - 1 / 2) k p.rawFibers ≤ 3 ^ k * p.decayNorm a k := by
  rw [rawFibers_eq]
  exact (decay_exp_half h.decay (by norm_num) rfl).2 k

lemma Smooth.contDiff (hp : p.Smooth) (g : GQ) : ContDiff ℝ ∞ (fun t => p ⟨t, g⟩) :=
  (hp.hasDecay le_rfl).rawFibers.smooth g

lemma HasDecay.of_compact (hc : p.Compact)
    (h : ∀ g, ContDiff ℝ ∞ (fun t => p ⟨t, g⟩)) : p.HasDecay a :=
  of_raw (compact_raw_decay p.level' h hc _)

lemma Smooth.of_compact (hc : p.Compact)
    (h : ∀ g, ContDiff ℝ ∞ (fun t => p ⟨t, g⟩)) : p.Smooth :=
  ⟨1, by norm_num, .of_compact hc h⟩

lemma Smooth.hasDecay_of_compact (hp : p.Smooth) (hc : p.Compact) (a : ℝ) : p.HasDecay a :=
  .of_compact hc hp.contDiff

lemma Smooth.continuous (hp : p.Smooth) : Continuous p := by
  obtain ⟨F, hF⟩ := p.level
  apply continuous_iff_continuousAt.mpr
  intro x
  have ha : Continuous (fun z : TimeAxis => p ⟨z.t, x.g⟩) :=
    (hp.contDiff x.g).continuous.comp TimeType.continuous_t
  apply ha.continuousAt.congr_of_eventuallyEq
  filter_upwards [(F.continuous_res.comp TimeType.continuous_g).continuousAt
    ((isOpen_discrete {F.res x.g}).mem_nhds rfl)] with y hy
  exact hF (TimeType.ext rfl hy)

end Profile

namespace Seam

lemma continuous (p : Seam) : Continuous (fun z => p z) := p.smooth.continuous

/-- Seam constructor from raw thicknesses and a decay bound on their balanced signal. -/
def ofRaw (f : TimeAxis → ℝ)
    (hl : ∃ F : Level, Function.FactorsThrough f F.resTime)
    (hd : ∃ a > 1 / 2, P1.HasDecay a (fun g t => Real.exp (t / 2) * f ⟨t, g⟩)) : Seam where
  toFun := f
  level' := hl
  meas := by
    obtain ⟨_, _, h⟩ := hd
    intro g
    have he : (fun t => f ⟨t, g⟩) = fun t =>
        (Real.exp (t / 2) * f ⟨t, g⟩) / Real.exp (t / 2) := by
      ext t
      rw [mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
    rw [he]
    exact (h.smooth g).continuous.measurable.div (by fun_prop)
  tail := by
    obtain ⟨a, ha, h⟩ := hd
    exact ⟨a, ha, _, fun z => h.le_norm_zero z.g z.t⟩
  smooth := hd

@[simp] lemma ofRaw_apply (f : TimeAxis → ℝ) (hl hd z) : ofRaw f hl hd z = f z := rfl

def ofCompact (f : TimeAxis → ℝ)
    (hl : ∃ F : Level, Function.FactorsThrough f F.resTime)
    (hs : ∀ g, ContDiff ℝ ∞ (fun t => f ⟨t, g⟩))
    (hc : ∃ L, ∀ z, f z ≠ 0 → |z.t| ≤ L) : Seam where
  toFun := f
  level' := hl
  meas g := (hs g).continuous.measurable
  tail := by
    have h := Profile.compact_raw_decay hl hs hc 0
    refine .of_compact hc ⟨P1.decayNorm 0 0 (fun g t => f ⟨t, g⟩), fun z => ?_⟩
    simpa using h.le_norm_zero z.g z.t
  smooth := .of_compact hc hs

@[simp] lemma ofCompact_apply (f : TimeAxis → ℝ) (hl hs hc z) :
    ofCompact f hl hs hc z = f z := rfl

lemma compact_ofCompact (f : TimeAxis → ℝ) (hl hs hc) :
    (ofCompact f hl hs hc).Compact := hc

/-- Construct from balanced signals. -/
def ofSignal (f : GQ → ℝ → ℝ)
    (hl : ∃ F : Level, Function.FactorsThrough f F.res)
    (hd : ∃ a > 1 / 2, P1.HasDecay a f) : Seam :=
  ofRaw (fun z => Real.exp (-(z.t / 2)) * f z.g z.t)
    (by
      obtain ⟨F, hl⟩ := hl
      refine ⟨F, fun x y h => ?_⟩
      have ht : x.t = y.t := by simpa using congrArg TimeType.t h
      have hg : f x.g = f y.g := hl (congrArg TimeType.g h)
      dsimp only
      rw [ht, hg])
    (by simpa [← mul_assoc, ← Real.exp_add] using hd)

@[simp] lemma ofSignal_apply (f : GQ → ℝ → ℝ) (hl hd z) :
    ofSignal f hl hd z = Real.exp (-(z.t / 2)) * f z.g z.t := rfl

@[simp] lemma signal_ofSignal (f : GQ → ℝ → ℝ) (hl hd) :
    (ofSignal f hl hd).signal = f := by
  ext
  simp [Profile.signal, Profile.bal, ← mul_assoc, ← Real.exp_add]

lemma atLevel_ofSignal {f : GQ → ℝ → ℝ} {hl hd} {F : Level}
    (h : Function.FactorsThrough f F.res) : (ofSignal f hl hd).AtLevel F := by
  intro x y he
  have ht : x.t = y.t := by simpa using congrArg TimeType.t he
  have hg : f x.g = f y.g := h (congrArg TimeType.g he)
  rw [ofSignal_apply, ofSignal_apply, ht, hg]

end Seam

namespace Seam

/-- Multiply by a smooth time window with bounded derivatives. -/
def win (p : Seam) (w : ℝ → ℝ)
    (hw : P1.HasDecay 0 (fun _ : Unit => w)) : Seam :=
  ofRaw (fun z => w z.t * p z)
    (by
      obtain ⟨F, hf⟩ := p.level
      exact ⟨F, fun x y he => congrArg₂ _ (congrArg w
        (by simpa using congrArg TimeType.t he)) (hf he)⟩)
    (by
      obtain ⟨a, ha, h⟩ := p.smooth
      refine ⟨a, ha, ?_⟩
      have := (hw.reindex (fun _ : GQ => ())).mul h.decay
      rw [zero_add] at this
      simp_rw [show ∀ g t, Real.exp (t / 2) * (w t * p ⟨t, g⟩) = w t * p.signal g t from
        fun _ _ => mul_left_comm ..]
      exact this)

@[simp] lemma win_apply (p : Seam) (w : ℝ → ℝ) (hw z) : p.win w hw z = w z.t * p z := rfl

lemma atLevel_win {p : Seam} {F : Level} (hp : p.AtLevel F) (w : ℝ → ℝ) (hw) :
    (p.win w hw).AtLevel F := by
  intro x y h
  have : x.t = y.t := by simpa using congrArg TimeType.t h
  rw [win_apply, win_apply, this, hp h]

lemma signal_win (p : Seam) (w : ℝ → ℝ) (hw) :
    (p.win w hw).signal = (fun _ => w) * p.signal := by
  ext
  exact mul_left_comm ..

lemma hasDecay_win {p : Seam} (hp : p.HasDecay a) (w : ℝ → ℝ) (hw) :
    (p.win w hw).HasDecay a := by
  rw [Profile.HasDecay, signal_win]
  simpa only [zero_add] using (hw.reindex (fun _ : GQ => ())).mul hp.decay

lemma decayNorm_win {p : Seam} (hp : p.HasDecay a) (w : ℝ → ℝ) (hw) (k : ℕ) :
    (p.win w hw).decayNorm a k ≤
      2 ^ k * P1.decayNorm 0 k (fun _ : Unit => w) * p.decayNorm a k := by
  rw [Profile.decayNorm, signal_win]
  have h := (hw.reindex (fun _ : GQ => ())).norm_mul hp.decay k
  rw [zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hw.norm_reindex (fun _ => ()) k) (by positivity))
    (decayNorm_nonneg ..))

end Seam

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
