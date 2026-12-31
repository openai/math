module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Base
public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Interval
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PortObservation.PortObservationStage


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ExchangeMoments

open Analysis.AsymptoticField Set FrameRegistration Age
open scoped FastCol

variable [Scale]

/-! ## Age windows -/

abbrev lo (n : ℕ) := Age.dnN n 0.02
abbrev hi (n : ℕ) := Age.dnN n 0.055

theorem lo_zero : lo 0 = 0.02 := rfl
theorem hi_zero : hi 0 = 0.055 := rfl

theorem lo_succ (n) : lo (n + 1) = dn (lo n) := IV.Age.Clock.dnN_succ ..
theorem hi_succ (n) : hi (n + 1) = dn (hi n) := IV.Age.Clock.dnN_succ ..

theorem lo_col (n) : (lo n).col = C.dnN n 0.02 :=
  (projectsTo_dnN n (Hyper.projectsTo_ofScientific ..)).col

theorem hi_col (n) : (hi n).col = C.dnN n 0.055 :=
  (projectsTo_dnN n (Hyper.projectsTo_ofScientific ..)).col

theorem lo_window (n) : lo n ∈ window n :=
  (good.dnN_window ..).mpr ⟨by norm_num, by norm_num⟩

theorem hi_window (n) : hi n ∈ window n :=
  (good.dnN_window ..).mpr ⟨by norm_num, by norm_num⟩

theorem band_window (n) : Icc (lo n) (hi n) ⊆ window n :=
  fun _ ht => ⟨(lo_window n).1.trans ht.1, ht.2.trans_lt (hi_window n).2⟩

theorem lo_life (n) : lo n ∈ life :=
  good.window_lifespan n (lo_window n)

theorem hi_life (n) : hi n ∈ life :=
  good.window_lifespan n (hi_window n)

theorem band_life (n) : Icc (lo n) (hi n) ⊆ life :=
  (band_window n).trans (good.window_lifespan n)

theorem span (n) : Span (lo n) (hi n) :=
  ⟨(slow_of_life (lo_life n)).moderate, (slow_of_life (hi_life n)).moderate, by
    rw [lo_col, hi_col]
    exact C.good.dnN_strict n (by norm_num)⟩

theorem short (n) : Short (lo n) (hi n) := by
  have h0 := (span n).left.col_nonneg (lo_life n).1
  exact ⟨span n, (norm_mono (sub_nonneg.mpr (span n).pos.le)
    (sub_le_self _ h0)).trans (Age.slow_of_life (hi_life n)).norm_col⟩

theorem one_le_lo (n) : 1 ≤ lo (n + 1) := by
  rw [lo_succ]
  exact ((good.dn_lifespan _).mpr (lo_life n)).1

theorem dn_band (n) (t) :
    dn t ∈ Ico (lo (n + 1)) (hi (n + 1)) ↔ t ∈ Ico (lo n) (hi n) := by
  rw [lo_succ, hi_succ]
  exact and_congr good.dn_strict.le_iff_le good.dn_strict.lt_iff_lt

theorem up_band (n) (t) :
    up t ∈ Ico (lo n) (hi n) ↔ t ∈ Ico (lo (n + 1)) (hi (n + 1)) := by
  rw [← dn_band]
  simp only [good.dn_up]

/-! ## Silk in the windows -/

variable [Params]

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

def Band (n : ℕ) (g : Tm → Y) : Prop :=
  Silk (lo n) (hi n) rateGT g

def Ranges (g : Tm → Y) : Prop :=
  ∀ n, n ≤ Budget.width + 1 → Band n g

def Steady (g : Tm → 𝓡) : Prop :=
  ∀ n, n ≤ Budget.width + 1 → ∃ c, ∀ t ∈ Ico (lo n) (hi n), g t = c

/-- Smaller positive jets, useful when testing functions moving
with the pose (narrow jets in space). -/
def Still (g : Tm → Y) : Prop :=
  ∀ n, n ≤ Budget.width + 1 → Calm (lo n) (hi n) g

/-- From RC's charges on the aperture clock. -/
class Scores [Score] : Prop where
  H : Ranges Score.H
  dH : Ranges Score.H'
  J : Ranges Score.J

theorem tiny_band {n t} (ht : t ∈ Icc (lo n).col (hi n).col) :
    tiny (lo n) (hi n) rateGT t ≤ rateGT := by
  exact (short n).tiny_le rateGT_pos.le ht

section

variable {n : ℕ} {f g : Hyper ℝ → Y}

theorem band_of_trace {F : 𝓡 → Y} {s : Set 𝓡} {M : ℝ}
    (hs : Icc (lo n).col (hi n).col ⊆ s)
    (hp : ∀ t ∈ Ico (lo n) (hi n), F t.col = f t)
    (hr : RegularOn F s)
    (hj : ∀ t ∈ Ioo (lo n).col (hi n).col, JetBound {v | ‖v‖ ≤ rateGT} F t M) :
    Band n f :=
  (silkFee_mk (span n) hp (hr.ni.mono hs) (hr.mono (Ioo_subset_Icc_self.trans hs))
    (fun _ ht => (hj _ ht).mono_set
      (fun _ hv => le_trans hv (tiny_band (Ioo_subset_Icc_self ht))))).silk

theorem Band.silk (h : Band n f) : Silk (lo n) (hi n) rateGT f := h

theorem Band.const (c : Y) : Band n (fun _ => c) := Silk.const c

theorem Band.congr (h : Band n f) (he : EqOn g f (Ico (lo n) (hi n))) : Band n g :=
  h.silk.congr (span n) he

theorem Steady.ranges {g} (h : Steady g) : Ranges g := by
  intro n hn
  obtain ⟨c, hc⟩ := h n hn
  exact (Band.const c).congr (fun _ => hc _)

variable [ModelVectorSpace Y Y₀] {M : ℝ}

theorem SilkFee.down (h : SilkFee (lo (n + 1)) (hi (n + 1)) rateGT f M) :
    SilkFee (lo n) (hi n) rateGT (fun t => f (dn t)) M :=
  h.pull (span n) rateGT_pos.le dn C.dn (lo_succ n).symm (hi_succ n).symm
    good.dn_strict C.good.dn_strict (C.n ^ 2)⁻¹
    (by intros; unfold C.dn IV.Age.Clock.dn; ring) (fun hx => (projectsTo_dn hx.represents).col)

theorem SilkFee.up (h : SilkFee (lo n) (hi n) rateGT f M) :
    SilkFee (lo (n + 1)) (hi (n + 1)) rateGT (fun t => f (Age.up t)) M :=
  h.pull (span (n + 1)) rateGT_pos.le Age.up C.up
    (by rw [lo_succ]; exact good.up_dn _) (by rw [hi_succ]; exact good.up_dn _)
    good.up_strict C.good.up_strict (C.n ^ 2)
    (by intros; unfold C.up IV.Age.Clock.up; ring) (fun hx => (projectsTo_up hx.represents).col)

theorem Band.down (h : Band (n + 1) f) : Band n (fun t => f (dn t)) :=
  h.silk.choose_spec.down.silk

theorem Band.up (h : Band n f) : Band (n + 1) (fun t => f (Age.up t)) :=
  h.silk.choose_spec.up.silk

end

/-! ## Pose invoice -/

structure ShowFeed (f : Feed.X) : Prop where
  regular : Ranges f.1.2
  rate : Steady f.2.1.1
  pos : Ranges f.2.2.1
  quiet : Still f.2.2.1
  j : Ranges f.2.2.2.1

/-- Charges on the output of Pose. -/
structure Imprint (p : Bundle.X) : Prop where
  minus : Band 0 p.2.1.1
  rate : Steady p.1.1.1.2.1
  warp : Ranges p.1.1.1.2.2
  main : ShowFeed p.1.1.2
  pose n : n ≤ Budget.width + 1 →
    PortObservation.Veil (lo n) (hi n) p.1.2.1 p.1.1.2.2.2.2.1

/-- Transfer through Pose, on **values**; dots at relevant plays are
gotten later via closedness. -/
class Overprint [Ops] : Prop where
  show_pose (x : Input.X) : Ops.pose.Ok x →
    Ranges x.1 → Steady x.2.1 → Ranges x.2.2.1 → Imprint (Ops.pose.out x)

end StableCascade.ExchangeMoments

end

end OAI.MathematicalPhysics.NavierStokes
