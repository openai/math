module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Basic
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Stage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Transit
public import OAI.Analysis.AsymptoticField.ValuationHistory.Definition
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Forecast

Uniform format for journey climate parameters. Histories are only read on the
half-open leg; pose parameters include the velocity of the chart of this group.
The affine stage simply rearranges to this format and fills in defaults.
Writing this as a homogeneous linear operation with a slot for a scale lets
us process the value (scale 1) and tangent (scale 0) together. The raw version
repeats the layout with genuine real-valued histories.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RegularStages.Arrow

open Analysis.AsymptoticField
open scoped FastCol

variable [Scale] {A B : VS}

/-- Run a linear function with one scalar input fixed to one.
Useful for rearrangements with constant slots. -/
def aff (f : 𝓡 × A.X → B.X) : A ⇝ B where
  Ok _ := True
  out x := f (1, x)
  push _ y := f (0, y)

variable {f : 𝓡 × A.X → B.X}

lemma Lin.reg_aff (h : Lin (VS.r ×ₚ A) B f 1) : (aff f).Reg 1 :=
  ((h.reg.comp ((reg_const 1).prod reg_id)).mono (one_mul _).le).withGate _
    (fun _ => ⟨⟨trivial, trivial⟩, trivial⟩) (fun _ _ => trivial)

lemma Lin.lip_aff (h : Lin (VS.r ×ₚ A) B f 1) (x y) :
    ‖f (1, x) - f (1, y)‖ ≤ ‖x - y‖ := by
  rw [← h.sub]
  have z : ‖(1 : 𝓡) - 1‖ ≤ ‖x - y‖ := by simp
  exact (h.le _).trans (max_le z le_rfl)

end StableCascade.RegularStages.Arrow

namespace StableCascade.CascadeTransport

open Analysis.AsymptoticField RegularStages CapsuleExposure
open scoped FastCol

export FrameRegistration (Sim)

section

/-- Rate excess and the two similarities (group, main). -/
abbrev Vapor (R : Type) := R × Sim R × Sim R

abbrev ident {R : Type} [Zero R] [One R] : Sim R := (0, 1, 0)
abbrev calm {R : Type} [Zero R] [One R] : Vapor R := (0, ident, ident)

variable [Scale] [Params]

abbrev sim := FrameRegistration.lookChart

def vapor (w : Steam.X) (t : Hyper ℝ) : Vapor 𝓡 :=
  (w.1 t, sim w.2.1 t, sim w.2.2 t)

abbrev margin : ℝ := Real.exp (-0.2 * Expo.visc)

/-- Near nominal vapor on the leg. -/
def Warm (l : Leg) (w : Steam.X) : Prop :=
  ∀ t ∈ l.active, ‖vapor w t - calm‖ ≤ margin

/-- Steam, group pose speed, landing normalization, raw regular and Main proxy. -/
abbrev Forecast := Steam ×ₚ FrameRegistration.Chart ×ₚ VS.r ×ₚ FrameRegistration.Jet ×ₚ Fax

def defaultChart (k : 𝓡) : FrameRegistration.Chart.X := (0, .const k, 0)

def prepare (k : 𝓡) : (l : Leg) → (Climate l).X → Forecast.X
  | .arrive => fun c => ((0, defaultChart k, defaultChart k), 0, k, c, 0)
  | .toMain => fun c => ((c.1.2, c.2.1.1, defaultChart k), c.2.1.2, c.2.2, c.1.1, 0)
  | .sail => fun c => ((c.1.2, defaultChart k, defaultChart k), 0, k, c.1.1, 0)
  | .issue => fun c => ((c.1.1.2, c.1.2.1.1, c.1.2.2), c.1.2.1.2, k, c.1.1.1, c.2)

/-- Put climate parameters in uniform format, filling in defaults. -/
def forecast (l : Leg) : Climate l ⇝ Forecast :=
  .aff fun x => prepare x.1 l x.2

def steam (l : Leg) : Climate l ⇝ Steam :=
  .aff fun x => (prepare x.1 l x.2).1

namespace Raw

abbrev Steam := FrameRegistration.Raw.Rate × FrameRegistration.Raw.Chart × FrameRegistration.Raw.Chart

abbrev sim := FrameRegistration.Raw.lookChart

def vapor (w : Steam) (t : ℝ) : Vapor ℝ :=
  (w.1 t, sim w.2.1 t, sim w.2.2 t)

abbrev Forecast (i : ℕ) := Steam × FrameRegistration.Raw.Chart ×
    ℝ × FrameRegistration.Raw.Jet × Fax.raw i

def defaultChart (k : ℝ) : FrameRegistration.Raw.Chart := (0, .const k, 0)

def prepare {i : ℕ} (k : ℝ) : (l : Leg) → (Climate l).raw i → Forecast i
  | .arrive => fun c => ((0, defaultChart k, defaultChart k), 0, k, c, 0)
  | .toMain => fun c => ((c.1.2, c.2.1.1, defaultChart k), c.2.1.2, c.2.2, c.1.1, 0)
  | .sail => fun c => ((c.1.2, defaultChart k, defaultChart k), 0, k, c.1.1, 0)
  | .issue => fun c => ((c.1.1.2, c.1.2.1.1, c.1.2.2), c.1.2.1.2, k, c.1.1.1, c.2)

omit [Scale] [Params]

lemma isCad_sim (w) : IsCad (sim w) :=
  w.1.isCad.prod (w.2.1.isCad.prod w.2.2.isCad)

lemma isCad_vapor (w) : IsCad (vapor w) :=
  w.1.isCad.prod ((isCad_sim _).prod (isCad_sim _))

lemma sim_norm (w t) : ‖sim w t‖ ≤ ‖w‖ :=
  max_le_max (w.1.norm_apply_le t) (max_le_max (w.2.1.norm_apply_le t) (w.2.2.norm_apply_le t))

lemma vapor_norm (w t) : ‖vapor w t‖ ≤ ‖w‖ :=
  max_le_max (w.1.norm_apply_le t) (max_le_max (sim_norm ..) (sim_norm ..))

end Raw

end

variable [Scale]

section
variable [Params]

open RegularStages.Arrow

lemma prepare_lin (l) : Lin (VS.r ×ₚ Climate l) Forecast (fun x => prepare x.1 l x.2) 1 := by
  have rate : Lin VS.r FrameRegistration.Rate MCad.const 1 :=
    let f : 𝓡 →ₗᵢ[𝓡] MCad 𝓡 := MCad.constₗᵢ
    ⟨le_rfl, MCad.ni_const, by simp, map_add f, map_smul f⟩
  have k := (Lin.wire (VS.r ×ₚ Climate l)).fst
  have i := (Lin.wire (VS.r ×ₚ Climate l)).snd
  have d := k.through (show Lin _ FrameRegistration.Chart defaultChart 1 from
    .pair .zero (.pair rate .zero))
  cases l
  · exact .pair (.pair .zero (.pair d d))
      (.pair .zero (.pair k (.pair i .zero)))
  · exact .pair (.pair i.fst.snd (.pair i.snd.fst.fst d))
      (.pair i.snd.fst.snd (.pair i.snd.snd (.pair i.fst.fst .zero)))
  · exact .pair (.pair i.fst.snd (.pair d d))
      (.pair .zero (.pair k (.pair i.fst.fst .zero)))
  · exact .pair (.pair i.fst.fst.snd (.pair i.fst.snd.fst.fst i.fst.snd.snd))
      (.pair i.fst.snd.fst.snd (.pair k (.pair i.fst.fst.fst i.snd)))

lemma steam_reg (l) : (steam l).Reg 1 := (prepare_lin l).fst.reg_aff

lemma forecast_represents {l c₀} {c : (Climate l).X} (hc : Represents c₀ c) :
    Represents (fun i => Raw.prepare 1 l (c₀ i)) ((forecast l).out c) := by
  have hk : Represents (fun _ => 1) (1 : 𝓡) := .one
  have d : Represents (fun _ => Raw.defaultChart 1) (defaultChart 1) :=
    ⟨Represents.zero, Rep.cadConst hk, Represents.zero⟩
  cases l
  · exact ⟨⟨Represents.zero, d, d⟩,
      ⟨Represents.zero, Represents.zero, Represents.zero⟩, hk, hc, Represents.zero⟩
  · exact ⟨⟨hc.1.2, hc.2.1.1, d⟩, hc.2.1.2, hc.2.2, hc.1.1, Represents.zero⟩
  · exact ⟨⟨hc.1.2, d, d⟩, ⟨Represents.zero, Represents.zero, Represents.zero⟩,
      hk, hc.1.1, Represents.zero⟩
  · exact ⟨⟨hc.1.1.2, hc.1.2.1.1, hc.1.2.2⟩, hc.1.2.1.2, hk, hc.1.1.1, hc.2⟩

end

lemma vaporReads : FrameRegistration.ReadsOut Steam (VS.of (Vapor 𝓡)) vapor (fun _ => Raw.vapor) :=
  FrameRegistration.rateReads.pair (FrameRegistration.chartReads.pair FrameRegistration.chartReads)

lemma ident_represents : Represents (fun _ => ident)
    (ident (R := 𝓡)) := ⟨Represents.zero, Represents.one, Represents.zero⟩
lemma calm_represents : Represents (fun _ => calm)
    (calm (R := 𝓡)) := ⟨Represents.zero, ident_represents, ident_represents⟩

lemma vapor_sub (w v t) : vapor (w - v) t = vapor w t - vapor v t := vaporReads.sub ..

lemma vapor_norm (w t) : ‖vapor w t‖ ≤ ‖w‖ := vaporReads.norm_le ..

variable [p : Params] {l : Leg} {w : Steam.X}

lemma Warm.move (h : Warm l w) {v} (hv : ‖v - w‖ ≤ margin) : Warm l v := by
  intro t ht
  refine um_trans ?_ (h t ht)
  rw [← vapor_sub]
  exact (vapor_norm ..).trans hv

omit [Scale] in
private lemma margin_lt : margin < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) (p.B_pos _))

lemma Warm.half_le (h : Warm l w) {t} (ht : t ∈ l.active) : 1 / 2 ≤ w.2.1.2.1 t := by
  have b : ‖w.2.1.2.1 t - 1‖ ≤ margin :=
    (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp (h t ht)).2).1).2).1
  by_contra! e
  apply (b.trans_lt margin_lt).not_ge
  have e' : 1 / 2 ≤ 1 - w.2.1.2.1 t := by linarith only [e]
  rw [norm_sub_rev]
  simpa using norm_mono one_half_pos.le e'

lemma Warm.ev (h : Warm l w) {w₀} (hw : Represents w₀ w) {δ : ℝ} (hd : 0 < δ) :
    Ev i, ∀ t ∈ Set.Ico l.start l.stop, ‖Raw.vapor (w₀ i) t - calm‖ ≤ δ := by
  refine holds_all.mpr fun t => holds_imp.mpr fun ht => ?_
  have sm := h _ ((Leg.mk_active ..).mpr ht)
  by_contra nope
  refine (not_le_of_gt (sm.trans_lt margin_lt)) ?_
  rw [← norm_fixed hd.ne']
  apply (represents_fixed δ).norm_le_norm_of_ev ((vaporReads.rep hw t).sub calm_represents)
  exact (holds_not.mpr nope).mono fun _ hi =>
    (Real.norm_of_nonneg hd.le).trans_le (le_of_not_ge hi)

end StableCascade.CascadeTransport

end

end OAI.MathematicalPhysics.NavierStokes
