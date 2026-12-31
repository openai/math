module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.Proof
public import OAI.Analysis.Harmonic.SolidHarmonic.SmoothRep
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.GeoProof


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalTransfer
open Analysis.AsymptoticField

/-! ### Real sequences and their specifications -/

class Fractions where
  frac : ℕ → ℝ
  range : ∀ i, frac i ∈ Set.Icc 0 1

class PreludeSeq [Capacity] where
  plans : ℕ → Prelude
  big : ∀ j, Ev i, j ≤ (plans i).K

class RuleSeq [Capacity] [Spec] where
  rules : ℕ → Rule

class TauSeq where
  taus : ℕ → ℝ

class PortsSeq [Capacity] where
  ports : ℕ → Ports

class VelSeq where
  vels : ℕ → Vel

class KeySeq [Spec] where
  rkeys : ℕ → RKey

export PreludeSeq (plans)
export RuleSeq (rules)
export TauSeq (taus)
export PortsSeq (ports)
export VelSeq (vels)
export KeySeq (rkeys)

section
variable [Scale] [Params] [Spec] [Capacity]
variable [PreludeSeq] [RuleSeq] [TauSeq] [PortsSeq] [VelSeq] [KeySeq]

class Tuning : Prop where
  tuned : Ev i, Tuned (tempos i) (plans i)

class InBounds [Fractions] : Prop where
  right : Ev i, (plans i).frac = Fractions.frac i ∧ (plans i).K ≤ max Spec.k i

class EligibleLaw : Prop where
  good : Ev i, (tempos i).Eligible (plans i) (rules i)

class Layer.Law : Prop where
  result : Ev i, LayerOK (tempos i) (plans i) (ports i) (vels i)

class PortLaw : Prop where
  matches_ports : Ev i, PortMatch (tempos i) (plans i) (taus i) (ports i) (vels i)

class DiagnosesLaw : Prop where
  diagnoses : Ev i, (tempos i).Diagnoses (taus i) (ports i) (vels i) (rkeys i)
  close : Ev i, dist (rkeys i) (tempos i).forecast ≤ ((tempos i).P 1020)⁻¹

class LightLaw : Prop where
  good : Ev i, (tempos i).Light ((tempos i).air (plans i) (taus i) (vels i))

/-- User's command, at measured inputs. -/
def cmd (i : ℕ) : Waveform :=
  rules i ((tempos i).air (plans i) (taus i) (vels i)) (rkeys i)

class ProgramLaw : Prop where
  matches_rule : Ev i, ProgramMatch (tempos i) (plans i) (cmd i) (taus i) (ports i) (vels i)

end

/-! ### Smooth representatives: interface

How the actual data should represent those of the Col construction.
-/

open Slot Transfer Set
open scoped ContDiff Topology
open Function (uncurry)

section
variable [Scale] [Params]

/-- Notation for smooth representative in spacetime on a time slab. -/
abbrev RepField (v : ℕ → ℝ → R3 → R3) (b : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (I : Set 𝓡) :=
  SMRepOn (fun i => uncurry (v i))
    (fun q : 𝓡 × CEu 3 => CEu.ofVc (b q.1 q.2.toVc)) (I ×ˢ univ)

abbrev SmoothField (v : ℕ → ℝ → R3 → R3) :=
  Ev i, ContDiff ℝ ∞ (uncurry (v i))

/-- Col slot times of interest here. -/
abbrev slotSpan : Set 𝓡 := Icc 0.013 last

class TauRep [Stress] [TauSeq] : Prop where
  tau : Represents taus Slot.tau

open Program (Percent)

class FracRep [Percent] [Fractions] : Prop where
  rep : Represents Fractions.frac Percent.frac

variable [Capacity]

lemma slot_lt_launch [Nominal] [Proper] : 0.013 < Nominal.launch :=
  lt_trans (by norm_num) Proper.birth

lemma span_sub_slot [Nominal] [Proper] : Icc Nominal.launch last ⊆ slotSpan :=
  Icc_subset_Icc_left slot_lt_launch.le

lemma slot_child [Nominal] [Proper] {s} (hs : s ∈ slotSpan) :
    phi s ∈ Icc Nominal.launch last :=
  reading_mem ⟨le_trans (by norm_num) hs.1, hs.2⟩

class PreludeRep [Nominal] [PreludeSeq] : Prop where
  launch : Represents (fun i => (plans i).launch) Nominal.launch
  fade : SMRep (fun i => (plans i).fade) Nominal.fade
  main : SMRep (fun i => (plans i).main)
    (fun t => VJet.ccut degree (VJet.cscale Rc (Nominal.main t)))
  smooth_fade : Ev i, ContDiff ℝ ∞ (plans i).fade
  smooth_main : Ev i, ContDiff ℝ ∞ (plans i).main
  early : Ev i, ∀ t, t ≤ (plans i).launch → (plans i).fade t = 0
  late : Ev i, ∀ t, 0.30 ≤ t → (plans i).main t = 0
  dip : SMRep (fun i => (plans i).dip) Nominal.dip
  gamma : SMRep (fun i => (plans i).gamma) Nominal.gamma

variable [Event]

class PortsRep [PortsSeq] [PreludeSeq] : Prop where
  H : SMRepOn (fun i => (ports i).H) Event.H slotSpan
  J : SMRepOn (fun i => (ports i).J) Event.J (Iic last)
  smooth_H : Ev i, ContDiff ℝ ∞ (ports i).H
  smooth_J : Ev i, ContDiff ℝ ∞ (ports i).J
  gap : Ev i, ∀ᶠ t in 𝓝 (tempos i).tBack, (ports i).H t = 0
  early_H : Ev i, ∀ s, s ≤ 0.022 → (ports i).H s = 0
  early_J : Ev i, ∀ s, s ≤ (plans i).launch → (ports i).J s = 0

class RegularRep [PortsSeq] : Prop where
  regular : RepField (fun i => (tempos i).regular (ports i)) Transfer.regular slotSpan
  smooth_regular : SmoothField (fun i => (tempos i).regular (ports i))

variable [Nominal]

class VelRep [VelSeq] : Prop where
  b : RepField (fun i => (vels i).b) (fun t => (Event.body t).b) (Icc Nominal.launch last)
  b1 : RepField (fun i => (vels i).b1) Event.b1 (Icc Nominal.launch last)
  smooth_b : SmoothField (fun i => (vels i).b)
  smooth_b1 : SmoothField (fun i => (vels i).b1)

variable [Stress] [PreludeSeq] [TauSeq] [PortsSeq] [VelSeq]

class SceneRep : Prop where
  combo : RepField (fun i => (vels i).combo (taus i))
    Transfer.combo (Icc Nominal.launch last)
  source : RepField (fun i => (vels i).source (plans i) (taus i))
    Transfer.source (Iic last)
  plate : RepField (fun i => (tempos i).plate (taus i) (ports i) (vels i))
    Transfer.plate slotSpan
  smooth_combo : SmoothField (fun i => (vels i).combo (taus i))
  smooth_source : SmoothField (fun i => (vels i).source (plans i) (taus i))
  smooth_plate : SmoothField (fun i => (tempos i).plate (taus i) (ports i) (vels i))

end

/-! ### Smooth joint evaluation of harmonic jets -/

section
-- Infer compositions without expected types (performance).
variable [HarmEvalTheory] [Params] [Capacity]

theorem Regime.smooth_eval (u : Regime) : ContDiff ℝ ∞ (uncurry u.eval) := by
  have h : ContDiff ℝ ∞ (fun p : VJet degree × R3 => (p.1, u.Rc⁻¹ • p.2)) := by
    fun_prop
  have g := (HarmEvalTheory.smooth_eval degree).comp h
  exact g

theorem repEval [Scale] :
    SMRep (fun i => uncurry (tempos i).eval)
      (fun p : Col (VJet degree) × CEu 3 => CEu.ofVc (Slot.regField p.1 p.2.toVc)) := by
  have h : SMRep (fun i (p : VJet degree × R3) => (p.1, (tempos i).Rc⁻¹ • p.2))
      (fun p : Col (VJet degree) × CEu 3 => (p.1, Rc⁻¹ • p.2)) :=
    SMRepOn.id.fst.prodMk ((SMRepOn.const (represents_Rc.inv Slot.Rc_pos.ne')).smul SMRepOn.id.snd)
  have g := (HarmEvalTheory.rep_eval degree).comp_univ h
  exact g

end

/-! ### The combined velocity fields are smooth representatives -/

open scoped FastCol

theorem regular_step [HarmEvalTheory] :
    WStep (PortsRep) (: RegularRep) := by
  filter_upwards with params
  intros
  constructor
  · have p := SMRepOn.id (S := slotSpan ×ˢ (univ : Set (CEu 3)))
    have j := (PortsRep.H.comp p.fst (fun _ h => h.1)).prodMk p.snd
    have g := repEval.comp_univ j
    exact g
  · filter_upwards [PortsRep.smooth_H] with i hi
    have j : ContDiff ℝ ∞ (fun q : ℝ × R3 => ((ports i).H q.1, q.2)) :=
      (hi.comp contDiff_fst).prodMk contDiff_snd
    have g := (tempos i).smooth_eval.comp j
    exact g

section
variable [Scale] [Params] [Capacity] [Nominal] [Proper]

/-- Child's view of a parent's velocity. Also used with terminal
spatial magnification for reading the incoming jet. -/
theorem represents_child {r : ℕ → ℝ} {R : 𝓡} {v V} (hr : Represents r R)
    (hv : RepField v V (Icc Nominal.launch last)) (hs : SmoothField v) :
    let w i s x :=
      let u := tempos i
      u.n⁻¹ • (v i (u.phi s) (u.center (u.phi s) + r i • x) + u.boost)
    RepField w (fun s x => Nscl⁻¹ • (V (phi s) (center (phi s) + R • x) + boost))
      slotSpan ∧ SmoothField w := by
  constructor
  · let S := slotSpan ×ˢ (univ : Set (CEu 3))
    have hn := SMRepOn.const (S := S) (represents_n.inv Nscl_pos.ne')
    have ht := sm_phi.comp_univ (SMRepOn.id (S := S)).fst
    have hm := ht.prodMk ((sm_center.comp_univ ht).add ((SMRepOn.const hr).smul SMRepOn.id.snd))
    exact hn.smul ((hv.comp hm (fun _ h => ⟨slot_child h.1, trivial⟩)).add (.const represents_boost))
  · filter_upwards [hs] with i h
    let u := tempos i
    have t := u.phi_cd.comp (contDiff_fst (F := R3))
    exact ((h.comp (t.prodMk ((u.center_cd.comp t).add (contDiff_snd.const_smul (r i))))).add
      contDiff_const).const_smul _
end

theorem scene_step :
    WStep (Proper PreludeRep TauRep RegularRep VelRep) (: SceneRep) := by
  filter_upwards with p
  intros
  have cb : RepField (fun i => (vels i).combo (taus i))
      Transfer.combo (Icc Nominal.launch last) :=
    VelRep.b.add ((SMRepOn.const TauRep.tau).smul VelRep.b1)
  have sm : SmoothField (fun i => (vels i).combo (taus i)) := by
    filter_upwards [VelRep.smooth_b, VelRep.smooth_b1] with i h g
    exact h.add ((contDiff_const (c := taus i)).smul g)
  -- Plate from parent combined velocity plus regular field.
  let u i := (vels i).combo (taus i) + (tempos i).regular (ports i)
  have hu : RepField u (Transfer.combo + Transfer.regular) (Icc Nominal.launch last) :=
    cb.add (RegularRep.regular.mono (prod_mono span_sub_slot Subset.rfl))
  have su : SmoothField u := (sm.and RegularRep.smooth_regular).mono fun _ h => h.1.add h.2
  obtain ⟨pl, spl⟩ := represents_child (represents_n.inv Nscl_pos.ne') hu su
  refine ⟨cb, ?_, pl, sm, ?_, spl⟩
  -- Source: multiply by the startup fade so even pre-launch times agree.
  · have active : RepField (fun i => (vels i).source (plans i) (taus i))
        source (Icc Nominal.launch last) :=
      (PreludeRep.fade.comp_univ SMRepOn.id.fst).smul cb
    have silent : RepField (fun i => (vels i).source (plans i) (taus i))
        source (Iio Nominal.launch) := by
      refine (SMRepOn.zero.congr ?_).congr_represents ?_
      · intro q h
        dsimp only
        rw [source, Proper.fade_early (le_of_lt h.1), zero_smul]
        rfl
      intro x z hz hx
      filter_upwards [hx.fst.lt PreludeRep.launch hz.1, PreludeRep.early] with i h he
      filter_upwards [continuous_fst.continuousAt.eventually (Iic_mem_nhds h)] with y hy
      rw [Function.uncurry, Vel.source, he _ hy, zero_smul]
    constructor <;> intro x z hz hx <;> rcases lt_or_ge z.1 Nominal.launch with h | h
    · exact silent.tameOn ⟨h, trivial⟩ hx
    · exact active.tameOn ⟨⟨h, hz.1⟩, trivial⟩ hx
    · exact silent.repOn ⟨h, trivial⟩ hx
    · exact active.repOn ⟨⟨h, hz.1⟩, trivial⟩ hx
  · filter_upwards [sm, PreludeRep.smooth_fade] with i h g
    exact (g.comp contDiff_fst).smul h

end HarmonicTransfer.PhysicalTransfer

end

end OAI.MathematicalPhysics.NavierStokes
