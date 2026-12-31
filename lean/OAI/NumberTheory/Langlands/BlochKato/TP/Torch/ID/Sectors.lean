module
import OAI.NumberTheory.Langlands.Profile.Mass

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.GridMove
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Face

/-! Compact sector law after arch alignment -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections FundamentalCurve Tower Arith TimeGroup _root_.Filter
open scoped Ac _root_.Topology

variable {B : Base} {T : Tower B} {q : LieQuotient T.K}
  {r : ℝ} {t : Tape B.P r} {l : t.Label q.G} {w : NNReal}

open Level

variable [HavePin] [HaveSpectrum] [HaveStabCompat]
  [B.Valid] [B.R.Ambient] [T.Valid] [SecondCountableTopology T.K]
  {F : GField} {i : Option Nat.Primes} {p : Pin}

section
variable (read : Pin.Read T) {L : T.Level} (h : artin T F ≤ L) (hf : p.Through F)
include read h hf

omit [HavePin] [SecondCountableTopology T.K] in
private lemma via : (p.asDate : L.CompactPt → ℝ) = dial h p :=
  funext (read.date h hf)

lemma pointLaws : Pin.PointLaws L p where
  natural i e := (read.date h hf _).trans (read.eval h hf i e).symm
  continuous := via read h hf ▸ dial_cont h p
  area i := via read h hf ▸ dial_area h hf i
  endDate hp _ _ hw := via read h hf ▸ end_dial h hp hf hw
  pressure hp a lt ha := by
    rw [via read h hf]
    exact (slide h).press_all hp ha lt

end

variable [B.R.Grouping] [B.R.GroupingEval]
  [LevelSourceAPI] [KernelAPI] [FocusSlopeAPI]


lemma knobSector (read : Pin.Read T) (hl : (lie q).IsTape l) : KnobSector hl where
  eq_pin hp fit i w cap := by
    obtain ⟨F,h,hf⟩ := fit
    change artin T F ≤ lie q at h
    rw [via read h hf]
    exact (face_black hl h hp hf cap (tracks read.archMatch i)).eq hl w.coe_nonneg (chip_nn hp)
  forward {p d} hp fit hd w f hm hr psi := by
    have hw := f.mass_nonneg.trans hm
    by_cases big : w ≤ Pin.width p
    · rw [Grid.bot hl hw hp big,Bundle.sat_bot]
      exact bot_le
    rw [← shade_eq hd]
    obtain ⟨E,k⟩ := d.eventually_through.exists
    rw [shade_iff hd k]
    obtain ⟨F,h,hf⟩ := fit
    have pf : p.Fits q := ⟨_,h,hf⟩
    change artin T F ≤ lie q at h
    rw [via read h hf] at psi
    intro v m
    have pos : 0 < d.down E v := lt_of_le_of_ne (hd _) (Finsupp.mem_support_iff.mp m).symm
    apply sector_vanish v pos.le
    let i := hue E v
    let n : NNReal := ⟨w,hw⟩
    have tr := tracks read.archMatch i
    have le : chip i p ≤ p := chip_le hp
    have nn : 0 ≤ chip i p := chip_nn hp
    have cap : Pin.width (chip i p) ≤ n :=
      (Pin.width_mono le).trans (le_of_not_ge big)
    have t := face_black hl h hp hf cap tr
    have g := grid read.archMatch
    have u := g.black hl hw hp pf
    have a : kPin q l w p ≤ face hl h i n p :=
      t.detect hl n.coe_nonneg nn (night hl hw u.clear (dark_le_pin le u.dark))

    refine (((rat u.clear).sat_le_sat (rat t.clear)).mpr a).trans ?_
    apply (face_laws hl h hp hf cap).sector (tr.offshoot (v := v) rfl) hm hr pos.le
    intro e
    specialize psi i (e.expand _)
    rw [tr.expand_eval rfl e k] at psi
    exact psi pos

lemma sectors (read : Pin.Read T) : Pin.Sectors T where
  match_place := read.archMatch.equal
  eval hf i e := Pin.asEval_eq _ e hf
  lie _ _ fit := by
    obtain ⟨_,h,hf⟩ := fit
    exact pointLaws read h hf
  full p := by
    obtain ⟨_,hf⟩ := p.eventually_galois.exists
    exact pointLaws read (le_full _) hf
  sector := knobSector read

lemma knob [Jet.SetupAPI] [SlotsAPI] [LevelPostAPI] (am : T.ArchMatch)
    (hl : (lie q).IsTape l) {w : ℝ} (hw : 0 ≤ w) : Knob q l w :=
  (grid am).knob hl hw (fun le => grid_post hl am hw le)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
