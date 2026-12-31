module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Report
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Spool
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Raw.Road
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid

/-!
# Raw vents; lifting to model operators

Regular spouts and the moving pole spout. In addition to spatial
prices, we control position parameters jointly at steady aperture
jet, and the first derivative in the chamber velocity space.

The unit agreement field is not itself globally charged (e.g., the
regular polynomial); the raw spouts agree on an enlarged core.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

namespace AmbientField
open Analysis.AsymptoticField
open scoped FastCol
section
variable [Scale] [p : Params]

open FrameRegistration (HighJet)
open FrameRegistration.Raw (rc unitFill)
open Basin

namespace Raw

abbrev Position := ℝ × (Fin 3 → ℝ)

abbrev Field := R3 → R3

@[reducible] def aperture (i : ℕ) : Aperture → ℝ
  | .minus => rc i / scalePower (p.S 1048) i
  | .narrow => FrameRegistration.Raw.rm i
  | .wide => rc i

def fitted (i : ℕ) (l : Position) (j : HighJet) (x : R3) : R3 :=
  let N := Age.R.n i
  (N / l.1) • j.fill (unitFill i)
    ((rc i)⁻¹ • N • (l.1 • x - WithLp.toLp 2 l.2))

abbrev rim := scalePower (p.S 1200)
abbrev vaneCost := scalePower (p.S 217.5)
abbrev poleCost := scalePower (p.B 18)
abbrev drift := scalePower (p.B 19)
abbrev casing := scalePower (p.S 218.5)

/-- Compact profile and its periodization. -/
structure Casts (i : ℕ) (u v : Field) : Prop where
  sol : coordDivergence u = 0
  supp : Function.support u ⊆ Metric.closedBall 0 (casing i)
  per : v = periodize (P i) u

/-- At a scale. -/
structure Spout (i : ℕ) where
  flatReg (a : Aperture) : HighJet →ₗ[ℝ] Field
  flatPole (l : Position) : HighJet →ₗ[ℝ] Field
  reg (a : Aperture) (b : Basin) : HighJet →L[ℝ] b.Raw i
  pole (l : Position) : HighJet →L[ℝ] high.Raw i

namespace Spout

variable {i : ℕ} (w : Spout i)

def move (l : Position) (j : HighJet) (d : Position) :=
  fderiv ℝ w.pole l d j

/-- Regular field bill (flat or periodic). -/
structure Even (i : ℕ) (a : Aperture) (j : HighJet) (u : Field) : Prop where
  jet : G2 (vaneCost i)⁻¹ u (vaneCost i * ‖j‖)
  core {x} : ‖x‖ ≤ rim i * aperture i a → u x = j.eval ((aperture i a)⁻¹ • x)

structure Piercing (i : ℕ) (j : HighJet) (u : Position → Field) : Prop where
  jet : G2 (poleCost i)⁻¹ (Function.uncurry u) (poleCost i * ‖j‖)
  core {l x} : |l.1 - 1| ≤ 1 / 2 → ‖x‖ ≤ rim i * rc i → u l x = fitted i l j x

structure Good : Prop where
  flat_reg (a j) : Even i a j (w.flatReg a j)
  flat_pole (j) : Piercing i j (fun l => w.flatPole l j)
  per_reg (a b j) : Even i a j (w.reg a b j)
  per_pole (j) : Piercing i j (fun l => w.pole l j)
  roll_reg (a b j) : Casts i (w.flatReg a j) (w.reg a b j)
  roll_pole (l j) : Casts i (w.flatPole l j) (w.pole l j)
  reg_fee (a b) : ‖w.reg a b‖ ≤ vaneCost i
  pole_fee (l) : ‖w.pole l‖ ≤ poleCost i
  motion : Glides w.pole (drift i) (drift i)

namespace Good
variable {w} (hw : w.Good)
include hw

lemma derivative {l : ℝ → Position} {j : ℝ → HighJet} {t d k}
    (hl : HasDerivAt l d t) (hj : HasDerivAt j k t) :
    HasDerivAt (fun r => w.pole (l r) (j r))
      (w.pole (l t) k + w.move (l t) (j t) d) t := by
  rw [add_comm (w.pole _ _)]
  exact ((hw.motion.smooth.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hl).clm_apply
    hj

end Good
end Spout
end Raw

class Louver where
  spout (i : ℕ) : Raw.Spout i

namespace Louver

variable [Louver]

class Oiled : Prop where
  good : Ev i, (spout i).Good

end Louver

open FrameRegistration (FieldsAt stepFee)
open Louver

abbrev Ear := CEu 3

abbrev MonoKnob (u : RepresentativeSequence (HighJet → Raw.Field))
    (v : FieldsAt → AsymptoticVector3 → AsymptoticVector3) : Prop :=
  Knob u (fun j (x : Ear) => CEu.ofVc (v j x.toVc)) (cap 217)

abbrev StereoKnob (u : RepresentativeSequence (Raw.Position → HighJet → Raw.Field))
    (v : Position → FieldsAt → AsymptoticVector3 → AsymptoticVector3) : Prop :=
  Knob (fun i j z => u i z.1 j z.2)
    (fun j (z : Position × Ear) => CEu.ofVc (v z.1 j z.2.toVc)) (stepFee 20)

namespace Louver
variable [Louver] [Vent]

class Tracks : Prop where
  reg (a b) : LinDesc (Vent.reg a b) (fun i => (spout i).reg a b) (cap 217.5)
  stem {L l} : Represents L l → Represents (fun i => (spout i).pole (L i)) (Vent.stem l)
  push {L l D d} : Represents L l → Represents D d →
    Represents (fun i => fderiv ℝ (spout i).pole (L i) (D i)) (Vent.bend.push l d)
  flat_reg (a) : MonoKnob (fun i => (spout i).flatReg a) (Vent.flatReg a)
  flat_pole : StereoKnob (fun i l => (spout i).flatPole l) (fun l => Vent.flatPole l)

variable [Tracks]

lemma Tracks.pole {L l J j} (hl : Represents L l) (hj : Represents J j) :
    Represents (fun i => (spout i).pole (L i) (J i)) (Vent.pole l j) :=
  (Tracks.stem hl).actCLM _ hj

lemma Tracks.move {L l J j D d} (hl : Represents L l) (hj : Represents J j) (hd : Represents D d) :
    Represents (fun i => (spout i).move (L i) (J i) (D i)) (Vent.move l j d) := by
  rw [Vent.move_apply]
  exact (Tracks.push hl hd).actCLM _ hj

end Louver

section
variable [HarmonicTransfer.FarApart] [Louver] [Oiled]

open RegularStages

omit [HarmonicTransfer.FarApart] in
private lemma pole_growth (L : RepresentativeSequence Raw.Position) :
    (fun i => (spout i).pole (L i)) ≼ scalePower (p.B 18) :=
  .of_le (Oiled.good.mono fun _ hi => (hi.pole_fee _).trans (le_abs_self _))

private lemma slope : Arrow.SlopeOK (VS.of Position) (VS.of Reed)
    (fun _ => True) (fun i => (spout i).pole)
    (fun i l => fderiv ℝ (spout i).pole l) (p.B 20 / 2) where
  nonneg := (half_pos (p.B_pos _)).le
  safe _ _ := trivial
  poly _ _ := (pole_growth _).polyGrowth
  slope _ _ _ he := Oiled.good.mono fun i hi =>
    ⟨_, rfl, (hi.motion.fee _).trans (scalePower_mono
      (le_add_of_le_of_nonneg (by separate) he.le) i)⟩
  taylor _ _ _ _ := Growth.of_le (Oiled.good.mono fun i hi =>
    (hi.motion.quad _ _).trans ((mul_le_mul_of_nonneg_right
      ((scalePower_mono (by separate : p.B 19 ≤ p.B 20 / 2) i).trans
        (le_self_pow₀ (one_le_scalePower (half_pos (p.B_pos _)).le i) (by decide)))
      (sq_nonneg _)).trans (le_abs_self _)))

def perKey (a : Aperture) (b : Basin) (i : ℕ) : HighJet →ₗ[ℝ] Raw.Field where
  toFun j := (spout i).reg a b j
  map_add' j k := by rw [map_add]; rfl
  map_smul' c j := by rw [map_smul]; rfl

def perPole (i : ℕ) : HighJet →ₗ[ℝ] Raw.Position × R3 → R3 where
  toFun j z := (spout i).pole z.1 j z.2
  map_add' j k := funext fun z => by rw [map_add]; rfl
  map_smul' c j := funext fun z => by rw [map_smul]; rfl

def tube (i : ℕ) : HighJet →ₗ[ℝ] Raw.Position × R3 → R3 where
  toFun j z := (spout i).flatPole z.1 j z.2
  map_add' j k := funext fun z => congrFun (map_add ((spout i).flatPole z.1) j k) z.2
  map_smul' c j := funext fun z => congrFun (map_smul ((spout i).flatPole z.1) c j) z.2

private lemma mono_descent (a) : ∃ v : FieldsAt →ₗ[𝓡] AsymptoticVector3 → AsymptoticVector3,
    MonoKnob (fun i => (spout i).flatReg a) v := by
  obtain ⟨v, hv⟩ := Knob.descend (X := Ear) (Y := Ear)
    (fun i => (spout i).flatReg a)
    (Oiled.good.mono fun i hi j => (hi.flat_reg a j).jet)
    (show p.S 217.5 < p.S 217 by separate)
  exact ⟨v, hv⟩

private lemma stereo_descent : ∃ v :
    Position → (FieldsAt →ₗ[𝓡] AsymptoticVector3 → AsymptoticVector3),
    StereoKnob (fun i l => (spout i).flatPole l) (fun l => v l) := by
  obtain ⟨w, hw⟩ := Knob.descend (X := Position × Ear) (Y := Ear) tube
    (Oiled.good.mono fun _ hi j => (hi.flat_pole j).jet)
    (show p.B 18 < p.B 20 by separate)
  exact ⟨fun l => {
    toFun j x := (w j (l, CEu.ofVc x)).toVc
    map_add' j k := funext fun x => congrFun (map_add w j k) (l, CEu.ofVc x)
    map_smul' c j := funext fun x => congrFun (map_smul w c j) (l, CEu.ofVc x)
  }, hw⟩

private lemma install_vent : ∃ _ : Vent, Tracks ∧ Vent.bend.Reg Vent.bill := by
  choose v hv using mono_descent
  obtain ⟨w, hw⟩ := stereo_descent
  let inst : Vent := ⟨fun a b => cLin _ _ (fun i => (spout i).reg a b),
    Arrow.raise (VS.of Position) (VS.of Reed) (fun i => (spout i).pole), v, w⟩
  exact ⟨inst, {
    reg a b := cLin_desc_growth _ _ (.of_le (Oiled.good.mono fun _ hi =>
      (hi.reg_fee a b).trans (le_abs_self _)))
    stem := slope.rep trivial
    push hl hd := slope.represents_push trivial hl hd
    flat_reg := hv
    flat_pole := hw
  }, slope.reg⟩

variable [Vent] [Tracks]

lemma knob_per_reg (a b) :
    MonoKnob (fun i j => (spout i).reg a b j) (fun j => hear b (Vent.reg a b j)) :=
  Knob.of_record (perKey a b) (Oiled.good.mono fun _ hi j => (hi.per_reg a b j).jet)
    (show p.S 217.5 < p.S 217 by separate)
    (fun hj hx => b.represents_hear ((Tracks.reg _ _).rep hj) hx)

lemma knob_per_pole :
    StereoKnob (fun i l j => (spout i).pole l j) (fun l j => high.hear (Vent.pole l j)) :=
  Knob.of_record perPole (Oiled.good.mono fun _ hi j => (hi.per_pole j).jet)
    (show p.B 18 < p.B 20 by separate)
    (fun hj hz => high.represents_hear (Tracks.pole hz.1 hj) hz.2)

end

/-! ## Core agreements -/

section
omit p

variable {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Model X (fun _ => E)] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [ModelNorm X (fun _ => E)]
  {x : RepresentativeSequence E} {v : X} {f : RepresentativeSequence ℝ} {F : 𝓡}

lemma sharp_lt (hx : Represents x v) (hf : Represents f F) (hf' : ∀ i, 0 < f i)
    (h : ‖v‖ < ‖F‖) : Ev i, ‖x i‖ < f i :=
  hx.cmag.lt hf (col_lt (Represents.zero.le hf (holds_of_all fun i => (hf' i).le))
    (by rwa [norm_cmag]))

lemma sharp_gt (hx : Represents x v) (hf : Represents f F)
    (h : ‖F‖ < ‖v‖) : Ev i, f i < ‖x i‖ :=
  hf.lt hx.cmag (col_lt (cmag_nonneg _) (by rwa [norm_cmag]))

end

open Raw (aperture rim)

namespace Aperture

lemma aperture_pos (a : Aperture) (i) : 0 < aperture i a := by
  cases a
  · exact div_pos (scalePower_pos ..) (scalePower_pos ..)
  · exact scalePower_pos ..
  · exact scalePower_pos ..

lemma positive (a : Aperture) : 0 < a.radius := by
  cases a
  · exact div_pos (cpowN_pos _) (cpowN_pos _)
  · exact cpowN_pos _
  · exact cpowN_pos _

lemma radius_represents (a : Aperture) : Represents (fun i => aperture i a) a.radius := by
  cases a
  · exact (represents_cpowN _).div (represents_cpowN _) (cpowN_pos _).ne'
  · exact represents_cpowN _
  · exact represents_cpowN _

lemma inside (a : Aperture) {X} {x : AsymptoticVector3} (hx : VRep X x) (h : ‖x‖ ≤ ‖a.radius‖) :
    Ev i, ‖X i‖ < rim i * aperture i a := by
  refine sharp_lt (show Represents _ (CEu.ofVc x) from hx)
    ((represents_cpowN _).mul a.radius_represents)
    (fun _ => mul_pos (scalePower_pos ..) (a.aperture_pos _)) ?_
  rw [norm_mul, norm_cpowN]
  exact h.trans_lt (lt_mul_of_one_lt_left (norm_pos_iff.mpr a.positive.ne')
    (Real.one_lt_exp_iff.mpr (p.S_pos _)))

end Aperture

lemma MonoKnob.press {u v} (h : MonoKnob u v) :
    Vent.Joint (fun z => v z.1 z.2) (cap 217) := by
  have r : Regular (fun z : FieldsAt × AsymptoticVector3 => v z.1 z.2) :=
    let hr : Regular (fun z : FieldsAt × AsymptoticVector3 => (z.1, CEu.ofVc z.2)) :=
      RegularOn.id.fst.prod (CEu.ofVc_smooth.regOn.after RegularOn.id.snd)
    (CEu.toVc_smooth.regOn.after (h.record.regOn.after hr) : Regular _)
  exact ⟨r, fun k hk z => ⟨r.regAt univ_mem, (h.joint k hk (CEu.ofVc z)).bound⟩⟩

lemma StereoKnob.press {u v} (h : StereoKnob u v) :
    Vent.Joint (fun z : FieldsAt × Position × AsymptoticVector3 => v z.2.1 z.1 z.2.2)
      (stepFee 20) := by
  have r : Regular (fun z : FieldsAt × Position × AsymptoticVector3 => v z.2.1 z.1 z.2.2) :=
    let hr : Regular (fun z : FieldsAt × Position ×
      AsymptoticVector3 => (z.1, z.2.1, CEu.ofVc z.2.2)) :=
      RegularOn.id.fst.prod (RegularOn.id.snd.fst.prod
        (CEu.ofVc_smooth.regOn.after RegularOn.id.snd.snd))
    (CEu.toVc_smooth.regOn.after (h.record.regOn.after hr) : Regular _)
  exact ⟨r, fun k hk z => ⟨r.regAt univ_mem, (h.joint k hk (z.1, CEu.ofVc z.2)).bound⟩⟩

lemma MonoKnob.jet {u v} (h : MonoKnob u v) (k x) :
    JetBound {d | ‖d‖ ≤ (cap 217)⁻¹} (v k) x (cap 217 * ‖k‖) :=
  ⟨(h.press.reg.after ((RegularOn.const k).prod RegularOn.id)).regAt univ_mem,
    (h.fixed k (CEu.ofVc x)).bound⟩

lemma StereoKnob.jet {u v} (h : StereoKnob u v) (j l x) :
    JetBound {d | ‖d‖ ≤ (stepFee 20)⁻¹} (fun z => v z.1 j z.2) (l, x) (stepFee 20 * ‖j‖) :=
  ⟨(h.press.reg.after ((RegularOn.const j).prod RegularOn.id)).regAt univ_mem,
    (h.fixed j (l, CEu.ofVc x)).bound⟩

section

variable [HarmCol]

private lemma reg_draft (a : Aperture)
    {u : RepresentativeSequence (HighJet → Raw.Field)}
      {v : FieldsAt → AsymptoticVector3 → AsymptoticVector3}
    (h : MonoKnob u v)
    (hcore : Ev i, ∀ j, Raw.Spout.Even i a j (u i j)) :
    Vent.Regular a v where
  jet := h.jet
  joint := h.press
  core j x hx := by
    obtain ⟨J, hj⟩ := exists_represents j
    obtain ⟨X, hX⟩ := VRep.exists_rep x
    have hp : VRep (fun i => u i (J i) (X i)) (v j x) :=
      h.record.repOn trivial (hj.prod (show Represents _ (CEu.ofVc x) from hX))
    have he : VRep _ _ := VJet.represents_ceval hj (hX.smul (a.radius_represents.inv a.positive.ne'))
    refine hp.eq (he.congr ?_)
    filter_upwards [hcore, a.inside hX hx] with i hi h'
    exact ((hi _).core h'.le).symm

variable [HarmFrame]
open Age.R (n)

private lemma fitted_lift {J j L} {l : Position} {X x} (hL : Represents L l) (hJ : Represents J j)
    (hX : VRep X x) (hl : l.1 ≠ 0) (h : Vent.clear l x) :
    VRep (fun i => Raw.fitted i (L i) (J i) (X i)) (Vent.target l j x) := by
  let y := HarmonicTransfer.Rc⁻¹ • HarmonicTransfer.Nscl • (l.1 • x - l.2)
  let Y i := (rc i)⁻¹ • n i • ((L i).1 • X i - WithLp.toLp 2 (L i).2)
  have hn : Represents n HarmonicTransfer.Nscl := represents_cpowN _
  have rp : 0 < ‖HarmonicTransfer.Rc‖ := norm_pos_iff.mpr (cpowN_pos _).ne'
  have hY : VRep Y y :=
    (((hX.smul hL.1).sub hL.2).smul hn).smul ((represents_cpowN _).inv (cpowN_pos _).ne')
  have clear : ‖(cpowN (p.S 1170))⁻¹‖ < ‖y‖ := by
    dsimp only [y]
    rw [norm_inv, norm_cpowN, norm_smul, norm_inv,
      lt_inv_mul_iff₀ rp, ← div_eq_mul_inv]
    exact h
  have hy : y ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt clear)
  have ev : Ev i, unitFill i < ‖Y i‖ :=
    sharp_gt (show Represents _ (CEu.ofVc y) from hY)
      ((represents_cpowN _).inv (cpowN_pos _).ne') clear
  have ho : VRep _ _ := VJet.represents_couter hJ hY hy
  have hf : VRep (fun i => (J i).fill (unitFill i) (Y i)) (VJet.couter j y) :=
    ho.congr (ev.mono fun _ h' => (VJet.fill_outer _ (inv_pos.mpr (scalePower_pos ..)) h'.le).symm)
  simpa only [Raw.fitted, Vent.target, Y, y] using hf.smul (hn.div hL.1 hl)

private lemma pole_draft
    {u : RepresentativeSequence (Raw.Position → HighJet → Raw.Field)}
    {v : Position → FieldsAt → AsymptoticVector3 → AsymptoticVector3}
    (h : StereoKnob u v)
    (hcore : Ev i, ∀ j, Raw.Spout.Piercing i j (fun l => u i l j)) :
    Vent.Singular v where
  jet := h.jet
  joint := h.press
  core {l} j {x} hl hx hc := by
    obtain ⟨J, hJ⟩ := exists_represents j
    obtain ⟨X, hX⟩ := VRep.exists_rep x
    obtain ⟨L, hL⟩ := exists_represents l
    have hp : VRep (fun i => u i (L i) (J i) (X i)) (v l j x) :=
      h.record.repOn trivial (hJ.prod (hL.prod (show Represents _ (CEu.ofVc x) from hX)))
    have hne : l.1 ≠ 0 := by rintro h'; simp [h'] at hl
    have ev : Ev i, |(L i).1 - 1| < 1 / 2 :=
      sharp_lt (hL.1.sub Represents.one) (represents_fixed (1 / 2)) (by intro; norm_num)
        (by rw [norm_fixed (by norm_num)]; exact hl)
    refine hp.eq ((fitted_lift hL hJ hX hne hc).congr ?_)
    filter_upwards [hcore, Aperture.wide.inside hX hx, ev] with i hi h' h''
    exact ((hi _).core h''.le h'.le).symm

end

/-! ## The resulting vent operators -/

open Vent

variable [HarmonicTransfer.FarApart] [Louver] [Oiled] [Vent] [Tracks]

private lemma law [HarmCol] [HarmFrame] (bend_reg : bend.Reg bill) : Law where
  reg_norm a b := (Tracks.reg a b).norm.trans (Real.exp_le_exp.mpr (by separate))
  stem_norm l :=
    ((Tracks.stem (represents_reprSeq l)).norm_le_exp_iff.mpr (pole_growth _)).trans
      (Real.exp_le_exp.mpr (by separate))
  bend_reg := bend_reg
  ni_reg a b := (Tracks.reg a b).ni
  hear_reg a b := reg_draft a (knob_per_reg a b) (Oiled.good.mono fun _ hi => hi.per_reg a b)
  hear_pole := pole_draft knob_per_pole (Oiled.good.mono fun _ hi => hi.per_pole)
  flat_reg a := reg_draft a (Tracks.flat_reg a) (Oiled.good.mono fun _ hi => hi.flat_reg a)
  flat_pole := pole_draft Tracks.flat_pole (Oiled.good.mono fun _ hi => hi.flat_pole)
  coherent a b c j := by
    obtain ⟨J, hj⟩ := exists_represents j
    exact ⟨_, _, (Tracks.reg a b).rep hj, (Tracks.reg a c).rep hj,
      Oiled.good.mono fun _ hi =>
        (hi.roll_reg a b _).per.trans (hi.roll_reg a c _).per.symm⟩

end

theorem issueVents [HarmCol] [HarmFrame] :
    WStep (HarmonicTransfer.FarApart Louver.Oiled) (Vent Louver.Tracks : Vent.Law) := by
  filter_upwards with p
  intros
  obtain ⟨v, t, h⟩ := install_vent
  exact ⟨v, t, law h⟩

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
