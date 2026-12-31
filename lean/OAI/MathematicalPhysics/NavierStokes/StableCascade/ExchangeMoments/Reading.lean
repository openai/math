module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonClock
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TraceAndProjections
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Chronicle
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.MomentUpgradeOnInterval
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ExchangeMoments

open Analysis.AsymptoticField Set Activation Main Chamber PhysicalCascade Cage
open scoped FastVector FastCol ContDiff

/-! ## Reading a chronicle -/

namespace Take

variable [Scale]

section
variable {a b : RepresentativeSequence ℝ}

def Times (a b : RepresentativeSequence ℝ) := Ev i, 0.18 ≤ a i ∧ a i < b i ∧ b i ≤ lastTime i

theorem Times.window (h : Times a b) {t : RepresentativeSequence ℝ}
    (ht : Ev i, t i ∈ Ico (a i) (b i)) : Ev i, t i ∈ R.window i := by
  filter_upwards [h, ht] with i h' he using Ico_subset_Ico h'.1 h'.2.2 he

theorem Times.life (h : Times a b) {t : RepresentativeSequence ℝ}
    (ht : Ev i, t i ∈ Ico (a i) (b i)) : Ev i, t i ∈ R.life i :=
  (h.window ht).mono fun _ hi => Ico_subset_Icc_self hi

end

variable [p : Params] [Downbeat] [Almanac] [Tests.Cuts] [Cloud]

/-- Value credentials (discard the linearization). -/
structure Read (i) (e : AmbientField.Raw.WEnv i) (w : R.Movie) (f : R.Fax i) : Prop where
  sol : Chamber.Sol (AmbientField.P i) (R.load e) w (R.life i)
  marks : R.Marks i w f
  fee : R.Fee i w (R.load e)

abbrev Movie := RepresentativeSequence R.Movie
abbrev Env := ∀ i, AmbientField.Raw.WEnv i
abbrev Fax := ∀ i, R.Fax i

def Reads (e : Env) (w : Movie) (f : Fax) :=
  Ev i, Read i (e i) (w i) (f i)

theorem read [Screens] [Engine] [Chronicle]
    {x} {m : ∀ i, R.Mesh i} {e : Env}
    (ok : Engine.run.Ok x) (hm : Represents m x.1) (he : Represents e x.2) :
    ∃ w f, Reads e w f ∧ Represents f (Engine.run.out x) ∧ (Ev i, w i 0.18 = curl (m i)) := by
  have ho : Engine.run.At (RegularStages.Dot.rest x) _ := ⟨ok, rfl⟩
  have hz : Ev i, R.Slip i 0 := holds_of_all R.Slip.zero
  obtain ⟨_, hd⟩ := exists_represents (RegularStages.Dot.rest x).vel
  obtain ⟨w, u, f, g, p⟩ := Chronicle.record ho (hm.prod he) hd
    (e := fun _ => 0) (j := fun _ => 0) hz hz
  exact ⟨w, f, p.plays.mono (fun _ s => ⟨s.sol.toSol, s.marks, s.fee⟩), p.val,
    p.plays.mono fun _ s => s.start.trans (add_zero _)⟩

def reel (e : Env) (w : Movie) (a b : RepresentativeSequence ℝ) : Reel where
  a := a
  b := b
  L := AmbientField.P
  ν i := (R.load (e i)).ν
  σ i := (R.load (e i)).σ
  H i := (R.load (e i)).H
  J := w
  K := w

private theorem Read.rolls {i e w f} (h : Read i e w f)
    {s t} (hs : s ≤ t) (ht : Icc s t ⊆ R.life i) :
    Rolls s t (AmbientField.P i) (R.load e).ν (R.load e).σ (R.load e).H w w := by
  have sol := h.sol.mono ht
  have reg := sol.reg.mono Ico_subset_Icc_self
  refine ⟨hs, one_le_scalePower (p.S_pos _).le _, reg.nu.1, reg.speed.1,
    ?_, reg.ambient, sol.cx.cxRPer sol.pos isCompact_Icc, sol.cx,
    fun _ hu => h.fee.ambient_div _ (ht (Ico_subset_Icc_self hu)),
    fun _ hu => h.marks.div _ (ht hu), ?_⟩
  · intro u hu
    have hw := ht (Ico_subset_Icc_self hu)
    exact ⟨⟨(scalePower_pos ..).trans_le (h.fee.visc _ hw).1,
      (h.fee.visc _ hw).2⟩, h.fee.speed _ hw⟩
  · simpa only [VorticityEquation, TransportEquation, Pi.zero_apply, add_zero] using! sol.eqn

variable {a b : RepresentativeSequence ℝ} {e : Env} {w : Movie} {f : Fax}

theorem Reads.logs (h : Reads e w f) (d : Times a b) :
    Logs (reel e w a b) := by
  have hp (t) (ht : (reel e w a b).Has t) :
      PolyGrowth (fun i => bcNorm 20 (w i (t i))) := by
    apply (polyGrowth_scalePower (Expo.visc * p.B 929)).mono
    filter_upwards [h, d, ht] with i hi hd hti
    have hu : t i ∈ R.life i := Icc_subset_Icc hd.1 hd.2.2 hti
    rw [Real.norm_of_nonneg (jetSupNorm_nonneg ..)]
    exact (hi.fee.cost _ hu).trans (le_abs_self _)
  refine ⟨?_, polyGrowth_scalePower _, ?_, hp, hp, ?_⟩
  · filter_upwards [h, d] with i hi hd
    exact hi.rolls hd.2.1.le (Icc_subset_Icc hd.1 hd.2.2)
  · intro t ht
    apply (polyGrowth_scalePower (p.B 511)).mono
    filter_upwards [h, d.life ht] with i hi hu
    rw [Real.norm_of_nonneg (jetSupNorm_nonneg ..)]
    exact (hi.fee.ambient _ hu).trans (le_abs_self _)
  · intro t x _
    exact Rapid.zero.congr (holds_of_all fun _ => (sub_self _).symm)

theorem Reads.seen (h : Reads e w f) (d : Times a b)
    {y : CapsuleExposure.Fax.X} (hf : Represents f y) :
    Copies (Hyper.mk a) (Hyper.mk b) ((reel e w a b).echo R.r)
      (fun t => SolX.evalLift (SmTime.trace y t)) := by
  intro t ht x X hx
  refine (SolX.evalLift_represents (by decide) (SmTime.trace_at hf (t := Hyper.mk t) rfl) hx).congr ?_
  filter_upwards [h, d.window (raw_Ico.mp ht)] with i hi hu
  exact congrFun (hi.marks.box _ hu) _

end Take

/-! ## Upgrade in the cavity -/

open Take

variable [Scale] [p : Params]

def shush (z : AmbientField.WEnv.X) (a b : Hyper ℝ) : Prop :=
  ∃ c, ∀ t ∈ Ico a b, z.2.2 t = c

theorem cavity_terms [HarmonicTransfer.FarApart] : Terms priceGT rateGT R.r :=
  Terms.radius (by tfast) rateGT_pos (by tfast) (by tfast) (by tfast)

variable [Downbeat] [Cloud]
variable {a b : RepresentativeSequence ℝ} {e : Env} {w : Movie} {f : Fax} {z : AmbientField.WEnv.X}

private theorem cavity_cut (d : Times a b) (ha : Ev i, 1 ≤ a i)
    {t} (ht : (Take.reel e w a b).At t) : Ev i, 1 ≤ t i ∧ t i < lastTime i := by
  filter_upwards [d, ha, ht] with i hd hai hi using
    ⟨hai.trans hi.1, hi.2.trans_le hd.2.2⟩

private theorem heat_speed (d : Times a b) (ha : Ev i, 1 ≤ a i) (he : Represents e z)
    {c} (hc : ∀ t ∈ Ico (Hyper.mk a) (Hyper.mk b), z.2.2 t = c)
    {t} (ht : (Take.reel e w a b).At t) :
    Represents (fun i => (Take.reel e w a b).σ i (t i)) (1 + c) := by
  rw [← hc _ (raw_Ico.mpr ht)]
  refine (Represents.one.add (Rep.atCad he.snd.snd (t := Hyper.mk t) rfl)).congr ?_
  filter_upwards [cavity_cut d ha ht] with i hi
  exact congrArg (1 + ·) (ite_eq_left hi).symm

private theorem sky [Downbeat.Ready] (d : Times a b) (ha : Ev i, 1 ≤ a i) (he : Represents e z) :
    Copies (Hyper.mk a) (Hyper.mk b) (Take.reel e w a b).H
      (fun t => AmbientField.Basin.high.hear (z.1.2 t)) := by
  intro t ht x X hx
  refine (AmbientField.Basin.high.represents_hear
    (Rep.atCad he.fst.snd (t := Hyper.mk t) rfl) hx).congr ?_
  have ht' : (Take.reel e w a b).At t := raw_Ico.mp ht
  filter_upwards [cavity_cut d ha ht', Downbeat.Ready.times] with i hi hu
  change _ = (R.load (e i)).H (t i) (x i)
  rw [R.load, Load.H_mk, ite_eq_left hi.2, R.read,
    ite_eq_right (not_lt.mpr (hu.2.trans ((show (0.30 : ℝ) ≤ 1 by norm_num).trans hi.1)))]

variable [Almanac] [Tests.Cuts] [HarmonicTransfer.FarApart] [KernelTheory]

/-- Low field charges here may even use a full factor of the period.
Viscosity has positive Col value because the real lower bound survives,
not because the price controls inverse viscosity. -/
private theorem tally (h : Reads e w f) (d : Times a b)
    (ha : Ev i, 1 ≤ a i) (he : Represents e z) (hs : shush z (Hyper.mk a) (Hyper.mk b)) :
    ∃ ν σ, Fees (Take.reel e w a b) priceGT ν σ := by
  let v := Take.reel e w a b
  have swirl {t} (ht : v.At t) (x : RepresentativeSequence R3) :
      Fee (fun i => ‖w i (t i) (x i)‖) (Real.exp (p.B 701)) := by
    refine (Fee.power _).of_norm_le ?_
    filter_upwards [h, d.life ht] with i hi hu using hi.fee.sup _ hu _
  have roof {t} (ht : v.At t) (x : RepresentativeSequence R3) :
    Fee (fun i => ‖v.H i (t i) (x i)‖) priceGT := by
    refine ((Fee.power (p.B 511)).mono (by tfast)).of_norm_le ?_
    filter_upwards [h, d.life ht] with i hi hu
    have k := perX_infty_iff.mp (hi.sol.reg.ambient.slice _ hu) 20
    exact (k.norm_le hi.sol.pos _).trans (hi.fee.ambient _ hu)
  obtain ⟨c, hc⟩ := hs
  have visc (t) (ht : v.At t) :
      Represents (fun i => v.ν i (t i)) (cpowN (Expo.visc * -2) * ((1 + c) * z.2.1)) :=
    (represents_cpowN _).mul ((heat_speed d ha he hc ht).mul he.snd.fst)
  refine ⟨_, _, ?_, visc, fun _ => heat_speed d ha he hc,
    fun _ x ht => roof ht x, fun _ x ht => (swirl ht x).mono (by tfast), ?_⟩
  · have ht : v.At a := d.mono fun _ hd => ⟨le_rfl, hd.2.1⟩
    refine (cpowN_pos (Expo.visc * -3)).trans_le ((represents_cpowN _).le (visc a ht) ?_)
    filter_upwards [h, d.life ht] with i hi hu using (hi.fee.visc _ hu).1
  · intro t x ht
    have hs := (Fee.power (p.S 218)).bs (holds_of_all fun _ => scalePower_pos ..)
      (f := fun i => w i (t i)) (swirl ht) x
    refine (((roof ht x).add (hs.const_mul 2)).mono
      (max_le le_rfl (by tfast))).of_norm_le ?_
    filter_upwards [h, d.life ht] with i hi hu
    rw [Reel.vel, Pi.add_apply, Pi.smul_apply]
    refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ?_) (norm_nonneg _)
    exact Icc_subset_Icc_left (by norm_num : -(2 : ℝ) ≤ 1 / 2) (hi.fee.speed _ hu)

variable [Screens] [Engine] [Chronicle] [Downbeat.Ready]

theorem cavity [Moment] {x} {a b : Hyper ℝ}
    (ok : Engine.run.Ok x) (ha : 1 ≤ a) (hab : Short a b) (hb : b ≤ Age.last)
    (hs : shush x.2 a b)
    (amb : Warp a b rateGT widthGT (fun t => AmbientField.Basin.high.hear (x.2.1.2 t))) :
    Warp a b rateGT widthGT (fun t => SolX.evalLift (SmTime.trace (Engine.run.out x) t)) := by
  have h1 : Ev i, 1 ≤ a.seq i := by transfer i [ha]; exact ha
  have d : Times a.seq b.seq := by
    have lt := hab.lt
    rw [Age.last_eq] at hb
    unfold Times
    transfer i [ha, lt, hb]
    exact ⟨le_trans (by norm_num) ha, lt, hb⟩
  obtain ⟨m, hm⟩ := exists_represents x.1
  obtain ⟨e, he⟩ := exists_represents x.2
  obtain ⟨w, f, h, hf, -⟩ := Take.read ok hm he
  obtain ⟨_, _, fees⟩ := tally h d h1 he (by rwa [Hyper.mk_seq, Hyper.mk_seq])
  have roof := sky (w := w) d h1 he
  have tape := h.seen d hf
  rw [Hyper.mk_seq, Hyper.mk_seq] at roof tape
  exact ((Moment.collect (h.logs d) fees a.mk_seq b.mk_seq hab cavity_terms roof amb).use tape).warp

end StableCascade.ExchangeMoments

end

end OAI.MathematicalPhysics.NavierStokes
