module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AtWork
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.QuietSolutionOnTimeSlabs
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.VacuumFeedback.Shore

open Analysis.AsymptoticField Packet ExteriorPotential
open scoped FastPack Pointwise

/-!
## Bounds in the vacuum shim

The geometry changes are small even in the norm on pairs: the larger
bed restoration is the *same* in both worlds and changes involving the
tiny inputs are cheap even paying for inverse duo gap. Hence the combined
pressure and readout changes are small by the mixed vacuum bound.
-/

section

variable [Scale]

abbrev height : ℝ := Real.exp (-0.30)

/-- For the bed terms. -/
abbrev pond : ℝ := Real.exp (-5e23)

/-- Geometry relative tolerance. -/
abbrev delta : ℝ := Real.exp (-4e23)

variable [AxisymmetricTransport] [Vacuum]

/-! ## The case without seam pressure or incident -/

section Dry
variable {a : Shore} (s : Scene)

omit [Vacuum] in
private lemma dry_f (h : a.DryStart) (e) (valid : Valid (a.y s e)) :
    a.f s e = a.preFlux s e := by
  rw [f, h.p, h.w, (inc_zero valid).incCorr, add_zero]

private lemma dry_pr (h : a.DryStart) (e) (valid : Valid (a.y s e)) :
    a.pr s e = pressure e (a.y s e) (a.f s e) := by
  rw [pr, h.p, h.w, fullPressure_zero _ valid]

private lemma silence [ExteriorPotential.API] [Challenge] [BedLaw] (h : a.DryStart)
    (y : Silent s.diY) (f : Silent s.iF)
    (i : Valid s.engine.iY) (o : Valid s.oY) (v : ∀ e, Valid (a.y s e)) :
    Silent (a.inner s) ∧ Silent (a.outer s) := by
  constructor
  · have e : AxisymmetricTransport.ip =
      pressure .inner AxisymmetricTransport.iY AxisymmetricTransport.iF := BedLaw.law.ip_eq
    rw [inner, h.ip, sub_zero, dry_pr s h _ (v _), e]
    have b : Valid AxisymmetricTransport.iY := BedLaw.law.valid_iY
    apply Silent.sub
    · refine (all_silent_sub (v _) b ?_ ?_).pressure _
      · rw [Shore.y, add_assoc, add_sub_cancel_left]
        exact y.add (h.dy _)
      · rw [dry_f s h _ (v _), preFlux, add_assoc, add_sub_cancel_left]
        exact f.add (h.df _)
    · exact (all_silent i f).pressure _
  · rw [outer, h.ip, sub_zero, dry_pr s h _ (v _)]
    refine ((all_silent_sub (v _) o ?_ ?_).pressure _).sub h.jump
    · rw [Shore.y, add_sub_cancel_left]
      exact h.dy _
    · rw [dry_f s h _ (v _), preFlux, add_sub_cancel_left]
      exact h.df _

end Dry

variable [Challenge]

section Duo

/-- Virtual geometry together with a comparison to actual. -/
private structure Pair (a : Duo Shore) (s : Duo Scene) (e : Side) (Y F : Duo Skt) : Prop where
  area : Clear (fun i => Y i - half) height
  flux : Clear F 1
  dy : Clear (fun i => (a i).y (s i) e - Y i) pond
  df : Clear (fun i => (a i).preFlux (s i) e - F i) pond

variable {a : Duo Shore} {s : Duo Scene} {e : Side} {Y F : Duo Skt}
  (ha : ∀ i : World, Admissible i.width (a i))

omit [AxisymmetricTransport] [Vacuum] in
private lemma tiny {u : Duo Skt} (hu : ∀ i : World, Pale i.width (u i) radius) :
    Clear u pond := (Clear.small hu).mono (by tfast)

include ha in
private lemma toInner [BedEst] (hs : Scene.Bounds s) :
    Pair a s .inner (fun i => (s i).engine.iY) (fun i => (s i).iF) where
  area := hs.boreY
  flux := hs.iF.clear
  dy := by
    have eq (b d c h : Skt) : b + d + c - (h + d) = b - h + c := by
      rw [add_sub_right_comm, add_sub_add_right_eq_sub]
    simp only [ElasticDrive.State.iY, ← ExteriorPotential.half_real, y, Scene.diY, eq]
    have p := (BedEst.base_iY.sub ExteriorPotential.half_base).pale (w := .narrow) BedEst.norm_iY_sub
    exact ((Clear.const p).add (tiny (fun i => (ha i).dy _))).mono (by tfast)
  df := by
    have eq (b d c : Skt) : b + d + c - d = b + c := by
      rw [add_sub_right_comm, add_sub_cancel_right]
    simp only [preFlux, eq]
    have p := BedEst.base_iF.pale (w := .narrow) BedEst.norm_iF
    exact ((Clear.const p).add (tiny (fun i => (ha i).df _))).mono (by tfast)

include ha in
private lemma toOuter [BedEst] (hs : Scene.Bounds s) :
    Pair a s .outer (fun i => (s i).oY) (fun i => (s i).oF) where
  area := hs.roofY
  flux := hs.roofF
  dy := by
    simp only [y, add_sub_cancel_left]
    exact tiny (fun i => (ha i).dy _)
  df := by
    simp only [preFlux, add_sub_cancel_left]
    exact tiny (fun i => (ha i).df _)

omit [Vacuum] in
private lemma Pair.area' (h : Pair a s e Y F) (i) :
    Pale i.width ((a i).y (s i) e - half) height := by
  have w := (h.dy.pale i).add (h.area.pale i)
  rw [sub_add_sub_cancel] at w
  exact w.mono (by tfast)

variable [WSharpAPI] [LowQual]
include ha

private lemma Pair.df' (h : Pair a s e Y F) :
    Clear (fun i => (a i).f (s i) e - F i) pond := by
  simp only [f, add_sub_right_comm]
  exact (h.df.add (Clear.small (fun i =>
    (inc_pale (h.area' i) ((ha i).p _) ((ha i).w _)).incCorr))).mono (by tfast)

private lemma Pair.flux' (h : Pair a s e Y F) (i) :
    Pale i.width ((a i).f (s i) e) 1 := by
  have w := ((h.df' ha).pale i).add (h.flux.pale i)
  rw [sub_add_cancel] at w
  exact w.mono (by tfast)

variable [ExteriorPotential.API]

private lemma sound [BedEst] [BedLaw] (hs : Scene.Bounds s) (i) :
    Sound i.width (a i) (s i) := by
  have u := toInner ha hs
  have v := toOuter ha hs
  have y (e : Side) : Pale i.width ((a i).y (s i) e - half) height := by
    cases e
    · exact u.area' i
    · exact v.area' i
  have valid e : Valid ((a i).y (s i) e) := (y e).norm
  have f (e : Side) : Pale i.width ((a i).f (s i) e) 1 := by
    cases e
    · exact u.flux' ha i
    · exact v.flux' ha i
  refine {
    y := y
    f := f
    inner_y := (u.dy.pale i).mono (by tfast)
    inner_f := ((u.df' ha).pale i).mono (by tfast)
    outer_y := ?_
    outer_f := ?_
    silence dry := silence _ dry (hs.diY.silent i) (hs.iF.silent i)
      (u.area.pale i).norm (v.area.pale i).norm valid
    f_dry dry e := dry_f _ dry e (valid e)
    pr_dry dry e := dry_pr _ dry e (valid e)
  }
  · have h := (v.dy.pale i).add (hs.doY.clear.pale i)
    rw [Scene.oY, ← sub_sub, sub_add_cancel] at h
    exact h.mono (by tfast)
  · have h := ((v.df' ha).pale i).add (hs.doF.clear.pale i)
    rw [Scene.oF, ← sub_sub, sub_add_cancel] at h
    exact h.mono (by tfast)

/-! ## Vacuum changes -/

private abbrev small := Real.exp (-3e23)

private lemma Pair.pr_sub (h : Pair a s e Y F) :
    Clear (fun i => (a i).pr (s i) e - ExteriorPotential.pressure e (Y i) (F i)) small := by
  have eq (i) := fullPressure_zero e (h.area.pale i).norm (F i)
  simp only [pr, ← eq]
  refine (fullPressure_clear_sub (p := 0) (w := 0) e h.area h.flux
    (Clear.zero.mono (by tfast)) (Clear.zero.mono (by tfast))
    (d := delta) (by tfast) (by tfast)
    (h.dy.mono (by tfast)) ((h.df' ha).mono (by tfast)) ?_ ?_).mono (by tfast)
  · rw [sub_zero]
    exact (tiny (fun i => (ha i).p _)).mono (by tfast)
  · rw [sub_zero]
    exact (tiny (fun i => (ha i).w _)).mono (by tfast)

private lemma Pair.cvt_sub (h : Pair a s e Y F) :
    Clear (fun i => cvt e (Y i) (F i) -
      cvt e ((a i).y (s i) e) ((a i).f (s i) e)) small := by
  have w := (all_clear_sub h.area h.flux
    (d := delta) (by tfast) (by tfast)
    (h.dy.mono (by tfast)) ((h.df' ha).mono (by tfast))).cvt e
  simpa only [Pi.neg_def, neg_sub] using w.neg.mono (l := small) (by tfast)

variable [Meters] [Capacity] [MetersLaw]

section Read
omit [AxisymmetricTransport] [Vacuum] [WSharpAPI] [LowQual] [ExteriorPotential.API] ha

omit [Challenge] [Meters] [MetersLaw] in
lemma tiny_goal {w} {f : Cap.Goal} (h : ‖f‖ ≤ Real.exp (-3e23))
    (b : ∀ l, Cap.Slow w (f l)) :
    emissionTimescale • f ∈ cpowN (-1e23) • Cap.goalBox w := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (cpowN_pos _).ne', smul_smul]
  refine ⟨?_, fun l => Cap.Slow.smul_real (b l) _⟩
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (by tfast)

omit [Challenge] in
private lemma read_mem {w} {v : Skt} (h : Pale w v small) :
    (emissionTimescale • fun l => readProbe l v) ∈ cpowN (-1e23) • Cap.goalBox w :=
  tiny_goal ((pi_norm_le_iff_of_nonneg h.nonneg).mpr fun _ =>
    (norm_readProbe_le _ _).trans h.norm) (fun _ => readProbe_rate _ h.macro)

private lemma read_duo {v : Duo Skt} (h : Clear v small) :
    (emissionTimescale • fun i l => readProbe l (v i)) ∈
      duoSet (fun w => cpowN (-1e23) • Cap.goalBox w) := by
  have eq : duoDiff (fun i (l : ObsKey degree) => readProbe l (v i)) =
      fun l => readProbe l (duoDiff v) :=
    funext fun _ => duoDiff_mapC _ v
  refine ⟨fun i => read_mem (h.pale i), ?_⟩
  rw [duoDiff_smul, eq]
  exact read_mem h.pale_diff

end Read

lemma works [SceneRule] [SceneLaw] [BedEst] [BedLaw]
    (hs : SceneRule.test s) : Works a s := by
  have hs := SceneLaw.bounds hs
  have u := toInner ha hs
  have v := toOuter ha hs
  have ip := tiny (fun i => (ha i).ip)
  have jump := tiny (fun i => (ha i).jump)
  refine ⟨sound ha hs, ?_, ?_, ?_⟩
  · simp only [inner, sub_right_comm _ AxisymmetricTransport.ip (ExteriorPotential.pressure ..)]
    have b := Clear.const (BedEst.base_ip.pale BedEst.norm_ip)
    exact ((((u.pr_sub ha).sub b).sub ip).smul emissionTimescale).mono (by tfast)
  · exact ((((v.pr_sub ha).sub ip).sub jump).smul emissionTimescale).mono (by tfast)
  · unfold jet
    simpa only [ContinuousLinearMap.map_sub] using read_duo (u.cvt_sub ha)

end Duo

end

/-! ## Disc property of the vacuum shim -/

variable [Scale] [Challenge] [AxisymmetricTransport] [Vacuum] [SceneRule] [SceneLaw] [SceneRigLaw]
  [Meters] [Capacity] [MetersLaw] [ExteriorPotential.API] [WSharpAPI] [LowQual]
  {a : 𝓡 → Duo Shore} {s : 𝓡 → Duo Scene}

lemma disc [BedEst] [BedLaw] (da : Disc a) (ds : Disc s)
    (ha : ∀ z, ‖z‖ < 1 → ∀ i : World, Admissible i.width (a z i))
    (hs : ∀ z, ‖z‖ < 1 → SceneRule.test (s z)) : MapsDisc a s := by
  have virt z hz := SceneLaw.bounds (hs z hz)
  have valid i e z hz := ((works (ha z hz) (hs z hz)).sound i).valid e
  have shore i e := (da.apply i).fst.apply e
  have diY i := (SceneRigLaw.diY ds hs).apply i
  have iY i : Disc fun z => (s z i).engine.iY := (Disc.const _).add (diY i)
  have oY i : Disc fun z => (s z i).oY :=
    (Disc.const _).add ((SceneRigLaw.doY ds hs).apply i)
  have iF i := (SceneRigLaw.iF ds hs).apply i
  have oF i : Disc fun z => (s z i).oF :=
    (Disc.const _).add ((SceneRigLaw.doF ds hs).apply i)
  have y i e : Disc fun z => (a z i).y (s z i) e := by
    cases e
    · exact ((Disc.const _).add (diY i)).add (shore i _).fst
    · exact (oY i).add (shore i _).fst
  have p i e := (shore i e).snd.snd.fst
  have w i e := (shore i e).snd.snd.snd
  have f i e : Disc fun z => (a z i).f (s z i) e := by
    unfold Shore.f
    refine Disc.add ?_ (inc_disc (y i e) (p i e) (w i e) (valid i e)).incCorr
    cases e
    · exact ((Disc.const _).add (iF i)).add (shore i _).snd.fst
    · exact (oF i).add (shore i _).snd.fst
  have pr i e : Disc fun z => (a z i).pr (s z i) e :=
    fullPressure_disc _ (y i e) (f i e) (p i e) (w i e) (valid i e)
  have ip i := (da.apply i).snd.fst
  have bore i := all_disc (iY i) (iF i) fun z hz => ((virt z hz).boreY.pale i).norm
  have ext i := all_disc (oY i) (oF i) fun z hz => ((virt z hz).roofY.pale i).norm
  have act i := all_disc (y i .inner) (f i .inner) (valid i .inner)
  exact ⟨y, f, pr,
    .pi (fun i => (((pr i _).sub (Disc.const _)).sub ((bore i).pressure _)).sub (ip i)),
    .pi (fun i => (((pr i _).sub ((ext i).pressure _)).sub (ip i)).sub (da.apply i).snd.snd),
    .pi fun i => .pi fun l =>
      (((bore i).cvt _).map ((readProbe l).restrictScalars 𝓡)).sub
      (((act i).cvt _).map ((readProbe l).restrictScalars 𝓡))⟩

end HarmonicTransfer.VacuumFeedback.Shore

end

end OAI.MathematicalPhysics.NavierStokes
