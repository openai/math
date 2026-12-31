module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.Stability
public import OAI.NumberTheory.Langlands.Inclusion
public import OAI.NumberTheory.Langlands.MotionAssembly
public import OAI.NumberTheory.Langlands.LevelSetupAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalRunnerMorphAPI
public import OAI.NumberTheory.Langlands.RunnerMorphOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ResolutionRegular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness

/-! Assembly for stability. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Extension

open ArithmeticIntersections Arith ED

lemma exists_regular_model {G : Type} [Group G]
    {R S : Arith} [R.Compatible] [S.Compatible]
    {D : R.wires.SubRightAct (TimeGroup G)}
    [Resolutions] [RegularResolutionAPI] (hd : D.sub.Regular) (c : Bool)
    {f : Map R S} (hf : f.Strong)
    (hc : S.FormComplete) :
    ∃ M, Valid D c M ∧ M.R.Coherent ∧ M.R.Trimmed ∧ M.R.IsDense := by
  let A := D.sub.arithModel
  let N : Model D := ⟨S, hf.neutral.seq S.nInclT, hf.neutralBased.emb.comp D.sub.incl⟩
  have d {X} (p : D.sub.sys.pred X) : N.d p = A.d p := hf.neutralBased.d_cut hf.d (D.sub.incl p)
  have reg : N.Regular := by
    refine ⟨inferInstanceAs S.Coherent, hd.complete, ?_, ?_⟩
    · intro X
      simpa only [d] using hd.dense X
    · intro X J x
      have eq : N.tiltSup J x = A.tiltSup J x := by
        simp only [WireSys.ArithModel.tiltSup,d]
      refine Eq.trans ?_ ((hd.optimized J x).trans eq.symm)
      have cut p : f.g.sub (A.cut (X := X) p) = N.cut p := (hf.wireEmb_app _).symm
      have k := hf (A.bundle X) (J.map fun p => (p.1,A.cut p.2)) x
      simp only [List.map_map,Function.comp_def,cut] at k
      exact k
  have v := ResolutionAPI.valid (close := c) N (fun _ => hc)
  have g := reg.good v
  exact ⟨_,⟨v.full,v.generates,v.complete,fun p => (v.d_eq p).trans (d p)⟩,
    g.coherent,g.trimmed,g.dense⟩

lemma valid_model {G : Type} [Group G] {R : Arith} [R.Compatible]
    {D : R.wires.SubRightAct (TimeGroup G)}
    [Resolutions] [RegularResolutionAPI] [LimitsAPI] [DiagonalAPI] [FormCompleteAPI]
    (hd : D.sub.Regular) (c : Bool) :
    ∃ M, Valid D c M ∧ M.R.Coherent ∧ M.R.Trimmed ∧ M.R.IsDense := by
  obtain ⟨S,l,_,_,_⟩ := LimitsAPI.wide UFrame.omega (fun _ => R)
  obtain ⟨_,⟨d⟩⟩ := DiagonalAPI.wide l
  exact exists_regular_model hd c d.strong (FormCompleteAPI.limit l)

variable [Division] [Division.Laws] [PencilExtension.{0}]
  [Resolutions] [RegularResolutionAPI] [BasedLifts] [BasedTestAPI] [BasedUniqueAPI] [HeightAPI]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {R S T : Arith} [R.Full] [S.Full] [T.Full]

lemma stable_via
    {D : R.wires.SubRightAct (TimeGroup G)} {E : S.wires.SubRightAct (TimeGroup G)}
    {F : T.wires.SubRightAct (TimeGroup G)} {s : Scalar R} {t : Scalar S} {u : Scalar T}
    (hd : ∀ c, D.HeightSetup s c)
    (he : ∀ {c}, (c = true → S.FormComplete) → E.HeightSetup t c)
    (ht : F.HeightSetup u true)
    {f : Map R S} {hf : f.Strong} {g : Map S T} {hg : g.Strong}
    (car : hf.wireEmb.Carries D E) (car' : hg.wireEmb.Carries E F)
    (sc : ∀ a, f.cT.mapUnit (s a) = t a) (sc' : ∀ a, g.cT.mapUnit (t a) = u a)
    (reg : E.sub.Regular)
    (exhaust : ∀ c (i : D.heightRep s c →ₗᵢ[ℂ] F.heightRep u true),
      (∀ z x, i ((D.heightRep s c).ρ z x) = (F.heightRep u true).ρ z (i x)) →
        Function.Surjective i) :
    Stable D s E t hf := by
  have vd c : Valid D c (D.sub.horiz c).toArithModel := valid_horiz (hd c).form
  have ve : E.HeightSetup t false := he (by simp)
  have vt : Valid F true (F.sub.horiz true).toArithModel := valid_horiz ht.form
  have place {c} {N : Model E} (hn : Valid E c N) :
      ∃ k : Marks N.R (F.heightRep u true), Marked E t N k := by
    obtain ⟨_,hm⟩ := exists_lift car' hn vt (by cases c <;> decide)
    exact ⟨_,hm.marked_pull hn vt ve.scales ht.scales ve.scalar ht.scalar sc' (actual_good ht)⟩
  refine
    { car := car
      scales_left := (hd false).scales
      scales_right := ve.scales
      scalar_left := (hd false).scalar
      scalar_right := ve.scalar
      translate_left := fun h => h.translated (hd false).scales
      translate_right := fun h => h.translated ve.scales
      horizontal := fun {M N m} _ {_} _ {_} h =>
        (based_similarity m (hd false).scalar ve.scalar sc).horiz h
      left := fun c => ⟨vd c,D.unitary_heightRep _ _,actual_good (hd c),actual_total (hd c)⟩
      right := fun c h =>
        ⟨valid_horiz h,E.unitary_heightRep _ _,actual_good (he h),actual_total (he h)⟩
      model := fun c => exists_regular_model reg c hg (ht.form rfl)
      height := ?_
      inclusion := fun hn => exists_lift car (vd _) hn
      stable := ?_ }
  · intro c N hn
    obtain ⟨k,hk⟩ := place hn
    obtain ⟨m,hm⟩ := exists_lift car (vd c) hn le_rfl
    have pull := hm.marked_pull (vd c) hn (hd c).scales ve.scales (hd c).scalar ve.scalar sc hk
    obtain ⟨i,r⟩ := Marks.exists_relates (actual_good (hd c)) pull (actual_total (hd c))
    exact ⟨_,k,F.unitary_heightRep _ _,hk,
      Marks.total_of_pull (based_similarity m (hd c).scalar ve.scalar sc)
        (r.total (actual_total (hd c)) (exhaust c i r.equiv))⟩
  · intro c c' N H k m hn hk hm
    have pull :=
      hm.marked_pull (vd c) hn (hd c).scales ve.scales (hd c).scalar ve.scalar sc hk.marked
    obtain ⟨i,r⟩ := Marks.exists_relates (actual_good (hd c)) pull (actual_total (hd c))
    obtain ⟨_,h⟩ := place hn
    obtain ⟨j,u⟩ := Marks.exists_relates hk.marked h hk.total
    have surj := exhaust c (j.comp i)
      (fun z x => (congrArg j (r.equiv z x)).trans (u.equiv z _))
    refine ⟨i,r,fun x => ?_⟩
    obtain ⟨y,hy⟩ := surj (j x)
    exact ⟨y,j.injective hy⟩

variable [Jet.SetupAPI] [OptimizationAPI] [SetupPricesAPI] [PhaseCarriesAPI]
  [LevelSetupAPI] [RunAPI] [RunnerMorphAPI] [RatesAPI] [EvalMPAPI]
  [LimitsAPI] [DiagonalAPI] [FormCompleteAPI]
  [HaveMotionSpectrum] [ModesTheory.{0}] [FocusAPI] [BesselAPI]

open _root_.MeasureTheory in
lemma stabilityAPI (sv : ∀ (B : Base) [B.Valid], Scalar.Valid B.scalar) :
    StabilityAPI where
  along hm _ _ _ f hf := by
    obtain ⟨_,_,p⟩ := hm.exists_runSetup
    obtain ⟨_,_,_,_,_,g⟩ := RunnerMorphAPI.forward p.toUnitPhase (sv _) hf
    exact ⟨_,_,g.right.toPhase.isLevel g.right.full,g.strong,g.place,g.retained,g.motion⟩
  stable {B} _ {G} _ _ _ _ _ {m} hm {S} _ _ {f} {Q} {n} hn h := by
    obtain ⟨_,l,p⟩ := hm.exists_runSetup
    obtain ⟨_,l',q⟩ := hn.exists_unitPhase
    let s : Scalar B.R := B.scalar
    let t : Scalar S := fun a => f.cT.mapUnit (s a)
    have hs : s.Valid := sv B
    have ht : t.Valid := hs.post f.toTMap
    obtain ⟨T,_,_,a,full,tr,_⟩ := LimitsAPI.trim UFrame.omega (fun _ => S)
    obtain ⟨g,⟨dg⟩⟩ := DiagonalAPI.diag a.pass
    obtain ⟨_,_,l'',b,u,r⟩ := RunnerMorphAPI.forward q ht dg.strong
    have z : l''.RunSetup b := ⟨r.right,full,tr, FormCompleteAPI.limit a⟩
    have := p.ambient
    have := q.prices.ambient
    refine stable_via (fun c => p.toUnitPhase.heightSetup hs (fun _ => p.form))
      (fun hc => q.heightSetup ht hc) (r.right.heightSetup r.right_valid (fun _ => z.form))
      (PhaseCarriesAPI.carries h.strong p.toPhase p.full q.toPhase q.full h.place h.retained h.motion)
      r.toPhaseMorph.carries (fun _ => rfl) r.scalar (regular q) ?_
    intro c i hi
    have eq : Set.EqOn m.law n.law m.retained := by
      intro a ha
      have v : m.h a ∘ f.eval (B.P.place a) (Q.place a) = n.h a := funext (h.motion ha)
      have mp := f.eval_mp (h.place a)
      rw [m.law_eq_map a (p.toPhase.motion.measurable _).aemeasurable,
        n.law_eq_map a (q.toPhase.motion.measurable _).aemeasurable]
      unfold PrimePlaces.law
      rw [← mp.map_eq, Measure.map_map (p.toPhase.motion.measurable _) mp.measurable, v]
    have rates := RatesAPI.compare p.prices z.prices (h.retained.trans r.retained)
      (eq.trans (h.retained ▸ r.toPhaseMorph.laws))
    have bd := runnerBound p hs c
    have bound : SpectrumBound (modeMeasure m.retainedᶜ m.law) l.RegularLSC l.slotCost
        (b.heightRep u true) :=
      { wave := bd.wave
        admits := bd.admits
        small := bd.small
        unitary := b.unitary_heightRep _ _
        bessel := fun g hg => by
          rw [rates.cost hg.eligible]
          exact (BesselAPI.claims z r.right_valid).bessel true (rates.regularLSC ▸ hg) }
    exact bound.surjective (hm.motionSpectrum c).pair_finrank i hi

end OAI.NumberTheory.Langlands.FundamentalCurve.Extension
