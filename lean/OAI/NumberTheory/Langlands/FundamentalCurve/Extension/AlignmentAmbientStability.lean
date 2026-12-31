module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.OnTail
public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotSetup.SetupHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSpectrum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSlice
import OAI.NumberTheory.Langlands.HilbRep.ModeDecomp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.RunnerMorphOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairSparse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CharMoment
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI

/-!
# Stability for ambient extensions

Pull models along the trim without changing their heights. Transfer the
stability law from there.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Extension
open ArithmeticIntersections Arith ED
open scoped Ac

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
    {G : Type} [Group G]
    {D : R.wires.SubRightAct (TimeGroup G)} {E : S.wires.SubRightAct (TimeGroup G)}
    {f : Map R S} {hf : f.Strong}

private lemma wire_surj (onto : Function.Surjective f.c.obj) (Y : S.N) :
    ∃ X, Nonempty (IsoA (hf.neutral X) Y) := by
  obtain ⟨X,e⟩ := onto (S.ofN Y).obj
  have yn : NeutralObj (f.c X) := e.symm ▸ Bundle.neutral_iff.mp (S.neutral_ofN Y)
  have xn : NeutralObj X := ⟨(f.deg_eq _).symm.trans yn.deg, fun U => f.deg_subC U ▸ yn.nonpos _⟩
  let i : IsoA (f.c X) (S.ofN Y).obj := e ▸ .refl _
  exact ⟨xn.inN,⟨⟨i.hom,i.inv,i.hom_inv,i.inv_hom⟩⟩⟩

variable {N : Model E} {c : Bool}

public lemma pull_valid [R.Coherent] [S.Coherent]
    (car : hf.wireEmb.Carries D E)
    (onto : Function.Surjective f.c.obj)
    (cuts : ∀ X, Function.Surjective (fun p : D.sub.sys.pred X => car.emb p))
    (h : Valid E c N) :
    Valid D c (pullModel car N) where
  complete := h.complete
  degree := pullModel_d car h
  full := by
    intro X p
    obtain ⟨q,hq⟩ := h.full (X := hf.neutral X) p
    obtain ⟨r,rfl⟩ := cuts X q
    exact ⟨r,hq⟩
  generates := by
    constructor
    · intro Y
      obtain ⟨X,Z,i,p,hi,hp⟩ := h.generates.generic Y
      obtain ⟨X',⟨e⟩⟩ := wire_surj (hf := hf) onto X
      exact ⟨X',Z,i ≫ₐ _,p,hi.seq ((N.F.toAF.seq N.R.gen).iso e).inv_monic,hp⟩
    · intro Y M
      have le : N.F.toAF.intervals Y ⊆ (pullModel car N).F.toAF.intervals Y := by
        rintro L ⟨X,hX⟩
        obtain ⟨X',⟨e⟩⟩ := wire_surj (hf := hf) onto X
        refine ⟨X',?_⟩
        let i := N.F.toAF.iso e
        let g := N.R.gen.iso i
        have eq : (N.bundle (hf.neutral X')).form.reframe g = (N.bundle X).form := by
          rw [Form.reframe_eq_iff,Bundle.integral_form, Bundle.integral_form]
          exact ⟨⟨i.hom,rfl⟩,⟨i.inv,rfl⟩⟩
        have step := (N.bundle (hf.neutral X')).form.interval_reframe g
        rw [eq] at step
        exact step.trans hX
      have k := h.generates.forms Y M
      split_ifs at k ⊢
      · exact closure_mono le k
      · exact le k

variable [TopologicalSpace G] [Division] {s : Scalar R} {t : Scalar S}
  {H : HilbRep (TimeGroup G)}

private lemma move_good {T : Arith} {k : Marks T H} {u : Scalar T}
    {a b : TimeGroup G → AF T.B T.B} (h : k.Good u a)
    (horiz : ∀ {d : Type} [Fintype d] {A : Diagram d T.B}, u.Horizontal A →
      ∀ z, u.Horizontal (A.post (b z)))
    (iso : ∀ {d : Type} [Fintype d] (A : Diagram d T.B) z,
      (A.post (a z)).IsoOn (A.post (b z)) Set.univ) :
    k.Good u b :=
  { h with
    horizontal := horiz
    action := by
      intro d _ A ha z x
      rw [← h.iso (h.horizontal ha z) (horiz ha z) (iso ..)]
      exact h.action ha z x }

public lemma pull_height [BasedLiftAPI c] [BasedUniqueAPI] [BasedTestAPI]
    (car : hf.wireEmb.Carries D E)
    (sd : D.ScalesDegree) (se : E.ScalesDegree)
    (hs : s.Valid) (ht : t.Valid) (sc : ∀ a, f.cT.mapUnit (s a) = t a)
    (h : Valid D c (pullModel car N)) (hn : Valid E c N) (k : Marks N.R H) :
    HeightLaw D s (pullModel car N) k ↔ HeightLaw E t N k := by
  let M := pullModel car N
  have i : Lift car M N (BasedMap.id M.F) := by
    intro X p
    exact BasedAddMap.id_cut ..
  have iso {d : Type} [Fintype d] (A : Diagram d N.R.B) (z) :
      (A.post (shift D M z)).IsoOn (A.post (shift E N z)) Set.univ := by
    obtain ⟨j⟩ := i.square_iso h hn sd se z
    let e W := j.c.app (N.R.obj (A W))
    exact ⟨fun W => (e W).hom, fun W => (e W).inv,
      fun _ _ _ _ f => j.c.natural (N.R.obj.map (A.map f)),
      fun _ _ _ _ f => j.c.symm.natural (N.R.obj.map (A.map f)),
      fun W _ => ⟨(e W).hom_inv,(e W).inv_hom⟩⟩
  have eq : scalar D s M = scalar E t N := by
    funext a
    change (hf.neutral.seq N.F).mapUnit (s a) = N.F.mapUnit (t a)
    have e : hf.neutral.mapUnit (s a) = t a := sc a
    rw [← e]
    generalize hf.neutral = u
    generalize N.F = v
    change (v.unit.hom ≫ₐ v.map u.unit.hom) ≫ₐ v.map (u.map (Y := tUnit R.N) (s a)) ≫ₐ
      v.map u.unit.inv ≫ₐ v.unit.inv = _
    simp only [TFun.mapUnit, AF.map_seq, Mor.seq_assoc]
  constructor
  · intro l
    refine ⟨l.unitary, move_good ?_ (fun ha z => (hn.translate_similarity ht se z).choose_spec.horiz ha)
      iso, ?_⟩
    · exact eq ▸ l.marked
    · exact eq ▸ l.total
  · intro l
    refine ⟨l.unitary, move_good ?_ (fun ha z => (h.translate_similarity hs sd z).choose_spec.horiz ha)
      (fun A z => (iso A z).symm), ?_⟩
    · exact eq.symm ▸ l.marked
    · exact eq.symm ▸ l.total

omit [Division] in
private lemma onto {H J : HilbRep (TimeGroup G)} (d : H.TimeDecomp) (e : J.TimeDecomp)
    (h : H.Unitary) (k : J.Unitary) (same : ∀ p, d.mult p = e.mult p)
    (f : H →ₗᵢ[ℂ] J) (hf : ∀ z x, f (H.ρ z x) = J.ρ z (f x)) :
    Function.Surjective f := by
  have hall : (⨆ p, J.mode p) ≤ f.toLinearMap.range := by
    refine iSup_le fun p => ?_
    have := e.finiteDimensional_mode k p
    have eq : (H.mode p).map f.toLinearMap = J.mode p := by
      apply Submodule.eq_of_le_of_finrank_le (HilbRep.map_isotypic _ hf)
      rw [← ((H.mode p).equivMapOfInjective _ f.injective).finrank_eq, d.finrank_mode h,
        e.finrank_mode k,same]
    exact eq.symm.le.trans LinearMap.map_le_range
  exact fun x => closure_minimal hall f.isometry.isClosedEmbedding.isClosed_range (e.denseModes x)

end OAI.NumberTheory.Langlands.FundamentalCurve.Extension

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Extension

open ArithmeticIntersections Arith ED

variable [Division] [HaveMotionSpectrum]
    {B : Base} [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {m : PrimeMotion B.P G}

private lemma exhaust (hm : m.IsLevel) {c c' : Bool} {H : HilbRep (TimeGroup G)}
    (i : m.heightRep B.scalar c →ₗᵢ[ℂ] H)
    (hi : ∀ z x, i ((m.heightRep B.scalar c).ρ z x) = H.ρ z (i x))
    (iso : ∃ g : m.heightRep B.scalar c' ≃ₗᵢ[ℂ] H, ∀ z x,
      g ((m.heightRep B.scalar c').ρ z x) = H.ρ z (g x)) :
    Function.Surjective i := by
  let := m.toWave
  obtain ⟨g,hg⟩ := iso
  obtain ⟨hu,d,hd⟩ := (hm.motionSpectrum c).realizes
  obtain ⟨hv,e,he⟩ := (hm.motionSpectrum c').realizes
  have on : Function.Surjective (g.symm.toLinearIsometry.comp i) := by
    apply onto d e hu hv (fun p => Nat.cast_injective ((hd p).symm.trans (he p)))
    intro z x
    apply g.injective
    change g (g.symm (i _)) = g ((m.heightRep B.scalar c').ρ z (g.symm (i _)))
    rw [hg, g.apply_symm_apply, g.apply_symm_apply, hi]
  intro y
  obtain ⟨x,hx⟩ := on (g.symm y)
  exact ⟨x,g.symm.injective hx⟩

variable [Division.Laws] [PencilExtension.{0}]
    [TapeMap.CoreMapAPI] [CoreAPI]
    [TrimStrict] [TrimFactorAPI] [ReflectionAPI] [EvalMPAPI] [StabilityAPI]
    [Jet.SetupAPI] [OptimizationAPI] [HeightAPI]
    [Resolutions] [BasedLifts] [BasedUniqueAPI] [BasedTestAPI]

public theorem stable_ambient
    [B.R.Ambient] {S : Arith} [S.Ambient] {Q : PrimePlaces S} {n : PrimeMotion Q G}
    (hm : m.IsLevel) (hn : n.IsLevel)
    {f : Map B.R S} (hf : f.Strong) (tail : OnTail f m n)
    (model : n.D.sub.Regular → ∀ c, ∃ N : Model n.D,
      Valid n.D c N ∧ N.R.Coherent ∧ N.R.Trimmed ∧ N.R.IsDense) :
    Stable m.D B.scalar n.D (fun a => f.cT.mapUnit (B.scalar a)) hf := by
  obtain ⟨T,_,_,_,j,k,P,r,hj,je,jon,hr,along,tail',sc⟩ := tail_through hm hf tail
  let s : Scalar B.R := B.scalar
  let t : Scalar S := fun a => f.cT.mapUnit (s a)
  let u : Scalar T := fun a => k.cT.mapUnit (s a)
  have stab : Stable m.D s r.D u along.strong := StabilityAPI.stable hm hr along
  have ht : t.Valid := stab.scalar_left.post f.toTMap
  obtain ⟨_,_,full,p⟩ := hn.exists_witness
  have setup := p.slotSetup full
  have h {c} (hc : c = true → S.FormComplete) : n.D.HeightSetup t c := setup.heightSetup ht c hc
  have se := (h (c := false) (by simp)).scales
  have car := tail.carries hm hn hf
  have car' := tail'.carries hr hn hj
  have valid {c} {N : Model n.D} :=
    pull_valid (c := c) (N := N) car' jon (tail'.onto hr hn hj je)
  have height {c} {N : Model n.D} (v : Valid n.D c N) {H : HilbRep (TimeGroup G)}
      (l : Marks N.R H) : HeightLaw r.D u (pullModel car' N) l ↔ HeightLaw n.D t N l :=
    pull_height car' stab.scales_right se stab.scalar_right ht (fun _ => sc _) (valid v) v _
  refine
    { car := car
      scales_left := stab.scales_left
      scales_right := se
      scalar_left := stab.scalar_left
      scalar_right := ht
      translate_left := stab.translate_left
      translate_right := fun v => v.translated se
      horizontal := fun {M N i} _ {_} _ {_} hx =>
        (based_similarity i stab.scalar_left ht (fun _ => rfl)).horiz hx
      left := stab.left
      right := fun c hc =>
        ⟨valid_horiz hc,n.D.unitary_heightRep _ _, actual_good (h hc), actual_total (h hc)⟩
      model := model setup.good.optimizerLaws.D_regular
      height := ?_
      inclusion := fun v => exists_lift car (stab.left _).1 v
      stable := ?_ }
  · intro c N v
    obtain ⟨H,l,hl⟩ := stab.height (valid v)
    exact ⟨_,_,(height v l).mp hl⟩
  intro c c' N H l a v hl ha
  have x := stab.left c
  have pull := ha.marked_pull x.1 v stab.scales_left se stab.scalar_left ht (fun _ => rfl) hl.marked
  obtain ⟨i,rel⟩ := Marks.exists_relates x.2.marked pull x.2.total
  exact ⟨i,rel,exhaust hm i rel.equiv (stab.iso (valid v) ((height v l).mpr hl))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Extension

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Extension

open ArithmeticIntersections Arith _root_.MeasureTheory Filter

variable {R S : Arith} [R.Ambient] [S.Ambient] {P : PrimePlaces R} {Q : PrimePlaces S}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
  {m : PrimeMotion P G} {n : PrimeMotion Q G} {f : Map R S}

public theorem level_extend [TapeMap.PhaseAPI]
    (hm : m.IsLevel) (hf : f.Strong)
    (place : ∀ a, f.place (P.place a) = Q.place a)
    (spec : ∀ a, (Q.spec a).Good) :
    (m.extend f Q).IsLevel ∧ Along f m (m.extend f Q) ∧ OnTail f m (m.extend f Q) := by
  obtain ⟨t,l,full,p⟩ := hm.exists_witness
  have v := p.tape.places
  have h : f.Matches P Q t.uses :=
    ⟨hf,v,⟨fun ha => by rw [← place, Map.weight_place, v.weight ha],
      fun ha hb ne => (f.coprime_iff (place _) (place _)).mpr (v.coprime ha hb ne),
      fun _ => spec _⟩, fun _ => place _⟩
  exact ⟨(TapeMap.PhaseAPI.phase_map h p).isLevel (TapeMap.TapeAPI.full_map h full),
    ⟨hf,place,rfl,fun _ _ => rfl⟩,Eventually.of_forall fun _ => ⟨place _, fun _ => rfl⟩⟩

public theorem OnTail.modeMeasure [HaveTapeTransfer] [ModesTheory.{0}] [EvalMPAPI]
    (h : OnTail f m n) (hm : m.IsLevel) (hn : n.IsLevel) :
    modeMeasure m.retainedᶜ m.law = modeMeasure n.retainedᶜ n.law := by
  have eq : m.law =ᶠ[cosparse] n.law := by
    filter_upwards [h] with a ha
    have v : m.h a ∘ f.eval (P.place a) (Q.place a) = n.h a := funext ha.2
    have mp := f.eval_mp ha.1
    rw [m.law_eq_map a (hm.valid.measurable a).aemeasurable,
      n.law_eq_map a (hn.valid.measurable a).aemeasurable]
    unfold PrimePlaces.law
    rw [← mp.map_eq, Measure.map_map (hm.valid.measurable _) mp.measurable, v]
  funext ρ
  have := hm.spectrum.prob
  have := hn.spectrum.prob
  have am : ∀ᶠ p in cosparse, p ∈ m.retained := mem_cosparse.mpr hm.spectrum.sparse
  have an : ∀ᶠ p in cosparse, p ∈ n.retained := mem_cosparse.mpr hn.spectrum.sparse
  refine (hm.spectrum.pair ρ).measure_eq_of_cosparse (hn.spectrum.pair ρ)
    (fun _ _ => norm_traceCoeff_le ..) (fun _ _ => norm_traceCoeff_le ..)
    (mem_cosparse.mp (eq.and (am.and an)))
    (fun _ ha hx => ha hx.2.1) (fun _ ha hx => ha hx.2.2) ?_
  intro q hq
  rw [traceCoeff, traceCoeff, (not_not.mp hq).1]

end OAI.NumberTheory.Langlands.FundamentalCurve.Extension
