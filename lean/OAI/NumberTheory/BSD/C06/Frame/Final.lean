module

public import OAI.NumberTheory.BSD.C06.Frame.Output
public import OAI.NumberTheory.BSD.C06.Frame.Symmetrize
public import OAI.NumberTheory.BSD.C06.Frame.Tensor
import OAI.NumberTheory.BSD.C06.Forge.Quad
import OAI.NumberTheory.BSD.C06.Orient.Events
import OAI.NumberTheory.BSD.C06.Rename.Lex
import OAI.NumberTheory.BSD.Prob.Label.Construct
import OAI.NumberTheory.BSD.C06.Split.Action

/-! The frame theorem: assembly. -/

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits.EC MeasureTheory Filter

namespace OAI.NumberTheory.BSD.C06.Frame
open Edge

public theorem maker [EP.EulerAPI] [AG.EncodeAPI] [AG.stage.GradeAPI] [MarkAPI] [BoxLaw] :
    Maker where
  default_val m := m.euler_dflt
  place := Tape.place
  pair m n h k d := by
    obtain ⟨p,t,x⟩ := Tape.pair_models m n h k d
    exact ⟨p,t,x.split⟩
  scale := Model.exists_scale

/-! ## Extracting a live frame -/

variable {E : Geo} {R : RankStage} {A : R.C.Obj}

private lemma disj {σ : Type} (c) (i j : σ) :
    Disjoint (Pattern.single (base c) i).scope (Pattern.single (twin c) j).scope := by
  rw [Pattern.scope_single, Pattern.scope_single]
  exact base_twin_disjoint c

private lemma edge_ok {p : EP.Poly} {c}
    (on : p.On (Pattern.dbl c () ()).scope) (nn : p.Nonneg 0)
    (diag : ∀ x, p (diagW (Pattern.dbl c () ()).scope x) = diagVal (Pattern.dbl c () ()) x) :
    EdgeOk (base c) (twin c) p where
  on' := by rwa [← Pattern.scope_dbl c () ()]
  nn := nn
  dis := base_twin_disjoint c
  diag f := by
    rw [← Pattern.scope_dbl c () ()]
    refine (diag f).trans ?_
    rw [Pattern.dbl, diagVal_union (disj ..), diagVal_single, diagVal_single]

private lemma trace_le (g : Good Unit) (c) : g.traceTest c () () ≤ 1 :=
  testPair_le (edge_ok (g.on _) (g.nonneg _) (g.diag _))

private lemma live_event [GoodCompact] (μ : Measure (Good Unit)) [IsProbabilityMeasure μ]
    (tr : ∀ c, ∫ g, g.traceTest c () () ∂μ = 1)
    (ph : ∫ g, g.phaseTest () () ∂μ < 1) :
    ∃ r : ℝ, r < 1 ∧ μ {g | g.Live r ()} ≠ 0 := by
  have int {f : Good Unit → ℝ} (h : Continuous f) : Integrable f μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨r,k,h⟩ := Orient.positive_live
    (int (Good.continuous_traceTest .E () ())) (int (Good.continuous_traceTest .M () ()))
    (int (Good.continuous_phaseTest () ())) (fun g => trace_le g _) (fun g => trace_le g _)
    (tr _) (tr _) ph
  exact ⟨r,k,h.ne'⟩

variable [Publisher] [Locality]

private lemma means {σ : Type} [Countable σ] {T : Tape E R σ A} (t : T.Strong)
    {c i j s} {m : Model E R s A}
    (fit : T.Fits (.dbl c i j) m) (hs : (Pattern.dbl c i j).scope = s) :
    testPair (base c) (twin c) m.euler = ∫ g, g.traceTest c i j ∂t.label.mass ∧
    (c = .M → testPhase (base c) (twin c) m.euler = ∫ g, g.phaseTest i j ∂t.label.mass) := by
  rw [fit.euler t.realizes hs]
  exact ⟨t.represents.linear _ _, by rintro rfl; exact t.represents.linear _ _⟩

private lemma Packed.live [GoodCompact] [EP.EulerAPI] [Station] [SliceLaw] (h : Packed E R) :
    ∃ (A : R.C.Obj) (T : Tape E R Unit A) (t : T.Strong), 0 < A.vol ∧
      ∃ r : ℝ, r < 1 ∧ ∀ᵐ g ∂t.label.mass, g.Live r () := by
  obtain ⟨A,T,v,t,scores⟩ := h
  have avg (c) :
      (∫ g, g.traceTest c () () ∂t.label.mass) = 1 ∧
      (c = .M → ∫ g, g.phaseTest () () ∂t.label.mass < 1) := by
    obtain ⟨m,fit,tr,ph⟩ := scores c
    have edge := edge_ok m.on m.nonneg (fun x => by rw [fit.diagonal t rfl x, v, one_mul])
    obtain ⟨a,b⟩ := means t fit rfl
    rw [testPair_shift edge, a] at tr
    exact ⟨tr,fun hc => by simpa only [testPhase_shift edge, b hc] using ph hc⟩
  have := t.represents.prob_iff.mpr (t.realizes.mass_state.trans v)
  obtain ⟨r,l,n⟩ := live_event t.label.mass (fun c => (avg c).1) ((avg .M).2 rfl)
  let s := {g : Good Unit | g.Live r ()}
  have e := t.eligible s
  have k : (t.slice e).label.mass = t.label.mass.restrict s :=
    (t.mass_slice e).trans (t.label.massOn_ev s)
  refine ⟨_,_,t.slice e,?_,r,l,?_⟩
  · rw [← (t.slice e).realizes.mass_state, (t.slice e).represents.mass_eq, k]
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos n (measure_ne_top _ _)
  · rw [k]
    exact ae_restrict_mem (Good.measurableSet_live _ _)

/-! ## Edge modules and pairs -/

section

variable {T : Tape E R Unit A}

omit [Publisher] in
private lemma single_diag (t : T.Strong) {e : Edge} {m : Model E R e.scope A}
    (fit : T.Fits (.single e ()) m) (a b : ℝ) :
    m.euler (a • e.a.sq + b • e.b.sq) = A.vol * (a + b) := by
  let f (i) := if i = e.a then a else b
  have fa : f e.a = a := ite_eq_left rfl
  have fb : f e.b = b := ite_eq_right (Ne.symm e.ne)
  have d : diagW e.scope f = a • e.a.sq + b • e.b.sq := by
    refine (diag_ribbon e.ne f).trans ?_
    rw [fa,fb]
    rfl
  rw [← d, fit.diagonal t (Pattern.scope_single ..) f, diagVal_single, fa, fb]

omit [Publisher] [Locality] in
private lemma pair_fit {c} {m : Model E R (base c).scope A}
    {n : Model E R (twin c).scope A} {z} {p : Model E R z (A ⊗ₒ A)}
    (g : T.Fits (.single (base c) ()) m)
    (h : T.Fits (.single (twin c) ()) n) (x : Box m n p) :
    T.pair.Fits (.dbl c false true) p := by
  apply Tape.Fits.mix _ _ _ (fun _ _ hi => (Prod.mk.inj (Pattern.mem_single.mp hi)).2)
    (fun _ _ hi => (Prod.mk.inj (Pattern.mem_single.mp hi)).2)
    (Pattern.scope_single ..) (Pattern.scope_single ..) (disj ..) x
  · rwa [Tape.fits_res_iff, Pattern.map_single]
  · rwa [Tape.fits_res_iff, Pattern.map_single]

end

variable [AG.stage.GradeAPI] [AG.EncodeAPI] [AG.stage.SetupAPI] [MarkAPI] [LexCogenAPI] [BoxLaw]
variable {T : Tape E R Unit A}

private lemma single_pair (t : T.Strong) (c : Color) :
    Nonempty (SinglePair E R c A.vol t.pair.label.mass) := by
  obtain ⟨n,h⟩ : ∃ n : Model E R (twin c).scope A, T.Fits (.single (twin c) ()) n := by
    obtain ⟨_,h⟩ := t.realizes (.single (twin c) ())
    exact ⟨_,h.cast (Pattern.scope_single ..)⟩
  have h' : T.Fits ((Pattern.single (base c) ()).rename (stdRename c)) n := by
    rw [Pattern.rename_single (Edge.renames c)]; exact h
  obtain ⟨a,g⟩ := h'.placed t.symmetric (stdEq c) (by simp)
  let m := (n.placed (stdEq c)).rebase a
  obtain ⟨p,x⟩ := BoxLaw.make m n (base_twin_disjoint c) rfl
  obtain ⟨xp⟩ := x.xp
  obtain ⟨tr,ph⟩ := means t.pair (pair_fit g h x) (Pattern.scope_dbl ..)
  exact ⟨⟨m.lex,m.lin,m.pd,n.lex,n.lex.symmRenameIso (stdEq c),
    p.lex,xp,single_diag t g,tr,ph⟩⟩

/-! ## Conditioning after extensions -/

variable [Station] [SliceLaw]

private lemma supports (t : T.Strong) (v : 0 < A.vol) :
    Supports E R t.label t.pair.label := by
  refine ⟨T.AcceptFirst,T.acceptFirst_closed,t.acceptFirst,T.acceptFirst_right,fun p hp => ?_⟩
  have e := hp.reflect v
  obtain ⟨keep,mass⟩ := t.condition_pair e
  refine ⟨t.comm e.1,keep,fun c => ?_⟩
  rw [mass, ← Cut.vol_sub]
  exact single_pair (t.slice e) c

variable [EP.EulerAPI] [PushLaw]

private lemma supports_ext (t : T.Strong) (v : 0 < A.vol) (S) (m : RankStage.Map R S) :
    Supports E S (m.F.label t.label)
      (((m.F.root A).tens (m.F.root A)).label t.pair.label) := by
  have u := t.push (m.F.root A) m.linear
  rw [← AddFun.root_label, t.label_push_eq m.linear u rfl,
    t.pair.label_push_eq m.linear u.pair (Tape.push_pair ..)]
  apply supports u
  rwa [AddFun.vol_obj]

variable [GoodCompact]

private lemma output (h : Packed E R) : Output E R := by
  obtain ⟨A,T,t,v,l⟩ := h.live
  exact ⟨A,t.label,t.pair.label,t.triple.label,v,
    ⟨l,t.unary_left,t.unary_right,t.pair12,t.pair23,t.pair13⟩,supports_ext t v⟩

public theorem frameTheorem [Formation] : Theorem where
  build ultra input pr := by
    obtain ⟨S,p,h⟩ := Formation.form ultra input pr
    exact ⟨S,p,output h⟩

end OAI.NumberTheory.BSD.C06.Frame
