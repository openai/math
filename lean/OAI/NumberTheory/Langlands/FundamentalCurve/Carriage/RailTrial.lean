module

public import OAI.NumberTheory.Langlands.FundamentalCurve.River
public import OAI.NumberTheory.Langlands.FundamentalCurve.RailPP
public import OAI.NumberTheory.Langlands.FundamentalCurve.Paid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.Reader.ReaderPlay
import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.TrialBased
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ScalesDegree.Translate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
import OAI.NumberTheory.Langlands.WireSys.Continuity

/-! PP via reader compatibility for paid systems. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Carriage

open ArithmeticIntersections Arith WireClass Watch

variable {B : Base} [B.R.NeutralTensor]
    {W : WireClass B.R} {U : B.R.wires.Sub}

local notation "J" => W.journal U

variable {v : Option Nat.Primes}

def eyeball (W : WireClass B.R) (U : B.R.wires.Sub) (e : (B.compact v).Eval) :
    Reader (W.journal U).R (B.compact v) where
  i := (W.journal U).realize.toTMap
  rank := (W.journal U).realize.rank_eq
  e := e
  c := 1
  pos := zero_lt_one

variable [B.Valid] [SlopeTensor B.R] [HavePaid]
    (h : Paid W U)
include h

omit [B.R.SlopeTensor] in
theorem matchEye (x : W.spec U) (r : Reader (J).R (B.compact v))
    (g : ∀ X d, r.e.trace (r.i.c X) (r.c*d) = r.c * W.length U v x X d) :
    r.Match (eyeball W U (W.view U v x)) where
  trace X d := by rw [g,mul_div_cancel_left₀ _ r.pos.ne']; simp [length,eyeball]
  calibrated {a b} ha hab := by
    obtain ⟨gauge,m⟩ := HavePaid.tight h v ha hab
    have n := m.between (W.view U v x)
    refine ⟨gauge,⟨?_,?_⟩, ?_⟩
    · rw [g,length,n.lower,max_eq_left ha.le,max_eq_left (mul_pos r.pos ha).le,mul_left_comm]
    · apply iSup_le
      intro t
      obtain ⟨d,rfl⟩ : ∃ d, r.c*d = t := ⟨_,mul_div_cancel₀ t r.pos.ne'⟩
      rw [g,g]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ r.pos.le)
      exact (ENNReal.ofReal_le_ofReal_iff ((W.view U v x).trace_nonneg ..)).mp
        ((le_iSup (fun d => ENNReal.ofReal (W.length U v x gauge.U.quot d)) d).trans n.upper)
    · simpa [eyeball] using n

variable [RankQuotients.{0}] [ChamberGrade] [EvalRank]
    [∀ v, (B.compact v).canSpec.Good] [RangeAPI]
    [(W.journal U).R.IsDense]

public theorem readPP
    (x : W.spec U) (r : Reader (J).R (B.compact v))
    (g : ∀ X d, r.e.trace (r.i.c X) (r.c*d) = r.c * W.length U v x X d)
    {C : Ac} {V : C → Type} {I : Type} {X : C}
    (d) (F : AF C (J).R.B) (t : PPTrial V I X)
    (y : ∀ {Y}, V Y → Sb ((J).R.gen (F Y))) (age) :
    r.play d F t (fun _ => y) age = r.c * W.pp U v x d F t y age := by
  rw [(matchEye h x r g).play]; simp [eyeball,Reader.play,pp]

variable {T : Tower B} {D : Carriage T W U} (l : D.Laws)
include l

section Bundle

variable {C : Ac} {V : C → Type} {I : Type} {X : C}

theorem readEntry (v e d F) (t : PPTrial V I X) (y age) :
    W.pp U v (W.entry U v e) d F t y age =
      e.trialLen (B.compact v).canSpec d (F.seq (J).realize.bundleAF) t
        (fun j => (J).realize.g.sub (y j)) age := by
  have t := readPP h (W.entry U v e) (eyeball W U e)
    (by simp [eyeball,l.evaluate]) d F t y age
  simpa [eyeball,Reader.play] using t.symm

theorem readCont (v) (F : AF C (J).R.B) (t : PPTrial V I X) :
    Continuous fun p : (W.locus U v) × ℝ × (∀ Y, V Y → Sb ((J).R.gen (F Y))) × (I → ℝ) =>
      W.pp U v p.1 p.2.1 F t (fun j => p.2.2.1 _ j) p.2.2.2 := by
  apply continuous_by_entry (l.cont_entry v)
  simp only [readEntry h l]
  refine Place.Eval.continuous_trialLen _ _ _ continuous_fst
    (continuous_fst.comp continuous_snd) ?_ ?_
  · intro _ _
    exact (eyeball W U (v := v) Classical.ofNonempty).isometry_sub.continuous.comp
      ((continuous_apply _).comp ((continuous_apply _).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  · exact fun _ => (continuous_apply _).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))

variable [T.Valid] [ResolutionAPI false] [TowerCompletionAPI] [BasedLiftAPI false]
    [BasedUniqueAPI] [BasedTestAPI]

theorem readScale {v x} (hx : x ∈ W.locus U v)
    {z i} (hi : W.Rolls T U z i) (d) (F : AF C (J).R.B) (t : PPTrial V I X)
    (y : ∀ {Y}, V Y → Sb ((J).R.gen (F Y))) (age : I → ℝ) :
    W.pp U v x (z.scale*d) (F.seq i.bundleAF) t
        (fun j => i.g.sub (y j)) (fun j => z.scale * age j) =
      z.scale * W.pp U v (D.act z x) d F t y age := by
  have rk (Y) : (J).R.rank (i.g Y) = (J).R.rank Y := by
    obtain ⟨j,k⟩ := W.within_all.inclusion D.sub
    refine (j.rank_eq _).symm.trans ((Arith.rank_iso _ ((D.square k hi).some.g.app Y)).trans ?_)
    exact (T.complete.scales.translate_rank (all.valid_horiz T.D.sub) z _).trans (j.rank_eq _)
  let r : Reader (J).R (B.compact v) :=
    { i := i.toTMap.seq (J).realize.toTMap
      rank := fun _ => ((J).realize.rank_eq _).trans (rk _)
      e := W.view U v x
      c := z.scale
      pos := z.scale_pos }
  exact ((trial_seq i.toAddMap (J).realize.toAddMap (W.view U v x) _ _ F t y _).symm).trans
    (readPP h (D.act z x) r (fun _ _ => l.scale hx hi _ _) d F t y age)

end Bundle

variable [T.Valid] [ResolutionAPI false] [TowerCompletionAPI] [BasedLiftAPI false]
    [BasedUniqueAPI] [BasedTestAPI]

public theorem trials : D.Trials := by
  have g := W.valid_horiz U
  have e {V : W.N → Type} {I : Type} {X : W.N}
      (v) (e : (B.compact v).Eval) (d) (t : PPTrial V I X)
      (y : ∀ {Y}, V Y → (W.restrict U).sys.pred Y) (age) :=
    trial_based (J).realize.toBasedAddMap e (B.compact v).canSpec d t
      (fun j => (J).cut (y j)) age
  simp only [g.realize_cut] at e
  have w {V : W.N → Type} {I : Type} {X : W.N}
      (v x d) (t : PPTrial V I X)
      (y : ∀ {Y}, V Y → (W.restrict U).sys.pred Y) (age) :
      W.wirePP U v x d t (fun j => (y j).val) age =
        W.pp U v x d (J).F.toAF t (fun j => (J).cut (y j)) age :=
    (e v _ d t y age).symm
  refine ⟨readEntry h l, readScale h l, readCont h l, ?_, ?_, ?_⟩
  · intro _ _ _ v a d t y age
    rw [w,readEntry h l]
    exact e v a d t y age
  · intro _ _ _ v x hx z hz d t y age
    obtain ⟨i,hi⟩ := l.roll hz
    rw [w, ← readScale h l hx hi]
    have a := trial_based (i.toBasedAddMap.seq (J).realize.toBasedAddMap)
      (W.view U v x) (B.compact v).canSpec (z.scale*d) t
      (fun j => (J).cut (y j)) (fun j => z.scale*age j)
    unfold Rolls at hi
    simp only [BasedAddMap.seq_cut,hi,g.realize_cut] at a
    exact a.symm.trans (trial_seq i.toAddMap (J).realize.toAddMap (W.view U v x)
      _ _ (J).F.toAF t (fun j => (J).cut (y j)) _)
  · intro V I X v t
    simp only [w]
    have c Y : Continuous (fun y => ((J).cut y :
        Sb ((J).R.gen ((J).F Y)))) :=
      (J).emb.isometry.continuous
    exact (readCont h l v (J).F.toAF t).comp
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_pi (fun Y => continuous_pi (fun j => (c Y).comp
          ((continuous_apply j).comp ((continuous_apply Y).comp
            (continuous_fst.comp (continuous_snd.comp continuous_snd))))))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))))

end OAI.NumberTheory.Langlands.FundamentalCurve.Carriage
