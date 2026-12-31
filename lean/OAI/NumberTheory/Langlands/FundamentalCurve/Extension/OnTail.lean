module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.Stability
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeSampleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.CoreAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.CoreReflect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimStrict
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Reduce
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongIso
import OAI.NumberTheory.Langlands.SeqUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SeqEval

/-! Inputs to stable extension with motion compatibility off a sparse set. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Extension

open ArithmeticIntersections Arith

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S}
  {G : Type} [Group G] [TopologicalSpace G]

/-- Compatibility on a cosparse set. -/
@[expose] public def OnTail (f : Map R S) (m : PrimeMotion P G) (n : PrimeMotion Q G) : Prop :=
  ∀ᶠ a in cosparse, f.place (P.place a) = Q.place a ∧
    ∀ e, m.h a (f.eval _ _ e) = n.h a e

private lemma families {a b : PrimeMotion P G}
    (ha : a.retained ∈ cosparse) (hb : b.retained ∈ cosparse)
    (h : ∀ p ∈ a.retained, ∀ e, a.h p e = b.h p e) :
    a.sample.IsCoreFamily = b.sample.IsCoreFamily := by
  have asel := a.selected_of_sparse ha
  have bsel := b.selected_of_sparse hb
  have t (γ : ReturnGerm P) : γ.theta a.sample = γ.theta b.sample := by
    unfold ReturnGerm.theta ReturnGerm.lim
    congr 1
    unfold Filter.limUnder
    apply congrArg _
    apply Filter.map_congr
    filter_upwards [asel γ] with i hi
    exact h _ ((PrimeMotion.mem_sample_sel ..).mp hi) _
  have m : a.sample.Matching = b.sample.Matching := by
    unfold Sample.Matching; simp only [asel,bsel,t]
  funext A X
  apply propext
  constructor
  · intro h; exact ⟨h.neutral,h.visible,h.continuous,h.cheap,m ▸ h.matching⟩
  · intro h; exact ⟨h.neutral,h.visible,h.continuous,h.cheap,m.symm ▸ h.matching⟩

variable [R.Ambient] [S.Ambient]
  [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
  {m : PrimeMotion P G} {n : PrimeMotion Q G}
  {f : Map R S}
  [TapeMap.CoreMapAPI] [EvalMPAPI]

private lemma translate_fam (hm : m.IsLevel) (hn : n.IsLevel)
    (hf : f.Strong) (tail : OnTail f m n)
    {A : R.Bundle} {X : TimeGroup G → A.Cut} :
    m.sample.IsCoreFamily A X ↔
      n.sample.IsCoreFamily (f.bundle A) (fun z => f.g.sub (X z)) := by
  let s := m.retained ∩ n.retained ∩
    {a | f.place (P.place a) = Q.place a ∧
      ∀ e, m.h a (f.eval _ _ e) = n.h a e}
  have hs : s ∈ cosparse :=
    Filter.inter_mem (Filter.inter_mem hm.retained_mem hn.retained_mem) tail
  let b := m.withSet s
  have matched : f.Matches P Q b.sample.uses := by
    rw [b.sample_uses]
    exact ⟨hf,hm.valid.places.mono (fun _ h => h.1.1),hn.valid.places.mono (fun _ h => h.1.2),
      fun h => h.2.1⟩
  rw [← families (a := b) hs hm.retained_mem (fun _ _ _ => rfl),
    ← families (a := b.extend f Q) hs hn.retained_mem (fun _ h => h.2.2), b.sample_extend]
  exact ⟨TapeMap.CoreMapAPI.family matched,TapeMap.core_reflect matched⟩

variable [CoreAPI]

public lemma OnTail.carries (t : OnTail f m n) (hm : m.IsLevel) (hn : n.IsLevel) (hf : f.Strong) :
    hf.wireEmb.Carries m.D n.D := by
  have h := (hm.valid.sample hm.horizon).action
  have i := (hn.valid.sample hn.horizon).action
  have aux {X : R.N} {p : R.wires.pred X} (hp : m.D.sub.mem p) :
      n.sample.IsCoreFamily (f.bundle (R.ofN X)) (fun z => hf.wireEmb (m.D.eval z p)) := by
    simp_rw [hf.wireEmb_app]
    apply (translate_fam hm hn hf t).mp
    simp_rw [PrimeMotion.D, h.D_eval]
    exact ((h.D_mem _).mp hp).family
  constructor
  · intro X p hp
    apply (i.D_mem _).mpr
    have c := (aux hp).core_one
    rwa [m.D.eval_one hp] at c
  · intro g X p hp
    rw [PrimeMotion.D, i.D_eval]
    have c := i.eq_act (aux hp) g
    rw [m.D.eval_one hp] at c
    exact c.symm

public lemma OnTail.onto (t : OnTail f m n) (hm : m.IsLevel) (hn : n.IsLevel) (hf : f.Strong)
    (same : f.c.IsEquiv) (X : R.N) :
    Function.Surjective (fun p : m.D.sub.sys.pred X => (t.carries hm hn hf).emb p) := by
  have h := (hm.valid.sample hm.horizon).action
  have i := (hn.valid.sample hn.horizon).action
  intro q
  have cq : n.sample.Core (f.bundle (R.ofN X)) (n.D.sub.incl q) :=
    (i.D_mem _).mp (n.D.sub.incl_mem q)
  obtain ⟨Y,hY,e⟩ := cq
  choose Z hZ using fun z => f.lift_visible same _ _ (hY.visible z)
  have zm : m.sample.IsCoreFamily (R.ofN X) Z :=
    (translate_fam hm hn hf t).mpr ((funext hZ).symm ▸ hY)
  refine ⟨⟨_,(h.D_mem _).mpr zm.core_one⟩, n.D.sub.incl.injective ?_⟩
  change hf.wireEmb.app (X := X) (Z 1) = _
  exact (hf.wireEmb_app _).trans ((hZ 1).trans e)

end OAI.NumberTheory.Langlands.FundamentalCurve.Extension

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Extension
open scoped Ac
open ArithmeticIntersections Arith

variable {R S : Arith} {m n : Map R S} (i : MapIso m n)
include i

private lemma iso_form {X : R.G} (L : Form X) :
    (m.form L).reframe (i.g.app X) = n.form L := by
  rw [Form.reframe_eq_iff]
  constructor
  · exact (Bundle.integral_form ..).mpr ⟨_,i.fiber_bundle L.rep⟩
  · exact (Bundle.integral_form ..).mpr ⟨_,MapIso.fiber_bundle (m := n) (n := m) i.symm L.rep⟩

private lemma iso_place (v : R.Place) : m.place v = n.place v := by
  suffices h : (m.place v).path = (n.place v).path by
    have w : (m.place v).weight = (n.place v).weight := rfl
    generalize m.place v = a, n.place v = b at *
    cases a; cases b; cases h; cases w; rfl
  funext a
  rw [Map.path_place,Map.path_place,← iso_form i,← Form.reframe_trans]
  congr 1
  change m.gT.unit.symm = (i.g.app _).trans n.gT.unit.symm
  have he : m.gT.unit.trans (i.g.app _) = n.gT.unit := IsoA.ext i.g.unit
  rw [← he]
  apply IsoA.ext
  change _ = _ ≫ₐ ((i.g.app _).inv ≫ₐ m.gT.unit.inv)
  rw [IsoA.hom_inv_seq]
  rfl

private lemma iso_eval [EvalMPAPI] {v : R.Place} {w : S.Place} (h : m.place v = w)
    (e : w.Eval) : m.eval v w e = n.eval v w e := by
  apply Arith.Place.Eval.ext
  intro X _
  rw [m.eval_len h,n.eval_len ((iso_place i v).symm.trans h)]
  change e.len (m.cT X) = e.len (n.cT X)
  rw [← e.eLength_toReal, e.eLength.iso (i.c.app X), e.eLength_toReal]

omit i

open ED

/-- Pass an extension/level pair through a trimming of the target. -/
public theorem tail_through
    [TrimStrict] [TrimFactorAPI] [ReflectionAPI] [EvalMPAPI]
    [Division] [StabilityAPI]
    {B : Base} [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {m : PrimeMotion B.P G} (hm : m.IsLevel)
    [S.Ambient]
    {Q : PrimePlaces S} {n : PrimeMotion Q G} {f : Map B.R S}
    (hf : f.Strong) (tail : OnTail f m n) :
    ∃ (T : Arith) (_ : T.Full) (_ : T.Trimmed) (_ : T.Ambient)
      (j : Map T S) (k : Map B.R T) (P : PrimePlaces T) (r : PrimeMotion P G),
      j.Strong ∧ j.c.IsEquiv ∧ Function.Surjective j.c.obj ∧
      r.IsLevel ∧ Along k m r ∧ OnTail j r n ∧
      ∀ a, j.cT.mapUnit (k.cT.mapUnit a) = f.cT.mapUnit a := by
  obtain ⟨T,j,bj,same,hj,co,de,tr,_⟩ := TrimStrict.trim S
  have := j.reflect_complete same
  have amb := ReflectionAPI.ambient hj
  have full : T.Full := {}
  obtain ⟨k,⟨e⟩⟩ := TrimFactorAPI.factor f j same
  have hk := (k.strong_seq_iff j hj).mp (e.strong_iff.mpr hf)
  obtain ⟨P,r,hr,h⟩ := StabilityAPI.along hm k hk
  refine ⟨T,full,tr,amb,j,k,P,r,hj,same,bj.surjective,hr,h,?_,?_⟩
  · filter_upwards [tail,hm.retained_mem] with p hp hm'
    have pl : (k.seq j).place (B.P.place p) = Q.place p :=
      (iso_place e _).trans hp.1
    have hjp : j.place (P.place p) = Q.place p := by
      rw [← h.place, ← k.seq_place, pl]
    refine ⟨hjp,fun d => ?_⟩
    rw [← h.motion hm', ← k.seq_eval j (h.place _) hjp, iso_eval e pl, hp.2]
  · intro a
    rw [← k.seq_c_mapUnit]
    exact TFun.congr_mapUnit _ _ e.c.toAI a

end OAI.NumberTheory.Langlands.FundamentalCurve.Extension
