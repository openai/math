module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pitch
public import OAI.NumberTheory.Langlands.Law.Reading
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesTilt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt
import OAI.NumberTheory.Langlands.ActionA.Orbit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProfitUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltBonus

/-!
# Continuity of tilt charges

For an arrow on UI bundles, approximate positive kernel degree by charging
t per unit image rank instead of requiring containment in kernel.
Error ≤ dPlus(target,t), continuous and small for large t in the limit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

open scoped Ac

open scoped NNReal
open Filter Topology Law

variable {R : Arith}

namespace Bundle

variable [Coherent R] (A B : R.Bundle) (f : Mor A.obj B.obj) (t : ℝ≥0)

omit [R.Coherent] in
private theorem charge_lo :
    ↑(R.call 0 f.ker.obj) ≤ A.tiltSup [(t,(A.map B f).ker)] t := by
  let K := R.trunc 0 f.ker.obj
  let U := (K.incl ≫ₐ f.ker.incl).range
  have h : U ≤ f.ker := Mor.range_le_ker_iff.mpr (by rw [Mor.seq_assoc,Mor.ker_incl_seq,Mor.seq_zero])
  rw [A.tiltSup_eq_bonus]
  refine le_iSup_of_le (A.fiber U) ?_
  rw [bonus_cons,bonus_nil,← fiber_ker,
    inf_eq_right.mpr (A.monotone_fiber h), add_neg_cancel, EReal.coe_zero, add_zero]
  have hd := R.deg_iso ((K.incl_monic.seq f.ker.incl_monic).iso U.incl_monic U.range_incl.symm)
  rw [call,net,zero_mul,sub_zero,hd]
  exact A.deg_le_d_fiber U

private theorem charge_hi :
    A.tiltSup [(t,(A.map B f).ker)] t ≤ ↑(R.call 0 f.ker.obj + B.dPlus t) := by
  rw [A.tiltSup_eq_bonus]
  refine iSup_le fun X => A.d_add_le fun U h => ?_
  subst X
  rw [bonus_cons,bonus_nil,← EReal.coe_add,EReal.coe_le_coe_iff]
  have hr : R.rank ((A.map B f).ker ⊓ A.fiber U).obj +
      R.rk (f.push U).obj = R.rank (A.fiber U).obj := by
    rw [inf_comm,← B.rank_fiber,A.fiber_push,add_comm]
    exact (len R.G).sb_push_add _ _
  let g := U.incl ≫ₐ f
  have hk : (g.ker.incl ≫ₐ U.incl).range ≤ f.ker :=
    Mor.range_le_ker_iff.mpr ((Mor.seq_assoc ..).trans g.ker_incl_seq)
  have hi : (f.ker.lift _ hk).Monic := Mor.Monic.of_seq (g := f.ker.incl) (by
    rw [Sb.lift_incl]; exact g.ker.incl_monic.seq U.incl_monic)
  rw [← hr,R.deg_exact g.short_factor]
  have hv : R.deg g.range.obj - (t:ℝ) * R.rk (f.push U).obj ≤ B.dPlus t :=
    by simpa only [g,Mor.range_seq,Sb.range_incl] using B.sb_le_dPlus t g.range
  linarith only [hv, show R.deg g.ker.obj ≤ R.call 0 f.ker.obj by
    simpa [net] using R.net_le_call_of_monic 0 hi]

theorem charge_exists :
    ∃ x : ℝ, A.tiltSup [(t,(A.map B f).ker)] t = x ∧
      R.call 0 f.ker.obj ≤ x ∧ x ≤ R.call 0 f.ker.obj + B.dPlus t := by
  have l := charge_lo A B f t
  have u := charge_hi A B f t
  generalize A.tiltSup _ _ = y at *
  cases y with
  | bot => simp at l
  | top => simp [-EReal.coe_add] at u
  | coe x => exact ⟨x,rfl,by exact_mod_cast l,by exact_mod_cast u⟩

end Bundle

section Kernel

variable {I : Type} {U : UFrame I} {S : I → Arith}
    [∀ i, Coherent (S i)] [Coherent R]
    {p : Passage U S R} {X Y : ∀ i, (S i).Bundle} {A B : R.Bundle}

theorem Bridge.tendsto_call (a : Bridge p X A) (t : ℝ) :
    Tendsto (fun i => (S i).call t (X i).obj) U.f (𝓝 (R.call t A.obj)) := by
  simp only [Bundle.call_eq]; exact a.tendsto_dPlus tendsto_const_nhds

theorem Bridge.tendsto_ker_call (a : Bridge p X A) (b : Bridge p Y B)
    (f : ∀ i, Mor (X i).obj (Y i).obj) :
    Tendsto (fun i => (S i).call 0 (f i).ker.obj) U.f (𝓝 (R.call 0 (a.mor b f).ker.obj)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨t,ht,h⟩ := ((eventually_ge_atTop 0).and
    (B.tendsto_dPlus.eventually_lt_const (half_pos hε))).exists
  let c : ℝ≥0 := ⟨t,ht⟩
  obtain ⟨x,e,l,u⟩ := A.charge_exists B (a.mor b f) c
  choose y e' l' u' using fun i => (X i).charge_exists (Y i) (f i) c
  have hy : Tendsto y U.f (𝓝 x) := by
    rw [← EReal.tendsto_coe,← e]
    refine Tendsto.congr' (Eventually.of_forall e') ?_
    exact a.tendsto_tiltSup [()] (fun _ => (a.GenMor_mor b f).ker)
      (c := fun _ _ => c) (d := fun _ => c)
      (fun _ => tendsto_const_nhds) tendsto_const_nhds
  change B.dPlus c < ε/2 at h
  filter_upwards [Metric.tendsto_nhds.mp hy (ε/2) (half_pos hε),
    (b.tendsto_dPlus tendsto_const_nhds).eventually_lt_const h] with i hi hu
  rw [Real.dist_eq,abs_lt] at hi ⊢
  constructor <;> linarith only [h,l,u,l' i,u' i,hi,hu]

end Kernel

def callReading (R : Arith) [Truncates R] : Reading R.C where
  mass := R.call 0
  rk {X _} f := R.call 0 X - R.call 0 f.ker.obj
  iso := R.call_iso 0
  sq {X _ X' _ f g} i j h := by
    refine congrArg₂ _ (R.call_iso 0 i) (R.call_iso 0
      ((f.ker.incl_monic.seq i.hom_monic).iso g.ker.incl_monic ?_))
    rw [Mor.range_seq,Sb.range_incl,Sb.range_incl,← j.hom_monic.ker_seq f,
      h,Mor.ker_seq,i.hom_epic.push_pull]

namespace Bridge

variable {I : Type} {U : UFrame I} {S : I → Arith}
    {p : Passage U S R} {X Y : ∀ i, (S i).Bundle} {A B : R.Bundle}
    (a : Bridge p X A) (b : Bridge p Y B)

theorem mor_sum_const {ι : Type} (f : ι → ∀ i, Mor (X i).obj (Y i).obj) (s : Finset ι) :
    a.mor b (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, a.mor b (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using a.mor_zero b
  | @insert j s h ih => simp only [Finset.sum_insert h, mor_add, ih]

variable [∀ i, Coherent (S i)] [Coherent R]

theorem tendsto_call_rk (f : ∀ i, Mor (X i).obj (Y i).obj) :
    Tendsto (fun i => (S i).callReading.rk (f i)) U.f
      (𝓝 (R.callReading.rk (a.mor b f))) :=
  (a.tendsto_call 0).sub (a.tendsto_ker_call b f)

theorem tendsto_call_port {ι : Type} [Fintype ι]
    (f : ι → ∀ i, Mor (X i).obj (Y i).obj)
    {D : Ac} (j : AF D (NSeq U S)) :
    Tendsto (fun i => (S i).callReading.port ⟨_,_,fun l => f l i⟩
        (j.seq ((U.seqEval _ i).seq (S i).nObj))) U.f
      (𝓝 (R.callReading.port ⟨_,_,fun l => a.mor b (f l)⟩
        (j.seq (p.neutralAF.seq R.nObj)))) := by
  refine (a.tendsto_call 0).prodMk_nhds
    ((b.tendsto_call 0).prodMk_nhds (tendsto_pi_nhds.mpr fun q => ?_))
  have t := (a.tensor (p.bridge (NSeq.ui (j q.src)))).tendsto_call_rk
    (b.tensor (p.bridge (NSeq.ui (j q.tgt))))
    (fun i => ∑ l, f l i ⊗ₐ (S i).nObj.map ((U.seqEval _ i).map (j.map (q.arr l))))
  simp only [mor_sum_const,mor_tMap,p.mor_neutral] at t
  exact t

end Bridge

section Rank

variable [Compatible R]

def CallSurj {X Y : R.C} (f : Mor X Y) : Prop :=
  R.callReading.rk f = R.call 0 Y

def CallInj {X Y : R.C} (f : Mor X Y) : Prop :=
  R.callReading.rk f = R.call 0 X

def CallIso {X Y : R.C} (f : Mor X Y) : Prop :=
  CallInj f ∧ CallSurj f

variable {X Y Z W : R.C}

theorem CallIso.mass {f : Mor X Y} (h : CallIso f) : R.call 0 X = R.call 0 Y :=
  h.1.symm.trans h.2

theorem callReading_ker {i : Mor X Y} {q : Mor Y Z} (hi : i.Monic) (e : ExactA i q) :
    R.callReading.rk q = R.call 0 Y - R.call 0 X :=
  congrArg (_ - ·) (R.call_iso 0
    (hi.iso q.ker.incl_monic (e.range.trans q.ker.range_incl.symm))).symm

theorem Pitch.callIso {i : Mor X Y} {q : Mor Y Z} (h : Pitch 0 X) (e : ShortExactA i q) :
    CallIso q := by
  have rk := callReading_ker e.monic e.exact
  have val := R.call_exact e h.ge
  rw [(R.call_eq_zero_iff ..).mpr h.le] at rk val
  exact ⟨rk.trans (sub_zero _),rk.trans (by rw [val,zero_add,sub_zero])⟩

theorem callReading_wr (f : Mor X Y) (a : R.N) :
    R.callReading.rk (f ▷ₐ R.nObj a) = R.callReading.rk f * len R.N a := by
  obtain ⟨e,m⟩ := (R.exact_right (R.nObj a)).leftExact f.exact_ker f.ker.incl_monic
  exact (callReading_ker m e).trans
    ((congrArg₂ _ (call_nObj 0 X a) (call_nObj 0 f.ker.obj a)).trans (sub_mul ..).symm)

theorem CallIso.wr {f : Mor X Y} (h : CallIso f) (a : R.N) :
    CallIso (f ▷ₐ R.nObj a) := by
  constructor
  · unfold CallInj; rw [callReading_wr,call_nObj,h.1]
  · unfold CallSurj; rw [callReading_wr,call_nObj,h.2]

theorem SlopeTilt.callReading_pre (t : R.SlopeTilt) :
    (lengthReading t.length).pre t.cut = R.callReading :=
  Reading.ext t.length_cut t.rk_cut

theorem SlopeTilt.callReading_rk (t : R.SlopeTilt) (f : Mor X Y) :
    t.length.rk (t.cut.map f) = R.callReading.rk f := t.rk_cut f

private theorem callReading_seq (f : Mor X Y) (g : Mor Y Z) [ExRegAPI] :
    R.callReading.rk f + R.callReading.rk g - R.call 0 Y ≤ R.callReading.rk (f ≫ₐ g) ∧
    R.callReading.rk (f ≫ₐ g) ≤ R.callReading.rk f ∧
    R.callReading.rk (f ≫ₐ g) ≤ R.callReading.rk g := by
  obtain ⟨t⟩ := R.nonempty_slopeTilt
  simp only [← t.callReading_rk, ← t.length_cut, t.cut.map_seq]
  exact ⟨sub_le_iff_le_add.mpr (t.length.le_rk_seq_add ..),
    t.length.rk_seq_le_left .., t.length.rk_seq_le_right ..⟩

theorem CallInj.seq [ExRegAPI] {g : Mor Y Z} (h : CallInj g) (f : Mor X Y) :
    R.callReading.rk (f ≫ₐ g) = R.callReading.rk f := by
  obtain ⟨l,u,-⟩ := callReading_seq f g
  rw [h,add_sub_cancel_right] at l
  exact le_antisymm u l

theorem CallSurj.seq [ExRegAPI] {f : Mor X Y} (h : CallSurj f) (g : Mor Y Z) :
    R.callReading.rk (f ≫ₐ g) = R.callReading.rk g := by
  obtain ⟨l,-,u⟩ := callReading_seq f g
  rw [h,add_sub_cancel_left] at l
  exact le_antisymm u l

variable {ι : Type} [Fintype ι]

abbrev callPort (p : Fmt R.C ι) : PortVal R.N ι := R.callReading.port p R.nObj

theorem SlopeTilt.port (t : R.SlopeTilt) (p : Fmt R.C ι) :
    (lengthReading t.length).vals t.act.toBiAF (p.map t.cut) = callPort p := by
  rw [callPort,← t.callReading_pre]
  exact (lengthReading t.length).vals_map (j := AF.id _) ⟨t.bridge.move,t.bridge.natural⟩ p

theorem callPort_iso {p q : Fmt R.C ι} (e : p.Iso q) :
    callPort p = callPort q :=
  R.callReading.vals_iso _ e

theorem callPort_intertwine [ExRegAPI] {p q : Fmt R.C ι}
    {s : Mor p.src q.src} {t : Mor p.tgt q.tgt}
    (hs : CallIso s) (ht : CallIso t) (h : p.Intertwine q s t) :
    callPort p = callPort q := by
  refine PortVal.ext hs.mass ht.mass fun u => ?_
  let H := tensorBi R.C
  let v := u.map R.nObj
  have e := h.pair H (.refl v)
  exact ((ht.wr u.tgt).1.seq _).symm.trans
    ((congrArg R.callReading.rk e).trans ((hs.wr u.src).2.seq _))

theorem callPort_amp (p : Fmt R.C ι) (a : R.N) :
    callPort (p.map (tRight (R.nObj a))) = len R.N a • callPort p := by
  let H := R.nAction.toBiAF
  let e : BiAI (H.pre (tRight (R.nObj a)) (AF.id _)) (H.post (tRight (R.nObj a))) :=
    ⟨fun X => R.nAction.swap X a, fun f g => R.nAction.swap_nat f (aid _) g⟩
  refine (R.callReading.vals_map e p).trans ?_
  exact PortVal.ext ((call_nObj ..).trans (mul_comm ..))
    ((call_nObj ..).trans (mul_comm ..))
    (fun _ => (callReading_wr _ a).trans (mul_comm ..))

end Rank
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
