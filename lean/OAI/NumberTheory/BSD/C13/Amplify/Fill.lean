module

public import OAI.NumberTheory.BSD.C13.Amplify.API
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.C13.Mixed.Spec
public import OAI.NumberTheory.BSD.C13.Light.Walk
public import OAI.NumberTheory.BSD.C06.Lex.Length
public import OAI.NumberTheory.BSD.C13.Conserve.LightXP
import OAI.NumberTheory.BSD.C13.Light.CallMono
import OAI.NumberTheory.BSD.C13.Conserve.Meet
import OAI.NumberTheory.BSD.C06.LexCut.XP.Tensor
import OAI.NumberTheory.BSD.C13.Amplify.Core
import OAI.NumberTheory.BSD.C06.Lex.WidthAct
import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.C12.BLex.Tensor
import OAI.NumberTheory.BSD.C03.Slope.Law

set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.HeckeWeil.AR
open scoped ComplexOrder
open OAI.NumberTheory.RankCircuits.EC (Geo)

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD.C13.Amplify
variable {E : Geo} {I : Scope} {S : Split I} {A : AC}
    {F : BLex (widthChart E I) A}

lemma Fair.walks {N : Screen F.gen} (h : Fair S F N)
    {x} (hx : GoodWidthIn I x) : S.Walks F x N where
  good _ _ := h.clear _
  rank _ hp :=
    h.blind (hx.add (hp.mono S.u_sub)) hx (by rw [map_add, S.mm_of_u hp.2, add_zero])
  shift := by
    intro p d hp hd s hs
    have hb := hx.add (hp.mono S.u_sub)
    exact h.steady hb (hb.add (hd.mono S.u_sub).good) s (by rwa [add_sub_cancel_left])

section
variable [_root_.OAI.NumberTheory.BSD.LexLength] [_root_.OAI.NumberTheory.BSD.AG.EncodeAPI]
  [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI] [_root_.OAI.NumberTheory.BSD.C13.MixedAPI]
  [_root_.OAI.NumberTheory.BSD.C13.ChargeAPI]

lemma mkKit (L : Light S F) (h : ∀ W, S.pos W → F.Good W) : Kit L := by
  have hg W hw := BLex.Good.gen (h W hw)
  have hb := F.gen.blind_of_good S hg
  exact {
    mul := by
      intro _ _ _ hu hv hw s hs t ht
      rw [mul_comm]
      exact (F.gen.act_mul hu hv hw ht hs).symm
    exactRow := by
      rintro _ _ _ _ h hh hr rfl rfl
      exact hr.short_pencil hh.good hh.good h.s_mem h.t_mem h.noBase
    formula n {H V} h hh _ := by
      have e := n.sub.lExact_pencil (V-H-H) hh.good hh.good h.s_mem h.t_mem h.noBase
      rw [sub_add_cancel, sub_add_cancel] at e
      exact span_len n.toCut h V e
    onto n {_ _} h hh hr := span_onto n.toCut h rfl
      (hr.short_pencil hh.good hh.good h.s_mem h.t_mem h.noBase).2.2
    stepLe {_ _} f {_ _} hu hd :=
      F.gen.len_le_of_pencil hu (hu.add hd.good) rfl f.s_mem f.t_mem f.noBase
    stepCall := by
      rintro n _ _ _ f _ hu hd rfl hy le hs ht
      exact (n.fewer_top_of_pencil hu (hu.add hd.good) rfl f.s_mem f.t_mem f.noBase
        le hy hs ht).call_le _
    blind n := n.blind_len hb
    convex n := n.wideConvex_len
    secant := S.blind_of_mono
    twist := by
      intro _ _ hn hx le _ _ hw hp _ hc
      rw [sub_sub_sub_comm]
      exact L.le_price_sub hb hw.good (hx.walks hw.good) (hn.walks hw.good) (le _) hp hc
    mixed n _ h := MixedAPI.hasFlatLeading L hg n (fun W _ => h W)
  }

end

variable {ι : Type} {P : Pairs S ι} {T : Width} {α γ : ℚ} {ν r : ℝ}
variable {L : Light S F}
variable {σ : Type}

lemma Base.conserved_meet [MixedAPI] (b : Base P T α γ ν r L)
    [Finite σ] (cuts : σ → F.RCut) (hf : ∀ i, Fresh P T (cuts i))
    (a c) (hw : S.inTail T (P.center a c 0)) :
    P.Conserved a c (BLex.RCut.meet cuts).degree :=
  Pairs.conserved_meet L b.good (S.pos_diag_iff.mp (by simpa using b.pos hw))
    (b.call a c hw) (b.conserved a c hw) (fun i => (hf i).conserved a c hw)

namespace Base

variable (k : Kit L) (b : Base P T α γ ν r L)

include k b

lemma sound (cuts : σ → F.RCut) {a c : ℚ} (va : α < a) (vc : γ < c) (t) :
    (stock cuts (site P a c t)).Sound := by
  refine ⟨b.rank_pos k _ _ ?_ t, fun i => clear F (cuts i) _⟩
  exact tail_const b.threshold va vc 0

variable [A.Tensor] {K : A.Bundle}

omit k b in
lemma eval_tens (K : A.Bundle) (W) : (F.tensRight K).eval W = F.eval W ⊗ᵦ K :=
  BLex.tensRight_obj ..

omit k b in
lemma good_tens (K : A.Bundle) {W} (hw : F.Good W) : (F.tensRight K).Good W :=
  ⟨hw.valid, fun d => LexMod.Acyclic.tensRight K.obj (hw.acyclic_add d)⟩

lemma conserved_tens (K : A.Bundle) (a c) (hw : S.inTail T (P.center a c 0)) :
    P.Conserved a c (fun W => ((F.tensRight K).eval W).mass) := by
  intro t
  simp only [eval_tens, AC.Bundle.mass_tens, b.rank_center k a c hw]
  rw [show (F.eval _).mass = _ from b.conserved a c hw t]

lemma tens [A.Ambient] (hn : K.Neutral) (hpos : 0 < K.rank)
    {L' : Light S (F.tensRight K)} (hl : L'.lamp = L.lamp)
    (hcol : ∀ i, Set.range (L'.mesh i).point = Set.range (L.mesh i).point) :
    Base P T α γ ν (r*K.rank) L' where
  threshold := b.threshold
  vert := b.vert
  horiz := b.horiz
  freq := b.freq
  factor := mul_pos b.factor hpos
  lam := by rw [hl]; exact b.lam
  refs i := by rw [hl]; exact b.refs i
  lower i j := by
    obtain ⟨x,eq⟩ := (hcol i).subset (Set.mem_range_self j)
    rw [← eq]
    exact b.lower i x
  good W hw := good_tens K (b.good W hw)
  rank a c hw := by
    rw [eval_tens, AC.Bundle.rank_tens, b.rank _ _ hw, mul_right_comm]
  conserved := b.conserved_tens k K
  call a c hw := by
    obtain ⟨z,hz⟩ := b.call a c hw
    refine ⟨z * K.rank, fun t => ?_⟩
    have h := (F.eval (P.center a c t)).call_tens_le K 0 0
    rw [add_zero, hn.slopesLE.call_eq, mul_zero, add_zero] at h
    rw [eval_tens]
    exact h.trans (mul_le_mul_of_nonneg_right (hz t) hpos.le)
  slopes a c hw := by
    rw [eval_tens]
    simpa only [add_zero] using (b.slopes a c hw).tens hn.slopesGE

lemma fresh_cross {x : F.RCut} (hf : Fresh P T x) {y : K.Cut} (hy : K.Good y) :
    Fresh P T (x.crossRight hy) := by
  refine ⟨fun W hw => x.crossRight_good hy W (hf.good W hw)
    (BLex.Good.gen (b.good_tail hw)), ?_⟩
  intro a c hw t
  have formula := x.mass_sub_degree_crossRight hy
  have eq := k.blind x (P.good_center a c t) (P.good_center a c 0) (by simp)
  have hm : (F.eval _).mass = _ := b.conserved a c hw t
  have hm' : ((F.tensRight K).eval _).mass = _ := b.conserved_tens k K a c hw t
  rw [← sub_right_inj (a := ((F.tensRight K).eval _).mass), formula, hm', formula]
  rw [eq, hm, hf.conserved a c hw t, b.rank_center k a c hw, b.rank_center k a c hw]

open OrderDual

omit k b in
lemma rate (cuts : σ → F.RCut) (q : Casting.Stock.Trial A σ)
    (z : q.τ → (F.tensRight q.K).RCut)
    (he : ∀ i W, (z i).eval W = ((cuts (q.σ i)).eval W).cross (ofDual (q.k i))) (W) :
    (stock cuts W).rate q =
      fee _ (BLex.RCut.meet z) W / ((F.tensRight q.K).eval W).rank := by
  have ev : (BLex.RCut.meet z).eval W = ⨅ i, (z i).eval W := LexMod.Cut.iInf_obj ..
  rw [fee, BLex.RCut.degree, ev]
  simp only [he]
  rfl

end Base

variable [_root_.OAI.NumberTheory.BSD.LexLength] [_root_.OAI.NumberTheory.BSD.AG.EncodeAPI]
  [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI] [_root_.OAI.NumberTheory.BSD.MarkAPI]
  [_root_.OAI.NumberTheory.BSD.MarkRR] [_root_.OAI.NumberTheory.BSD.C13.MixedAPI]
  [_root_.OAI.NumberTheory.BSD.C13.ChargeAPI] [_root_.OAI.NumberTheory.BSD.C13.LightXP]

public theorem complete : API := by
  constructor
  intro E I A _ _ ι _ S F P T α γ ν r L b σ cuts hf a c a' c' gain va vc t
  have k := mkKit L b.good
  refine ⟨b.sound k cuts (Rat.cast_lt.mp (va.trans_le gain.1)) (vc.trans_le gain.2.1) _,
    b.sound k cuts (Rat.cast_lt.mp (lt_min_iff.mp va).1) vc _, ?_⟩
  intro q
  obtain ⟨L',lamp,col⟩ := L.spectator q.K q.neutral
  have b' := b.tens k q.neutral q.rank_pos lamp (congrFun col)
  let z (i : q.τ) := (cuts (q.σ i)).crossRight (q.good i)
  have eq (i W) :
      (z i).eval W = ((cuts (q.σ i)).eval W).cross (OrderDual.ofDual (q.k i)) :=
    LexMod.Cut.crossRight_eval ..
  have fresh i : Fresh P T (z i) := b.fresh_cross k (hf _) (q.good i)
  let := Fintype.ofFinite q.τ
  rw [Base.rate cuts q z eq, Base.rate cuts q z eq, add_zero]
  exact b'.core (mkKit L' b'.good) z fresh _ rfl (b'.conserved_meet z fresh) gain va vc t

end OAI.NumberTheory.BSD.C13.Amplify
