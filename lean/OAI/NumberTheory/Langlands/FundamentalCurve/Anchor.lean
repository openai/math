module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Seafan
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryAPI
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.ArrowBasic
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-! Rove. Unit ideal witness via compression of kernel and range. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Mor
open scoped Ac

private theorem rational_cuts {R : Arith} {A : R.Bundle} {f : Mor A.gen A.gen}
    (h : A.Rat A f) : A.Rational f.ker ∧ A.Rational f.range := by
  change (A.bip A).Rational f.graph at h
  have k := h.pull A bip.inl
  have r := h.push A bip.snd
  rw [Arith.Bundle.map_inl] at k
  rw [Arith.Bundle.map_snd] at r
  constructor
  · convert k using 1
    ext x
    erw [mem_ker,mem_pull,mem_graph]
    simp
  · convert r using 1
    ext y
    rw [mem_range,mem_push]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨bip.pair x (f.act x), by apply mem_graph.mpr; simp, by simp⟩
    · rintro ⟨_,m,rfl⟩; exact ⟨_, mem_graph.mp m⟩


variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level) {X Y Z S : B.R.NG}

private theorem wire_cuts [ResolutionAPI false] {f : Mor X X} (h : L.WireRat f) :
    L.WireCut (B.R.ng.map f).ker ∧ L.WireCut (B.R.ng.map f).range := by
  obtain ⟨k,r⟩ := rational_cuts ((L.wireRat_iff _).mp h).1
  obtain ⟨g,_,rfl⟩ := h
  exact ⟨⟨k,(L.mem_range_liftCut_iff _).mp ⟨_, (L.horiz false).realize.cut_ker g⟩⟩,
    ⟨r,(L.mem_range_liftCut_iff _).mp ⟨_, (L.horiz false).realize.cut_range g⟩⟩⟩

variable [SecondCountableTopology T.K]
open Ranked
local notation "W" => L.wires

private theorem rank_ofNG (X) : (B.R.ofNG X).rank = (W).size X := by
  change (len B.R.G) _ = (len B.R.G).rk (aid _)
  rw [Length.rk_aid]
  rfl

omit [SecondCountableTopology T.K] in
private theorem src_kept {f : Mor X X} {c : Corner (X ⊗ₒ S) Y}
    {d : Corner (X ⊗ₒ S) Z} (s : L.WireSplit ((B.R.ng.map f).ker.tensor ⊤) c d) :
    d.e ≫ₐ f ▷ₐ S = f ▷ₐ S := by

  have z : c.i ≫ₐ f ▷ₐ S = 0 := by
    change B.R.ng.map c.i ≫ₐ (B.R.ng.map f) ▷ₐ (B.R.ng.obj S) = 0
    rw [← range_le_ker_iff, s.range_eq, Sb.tensor, range_le_ker_iff,tMap_seq_tMap,ker_incl_seq]
    exact zero_tMap ..
  have e := congrArg (· ≫ₐ f ▷ₐ S) s.total
  rw [aid_seq,add_seq,Corner.e,Mor.seq_assoc,z,seq_zero,zero_add] at e
  exact e

omit [SecondCountableTopology T.K] in
private theorem tgt_kept {f : Mor X X} {c : Corner (X ⊗ₒ S) Y}
    {d : Corner (X ⊗ₒ S) Z} (s : L.WireSplit ((B.R.ng.map f).range.tensor ⊤) c d) :
    f ▷ₐ S ≫ₐ c.e = f ▷ₐ S := by
  let g := (B.R.ng.map f) ▷ₐ (B.R.ng.obj S)
  have e : g.range ≤ (B.R.ng.map c.i).range := by
    unfold g
    rw [range_tensor,range_aid,s.range_eq]
  change g ≫ₐ B.R.ng.map c.e = g
  apply Mor.ext; intro x
  obtain ⟨y,eq⟩ := range_le_iff.mp e x
  have id : B.R.ng.map c.i ≫ₐ B.R.ng.map c.e = B.R.ng.map c.i := by
    rw [← B.R.ng.map_seq,Corner.e,←Mor.seq_assoc,c.ip,aid_seq]
  rw [seq_apply, ←eq, ← seq_apply,id]

variable [L.CoreScores]
local notation "s" => L.wires.score

private theorem pin {f : Mor X X} (r : (s).rat f) (c d : Corner X Y)
    (src : c.e ≫ₐ f = f) (tgt : f ≫ₐ d.e = f) (rk : (s).rank f = (W).size Y)
    (rc : (s).rat c.i) (rd : (s).rat d.p) :
    ∃ h, (s).rat h ∧ f ≫ₐ h = c.e := by
  let g := c.i ≫ₐ f ≫ₐ d.p
  have cp : c.p ≫ₐ g = f ≫ₐ d.p := by
    rw [← src]
    rw [Mor.seq_assoc]
    exact (Mor.seq_assoc ..).symm
  have full : (s).rank g = (W).size Y := by
    refine le_antisymm ((W).rank_le_src _) ?_
    rw [← rk, ← tgt, Corner.e, ← Mor.seq_assoc, ← cp]
    exact ((W).seq.rank_left _ _).trans ((W).seq.rank_right _ _)
  obtain ⟨e,eq⟩ := (W).rank_full full full
  refine ⟨d.p ≫ₐ e.inv ≫ₐ c.i, (W).seq.rat rd ((W).seq.rat ((W).inverse e |>.rat
    (eq.symm ▸ (W).seq.rat rc ((W).seq.rat r rd))) rc),?_⟩
  rw [← Mor.seq_assoc, ← cp, Mor.seq_assoc, ← eq, ← Mor.seq_assoc e.hom,e.hom_inv,aid_seq]
  rfl

public theorem liveEdge_of [ResolutionAPI false] [L.Supply]
    (compressed : L.Compress) : (W).LiveEdge := by
  intro X f r nz
  obtain ⟨k,m⟩ := wire_cuts L r
  have fp := (s).rank_pos.mpr nz
  have h : B.R.rank (B.R.ng.map f).ker.obj + (s).rank f = (W).size X :=
    (rank_ofNG L X) ▸ (len _).ker_add_rk (B.R.ng.map f)
  have := Supply.inter (L := L)
  obtain ⟨Y,y⟩ := (W).exists_size fp.le
  obtain ⟨Z,z⟩ := (W).exists_size
    (show 0 ≤ B.R.rank (B.R.ng.map f).ker.obj by linarith [(W).rank_le_src f])
  obtain ⟨S,rk,u⟩ := compressed.split (fun _ : Bool => X) (fun i => cond i Z Y)
    (fun i => cond i Y Z) (fun i => cond i (B.R.ng.map f).ker (B.R.ng.map f).range)
    (by rintro (_|_); exact m; exact k)
    (fun i => by
      rw [rank_ofNG L]; cases i
      · exact y.symm
      · exact z.symm)
    (fun i => by
      rw [rank_ofNG L,rank_ofNG L,rank_ofNG L,← h,← y,← z]; cases i
      · exact add_comm ..
      · rfl)
  rw [rank_ofNG L] at rk
  have p : 0 < (W).size S := rk.symm ▸ zero_lt_one
  have yp : 0 < (W).size (Y ⊗ₒ S) := by rw [(W).size_tensor,y]; exact mul_pos fp p
  obtain ⟨_,c,src⟩ := u true
  obtain ⟨d,_,tgt⟩ := u false
  have rc := (L.wireStrict_iff _).mp src.valid'.i
  obtain ⟨g,gr,e⟩ := pin L (((W).whisker S p).rat_iff.mpr r) c d
    (src_kept L src) (tgt_kept L tgt)
    (show _ = (W).size (Y ⊗ₒ S) by rw [((W).whisker S p).rank,(W).size_tensor,y])
    rc.rat ((L.wireStrict_iff _).mp tgt.valid.p).rat
  exact ⟨⟨_,p⟩,⟨_,yp⟩,c,⟨rc,(L.wireStrict_iff _).mp src.valid'.p⟩,aid _,g,
    ((W).clear_aid _).rat,gr,(aid_seq _).trans e⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

open Tower.Level

public theorem misfit_of [HaveCurve] [HaveExtraScores] [HaveSupply] [HaveUnaryGates]
    [HaveCompression] [Arith.ResolutionAPI false]
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] :
    (∀ L : T.Level, L.Stranded) ∧ (full (T := T)).Contrast := by
  exact ⟨fun L => L.stranded_of (L.liveEdge_of (compress L)), contrast_of _⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
