module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.RuleDefs
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Marked
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Chain
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.TensR
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens

/-!
# Tensor compatibility for phase hypotheses
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace

variable {T : Tower} {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]

section

variable {A B : W.C.Ob} {X Y : W.G.Cut} {v : ℝ}

private lemma slopeSemi (a : W.Bundle A) (b : W.Semi B v) :
    W.slope (A * B) = ((W.slope A).shift v).scale (W.r B) := by
  rw [W.slope_mul a b.bundle, b.slope_eq, SLaw.shift, SLaw.scale, SLaw.scale,
    mul_smul_comm]

private lemma iCallMul (x : W.Reg A X) (y : W.Reg A Y) (l : X ≤ Y)
    (b : W.Semi B v) (t) :
    iCall (A*B) (X * (W.η.ob B).full) (Y * (W.η.ob B).full) t =
      W.r B * iCall A X Y (t+v) := by
  let Z := (W.η.ob B).full
  obtain ⟨g,hg,i⟩ := x.cell_iso_mul_full y l b.bundle
  have hs := W.slope_iso ((x.cell y l).mul b.bundle)
    (f := g.inv) (B := intervalObj (A*B) (X*Z) (Y*Z)) (by constructor; rw [Arr.src_inv,hg.tgt]; rw [Arr.tgt_inv,hg.src]; rfl) i.inv
  rw [iCall, ← hs, slopeSemi (x.cell y l) b, SLaw.call_scale _ (W.r_nonneg _),
    SLaw.call_shift, ← neg_add']
  rfl

end

variable {d : ℕ} {M : Marks d} {A H B : Pen T W.C} {ta tw : ℚ} {Q : HMat ℕ}
variable [W.Linear KB] [T.Laws] [RuleService]

section

variable (base : Base M A H B ta tw Q) {x : HMat ℕ}
include base

omit [RuleService] in
private theorem raw {P : Partition W} {ν ε} {x₀ : HMat ℕ}
    (g : Good M A H B ta tw ν ε P)
    (hx : x₀ ∈ A.dom) (hz : 0 ∈ H.dom)
    [Pen.Steps] :
    RawGood M B ta tw Q ν ε P where
  lex k := (g.lift k).both.lex
  lower := g.lower
  dispersion := g.dispersion
  chain := by
    have flat (k) := (g.lift k).both.flat
    have hb := base.joint.mem hx hz
    refine ⟨fun h => (flat 0).eq_all base.both.ex.gen.flatCut_full
        base.both.toDomain hb ?_ h,
      fun h => (flat _).eq_all base.both.lex.gen.toSeparated.flatCut_bot
        base.both.toDomain hb ?_ h,
      fun k {_} h => (flat _).le_all (flat k).toLexCut base.both.toDomain hb ?_ _ h⟩
    · rw [(g.lift _).split hx hz, g.chain.initial hx]
      simp only [Pen.full, Pen.gen_obj, base.joint.obj hx hz, W.η.ob_mulT, Ob.full_mul]
    · rw [(g.lift _).split hx hz, g.chain.final hx]
      simp
    · rw [(g.lift _).split hx hz,(g.lift _).split hx hz]
      exact mul_le_mul_left (g.chain.step k hx) _
  shift {a w} ha hw k l hl x hwid s := by
    have hm : M.diag a w ∈ A.dom := base.left.mem
      ⟨(M.width_diag a w).mono Finset.subset_union_left,
        (base.marks.diag_mem ha hw).2⟩
    let b := M.diag a w + l
    have hb : b ∈ A.dom := base.left.twist hm hl
    have e {y} (hy : y ∈ H.dom) (t) :
        call B (P.p' (k+1)) (P.p' k) t (b+y) =
        call A (P.p (k+1)) (P.p k) (t+⟪y, Q⟫) b := by
      rw [call, (g.lift _).split hb hy, (g.lift _).split hb hy, base.joint.obj hb hy]
      simpa [call,Pen.full,base.ref.rank hy] using iCallMul ((g.lift _).left.reg hb)
        ((g.lift _).left.reg hb) (g.chain.step k hb) (base.ref.semi hy) t
    rw [e (base.ref.mem (mixedDom.mem_empty_left.mpr hwid)) s]
    simpa using (e hz (s+⟪x, Q⟫)).symm

private theorem tensor [Pen.Steps] : TensorFacts M A H B ta tw Q := by
  obtain ⟨x,hx⟩ : A.dom.Nonempty := by rw [base.left.dom]; exact mixedDom.nonempty ..
  have hz := base.ref.mem (mixedDom.mem_empty_left.mpr HMat.Width.zero)
  have len_mul {p} (_hp : p ∈ A.dom) {U} (l : U ≤ A.gen.full p) :
      len (U * H.gen.full 0) = len U := by
    have e : len (H.gen.full 0) = 1 := base.ref.rank hz
    rw [ProductLength.len_mul l (show H.gen.full 0 ≤ _ from le_rfl), e, mul_one]
  refine ⟨fun g => raw base g hx hz, ?_, ?_⟩
  · intro X X' h p hp
    simpa [← h.split hp hz] using len_mul hp (h.left.flat.le hp)
  intro X X' Y Y' h k hxy
  have split {x y} (hx : x ∈ A.dom) (hy : y ∈ H.dom) :
      (X' ⊓ Y') (x+y) = (X ⊓ Y) x * H.gen.full y := by
    rw [Pi.inf_apply, h.split hx hy, k.split hx hy]
    have l : H.gen.full y ≤ (H.gen.obj y).full := le_rfl
    rw [Cut.mul_inf_mul_cut (h.left.flat.le hx) (k.left.flat.le hx) l l, inf_idem]
    rfl
  have r := h.both.lex.inf k.both.lex
  refine ⟨⟨(h.left.lex.inf k.left.lex).reg,hxy⟩,⟨r.reg,?_⟩,fun a b => split a b⟩
  apply r.lex.flatCut_of_rank base.both.lex.gen B.gen.isLocal_loc
  have mask {x} (hx : x ∈ B.dom) : x.onSet M.markers ∈ A.dom :=
    base.left.mem (mixedDom.onSet_markers (base.both.mixed hx) _)
  have w {x} (hx : x ∈ B.dom) :
      len ((X' ⊓ Y') x) = len ((X ⊓ Y) (x.onSet M.markers)) := by
    rw [(RuleService.mixed base.both).rank r hx (base.joint.mem (mask hx) hz) (by simp),
      split (mask hx) hz, len_mul (mask hx) (hxy.le (mask hx))]
  intro u hu d hon hd
  have v := base.both.add_step hu hon hd
  change len _ + len _ ≤ (2:ℝ) * len _
  rw [w hu, w v, w (base.both.add_step v hon hd), HMat.onSet_add, HMat.onSet_add]
  have hs : Step B.supp d := ⟨hd,hon⟩
  have t : Step A.supp (d.onSet M.markers) := by
    rw [base.left.supp]; exact (hs.mask _).left
  exact (hxy.rank_affine base.left.lex.gen A.gen.isLocal_loc
    (mask hu) t.on t.step).le

end

section

variable (b : Ambient M B ta tw) {S : W.C.Ob} (s : W.Neutral S)
include b s
omit [RuleService] [T.Laws]

private theorem ambientR :
    Ambient M (B.tensR S) ta tw where
  pos := b.pos
  marks := b.marks
  ta_nonneg := b.ta_nonneg
  tw_nonneg := b.tw_nonneg
  both := {
    toEx := b.both.ex.tensR s.bundle.flat
    toLinear := b.both.linear.tensR S
    disjoint := b.both.disjoint
    tail := b.both.tail
    supp := b.both.supp
    dom := b.both.dom
    bun _ h := (b.both.bun h).mul s.bundle
  }
  put ha hw t := by
    rw [Pen.tensR_obj, slopeSemi (b.both.bun (b.center ha hw t)) s.semi, SLaw.shift_zero,
      SLaw.put_scale _ (W.r_nonneg _), b.put ha hw t, mul_zero]
  conserved ha hw t := by
    beta_reduce
    have c := b.conserved ha hw t
    beta_reduce at c
    rw [Pen.tensR_obj, Pen.tensR_obj,
      W.d_mul (b.both.bun (b.center ha hw t)), W.d_mul (b.both.bun (b.diag ha hw)),
      c, s.eq, mul_zero, mul_zero]

omit b s in
private def tensR (P : Partition W) (S : W.C.Ob) : Partition W :=
  { P with p' := fun k x => P.p' k x * (W.η.ob S).full }

private theorem rawR {P : Partition W} {ε ν}
    (g : RawGood M B ta tw Q ν ε P) :
    RawGood M (B.tensR S) ta tw Q ν ε (tensR P S) where
  chain := {
    initial h := by
      change P.p' 0 _ * (W.η.ob S).full = _
      rw [g.chain.initial h, Pen.gen_tensR]
      simp [Pen.full, Ob.full_mul]
    final h := by
      change P.p' P.n _ * (W.η.ob S).full = _
      rw [g.chain.final h]
      simp
    step k _ h := mul_le_mul_left (g.chain.step k h) _
  }
  lex k := {
    reg _ h := ((g.lex k).reg h).mul s.bundle.reg_full
    lex := by rw [Pen.gen_tensR]; exact (g.lex k).lex.tensR _
  }
  lower := g.lower
  shift {a w} ha hw k l hl x hx t := by
    have e {v} (hv : v ∈ B.dom) (u) :
        call (B.tensR S) ((tensR P S).p' (k+1)) ((tensR P S).p' k) u v =
        W.r S * call B (P.p' (k+1)) (P.p' k) u v := by
      simpa only [add_zero, call, Pen.tensR_obj, tensR] using iCallMul ((g.lex _).reg hv) ((g.lex _).reg hv)
        (g.chain.step k hv) s.semi u
    have hb := b.both.twist (b.diag ha hw) (hl.mono Finset.subset_union_left)
    rw [e hb, e (b.both.twist hb (hx.mono Finset.subset_union_right)), g.shift ha hw k hl hx]
  dispersion {a w} ha hw i k hk x hx t ht := by
    have e {v} (hv : v ∈ B.dom) (k) :
        (B.tensR S).cutDeg ((tensR P S).p' k) v = W.r S * B.cutDeg (P.p' k) v := by
      have e := ((g.lex k).reg hv).deg_mul_full s.bundle
      rw [s.eq, mul_zero, zero_add] at e
      rw [mul_comm]; exact e
    have hr {v} (hv : v ∈ B.dom) (k) :
        len ((tensR P S).p' k v) = len (P.p' k v) * W.r S :=
      ProductLength.len_mul ((g.lex k).le hv) le_rfl
    have d := b.diag ha hw
    have d₁ := b.both.twist d hx
    have d₂ := b.both.twist d₁ ((b.marks.rowErr i ((tensR P S).q k)).sq.width.rat_smul t)
    have h := g.dispersion ha hw i k hk hx t ht
    unfold cellDeg cellLen at h ⊢
    rw [e d₁, e d₁, e d₂, e d₂, hr d, hr d]
    have : 0 ≤ W.r S := W.r_nonneg S
    simp only [tensR]
    linear_combination W.r S * h

end

private theorem primaryR (b : Ambient M B ta tw)
    {S : W.C.Ob} {X K} (s : W.Neutral S) (k : W.Reg S K)
    (p : Amp.Primary M B ta tw X) :
    Amp.Primary M (B.tensR S) ta tw
      (fun x => X x * (W.η.ob S).full ⊔ B.gen.full x * K) := by
  let Y x := X x * (W.η.ob S).full ⊔ B.gen.full x * K
  have r := RuleService.mixed b.both
  have f : Flat B X := ⟨p.reg, p.flat⟩
  have e {x} (hx : x ∈ B.dom) :
      (B.tensR S).cutDeg Y x =
        (W.r S - len K)*B.cutDeg X x + len K*B.cutDeg B.gen.full x +
          W.deg S K * (len (B.gen.full x) - len (X x)) := by
    have x' := p.reg hx
    have a := x'.bundle.reg_full
    have z := k.bundle.reg_full
    have h := x'.deg_ells a k z x'.le k.le
    rw [x'.deg_mul z, a.deg_mul k, x'.deg_mul k, W.deg_full S, s.eq] at h
    refine h.trans ?_
    simp only [Pen.cutDeg, Coh.r, ← Ob.len_full, Pen.full, Pen.gen_obj]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · exact fun x hx => ((p.reg hx).mul k.bundle.reg_full).sup
      ((b.both.bun hx).reg_full.mul k)
  · rw [Pen.gen_tensR]; exact p.flat.crossR b.both.ex.gen k.le
  · intro a w ha hw t
    have hc := b.center ha hw t
    have hd := b.diag ha hw
    have hm : (M.center a w t).onSet M.markers = (M.diag a w).onSet M.markers := by
      rw [b.marks.center_onSet_markers, (M.width_diag ..).on.onSet_eq]
    have he := b.conserved ha hw t
    beta_reduce at he
    rw [e hc,e hd,p.conserved ha hw t,r.rank f.lex hc hd hm,
      r.rank r.full.lex hc hd hm,deg_full,deg_full,he]
  · intro x hx y hy he i q hq D
    have st : Step (M.markers ∪ M.free) D :=
      ((b.marks.rowY i).sq.smul hq.le).left
    suffices eq : ∀ x ∈ B.dom, Amp.diff₂ ((B.tensR S).cutDeg Y) x D =
        (W.r S - len K)*Amp.diff₂ (B.cutDeg X) x D by
      rw [eq x hx, eq y hy]
      exact congrArg _ (p.second x hx y hy he i hq)
    intro z hz
    have hz' := b.both.step hz st
    have hr₁ := r.rank_affine f hz st
    have hr₂ := r.rank_affine r.full hz st
    have hd := r.ambient_affine hz st
    simp only [d2,diff] at hr₁ hr₂ hd
    rw [Amp.diff₂,e hz,e hz',e (b.both.step hz' st),Amp.diff₂]
    linear_combination len K * hd + W.deg S K * hr₂ - W.deg S K * hr₁

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

public theorem tensorService [Pen.Steps] [RuleService] : TensorService where
  tensor b := tensor b
  spectator b := {
    seq r s := ⟨_, {
      toAmbient := ambientR b s
      entry := r.entry
      good n := rawR b s (r.good n)
    }⟩
    primary := primaryR b
  }

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
