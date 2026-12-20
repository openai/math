module
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.C06.Poly.Basic
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VoiceBuild
public import OAI.NumberTheory.BSD.C07.Local.Frob.Graph
public import OAI.NumberTheory.BSD.C07.Local.Frob.Duet
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.AG.Curve.Point
import OAI.NumberTheory.BSD.C06.Poly.Calc

/-!
# Lex module and Euler trace computation

On diagonal widths the module has volume given by the horizontal
presentations. We lower bound it on a mixed width using the graph
pencil inequality. Using the Euler polynomial identities both bounds
(for both signs) must then be sharp.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder
namespace OAI.NumberTheory.BSD.C07.Frob
open ShaFiniteness Stage Obj Horiz
open RankCircuits.EC (Geo)

/-- API of LexMod needed. -/
structure LexStable : Prop where
  act_mul {E : Geo} {J : Scope} {C : Stage} (Z : LexMod (widthChart E J) C)
    {U V W} (hu : GoodWidthIn J U) (hv : GoodWidthIn J V) (hw : GoodWidthIn J W)
    {s t} (hs : s ∈ marks E (W - V)) (ht : t ∈ marks E (V - U)) :
    Z.act U W (s*t) = Z.act V W s ∘ₒ Z.act U V t
  good_add {E : Geo} {J : Scope} {C : Stage} (Z : LexMod (widthChart E J) C)
    (hd : AllDiv J)
    {U V} (hu : Z.Good U) (hv : GoodWidthIn J V) (hp : V.PD J) :
    Z.Good (U+V)

variable {S : ArithSys} {E : Geo} {P : S.A.Point} {p : Nat.Primes} {e : Pad p}


structure Built (F : Frame S E P e) (x y : ℝ) where
  Z : LexMod (widthChart E {tag x, tag y}) P.D
  linear : Z.IsLinear (scal S P)
  good {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    Z.Good (diagW (tag x) (tag y) a b)
  iso {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    Z.eval (diagW (tag x) (tag y) a b) ≅ₒ F.space a b
  iso_a {a a' b : ℚ} (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b)
      {s} (hs : s ∈ marks E ((a'-a) • (tag x).sq)) :
    (iso ha' hb).hom ∘ₒ Z.act _ _ s =
      ((F.duet x y).a b).op a a' s ∘ₒ (iso ha hb).hom
  iso_b {a b b' : ℚ} (ha : 0 < a) (hb : 0 < b) (hb' : 0 < b')
      {s} (hs : s ∈ marks E ((b'-b) • (tag y).sq)) :
    (iso ha hb').hom ∘ₒ Z.act _ _ s =
      ((F.duet x y).b a).op b b' s ∘ₒ (iso ha hb).hom

namespace Built
variable {x y : ℝ} {F : Frame S E P e}


private lemma diagW_add (a d a' d' : ℚ) :
    diagW (tag x) (tag y) a d + diagW (tag x) (tag y) a' d' =
      diagW (tag x) (tag y) (a+a') (d+d') := diag_add ..

def of_valid [VoiceBuildAPI]
    (hv : (F.duet x y).Valid E (scal S P) (tag x) (tag y) (Set.Ioi 0) (Set.Ioi 0))
    (hne : tag x ≠ tag y) :
    Built F x y where
  Z := (F.duet x y).build E (scal S P) (tag x) (tag y) (Set.Ioi 0) (Set.Ioi 0)
  linear := hv.build_linear hne
  good := hv.build_good hne
  iso := hv.buildIso hne
  iso_a ha ha' hb _ hs := (hv.score hne).inter.a hb ha ha' hs
  iso_b ha hb hb' _ hs := (hv.score hne).inter.b ha hb hb' hs

variable (B : Built F x y)

private lemma ray_good (b : Bool) :
    GoodRowIn {tag x, tag y} .E (ray b x y) := by
  refine ⟨?_, ray_support ..⟩
  cases b
  · exact ((tag x).goodRow rfl).sub ((tag y).goodRow rfl)
  · exact ((tag x).goodRow rfl).add ((tag y).goodRow rfl)

private lemma good_test (h : LexStable) (b : Bool) :
    B.Z.Good (diagW (tag x) (tag y) 16 16 + testWidth b x y) := by
  have h8 : (0:ℚ) < 8 := by decide
  have hd := B.good h8 h8
  have hp : (diagW (tag x) (tag y) 8 8).PD {tag x, tag y} := by
    rw [← Finset.singleton_union]
    exact (Axis.w_pd.mpr h8).add_union (Axis.w_pd.mpr h8)
  have ht : GoodWidthIn {tag x, tag y} (testWidth b x y) :=
    (ray_good b).outer.nsmul 2
  rw [show (16:ℚ) = 8+8 by norm_num, ← diagW_add, add_assoc]
  refine h.good_add _ (by simp [AllDiv,tag]) hd (hd.valid.add ht) (hp.add_psd ht.2 ?_)
  rw [testWidth, two_smul]
  exact (FMat.PSD.outer _).add (FMat.PSD.outer _)

lemma diag_volume [EP.EulerAPI] {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    B.Z.volEuler (diagW (tag x) (tag y) a b) = (p.val:ℝ)*a + b := by
  rw [B.Z.volEuler_eval (B.good ha hb), AdditiveInvariant.vol.iso (B.iso ha hb), Frame.space,
    F.R.line_vol (rightPos p ha hb), rightW]
  push_cast
  rfl

private lemma pos16 : (0:ℚ) < 16 := by decide
private lemma pos20 : (0:ℚ) < 20 := by decide

variable [MarkAPI] [AG.ToSAPI]

private lemma mark4 {t : Raw E (RingAt e)} (ht : On t 4) (x) :
    wrap x 4 t ∈ marks E ((4:ℚ) • (tag x).sq) := by
  rw [show (4:ℚ) = (4:ℕ) by norm_num, Nat.cast_smul_eq_nsmul]
  exact ht.mem_wrap x

variable [OKAPI] [UnaryAPI]
  [AG.Curve.CubeAPI] [AG.EncodeAPI] [AG.Curve.MonomialAPI]

private lemma product_act (h : LexStable)
    {s t : Raw E (RingAt e)} (hs : On s 4) (ht : On t 4) :
    (B.iso pos20 pos20).hom ∘ₒ B.Z.act _ _ (wrap x 4 s * wrap y 4 t) ∘ₒ
      (B.iso pos16 pos16).symm.hom =
      F.R.mu (total p 16 20) _ (raise F.l (zoom 1 4 s)) ∘ₒ F.R.mu _ _ (zoom 1 4 t) := by
  have := valRing.smooth Kalg e F.good
  have hm : (20:ℚ)-16 = 4 := by norm_num
  have ha := mark4 hs x
  have hb := mark4 ht y
  rw [h.act_mul B.Z (B.good pos16 pos16).valid
      (B.good pos16 pos20).valid (B.good pos20 pos20).valid]
  case hs =>
    rwa [diagW, diagW, add_sub_add_right_eq_sub, ← sub_smul, hm]
  case ht =>
    rwa [diagW, diagW, add_sub_add_left_eq_sub, ← sub_smul, hm]

  have he : (4:ℚ)+16 = 20 := by norm_num
  rw [← Hom.assoc, ← Hom.assoc, B.iso_a pos16 pos20 pos20,
    Hom.assoc (((F.duet x y).a 20).op ..),
    B.iso_b pos16 pos16 pos20,
    F.left_form y pos16 pos20 he (by decide) ha (hs.form _),
    F.right_form x pos16 pos16 he (by decide) hb (ht.form _),
    Hom.assoc, Hom.assoc, Iso.hom_symm_comp, Hom.comp_id]
  · rfl
  · rwa [hm]
  · rwa [hm]

variable [EP.EulerAPI] [AG.stage.GradeAPI] [AG.Curve.ThetaAPI]
  [AG.Curve.CoordAPI] [AG.Curve.FrobLineAPI] [AG.Curve.RRAPI]

set_option backward.isDefEq.respectTransparency false in
/-- The mixed-width lower bound by the probe. -/
lemma lower (h : LexStable) (b : Bool) :
    16 * ((p.val:ℝ) + 1) + 2 * (signDeg E p b : ℝ) ≤
      B.Z.volEuler (diagW (tag x) (tag y) 16 16 + testWidth b x y) := by
  have hm := B.good_test h b
  rw [B.Z.volEuler_eval hm]
  have := valRing.smooth Kalg e F.good
  obtain ⟨q⟩ := probe_exists E (RingAt e) b
  obtain ⟨f,g,hf,hg,prod⟩ := q.marks x y
  refine q.vol_bound F.R F.l ?_
    (fun j => B.Z.act _ _ (f j) ∘ₒ (B.iso pos16 pos16).symm.hom)
    (fun i => (B.iso pos20 pos20).hom ∘ₒ B.Z.act _ _ (g i)) ?_
  · intro s hs
    exact F.fit_mark (by decide) (mark4 hs x) (hs.form _)
  intro i j
  rw [Hom.assoc, ← Hom.assoc (B.Z.act ..),
    ← h.act_mul B.Z (B.good pos16 pos16).valid hm.valid (B.good pos20 pos20).valid,
    prod, LexMod.act_sum, Hom.sum_comp, Hom.comp_sum]
  · exact Finset.sum_congr rfl fun k _ => B.product_act h (q.on_part i j k) (q.on_tail k)
  · rw [show (20:ℚ) = 4+16 by norm_num, ← diagW_add, ← sub_sub, add_sub_cancel_right]
    exact hg i
  · rw [add_sub_cancel_left]
    exact hf j

lemma lower_direction (h : LexStable) (b : Bool) :
    (signDeg E p b : ℝ) ≤
      (EP.u (ray b x y) • B.Z.volEuler) (diagW (tag x) (tag y) 16 16) := by
  have hl := B.lower h b
  rw [testWidth, ← Nat.cast_smul_eq_nsmul ℝ,
    B.Z.volEuler.add_smul_outer (ray_good b).1.toRealRow.sqRow,
    B.diag_volume pos16 pos16] at hl
  push_cast at hl
  linarith only [hl]

lemma trace_degree (h : LexStable) :
    (EP.u ((tag x).row - (tag y).row) • B.Z.volEuler) (diagW (tag x) (tag y) 16 16) =
      count E p := by
  have h₁ := B.Z.volEuler.add_outer (tag x).sqRow (diagW (tag x) (tag y) 16 16)
  have h₂ := B.Z.volEuler.add_outer (tag y).sqRow (diagW (tag x) (tag y) 16 16)
  have h₃ := B.lower_direction h true
  have h₄ := B.lower_direction h false
  have hx : diagW (tag x) (tag y) 16 16 + FMat.outer (tag x).row = diagW (tag x) (tag y) (16+1) 16 := by
    rw [diagW, diagW, add_smul, one_smul, add_right_comm]
  have hy : diagW (tag x) (tag y) 16 16 + FMat.outer (tag y).row = diagW (tag x) (tag y) 16 (16+1) := by
    rw [diagW, diagW, add_smul, one_smul, add_assoc]
  rw [hx, B.diag_volume (by positivity) pos16, B.diag_volume pos16 pos16] at h₁
  rw [hy, B.diag_volume pos16 (by positivity), B.diag_volume pos16 pos16] at h₂
  simp only [ray, testSum, signDeg, Bool.false_eq_true, ↓reduceIte] at h₃ h₄

  push_cast at h₁ h₂ h₃ h₄
  refine le_antisymm ?_ h₄
  rw [EP.u_add, sub_smul, add_smul, EP.Poly.sub_apply, EP.Poly.add_apply] at h₃
  rw [EP.u_sub, add_smul, add_smul, EP.Poly.add_apply, EP.Poly.add_apply]
  linarith only [h₁,h₂,h₃]

end Built

lemma count_eq [AG.Curve.PointAPI] [AG.Curve.CoordAPI] (hp : E.Good p) :
    (count E p : ℝ) = (p.val:ℝ) + 1 - frobTrace E p := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have := AG.Smooth.of_good E hp (ZMod p.val)
  rw [frobTrace, Nat.card_congr (AG.Curve.pointEquiv E (ZMod p.val)).toEquiv, count]
  push_cast
  ring

def PacketMatch (F : Frame S E P e) : Prop :=
  ∀ {v v' : ℚ}, 0 < v → ∀ (ev : p.val*v = v') (g : Dyad) (d : ℝ),
    (F.inLeft ev).hom.map (Cut.pi fun _ => siteK S E P v (dyadFrob E e g) d) =
      (F.chart v').hom.map (siteK S E P v' g (p.val*d))

lemma Built.hasTwin
    [MarkAPI] [AG.ToSAPI] [OKAPI] [UnaryAPI] [AG.Curve.PointAPI]
    [AG.Curve.CubeAPI] [AG.EncodeAPI] [AG.Curve.MonomialAPI]
    [EP.EulerAPI] [AG.stage.GradeAPI] [AG.Curve.ThetaAPI]
    [AG.Curve.CoordAPI] [AG.Curve.FrobLineAPI] [AG.Curve.RRAPI]
    {F : Frame S E P e} {x y} (B : Built F x y)
    (h : LexStable) (hm : PacketMatch F) :
    Nonempty (Twin S E P e (tag x) (tag y)) := by
  refine ⟨⟨B.Z,B.linear,B.good,
    fun ha hb => (B.iso ha hb).trans (F.inLeft (balance ..)).symm,
    fun ha hb => (B.iso ha hb).trans (F.chart _).symm,
    ?_, ?_, ?_, (B.trace_degree h).trans (count_eq F.good)⟩⟩

  · intro a a' b ha ha' hb s hs
    rw [Iso.trans_hom, Iso.trans_hom, Hom.assoc]
    rw [B.iso_a ha ha' hb hs, ← Hom.assoc, F.left_op, Hom.assoc]
  · intro a b b' ha hb hb' s hs
    rw [Iso.trans_hom, Iso.trans_hom, Hom.assoc]
    rw [B.iso_b ha hb hb' hs, ← Hom.assoc, F.right_op, Hom.assoc]
  · intro a b ha hb g d
    simp only [Iso.symm_trans, Iso.symm_symm, Iso.trans_hom, Hom.comp_map]
    rw [hm (leftPos p ha hb)]

end OAI.NumberTheory.BSD.C07.Frob
