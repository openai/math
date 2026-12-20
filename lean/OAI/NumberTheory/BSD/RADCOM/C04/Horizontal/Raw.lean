module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MatrixLaws
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.BlockNormalize
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.LitOps
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import all OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Defs
import all OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Kit

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HFrame
open Filter Mold Sheet

variable (W : Coh) [W.Coords] (E : Curve)
variable {A B C : HMat ℕ} {s t u : Finset ℕ}

abbrev raw (A : HMat ℕ) := W.lit.obj (sh E A)

@[expose] def blocks : WidthBlocks W.C where
  obj := raw W E
  unit := W.lift 1 (raw W E 0) (W.lit.map (unit E))
  join A B := W.lift (raw W E A * raw W E B) (raw W E (A+B))
    (W.lit.map (join E A B (A+B)))

@[expose] def e := (blocks W E).normalizer
@[expose] def g (A) := W.η.arr (e W E A)

lemma tgt_e (A) : (e W E A).tgt = W.horiz E A := by
  unfold Coh.horiz e blocks raw join unit sh fr reg
  rfl

lemma send (A B f) : W.hsend E A B f =
    g W E B ⊚ W.lit.map (mat E A B f) ⊚ (g W E A).inv := by
  unfold Coh.hsend g e blocks raw mat join unit sh fr reg
  rfl

lemma join_on (A B) :
    (blocks W E).join A B :ₒ (raw W E A * raw W E B) ⟶ raw W E (A+B) :=
  W.lift_on ..

lemma unit_on : (blocks W E).unit :ₒ 1 ⟶ raw W E 0 := W.lift_on ..

private lemma isom {X Y : Mold} {M : X.Mat Y} (h : M.Global ⊤) (hp : Cost M 0)
    (hepi : (W.lit.map M).Epi)
    (hr : W.r (W.lit.obj X) = W.r (W.lit.obj Y)) :
    W.Isom (W.lit.obj X) (W.lit.obj Y) (W.lit.map M) :=
  W.lit.isom_zero h.toGood (by simpa using hp.pays) <|
    hepi.iso_of_le (by simpa using hr.le)

variable [FrameAPI] [Kit]

lemma neutral (ha : A.PD s) : W.Neutral (raw W E A) :=
  W.lit.neutral (good E ha)

open Budget in
lemma r (ha : A.PD s) : W.r (raw W E A) = (A.restr s).det := by
  refine W.lit.r_obj (good E ha) (tendsto_const_nhds.congr' ?_)
  filter_upwards [rank E ha, divFilter.eventually_pos] with D hD hp
  rw [Mat.rate, hD, grade E ha, dsq, pow_mul,
    mul_div_cancel_right₀ _ (by positivity)]

private lemma iso_unit :
    W.Isom 1 (raw W E 0) (W.lit.map (unit E)) := by
  rw [← W.lit.obj_one]
  have hu := global_unit E
  refine isom W hu (Kit.unit E) (W.lit.epi_map hu (range_unit E)) ?_
  rw [W.lit.obj_one, W.r_one, ← raw, r W E emp, HMat.det_of_isEmpty]

lemma eta_unit : W.η.arr (blocks W E).unit = W.lit.map (unit E) :=
  (iso_unit W E).eta_lift

variable [Curve.WidthRank]

lemma iso_join (ha : A.PD s) (hb : B.PD t) (h : Disjoint s t) :
    W.Isom (raw W E A * raw W E B) (raw W E (A+B))
      (W.lit.map (join E A B (A+B))) := by
  rw [raw, raw, ← W.lit.obj_mul]
  have hj := global_join E ha hb h
  refine isom W hj (Kit.join E ha hb) (W.lit.epi_map hj (range_join E ha hb h)) ?_
  rw [W.lit.obj_mul, W.r_mul, ← raw, ← raw, ← raw, r W E ha, r W E hb,
    r W E (ha.add_union hb), ha.on.det_restr_add_union hb.on h]

lemma eta_join (ha : A.PD s) (hb : B.PD t) (h : Disjoint s t) :
    W.η.arr ((blocks W E).join A B) = W.lit.map (join E A B (A+B)) :=
  (iso_join W E ha hb h).eta_lift

private lemma left_unit (ha : A.PD s) :
    (blocks W E).join 0 A ⊚ (blocks W E).unit * (raw W E A).id = (raw W E A).id := by
  have ju := join_on W E 0 A
  rw [zero_add] at ju
  have uu := unit_on W E
  have d : Disjoint ∅ s := by simp
  apply (neutral W E ha).bundle.ext (A := raw W E A) (by wt) (by wt)
  rwₒ [W.η.arr_compT, eta_join W E emp ha d, zero_add, W.η.arr_mulT,
    W.η.arr_idT, eta_unit]
  have j := global_join_eq E emp ha d (zero_add A).symm
  have a := good E ha
  have t := W.lit.map_congr (j.comp ((global_unit E).ten (Mat.global_id a))) (join_unit E ha)
  rw [W.lit.map_comp j ((global_unit E).ten (Mat.global_id a)),
    W.lit.map_ten (global_unit E) (Mat.global_id a), W.lit.map_id a, W.lit.map_lunit a] at t
  exact t

private lemma swap (ha : A.PD s) (hb : B.PD t) (h : Disjoint s t) :
    (blocks W E).join B A ⊚ (raw W E A).swap (raw W E B) = (blocks W E).join A B := by
  have j := join_on W E B A
  rw [add_comm B A] at j
  apply (neutral W E (ha.add_union hb)).bundle.ext _ (join_on W E A B)
  · rwₒ [W.η.arr_compT, eta_join W E hb ha h.symm, add_comm B A,
      W.η.arr_swapT, eta_join W E ha hb h]
    have a := good E ha
    have b := good E hb
    unfold raw
    rw [← W.lit.map_swap a b, ← W.lit.map_comp
      (global_join_eq E hb ha h.symm (add_comm A B)) (Mat.global_swap a b)]
    exact (W.lit.map_congr (global_join E ha hb h) (join_swap E ha hb h).symm).symm
  · wt

private lemma assoc (ha : A.PD s) (hb : B.PD t) (hc : C.PD u)
    (hst : Disjoint s t) (hsu : Disjoint s u) (htu : Disjoint t u) :
    (blocks W E).join (A+B) C ⊚ (blocks W E).join A B * (raw W E C).id =
    (blocks W E).join A (B+C) ⊚ (raw W E A).id * (blocks W E).join B C := by
  have h₁ : Disjoint (s ∪ t) u := Finset.disjoint_union_left.mpr ⟨hsu, htu⟩
  have h₂ : Disjoint s (t ∪ u) := Finset.disjoint_union_right.mpr ⟨hst, hsu⟩
  have hab := ha.add_union hb
  have hbc := hb.add_union hc
  have jac := join_on W E A (B+C)
  have jbc := join_on W E B C
  have jab := join_on W E A B
  have jc := join_on W E (A+B) C
  rw [← add_assoc] at jac
  apply (neutral W E (hab.add_union hc)).bundle.ext
    (A := raw W E A * raw W E B * raw W E C) (by wt) (by wt)
  rwₒ [W.η.arr_compT, eta_join W E hab hc h₁, W.η.arr_mulT, W.η.arr_idT,
    eta_join W E ha hb hst, W.η.arr_compT, eta_join W E ha hbc h₂,
    W.η.arr_mulT, W.η.arr_idT, eta_join W E hb hc htu, ← add_assoc]
  have a := good E ha
  have b := good E hb
  have c := good E hc
  have j := global_join E ha hb hst
  have k := global_join E hb hc htu
  have i := global_join E hab hc h₁
  have m := global_join_eq E ha hbc h₂ (add_assoc A B C)
  have p := Mat.global_id a
  have q := Mat.global_id c
  have e := W.lit.map_congr (i.comp (j.ten q)) (join_assoc E ha hb hc hst hsu htu)
  rw [W.lit.map_comp i (j.ten q), W.lit.map_ten j q, W.lit.map_id c,
    W.lit.map_comp (m.comp (p.ten k)) (Mat.global_assoc a b c),
    W.lit.map_assoc a b c, Arr.comp_id, W.lit.map_comp m (p.ten k),
    W.lit.map_ten p k, W.lit.map_id a] at e
  · exact e
  · simp [W.η.ob_mulT, mul_assoc]

lemma laws : (blocks W E).Laws where
  unit_on := unit_on ..
  unit_iso := (iso_unit W E).iso_lift
  join_on _ _ _ := join_on ..
  join_iso ha hb h := (iso_join W E ha hb h).iso_lift
  left_unit := left_unit W E
  swap := swap W E
  assoc := assoc W E

/-! ## Normalization -/

lemma normal : (blocks W E).Normal (e W E) := (laws W E).normal

lemma e_on (ha : A.PD s) : e W E A :ₒ raw W E A ⟶ W.horiz E A :=
  ⟨(normal W E).src ha, tgt_e ..⟩

lemma e_iso (ha : A.PD s) : (e W E A).Iso := (laws W E).normalizer_iso ha

lemma g_iso (ha : A.PD s) : W.Isom (raw W E A) (W.horiz E A) (g W E A) :=
  W.isom_eta (neutral W E ha).bundle (e_on W E ha) (e_iso W E ha)

lemma neutral_horiz (ha : A.PD s) : W.Neutral (W.horiz E A) :=
  (neutral W E ha).of_iso (e_on W E ha) (e_iso W E ha)

lemma r_horiz (ha : A.PD s) : W.r (W.horiz E A) = (A.restr s).det :=
  (g_iso W E ha).r.symm.trans (r W E ha)

lemma colors (ha : A.PD s) : (W.horiz E A).Colors ((↑) '' (s : Set ℕ)) := by
  rw [← tgt_e]
  exact (laws W E).normalizer_colors ha

lemma horiz_zero : W.horiz E 0 = 1 := (tgt_e ..).symm.trans (normal W E).tgt_zero

lemma horiz_add (ha : A.PD s) (hb : B.PD t) (h : Disjoint s t) :
    W.horiz E (A+B) = W.horiz E A * W.horiz E B := by
  rw [← tgt_e, ← tgt_e, ← tgt_e]
  exact (normal W E).tgt_add ha hb h

lemma g_join (ha : A.PD s) (hb : B.PD t) (h : Disjoint s t) :
    g W E (A+B) ⊚ W.lit.map (join E A B (A+B)) = g W E A * g W E B := by
  have he := e_on W E (ha.add_union hb)
  have hj := join_on W E A B
  unfold g
  rwₒ [← eta_join W E ha hb h, ← W.η.arr_compT,
    (normal W E).join ha hb h, W.η.arr_mulT]

/-! ## Naturality -/

variable {W} {V : Coh} [V.Coords] (F : W.Map V) [F.Coords]

omit [Curve.WidthRank] in
private lemma ob_raw (ha : A.PD s) : F.c.ob (raw W E A) = raw V E A :=
  F.lit_obj (good E ha)

omit [Curve.WidthRank] in
private lemma arr_unit : F.c.arr (blocks W E).unit = (blocks V E).unit := by
  dsimp only [blocks]
  rw [F.arr_lift (iso_unit W E).toIntegral, F.c.ob_one, ob_raw E F emp, F.lit_map (global_unit E)]

private lemma arr_join (ha : A.PD s) (hb : B.PD t) (h : Disjoint s t) :
    F.c.arr ((blocks W E).join A B) = (blocks V E).join A B := by
  dsimp only [blocks]
  rw [F.arr_lift (iso_join W E ha hb h).toIntegral, F.c.ob_mulT,
    ob_raw E F ha, ob_raw E F hb, ob_raw E F (ha.add_union hb),
    F.lit_map (global_join E ha hb h)]

private lemma map_normal :
    (blocks V E).Normal (fun A => F.c.arr (e W E A)) where
  src ha := by rw [F.c.src_arr, (e_on W E ha).src, ob_raw E F ha]; rfl
  unit := by
    rw [← arr_unit E F, ← F.c.arr_compT, (normal W E).unit, F.c.arr_one]
    rw [(unit_on W E).tgt, (e_on W E emp).src]
  join ha hb h := by
    rw [← arr_join E F ha hb h, ← F.c.arr_compT, (normal W E).join ha hb h, F.c.arr_mulT]
    rw [(join_on W E ..).tgt, (e_on W E (ha.add_union hb)).src]
  whole ha h hw := by
    rw [(normal W E).whole ha h hw, F.c.arr_enterT]
    dsimp only [blocks]
    rw [ob_raw E F ha]

lemma arr_e (ha : A.PD s) : F.c.arr (e W E A) = e V E A :=
  (map_normal E F).unique (laws V E) (normal V E) ha

lemma arr_g (ha : A.PD s) : F.g.arr (g W E A) = g V E A := by
  rw [g, ← F.eta_arr, arr_e E F ha]
  rfl

lemma ob_horiz (ha : A.PD s) : F.c.ob (W.horiz E A) = V.horiz E A := by
  rw [← tgt_e, ← F.c.tgt_arr, arr_e E F ha, tgt_e]

end OAI.NumberTheory.BSD.RADCOM.HFrame
