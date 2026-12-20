module
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.WidthInput
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Higher
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Inj
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Positive
import OAI.NumberTheory.BSD.RADCOM.EC.H.Exact
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Frame
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Cartier
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Normal
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Pad
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.DiagonalPrime

namespace OAI.NumberTheory.BSD.RADCOM.RRAux

open CategoryTheory AG AG.Space

section Coh

variable {F : Type} [Field F] {X Y : Space F}

private theorem point (L : Line (pt F)) : L.euler = 1 := by
  let e : L.sects ≃ₗ[F] F := LinearEquiv.ofBijective
    (L.Γeval (show pt F (LR.self F) from ())) (L.eval_bijective (Universal.pt F))
  rw [Line.euler, euler_concentrated _ _ 0 (L.acyclic_of_affine (IsAffine.pt F)),
      ← L.equivH0.finrank_eq, e.finrank_eq, Module.finrank_self, pow_zero, Nat.cast_one, mul_one]

variable [Cohigher] [X.Projective] [Y.Projective]

private theorem finite (L : Line X) (i : ℕ) : FiniteDimensional F (L.H i) :=
  (Cohigher.field L.bundle).finite i

private theorem divisor {L M : Line X} {s : X.Fn} (hs : s ∈ (M - L).sects)
    {f : Y ⟶ X} (hd : Divisor s f) :
    M.euler = L.euler + (M.pull f).euler := by
  have h := Line.les hs hd
  have := finite L
  have := finite M
  have := finite (M.pull f)
  exact euler_add
    (Filter.eventually_atTop.mpr L.H_bounded)
    (Filter.eventually_atTop.mpr M.H_bounded)
    (Filter.eventually_atTop.mpr (M.pull f).H_bounded)
    _ _ _ h.inj_zero h.exact_b h.exact_c h.exact_a

end Coh

public theorem cohomology [Cohigher] : Coh where
  euler_pt := point
  euler_iso L e := euler_equiv (L.HpullEquiv e)
  euler_divisor L T s hs hc _ hi hz :=
    divisor (s := s) (by rwa [sub_sub_cancel]) ⟨hc, fun _ => hi, hz⟩
  of_fibers L q h := Cohigher.of_fibers L.bundle q h
  of_pic h q _ := (Line.nonempty_H_equiv h q).some.injective.subsingleton
  of_pull L f g q hi _ := by
    refine ⟨fun x y => hi ?_⟩
    rw [← L.Hpull_Hpull, ← L.Hpull_Hpull,
      Subsingleton.elim (L.Hpull f q x) (L.Hpull f q y)]
  external_concentrated := Cohigher.concentrated_pi
  external_vanishes := Cohigher.vanishes_pi
  projective_pi _ _ := inferInstance
  finrank_sects L := L.equivH0.finrank_eq

public theorem elliptic [Curve.ThetaPositive] [UnaryCover] [UnaryCoh] :
    EllInput where
  projective _ _ _ _ := inferInstance
  cartier E _ _ _ _ := E.cartier_sz_fst _ _
  injective L _ hn q := Line.injective_Hpull_zsmul_pi _ hn L q
  nonzero_double E F _ _ _ := by
    have := UnaryCover.infinite E F
    obtain ⟨x,hx⟩ := exists_ne (0 : E.Point F)
    obtain ⟨y,rfl⟩ := E.nsmul_surjective_algClosed F (n := 2) (by decide) x
    exact ⟨E.points F y, by rwa [← map_nsmul, Ne, EmbeddingLike.map_eq_zero_iff]⟩

public theorem diagonalization : DiagInput where
  safe h _ hp hne := by
    obtain ⟨B,C,n,_,hn,hB,hC,e,_,d⟩ := h.exists_diag_p hp hne
    exact ⟨B,C,n,hn,hB,hC,e,d⟩

section Width

variable {E : Curve} {F : Type} [Field F] [E.Smooth F]
variable {I : OptI F} {ι : Type} [Fintype ι] {c : ι → Color}
variable {L : Line (E.powX F c)} {W : HMat ι}

private theorem width_insert (h : E.HasWidth I c L W)
    (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    E.HasWidth I (tailColor c j) (L.pull (insertAxis E c j b))
      (W.select (Subtype.val : {i // i ≠ j} → ι)) := by
  let f : {i // i ≠ j} → ι := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have hi : (QMat.select f).Integral I.isSome (c ∘ f) c := .select (fun _ => rfl)
  have k := h.affine hi.adj ((0 : pt F ⟶ _) ≫ insertAxis E c j b)
  rw [E.lin_select_adj I c hf, HMat.pull_adj] at k
  let g : E.powX F (tailColor c j) ⟶ E.powX F c := E.pad F c f
  have e : insertAxis E c j b = g ≫ translate (0 ≫ insertAxis E c j b) := by
    refine Curve.axes_ext (fun i => ?_)
    rw [comp_translate, (E.axis_additive ..).add_comp, Category.assoc, Category.assoc]
    by_cases hj : i = j
    · subst i
      have h0 : g ≫ E.axis F c j = 0 :=
        E.pad_axis_of_notMem F c (f := f) (fun ⟨a, ha⟩ => a.property ha)
      rw [insertAxis_self, h0, zero_add]
      rfl
    · rw [insertAxis_ne E c j b hj, (E.axis_additive ..).zero_comp, Hom.comp_zero, add_zero]
      exact (E.pad_axis F c hf ⟨i,hj⟩).symm
  rw [e]
  exact k

private theorem double_model [CubeLaw] (h : E.HasWidth I c L W) (hd : W.Diagonal) :
    ∃ d, (∀ j, (d j : ℝ) = 4 * W.diagonal j) ∧ DoubleModel L d := by
  obtain ⟨p,hp⟩ := h.normal
  have hd' : ((4:ℕ) • W).Diagonal := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact hd.smul _
  refine ⟨fun j => ⌊((4:ℕ) • W).diagonal j⌋, fun j => ?_, fun j => p ≫ E.axis F c j, ?_⟩
  · obtain ⟨a,ha⟩ := (h.integral.nsmul 4).int_diagonal j
    dsimp only
    rw [← ha, Int.floor_intCast, ha, ← Nat.cast_smul_eq_nsmul ℝ, HMat.diagonal_smul,
      Nat.cast_ofNat]
  · rw [hp, E.width_of_diag I c (HMat.on_univ _) hd', map_sum, Curve.pairing_fintype,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_zsmul, Category.id_comp, Category.assoc]

private theorem facts [CubeLaw] : WidthFacts E I c where
  integral h := h.integral
  linear h _ hb := h.pull hb
  comp hb hc n e := by
    have ho : (1 : QMat ι ι).Integral I.isSome c c := .one
    rw [← E.lin_mul I hb hc, e, E.lin_nsmul I ho, E.lin_one]
  width_wall j b := by
    have h := Curve.HasWidth.theta_affine (E := E) (I := I) (c := c) (.unitRow j) (-b)
    rw [E.row_unitRow, comp_translate, Hom.comp_neg, ← sub_eq_add_neg] at h
    exact h
  insert := width_insert
  model := double_model

end Width

public theorem widths [CubeLaw] : WidthInput where
  get _ _ _ _ _ _ _ _ := facts
  base h _ _ _ φ := h.base φ

end OAI.NumberTheory.BSD.RADCOM.RRAux
