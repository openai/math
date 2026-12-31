module

public import OAI.CategoryTheory.Langlands.Skew.Bundle
public import OAI.NumberTheory.Langlands.Ac.Quiver.Tensor
public import OAI.NumberTheory.Langlands.FullSub.TensorFullSub
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.Recover
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Tensor on formal bundles

The symmetric constraints on products are inherited strictly levelwise.
Unit constraints via the virtual unit of `Model`, adapting proofs from
`OAI.NumberTheory.Langlands.FB.FBTensor`.
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands

open MeasureTheory Depths
open scoped Ac NNReal

set_option autoImplicit false

variable {M : Model} {d : ℝ≥0}

theorem at_constant_profile (ℓ : Length M.C ℝ) [ℓ.DepthBounded] {X : M.C} (h : Killed d X)
    {r : ℝ} (hr : ∀ t : ℝ, 0 ≤ t → t < d → ℓ.profile X t = r) :
    ℓ.Flat d X ∧ ℓ X = d * r := by
  have hf : ℓ.Flat d X := (ℓ.flat_iff_profile h).mpr fun t h₀ htd =>
    (hr t h₀ htd).trans (hr 0 le_rfl (h₀.trans_lt htd)).symm
  refine ⟨hf, ?_⟩
  rw [hf.len_eq, max_eq_left d.coe_nonneg]
  rcases d.coe_nonneg.eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  · rw [hr 0 le_rfl hp]

theorem Flows.form_profile {A : Levels M} (ha : Flows A) (r : M.w.Ω → ℝ)
    (h : ∀ d : ℝ≥0, Killed d (level d A))
    (hp : ∀ (d : ℝ≥0) e (t : ℝ), 0 ≤ t → t < d → (M.w.ev e).profile (level d A) t = r e) :
    Form A := by
  have hpair d e := at_constant_profile (M.w.ev e) (h d) (hp d e)
  refine ha.form_flat (∫ e, r e ∂M.w.μ) (fun d => (Model.flat_iff _ _).mpr fun e =>
    (hpair d e).1) (fun d => ?_)
  rw [← M.w.mean, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun e => (hpair d e).2)

theorem unit_iso {X : M.C} {t : ℝ} (hx : Killed t X) : (M.w.χ t X).IsIso :=
  (Mor.monic_iff_ker.mpr ((M.w.χ_ker _ _).trans hx)).isIso (M.w.χ_epic _ _)

theorem killed_tensor (X : M.C) {Y : M.C} {t : ℝ} (hy : Killed t Y) :
    Killed t (X ⊗ₒ Y) := by
  have i : IsoA (X ⊗ₒ Y) ((X ⊗ₒ Y) ⊗ₒ M.w.I t) :=
    ((IsoA.refl X).tensor (unit_iso hy).iso).trans (tAssoc X Y _).symm
  apply (len_faithful M.C).sb_eq_zero.mp
  rw [Length.sb_D, Model.h_eq, ← (len M.C).iso i, sub_self]

theorem inside (X : Bundle M) (e : M.w.Ω) {d : ℝ≥0} {t : ℝ} (ht : 0 ≤ t) (htd : t < d) :
    (M.w.ev e).profile (win d X) t = size e X := by
  rw [profile_win, max_eq_left ht, ite_eq_left htd]

theorem form_tensor (X Y : Bundle M) : Form (forget X ⊗ₒ forget Y) := by
  have flow : Flows (forget X ⊗ₒ forget Y) := {
    seq := by
      intro d b c h k
      change (down X k ⊗ₐ down Y k) ≫ₐ (down X h ⊗ₐ down Y h) =
        down X (h.trans k) ⊗ₐ down Y (h.trans k)
      rw [← tMap_seq, down_seq, down_seq]
    epic := fun h => (down_epic X h).tensor (down_epic Y h)
  }
  refine flow.form_profile (fun e => size e X * size e Y)
    (fun d => killed_tensor (win d X) (killed Y d)) ?_
  intro d e t ht htd
  change (M.w.ev e).profile (win d X ⊗ₒ win d Y) _ = _
  rw [M.w.product, inside X e ht htd, inside Y e ht htd]

instance : (forms M).MulClosed :=
  ⟨fun {X Y} hx hy => form_tensor (bundle X hx) (bundle Y hy)⟩

instance : SemTensor (Bundle M) :=
  (inferInstance : SemTensor (forms M).cat)

@[instance_reducible] def oneLevels (M : Model) : Levels M :=
  levels (fun d => M.w.I d) (fun h => M.w.drop (NNReal.coe_le_coe.mpr h))

theorem form_one : Form (oneLevels M) := by
  have flow : Flows (oneLevels M) := {
    seq := fun h k => M.w.drop_seq (NNReal.coe_le_coe.mpr h) (NNReal.coe_le_coe.mpr k)
    epic := fun h => M.w.drop_epic (NNReal.coe_le_coe.mpr h)
  }
  refine flow.form_ker 1 (fun h => M.w.drop_ker (NNReal.coe_le_coe.mpr h)) (fun d => ?_)
  change len M.C (M.w.I d) = _
  simp only [← M.w.mean, M.w.i_len, max_eq_left d.coe_nonneg, integral_const, probReal_univ,
    one_smul, mul_one]

@[instance_reducible] def one (M : Model) : Bundle M := bundle (oneLevels M) form_one

variable {A A' B B' : Bundle M}

/- Constraints modeled after the central case `OAI.NumberTheory.Langlands.FB.FBTensor`. -/

def extend (A : Bundle M) : Mor A (A ⊗ₒ one M) :=
  assemble (fun d => M.w.χ d (win d A)) (by
    intro d b h
    change _ ≫ₐ (down A h ⊗ₐ M.w.drop (NNReal.coe_le_coe.mpr h)) = _
    rw [← wl_seq_wr, ← Mor.seq_assoc, M.w.χ_drop, M.w.χ_nat])

def rUnit (A : Bundle M) : IsoA A (A ⊗ₒ one M) :=
  (isIso_of_win (f := extend A) (fun d => unit_iso (killed A d))).iso

def lUnit (A : Bundle M) : IsoA A (one M ⊗ₒ A) :=
  (rUnit A).trans (tBraid A _)

theorem rUnit_nat (f : Mor A A') :
    f ≫ₐ (rUnit A').hom = (rUnit A).hom ≫ₐ f ▷ₐ one M :=
  win_ext fun d => M.w.χ_nat d ((win d).map f)

theorem lUnit_nat (f : Mor A A') :
    f ≫ₐ (lUnit A').hom = (lUnit A).hom ≫ₐ one M ◁ₐ f := by
  rw [lUnit, lUnit, IsoA.trans_hom, IsoA.trans_hom, ← Mor.seq_assoc, rUnit_nat,
    Mor.seq_assoc, tBraid_nat, Mor.seq_assoc]

theorem triangle (A B : Bundle M) :
    (tAssoc A (one M) B).hom ≫ₐ A ◁ₐ (lUnit B).inv =
      (rUnit A).inv ▷ₐ B := by
  have h : (rUnit A).hom ▷ₐ B ≫ₐ (tAssoc A (one M) B).hom =
      A ◁ₐ (lUnit B).hom :=
    win_ext fun d => M.w.χ_triangle d (win d A) (win d B)
  have hi : ((rUnit A).hom ▷ₐ B).IsIso := (tRight B).map_isIso (rUnit A).hom_isIso
  apply hi.cancel_left.mp
  rw [← Mor.seq_assoc, h, ← wl_seq, ← wr_seq]
  simp

instance : Tensor (Bundle M) where
  tUnit := one M
  tLUnit A := (lUnit A).symm
  tRUnit A := (rUnit A).symm
  tLUnit_nat {A B} f := by
    apply (lUnit A).hom_isIso.cancel_left.mp
    rw [← Mor.seq_assoc, ← lUnit_nat]
    simp
  tRUnit_nat {A B} f := by
    apply (rUnit A).hom_isIso.cancel_left.mp
    rw [← Mor.seq_assoc, ← rUnit_nat]
    simp
  tTriangle := triangle

theorem win_tensor (d : ℝ≥0) (A B : Bundle M) :
    win d (A ⊗ₒ B) = win d A ⊗ₒ win d B := rfl

theorem win_tensor_map (d : ℝ≥0) (f : Mor A A') (g : Mor B B') :
    (win d).map (f ⊗ₐ g) = (win d).map f ⊗ₐ (win d).map g := rfl

theorem win_tRUnit_inv (d : ℝ≥0) (A : Bundle M) :
    (win d).map (tRUnit A).inv = M.w.χ d (win d A) := rfl

theorem win_tLUnit_inv (d : ℝ≥0) (A : Bundle M) :
    (win d).map (tLUnit A).inv =
      M.w.χ d (win d A) ≫ₐ (tBraid (win d A) _).hom := rfl

theorem size_tensor (A B : Bundle M) (e : M.w.Ω) :
    size e (A ⊗ₒ B) = size e A * size e B := by
  have h : (0 : ℝ) < ((1 : ℝ≥0) : ℝ) := by simp
  rw [← inside (A ⊗ₒ B) e le_rfl h, win_tensor, M.w.product,
    inside A e le_rfl h, inside B e le_rfl h]

theorem size_unit (e : M.w.Ω) : size e (tUnit (Bundle M)) = 1 := by
  change M.w.ev e (M.w.I (1 : ℝ≥0)) = _
  rw [M.w.i_len, NNReal.coe_one, max_eq_left zero_le_one]

/-! ## Reading sizes from ordinary lengths -/

/-- Ordinary rank. -/
def bulk (A : Bundle M) : ℝ := len M.C (win 1 A)

theorem size_continuous (A : Bundle M) : Continuous (fun e => size e A) :=
  M.w.continuous _

theorem size_mean (A : Bundle M) :
    ∫ e, size e A ∂M.w.μ = bulk A := M.w.mean _

theorem size_bip (e : M.w.Ω) (A B : Bundle M) :
    size e (bip A B) = size e A + size e B :=
  (M.w.ev e).bip (win 1 A) (win 1 B)

theorem size_product (A B : Bundle M) :
    ∫ e, size e A * size e B ∂M.w.μ = bulk (A ⊗ₒ B) := by
  simp only [← size_tensor, size_mean]

private theorem same {f g : M.w.Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a : (∫ e, f e * f e ∂M.w.μ) = ∫ e, g e * f e ∂M.w.μ)
    (b : (∫ e, f e * g e ∂M.w.μ) = ∫ e, g e * g e ∂M.w.μ) : f = g := by
  have i {h : M.w.Ω → ℝ} (hc : Continuous h) : Integrable h M.w.μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine Measure.eq_of_ae_eq (μ := M.w.μ) ?_ hf hg
  have z : (∫ e, (f e - g e) ^ 2 ∂M.w.μ) = 0 := by
    simp only [sq, mul_sub, sub_mul]
    rw [integral_sub, integral_sub, integral_sub, a, b, sub_self, sub_self, sub_self]
    all_goals apply i; fun_prop
  rw [integral_eq_zero_iff_of_nonneg] at z
  case hf => exact fun _ => sq_nonneg _
  case hfi => apply i; fun_prop
  exact z.mono fun e he => sub_eq_zero.mp (sq_eq_zero_iff.mp he)

theorem size_eq (h : ∀ X, bulk (A ⊗ₒ X) = bulk (B ⊗ₒ X)) :
    ∀ e, size e A = size e B :=
  congrFun (same (size_continuous A) (size_continuous B)
    (by rw [size_product, size_product, h])
    (by rw [size_product, size_product, h]))

theorem size_constant {r : ℝ} (h : bulk A = r) (k : bulk (A ⊗ₒ A) = r * r) :
    ∀ e, size e A = r :=
  congrFun (same (size_continuous A) continuous_const
    (by rw [size_product, integral_const_mul, size_mean, h, k])
    (by rw [integral_mul_const, size_mean, h, integral_const, probReal_univ, one_smul]))

/-- Availability of all strictly positive sizes. -/
def Sizes (M : Model) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ X : Bundle M, ∀ e, size e X = r

/-- The coherent ribbons hypothesis implies size availability.
In fact this uses just ordinary ranks of ribbon and square. -/
theorem sizes_of_ribbons
    (I : {r : ℝ // 0 < r} → Bundle M)
    (h : ∀ a, bulk (I a) = a)
    (mult : ∀ a b, Nonempty (IsoA (I a ⊗ₒ I b) (I ⟨a * b, mul_pos a.2 b.2⟩))) :
    Sizes M := by
  intro r hr
  let a : {r : ℝ // 0 < r} := ⟨r, hr⟩
  refine ⟨I a, size_constant (h a) ?_⟩
  exact ((len M.C).iso (((win 1).map_isIso (mult a a).some.hom_isIso).iso)).trans (h _)

end OAI.CategoryTheory.Langlands.Skew
