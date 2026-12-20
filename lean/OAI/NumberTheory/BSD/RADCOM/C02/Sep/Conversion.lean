module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.FareBasic
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
import OAI.NumberTheory.HeckeWeil.T.Basic.Gen
import OAI.NumberTheory.HeckeWeil.T.Core.Local

/-!
# Ordinary volume: local operations

Cold tariff: a rational linear operation at one letter is free,
provided it respects scores. Cases of the row, center and transverse
letter sites. Also taking minimum faces and sparse congruence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil T
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter Topology
open scoped Classical

variable {A E F : Type}

namespace QBox

/-- Linear operation on transverse letters. -/
@[instance_reducible] def pass (x : QBox A E) (p : (E → ℚ) →ₗ[ℚ] (F → ℚ)) :
    QBox A F :=
  { x with col := fun c a => p (x.col c a) }

lemma Has.pass {x : QBox A E} {v r} (h : x.Has v r) (p : (E → ℚ) →ₗ[ℚ] (F → ℚ)) :
    (x.pass p).Has (fun a => p (v a)) r := by
  obtain ⟨b,hb,h⟩ := h
  refine ⟨b,hb,fun a i => ?_⟩
  have hv : v a = ∑ c, b c • x.col c a := by ext; simp [h]
  simp [QBox.pass, hv]

lemma pass_mono {x y : QBox A E} (h : x ≤ y) (p : (E → ℚ) →ₗ[ℚ] (F → ℚ)) :
    x.pass p ≤ y.pass p :=
  le_of_columns fun c => (column_le h c).pass p

lemma Full.of_pass [Finite A] {x : QBox A E} {p : (E → ℚ) →ₗ[ℚ] (F → ℚ)}
    (h : (x.pass p).Full) : x.Full := by
  let := Fintype.ofFinite A
  refine full_iff.mpr fun b hb => full_iff.mp h b fun c i => ?_
  have : ∑ a, b a • x.col c a = 0 := by ext; simp [hb]
  simpa [pass] using congrFun (congrArg p this) i

lemma Full.perm {B : Type} [Finite B] {x : QBox A E} (h : x.Full) (e : A ≃ B) :
    (x.perm e).Full := h.iso (x.iso_perm e)

variable [Finite E] (g : (A → ℚ) ≃ₗ[ℚ] (A → ℚ))

private lemma mix_det [Fintype A] : IsUnit (LinearMap.toMatrix' (g : (A → ℚ) →ₗ[ℚ] _)).det := by
  rw [LinearMap.det_toMatrix', ← LinearEquiv.coe_det]
  exact Units.isUnit _

private lemma plant_mix [Fintype A] (x : QBox A E) (z : Plane) :
    ((x.plant z).left (LinearMap.toMatrix' (g : (A → ℚ) →ₗ[ℚ] _))).Iso ((x.mix g).plant z) (.refl _) :=
  ⟨fun _ _ _ => .rfl, fun _ => rfl, fun a ci =>
    congrFun (LinearMap.toMatrix'_mulVec g.toLinearMap
      (fun b => x.col ci.1 b ci.2)) a⟩

lemma Full.mix [Finite A] {x : QBox A E} (h : x.Full)
    (g : (A → ℚ) ≃ₗ[ℚ] (A → ℚ)) : (x.mix g).Full := by
  let := Fintype.ofFinite A
  exact ((h.plant 0).left (Matrix.linearIndependent_rows_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (mix_det g)))).iso (plant_mix g x 0)

end QBox

namespace Sep.Fare
variable (f : Fare)

section
variable [Law.VolRules] [Finite A] [Finite E] {x : QBox A E}

lemma w_mix [Nonempty A] (hx : x.Full) (g : (A → ℚ) ≃ₗ[ℚ] (A → ℚ)) :
    f.w (x.mix g) = f.w x := by
  let := Fintype.ofFinite A
  have hd := (QBox.mix_det g).ne_zero
  have hab : (Tariff.cold ℚ).abv _ = 1 := ite_eq_right hd
  have h := Law.total_left f.law 1 (hx.plant f.z) hd
  rw [hab, Real.log_one, mul_zero, add_zero, Law.total, Law.total,
    Law.vol_iso _ _ (QBox.plant_mix g x f.z)] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') h

lemma w_face (hx : x.Full) (a : A → ℝ) (b : x.C → ℝ)
    (h : ∀ i c j, x.col c i j ≠ 0 → a i ≤ b c)
    {v : x.C → A → E → ℚ}
    (hv : ∀ c i j, v c i j = if a i = b c then x.col c i j else 0)
    (hu : QBox.Full {x with col := v}) :
    f.w {x with col := v} ≤ f.w x :=
  Law.vol_face f.law 1 (hx.plant f.z) (U := Matrix.of fun i cj => v cj.1 i cj.2)
    hu a (b := b ∘ Prod.fst) ((x.rescore b).plant f.z).hs (fun _ _ => h _ _ _) (fun _ _ => hv ..)

end

lemma sep_place (g : Gen ℚ A) (J : ℝ) : (g.place 1 (hub J)).Separates :=
  fun _ _ h => Prod.ext ((h (hub J)).1 rfl)
    (g.sep fun p => (h (cloud 1 p)).2 p rfl)

lemma score_place (g : Gen ℚ A) (J : ℝ) :
    (g.place 1 (hub J)).Score (g.s ∘ Prod.snd) :=
  (g.hs.map _).comap _ fun _ _ _ h => h.2

variable [Price.ScoreRules] [Finite A]

lemma price_real [Nonempty A] {g : Gen ℚ A} (hg : g.Full) (J : ℝ) :
    ↑(f.law.hubReal 1 g J) = f.price.hubPrice 1 g J :=
  Price.scoreReal_mk f.price (sep_place ..) _ hg.tensor_ne_zero

/-- Sparse congruence for generators; covers the support columnwise. -/
lemma vol_congr {g h : Gen ℚ A} {Z : Type}
    (x : Z → g.X) (y : Z → h.X)
    (rel : ∀ p i j, g.view.rel p (x i) (x j) ↔ h.view.rel p (y i) (y j))
    (covg : ∀ a i, g.T a i ≠ 0 → i ∈ Set.range x)
    (covh : ∀ a i, h.T a i ≠ 0 → i ∈ Set.range y)
    (sc : ∀ i, g.s (x i) = h.s (y i))
    (col : ∀ a i, g.T a (x i) = h.T a (y i)) :
    f.law.vol 1 g = f.law.vol 1 h := by
  change f.price.vol 1 g = f.price.vol 1 h
  suffices f.price.hubPrice 1 g = f.price.hubPrice 1 h from by simp [Price.vol, this]
  funext J
  refine Price.score_congr f.price (sep_place ..) (sep_place ..)
    (score_place ..) (score_place ..) (Prod.map id x) (Prod.map id y)
    ?_ ?_ ?_ (fun _ => sc _) (fun _ => col _ _)
  · exact fun _ _ _ => and_congr_right' (forall_congr' fun _ => forall_congr' fun _ => rel ..)
  · rintro ⟨a,i⟩ hi
    obtain ⟨i,rfl⟩ := covg _ _ hi
    exact ⟨(a,i),rfl⟩
  · rintro ⟨a,i⟩ hi
    obtain ⟨i,rfl⟩ := covh _ _ hi
    exact ⟨(a,i),rfl⟩

omit [Price.ScoreRules] in
private lemma as_layout [Finite E] (x : QBox A E) (J : ℝ) :
    (x.plant f.z).place 1 (hub J) =
      ((Layout.atom (hub J) A).prod
        ((Layout.atom (cloud 1 0) x.C).prod (Layout.atom (cloud 1 f.z) E))).view := by
  simp [QBox.plant, Gen.place, View.map_prod, View.map_atom, Layout.view_prod, Layout.view_atom]

variable [Finite E] [Finite F] {x : QBox A E} {y : QBox A F}

private lemma hub_pass (p : (F → ℚ) →ₗ[ℚ] (E → ℚ)) (h : x ≤ y.pass p) (J : ℝ) :
    f.price.hubPrice 1 (x.plant f.z) J ≤ f.price.hubPrice 1 (y.plant f.z) J := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite F
  choose b hb hcol using QBox.column_le h
  let M := (1 : Matrix A A ℚ).kronecker ((Matrix.of b).kronecker (LinearMap.toMatrix' p))
  have hmv : mv M (y.plant f.z).tensor = (x.plant f.z).tensor := by
    funext ⟨a,c,i⟩
    have hp (d) : p (y.col d a) i = ∑ j, LinearMap.toMatrix' p i j * y.col d a j :=
      congrFun (LinearMap.toMatrix'_mulVec p _).symm _
    simp [QBox.plant, Gen.tensor, mv, M, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
      Matrix.one_apply, hcol, QBox.pass, hp, Finset.mul_sum, mul_assoc]
  have sx := score_place (x.plant f.z) J
  have sy := score_place (y.plant f.z) J
  rw [as_layout] at sx sy
  rw [Price.hubPrice, Price.hubPrice, as_layout, as_layout, ← hmv]
  refine (Price.score_mv f.price sy sx (A := M)
    ((IsLocal.atom ..).kron ((IsLocal.atom ..).kron (IsLocal.atom ..))) _).trans ?_
  apply add_le_of_nonpos_right
  refine Tariff.toll_le_of_nonarch _ not_false _ _ _ fun i j => ?_
  by_cases hm : M i j = 0
  · rw [hm, Tariff.scalar_zero, WithBot.bot_add]
    exact bot_le
  · rw [Tariff.cold_scalar hm, zero_add, zero_add, WithBot.coe_le_coe]
    exact hb _ _ (left_ne_zero_of_mul (right_ne_zero_of_mul hm))

variable [Law.VolRules] [Nonempty A]

lemma w_pass (hx : x.Full) (p : (F → ℚ) →ₗ[ℚ] (E → ℚ)) (h : x ≤ y.pass p) :
    f.w x ≤ f.w y := by
  have hy := (hx.mono h).of_pass.plant f.z
  refine le_of_tendsto_of_tendsto' (Law.vol_limit f.law 1 (hx.plant f.z))
    (Law.vol_limit f.law 1 hy) fun J => sub_le_sub_right ?_ _
  rw [← WithBot.coe_le_coe, price_real _ (hx.plant _), price_real _ hy]
  exact f.hub_pass p h J

lemma w_mono {y : QBox A E} (hx : x.Full) (h : x ≤ y) : f.w x ≤ f.w y :=
  f.w_pass hx .id h

end Sep.Fare
end OAI.NumberTheory.BSD.RADCOM
