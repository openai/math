module
public import OAI.NumberTheory.BSD.C03.Place.Spec
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import OAI.NumberTheory.BSD.C03.Place.Coprime
import OAI.NumberTheory.BSD.Cat.LinkCut

noncomputable section
public section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.AC

theorem dlen_grade (A : AC) {X Y : A.C.Obj} (f : X ⟶ₒ Y) (U V) :
    A.dlen (U ⊓ f.comap V) + A.dlen (f.map U ⊔ V) = A.dlen U + A.dlen V := by
  rw [sup_comm, ← V.ker_proj, ← Hom.comap_map, V.ker_proj,
    dlen_proj_comap, ← Hom.comp_map, A.dlen_map, Hom.ker_comp, V.ker_proj]
  abel

variable {A : AC} {B D : A.Bundle}

namespace Bundle.Hom

@[expose] def regret (f : B ⟶ᵦ D) (X : B.Cut) (Y : D.Cut) : ℝ :=
  D.price (Y ⊔ f.fiber.map X) + B.price (X ⊓ f.fiber.comap Y) - B.price X - D.price Y

@[expose] def regretObj (f : B ⟶ᵦ D) (X : B.Cut) (Y : D.Cut) : A.C.Obj :=
  (D.sat Y ⊔ f.obj.map (B.sat X)).interval (D.sat (Y ⊔ f.fiber.map X))

variable (f : B ⟶ᵦ D) {X : B.Cut} {Y : D.Cut}
variable (hx : B.Good X) (hy : D.Good Y)
include hx hy

private theorem regret_gen :
    D.generic (D.sat Y ⊔ f.obj.map (B.sat X)) = Y ⊔ f.fiber.map X := by
  rw [generic_sup, hy.generic_sat, f.generic_map, hx.generic_sat]

private theorem regret_le_cut :
    D.sat Y ⊔ f.obj.map (B.sat X) ≤ D.sat (Y ⊔ f.fiber.map X) := by
  rw [← regret_gen f hx hy]
  exact D.le_sat_generic _

theorem vol_regretObj : (f.regretObj X Y).vol = 0 := by
  rw [regretObj, ← regret_gen f hx hy, D.sat_generic_eq, Obj.Cut.vol_interval,
      A.gap_close_self]

theorem degree_regretObj : A.degree (f.regretObj X Y) = f.regret X Y := by
  rw [regretObj, ← D.price_sub_dlen (regret_gen f hx hy), regret,
    sub_sub, price_def B X, price_def D Y,
    ← A.dlen_grade f.obj (B.sat X) (D.sat Y), price_def B, B.sat_inf hx (hy.comap f),
    f.sat_comap hy, sup_comm (D.sat Y)]
  abel

theorem regret_nonneg : 0 ≤ f.regret X Y :=
  (A.degree_nonneg (f.vol_regretObj hx hy)).trans_eq (f.degree_regretObj hx hy)

end Bundle.Hom

namespace BarePlace

variable (v : A.BarePlace)

theorem degree_red_interval (t : ℝ) {X : A.C.Obj} {U V : X.Cut}
    (h : U ≤ V) (hs : TF V.quot) :
    A.degree ((v.red t).obj (U.interval V)) =
      A.dlen ((v.red t).cut V) - A.dlen ((v.red t).cut U) := by
  let K := V.incl.comap U
  have r : K.incl.RExact (U.cls V) := by
    refine ⟨?_, U.cls_surjective V⟩
    rw [Hom.Exact, Cut.range_incl]
    exact Cut.ext fun x => (U.cls_eq_zero V x).symm
  have s := (v.red t).map_rexact r
  have i := v.red_injective t V.short.lexact hs
  have e : A.dlen ((v.red t).cut U) = A.dlen ((v.red t).cut K) := by
    have a : V.incl.map K = U :=
      (V.incl.map_comap U).trans (by rw [Cut.range_incl, inf_eq_right.mpr h])
    conv_lhs => rw [← a, AddFun.cut_map, A.dlen_map_of_injective i]
  rw [e, AddFun.cut, A.dlen_range i, AddFun.cut, s.exact.range,
    ← A.dlen_range_add_ker ((v.red t).map (U.cls V)), add_sub_cancel_right,
    Hom.range_eq_top.mpr s.surjective, A.dlen_top]

/-- Degree loss of the relative image. -/
@[expose] def altLoss (t : ℝ) (f : B ⟶ᵦ D) (X : B.Cut) (Y : D.Cut) : ℝ :=
  A.dlen (v.sp t D (Y ⊔ f.fiber.map X)) -
  A.dlen (v.sp t D Y ⊔ ((v.red t).map f.obj).map (v.sp t B X))

section

variable (f : B ⟶ᵦ D) {X : B.Cut} {Y : D.Cut}
variable (hx : B.Good X) (hy : D.Good Y)
include hx hy

theorem altLoss_eq (t : ℝ) :
    v.altLoss t f X Y = A.degree ((v.red t).obj (f.regretObj X Y)) := by
  rw [Bundle.Hom.regretObj, v.degree_red_interval t (Bundle.Hom.regret_le_cut f hx hy)
    (D.free_quot_sat _), AddFun.cut_sup, AddFun.cut_map]
  rfl

theorem altLoss_nonneg (t : ℝ) : 0 ≤ v.altLoss t f X Y := by
  rw [v.altLoss_eq f hx hy]
  exact A.degree_nonneg (v.vol_red ..)

theorem altLoss_mono : Monotone (fun t => v.altLoss t f X Y) := by
  intro s t h
  dsimp only
  rw [v.altLoss_eq f hx hy, v.altLoss_eq f hx hy]
  exact A.degree_le_of_surjective (v.shorter_surjective h _) (by rw [vol_red, vol_red])

theorem altLoss_le (t : ℝ) : v.altLoss t f X Y ≤ f.regret X Y := by
  rw [v.altLoss_eq f hx hy, ← f.degree_regretObj hx hy]
  exact A.degree_le_of_surjective (v.proj_surjective t _)
    (by rw [vol_red, f.vol_regretObj hx hy])

/-- Dually, the loss is the degree of the enlargement of the relative kernel. -/
theorem altLoss_ker (t : ℝ) :
    v.altLoss t f X Y =
      A.dlen (v.sp t B X ⊓ ((v.red t).map f.obj).comap (v.sp t D Y)) -
      A.dlen (v.sp t B (X ⊓ f.fiber.comap Y)) := by
  rw [altLoss, sub_eq_sub_iff_add_eq_add, add_comm (A.dlen _) (A.dlen (v.sp t B _)),
    sup_comm (v.sp t D Y), A.dlen_grade, v.dlen_sp t hx, v.dlen_sp t hy,
    v.dlen_sp t (hy.sup (hx.map f)), v.dlen_sp t (hx.inf (hy.comap f)),
    ← mul_add, ← mul_add, sup_comm Y, f.fiber.len_grade]

/-- Loss as generic gap minus local gap (degree units). -/
theorem altLoss_gap (t : ℝ) :
    v.altLoss t f X Y =
      v.n * max t 0 * gap (f.fiber.map X) Y -
      (A.dlen (((v.red t).map f.obj).map (v.sp t B X) ⊔ v.sp t D Y)
        - A.dlen (v.sp t D Y)) := by
  rw [altLoss, v.dlen_sp t (hy.sup (hx.map f)), v.dlen_sp t hy, gap_eq_sup,
    mul_sub, sub_sub_sub_cancel_right, sup_comm Y, sup_comm (v.sp t D Y)]

end

section

variable {ι : Type*} (v : ι → A.BarePlace) (t : ι → ℝ)
  (f : B ⟶ᵦ D) {X : B.Cut} {Y : D.Cut} (hx : B.Good X) (hy : D.Good Y)
include hx hy

theorem sum_altLoss_le (S : Finset ι)
    (hc : (S : Set ι).Pairwise fun i j => (v i).coprime (v j)) :
    ∑ i ∈ S, (v i).altLoss (t i) f X Y ≤ f.regret X Y := by
  simp_rw [altLoss_eq _ f hx hy, ← f.degree_regretObj hx hy]
  exact sum_degree_red_le v t S hc (f.vol_regretObj hx hy)

variable (hc : Pairwise fun i j => (v i).coprime (v j))
include hc

theorem summable_altLoss : Summable fun i => (v i).altLoss (t i) f X Y :=
  summable_of_sum_le (fun i => (v i).altLoss_nonneg f hx hy _)
    (fun S => sum_altLoss_le v t f hx hy S (fun {_} _ {_} _ h => hc h))

theorem tsum_altLoss_le : ∑' i, (v i).altLoss (t i) f X Y ≤ f.regret X Y :=
  (summable_altLoss v t f hx hy hc).tsum_le_of_sum_le
    (fun S => sum_altLoss_le v t f hx hy S (fun {_} _ {_} _ h => hc h))

end

/-! ## Special cases -/

theorem altLoss_top_bot (t : ℝ) (f : B ⟶ᵦ D) :
    v.altLoss t f ⊤ ⊥ =
      A.dlen (v.sp t D f.fiber.range) - A.dlen ((v.red t).map f.obj).range := by
  simp [altLoss]

theorem altLoss_top_bot_ker (t : ℝ) (f : B ⟶ᵦ D) :
    v.altLoss t f ⊤ ⊥ =
      A.dlen ((v.red t).map f.obj).ker - A.dlen (v.sp t B f.fiber.ker) := by
  rw [v.altLoss_ker f B.good_top D.good_bot]
  simp

theorem altLoss_id (t : ℝ) {X Y : B.Cut} (hx : B.Good X) (hy : B.Good Y) :
    v.altLoss t B.id X Y = A.dlen (v.sp t B X ⊓ v.sp t B Y) -
      A.dlen (v.sp t B (X ⊓ Y)) := by
  rw [v.altLoss_ker B.id hx hy]
  simp

end BarePlace

namespace Bundle.Hom

theorem regret_top_bot (f : B ⟶ᵦ D) :
    f.regret ⊤ ⊥ = B.price f.fiber.ker + D.price f.fiber.range - B.mass := by
  simp [regret, add_comm]

theorem regret_id (B : A.Bundle) (X Y : B.Cut) :
    B.id.regret X Y =
      B.price (X ⊔ Y) + B.price (X ⊓ Y) - B.price X - B.price Y := by
  simp [regret, sup_comm]

end Bundle.Hom
end OAI.NumberTheory.BSD.AC
