module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.PathTicket
public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Ports
public import OAI.ArithmeticGeometry.Langlands.LAND.Batch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Sound

/-! # Routing the extra branches -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor
open scoped RealInnerProductSpace

namespace Drum

open NumberTheory.Langlands

variable {S F I : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [Field F] [Fintype I]

def Thin (H δ : ℝ) : Prop :=
  ∀ t ∈ Set.Ioc (0:ℝ) 1, 2*Real.exp ((4 - H/2 - 1/t)/2) ≤ toll δ ^ 2 * t^4

structure Range (y : I → S) (n : ℕ) (s H δ M : ℝ) : Prop where
  thin : Thin H δ
  scale : 0 < s
  hp : 0 < H
  dp : 0 < δ
  cap : 0 ≤ M
  reserve : radius y ≤ s / √M
  gate : 2*radius y ≤ s*(δ/2)
  plate : s + 2*radius y ≤ 2*s
  base : 2*radius y * lg (Letter n) ≤ s*(M-H/2)
  orbit (σ : Equiv.Perm I) : travel y σ ^ 2 / s * lg (Letter n) ≤
    s * (H/2 - 2*lg (Equiv.Perm I))

variable (P : I → Prop) [DecidablePred P] {y : I → S}

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] in
lemma wires_support (A : Type) : ↑(wires P A y).support ⊆ Set.range y :=
  (slots_support ..).trans (by rintro _ ⟨i,rfl⟩; exact ⟨i.val,rfl⟩)

variable [ScoreAPI] {a : S} {g : Price S F} (geo : Geo a g)
include geo


omit [ScoreAPI] [InnerProductSpace ℝ S] in
private lemma conn_center (A : Type) [Finite A] [Nonempty A] (y : I → S) :
    conn g (slots A y) (.single 0) = ↑(radius y * lg A) := by
  rw [← slots_const,conn_slots geo.law]
  simp [radius]

private lemma path_base_cost (A : Type) [Finite A] [Nonempty A] {s : ℝ} (hs : 0 < s) :
    path g 0 (slots A (layer a s y)) (wires P A y) (Tri.base F ..) ≤
      ↑(s * lg (I → A) + 2*radius y * lg A) := by
  rw [path_base geo.law.toLaw,wires,conn_center geo,conn_center geo,← WithBot.coe_add]
  have hl : radius (layer a s y) ≤ s*Fintype.card I + radius y := by
    refine (Finset.sum_le_sum (fun _ _ ↦ norm_add_le ..)).trans ?_
    rw [Finset.sum_add_distrib,norm_smul,geo.unit,Real.norm_of_nonneg hs.le,mul_one,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
    exact le_rfl
  have hb : (∑ i : {i // P i}, ‖y i‖) ≤ radius y := by
    unfold radius
    rw [← Fintype.sum_subtype_add_sum_subtype P]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _))
  rw [WithBot.coe_le_coe,lg_fun,← add_mul]
  exact (mul_le_mul_of_nonneg_right (add_le_add hl hb) (lg_nonneg _)).trans_eq (by ring)

variable [DecidableEq I] {n : ℕ} {s H δ M : ℝ}
    (hy : ∀ i, ⟪a,y i⟫ = 0) (hp : ∀ i, ¬P i → y i = 0)
    (r : Range y n s H δ M)
include hy hp r

local notation "A" => Letter n
local notation "X" => cable F (join (Letter n) P)
local notation "d" => wires P (Letter n) y
local notation "L" => s * lg (I → Letter n)

private lemma path_extra :
    path g 0 (slots A (layer a s y)) d ((X).extra (shuffle n) (s*H) (s*M)) ≤
      ↑(L - s*(H/2) + 2*s) := by
  have hs : 0 < 2*s := mul_pos zero_lt_two r.scale
  have pl := layer_plate geo (wires_support P (y := y) A) s r.scale.le _ r.plate A
  refine (path_cat geo.score pl hs _ _ (a := L - s*(H/2)) (a' := L - s*(H/2))
    ?_ ?_).trans_eq (by rw [sub_self,zero_div,Real.exp_zero,mul_one])
  · refine (path_shift geo.score _ (path_base_cost P geo _ r.scale) _).trans
      (WithBot.coe_le_coe.mpr ?_)
    linarith [r.base]
  · refine (path_shift geo.score _ (path_orbit geo.score pl hs.le _ _
      (a := L + s*(H/2 - 2*lg (Equiv.Perm I))) (fun σ ↦
        (path_roll geo hy r.scale _ (join_fit P _ _ _ hp) σ).trans
          (WithBot.coe_le_coe.mpr (add_le_add_right (r.orbit σ) _)))) _).trans_eq ?_
    congr 1
    ring

variable [VolXAPI]

lemma fit :
    Coupon.Fits (start a g) d X (shuffle n) M s H (toll δ) where
  scale := r.scale
  strike := r.hp.le
  closed i j := .inr ⟨j.trans i,rfl⟩
  sound := sound_cable _
  nonpos _ := le_rfl
  zero := page_zero geo hy _ (join_fit P _ _ _ hp)
  ray t ht := by
    have hs := r.scale
    have pl := layer_plate geo (wires_support P (y := y) A) s hs.le _ r.plate A
    refine route geo hy s _ ((sound_cable _).cat _) _ ?_
    refine (path_cat geo.score pl (by positivity) _ _
      (path_bare geo hs.le _ (join_fit P _ _ _ hp)).le
      (path_shift geo.score _ (path_extra P geo hy hp r) _)).trans
      (WithBot.coe_le_coe.mpr (add_le_add_right ?_ _))
    rw [show (L - s * (H / 2) + 2*s + -(s * (1/t-2)) - L)/(2*s) =
      (4-H/2-1/t)/2 by field_simp; ring, mul_comm 2 s, mul_assoc]
    exact mul_le_mul_of_nonneg_left (r.thin t ht) hs.le

lemma gate [CharZero F] (Q : I → Prop) [DecidablePred Q] (w : S)
    (hq : ∀ i, ¬Q i → y i = w)
    {m : MatIso (Word n I) (Word n I)} (hm : Local (fun i ↦ ¬Q i) m) :
    (start a g).val d ((X).cat ((X).gate m)) ≤ s*(δ/2) := by
  have pl := layer_plate geo (wires_support P (y := y) A) 0 le_rfl _ (by simpa using r.gate) A
  have hb : 0 < s*(δ/2) := mul_pos r.scale (half_pos r.dp)
  have h := path_bare geo (l := 0) le_rfl _ (join_fit P A _ _ hp)
  refine route geo hy 0 _ ((sound_cable _).cat _) _
    ((path_cat geo.score pl hb _ _ h.le
      ((path_gate Q geo.score _ hm _ _ _ w (by simpa [layer] using hq)).trans h.le)).trans ?_)
  rw [sub_self,zero_div,Real.exp_zero,mul_one]

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
