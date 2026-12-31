module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Path
public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Hyp

/-! # Passing the routed path to the limit -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND


open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor
open scoped RealInnerProductSpace

namespace Drum

variable {S F I D C A : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [Field F] [Fintype I] [Fintype D] [Fintype C] [Fintype A] [Nonempty A]
    {a : S} {g : Price S F}

def layer (a : S) (l : ℝ) (y : I → S) (i : I) : S := l • a + y i

variable (geo : Geo a g) [DecidableEq I] {y : I → S} (hy : ∀ i, ⟪a,y i⟫ = 0)

omit [DecidableEq I] [Fintype A] [Nonempty A] in
include hy in
private lemma route_lim (A : Type) [Finite A] (ha : ‖a‖ = 1) (l : ℝ) :
    Tendsto (fun J : ℝ ↦
      (∑ i, dist ((runway a).far J) (layer a l y i)) * lg A -
        (J-l) * lg (I → A)) atTop (𝓝 0) := by
  have one (i : I) : Tendsto (fun J ↦ dist ((runway a).far J) (layer a l y i) - (J-l))
      atTop (𝓝 0) := by
    have h := hyp_lim ha (x := - y i) (by simp [hy])
    refine (h.comp (tendsto_atTop_add_const_right _ (-l) tendsto_id)).congr fun J ↦ ?_
    simp [dist_eq_norm, layer, runway, sub_eq_add_neg, add_smul]
    abel_nf
  simpa [Finset.sum_sub_distrib, lg_fun, mul_assoc, mul_left_comm, sub_mul]
    using (tendsto_finsetSum Finset.univ (fun i _ ↦ one i)).mul_const (lg A)

variable [VolXAPI] [ScoreAPI]

include geo

omit [Nonempty A] [ScoreAPI] in
private lemma path_row (X : Tri F (I → A) D C) (hs : X.Sound)
    (d : Format S D) (J : ℝ) :
    path g 0 (slots A (fun _ : I ↦ (runway a).far J)) d X =
      ↑((runway a).net g d X J + J * lg (I → A)) := by
  rw [slots_const, path, ← center a, ← Runway.fmt, geo.vol.score _ hs]
  simp [Runway.net, lg, Nat.card_eq_fintype_card]

include hy

lemma route (l : ℝ)
    (X : Tri F (I → A) D C) (hs : X.Sound) (d : Format S D)
    {b : ℝ} (h : path g 0 (slots A (layer a l y)) d X ≤ ↑(l * lg (I → A) + b)) :
    (start a g).val d X ≤ b := by
  rw [← zero_add b]
  refine le_of_tendsto_of_tendsto' (geo.vol.tendsto _ hs)
    ((route_lim hy A geo.unit l).add_const b) (fun J ↦ ?_)
  have k := (path_swap geo.score 0 (slots A (fun _ : I ↦ (runway a).far J)) _ d X).trans
    (add_le_add_right h _)
  rw [path_row geo X hs, conn_slots geo.law, ← WithBot.coe_add, WithBot.coe_le_coe] at k
  linarith


lemma page_zero {d : Format S D}
    (e : D × C ≃ (I → A)) (fit : FitTape (d.prod (.single 0)) (slots A y) e) :
    (start a g).val d (cable F e) = 0 := by
  refine tendsto_nhds_unique (geo.vol.tendsto _ (sound_cable _))
    ((route_lim hy A geo.unit 0).congr (fun J ↦ ?_))
  have k := path_row geo (cable F e) (sound_cable _) d J
  rw [path_cable geo.score _ _ _ _ _ fit, conn_slots geo.law, WithBot.coe_eq_coe] at k
  rw [show layer a 0 y = y by ext; simp [layer], k]
  ring

lemma idle_zero :
    (start a g).val (slots A y) (cable F (Equiv.prodPUnit _)) = 0 := by
  refine page_zero geo hy _ ?_
  intro s i j
  simp

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
