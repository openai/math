module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.SoftPath
public import OAI.ArithmeticGeometry.Langlands.LAND.CertificateAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Free
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Sound
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-! # Ticket path inequalities -/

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

def roll (A : Type) (σ : Equiv.Perm I) : Equiv.Perm (I → A) :=
  Equiv.arrowCongr σ (.refl _)

omit [NormedAddCommGroup S] [Fintype A] [Nonempty A] [InnerProductSpace ℝ S] in
lemma roll_fit (σ : Equiv.Perm I) (y : I → S) :
    FitTape (slots A y) (slots A (y ∘ σ.symm)) (roll A σ) := by
  intro z i j
  simp only [slots_at, Function.comp_apply]
  symm; rw [← σ.symm.forall_congr_right]
  rfl

variable (geo : Geo a g) {y : I → S} (hy : ∀ i, ⟪a,y i⟫ = 0)

include geo

variable [ScoreAPI]

lemma path_bare {l : ℝ} (hl : 0 ≤ l)
    {d : Format S D} (e : D × C ≃ (I → A))
    (fit : FitTape (d.prod (.single 0)) (slots A y) e) :
    path g 0 (slots A (layer a l y)) d (cable F e) = ↑(l * lg (I → A)) := by
  rw [path_cable geo.score _ _ _ _ _ fit, conn_slots geo.law, lg_fun]
  simp [layer, norm_smul, abs_of_nonneg hl, geo.unit,mul_assoc,mul_left_comm]

include hy

lemma path_roll {l : ℝ} (hl : 0 < l)
    {d : Format S D} (e : D × C ≃ (I → A))
    (fit : FitTape (d.prod (.single 0)) (slots A y) e)
    (σ : Equiv.Perm I) :
    path g 0 (slots A (layer a l y)) d ((cable F e).move (roll A σ)) ≤
      ↑(l * lg (I → A) + travel y σ ^ 2 / l * lg A) := by
  rw [move_cable, path_cable geo.score _ _ _ _ _ (fit.trans (roll_fit σ y)),
    conn_slots geo.law, lg_fun, WithBot.coe_le_coe, ← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (lg_nonneg _)
  rw [← Equiv.sum_comp σ, travel, finsum_eq_sum_of_fintype, Real.sq_sqrt (by positivity),
    Finset.sum_div]
  calc
    _ ≤ ∑ i, (l + ‖y i - y (σ i)‖^2 / l) := by
      refine Finset.sum_le_sum (fun i _ ↦ ?_)
      rw [Function.comp_apply, σ.symm_apply_apply, layer, dist_eq_norm, add_sub_assoc,
        norm_sub_rev (y i)]
      exact hyp geo.unit (by simp [inner_sub_right,hy]) hl
    _ = _ := by simp [Finset.sum_add_distrib, mul_comm]

variable [DecidableEq I] [VolXAPI]

omit geo hy [DecidableEq I] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [VolXAPI] [ScoreAPI] in
lemma slots_support (A : Type) (y : I → S) : ↑(slots A y).support ⊆ Set.range y := by
  intro z hz
  contrapose! hz
  intro h
  obtain ⟨i,j,h⟩ := Format.mem_support.mp h
  exact h ((slots_at ..).mpr (fun k hk ↦ (hz ⟨k,hk.symm⟩).elim))

lemma route_ticket (A : Type) [Fintype A] [Nonempty A] (σ : Equiv.Perm I) (t : ℝ) :
    0 ≤ cost a g (slots A y) (roll A σ) t ∧
    ∀ l : ℝ, 0 < l → 2*radius y ≤ l →
      cost a g (slots A y) (roll A σ) t ≤
        2*l * Real.exp ((travel y σ ^ 2 / l * lg A - t) / (2*l)) := by
  let e := Equiv.prodPUnit (I → A)
  have fit : FitTape ((slots A y).prod (.single 0)) (slots A y) e := by
    intro z i j; simp [e]
  rw [cost,start, ← ticket_cable geo.score e _ _ (by rw [center]; exact fit)]
  let X := cable F e
  let M := (X.move (roll A σ)).shift (-t)
  have hs : X.Sound := sound_cable _
  constructor
  · have hz : (start a g).val (slots A y) X = 0 := idle_zero geo hy
    obtain ⟨N,hN,hc⟩ := Tri.Free.left X M
    have k := geo.raw.col_le (slots A y) (hs.cat M) hs N hN 0 (by
      intro i j
      by_cases h : N i j = 0
      · simp [h]
      · simpa [Tariff.charge_trivial h] using hc i j h)
    rw [hz,add_zero] at k
    exact k
  · intro l hl hr
    have plate := layer_plate geo (slots_support A y) l hl.le (2*l) (by linarith) A
    apply route geo hy l _ (hs.cat M)
    refine (path_cat geo.score plate (by positivity) X M
        (path_bare geo hl.le e fit).le
        (path_shift geo.score _ (path_roll geo hy hl e fit σ) (-t))).trans ?_
    apply WithBot.coe_le_coe.mpr
    exact le_of_eq (by ring_nf)

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
