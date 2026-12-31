module

public import OAI.NumberTheory.Langlands.Price.Distance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lit
import OAI.NumberTheory.Langlands.Price.DContinuous
import OAI.NumberTheory.Langlands.Price.Rank

/-! # From `Lit` to weak signal -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open Detect.Signal Filter Topology

variable {C : TriCat.{0}} {P : ℝ → Price C} {g : ℕ} {a : Bow C}
    {f : C → ℂ} {w s s' K K' : ℝ}

lemma Lit.mono (h : Lit P g a w f s K) (hw : 0 ≤ w) (hs : s ≤ s') (hK : K ≤ K') :
    Lit P g a w f s' K' := by
  intro j hj u hu t p X x
  apply le_trans (h j hj u hu (le_trans ?_ t) ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (pow_nonneg hw _)) ((P u).rk_nonneg _ _)
  · gcongr
  · exact ⟨fun _ hx => x.1 (by linarith), (P u).low_mono x.2 (by linarith)⟩

/-- One may establish the estimate only on rational heights at a slightly
more generous margin. -/
lemma lit_of_rat (hp : ContinuousOn P (Set.Ici 1))
    (h : ∀ j : ℕ, 0 < j → ∀ u : ℚ, 1 ≤ (u:ℝ) → K * j^g ≤ (u:ℝ) → ∀ ⦃p X⦄,
      (P u).Icc (p+s) (p+1-s) X → ‖f X‖ ≤ K * w ^ j * (P u).rk p ((a^j).β.app X))
    (hs : s < s') : Lit P g a w f s' K := by
  intro j hj u hu rate p X x
  have t : Tendsto P (𝓝[>] u) (𝓝 (P u)) :=
    (hp _ hu).tendsto.mono_left (nhdsWithin_mono _ fun i hy => hu.trans (le_of_lt (show u < i from hy)))
  have c : Continuous (fun Q : Price C => Q.rk p ((a^j).β.app X)) := by
    obtain ⟨_,_,tri⟩ := C.cone ((a^j).β.app X)
    simp only [Price.rk_cone _ _ tri]
    exact ((Price.continuous_D_price ..).add
      (Price.continuous_D_price ..)).sub (Price.continuous_D_price ..)
  apply ge_of_tendsto_of_frequently (((c.tendsto _).comp t).const_mul (K * w ^ j))
  intro n
  have z := n.and (t.eventually ((P u).eventually_close (sub_pos.mpr hs)))
  obtain ⟨b,hb,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp z
  obtain ⟨q,l,r⟩ := exists_rat_btwn (show u < b from hb)
  obtain ⟨bad,cl⟩ := sub ⟨l,r⟩
  refine bad (h j hj q (hu.trans l.le) (rate.trans l.le) ?_)
  constructor
  · rw [show p+s=p+s'-(s'-s) by ring]
    exact cl.disp.sends.ge x.1
  · rw [show p+1-s=p+1-s'+(s'-s) by ring]
    exact cl.disp.sends.low x.2

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
