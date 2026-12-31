module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.ShiftBid
public import OAI.NumberTheory.Langlands.Probe.Reach
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.Probe.Slippage

/-!
# Probe dashes and margin via motion

Financial gadgets for clearance of probed leg portfolios.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open Probe LatticeModifications

set_option backward.isDefEq.lazyProjDelta false

section

variable {C : TriCat.{0}} {P Q : Price C} {d : ℝ}

private lemma cushion {k e : ℝ}
    (h : ∀ X, Q.mass X ≤ k * P.mass X)
    (e₀ : k+1 ≤ e) :
    (∀ X, Q.mass X ≤ Real.exp e * P.mass X) ∧ P.Error Q.Z (Real.exp e - 1) := by
  have := Real.add_one_le_exp e
  constructor
  · intro X
    exact (h X).trans (mul_le_mul_of_nonneg_right (by linarith) (P.mass_nonneg _))
  · intro X
    refine (norm_sub_le ..).trans ?_
    apply (add_le_add (Q.norm_Z_le_mass X) (P.norm_Z_le_mass X)).trans
    have : k ≤ Real.exp e - 2 := by linarith
    linarith [(h X).trans (mul_le_mul_of_nonneg_right this (P.mass_nonneg X))]

lemma ample (h : Reached P Q (𝟭 _) d d) (h' : Reached Q P (𝟭 _) d d) :
    ∃ e, P.Close Q e := by
  obtain ⟨k,hk⟩ := h.mass
  obtain ⟨l,hl⟩ := h'.mass
  let e := max (max d 0) (max (k+1) (l+1))
  obtain ⟨m,c⟩ := cushion (Q := Q) hk (e := e) (le_max_of_le_right (le_max_left ..))
  obtain ⟨m',c'⟩ := cushion (Q := P) hl (e := e) (le_max_of_le_right (le_max_right ..))
  refine ⟨e,by unfold e; positivity,?_,m,c,m',c'⟩
  have v : P.Disp Q d := ⟨fun _ _ t => h.high t, fun _ _ t => h.low t⟩
  exact v.mono (le_max_of_le_left (le_max_left ..))

end

variable {σ : Type} [Fintype σ]
variable {A B : DGCat.{0}} [Stable A] [Stable B]
    {P P' : Price A.triCat} {Q : Price B.triCat}
variable (d : σ → ℕ)

section

variable [PricingAPI] [ComparisonAPI]

lemma Dash.altitude {F : Enh A B} {a b : ℝ}
    (p : P.Complete) (q : Q.Complete) {z} (pos : z ∈ upper)
    (h : Dash P Q F a b) :
    Dash (price d ⟨_,p⟩ z) (price d ⟨_,q⟩ z) (F.post (shape ℚ d)) a b := by
  let f := F.post (shape ℚ d)
  have s : Probe.Square (tests ℚ d A) (tests ℚ d B) f.h F.h :=
    fun _ _ => ⟨Iso.refl _⟩
  have relay : Relay _ _ _ _ _ a b := s.relay (by
    intro t X g r rt
    have := h.high (g (show r+a < t by linarith))
    simpa using this) h.low h.bounded.mass
  have c := ComparisonAPI.reach f (model d ⟨_,p⟩).toView (model d ⟨_,q⟩) relay pos
  exact ⟨fun _ _ x => c.high x,fun _ _ x => c.low x,c.mapBounded⟩

lemma ample_probe [Price.Brody] {z w} (pos : z ∈ upper) (pos' : w ∈ upper)
    (p : P.Complete) (p' : P'.Complete)
    (near : ∃ e, P.Close P' e) :
    ∃ e, (price d ⟨_,p⟩ z).Close (price d ⟨_,p'⟩ w) e := by
  obtain ⟨e,h⟩ := near
  have m := model d ⟨_,p⟩
  have m' := model d ⟨_,p'⟩
  obtain ⟨_,c⟩ := ample
    ((Relay.close h _).reach_id m.toView m' pos)
    ((Relay.close h.symm _).reach_id m'.toView m pos)
  exact ⟨_, c.trans (m'.toView.close pos pos')⟩

end

open Lab

lemma probe_slip [Price.Brody] [PricingAPI] (p : P.Complete)
    (c : ℝ) (cpos : 0 < c) :
    ∃ e : ℝ, 0 < e ∧ ∀ q : σ → ℂ, (∀ i, c ≤ (q i).im) →
      ∀ y : σ → ℝ, ‖y‖ < e →
      (price d ⟨_,p⟩ q).Disp (price d ⟨_,p⟩ (q + rc y)) (1/2) := by
  let f (y : σ → ℝ) := ∑ i, |Price.brody (dim d)| * |y i| / c
  have : ContinuousAt f 0 := by apply Continuous.continuousAt; unfold f; have := cpos.ne'; fun_prop
  obtain ⟨e,ep,h⟩ := Metric.continuousAt_iff.mp this (1/2) (by norm_num)
  refine ⟨e,ep,?_⟩
  intro q g y s
  have im (i : σ) : ((q + rc y) i).im = (q i).im := by
    change (q i + Complex.ofReal (y i)).im = _
    simp
  have u : q ∈ upper := fun i => cpos.trans_le (g i)
  have v : q + rc y ∈ upper := fun i => (im i).symm ▸ u i
  refine ((model d ⟨_,p⟩).toView.close u v).disp.mono ?_
  refine le_trans (b := f y) ?_ ?_
  · apply Finset.sum_le_sum
    intro i _
    rw [im,min_self]
    change _ * ‖(q i + Complex.ofReal (y i)) - q i‖ / _ ≤ _
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)) cpos (g i)
  · have z : f 0 = 0 := by simp [f]
    have := h (show dist y 0 < e by simpa using s)
    rw [z,dist_zero_right,Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this.le
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
