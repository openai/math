module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewrite -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack

-- internal

/-!
# Carrier calculus: recovery of components

`View.Env.recover` below transfers improved bounds on the realization
into improved bounds on the arrays. Translate into the cone of the view;
approximate by frozen waves; show (`packet_main`) that somewhere nearby
the packet amplitude must be at least as large as that of the target wave.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View

noncomputable section
open scoped Price

set_option autoImplicit false

open scoped Accelerate FastAdditive

-- begin internal

section
namespace Recovery
open scoped BdRewrite Dominance Est EvRW

open Carrier (cis cis_add norm_cis cis_zero)
open Real

variable {K : Scale} {α E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem flip_exists (T : ℝ) (hT : 0 < T) (ξ : X 4) (h : T ≤ ‖ξ‖) :
    ∃ t : X 4, ‖t‖ ≤ π / T ∧ cis (ξ ⬝ᵥ t) = -1 := by
  have hl := norm_le_len ξ
  have hp : 0 < len ξ := by price
  refine ⟨(π / len ξ ^ 2) • ξ, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    price +logs [Real.pi_pos]
  · rw [dotProduct_smul, ← len_sq_dot, smul_eq_mul, div_mul_cancel₀ _ (by positivity)]
    rw [cis, _root_.mul_comm, Complex.exp_pi_mul_I]

def packet (ξ : α → X 4) (s : Finset α) (u : α → E) (v : X 4) : E :=
  ∑ j ∈ s, cis (ξ j ⬝ᵥ v) • u j

/-- The key elementary recovery argument for constant-amplitude waves:
if the frequencies are separated from zero, somewhere nearby the norm
is at least that of the constant term. Kill one wave at a time by
adding a translate; at one of the two points the norm is at least that
of the average. -/
theorem nearby (T : ℝ) (hT : 0 < T) (ξ : α → X 4) (v : X 4) (s : Finset α)
    (h : ∀ j ∈ s, T ≤ ‖ξ j‖) (u : α → E) (a : E) :
    ∃ w : X 4, ‖w - v‖ ≤ s.card * (π / T) ∧ ‖a‖ ≤ ‖a + packet ξ s u w‖ := by
  classical
  induction s using Finset.induction_on generalizing u a with
  | empty => exact ⟨v, by simp, by simp [packet]⟩
  | @insert p s hp ih =>
    obtain ⟨t, ht, hn⟩ := flip_exists T hT _ (h p (Finset.mem_insert_self ..))
    let u' := fun j => u j + cis (ξ j ⬝ᵥ t) • u j
    obtain ⟨w, hw, hb⟩ := ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)) u' (a+a)
    have he : packet ξ (insert p s) u w + packet ξ (insert p s) u (w+t) =
        packet ξ s u' w := by
      calc
        _ = packet ξ (insert p s) u' w := by
          simp only [packet, u', smul_add, smul_smul, dotProduct_add, cis_add,
            Finset.sum_add_distrib]
        _ = _ := by
          simp only [packet, Finset.sum_insert hp, u', hn, neg_smul, one_smul,
            add_neg_cancel, smul_zero, zero_add]
    rw [← he, add_add_add_comm] at hb
    have hle := le_trans hb (norm_add_le ..)
    have ha : ‖a+a‖ = 2 * ‖a‖ := by rw [← two_smul ℝ, norm_smul]; simp
    rw [Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    by_cases h₁ : ‖a‖ ≤ ‖a + packet ξ (insert p s) u w‖
    · exact ⟨w, hw.trans (le_add_of_nonneg_right (by positivity)), h₁⟩
    · refine ⟨w+t, ?_, ?_⟩
      · rw [add_sub_right_comm]
        exact (norm_add_le ..).trans (add_le_add hw ht)
      · price only [ha, h₁, hle]

theorem packet_main (T : ℝ) (hT : 0 < T) (ξ : α → X 4) (v : X 4)
    (s : Finset α) (u : α → E) (q : α) (hq : q ∈ s)
    (h : ∀ j ∈ s, j ≠ q → T ≤ ‖ξ j - ξ q‖) :
    ∃ w : X 4, ‖w - v‖ ≤ s.card * (π / T) ∧ ‖u q‖ ≤ ‖packet ξ s u w‖ := by
  classical
  obtain ⟨w, hw, hb⟩ := nearby T hT (fun j => ξ j - ξ q) v (s.erase q)
    (fun j hj => h j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1) u (u q)
  refine ⟨w, hw.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Finset.card_erase_le) (by positivity)), ?_⟩
  apply le_trans hb
  have he : u q + packet (fun j => ξ j - ξ q) (s.erase q) u w =
      cis ((-ξ q) ⬝ᵥ w) • packet ξ s u w := by
    rw [packet, packet, Finset.smul_sum, ← Finset.add_sum_erase s _ hq]
    simp only [smul_smul, ← cis_add, ← add_dotProduct, neg_add_cancel,
      zero_dotProduct, cis_zero, one_smul, neg_add_eq_sub]
  rw [he, norm_smul, norm_cis, one_mul]

/-! ## Translating within the domain -/

variable {d : View K (X 4)} {c : ℋ (Carrier α)}
variable {δ f a b r : ℝ} {x y : ℋ (X 4)}

/-- Short segment within the domain (up to eventual equality), with
weight controlled along it. -/
structure Short (d : View K (X 4)) (r : ℝ) (x y : ℋ (X 4)) : Prop where
  dist : K.Bd (-r) (y - x)
  visit {z : ℋ (X 4)} (_ : Ev (z ∈ segment ℝ x y)) :
    ∃ z' : ℋ (X 4), Ev (z = z') ∧ d.has z' ∧ K.g.Dom (d.w z') (d.w x)

/-- Can find a central displacement v (into the cone) such that all
still finer perturbations give short segments too. -/
theorem short (hr : d.Reg f) (hx : d.has x) (hr' : max f 0 < r)
    (s : ℝ) (hs : r < s) :
    ∃ v : ℋ (X 4), ∀ w : ℋ (X 4), K.Bd (-s) (w - v) → Short d r x (x + w) := by
  obtain ⟨v, ρ, hv, hρ, hρ', h⟩ := hr x hx
  refine ⟨K.val ^ (-r) • v, fun w hw => ?_⟩
  have dw : K.Bd (-r) ((x + w) - x) := by
    simp only [add_sub_cancel_left]
    dominance only [hv, hw, hs]
  refine ⟨dw, fun {z} hz => ?_⟩
  let u : ℋ (X 4) := K.val ^ r • w
  have eu : K.Bd (r + -s) (u - v) := by
    refine ((by est : K.Bd r (K.val ^ r)).smul hw).congr ?_
    evt []
    rw [smul_sub, smul_smul, ← Real.rpow_add K.pos, add_neg_cancel,
      Real.rpow_zero, one_smul]
  have hd : Ev (dist u v ≤ ρ) := by
    simp only [dist_eq_norm]
    dominance only [eu, hρ, hρ', hs]
  simp only [segment_eq_image', add_sub_cancel_left, Set.mem_image, Set.mem_Icc] at hz
  obtain ⟨t, ht⟩ := Ev.exists_iff.mp hz
  have hp : K.Bd (-r) (t * K.val ^ (-r)) := by
    dominance only [ht.mono (fun h => h.1.1), ht.mono (fun h => h.1.2)]
  refine ⟨_, ?_, h u hd r hr' _ hp (by evt [ht]; price [K.pos, ht.1.1])⟩
  evt [ht]
  dsimp only [u]
  rw [smul_smul, mul_assoc, ← Real.rpow_add K.pos, neg_add_cancel, Real.rpow_zero, mul_one, ht.2]

theorem Short.change {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℋ (X 4 → F)} (h : Short d r x y) (hu : d.Band 0 f a u) :
    K.g.Dom (u y - u x) (d.w x * K.val ^ (a + max f 0 - r)) := by
  refine (Gauge.dom_segment (s := d.w x * K.val ^ (a + max f 0)) ?_).trans
    (by dominance only [h.dist])
  intro z hz
  obtain ⟨z', he, hin, hw⟩ := h.visit hz
  evrw [he]
  exact ⟨(hu.uc z' hin).diff le_top, fun i => ((hu.pd i).bd z' hin).trans
    (by dominance only [hw])⟩

/-! ## Freezing at x -/

theorem cis_lip (a b : ℝ) : ‖cis a - cis b‖ ≤ ‖a-b‖ := by
  conv_lhs => rw [← sub_add_cancel a b]
  rw [cis_add, ← sub_one_mul, norm_mul, norm_cis, mul_one]
  exact norm_exp_I_mul_ofReal_sub_one_le

theorem Short.wave (h : Short d r x y) (hc : d.CarrierOK c δ)
    {p : ℋ α} (hp : Ev (p ∈ c.charges)) :
    K.Bd (1.011 - 2*r) (c.wave p y - cis (c.grad p x ⬝ᵥ (y-x)) * c.wave p x) := by
  have eq [Cur] (z v : X 4) : fderiv ℝ (c.phase p) z v = c.grad p z ⬝ᵥ v := by
    rw [fderiv_eq_sum, dotProduct_comm]
    rfl
  have bd : K.Bd (1.011 - 2*r) (c.phase p y - c.phase p x - fderiv ℝ (c.phase p) x (y-x)) := by
    refine .of_dom (Gauge.remainder_segment fun z hz => ⟨?_, ?_⟩)
    · obtain ⟨z', he, hin, -⟩ := h.visit hz
      evrw [he]
      exact (hc.phase p hp z' hin).diff le_top
    · have hg : K.Bd (1.01 + 0.001 + -r) (c.grad p z - c.grad p x) := by
        refine (h.dist.segment_left hz).wander_segment fun w hw => ?_
        obtain ⟨w', he, hin, -⟩ := h.visit (z := w) (by
          evt [hw, hz]
          exact (convex_segment (𝕜 := ℝ) x y).segment_subset
            (left_mem_segment (𝕜 := ℝ) x y) hz hw)
        evrw [he]
        exact ((hc.grad_global p hp).bare_sym (by price) w' hin).drift
      simp only [sub_apply, eq, ← sub_dotProduct]
      exact ((hg.dot h.dist).mono (by price)).dom
  refine bd.mono_left (Ev.all ?_)
  intro
  rw [Carrier.wave, Carrier.wave, ← cis_add, add_comm, eq, sub_sub]
  exact cis_lip _ _

variable {u : ℋ (α → X 4 → E)}

/-- Upon the short displacement, the realization is given by the
frozen packet at x, through an error with improved size — gaining
from both envelope variation and phase linearization. We can restrict
the packet to any internal set containing all charges allowed at x. -/
theorem freeze (hc : d.CarrierOK c δ) (hu : d.Env c f a u)
    (hx : d.has x) {w : ℋ (X 4)} (hy : Short d r x (x+w))
    (P : ℋ (α → Prop)) [∀ [Cur], DecidablePred P]
    (hP : ∀ p : ℋ α, K.Allowed c p x → Ev (P p))
    {e : ℝ} (ha : a + max f 0 - r ≤ e) (hb : a + (1.011 - 2*r) ≤ e) :
    K.g.Dom (c.realize u (x+w) -
      packet (fun p => c.grad p x) (c.charges.filter P) (fun p => c.wave p x • u p x) w)
      (d.w x * K.val ^ e) := by
  simp only [packet, Carrier.realize, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine (Gauge.Dom.hsum_card (w := d.w x * K.val ^ e) ?_).trans
    (by dominance only [hc.count])
  intro p hp
  simp only [smul_smul]
  have hw : K.Bd 0 (c.wave p (x+w)) := .of_norm (by simpa using K.const_bd (1 : ℝ))
  -- Freeze the envelope. Then the wave if this term occurs in
  -- the packet; otherwise the charge isn't allowed.
  bdrew [hy.change (hu.band p hp)] only [ha, hw]
  by_cases hp' : Ev (P p)
  · refine Gauge.Dom.congr ?_ (hp'.mono fun h => congrArg (_ - ·) (ite_eq_left h).symm)
    simp only [← sub_smul]
    have h := hy.wave hc hp
    simp only [add_sub_cancel_left] at h
    dominance only [h, (hu.band p hp).bd x hx, hb]
  · have hs := ((hu.support p hp) 0 e).bd x ⟨hx, mt (hP p) hp'⟩
    change K.g.Dom (u p x) (d.w x * K.val ^ e) at hs
    refine Gauge.Dom.congr ?_ ((Ev.not_iff.mpr hp').mono fun h => congrArg (_ - ·) (ite_eq_right h).symm)
    simp only [sub_zero]
    dominance only [hw, hs]

/-! ## Recovering components -/

theorem improve [FiniteDimensional ℝ E] (hc : d.CarrierOK c δ) (hu : d.Env c f a u) (hr : d.Reg f)
    (hreal : d.Bd b (c.realize u)) (hrf : max f 0 < r) (hr1 : r < 1)
    {e : ℝ} (ha : a + max f 0 - r ≤ e) (ha' : a + (1.011 - 2*r) ≤ e) (hb : b ≤ e) :
    d.Env c f e u := by
  classical
  refine hu.renew hr fun q hq x hx => ?_
  by_cases haq : K.Allowed c q x
  · obtain ⟨s, hrs, hs⟩ := exists_between hr1
    let P : ℋ (α → Prop) := fun p => p ≠ q → K.val ^ s ≤ ‖c.grad p x - c.grad q x‖
    have hP (p : ℋ α) (hp : K.Allowed c p x) : Ev (P p) := by
      refine Ev.imp_iff.mpr fun he => ?_
      have h := hc.sep_of_allowed hx haq hp (he.mono fun h => Ne.symm h)
      dominance only [h, hs]
    obtain ⟨v, hv⟩ := short hr hx hrf s hrs
    -- Find displacement near v, witnessing the target amplitude in the packet.
    let g : ℋ (α → E) := fun p => c.wave p x • u p x
    have hex : Ev (∃ w : X 4, ‖w - v‖ ≤ c.charges.card * (π / K.val ^ s) ∧
        ‖u q x‖ ≤ ‖packet (fun p => c.grad p x) (c.charges.filter P) g w‖) := by
      evt [hq]
      have hp := Real.rpow_pos_of_pos K.pos s
      obtain ⟨w, hw, hw'⟩ := packet_main _ hp (fun p => c.grad p x) v (c.charges.filter P) g q
        (Finset.mem_filter.mpr ⟨hq, fun h => (h rfl).elim⟩)
        (fun j hj => (Finset.mem_filter.mp hj).2)
      refine ⟨w, hw.trans (by gcongr; exact Finset.filter_subset ..), ?_⟩
      simpa only [g, norm_smul, Carrier.norm_wave, one_mul] using hw'
    -- At that displacement the realization agrees up to the tolerable error.
    obtain ⟨w, hw⟩ := Ev.exists_iff.mp hex
    obtain ⟨hw₁, hw₂⟩ := Ev.and_iff.mp hw
    have hy := hv w (by dominance only [hw₁, hc.count])
    have hf := freeze hc hu hx hy P hP ha ha'
    dsimp only [g] at hw₂
    obtain ⟨z, eq, hz, ok⟩ := hy.visit (Ev.all (right_mem_segment ..))
    evrw [eq] at hf
    dominance only [hw₂, hf, hreal _ hz, ok, hb]
  · exact ((hu.support q hq) 0 e).bd x ⟨hx, haq⟩

end Recovery
end

-- end internal

public section

namespace Env

variable {K : Scale} {α : Type} {d : View K (X 4)} {c : ℋ (Carrier α)}
  {δ f a b : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {u : ℋ (α → X 4 → E)}

/-- Far.1: recovery of components even from sup bounds on the realization.
At a point, translate into the admissible cone at wavelength times small enlargements.
Freeze phase gradients at the original point. The packet need only include
the (allowed) target and charges sufficiently separated in frequency from it,
as we can discard terms negligible by charge support. For each competitor choose
a shift canceling it relative to the target; average over sums of such shifts.
This recovers the target envelope with a power gain on the error. Iterate using renewal. -/
theorem recover [FiniteDimensional ℂ E] (hu : d.Env c f a u)
    (hc : d.CarrierOK c δ) (hr : d.Reg f) (hf : f < 1)
    (h : d.Bd b (c.realize u)) :
    d.Env c f b u := /-impl-/ by
  let : FiniteDimensional ℝ E := .trans ℝ ℂ _
  let r := (max f 0.9 + 1)/2
  have ht : 0 < 1 - r := by dsimp only [r]; price
  refine arch_back (fun e => d.Env c f e u) ht a (fun _ => hu.mono) fun e he ih => ?_
  refine Recovery.improve (r := r) hc ih hr h ?_ ?_ ?_ ?_ he <;> dsimp only [r] <;> price

theorem recover_null [FiniteDimensional ℂ E] (hu : d.Env c f a u)
    (hc : d.CarrierOK c δ) (hr : d.Reg f) (hf : f < 1)
    (h : d.Null (c.realize u)) :
    d.EnvNull c u := /-impl-/ by
  intro q hq
  exact (null_iff_band 0 f).mpr fun b => (hu.recover hc hr hf (h 0 b).bd).band q hq

end Env

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View
