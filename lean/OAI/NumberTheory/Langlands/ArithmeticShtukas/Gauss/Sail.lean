module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Spoke
import OAI.NumberTheory.Langlands.LatticeModifications.WaveShadow
import OAI.NumberTheory.Langlands.CAT0IsometricInheritance

/-!
# A ray at the hub

Starting with points in the hub approximating an ambient state
geodesic, produce an honest geodesic there with canonical law.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open Langlands
open Langlands.EN Langlands.Lab Langlands.BT _root_.Filter

/-- Unit-speed ray from zero. -/
structure Sail {X : Type*} [MetricSpace X] [Zero X] (q : ℝ → X) : Prop where
  zero : q 0 = 0
  speed ⦃s t : ℝ⦄ : 0 ≤ s → 0 ≤ t → dist (q s) (q t) = |s-t|

lemma Sail.isRay {X : Type*} [MetricSpace X] [Zero X] {q : ℝ → X} (h : Sail q) :
    IsGeoRay q := by
  intro s t hs ht
  rw [h.speed hs ht, h.speed zero_le_one le_rfl, sub_zero, abs_one, mul_one]

lemma Sail.cast {X : Type*} [MetricSpace X] [Zero X] [CAT0 X] [CompleteSpace X] {S : Set X}
    (hz : 0 ∈ S) (hc : IsClosed S) (hs : GeoConvex S) {q : ℝ → X} (h : Sail q)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : 6*ε < 1)
    (near : ∀ s : ℝ, 0 < s → ∃ p ∈ S, dist p (q s) ≤ ε*s) :
    ∃ r : ℝ → X, Sail r ∧ (∀ s, r s ∈ S) ∧ ∀ s, 0 < s → dist (r s) (q s) ≤ 11*ε*s := by
  have := hc.completeSpace_coe
  have := hs.cat
  let o : S := ⟨0,hz⟩
  have step (s : ℝ) : ∃ p : S, 0 < s → dist (p : X) (q s) ≤ ε*s := by
    by_cases hp : 0 < s
    · obtain ⟨p,m,k⟩ := near s hp
      exact ⟨⟨p,m⟩,fun _ => k⟩
    · exact ⟨o,fun h' => (hp h').elim⟩
  choose f hf using step
  have chord (s : ℝ) (hp : 0 < s) :
      ∀ᶠ t : ℝ in atTop, dist (f s) (interp o (f t) (s/t)) ≤ s*(2*ε) := by
    filter_upwards [eventually_ge_atTop s] with t ht
    have ht' := hp.trans_le ht
    have i : Isometry ((↑) : S → X) := isometry_subtype_coe
    rw [← i.dist_eq, i.interp]
    refine (dist_triangle _ (q s) _).trans ?_
    have a := dist_interp_interp_le (q 0) (q t) (o : X) (f t)
      (div_nonneg hp.le ht'.le) ((div_le_one ht').mpr ht)
    rw [h.isRay.interp_zero hp.le ht, h.zero,
      show dist (0 : X) o = 0 from dist_self _, mul_zero, zero_add, dist_comm (q t)] at a
    have b := a.trans (mul_le_mul_of_nonneg_left (hf t ht') (div_nonneg hp.le ht'.le))
    rw [show s / t * (ε * t) = ε*s from by field_simp] at b
    linarith only [b, hf s hp]
  have len : |dist o (f 1) - 1| ≤ 2*ε := by
    have e := h.speed le_rfl zero_le_one
    rw [h.zero, show |(0 : ℝ) - 1| = 1 by norm_num] at e
    change |dist (0 : X) (f 1) - 1| ≤ _
    rw [abs_le]
    constructor
    · linarith [dist_triangle (0 : X) (f 1) (q 1), hf 1 one_pos]
    · linarith [dist_triangle_right (0 : X) (f 1) (q 1), hf 1 one_pos]
  obtain ⟨r,z,s,c⟩ := _root_.OAI.NumberTheory.Langlands.LatticeModifications.shadow_speed (by linarith) chord len (by linarith)
  refine ⟨fun t => r t, ⟨congrArg Subtype.val z, fun _ _ a b =>
    (s _ _ a b).trans (mul_one _)⟩, fun _ => (r _).property, fun t ht => ?_⟩
  exact (dist_triangle _ (f t : X) _).trans ((add_le_add (c t ht) (hf t ht)).trans_eq (by ring))

universe u v
variable {K : LabelKit} {G : Geo K} (R : Room.{u} G)
variable {I : Type v} {U : Ultrafilter I} {A : Lab K}
variable {q : ℝ → Cloud U (State G A)}

lemma Sail.spear (h : Sail q) : Spear 0 (fun s => R.print (q s)) (bell 1) where
  zero := by rw [h.zero, (R.ink A).zero]
  ray _ _ hs ht := by simp only [(R.ink A).isometry.dist_eq]; exact h.isRay hs ht
  law {s} hs := by
    rw [← (R.ink A).zero, (R.ink A).bell, bell_scale]
    congr 1
    simpa [h.zero, abs_of_pos hs] using h.speed le_rfl hs.le

variable {R} (H : Hub R U)

/-- Access to a ray by pointwise approximation suffices. -/
lemma Hub.sail [AptAPI.{max v u}]
    (h : Sail q) {ε : ℝ} (hε : 0 ≤ ε) (hsmall : 6*ε < 1)
    (near : ∀ s : ℝ, 0 < s → ∃ p, H.Has (R.print p) ∧ dist p (q s) ≤ ε*s) :
    ∃ r, Sail r ∧ (∀ s, H.Has (R.print (r s))) ∧
      ∀ s : ℝ, 0 < s → dist (r s) (q s) ≤ 11*ε*s := by
  have := R.cat U A
  exact Sail.cast (S := _ ⁻¹' {p | H.Has p})
    (by change H.Has (R.print 0); rw [(R.ink A).zero]; exact Spoke.hub_zero)
    ((H.closed A).preimage (R.ink A).isometry.continuous)
    ((convex_space _ (H.closed A)).preimage
      (fun x y t _ _ => (R.ink A).isometry.interp ..)) h hε hsmall near

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
