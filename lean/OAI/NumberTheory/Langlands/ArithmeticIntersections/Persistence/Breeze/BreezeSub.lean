module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Breeze
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.LocalOps
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.SlideLimit
public import OAI.NumberTheory.Langlands.ConvexSet

/-! # Closing the seed produces a geometry -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Carry Arith EN Lab _root_.Filter

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [HaveSys] {r : Base.Relay U A B} {p : Nat.Primes}

namespace Breeze
variable (b : Breeze r p) {L M : Lab finiteKit}
    [Weather]

lemma sends_anchor (L t) :
    b.Sends (fun _ => anchor _ L t) (anchor _ L t) := by
  refine ⟨⟨fun i => (b.ok i).good.reg_warm _ ((b.ok i).good.reg_zero L), ?_⟩, ?_⟩
  · obtain ⟨C,hC⟩ := b.bound L t
    refine ⟨C,fun i ω => ?_⟩
    rw [anchor,(b.ok i).good.eval_warm _ _ ((b.ok i).good.reg_zero L),(b.ok i).good.eval_zero]
    exact hC i ω
  · rw [b.rail.stamp_anchor]; exact b.loc L t

variable {b} {x : b.Sources L} {y : State b.rail.geo L}

lemma Sends.push (h : b.Sends x y) (e : Gate L M) :
    b.Sends (fun i => push e (x i)) (push e y) := by
  refine ⟨⟨fun i => (b.ok i).good.reg_push e (h.reg i), ?_⟩, ?_⟩
  · obtain ⟨C,hC⟩ := h.bound
    refine ⟨C,fun i ω => ?_⟩
    rw [(b.ok i).good.eval_push _ _ (h.reg i),dist_push_zero]
    exact hC i ω
  · unfold src; simp only [Print.map_push]
    exact h.loc.act (b.j.iso e)

lemma Sends.tens (h : b.Sends x y) {x' : b.Sources M} {y'} (h' : b.Sends x' y') :
    b.Sends (fun i => x i ⊗ₑ x' i) (y ⊗ₑ y') := by
  refine ⟨⟨fun i => (b.ok i).good.reg_tens (h.reg i) (h'.reg i), ?_⟩, ?_⟩
  · obtain ⟨C,hC⟩ := h.bound
    obtain ⟨D,hD⟩ := h'.bound
    refine ⟨C+D,fun i ω => ?_⟩
    rw [(b.ok i).good.eval_tens _ (h.reg i) (h'.reg i), ← zero_tens_zero]
    exact (dist_tens_le ..).trans (add_le_add (hC i ω) (hD i ω))
  · unfold src; simp only [Print.map_tens]
    exact (h.loc.mul h'.loc).act (b.j.mul ..)

variable (b)

lemma convex (L) : GeoConvex (b.Seed L) := by
  rintro y ⟨x,h⟩ y' ⟨x',h'⟩ t ht ht'
  refine ⟨fun i => interp (x i) (x' i) t,
    ⟨fun i => (b.ok i).good.reg_interp _ (h.reg i) (h'.reg i), ?_⟩, ?_⟩
  · obtain ⟨C,hC⟩ := h.bound
    obtain ⟨D,hD⟩ := h'.bound
    refine ⟨max C D,fun i ω => ?_⟩
    rw [(b.ok i).good.eval_interp _ _ (h.reg i) (h'.reg i)]
    exact geoConvex_closedBall 0 (max C D) (le_max_of_le_left (hC i ω))
      (le_max_of_le_right (hD i ω)) ht ht'
  · unfold src; simp only [Print.map_interp]
    exact h.loc.interp h'.loc t

def sub : b.rail.geo.Sub where
  set L := closure (b.Seed L)
  closed _ := isClosed_closure
  convex L := GeoConvex.closure (b.convex L)
  zero_mem L := by rw [← anchor_zero]; exact subset_closure ⟨_,b.sends_anchor ..⟩
  push_mem e _ hx := Set.MapsTo.closure
    (by rintro _ ⟨_,h⟩; exact ⟨_,h.push e⟩) (by fun_prop) hx
  tens_mem {L M x y} hx hy := Set.MapsTo.closure (s := b.Seed L ×ˢ b.Seed M) (f := fun z => z.1 ⊗ₑ z.2)
    (by rintro ⟨_,_⟩ ⟨⟨_,h⟩,⟨_,k⟩⟩; exact ⟨_,h.tens k⟩)
    (by fun_prop) (show (x,y) ∈ _ from by rw [closure_prod_eq]; exact ⟨hx,hy⟩)
  warm_mem {L x} t hx := by
    have iso : Isometry (b.rail.stamp.app (A := L)) := isometry_iff_dist_eq.mpr (fun _ _ => rfl)
    have hlim : Tendsto (fun r => interp x (anchor _ L (t*r)) r⁻¹) atTop
        (nhds (warm x t)) := by
      apply iso.isEmbedding.isInducing.tendsto_nhds_iff.mpr
      simp only [Function.comp_def,Print.map_interp,b.rail.stamp_anchor,b.rail.stamp_warm]
      exact (b.rail.line L).tendsto_interp_slide ..
    apply isClosed_closure.mem_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    exact (b.convex L).closure hx (subset_closure ⟨_,b.sends_anchor ..⟩)
      (by positivity) (inv_le_one_of_one_le₀ hr)

def Seed' (L) : Set (State b.sub.geo L) := b.sub.incl ⁻¹' b.Seed L

lemma dense (L) : Dense (b.Seed' L) := by
  intro y
  rw [b.sub.isometry_incl.isEmbedding.isInducing.closure_eq_preimage_closure_image]
  change b.sub.incl y ∈ closure _
  refine closure_mono ?_ (show _ ∈ closure (b.Seed L) from y.2)
  exact fun x hx => ⟨⟨x,subset_closure hx⟩, hx, rfl⟩

lemma Small.sends' [∀ i, Full (A i).R] {b : Breeze r p} {x : b.Sources L} (h : b.Small x) :
    ∃ y, b.Sends x (b.sub.incl y) :=
  let ⟨y,h⟩ := h.sends
  ⟨⟨y,subset_closure ⟨x,h⟩⟩,h⟩

end Breeze
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
