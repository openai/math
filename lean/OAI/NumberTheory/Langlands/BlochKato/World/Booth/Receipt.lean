module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Reservoir

/-!
# Double-interpolation receipt

A lower bound certified through mixed catalyst projection. This form
is stable under arbitrary pointwise limits; so in particular we may
clip and approximate before testing for *exact* parallelism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {stk : Stock E.R} {W : World C k B E r stk} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "J" => Chart G Early

open _root_.Filter _root_.Topology

variable [LMS.CompletionTheory.{0}] [BasicAPI]
variable {b : W.Booth T} {i : Bool}

local notation "Gₜ" => TimeGroup G
local notation "Cash" => W.Basket T


open Lab EN
variable {h : Heat W.Ext} {A Y : Lab finiteKit}

local notation "Δ" => b.kit h

local notation "Small" => Kit.remote Δ
local notation "Big" j:arg => W.outer h (Subtype.val j)
local notation "Sky" j:arg => W.atmosphere h (Subtype.val j)

namespace Reservoir

variable (V : b.Reservoir h i)

open Classical

def blend (X Y : V.Crew A) (t : ℝ) : V.Crew A := fun p => interp (X p) (Y p) t

def solo (_V : b.Reservoir h i) (p : T.Bad) (z : (Small).Refs A) :=
  (Small).fillSide i (Pi.single p (z i p))

theorem solo_side (p) (z : (Small).Refs A) : (Small).OneSide i (V.solo p z) := by
  intro q
  rw [solo,Remote.fillSide_off]; rfl

variable [Fintype T.Bad]

structure Receipt (Z : V.Crew A) (f : (Small).Refs A → ℝ) (c : ℝ) : Prop where
  paid : c ≤ f (V.land Z)
  detail (x) (hx : (Small).OneSide i x) : f x - f 0 = ∑ p, (f (V.solo p x) - f 0)
  test (x y) (hx : (Small).OneSide i x) (hy : (Small).OneSide i y)
      (a d : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    (1-d)*((1-a)*c+a*f x)+d*f y ≤
      f (V.land (V.blend (V.blend Z (V.board x) a) (V.board y) d))

namespace Receipt

variable {V} {Z : V.Crew A}
theorem limit {α : Type*} {l : Filter α} [l.NeBot] {f c}
    (g : α → (Small).Refs A → ℝ) (d : α → ℝ)
    (h : ∀ n, V.Receipt Z (g n) (d n))
    (hf : ∀ x, Tendsto (fun n => g n x) l (𝓝 (f x)))
    (hc : Tendsto d l (𝓝 c)) :
    V.Receipt Z f c where
  paid := le_of_tendsto_of_tendsto' hc (hf _) fun n => (h n).paid
  detail x hx := tendsto_nhds_unique_of_eventuallyEq
    ((hf x).sub (hf 0)) (tendsto_finsetSum _ fun _ _ => (hf _).sub (hf _))
    (Eventually.of_forall fun n => (h n).detail x hx)
  test _ _ hx hy _ _ ha hd := le_of_tendsto_of_tendsto'
    ((((hc.const_mul _).add ((hf _).const_mul _)).const_mul _).add ((hf _).const_mul _))
    (hf _) fun n => (h n).test _ _ hx hy _ _ ha hd

end Receipt

/-- Larger-space concave payoff before passing to limits. -/
structure Escrow (f : (Small).Refs A → ℝ) (g : V.Crew A → ℝ) : Prop where
  finite : ∃ d, ∃ u : (p : T.Bad) → State (Big p) A → ℝ,
    (∀ p, GeoConcaveOn Set.univ (u p)) ∧ ∀ X, g X = d + ∑ p, u p (X p)
  see (x) (hx : (Small).OneSide i x) : g (V.board x) = f x
  project (X) : g X ≤ f (V.land X)

namespace Escrow

variable {V} {f} {g : V.Crew A → ℝ} (e : V.Escrow f g)
include e

theorem concave (X Y) {a} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (1-a)*g X + a*g Y ≤ g (V.blend X Y a) := by
  obtain ⟨d,u,c,r⟩ := e.finite
  rw [r,r,r,mul_add,mul_add,add_add_add_comm,show (1-a)*d+a*d=d by ring,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact add_le_add le_rfl (Finset.sum_le_sum fun p _ =>
    (c p).2 (Set.mem_univ _) (Set.mem_univ _) ha.1 ha.2)

theorem receipt {X c} (h : c ≤ g X) : V.Receipt X f c where
  paid := h.trans (e.project _)
  detail x hx := by
    obtain ⟨d,u,_,r⟩ := e.finite
    have k (x) (hx : (Small).OneSide i x) :
        f x - f 0 = ∑ p, (u p (V.board x p) - u p (V.board 0 p)) := by
      rw [← e.see x hx,← e.see 0 (fun _ => rfl),r,r,Finset.sum_sub_distrib]; ring
    rw [k x hx]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [k _ (V.solo_side p x),Finset.sum_eq_single p]
    · simp [board,solo]
    · intro q _ n; simp [board,solo,n]
    · simp
  test x y hx hy _ _ ha hd := by
    rw [← e.see x hx,← e.see y hy]
    refine le_trans ?_ ((e.concave _ _ hd).trans (e.project _))
    gcongr
    · exact sub_nonneg.mpr hd.2
    · refine le_trans ?_ (e.concave _ _ ha)
      gcongr
      exact sub_nonneg.mpr ha.2

end Escrow
end Reservoir
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
