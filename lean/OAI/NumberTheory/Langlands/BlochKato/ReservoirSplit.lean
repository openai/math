module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Reservoir
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Untouched left cargo comes off a mixed tank unchanged
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

section
variable {K : LabelKit} {L M : Geo K} {A Y : Lab K}

theorem project_split_left (e : L.Embed M) (x : State L A) (y : State M Y)
    (passive : e.project ((0 : State M A) ⊗ₑ y) = (0 : State L A) ⊗ₑ e.project y) :
    e.project (e x ⊗ₑ y) = x ⊗ₑ e.project y := by
  apply e.project_eq
  generalize e.project (e x ⊗ₑ y) = z
  have h := e.isGeoProj ((0 : State M A) ⊗ₑ y)
  rw [passive,e.map_tens,e.map_zero] at h
  have p := h.obtuse (e z) ⟨_,rfl⟩
  -- diagonals (ex⊗y ↔ 0⊗project y), (e z ↔ 0⊗y)
  have d := CAT0.squared_diagonals (e x ⊗ₑ y) ((0 : State M A) ⊗ₑ y)
    ((0 : State M A) ⊗ₑ e (e.project y)) (e z)
  rw [dist_comm (e z),dist_tens_sq, dist_tens_tens_right] at d
  rw [e.map_tens,dist_tens_tens_left]
  apply le_of_sq_le_sq _ dist_nonneg
  linear_combination p+d
end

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
variable (V : b.Reservoir h i) [StabilizeAPI]
variable {a : Mark.Place A} {q : Mark.Place Y} (d : Disjoint a.wires q.wires)
variable (p : T.Bad)
include V d

theorem eval_pass_r (x : State (Big p) A) :
    (Sky p).eval (a.prod q d) (x ⊗ₑ (0 : State (Big p) Y)) = (Sky p).eval a x := by
  rw [(V.spec p).tens, (V.spec p).zero]
  exact (V.ok p).law.tensor_zero ((V.spec p).on _ _)

theorem eval_pass_l (y : State (Big p) Y) :
    (Sky p).eval (a.prod q d) ((0 : State (Big p) A) ⊗ₑ y) = (Sky p).eval q y := by
  rw [(V.spec p).tens,(V.ok p).law.tensor_comm ((V.spec p).on _ _) ((V.spec p).on _ _) d,
    (V.spec p).zero]
  exact (V.ok p).law.tensor_zero ((V.spec p).on _ _)

omit d in
theorem ext (a : Mark.Place A) {x y : State ((Small).H i p) A}
    (e : (Sky p).eval a (V.e p x) = (Sky p).eval a (V.e p y)) : x = y := by
  apply ((V.e p).isometry _).injective
  rw [← dist_eq_zero,← (V.spec p).dist_eval a,e,dist_self]

theorem project_pass_r (x : State (Big p) A) :
    (V.e p).project (x ⊗ₑ (0 : State (Big p) Y)) =
      (V.e p).project x ⊗ₑ (0 : State ((Small).H i p) Y) := by
  apply V.ext p (a.prod q d)
  rw [V.proj,(V.e p).map_tens,(V.e p).map_zero,V.eval_pass_r,V.eval_pass_r,V.proj]
theorem project_pass_l (y : State (Big p) Y) :
    (V.e p).project ((0 : State (Big p) A) ⊗ₑ y) =
      (0 : State ((Small).H i p) A) ⊗ₑ (V.e p).project y := by
  apply V.ext p (a.prod q d)
  rw [V.proj,(V.e p).map_tens,(V.e p).map_zero,V.eval_pass_l,V.eval_pass_l,V.proj]

omit d [StabilizeAPI] in
theorem land_eq_tens (Z : V.Crew (A.prod Y)) (x : (Small).Refs A) (y : (Small).Refs Y)
    (hx : (Small).OneSide i x) (hy : (Small).OneSide i y)
    (e : ∀ p, (V.e p).project (Z p) = x i p ⊗ₑ y i p) :
    V.land Z = (Small).tens x y := by
  funext j p
  change _ = x j p ⊗ₑ y j p
  rcases show j = i ∨ j = (!i) by cases i <;> cases j <;> simp with rfl | rfl
  · rw [V.land_at,e]
  · rw [V.land_side Z p,hx p,hy p, zero_tens_zero]

theorem land_pass (X : V.Crew A) :
    V.land (V.pair X (0 : V.Crew Y)) = (Small).tens (V.land X) 0 := by
  refine V.land_eq_tens _ _ _ (V.land_side _) (fun _ => rfl) (fun p => ?_)
  rw [V.land_at]
  exact V.project_pass_r d p _

theorem land_pair {z : (Small).Refs A} (hz : (Small).OneSide i z) (Z : V.Crew Y) :
    V.land (V.pair (V.board z) Z) = (Small).tens z (V.land Z) :=
  V.land_eq_tens _ _ _ hz (V.land_side _) fun p => by
    rw [V.land_at]; exact project_split_left _ _ _ (V.project_pass_l d p _)
end Reservoir
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
