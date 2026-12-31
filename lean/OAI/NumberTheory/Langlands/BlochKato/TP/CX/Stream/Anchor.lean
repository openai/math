module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Trip.Trail
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream.OpenRide

/-!
# Mail edges

Alignment with the original deep system.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {R : Type} [Ring R]
variable {I : Batch} {J : Type} {x y : ℕ}
variable {S : Finset (Place ℚ)} {e : Seam G}
variable {X : Fabric R (HD I G)} {K : Set (HD I G)} {d d' : HD I G}

abbrev mail (S : Finset (Place ℚ)) (x y : ℕ) (e : Seam G) : Trip I G x y :=
  ⟨HS.const I e, toll S x⟩

theorem edge_turn (x y : ℕ) (e : Seam G) :
    (edge x y e : Set (HD I G)) = edge y x (turn e) := by
  unfold edge
  rw [← HS.turn_const, seam_turn]

theorem mail_board (X : Fabric R (HD I G)) (S : Finset (Place ℚ)) (cut : K = edge x y e) :
    (mail S x y e).Board X K := by
  subst K
  exact Fabric.Covers.refl X _

abbrev idx (X : Fabric R (HD I G)) (K) (J : Type) := (stage X K 1).pow J

abbrev inc (K) (x : (idx X ∅ J).obj d) : (idx X K J).obj d :=
  fun j => (X.res (Set.empty_subset K) d).H 1 (x j)

theorem inc_lands (K) (x : (idx X ∅ J).obj d) :
    Lands ((Path.cut X (Set.empty_subset K) 1).pow J) x (inc K x) :=
  ((cut_runs ..).pow _).lands x

theorem spray_lands (α : Head X J S) (x) :
    Lands (unit (idx X ∅ J)) (α x) (spray S α x) :=
  Lands.slot _ (basin_le S x)

theorem inc_wire (K) {r} (o : X.Op X ∅ r)
    {x : (idx X ∅ J).obj d} {y : (idx X ∅ J).obj d'}
    (h : Lands ((wire o ∅ 1).pow J) x y) :
    Lands ((wire o K 1).pow J) (inc K x) (inc K y) :=
  (h.seq (inc_lands K _)).slide (inc_lands K _) (by simp)
    (pow_pair (wire_cut ..).symm _).le

theorem inc_spray (K) (α : Head X J S) (x) :
    Lands (unit (idx X K J)) (inc K (α x)) (inc K (spray S α x)) :=
  ((spray_lands α x).seq (inc_lands K _)).slide (inc_lands K _) (by simp) (by simp)

variable [Fintype J] {v : Roll X J}

theorem mail_runs (x y) (e : Seam G) (h : d+toll S x ≤ d') :
    Runs ((mail S x y e).ride v (edge x y e) 1) d d'
      (Fabric.Op.mh (v.move x y (HS.const I e) _) 1 h) := by
  rw [Trip.ride, Trip.arr_eq _ _ (mail_board X S rfl), v.moveAt_refl]
  exact mat_runs ..

variable {α : Head X J S}

theorem RideOne.launch (j : RideOne v α x y e)
    (eq : K = edge x y e)
    {f : X.Op X K (fare S y - haul S x)}
    (hf : f.Relay (fare S y)) :
    Lands ((mail S x y e).trail v f 1) (inc K (α y)) (inc K (spray S α x)) := by
  subst K
  refine ⟨_, ((op_runs f 1 (relay_due S x y)).pow J).seq
    (mail_runs x y e (toll_due S x y)), ?_⟩
  exact (funext (j f hf)).symm

theorem fare_due (S : Finset (Place ℚ)) (x : ℕ) :
    basin S x + fare S x ≤ (bay S x : HD I G) := by
  rw [basin_fare]
  exact neg_le_neg (pike_mono S x (pow_le_pow_right₀ HB.natScale_ge_one (by decide)))

/-- The vector represents the correct classes on both endpoints
(y the leaf, x the root). -/
structure BothEnds (v : Roll X J) (ζ : Surf X J S)
    (x y : ℕ) (e : Seam G) (u : (idx X K J).obj d) : Prop where
  leaf : Lands (unit (idx X K J)) u (inc K (ζ y))
  root : Lands ((mail S x y e).ride v K 1) u (inc K (ζ x))

theorem RideOne.both [DecidableEq J] (j : RideOne v α y x (turn e))
    (eq : K = edge x y e)
    {f : X.Op X K (fare S x - haul S y)}
    (hf : f.Relay (fare S x))
    (g : v.Glides (Envoy S))
    (ok : (mail S x y e).Ok (I := I) (Envoy S))
    (back : (mail S y x (turn e)).Ok (I := I) (Envoy S))
    {u : (idx X K J).obj d}
    (leaf : d ≤ bay S y)
    (root : d + toll S x ≤ bay S x)
    (out : Lands ((mail S y x (turn e)).trail v f 1) (inc K (α x)) u) :
    BothEnds v (spray S α) x y e u := by
  have eq' := eq.trans (edge_turn ..)
  constructor
  · obtain ⟨z,h⟩ := (unit (idx X K J)).land (by simpa using leaf) u
    have hz := out.seq h
    rw [seq_unit] at hz
    exact hz.uniq (j.launch eq' hf) ▸ h
  · exact Trip.trail_reverse g back ok (mail_board X S eq') (by simp)
      (add_nonneg back.fee_nonneg ok.fee_nonneg)
      hf out (inc_spray K α x) (fare_due S x) root

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream
