module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.WouldMeet.Meet
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream.Jolt
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.PathMatrix

/-!
# Conditional fee leg

Horizontal comparison core, TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Studio DC Function


namespace Stream

open Fabric Fabric.Op _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {R : Type} [Ring R] {J : Type} [Fintype J] {F : Fabric R (HD I K)}

/-- One leg, landing at twist `t`. The movement follows a bridge operator
(usually a relay for the leaf's fare). When either fee is unaffordable
the condition is vacuous, so the predicate is linear. -/
def Leg (S : Finset (Place ℚ)) (M : Roll F J) (x y : ℕ) (e : Seam K)
    (t : HD I K) {r u v} (f : F.Op F (edge x y e) r)
    (α : J → (F.slot ∅ u).H 1) (β : J → (F.slot ∅ v).H 1) : Prop :=
  WouldMeet ((Path.cut F (Set.empty_subset (edge x y e)) 1).pow J)
    ((Path.cut F (Set.empty_subset (edge x y e)) 1).pow J ≫ₛ (op f 1).pow J ≫ₛ
      mat (M.move x y (HS.const I e) (toll S x)) 1) t α β

variable {S : Finset (Place ℚ)} {M : Roll F J} {x y : ℕ} {e : Seam K}
  {r u v t : HD I K} {f : F.Op F (edge x y e) r}

namespace Leg

variable {α α' : J → (F.slot ∅ u).H 1} {β β' : J → (F.slot ∅ v).H 1}

theorem zero : Leg S M x y e t (u := u) (v := v) f 0 0 :=
  WouldMeet.zero

theorem add (h : Leg S M x y e t f α β) (k : Leg S M x y e t f α' β') :
    Leg S M x y e t f (α+α') (β+β') :=
  WouldMeet.add h k

theorem smul (h : Leg S M x y e t f α β) (a : R) :
    Leg S M x y e t f (a • α) (a • β) :=
  WouldMeet.smul h a

theorem eqn (h : Leg S M x y e t f α β) (root : u ≤ t)
    {m} (rel : v+r ≤ m) (move : m + toll S x ≤ t) (j : J) :
    (F.res (Set.empty_subset (edge x y e)) _).H 1 ((F.up ∅ root).H 1 (α j)) =
      ∑ k, ((M.move x y (HS.const I e) (toll S x) j k).map move).H 1
        ((f.map rel).H 1 ((F.res (Set.empty_subset _) _).H 1 (β k))) := by
  have p : Lands ((Path.cut F (Set.empty_subset (edge x y e)) 1).pow J) α
      (fun j => (F.res (Set.empty_subset (edge x y e)) _).H 1 ((F.up ∅ root).H 1 (α j))) := by
    rw [← unit_seq (pow _ _)]
    exact (Lands.slot _ root).seq (((cut_runs ..).pow _).lands _)
  exact congrFun (WouldMeet.eq h p
    ((((cut_runs ..).pow _).seq (((op_runs f _ rel).pow _).seq
       (mat_runs _ 1 move))).lands _)) j

end Leg

theorem Jolt.ofLeg {active : ℕ → Prop} {spin : F.Spin} {α : Head F J S}
    (single : ∀ x, active x → ∀ j, α x j ∈ spin.dot ∅ (basin S x) 1)
    (legs : ∀ x y e, active x → active y → x ≠ y → Postcard e →
      ∀ f : F.Op F (edge x y e) (fare S y - haul S x),
        f.Relay (fare S y) → Leg S M x y e (bay S x) f (α x) (α y)) :
    Jolt S active M spin α where
  single := single
  rides x y e hx hy ne he f hf := (legs x y e hx hy ne he f hf).eqn
    (basin_le S x) (relay_due S x y) (toll_due S x y)

end Stream


end OAI.NumberTheory.Langlands.BlochKato.TP.CX
