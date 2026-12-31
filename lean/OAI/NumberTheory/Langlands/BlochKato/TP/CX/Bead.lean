module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Wire
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Dock
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Gambit
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.PathLocks

/-!
# The singleton idempotent
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path

variable {E : Point} {I : Batch}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {U P X : Hull E I G} {D ι : Type}
variable {x x' y z : ℕ} {K L : Set (HD I G)} {d d' e fee : HD I G}
variable {S : Finset (Place ℚ)}

namespace Hull

open Fabric Fabric.Op DC

variable (X)

/-- The dot projector as a global operator. -/
def bead : X.F.Op X.F ∅ 0 :=
  (X.spin.acts_all I.e (fun _ => .e)).op ∅

theorem bead_map (K) (d) :
    (X.bead.cut (Set.empty_subset K)).map (add_zero d).le = X.spin.act I.e K d := by
  unfold bead Fabric.Op.cut
  erw [Carries.restrict_op, Spin.act, dite_eq_left ⟨.e, .e⟩]
  rfl

def clip (K) (i) := wire X.bead K i

@[simp] theorem clip_fee (K) (i) : (X.clip K i).fee = 0 := rfl

theorem clip_runs (K) (d) (i) :
    Runs (X.clip K i) d d ((X.spin.act I.e K d).H i) := by
  rw [← X.bead_map]
  exact op_runs ..

theorem lock_iff {i} (u : X.co K d i) :
    Locks (X.clip K i) u ↔ u ∈ X.dot K d i :=
  ⟨fun h => ((X.clip_runs ..).lands u).uniq h, fun h => ⟨_, X.clip_runs .., h⟩⟩

theorem split (K) (i) : Splits (X.clip K i) where
  fee := rfl
  eqn := by
    apply eq_of_tie 0 (by simp) rfl
    intro d e eq
    rw [add_zero] at eq
    subst e
    have r := X.clip_runs K d i
    exact (r.seq r).tie r (LinearMap.ext X.spin.act_e_mem)

variable {X}

theorem bead_op {o : P.F.Op X.F K fee} (h : o.Stirs P.spin X.spin I.e) :
    (X.bead.cut (Set.empty_subset K)).comp o =
      (o.comp (P.bead.cut (Set.empty_subset K))).pay (add_comm ..).le := by
  apply Fabric.Op.ext
  intro d e k
  have f : d+fee ≤ e := by simpa using k
  rw [comp_map _ _ f (add_zero _).le, Fabric.Op.pay_map,
    comp_map _ _ (add_zero _).le f, P.bead_map, X.bead_map]
  exact Hom.ext (LinearMap.ext (h f .e .e))

theorem bead_wire {o : P.F.Op X.F ∅ fee} (h : o.Stirs P.spin X.spin I.e) :
    X.bead.comp o = (o.comp P.bead).pay (add_comm ..).le := by
  simpa only [Fabric.Op.cut, restrict_refl] using bead_op h

theorem wire_clip {o : P.F.Op X.F ∅ fee} (h : o.Stirs P.spin X.spin I.e) (K) (i) :
    wire o K i ≫ₛ X.clip K i = P.clip K i ≫ₛ wire o K i :=
  wire_swap _ _ _ (bead_wire h) K i

end Hull

variable {a : Trip I G x y} {r : Roll X.F D} {o : X.F.Op X.F ∅ fee}

theorem Roll.Stirs.calm_bead (h : r.Stirs S X.spin) : r.Calm S X.bead :=
  fun _ _ _ _ ok i j => Hull.bead_op (h ok .e .e i j)

theorem Roll.Calm.silent (h : r.Calm S o) (ok : a.Ok (Envoy S)) : a.Silent r o := by
  intro i j
  rw [a.arr_eq _ (.refl _ _)]
  exact h.compAt ok _ _ _

theorem Gambit.Right.calm_bead [Fintype D] [Fintype ι] [DecidableEq D] [DecidableEq ι]
    {g : Gambit X.F (D × ι)} {w t} (h : g.Right S X.spin w t) :
    g.Calm S X.bead :=
  ⟨h.league_r.stirs.calm_bead, h.league_t.stirs.calm_bead, h.stirs_v.calm_bead⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
