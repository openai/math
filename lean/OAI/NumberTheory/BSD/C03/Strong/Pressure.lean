module

public import OAI.NumberTheory.BSD.C03.Strong.Defs
public import OAI.NumberTheory.BSD.C03.Strong.Sat

/-!
# Pressure preservation for arithmetic maps
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Map

variable {A A' A'' : AC} (F : Map A A')

namespace Link

variable {F} {X : A.Bundle} {x : A'.Bundle} (l : F.Link X x)

theorem cost [F.G.Vol] (p : Penalty X.Cut) (U : X.Cut) :
    (p.push l.fiber.cut).cost (l.fiber.cut U) = p.cost U := by
  rw [Penalty.push_cost]
  exact p.sum_congr fun _ _ => l.fiber.gap_cut _ _

theorem pressure_le [F.G.Vol] [F.PresDegree] (t : ℝ) (p : Penalty X.Cut) :
    X.D.pressure t p ≤ x.D.pressure t (p.push l.fiber.cut) := by
  apply X.D.pressure_le
  intro U h
  simpa only [Bundle.d_D, l.price_of_good h, l.fiber.len_cut, l.cost] using
    x.D.le_pressure (l.good h) t (p.push l.fiber.cut)

theorem pressure_change {y} (m : F.Link X y) (t : ℝ) (p : Penalty X.Cut) :
    x.D.pressure t (p.push l.fiber.cut) = y.D.pressure t (p.push m.fiber.cut) := by
  apply le_antisymm
  · simpa only [Penalty.push_push, relink_cut, id_cut, change_cut] using
      ((id x).relink (l.change m)).pressure_le t (p.push l.fiber.cut)
  · simpa only [Penalty.push_push, relink_cut, id_cut, change_cut] using
      ((id y).relink (m.change l)).pressure_le t (p.push m.fiber.cut)

end Link

theorem presTilt_of_exists (h : ∀ (X : A.Bundle) (t : ℝ) (p : Penalty X.Cut),
    ∃ (x : A'.Bundle) (l : F.Link X x),
      x.D.pressure t (p.push l.fiber.cut) = X.D.pressure t p) :
    F.PresTilt where
  pressure {X} {_} l t p := by
    obtain ⟨_, m, e⟩ := h X t p
    exact (l.pressure_change m t p).trans e

instance : (id A).PresTilt := by
  apply presTilt_of_exists
  intro X t p
  refine ⟨_, Link.id X, ?_⟩
  rw [show (Link.id X).fiber.cut = fun U => U from funext Link.id_cut, Penalty.push_id']

instance (H : Map A' A'') [F.PresTilt] [H.PresTilt] : (H.comp F).PresTilt := by
  apply presTilt_of_exists
  intro X t p
  let l := F.root X
  let k := H.root (F.bundle X)
  refine ⟨_, k.comp l, ?_⟩
  rw [funext (k.comp_cut l), ← Penalty.push_push, k.pressure, l.pressure]

namespace Link

variable {F} {X : A.Bundle} {x : A'.Bundle} [F.PresTilt] (l : F.Link X x)
include l

theorem penalize_call (p : Penalty X.Cut) :
    (x.D.penalize (p.push l.fiber.cut)).call = (X.D.penalize p).call := by
  funext t
  simpa only [BSD.Degree.pressure, neg_neg] using l.pressure (-t) p

theorem call_eq : x.call = X.call := by
  simpa using l.penalize_call 0

variable {s : ℝ}

theorem slopesLE_iff : x.SlopesLE s ↔ X.SlopesLE s := by
  rw [Bundle.SlopesLE, Bundle.SlopesLE, l.call_eq]

variable [F.G.Vol] [F.PresDegree]

theorem put_eq : x.put = X.put := by
  funext t
  rw [x.put_eq, X.put_eq, l.call_eq, l.mass_eq, l.rank_eq]

theorem slopesGE_iff : x.SlopesGE s ↔ X.SlopesGE s := by
  rw [Bundle.SlopesGE, Bundle.SlopesGE, l.put_eq]

theorem semistable_iff : x.Semistable s ↔ X.Semistable s := by
  rw [x.semistable_iff_slopes, X.semistable_iff_slopes, l.slopesLE_iff, l.slopesGE_iff]

theorem neutral_iff : x.Neutral ↔ X.Neutral := l.semistable_iff

end Link

end OAI.NumberTheory.BSD.AC.Map
