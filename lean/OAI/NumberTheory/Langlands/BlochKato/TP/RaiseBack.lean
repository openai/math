module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Crew
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.PinWarp

/-!
# Reverse raising

At each level the unary raise has a meromorphic inverse through probes.
We get a pair of matching equations, equivalently equalities with the
fee paid. The reverse also commutes down at common fees.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio Fabric

section

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

namespace Studio.Warp

/-- Composition preserves synchronization if the second (outer) fee increases. -/
theorem Sync.postMono {X Y Z : Warp R D} {K : Set D} {r s : ℕ → D}
    {f : ∀ n, (X.F n).Op (Y.F n) K (r n)} {g : ∀ n, (Y.F n).Op (Z.F n) K (s n)}
    (k : X.Sync Y K f) (l : Y.Sync Z K g) (mono : Monotone s) :
    X.Sync Z K (fun n => (g n).comp (f n)) := by
  apply sync_iff_square.mpr
  intro m n h
  rw [Op.putL_comp,Op.comp_putR]
  refine ((l.square h).compRight (f n)).trans ?_ ?_
  · rw [Op.putR_comp]
    exact (k.square h).compLeft _
  · simpa using (Floating.of_nonpos (G := Z.F m) (K := K) (sub_nonpos.mpr (mono h)))

end Studio.Warp

namespace Studio.Fabric.Probe.OK

variable {F G H : Fabric R D} {e : ℝ →+o D} {a b : ℝ}
  {u : F.Probe G e a} {v : F.Probe H e b}
  (p : u.OK) (q : v.OK)

include p

theorem vp_matches : (u.veil.comp u.peek).Matches (Op.id ..) := by
  rw [p.veil_peek]
  exact (Op.Matches.refl _).pay_left _

theorem pv_matches : (u.peek.comp u.veil).Matches (Op.id ..) :=
  p.symm.vp_matches

variable {f : G.Op H ∅ 0} (h : (v.peek.putR f).Matches u.peek)
include q h

theorem veil_compatible : (f.putL u.veil).Matches v.veil := by
  apply Op.Matches.cancelLeft v.peek q.peek_inj
  rw [← Op.putR_comp]
  have j := (h.compRight u.veil).trans' p.pv_matches
    (by simpa using (F.monic_empty (add_nonneg p.nn p.nn)).floating)
  exact j.trans q.pv_matches.symm (.of_nonpos (sub_nonpos.mpr (add_nonneg p.nn q.nn)))

omit q in
theorem return_left : ((u.veil.comp v.peek).putR f).Matches (Op.id ..) := by
  rw [Op.comp_putR]
  exact (h.compLeft u.veil).trans' p.vp_matches
    (by simpa using (G.monic_empty (add_nonneg p.nn p.nn)).floating)

theorem return_right : (f.putL (u.veil.comp v.peek)).Matches (Op.id ..) := by
  rw [Op.putL_comp]
  exact ((p.veil_compatible q h).compRight v.peek).trans' q.vp_matches
    (by simpa using (H.monic_empty (add_nonneg q.nn q.nn)).floating)

end Studio.Fabric.Probe.OK

end

namespace ENV.Coat

open Local

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I} {T : Staff X I}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
  (O : Coat S T) (x : ℕ) (A C A' C' : ℝ) (m : ℕ)

abbrev backDue : Paint K := O.due x A' C' m + O.due x A C m

theorem backDue_eq :
    O.backDue x A C A' C' m =
      timer p (tack K x) (O.cost A' C' m + O.cost A C m) :=
  (map_add ..).symm

def raiseBack :
    ((T.patch x A' C').F m).Op ((T.patch x A C).F m) ∅ (O.backDue x A C A' C' m) :=
  (O.probe x A C m).veil.comp (O.peek x A' C' m)

namespace Crew

variable {O}
-- Spell the arguments explicitly below.

theorem backDue_nn (c : O.Crew ρ D) (x : ℕ) (A C A' C' : ℝ) (m : ℕ) :
    0 ≤ O.backDue x A C A' C' m :=
  add_nonneg (c.due_nn ..) (c.due_nn ..)

theorem back_sync (c : O.Crew ρ D) (x : ℕ) (A C A' C' : ℝ) :
    (T.patch x A' C').Sync (T.patch x A C) ∅ (O.raiseBack x A C A' C') :=
  (c.ok x A' C').peek.postMono (c.ok x A C).veil (O.due_mono c.pos.le _ _ _)

theorem back_raise (c : O.Crew ρ D) (x : ℕ) {A C A' C' : ℝ} (s : S.Step A C A' C') (m : ℕ) :
    (O.raiseBack x A C A' C' m).putR ((T.raise x A C A' C').op m) =
      (Op.id _ _).pay (c.backDue_nn ..) :=
  ((c.ok x A C).good m).return_left (c.raise x s m) le_rfl _

theorem raise_back (c : O.Crew ρ D) (x : ℕ) {A C A' C' : ℝ} (s : S.Step A C A' C') (m : ℕ) :
    ((T.raise x A C A' C').op m).putL (O.raiseBack x A C A' C' m) =
      (Op.id _ _).pay (c.backDue_nn ..) :=
  ((c.ok x A C).good m).return_right ((c.ok x A' C').good m) (c.raise x s m) le_rfl _

end Crew
end ENV.Coat
end OAI.NumberTheory.Langlands.BlochKato.TP
