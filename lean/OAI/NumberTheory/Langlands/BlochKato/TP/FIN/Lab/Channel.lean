module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Terminal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Fit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.WarpCap

/-!
# Wiring up caps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Studio Local BKF
open scoped LiftChain

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R] {U : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime]

structure Channel (U : Warp R (Paint K)) (p : ℕ) [Fact p.Prime] where
  x : ℕ
  k : Set (Paint K)
  a : Paint K

namespace Channel

variable (c q : Channel U p)

abbrev axis := timer p (tack K c.x)

abbrev line : LiftChain R := U.cap [c.axis] c.k c.a
abbrev signal := node p c.line

abbrev Sees (y : ℕ) :=
  ∀ n, (U.F n).CapSeen (timer p (tack K y)) [c.axis] c.k c.a

lemma sees : c.Sees c.x :=
  fun _ => Fabric.capSeen_of_mem _ (by exact List.mem_cons_self)

abbrev To :=
  ∀ n, (U.F n).CapTo [c.axis] c.k c.a [q.axis] q.k q.a

variable {c q} {r s : Channel U p}

abbrev chain (i : c.To q) : c.line ⟶l q.line := U.capMap i
abbrev wire (i : c.To q) : c.signal →ₗ[R] q.signal := port p (chain i)

lemma To.trans (i : c.To q) (j : q.To r) : c.To r :=
  fun _ => (i _).trans (j _)

lemma connect (c q : Channel U p) (x : c.x = q.x) (k : c.k ⊆ q.k)
    (a : c.a ≤ q.a) : c.To q := by
  intro n
  change (U.F n).CapTo [timer p (tack K c.x)] _ _ _ _ _
  rw [x]
  exact ((U.F n).capResTo _ k _).trans ((U.F n).capUpTo _ _ a)

lemma idle (c : Channel U p) : c.To c := connect _ _ rfl le_rfl le_rfl

abbrev booth (U : Warp R (Paint K)) (p : ℕ) [Fact p.Prime]
    (x : ℕ) (a : Paint K) : Channel U p := ⟨x,∅,a⟩

variable (V : Venue p U)

abbrev row (a : Paint K) : Channel U p := ⟨V.x,{V.cut},a⟩
abbrev aisle (a : Paint K) : Channel U p := ⟨V.y,{V.cut},a⟩

lemma listen (h : V.PairGood) (a) : (row V a).Sees V.y :=
  fun n => h.seenR n a

lemma turnIn (h : V.PairGood) (a) : (aisle V a).To (row V a) :=
  fun n => h.to_x n a

lemma turnOut (h : V.PairGood) (a) : (row V a).To (aisle V a) :=
  fun n => h.to_y n a

lemma left {a b} (le : a ≤ b) : (booth U p V.x a).To (row V b) :=
  connect _ _ rfl (Set.empty_subset _) le

lemma right (h : V.PairGood) {a b} (le : a ≤ b) :
    (booth U p V.y a).To (row V b) :=
  (connect (booth U p V.y a) (aisle V b) rfl (Set.empty_subset _) le).trans (turnIn V h _)

variable (U p)

abbrev master := (U.W 0).L p

abbrev entrance := (U.castW ∅ 0).L p

abbrev micIn (x : ℕ) : master U p →ₗ[R] (booth U p x 0).signal :=
  port p (U.slotCap _ ∅ 0) ∘ₗ entrance U p

end Channel

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
