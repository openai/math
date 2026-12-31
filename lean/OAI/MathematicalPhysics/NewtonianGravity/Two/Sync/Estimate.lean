module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Spec

/-!
# Estimates on a finite compiled path: interface

The hypothesis on the tables is `Root`: analytic and symplectic
on patch neighborhoods, with small errors measured in a finite number
of derivatives. Only uses a single level.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Sync

open Renewal Set Metric

variable {d : ℕ} {m : Machine d}

/-- Start at the beginning, or (if `b`) at the end; read coordinates at
the prefix `u` of `l`. -/
def probe (l : List m.Edge) (b : Bool) (u : List m.Edge) (T : Table m) : PC d ≃ PC d :=
  if b then (run T.act l).symm.trans (run T.act u) else run T.act u

def src (K : Set (PC d)) (w : Word d) (b : Bool) : Set (PC d) :=
  if b then w.act '' K else K

/-- Successful traversal of the compiled path and uniform estimates
for all prefixes on slightly enlarged sets. -/
structure Reads (l : List m.Edge) (K : Set (PC d)) (w : Word d)
    (k : ℕ) (ε C : ℝ) : Prop where
  disk {T : Table m} : Root T (k+1) ε →
    ∀ b x, x ∈ cthickening ε (src K w b) → ∀ u, u <+: l →
      probe l b u T x ∈ ball 0 m.radius
  strict {T : Table m} : Root T (k+1) ε →
    ∀ b x, x ∈ cthickening ε (src K w b) → ∀ u e, u ++ [e] <+: l →
      probe l b u T x ∈ interior e.K ∧ T e (probe l b u T x) ∈ interior e.K
  conformal {T : Table m} : Root T (k+1) ε →
    ∀ b u, u <+: l → Conformal (probe l b u T) (cthickening ε (src K w b)) 1
  bound {T : Table m} : Root T (k+1) ε →
    ∀ b x, x ∈ cthickening ε (src K w b) → ∀ u, u <+: l →
      CBound (k+1) (probe l b u T) x C
  compare {T U : Table m} {δ : ℝ} :
    Root T (k+1) ε → Root U (k+1) ε → 0 < δ → T.Close U k δ →
    ∀ b x, x ∈ cthickening ε (src K w b) → ∀ u, u <+: l →
      CBound k (⇑(probe l b u T) - ⇑(probe l b u U)) x (C * δ)

/-- Estimates for reading any compiled path. -/
def Estimate : Prop :=
  ∀ {d} {m : Machine d} (_ : m.Regular)
    {p q : m.Phase} {l : List m.Edge} {K : Set (PC d)} {w : Word d},
    IsCompact K → Realizes p q l K w →
      ∀ k, ∃ ε > 0, ∃ C > 0, Reads l K w k ε C

/-! ## Some identities -/

variable (l u : List m.Edge) (T : Table m)

@[simp] theorem probe_false : probe l false u T = run T.act u := rfl
@[simp] theorem probe_true_nil : probe l true [] T = (run T.act l).symm := rfl
@[simp] theorem probe_true_all : probe l true l T = Equiv.refl _ :=
  Equiv.symm_trans_self _

theorem probe_true_split (v : List m.Edge) :
    probe (u ++ v) true u T = (run T.act v).symm := by
  unfold probe
  rw [ite_eq_left rfl, run_append, Equiv.symm_trans, Equiv.trans_assoc, Equiv.symm_trans_self]
  rfl

theorem probe_append (b) (v : List m.Edge) :
    probe l b (u ++ v) T = (probe l b u T).trans (run T.act v) := by
  unfold probe
  rw [run_append]
  split <;> rfl

variable {l}
variable {p q : m.Phase} {K : Set (PC d)} {w : Word d}

theorem Realizes.run_nominal (h : Realizes p q l K w) :
    run (Table.act nominal) l = w.equiv :=
  h.equiv

/-- We can enlarge the compact source when planning estimates. -/
theorem Realizes.thickening (h : Realizes p q l K w) (he : Estimate)
    (hm : m.Regular) (hk : IsCompact K) :
    ∃ ε > 0, Realizes p q l (cthickening ε K) w := by
  obtain ⟨ε, hε, C, _, hr⟩ := he hm hk h 0
  refine ⟨ε, hε, h.trail, h.nonempty, ?_, h.equiv, h.K⟩
  intro z hz a e b hsplit
  have hpref : a ++ [e] <+: l := ⟨b, by rw [hsplit, List.append_assoc]; rfl⟩
  exact (hr.strict (root_nominal hε.le) false z hz a e hpref).1

end OAI.MathematicalPhysics.NewtonianGravity.Two.Sync
