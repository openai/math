module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Option

/-!
# Finite probes for the join criterion

Each hook gives a slot test on the root cell. Measure simultaneous charge
on the two swapped corner cells. The rooted meet (not nullary) makes this
formula natural for mono changes of ambient.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join
noncomputable section

/-- Row labels. One node for each of: root cell, fee coin cell, probe cell,
cells for each slot. -/
inductive Node (H : Type)
  | root | coin | mark
  | hook (h : H)
  deriving DecidableEq

variable {H L : Type}

instance [Finite H] : Finite (Node H) := by
  let f : Option (Option (Option H)) → Node H
    | none => .root
    | some none => .coin
    | some (some none) => .mark
    | some (some (some h)) => .hook h
  refine Finite.of_surjective f ?_
  intro x
  cases x
  · exact ⟨none,rfl⟩
  · exact ⟨some none,rfl⟩
  · exact ⟨some (some none),rfl⟩
  · exact ⟨some (some (some _)),rfl⟩

abbrev Probe (H L : Type) := Node H → Node H → L

namespace Probe

variable [Lattice L]

def corners (w : Probe H L) :=
  w .coin .mark ⊔ w .mark .coin

def slot (w : Probe H L) (h : H) :=
  w (.hook h) .root ⊔ w .root (.hook h)

variable [Fintype H] [OrderTop L]

def veil (w : Probe H L) :=
  w .root .root ⊓ Finset.univ.inf w.slot

def cost [Ranked L] (w : Probe H L) :=
  gap w.corners w.veil

theorem cost_nonneg [Ranked L] (w : Probe H L) :
    0 ≤ w.cost := gap_nonneg ..

theorem le_veil {x : L} {w : Probe H L} :
    x ≤ w.veil ↔ x ≤ w .root .root ∧ ∀ h, x ≤ w.slot h := by
  simp [veil, Finset.le_inf_iff]

variable {M : Type} [Lattice M] [OrderTop M]
  {w : Probe H L} {z : Probe H M}

theorem rel (r : L → M → Prop)
    (sup : ∀ {x y a b}, r x a → r y b → r (x ⊔ y) (a ⊔ b))
    (inf : ∀ {x y a b}, r x a → r y b → r (x ⊓ y) (a ⊓ b))
    (ok : ∀ i j, r (w i j) (z i j)) :
    r w.corners z.corners ∧ r w.veil z.veil := by
  classical
  refine ⟨sup (ok ..) (ok ..), ?_⟩
  unfold veil
  induction (Finset.univ : Finset H) using Finset.induction with
  | empty => simpa using ok .root .root
  | @insert h s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_left_comm, inf_left_comm (z .root _)]
    exact inf (sup (ok ..) (ok ..)) ih

theorem through (f : L → M)
    (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (ok : ∀ i j, f (w i j) = z i j) :
    f w.corners = z.corners ∧ f w.veil = z.veil :=
  rel (fun a b => f a = b)
    (by rintro _ _ _ _ rfl rfl; exact sup ..)
    (by rintro _ _ _ _ rfl rfl; exact inf ..)
    ok

theorem scales [Ranked L] [Ranked M] (f : L → M)
    (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (ok : ∀ i j, f (w i j) = z i j)
    (c : ℝ) (sc : ∀ x, rk (f x) = rk x * c) :
    z.cost = w.cost * c := by
  obtain ⟨h,g⟩ := through f sup inf ok
  rw [cost, cost, gap, gap, ← h, ← g, ← inf, sc, sc, sub_mul]


/-- Componentwise. -/
theorem pointwise {I : Type} {V : I → Type}
    [∀ i, Lattice (V i)] [∀ i, OrderTop (V i)]
    (v : ∀ i, Probe H (V i))
    (f : (∀ i, V i) → L)
    (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (ok : ∀ j k, f (fun i => v i j k) = w j k) :
    f (fun i => (v i).corners) = w.corners ∧
    f (fun i => (v i).veil) = w.veil := by
  let d : Probe H (∀ i, V i) := fun j k i => v i j k
  have h (i : I) : d.corners i = (v i).corners ∧ d.veil i = (v i).veil :=
    through (fun x : ∀ i, V i => x i) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨a,b⟩ := through (w := d) f sup inf ok
  rw [← a, ← b]
  exact ⟨congrArg f (funext fun i => (h i).1.symm), congrArg f (funext fun i => (h i).2.symm)⟩

end Probe
end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join
