module
public import OAI.NumberTheory.HeckeWeil.G.Copies

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil.G

namespace SlotsLA

variable {ι κ : Type*} (V : Type*) [AddCommGroup V] [Module ℚ V]

open scoped Classical in
/-- Let a rational matrix act on vectors with entries in `V`. -/
def expand [Fintype ι] (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) : (ι → V) →ₗ[ℚ] (κ → V) where
  toFun x j := ∑ i, (f (Pi.single i 1) j) • x i
  map_add' := by intro x y; ext; simp [Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    ext j
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ c _

lemma expand_apply [Fintype ι] [d : DecidableEq ι] (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ))
    (x : ι → V) (j : κ) :
    expand V f x j = ∑ i, (f (Pi.single i 1) j) • x i := by
  cases Subsingleton.elim d (Classical.typeDecidableEq ι)
  rfl

/-- Slot permutation, between possibly different indexing types. -/
def relabel (e : ι ≃ κ) : (ι → V) ≃ₗ[ℚ] (κ → V) :=
  LinearEquiv.piCongrLeft' ℚ (fun _ => V) e

@[simp]
lemma relabel_apply (e : ι ≃ κ) (x : ι → V) (j : κ) :
    relabel V e x j = x (e.symm j) := rfl

/-- External direct sum of subspaces on slots. -/
def striped (x : ι → Submodule ℚ (κ → V)) : Submodule ℚ (ι × κ → V) where
  carrier := {a | ∀ i, (fun j => a (i,j)) ∈ x i}
  zero_mem' i := (x i).zero_mem
  add_mem' ha hb i := (x i).add_mem (ha i) (hb i)
  smul_mem' c _ ha i := (x i).smul_mem c (ha i)

@[simp]
lemma mem_striped (x : ι → Submodule ℚ (κ → V)) (a : ι × κ → V) :
    a ∈ striped V x ↔ ∀ i, (fun j => a (i,j)) ∈ x i := Iff.rfl

end SlotsLA

/-- Minimal slot operations considered for windows.
`stack K I` packs K blocks of width I into a block on K × I. -/
structure Cell (Pt : Slots → Type*) where
  stack (K I : Slots) : (K → Pt I) → Pt (K.prod I)
  perm (I J : Slots) : (I ≃ J) → Pt I → Pt J
  mix (I : Slots) : I.GLQ → Pt I → Pt I

namespace Cell

variable {Pt : Slots → Type*} (c : Cell Pt) [∀ I, Lattice (Pt I)]
  (lo hi : ∀ I, Pt I)

/-- Concrete **cover** of a cell window. The relation respects the endpoints,
operations and lattice, with functionality from concrete subspaces.
Universes flexible, but `Win` below uses vectors in Type 1. -/
structure Cover (V : Type*) [AddCommGroup V] [Module ℚ V] where
  rel {I} : Pt I → Submodule ℚ (I → V) → Prop
  total {I} (x : Pt I) : lo I ≤ x → x ≤ hi I → ∃ B, rel x B
  uniq {I} {x y : Pt I} {B} : rel x B → rel y B → x = y
  bot (I) : rel (lo I) ⊥
  top (I) : rel (hi I) ⊤
  inf {I} {x y : Pt I} {B D} : rel x B → rel y D → rel (x ⊓ y) (B ⊓ D)
  sup {I} {x y : Pt I} {B D} : rel x B → rel y D → rel (x ⊔ y) (B ⊔ D)
  stack (K I : Slots) {x : K → Pt I} {B} : (∀ i, rel (x i) (B i)) →
    rel (c.stack K I x) (SlotsLA.striped V B)
  perm (I J : Slots) (e : I ≃ J) {x B} : rel x B →
    rel (c.perm I J e x) (B.map (SlotsLA.relabel V e).toLinearMap)
  mix (I : Slots) (g : I.GLQ) {x B} : rel x B →
    rel (c.mix I g x) (B.map (SlotsLA.expand V g.toLinearMap))

/-- Window identities via a cover by concrete subspaces. -/
def Win : Prop :=
  ∃ (V : Type 1) (_ : AddCommGroup V) (_ : Module ℚ V),
    Nonempty (c.Cover lo hi V)

theorem win_of_cover (V : Type 1) [AddCommGroup V] [Module ℚ V]
    (d : c.Cover lo hi V) : c.Win lo hi :=
  ⟨V, _, _, ⟨d⟩⟩

namespace Cover

variable {c lo hi}
  {V : Type*} [AddCommGroup V] [Module ℚ V]
  (d : c.Cover lo hi V)

/-- Inequality transfer. -/
theorem le {I} {x y : Pt I} {B D} (hx : d.rel x B) (hy : d.rel y D)
    (h : B ≤ D) : x ≤ y := by
  have := d.inf hx hy
  rw [inf_eq_left.mpr h] at this
  exact inf_eq_left.mp (d.uniq this hx)

theorem bounds {I} {x : Pt I} {B} (hx : d.rel x B) : lo I ≤ x ∧ x ≤ hi I :=
  ⟨d.le (d.bot _) hx bot_le, d.le hx (d.top _) le_top⟩

end Cover
end Cell
end OAI.NumberTheory.BSD.RADCOM.C02
