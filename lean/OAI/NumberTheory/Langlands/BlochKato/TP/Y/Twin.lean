module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Fan

/-!
# The rectangular slot kernel
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad

/-- Vanishing kernel for a pair of decrements. -/
def twin {U L : Type} [Sub U] [Max L] (W : U → L) (d a b : U) : L :=
  W (d - a) ⊔ W (d - b)

lemma twin_comm {U L : Type} [Sub U] [SemilatticeSup L] (W : U → L) (d a b : U) :
    twin W d a b = twin W d b a :=
  sup_comm ..

namespace Dock

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

variable [IsOrderedAddMonoid P]
variable {A : Chart P} {w : Widths} {E : Point}
variable {G : Type} [AddCommGroup G] [Module E.R G]
variable {W : Cost P → Submodule E.R G} {c : ℝ} (H : Dock A w E W c)

include H

variable {x y : ℕ} {d : Cost P}
variable {p q a : P}

lemma twin_mono {d' u v u' v' : Cost P} (hd : d ≤ d') (hu : u' ≤ u) (hv : v' ≤ v) :
    twin W d u v ≤ twin W d' u' v' :=
  sup_le_sup (H.mono (sub_le_sub hd hu)) (H.mono (sub_le_sub hd hv))

lemma twin_le (hp : 0 ≤ p) (hq : 0 ≤ q) :
    twin W d (poi x p) (poi y q) ≤ W d :=
  sup_le (H.cut hp) (H.cut hq)

/-- Slot agrees under away growth of one active axis. -/
lemma twin_pull (hne : x ≠ y) (hp : Apart p a) (hq : 0 ≤ q)
    (hw : A.width p ≤ A.wide w (.inl x) d) :
    W d ⊓ twin W (d + poi x a) (poi x p) (poi y q) ≤ twin W d (poi x p) (poi y q) := by
  rintro z ⟨hz, ht⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp ht
  have hw' : A.width p ≤ A.wide w (.inl x) (d - poi y q) := by
    rwa [wide_sub_ne _ _ _ hne]
  rw [add_sub_right_comm] at hv
  obtain ⟨v, hv', t, ht', rfl⟩ := Submodule.mem_sup.mp (H.stair hp hw' hv)
  rw [← add_sub_right_comm, sub_right_comm] at ht'
  rw [add_comm v t, ← add_assoc] at hz ⊢
  refine Submodule.add_mem_sup ?_ hv'
  rw [← H.pull hp]
  exact ⟨by simpa using sub_mem hz (H.cut hq hv'), add_mem hu (H.cut hq ht')⟩

variable {ι : Type} [Fintype ι]

lemma twin_gather (hne : x ≠ y) {p : ι → P} (hp : Fan p)
    (hw : A.width (∑ i, p i) ≤ A.wide w (.inl x) d)
    (hq : 0 ≤ q) {z : G} (hz : z ∈ W d)
    (h : ∀ i, z ∈ twin W d (poi x (p i)) (poi y q)) :
    z ∈ twin W d (poi x (∑ i, p i)) (poi y q) := by
  choose u hu v hv he using fun i => Submodule.mem_sup.mp (h i)
  have hw' : A.width (∑ i, p i) ≤ A.wide w (.inl x) (d - poi y q) := by
    rwa [wide_sub_ne _ _ _ hne]
  obtain ⟨a, ha, fit⟩ := H.assemble hp hw' hv
  rw [← sub_add_cancel z a]
  refine Submodule.add_mem_sup (H.gather hp _ (sub_mem hz (H.cut hq ha)) ?_) ha
  intro i
  rw [← he i, add_sub_assoc]
  have hai := fit i
  rw [sub_right_comm] at hai
  exact add_mem (hu i) (H.cut hq hai)

variable {κ : Type} [Fintype κ]

lemma twin_assemble {p : ι → P} {q : κ → P} (hp : Fan p) (hq : Fan q)
    (hx : A.width (∑ i, p i) ≤ A.wide w (.inl x) d)
    (hy : A.width (∑ j, q j) ≤ A.wide w (.inl y) d)
    {z : ι → κ → G} (hz : ∀ i j, z i j ∈ W d) :
    ∃ u ∈ W d, ∀ i j, z i j - u ∈ twin W d (poi x (p i)) (poi y (q j)) := by
  choose v hv fit using fun i => H.assemble hq hy (hz i)
  obtain ⟨u, hu, h⟩ := H.assemble hp hx hv
  refine ⟨u, hu, fun i j => ?_⟩
  rw [← sub_add_sub_cancel (z i j) (v i) u, add_comm]
  exact Submodule.add_mem_sup (h i) (fit i j)

lemma twin_equalizer (hne : x ≠ y) {p : ι → P} {q : κ → P} (hp : Fan p) (hq : Fan q)
    (hx : A.width (∑ i, p i) ≤ A.wide w (.inl x) d)
    (hy : A.width (∑ j, q j) ≤ A.wide w (.inl y) d)
    {z : G} (hz : z ∈ W d)
    (h : ∀ i j, z ∈ twin W d (poi x (p i)) (poi y (q j))) :
    z ∈ twin W d (poi x (∑ i, p i)) (poi y (∑ j, q j)) := by
  apply H.twin_gather hne hp hx hq.nn hz
  intro i
  rw [twin_comm]
  apply H.twin_gather hne.symm hq hy (hp.nonneg _) hz
  intro j
  rw [twin_comm]
  exact h i j

end Dock

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
