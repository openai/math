module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.ShLattice
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.CellTrace
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Tame
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Selmer

/-!
# Tame torsion as a lattice

"Tame" here refers to the coefficient sheaves having Kummer properties
(see `Elle.Top`); no tameness at infinity assumed.

We also supply data identifying the geometric compact-support model
and the fixed fibers for the cellular trace formula.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Elle La Sel

variable {p ℓ : ℕ} [Fact p.Prime]

section

variable {S : Site} (F : AbSh S)

def down {n m} (h : n ≤ m) : (F.torsion (ℓ^m)).Hom (F.torsion (ℓ^n)) :=
  (ℓ^(m-n) • AbSh.Hom.id F).restrict
    (ℓ^m • AbSh.Hom.id F).kernel_open (ℓ^n • AbSh.Hom.id F).kernel_open fun _ a ha => by
      change ℓ^n • ℓ^(m-n) • a = 0
      rw [← mul_smul, ← pow_add, Nat.add_sub_of_le h]
      exact ha

lemma down_val {n m} (h : n ≤ m) (x) (a) :
    ((down (ℓ := ℓ) F h).app x a).1 = ℓ^(m-n) • a.1 := rfl

def up {n m} (h : n ≤ m) : (F.torsion (ℓ^n)).Hom (F.torsion (ℓ^m)) :=
  (AbSh.Hom.id F).restrict
    (ℓ^n • AbSh.Hom.id F).kernel_open (ℓ^m • AbSh.Hom.id F).kernel_open fun _ a ha => by
      change ℓ^n • a = 0 at ha
      change ℓ^m • a = 0
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [pow_add, mul_smul, ha, smul_zero]

private lemma ses (n m)
    (surj : ∀ x, Function.Surjective fun a : F.stalk x => ℓ^n • a) :
    AbSh.ShortExact (up (ℓ := ℓ) F (Nat.le_add_right n m))
      (down F (Nat.le_add_left m n)) where
  inj _ _ _ h := Subtype.ext (by have := congrArg Subtype.val h; exact this)
  exact x a := by
    rw [Subtype.ext_iff, down_val, Nat.add_sub_cancel]
    exact ⟨fun h => ⟨⟨a.1, h⟩, rfl⟩, by rintro ⟨b, rfl⟩; exact b.2⟩
  surj x b := by
    obtain ⟨v, h⟩ := surj x b.1
    beta_reduce at h
    refine ⟨⟨v, ?_⟩, Subtype.ext ?_⟩
    · change ℓ^(n+m) • v = 0
      rw [pow_add, mul_comm, mul_smul, h]; exact b.2
    · rw [down_val, Nat.add_sub_cancel]; exact h

end

variable {A : AGp (Sp (G p))}

def Ready (A : AGp (Sp (G p))) (ℓ : ℕ) := ∀ n, Tame A (ℓ^n)

lemma ready [Fact ℓ.Prime] [TameTheory] (ne : ℓ ≠ p) (h : A.AbVar) : Ready A ℓ :=
  fun n => TameTheory.abVar h (((Nat.coprime_primes Fact.out Fact.out).mpr ne.symm).pow_right n)

namespace Ready

variable (h : Ready A ℓ)

/-- Lattice of torsion points. -/
abbrev lattice (h : Ready A ℓ) : ShLattice (EtSite (Sp (G p))) ℓ where
  F n := A.pocket.U.torsion (ℓ^n)
  lisse n := ⟨(h n).lisse, fun _ a => Subtype.ext a.2⟩
  map := down A.pocket.U
  id := AbSh.Hom.app_injective (funext fun x => AddMonoidHom.ext fun a => Subtype.ext (by
    rw [down_val, tsub_self, pow_zero, one_smul]; rfl))
  comp le le' := AbSh.Hom.app_injective (funext fun x => AddMonoidHom.ext fun a => Subtype.ext (by
    change ((down _ le).app x ((down _ le').app x a)).1 = _
    rw [down_val, down_val, down_val, ← mul_smul, ← pow_add]; congr 2; omega))
  ses n m := by
    refine ⟨_, ses _ n m ((h n).surjective _), ?_⟩
    refine AbSh.Hom.app_injective (funext fun x => AddMonoidHom.ext fun a => Subtype.ext ?_)
    change ((down _ (Nat.le_add_right n m)).app x a).1 = _
    rw [down_val, Nat.add_sub_cancel_left]
    rfl

/-- Compact model for the lattice. -/
lemma compact (n : ℕ) : CompactModel (h.lattice.F n)
    (A.pocketG.torsion (ℓ^n)) (A.pocketFrob.torsion (ℓ^n))
    (A.pocketBase.U.torsion (ℓ^n)) where
  base := rfl
  pull := (h n).torsion_bijective _ (Category.comp_id _)
  baseF := rfl
  comp := congrArg (fun f => f.U.torsion (ℓ^n)) A.pocketFrob_comp_pocketBase
  pulling := (h n).pulls_geo
  baseL _ := rfl

/-- Fixed fiber model for the lattice. -/
abbrev fiber (h : Ready A ℓ) (n) {r} (x : Fix p r) : FiberModel (h.lattice.F n) x where
  fiber := (A.et x.val.hom).torsion (ℓ^n)
  i := (A.etPull _ (Category.comp_id x.val.hom)).torsion (ℓ^n)
  F := (A.etPull _ (congrArg Scheme.pt.hom x.property)).torsion (ℓ^n)
  base := rfl
  pull := (h n).torsion_bijective _ (Category.comp_id _)
  baseF := rfl
  comp := by
    rw [← AbSh.Arrow.comp_torsion, A.etPull_comp]
    congr 1
    exact A.etPull_congr _ _ (congrArg Scheme.pt.hom x.property)

end Ready
end OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell
