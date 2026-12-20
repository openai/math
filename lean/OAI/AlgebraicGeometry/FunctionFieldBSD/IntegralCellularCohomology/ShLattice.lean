module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.Lattice
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Obs

/-!
# Lisse lattices and adic observables

Presenting a lisse lattice by finite-level coefficient sequences.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

open OAI.NumberTheory.Transcendence Deep

structure ShLattice (S : Site) (ℓ : ℕ) where
  F : ℕ → AbSh.{_,0} S
  lisse (n) : LisseMod (ℓ^n) (F n)
  map {n m} : n ≤ m → (F m).Hom (F n)
  id {n} : map (le_refl n) = .id _
  comp {n m k} (h : n ≤ m) (g : m ≤ k) : (map h).comp (map g) = map (h.trans g)
  ses (n m) : ∃ i : (F n).Hom (F (n+m)),
    AbSh.ShortExact i (map (Nat.le_add_left ..)) ∧
    i.comp (map (Nat.le_add_right ..)) = ℓ^m • AbSh.Hom.id _

namespace ShLattice

variable {S : Site} {ℓ : ℕ} [Fact ℓ.Prime] (L : ShLattice S ℓ)

omit [Fact ℓ.Prime] in
lemma kill (n : ℕ) : ℓ^n • AbSh.Hom.id (L.F n) = 0 :=
  AbSh.Hom.app_injective (funext fun x => AddMonoidHom.ext ((L.lisse n).kill x))

omit [Fact ℓ.Prime] in
lemma kill_obs (D : Obs S) (n : ℕ) : Kill (ℓ^n) (D.obj (L.F n)) := by
  have e := congrArg D.map (L.kill n)
  rw [map_zero, map_nsmul, D.id] at e
  exact DFunLike.congr_fun e

omit [Fact ℓ.Prime] in
lemma lisse_of_le {n m} (le : n ≤ m) : LisseMod (ℓ^m) (L.F n) :=
  ⟨(L.lisse n).lisse, fun x => ((L.lisse n).kill x).of_dvd (pow_dvd_pow _ le)⟩

/-- Observing levelwise. -/
abbrev tower (D : Obs S) : ATower ℓ where
  X n := D.obj (L.F n)
  moduleInst n := torsionModule (L.kill_obs D n)
  kill := L.kill_obs D
  map h := D.map (L.map h)
  map_self _ := by rw [L.id, D.id]; rfl
  map_map h g _ := by rw [← AddMonoidHom.comp_apply, ← D.comp, L.comp]

def phi (D : Obs S) : (L.tower D).Hom (L.tower D) where
  f n := D.phi (L.F n)
  comm _ x := (D.comm _ x).symm

/-- Exact observation produces a lattice. -/
lemma lattice {D : Obs S} (good : ∀ n, D.Good (ℓ^n)) : (L.tower D).IsLattice := by
  have : ∀ n, Finite (L.tower D n) := fun n => (good n).finite (L.lisse n)
  apply ATower.IsLattice.of_ses
  intro n m
  obtain ⟨i, ses, scale⟩ := L.ses n m
  obtain ⟨inj, ex, surj⟩ := (good (n+m)).ses
    (L.lisse_of_le (Nat.le_add_right ..)) (L.lisse _) (L.lisse_of_le (Nat.le_add_left ..)) ses
  refine ⟨D.map i, inj, ex, surj, ?_⟩
  have e := congrArg D.map scale
  rw [D.comp, map_nsmul, D.id] at e
  exact DFunLike.congr_fun e

lemma localFree (n : ℕ) : LocalFree (ℓ^n) (L.F n) := by
  refine ⟨(L.lisse n).lisse, fun x => ?_⟩
  let D : Obs S :=
    { obj := fun A => A.stalk x
      map := ⟨⟨fun f => f.app x, rfl⟩, fun _ _ => rfl⟩
      id := rfl
      comp := fun _ _ => rfl
      phi := fun _ => .id _
      comm := fun _ _ => rfl }
  have good (k) : D.Good (ℓ^k) := {
    finite h := h.lisse.finite x
    ses _ _ _ _ _ e := ⟨e.inj x, e.exact x, e.surj x⟩ }
  exact (L.lattice good).zfree n

end ShLattice
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
