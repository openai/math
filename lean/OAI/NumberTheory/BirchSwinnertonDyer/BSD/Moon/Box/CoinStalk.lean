module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Passage.CoinScalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Vm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate.Projects
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.HCohom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ColourCompare

/-!
# Assembly of the top-degree coinvariants result
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open CategoryTheory

namespace Box

variable {p : Nat.Primes} {X Y : Land}

open Plate Passage BSDSpec.Moon BSDSpec.Trace

variable {k K : Type} [Field k] [Countable k] [Field K] [Countable K]
  {η : spec k ⟶ X} {f : X ⟶ spec K}
  {A : Box X} {M : Box (spec K)} {m : ℤ}

private theorem slice_vgal_Hi (p : Nat.Primes) (s : Pin k) (C : Box (spec k))
    (i : ℤ) (σ : Gabs k) (x) :
    Vdg.slice p _ i (vgalN p s C i σ x) =
      Vrat.map p ((C.Hi i).gal s σ).toAddMonoidHom (Vdg.slice p _ i x) := by
  rw [slice_vgal]
  congr 2
  apply AddMonoidHom.ext
  intro y
  apply Subtype.ext
  have e := (C.H.sliceIn i).fly (s.jet s σ) y
  rw [fly_H] at e
  exact e

variable {u : A ⟶ pull f M}

private theorem sliced
    (n : NormalGeneric η.scm)
    (j : AlgebraicClosure K →+* AlgebraicClosure k)
    (hj : j.comp (algebraMap _ _) = (algebraMap _ _).comp (η ≫ f).ring)
    (r : Gabs k →* Gabs K) (hr : ∀ σ x, σ (j x) = j (r σ x))
    (rc : Continuous r) (rs : Function.Surjective r)
    (s : Pin k) (a : Adic p A) (l : A.LE 0)
    (h : Cocart f u m) :
    Displays r (vgalN p s (pull η A) 0) (vgalN p (s.map (η ≫ f) j hj) M m)
      ((h.deg.vm p (η s.pt)).slice 0 m (zero_add m)) := by
  have e := discrete n j hj r hr rc rs s (A.rawSingle_Hi 0) (M.rawSingle_Hi m)
    (HiMap 0 m u) (fun _ d => h.topHi l (zero_add m) d)
  apply (e.vrat ((a.cofin (η s.pt)).subgroup _)).restrict
    (Vdg.slice p _ 0) (Vdg.slice p _ m)
    (slice_vgal_Hi p s (pull η A) 0) (slice_vgal_Hi p _ M m)
  intro x
  refine (h.deg.slice_vm p (η s.pt) 0 m (zero_add m) x).trans ?_
  congr 2
  exact AddMonoidHom.ext fun y => Subtype.ext (val_HiMap h.deg (zero_add m) _ y).symm

variable [Algebra ℚ_[p] ℂ]

private theorem untwisted
    (n : NormalGeneric η.scm)
    (j : AlgebraicClosure K →+* AlgebraicClosure k)
    (hj : j.comp (algebraMap _ _) = (algebraMap _ _).comp (η ≫ f).ring)
    (r : Gabs k →* Gabs K) (hr : ∀ σ x, σ (j x) = j (r σ x))
    (rc : Continuous r) (rs : Function.Surjective r)
    (s : Pin k) (t : Pin K) (a : Adic p A) (l : A.LE 0) (b : Adic p M)
    (h : Cocart f u m) :
    ∃ w : rho s (a.pull η) 0 →ₗ[ℂ] rho t b m,
      Displays r (rho s (a.pull η) 0).ρ (rho t b m).ρ w ∧
      ∀ (z : A ⟶ A) (y : M ⟶ M) (dz : Deg 0 z) (dy : Deg 0 y),
        u ≫ pb f y = z ≫ u →
        w ∘ₗ runAt 0 (dz.vm_graded p (η s.pt)) =
          runAt m (dy.vm_graded p t.pt) ∘ₗ w := by
  let t' := s.map (η ≫ f) j hj
  let g := vfly_graded p (t'.jet t 1) M
  have h₀ := (sliced n j hj r hr rc rs s a l h).post (b' := vgalN p t M m)
    (g.slice m) (g.slice_bijective _ (vfly_pin_bijective ..))
    (fun σ x => Subtype.ext (vgal_pin p t' t M σ x).symm)
  refine ⟨_,h₀.baseChange ℂ, fun z y dz dy e => ?_⟩
  rw [runAt, runAt, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
  apply congrArg
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have sq := congrArg (vm p (η s.pt)) e
  rw [vm_comp, vm_comp, vm_pb] at sq
  exact (congrArg (vfly p (t'.jet t 1) M) (DFunLike.congr_fun sq.symm x.val)).trans
    (vfly_vm p _ _ _)

private theorem displays_projects {G H : Type} [Group G] [Group H]
    {r : G →* H} {V : Rho G} {W : Rho H} {w : V →ₗ[ℂ] W}
    (h : Displays r V.ρ W.ρ w) :
    Moon.Tate.Projects r V W w :=
  ⟨h.equiv, h.onto, h.ker _ fun σ hσ x => Submodule.subset_span ⟨σ,hσ,x,rfl⟩⟩

theorem coinv_main (n : NormalGeneric η.scm)
    (j : AlgebraicClosure K →+* AlgebraicClosure k)
    (hj : j.comp (algebraMap _ _) = (algebraMap _ _).comp (η ≫ f).ring)
    (r : Gabs k →* Gabs K) (hr : ∀ σ x, σ (j x) = j (r σ x))
    (rc : Continuous r) (rs : Function.Surjective r)
    (s : Pin k) (t : Pin K)
    (a : Adic p A) (l : A.LE 0) (b : Adic p M)
    (v : (spec K).Inv p) (d : ℕ)
    {m : ℤ} {u : A ⟶ pull f (twist v d M)}
    (h : Cocart f u m) :
    ∃ w : rho s (a.pull η) 0 →ₗ[ℂ] rho t b m,
      Moon.Tate.Projects r (rho s (a.pull η) 0)
        ((rho t b m).twist (cyclo K p ^ d)) w ∧
      ∀ (z : A ⟶ A) (y : M ⟶ M) (dz : Deg 0 z) (dy : Deg 0 y),
        u ≫ pb f (Tate v d ◁[p] y) = z ≫ u →
        w ∘ₗ runAt 0 (dz.vm_graded p (η s.pt)) =
          runAt m (dy.vm_graded p t.pt) ∘ₗ w := by
  have c := (adic_twist_iff v d b.primary).mpr b
  obtain ⟨w,hw,pw⟩ := untwisted n j hj r hr rc rs s t a l c h
  obtain ⟨e,he,pe⟩ := rho_twist t v d b c m
  refine ⟨e.symm.toLinearMap ∘ₗ w, displays_projects (hw.post _ e.symm.bijective ?_),
    fun z y dz dy eq => ?_⟩
  · intro τ x
    obtain ⟨x,rfl⟩ := e.surjective x
    change e.symm _ = ((rho t b m).twist (cyclo K p ^ d)).ρ τ (e.symm (e x))
    rw [he, map_smul, e.symm_apply_apply, e.symm_apply_apply, zpow_natCast, Rho.rho_twist]
    rfl
  · rw [LinearMap.comp_assoc, pw z _ dz (dy.whiskerLeft p _) eq, ← LinearMap.comp_assoc,
      ← LinearMap.comp_assoc]
    apply congrArg (· ∘ₗ w)
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact e.symm_apply_eq.mpr (pe y dy x)

end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
