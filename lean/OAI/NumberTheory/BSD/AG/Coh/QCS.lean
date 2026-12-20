module
public import OAI.NumberTheory.BSD.AG.Coh.Over
public import OAI.NumberTheory.BSD.AG.Coh.Cover
public import OAI.NumberTheory.BSD.AG.QC.Defs
public import Mathlib.RingTheory.Flat.Basic
import OAI.NumberTheory.BSD.AG.Coh.AffineStep
import OAI.NumberTheory.BSD.AG.Coh.BCGlue
import OAI.NumberTheory.BSD.AG.Coh.Restrict
import OAI.NumberTheory.BSD.AG.Coh.BCRingPush
import OAI.NumberTheory.BSD.AG.Coh.BC
import OAI.NumberTheory.BSD.AG.Coh.ProductBC
import OAI.NumberTheory.BSD.AG.Space.Induction
import OAI.NumberTheory.BSD.AG.QC.Affine

/-!
# Cohomology on QCS spaces

The affine QC theory supplies the input to `AffineStep`, giving affine
vanishing. Then finite affine induction and Mayer–Vietoris give the
cohomological bound, affine pushforward isomorphism, and flat base
change isomorphism.
-/

namespace OAI.NumberTheory.BSD.AG.Sh

open Function

variable {X Y : Space} {M : Sh X} {N : Sh Y} {f : Hom Y X} {φ : Map f M N}

private theorem affineΓ : AffineΓ := fun h k ↦ k.bc h

public theorem QC.acyclic [Affine X] (h : M.QC) : M.Acyclic :=
  affineΓ.acyclic h

/-- Vanishing starting at the number of opens in an affine cover. -/
public theorem QC.van_cover [QCS X] (h : M.QC) {d : ℕ} (cover : QCS.CoverNum X d)
    {n : ℕ} (hn : d ≤ n) : Subsingleton (M.H n) := by
  induction d generalizing n X with
  | zero => exact H_of_empty cover.empty _
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨U,V,cov,u,v,i,cv,ci⟩ := cover.split
      exact (M.mv cov).van ((h.restrict U).acyclic n)
        (ih (h.restrict _) cv (by omega)) (ih (h.restrict _) ci (by omega))

private theorem cov_pre (f : Hom Y X) {U V : Open X} (cov : ∀ x, x ∈ U ∨ x ∈ V) :
    ∀ y, y ∈ f.pre U ∨ y ∈ f.pre V := fun y ↦ cov (f.point y)

private theorem sq (φ : Map f M N) (U : Open X) :
    Square (M.toRestrict U) φ (φ.restrict U) (N.toRestrict (f.pre U)) :=
  ⟨rfl,congrFun (congrArg Map.act (φ.restrict_toRestrict U))⟩

private theorem push_aff [Affine X] (h : φ.IsPush) (hf : f.IsAff) (hN : N.QC) :
    ∀ n, Bijective (φ.H n) := by
  have := hf.affine
  rintro (_|n)
  · exact h.Γ
  · exact ⟨fun _ _ _ ↦ ((h.qc hN).acyclic n).elim _ _,fun _ ↦ ⟨0,(hN.acyclic n).elim _ _⟩⟩

public theorem Map.IsPush.bijective_H [QCS X] (h : φ.IsPush) (hf : f.IsAff) (hN : N.QC) :
    ∀ n, Function.Bijective (φ.H n) := by
  obtain ⟨d,c⟩ := QCS.exists_coverNum X
  induction d generalizing X Y with
  | zero => have := Affine.of_void c.empty; exact push_aff h hf hN
  | succ d ih =>
    obtain ⟨U,V,e,u,v,i,a,b⟩ := c.split
    exact (M.mv e).bijective (N.mv (cov_pre f e)) (sq φ U) (sq φ V)
      (cres_natural inf_le_left (sq φ (U ⊓ V)) (sq φ U))
      (cres_natural inf_le_right (sq φ (U ⊓ V)) (sq φ V))
      (push_aff (h.restrict _) (hf.restrict _) (hN.restrict _))
      (ih (h.restrict V) (hf.restrict _) (hN.restrict _) a)
      (ih (h.restrict (U ⊓ V)) (hf.restrict _) (hN.restrict _) b)

variable {A B : Type} [CommRing A] [CommRing B] [Over A X] [Over B Y]

public theorem Map.IsPull.bc_H_affine [Affine X] {σ : A →+* B}
    (h : φ.IsPull) (hf : f.CartOver σ) (hM : M.QC) : ∀ n, BC (φ.HBase hf.overMap n) := by
  have := hf.affine_of_affine
  rintro (_|n)
  · have p : RingPush (algebraMap A (O X)) σ f.reg (algebraMap B (O Y)) := hf.ringPush_bc
    exact (p.bc_restrict_iff φ.Γ (φ.HBase hf.overMap 0) (fun _ ↦ rfl)).mp (h.bc hM)
  · exact BC.of_subsingleton (hM.acyclic n) ((hM.pull h).acyclic n)

public theorem Map.IsPull.bc_H_flat [QCS X] [Algebra A B] [Module.Flat A B]
    (h : φ.IsPull) (hf : f.CartOver (algebraMap A B)) (hM : M.QC) :
    ∀ n, BC (φ.HBase hf.overMap n) := by
  obtain ⟨d,c⟩ := QCS.exists_coverNum X
  induction d generalizing X Y with
  | zero => have := Affine.of_void c.empty; exact h.bc_H_affine hf hM
  | succ d ih =>
    obtain ⟨U,V,e,u,v,i,a,b⟩ := c.split
    exact (M.mv e).bc (N.mv (cov_pre f e))
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (sq φ U) (sq φ V)
      (cres_natural inf_le_left (sq φ (U ⊓ V)) (sq φ U))
      (cres_natural inf_le_right (sq φ (U ⊓ V)) (sq φ V))
      hf.overMap (hf.restrict U).overMap (hf.restrict V).overMap
      (hf.restrict (U ⊓ V)).overMap
      ((h.restrict U).bc_H_affine (hf.restrict _) (hM.restrict _))
      (ih (h.restrict V) (hf.restrict _) (hM.restrict _) a)
      (ih (h.restrict (U ⊓ V)) (hf.restrict _) (hM.restrict _) b)

end OAI.NumberTheory.BSD.AG.Sh
