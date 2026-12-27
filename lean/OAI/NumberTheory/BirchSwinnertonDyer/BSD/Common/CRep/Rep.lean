module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1

/-!
# Additive and semilinear maps

Equivariant continuous morphisms across change of coefficients. Also their
action on invariants and H1.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

open CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    {M M' : CRep R G} {N N' : CRep S G} {P : CRep T G}
    {σ : R →+* S} {τ : S →+* T}

/-- An equivariant additive continuous map. -/
structure AHom (M : CRep R G) (N : CRep S G) where
  hom : M →+ N
  comm (g : G) (x : M) : hom (M.ρ g x) = N.ρ g (hom x)
  cont : Continuous hom

/-- An equivariant semilinear continuous map. -/
structure SHom (σ : R →+* S) (M : CRep R G) (N : CRep S G) where
  hom : M →ₛₗ[σ] N
  comm (g : G) (x : M) : hom (M.ρ g x) = N.ρ g (hom x)
  cont : Continuous hom


namespace AHom

instance : CoeFun (AHom M N) (fun _ => M → N) := ⟨fun f => f.hom⟩

lemma hom_injective : Function.Injective (hom : AHom M N → _) := by
  rintro ⟨⟩ ⟨⟩ rfl; rfl

@[ext] lemma ext {f g : AHom M N} (h : ∀ x, f x = g x) : f = g :=
  hom_injective (AddMonoidHom.ext h)

@[fun_prop] lemma continuous {X : Type*} [TopologicalSpace X]
    (f : AHom M N) {x : X → M} (hx : Continuous x) :
    Continuous (fun i => f (x i)) := f.cont.comp hx

variable (f : AHom M N)

def res (φ : G' →ₜ* G) : AHom (M.res φ) (N.res φ) :=
  ⟨f.hom, fun g => f.comm (φ g), f.cont⟩

@[simp] lemma res_apply (φ : G' →ₜ* G) (x : M.res φ) : f.res φ x = f x := rfl

def comp (g : AHom N P) (f : AHom M N) : AHom M P :=
  ⟨g.hom.comp f.hom, by simp [f.comm, g.comm], g.cont.comp f.cont⟩

@[simp] lemma comp_apply (g : AHom N P) (x : M) : g.comp f x = g (f x) := rfl

def ab : M.ab ⟶ N.ab := Hom.ofAdd f.hom f.comm f.cont

@[simp] lemma ab_apply (x : M.ab) : f.ab x = f x := rfl

end AHom


namespace SHom

instance : CoeFun (SHom σ M N) (fun _ => M → N) := ⟨fun f => f.hom⟩

lemma hom_injective : Function.Injective (hom : SHom σ M N → _) := by
  rintro ⟨⟩ ⟨⟩ rfl; rfl

@[ext] lemma ext {f g : SHom σ M N} (h : ∀ x, f x = g x) : f = g :=
  hom_injective (LinearMap.ext h)

@[fun_prop] lemma continuous {X : Type*} [TopologicalSpace X]
    (f : SHom σ M N) {x : X → M} (hx : Continuous x) :
    Continuous (fun i => f (x i)) := f.cont.comp hx

variable (f : SHom σ M N)

def res (φ : G' →ₜ* G) : SHom σ (M.res φ) (N.res φ) :=
  ⟨f.hom, fun g => f.comm (φ g), f.cont⟩

@[simp] lemma res_apply (φ : G' →ₜ* G) (x : M.res φ) : f.res φ x = f x := rfl

def comp (g : SHom τ N P) (f : SHom σ M N) : SHom (τ.comp σ) M P :=
  haveI : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  ⟨g.hom.comp f.hom, by simp [f.comm, g.comm], g.cont.comp f.cont⟩

@[simp] lemma comp_apply (g : SHom τ N P) (x : M) : g.comp f x = g (f x) := rfl

def toAHom : AHom M N := ⟨f.hom.toAddMonoidHom, f.comm, f.cont⟩

@[simp] lemma toAHom_apply (x : M) : f.toAHom x = f x := rfl

end SHom


def Hom.toSHom (f : M ⟶ M') : SHom (RingHom.id R) M M' :=
  ⟨f.hom, f.comm, f.cont⟩

def Hom.toAHom (f : M ⟶ M') : AHom M M' :=
  f.toSHom.toAHom

@[simp] lemma Hom.toSHom_apply (f : M ⟶ M') (x : M) : f.toSHom x = f x := rfl

@[simp] lemma Hom.toAHom_apply (f : M ⟶ M') (x : M) : f.toAHom x = f x := rfl

namespace SHom

variable (f : SHom σ M N)

def pre (e : M' ⟶ M) : SHom σ M' N := f.comp e.toSHom

def post (g : N ⟶ N') : SHom σ M N' := g.toSHom.comp f

@[simp] lemma pre_apply (e : M' ⟶ M) (x : M') : f.pre e x = f (e x) := rfl

@[simp] lemma post_apply (g : N ⟶ N') (x : M) : f.post g x = g (f x) := rfl

end SHom


namespace AHom

variable (f : AHom M N)

def invts : M.invariants →+ N.invariants :=
  N.abInv.toAddMonoidHom.comp (f.ab.invts.toAddMonoidHom.comp M.abInv.symm.toAddMonoidHom)

def Z1 : M.Z1 →+ N.Z1 :=
  N.abZ1.toAddMonoidHom.comp (f.ab.Z1.toAddMonoidHom.comp M.abZ1.symm.toAddMonoidHom)

def H1 : M.H1 →+ N.H1 :=
  N.abH1.toAddMonoidHom.comp (f.ab.H1.toAddMonoidHom.comp M.abH1.symm.toAddMonoidHom)

@[simp] lemma coe_invts (x : M.invariants) : (f.invts x : N) = f x := rfl

@[simp] lemma Z1_apply (z : M.Z1) (g : G) : f.Z1 z g = f (z g) := rfl

@[simp] lemma Z1_coboundary (x : M) :
    f.Z1 (M.coboundary x) = N.coboundary (f x) := by
  ext
  simp [f.comm]

@[simp] lemma H1_mk (z : M.Z1) : f.H1 (.mk z) = .mk (f.Z1 z) := rfl

@[simp] lemma comp_Z1 (g : AHom N P) (z : M.Z1) :
    (g.comp f).Z1 z = g.Z1 (f.Z1 z) := rfl

@[simp] lemma comp_H1 (g : AHom N P) (x : M.H1) :
    (g.comp f).H1 x = g.H1 (f.H1 x) := by
  cases x; simp

lemma res_H1 (φ : G' →ₜ* G) (x : M.H1) :
    (f.res φ).H1 (M.restH1 φ x) = N.restH1 φ (f.H1 x) := by
  cases x; simp; rfl

end AHom


namespace SHom

variable (f : SHom σ M N)

def invts : M.invariants →ₛₗ[σ] N.invariants where
  __ := f.toAHom.invts
  map_smul' _ _ := Subtype.ext (f.hom.map_smulₛₗ _ _)

@[simp] lemma coe_invts (x : M.invariants) : (f.invts x : N) = f x := rfl

def Z1 : M.Z1 →ₛₗ[σ] N.Z1 where
  __ := f.toAHom.Z1
  map_smul' _ _ := CRep.Z1.ext fun _ => f.hom.map_smulₛₗ _ _

@[simp] lemma Z1_apply (z : M.Z1) (g : G) : f.Z1 z g = f (z g) := rfl

@[simp] lemma Z1_coboundary (x : M) :
    f.Z1 (M.coboundary x) = N.coboundary (f x) := f.toAHom.Z1_coboundary x

@[simp] lemma toAHom_Z1 (z : M.Z1) : f.toAHom.Z1 z = f.Z1 z := rfl

def H1 : M.H1 →ₛₗ[σ] N.H1 where
  __ := f.toAHom.H1
  map_smul' r x := by
    change f.toAHom.H1 (r • x) = σ r • f.toAHom.H1 x
    cases x
    rw [← map_smul, AHom.H1_mk, AHom.H1_mk, toAHom_Z1, toAHom_Z1, map_smulₛₗ, map_smul]

@[simp] lemma H1_mk (z : M.Z1) : f.H1 (.mk z) = .mk (f.Z1 z) := rfl

@[simp] lemma toAHom_H1 (x : M.H1) : f.toAHom.H1 x = f.H1 x := rfl


@[simp] lemma comp_Z1 (g : SHom τ N P) (z : M.Z1) :
    (g.comp f).Z1 z = g.Z1 (f.Z1 z) := rfl

@[simp] lemma comp_H1 (g : SHom τ N P) (x : M.H1) :
    (g.comp f).H1 x = g.H1 (f.H1 x) := by
  cases x; simp

lemma res_H1 (φ : G' →ₜ* G) (x : M.H1) :
    (f.res φ).H1 (M.restH1 φ x) = N.restH1 φ (f.H1 x) := by
  cases x; simp; rfl

@[simp] lemma pre_Z1 (e : M' ⟶ M) (z : M'.Z1) :
    (f.pre e).Z1 z = f.Z1 (e.Z1 z) := rfl

@[simp] lemma post_Z1 (g : N ⟶ N') (z : M.Z1) :
    (f.post g).Z1 z = g.Z1 (f.Z1 z) := rfl

@[simp] lemma pre_H1 (e : M' ⟶ M) (x : M'.H1) :
    (f.pre e).H1 x = f.H1 (e.H1 x) := by
  cases x; simp

@[simp] lemma post_H1 (g : N ⟶ N') (x : M.H1) :
    (f.post g).H1 x = g.H1 (f.H1 x) := by
  cases x; simp

end SHom

namespace Hom

variable (f : M ⟶ M')

@[simp] lemma toSHom_Z1 (z : M.Z1) : f.toSHom.Z1 z = f.Z1 z := rfl

@[simp] lemma toAHom_Z1 (z : M.Z1) : f.toAHom.Z1 z = f.Z1 z := rfl

@[simp] lemma toSHom_H1 (x : M.H1) : f.toSHom.H1 x = f.H1 x := by
  cases x; simp

@[simp] lemma toAHom_H1 (x : M.H1) : f.toAHom.H1 x = f.H1 x := by
  cases x; simp

end Hom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
