module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianProjective
public import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Specification: Weil restriction and trace kernel

`Points.res`: by tensor product over rings.
`Points.IsTrace`: trace homomorphism, specified as sum over embeddings
on geometric points.
`Points.traceKernel`: kernel of (a choice of) this.

`WeilRestriction` includes existence and uniqueness of the trace,
and the fact that these operations preserve abelian varieties.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open CategoryTheory
open scoped TensorProduct

namespace Points

section

variable {K L S T : Type} [CommRing K] [CommRing L] [Algebra K L]
  [CommRing S] [CommRing T]

local notation "η" => algebraMap K L

namespace WR

open CommRingCat

variable (L) (f : K →+* S)

def Tensor : Type := letI := f.toAlgebra; L ⊗[K] S

instance : CommRing (Tensor L f) :=
  letI := f.toAlgebra
  (inferInstance : CommRing (L ⊗[K] S))

def left : L →+* Tensor L f := letI := f.toAlgebra; algebraMap L (L ⊗[K] S)

def right : S →+* Tensor L f :=
  letI := f.toAlgebra
  (Algebra.TensorProduct.includeRight : S →ₐ[K] L ⊗[K] S).toRingHom

lemma push : IsPushout (ofHom η) (ofHom f) (ofHom (left L f)) (ofHom (right L f)) :=
  letI := f.toAlgebra
  isPushout_tensorProduct K L S

variable {L}

def desc (i : L →+* T) (j : S →+* T) (w : i.comp η = j.comp f) : Tensor L f →+* T :=
  ((push L f).desc (ofHom i) (ofHom j) (congrArg ofHom w)).hom

lemma desc_left {i : L →+* T} {j : S →+* T} {w : i.comp η = j.comp f} :
    (desc f i j w).comp (left L f) = i :=
  congrArg CommRingCat.Hom.hom ((push L f).inl_desc _ _ (congrArg ofHom w))

end WR

variable (K) (X : Points L)

/-- Weil restriction via functor of points: S ↦ X(L ⊗[K] S). -/
@[instance_reducible] def res : Points K where
  pt f := X.pt (WR.left L f)
  map {_ _} _ _ {f g} i w :=
    X.map (WR.desc f (WR.left L g) ((WR.right L g).comp i) (by
      rw [RingHom.comp_assoc, w]
      exact congrArg CommRingCat.Hom.hom (WR.push L g).w)) (WR.desc_left _)

/-- Evaluation on the L-algebra S, via multiplication. -/
def resEval (i : L →+* S) : (X.res K).pt (i.comp η) →+ X.pt i :=
  X.map (WR.desc _ i (.id _) rfl) (WR.desc_left _)

/-- Naturality (automatic when `X` is a functor). -/
def HasEv : Prop :=
  ∀ {S T : Type} [CommRing S] [CommRing T] {i : L →+* S} {j : L →+* T}
    (a : S →+* T) (w : a.comp i = j) (x : (X.res K).pt (i.comp η)),
  X.resEval K j (((X.res K).bc η).map a w x) = X.map a w (X.resEval K i x)

/-- Evaluation homomorphism (counit). -/
def resEv (h : X.HasEv K) : (X.res K).bc η ⟶ X :=
  ⟨X.resEval K, h⟩

variable {K} {f : K →+* S} {i : L →+* T}

def resPt (j : S →+* T) (w : i.comp η = j.comp f) : (X.res K).pt f →+ X.pt i :=
  (X.resEval K i).comp ((X.res K).map j w.symm)

variable (K) in
/-- Rational points correspondence. -/
def resPts : (X.res K).pts K →+ X.pts L := X.resPt η rfl

variable (Y : Points K)

variable (L) in
abbrev resB : Points K := (Y.bc η).res K

/-- Coordinate map for Weil restriction of base change. -/
def resBCoord (f : K →+* S) (i : L →+* S) (w : i.comp η = f) :
    (Y.resB L).pt f →+ Y.pt f := by
  subst f
  exact (Y.bc η).resEval K i

variable {Y} {Z : Points K} (u : Y ⟶ Z)

/-- Kernel. -/
@[instance_reducible] def ker : Points K where
  pt f := (u.app f).ker
  map {_ _} _ _ {f g} i w :=
    ((Y.map i w).comp (u.app f).ker.subtype).codRestrict (u.app g).ker (fun x => by
      have h : u.app f x.val = 0 := x.property
      change u.app g (Y.map i w x.val) = 0
      rw [u.naturality, h, map_zero])

def kerι : ker u ⟶ Y :=
  ⟨fun f => (u.app f).ker.subtype, fun _ _ _ => rfl⟩

end

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] (Y : Points K)

local notation "Ω" => AlgebraicClosure K

/-- Characterization of trace for a finite separable extension and Y an abelian variety. -/
def IsTrace (t : Y.resB L ⟶ Y) : Prop :=
  ∀ x : (Y.resB L).geom,
    t.app _ x = ∑ i : L →ₐ[K] Ω, Y.resBCoord _ _ i.comp_algebraMap x

variable (L)

open scoped Classical in
def resTrace : Y.resB L ⟶ Y :=
  if h : ∃ t, Y.IsTrace (L := L) t then h.choose else 0

abbrev traceKernel : Points K := ker (Y.resTrace L)

end Points

structure RestrictionOk (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] : Prop where
  bc (Y : Points K) : Y.IsAV → (Y.bc (algebraMap K L)).IsAV
  res (X : Points L) : X.IsAV → (X.res K).IsAV
  pts (X : Points L) : X.IsAV → Function.Bijective (X.resPts K)
  hasEv (X : Points L) : X.IsAV → X.HasEv K
  trace (Y : Points K) : Y.IsAV → ∀ t, Y.IsTrace t ↔ t = Y.resTrace L
  traceKernel (Y : Points K) : Y.IsAV → (Y.traceKernel L).IsAV

/-- Well-definedness. -/
def WeilRestriction : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [PerfectField K], RestrictionOk K L

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
