module

public import Mathlib.Topology.Instances.ZMod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BrauerInvariant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualDual

/-!
# Cassels–Tate: basic definitions

The cochain formalism for the pairing. Main API: Pairing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.Common

namespace FrameGrid

variable {R X Y : Type} [CommRing R] [AddCommGroup X] [AddCommGroup Y]

/-- Twisted composition. Left (a,b), right (a′,b′), twist (a−a′,b′)
give a frame at (a,b+b′). -/
def twist (s : FrameGrid R X Y) (f l r : s.E) : s.E :=
  s.v.add l (s.h.add f r)

namespace Side
variable {E I J : Type} [AddCommGroup J] {idx : E → I} {proj : E → J}

/-- Difference. -/
def diff (s : Side idx proj) (x y : E) := s.add x (s.neg y)

end Side
end FrameGrid

namespace Biext
variable {K L : Type} [Field K] [Field L]
variable {A B : AV K}

local notation "Ω" => AlgebraicClosure

section
variable {G H : GS K} (P : Biext G H)

abbrev geom := P.obj (algebraMap K (Ω K))

/-- Galois action. -/
def act (σ : GalAbs K) : P.geom.E → P.geom.E :=
  P.map σ.toAlgHom.toRingHom (RingHom.ext σ.commutes)

abbrev over (L : Type) [Field L] [Algebra K L] := P.bc (algebraMap K L)

/-- Map frames along a prolongation. -/
def lift [Algebra K L] (j : Ω K →ₐ[K] Ω L) :
    P.geom.E → (P.over L).geom.E :=
  P.map _ j.comp_algebraMap

end

end Biext

variable {K L : Type} [Field K] [Field L]
local notation "Ω" => AlgebraicClosure

namespace GS

variable (G : GS K) [G.LocallyFiniteType]

/-- Restriction of a cocycle along a prolongation. -/
def galResZ1 [Algebra K L] (j : Ω K →ₐ[K] Ω L) :
    G.galPts.Z1 →ₗ[ℤ] (G.bc (algebraMap K L)).galPts.Z1 :=
  CRep.mapZ1 (GalAbs.restrict j) (G.galPtsRes j)

/-- t is a point of the x-torsor. -/
def IsOrigin (x : G.galPts.Z1) (t : G.pts (Ω K)) : Prop :=
  ∀ σ, G.galPtsEquiv (x σ) = t - σ • t

end GS

namespace Biext

section
variable {G H : GS K} [G.LocallyFiniteType] [H.LocallyFiniteType]
variable (P : Biext G H) (x : G.galPts.Z1) (y : H.galPts.Z1)

/-- Frame cochain lifting the cup product of two 1-cocycles. -/
structure Bridge where
  app : GalAbs K → GalAbs K → P.geom.E
  fst (σ τ) : P.geom.fst (app σ τ) = G.galPtsEquiv (x σ)
  snd (σ τ) : P.geom.snd (app σ τ) = σ • H.galPtsEquiv (y τ)
  lc : IsLocallyConstant (Function.uncurry app)
  closed (σ τ ρ) :
    P.geom.h.diff (app (σ*τ) ρ) (P.act σ (app τ ρ)) =
    P.geom.v.diff (app σ (τ*ρ)) (app σ τ)

/-- Ratio given by z: this is the cocycle measured at a
point t of the torsor. -/
def Factors (f : GalAbs K → GalAbs K → P.geom.E)
    (t : G.pts (Ω K)) (z : GalAbs K → GalAbs K → (Ω K)ˣ) : Prop :=
  G.IsOrigin x t ∧
  ∃ u : GalAbs K → P.geom.E,
    IsLocallyConstant u ∧
    (∀ σ, P.geom.fst (u σ) = t) ∧
    (∀ σ, P.geom.snd (u σ) = H.galPtsEquiv (y σ)) ∧
    ∀ σ τ, P.geom.twist (f σ τ) (u σ) (P.act σ (u τ)) = z σ τ • u (σ*τ)

variable {P x y}

namespace Bridge
variable [Algebra K L] (F : P.Bridge x y)

/-- After restriction. -/
def FactorsOver (j : Ω K →ₐ[K] Ω L)
    (t : G.pts (Ω L)) (z : GalAbs L → GalAbs L → (Ω L)ˣ) : Prop :=
  (P.over L).Factors (G.galResZ1 j x) (H.galResZ1 j y)
    (fun σ τ => P.lift j (F.app (GalAbs.restrict j σ) (GalAbs.restrict j τ))) t z

/-- Factors with respect to a cyclic symbol. -/
def Gauge (j : Ω K →ₐ[K] Ω L)
    (t : G.pts (Ω L)) (w : GalAbs L → QModZ) (a : Lˣ) : Prop :=
  F.FactorsOver j t (fun σ τ =>
    Units.map (algebraMap L (Ω L)).toMonoidHom a ^ Br.carry (w σ) (w τ))

/-- Evaluation after restriction. We only use this when both
cocycles trivialize there, in which case the class is well defined. -/
def evalOver (j : Ω K →ₐ[K] Ω L) : Br L :=
  Classical.epsilon fun b =>
    ∃ t, ∃ (z : (unitsRep L).cochains.X 2) (h : (unitsRep L).cochains.d 2 (2+1) z = 0),
      (unitsRep L).cochains.cls 2 z h = b ∧
      F.FactorsOver j t (fun σ τ => Additive.toMul (z ![σ,τ]))

variable [NumberField K] [Places K]

/-- Local charge. -/
def cost (v : Place K) : QModZ :=
  Br.bhn.inv v.Completion (F.evalOver v.prolong)

end Bridge
end

variable [NumberField K] [Places K]
variable {A B : AV K}

/-- The Cassels–Tate pairing attached to a biextension.
Characterization: see `Bridge.cost_sum` and `bridge_nonempty`. -/
def ct (P : Biext A.toGS B.toGS) : A.Sha →+ B.Sha →+ QModZ :=
  Classical.epsilon fun c =>
    ∀ x y (F : P.Bridge x y) (hx : CRep.H1.mk x ∈ A.sha) (hy : CRep.H1.mk y ∈ B.sha),
      ∑ᶠ v, F.cost v = c ⟨_,hx⟩ ⟨_,hy⟩

end BSD.Common.Biext

/-! ## Inputs to the cyclic-slot formula -/

namespace BSD.Common.Biext
variable {K : Type} [Field K]
variable {A B E D : AV K} {n : ℕ} [NeZero n]

local notation "Ω" => AlgebraicClosure

/-- Two cyclic systems of adjoint maps with trace zero;
a character permutes their slots. -/
structure Slots (P : Biext A.toGS B.toGS) (Q : Biext E.toGS D.toGS)
    (χ : GalAbs K →ₜ* Multiplicative (ZMod n)) where
  f : ZMod n → A.HomOver E.toGS (Ω K)
  g : ZMod n → D.HomOver B.toGS (Ω K)
  adj (i) : (P.over (Ω K)).IsAdjoint (Q.over (Ω K)) (f i) (g i)
  sum_f : ∑ i, f i = 0
  sum_g : ∑ i, g i = 0
  gal_f (σ : GalAbs K) (i) : (f i).gal σ = f (i + (χ σ).toAdd)
  gal_g (σ : GalAbs K) (i) : (g i).gal σ = g (i + (χ σ).toAdd)

namespace Slots
variable {P : Biext A.toGS B.toGS} {Q : Biext E.toGS D.toGS}
    {χ : GalAbs K →ₜ* Multiplicative (ZMod n)}
variable (S : Slots P Q χ)

/-- First input has coboundary coordinates with y in slot zero. -/
def Left (y : E.pts K) (x : A.galPts.Z1) : Prop :=
  ∀ σ i,
    let p := E.extend K (Ω K) y
    (S.f i).onBase (A.galPtsEquiv (x σ)) =
      (if i = (χ σ).toAdd then p else 0) - (if i = 0 then p else 0)

/-- Second input is the staircase sum. -/
def Right (z : D.pts K) (u : B.galPts.Z1) : Prop :=
  ∀ σ, B.galPtsEquiv (u σ) =
    ∑ i ∈ Finset.univ.filter (fun i : ZMod n => i.val < (χ σ).toAdd.val),
      (S.g i).onBase (D.extend K (Ω K) z)

/-- Bridge evaluates, over any field, as a cyclic symbol.
The s_i are frames at the slots, and a compares their sum to h. -/
def Formula (y : E.pts K) (z : D.pts K) (h : (Q.obj (algebraMap K K)).E)
    {x : A.galPts.Z1} {u : B.galPts.Z1} (F : P.Bridge x u) : Prop :=
  ∀ {L : Type} [Field L] [Algebra K L] (j : Ω K →ₐ[K] Ω L)
      (t : A.pts (Ω L)) (s : ZMod n → (Q.over L).geom.E),
    let q := (Q.over L).geom
    let b σ := (χ (GalAbs.restrict j σ)).toAdd
    (A.toGS.bc (algebraMap K L)).IsOrigin (A.galResZ1 j x) t →
    (∀ i, q.fst (s i) = ((S.f i).mapOver j).onBase t +
      if i = 0 then E.extend K (Ω L) y else 0) →
    (∀ i, q.snd (s i) = D.extend K (Ω L) z) →
    (∀ σ i, (Q.over L).act σ (s i) = s (i + b σ)) →
    ∃ a : Lˣ,
      q.h.sum (D.extend K (Ω L) z) s =
        Units.map (algebraMap L (Ω L)).toMonoidHom a • Q.map (algebraMap K (Ω L)) rfl h ∧
      F.Gauge j t (fun σ => ↑(((b σ).val : ℚ) / n)) a

end BSD.Common.Biext.Slots

end OAI.NumberTheory.BirchSwinnertonDyer
