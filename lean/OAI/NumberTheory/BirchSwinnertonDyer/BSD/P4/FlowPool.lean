module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Mu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Viscosity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol

/-!
# Ordinary strict cocycles and index by lengths

For any coefficient system with finite ramification, the pool
of strict rational 1-cocycles satisfying the exponential local
condition; also the finite-level data entering the index (`thawIx`).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Common _root_.CategoryTheory CategoryTheory Function

namespace Coeff

open Hodge

variable (V : Coeff) (p : Nat.Primes)

local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]
local notation "Γ" => GalAbs ℚ
local notation "Wp" => MatRep.V (V.localRep p)

abbrev tangent := Tangent (base p) Wp

/-- BK exponential. -/
abbrev bub : V.tangent p →ₗ[K] (V.localRep p).V.H1 :=
  bkExp (base p) Wp

def crys : K :=
  LinearMap.det (1 - Cris.phi (base p) Wp)

def Skeletal : Prop :=
  Subsingleton ((V.matRep p).V.tateDual p).invariants

structure Flow : Prop where
  fixed (p : Nat.Primes) : NoCrisFixed (base p) (V.localRep p).V
  h0 (p q : Nat.Primes) : Subsingleton (V.atPrime q p).V.invariants
  skeletal (p : Nat.Primes) : V.Skeletal p

variable (q : Nat.Primes)

local notation "Mloc" => V.atPrime q p
local notation "Γq" => GalAbs ℚ_[q]

def sheet : Submodule K ((Mloc).V.H1) :=
  if h : p = q then h ▸ (V.bub p).range else ⊥

lemma sheet_self : V.sheet p p = (V.bub p).range := by
  rw [sheet, _root_.dite_eq_left rfl]

variable {p q} in
lemma sheet_of_ne (h : q ≠ p) : V.sheet p q = ⊥ :=
  _root_.dite_eq_right (Ne.symm h)

def sponge : Submodule K (Γq → V.ι → K) :=
  ((V.sheet p q).comap CRep.H1.mk).map (LinearMap.pi fun g => CRep.Z1.eval g)

lemma sponge_le : V.sponge p q ≤ (Mloc).V.cocycles := by
  rintro _ ⟨z,_,rfl⟩
  exact z.2

lemma mem_sponge (z : (Mloc).V.Z1) :
    (z : Γq → (Mloc).V) ∈ V.sponge p q ↔ CRep.H1.mk z ∈ V.sheet p q := by
  refine ⟨?_, fun h => ⟨z,h,rfl⟩⟩
  rintro ⟨x,hx,h⟩
  obtain rfl : x = z := DFunLike.coe_injective h
  exact hx

def dwells : Submodule K (Γ → V.ι → K) :=
  ⨅ q, (V.sponge p q).comap (LinearMap.funLeft _ _ (ratPlace q).loc)

lemma mem_dwells (z) :
    z ∈ V.dwells p ↔ ∀ q, z ∘ (ratPlace q).loc ∈ V.sponge p q :=
  Submodule.mem_iInf _

/-- Strict cocycles satisfying the local conditions. -/
def pool : Submodule K (Γ → V.ι → K) :=
  V.sDrops p ⊓ V.dwells p

lemma mem_pool (z) :
    z ∈ V.pool p ↔ z ∈ V.sDrops p ∧ z ∈ V.dwells p :=
  Iff.rfl

/-- The expected dimension. -/
def Frost : Prop :=
  Module.finrank K (V.pool p) = Module.finrank K (V.tangent p)

def raft : Submodule R (Mloc).toCRep.H1 :=
  (V.sheet p q).comap (Mloc).zInc.H1

def raftInc : V.raft p q →ₛₗ[toK] (Mloc).V.H1 :=
  (Mloc).zInc.H1.comp (V.raft p q).subtype

def rowCast {X : Type} : (X → V.ι → R) →ₛₗ[toK] (X → V.ι → K) where
  toFun z g i := z g i
  map_add' _ _ := funext fun _ => funext fun _ => map_add toK _ _
  map_smul' _ _ := funext fun _ => funext fun _ => map_mul toK _ _

lemma rowCast_apply {X : Type} (z : X → V.ι → R) (g : X) (i : V.ι) :
    V.rowCast p z g i = z g i :=
  rfl

def boat : Submodule R (Γ → V.ι → R) :=
  (V.pool p).comap (V.rowCast p)

def boatInc : V.boat p →ₛₗ[toK] (Γ → V.ι → K) :=
  (V.rowCast p).comp (V.boat p).subtype

variable (k : ℕ)

local notation "modk" => CRep.modPow (V.rep p) k

def spongePow : Submodule R (Γq → modk) :=
  ((V.sponge p q).comap (V.rowCast p)).map (((V.rep p).toModPow k).hom.compLeft _)

/-- Strict cocycles modulo p^k with local conditions:
the restriction must lift locally to an integral cocycle
satisfying the exponential condition. -/
def trip : Submodule R (Γ → modk) :=
  (modk).PrAbs ⊓ ⨅ q, (V.spongePow p q k).comap (LinearMap.funLeft _ _ (ratPlace q).loc)

lemma mem_trip (z) :
    z ∈ V.trip p k ↔ z ∈ (modk).PrAbs ∧ ∀ q, z ∘ (ratPlace q).loc ∈ V.spongePow p q k :=
  and_congr Iff.rfl (Submodule.mem_iInf _)

/-- Equivariant homomorphisms to roots of unity. -/
abbrev knot :=
  (modk).ab ⟶ muRep ℚ (p.val ^ k)

def trimAt : ℤ :=
  alog p (V.trip p k) - k * (Module.finrank K (V.tangent p) : ℤ) - alog p (V.knot p k)

open Filter

def trim : ℤ :=
  limUnder atTop (V.trimAt p)

variable {ι κ : Type}

/-- Length convention: higher cohomology (`trim`), minus the
weight (signed index) of marked cocycles in the integral strict
lattice, plus the local weight: exponential columns at p,
other places contributing their length (zero columns).
Then crystalline cancellation at omitted primes. -/
def thawIx (V : Coeff) (S : Finset Nat.Primes) (p : Nat.Primes)
    (z : ι → Γ → V.ι → ℚ_[p]) (t : κ → V.tangent p) : ℤ :=
  V.trim p - ZWeight.weight p (V.boatInc p) z +
    ZWeight.weight p (V.raftInc p p) (V.bub p ∘ t) +
    ∑ q ∈ S.erase p, (alog p (V.raft p q) : ℤ) -
    (if p ∈ S then 0 else (V.crys p).valuation)

end Coeff

namespace Symbol

variable {V : Coeff}

def BK (s : Symbol V) : Prop :=
  ∀ p, s.z p ∈ V.dwells p

lemma BK.zero : BK (0 : Symbol V) :=
  fun p => (V.dwells p).zero_mem

variable {s t : Symbol V}

lemma BK.add (hs : s.BK) (ht : t.BK) : (s+t).BK :=
  fun p => (V.dwells p).add_mem (hs p) (ht p)

lemma BK.neg (hs : s.BK) : (-s).BK :=
  fun p => (V.dwells p).neg_mem (hs p)

lemma BK.sub (hs : s.BK) (ht : t.BK) : (s-t).BK :=
  fun p => (V.dwells p).sub_mem (hs p) (ht p)

lemma BK.smul (c : ℚ) (hs : s.BK) : (c • s).BK :=
  fun p => (V.dwells p).smul_of_tower_mem c (hs p)

lemma BK.loop (V : Coeff) (w : V.ι → ℚ) : (Symbol.loop V w).BK := by
  intro p
  rw [V.mem_dwells]
  intro q
  refine (V.mem_sponge p q ((V.atPrime q p).V.coboundary (fun i => w i))).mpr ?_
  rw [CRep.H1.mk_coboundary]
  exact Submodule.zero_mem _

end Symbol
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
