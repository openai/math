module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StrictOrdinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Buoy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FlowBridge

/-!
# Strict complexes and trim. Index via marked cost.

For a coefficient system in Flow, H³ finite, H² finite iff Frost.
Then trim is the length difference. Thus a stamp computes the
(strict) exponent and yields `thawIx` after local changes.

The strict classes are specified by H¹ of the fiber relative
to the real place; there they are represented by a cocycle
restricting to zero and the zero trivialization (`prEquiv`).
The remaining part of the class in the strict Selmer complex
is determined uniquely by this.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open P4
open Common _root_.CategoryTheory CategoryTheory Function

open Strict Ordinary Filter ZWeight
open Module hiding Finite Injective
open scoped BSD.ModuleTop

variable {p : Nat.Primes} {S : Finset Nat.Primes}
local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]
local notation "r" => Ref.canon ℚ

namespace Common.CRep.Plan

variable {M : CRep ℤ_[p] (GalS ℚ S)} (T : M.Plan)

abbrev kThree : M.Hc r 3 ≃ₗ[R] T.deck.Kh 3 :=
  (hce M 3).trans T.deck.ckThree

abbrev nThree : M.Hc r 3 ≃ₗ[R] T.deck.Nh 3 :=
  (hce M 3).trans T.deck.cnThree

lemma alog_L : alog p T.deck.L = alog p (atArch M).H1 :=
  alog_congr p ((LinearEquiv.ofTop _ (Submodule.comap_top _)).trans (arch M)).toEquiv

end Common.CRep.Plan

namespace P4

namespace Coeff

variable {V : Coeff}

abbrev sloop (V : Coeff) (h : V.Small S p) :=
  (V.bay h).deck

local notation "Dk" => finrank ℚ_[p] (V.tangent p)

lemma firm (h : V.Small S p) : (V.bay h).Firm := fun _ => V.crisp ..

lemma span_rank (u : V.fixedHyp p) (hp : p ∈ S) (h : V.Small S p) :
    finrank R (V.sloop h).F = Dk :=
  (V.bay h).spanIso.finrank_eq.trans (surface_rank u hp)

namespace Flow

variable (f : V.Flow) (hp : p ∈ S) (h : V.Small S p)
include f hp

local notation "s" => sloop V h

lemma regular : (s).Regular :=
  Ordinary.regular _ hp (fun _ => f.lattice_h0 ..)

lemma stripe : Stripe (s).K Dk := by
  rw [← span_rank (f.fixed p) hp h]
  exact (f.regular hp h).strict

lemma three : Finite ((s).Kh 3) :=
  letI := (skeletal_iff_three hp h).mp (f.skeletal p)
  Finite.of_equiv _ (V.bay h).kThree.toEquiv

def sheer : (s).Kh 1 ≃ₗ[R] V.boat p :=
  ((V.bay h).brace ⊤).trans (f.ferry hp h)

lemma one : finrank R ((s).Kh 1) = finrank K (V.pool p) :=
  (f.sheer hp h).finrank_eq.trans (V.pool_invertsP p).finrank.symm

lemma gap : finrank K (V.pool p) = Dk + finrank R ((s).Kh 2) := by
  have := (f.stripe hp h).fg
  have e := (f.stripe hp h).rank
  rw [f.one hp h, (FGP.finite_iff p _).mp (f.three hp h)] at e
  change (finrank K (V.pool p) : ℤ) - finrank R ((s).Kh 2) + (↑(0 : ℕ) : ℤ) = Dk at e
  omega

lemma frost_iff : V.Frost p ↔ Finite ((s).Kh 2) := by
  have := (f.stripe hp h).fg
  rw [FGP.finite_iff p, Frost, f.gap hp h]
  omega

lemma frost_iff' : V.Frost p ↔ Finite ((s).Nh 2) :=
  (f.frost_iff hp h).trans (f.regular hp h).thin

lemma tf : IsTorsionFree R ((s).Kh 1) :=
  Injective.moduleIsTorsionFree _ (f.sheer hp h).injective (f.sheer hp h).map_smul

include h

lemma card_trip (a : ℕ) :
    Nat.card (V.trip p a) = p.val ^ (a * finrank K (V.pool p) +
      alog p (FGP.tors p a ((s).Kh (1+1)))) := by
  have := (f.stripe hp h).fg
  have u := ((firm h).reductions a).1
  have := u.finite 1
  have := f.tf hp h
  let e : ((V.bay h).red a).Kh 1 ≃ₗ[R] V.trip p a :=
    (CRep.Plan.brace ..).trans (f.ferry_pow hp h a)
  rw [← Nat.card_congr e.toEquiv, FGP.card_eq p, u.alog 1,
    f.one hp h, FGP.alog_tors_of_tf p ((s).Kh 1), add_zero]

lemma eventual_trip (hf : V.Frost p) :
    ∀ᶠ a in atTop, Nat.card (V.trip p a) = p.val ^ (a * Dk + alog p ((s).Kh 2)) := by
  have := (f.frost_iff hp h).mp hf
  have := (f.stripe hp h).fg
  filter_upwards [FGP.eventually_tors p ((s).Kh 2)] with a ha
  rw [f.card_trip hp h, show (1:ℤ)+1 = 2 from rfl, ha, hf, FGP.alog_torsion]

lemma eventual_knot :
    ∀ᶠ a in atTop, Nat.card (V.knot p a) = p.val ^ alog p ((s).Kh 3) :=
  ((V.repS h).eventually_three hp r _).mpr
    ⟨(skeletal_iff_three hp h).mp (f.skeletal p), alog_congr p (V.bay h).kThree.toEquiv⟩

lemma trim_eq (hf : V.Frost p) : V.trim p = alog p ((s).Kh 2) - (alog p ((s).Kh 3) : ℤ) := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [f.eventual_trip hp h hf, f.eventual_knot hp h] with a ht hk
  rw [trimAt, alog_of_card p ht, alog_of_card p hk, Nat.cast_add, Nat.cast_mul]
  abel

abbrev unfurl : (s).Kh 1 →ₛₗ[toK] (GalAbs ℚ → V.ι → K) :=
  (V.boatInc p).comp (f.sheer hp h).toLinearMap

lemma unfurl_inj : Injective (f.unfurl hp h) :=
  (V.boat_inj p).comp (f.sheer hp h).injective

variable {ι : Type} [Finite ι]

lemma stamp_iff (ξ : ι → (s).Kh 1) (z) (hz : ∀ i, f.unfurl hp h (ξ i) = z i) (β : ℤ) :
    (s).Stamp ξ β ↔ V.Frost p ∧ Based p (V.boatInc p) z ∧
      β = V.trim p - weight p (V.boatInc p) z := by
  let e := f.sheer hp h
  let g := e.toLinearMap.comp (nailgun p ξ)
  have he (i) : V.boatInc p (g (nail p i)) = z i :=
    (congrArg (f.unfurl hp h) (pound ξ i)).trans (hz i)
  constructor
  · intro k
    have := f.fg_boat h
    have t := (f.frost_iff hp h).mpr k.two
    have c : Cost g _ := k.cost.transport (.refl ..) e.symm (fun _ => e.symm_apply_apply _)
    have b := c.based (V.boat_inj p) he
    refine ⟨t, b, ?_⟩
    rw [f.trim_eq hp h t, ← c.unique (cost_of_based_one b he)]
    abel
  · rintro ⟨t,b,rfl⟩
    refine ⟨(f.frost_iff hp h).mp t, f.three hp h, ?_⟩
    rw [f.trim_eq hp h t, sub_sub_cancel]
    exact (cost_of_based_one b he).transport (.refl ..) e (fun _ => rfl)

end Flow
end Coeff

variable {Y : Primary}

namespace Marking
variable (B : Marking Y) (f : Y.obj.Flow) (hp : p ∈ S) (h : Y.obj.Small S p)
local notation "s" => Y.obj.sloop h
local notation "T" => Y.obj.bay h
local notation "M" => Y.obj.repS h

/-- Strict class projecting to the marked cocycle (real trivialization zero). -/
def xi : (s).Kh 1 :=
  ((T).brace ⊤).symm (B.floatS f hp h)

lemma xi_brace : (T).brace ⊤ (B.xi f hp h) = B.floatS f hp h :=
  ((T).brace ⊤).apply_symm_apply _

lemma xi_kd :
    (s).kd 1 (B.xi f hp h) = (M).prEquiv (B.floatS f hp h).val :=
  ((T).brace_pr ⊤ _).symm.trans (congrArg ((M).prEquiv ∘ Subtype.val) (B.xi_brace ..))

lemma xi_kn :
    ((T).catchIso ((s).kn 1 (B.xi f hp h))).val = CRep.H1.mk (B.prow f hp h) :=
  ((T).kn _).trans (congrArg (fun x : (T).stays => CRep.H1.mk ((M).toZ x.val)) (B.xi_brace ..))

lemma xi_unfurl :
    f.unfurl hp h (B.xi f hp h) = B.z p := by
  change Y.obj.boatInc p (f.ferry hp h ((T).brace ⊤ _)) = _
  rw [xi_brace, f.ferry_apply, floatS_z]

end Marking

variable {ι J : Type} [Finite ι]

/--
The basis statement, strict exponent (Stamp) and Selmer index in
marked coordinates. Compact-support plus unit finite-condition
lattices: expressed as the strict exponent minus local exponents.
See Foam for the local conventions.
-/
def IsSelmerIndex (S : Finset Nat.Primes) (p : Nat.Primes)
    (B : ι → Marking Y) (t : Basis J ℚ_[p] (Y.obj.tangent p)) (m : ℤ) : Prop :=
  ∃ (f : Y.obj.Flow) (h : Y.obj.Small (insert p S) p) (β : ℤ),
    (Y.obj.sloop h).Stamp (fun i => (B i).xi f (Finset.mem_insert_self ..) h) β ∧
      m = β - ∑ q ∈ insert p S, Y.obj.buoyFee p S t q

namespace IsSelmerIndex

variable {B : ι → Marking Y} {t : Basis J ℚ_[p] (Y.obj.tangent p)} {m n : ℤ}

lemma thaw (hi : IsSelmerIndex S p B t m) :
    Y.obj.thawIx S p (fun i => (B i).z p) t = m := by
  obtain ⟨f, h, β, hβ, rfl⟩ := hi
  have w := (f.stamp_iff (Finset.mem_insert_self ..) h _ (fun i => (B i).z p)
    (fun i => (B i).xi_unfurl ..) _).mp hβ
  rw [w.2.2, Y.obj.thaw_eq_fees]

lemma unique (hi : IsSelmerIndex S p B t m) (hj : IsSelmerIndex S p B t n) :
    m = n :=
  hi.thaw.symm.trans hj.thaw

end IsSelmerIndex

namespace Marking

variable (f : Y.obj.Flow) (hp : p ∈ S) (h : Y.obj.Small S p)
local notation "s" => Y.obj.sloop h
local notation "M" => Y.obj.repS h

lemma split {κ : Type} (B : κ → Marking Y)
    (b : Basis κ R (Y.obj.archRep p).invariants)
    (hb : ∀ i, (Y.obj.rep p).coboundary (b i).val = (B i).bow p) :
    (s).Split (fun i => (B i).xi f hp h) := by
  refine Foredeck.split_of _ (b.map (atArch M).h0Equiv.symm) (fun i => ?_)
  rw [xi_kd, Basis.map_apply]
  apply (M).prEquiv_boundary
  refine CRep.Z1.ext fun g => ?_
  obtain ⟨σ, rfl⟩ := GalRam.proj_surjective _ _ g
  change (Y.obj.rep p).coboundary (b i).val σ = (B i).prow f hp h _
  rw [prow_apply, hb]

end Marking
end P4
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
