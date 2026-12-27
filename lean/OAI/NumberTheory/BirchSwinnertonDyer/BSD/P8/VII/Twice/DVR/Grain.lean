module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.DVR.Rolls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Anti.Anti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BasicOpen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Tower.Doors

/-!
# Integral Kummer coordinates on the Néron model
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.VII.Twice.DVR

open CategoryTheory Function Common LineBundle IsLocalRing

open BSDSpec.P8.VII
open scoped LocalNorm

def unRat {F : Type} [Field F] [CharZero F] {f : ℚ →+* F} : J.pt f →+ J.pts F :=
  J.map (.id F) (Subsingleton.elim _ _)

lemma unRat_pt {F : Type} [Field F] [CharZero F] (f : ℚ →+* F) (p : Cpt F) :
    unRat (J.α.app f p) = onePt p := by
  obtain rfl : f = algebraMap ℚ F := Subsingleton.elim _ _
  exact J.map_id _

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

local notation "A" => J.bc (algebraMap ℚ K)
abbrev model := (A).localNeron.scheme
local notation "N" => model K
local notation "R" => LocalInt K
local notation "Ω" => AlgebraicClosure K
local notation "S" => LocalInt Ω
local notation "ρ" => residue S

def went {F : Type} [Field F] [CharZero F] (f : K →+* F) :
    (N).pt (f.comp (algebraMap R K)) →+ J.pts F :=
  unRat.comp ((A).localNeron.generic.app f)

def visible : (N).pts S →+ J.pts Ω :=
  (went K _).comp ((N).map _ Anti.tower)

open Polynomial

def Nice (p : Cpt S) : Prop :=
  IsUnit ((derivative (quintic S)).eval p.x) ∨ IsUnit (2 * p.y)

def test {T : Type} [CommRing T] (p q : Cpt T) : T :=
  (p.x-q.x)*(-260*q.y*δ (strike p q) 0 + (-15-136*q.y)*δ (strike p q) 3)

def Moves : Prop :=
    ∀ V : (N).space.OpenSub, (∃ (k : Type) (_ : Field k) (b : R →+* k)
      (_ : IsLocalHom b) (x : (N).pt b), V.contains x) →
    ∃ (y : (N).pts S) (p q : Cpt S),
      visible K y = onePt (p.map (algebraMap S Ω)) + onePt (q.map (algebraMap S Ω)) ∧
      V.contains ((N).map ρ rfl y) ∧ IsUnit (test p q)

lemma map_test {T U : Type} [CommRing T] [CommRing U] (f : T →+* U) (p q : Cpt T) :
    test (p.map f) (q.map f) = f (test p q) := by
  unfold test
  rw [strike_map, δ_map]
  simp [Cpt.map, map_ofNat]

lemma witnessed : ∃ p q, Nice K p ∧ Nice K q ∧ IsUnit (p.x-q.x) ∧ IsUnit (test p q) := by
  have inj : Injective (algebraMap S Ω) := Subtype.val_injective
  obtain ⟨j, hj⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) (by decide : 0 < 2)
  have hj1 : ‖j‖ ≤ 1 := by
    by_contra! h
    have : 1 < ‖j‖^2 := one_lt_pow₀ h (by decide)
    rw [← norm_pow, hj] at this
    simp at this
  let i : S := ⟨j, hj1⟩
  have hi : i^2 = -1 := inj (by rw [map_pow, map_neg, map_one]; exact hj)
  let p : Cpt S := ⟨0, 1, by simp [quintic]⟩
  let q : Cpt S := ⟨-1, i, by simp [quintic, hi]; ring⟩
  refine ⟨p, q, .inl ?_, ?_, by simp [p, q], ?_⟩
  · simp [p, quintic]
  · have he : (derivative (quintic S)).eval q.x = 7 := by
      simp [q, quintic]
      ring
    unfold Nice
    rw [he]
    by_contra! h
    have h7 := (residue_eq_zero_iff (7 : S)).mpr h.1
    have h2 := (residue_eq_zero_iff (2*i)).mpr h.2
    have u : (7:S) + (2*i)*(3*i) = 1 := by linear_combination 6*hi
    exact one_ne_zero (α := ResidueField S)
      (by rw [← map_one ρ, ← u, map_add, map_mul, h2, h7]; ring)
  · unfold test
    rw [show q.y = i from rfl, certificate i hi p q rfl rfl rfl rfl]
    simp [p, q]

structure Charts (K : Type) [NontriviallyNormedField K] [LocalFld K] where
  L : LineBundle (model K).space
  s : Fin 4 → L.Section
  survives : Survives s
  reads : ∀ {F : Type} [Field F] [CharZero F] (f : K →+* F)
    (x : (model K).pt (f.comp (algebraMap (LocalInt K) K))),
    Shows s x (κ (went K f x))

lemma unRat_shows {F : Type} [Field F] [CharZero F] (f : ℚ →+* F)
    (x : J.pt f) {B : LineBundle J.space} {s : Fin 4 → B.Section}
    (h : ∀ y : J.pts F, Shows s y (κ y)) : Shows s x (κ (unRat x)) := by
  obtain rfl : f = algebraMap ℚ F := Subsingleton.elim _ _
  rw [show unRat x = x from J.map_id x]
  exact h x

lemma charts : Nonempty (Charts K) := by
  let B := J.pol.L * J.pol.L.pull (-𝟙 J.toGS).space
  obtain ⟨s, -, h⟩ := kappa_sections
  let e := (A).localNeron.generic.space
  let B' := (B.bc (algebraMap ℚ K)).pull e
  let s' : Fin 4 → B'.Section := fun i => ((s i).bc (algebraMap ℚ K)).pull e
  have hk {F : Type} [Field F] [CharZero F] (f : K →+* F)
      (x : ((N).space.bc (algebraMap R K)).pt f) :
      Shows s' x (κ (went K f x)) :=
    unRat_shows _ (e.app _ x) h
  have hs : Generated s' := Generated.of_field _ fun {F} _ {f} x => by
    have := charZero_of_injective_ringHom f.injective
    exact (hk f x).exists_nonzero (κ_ne_zero _)
  have := GS.IsAV.of_iso (asIso (A).localNeron.generic)
  obtain ⟨L, t, d, ht, hd⟩ := extend K (N) hs
  exact ⟨⟨L, t, ht, fun f x => (hk f x).iso d _ hd⟩⟩

lemma survivor (mob : Moves K) (c : Charts K) :
    Survives (rolls c.s) := by
  obtain ⟨k, _, b, _, x, i, hi⟩ := c.survives
  obtain ⟨y, p, q, hy, hv, hpq⟩ := mob
    (c.s i).basicOpen ⟨k, _, b, inferInstance, x, (Section.mem_basicOpen_field _ _).mpr hi⟩
  rw [Section.mem_basicOpen_field] at hv
  unfold test at hpq
  have hu : IsUnit (p.x-q.x) := isUnit_of_mul_isUnit_left hpq
  have h : Shows c.s y (strike p q) := by
    let f := algebraMap S Ω
    refine Shows.of_generic f Anti.tower (Subtype.val_injective) ?_ ?_ ⟨i, hv⟩
    · have he : (p.map f).x - (q.map f).x = f (p.x-q.x) := (map_sub ..).symm
      have ne := (he.symm ▸ (hu.map f).ne_zero)
      rw [← strike_map, strike_eq _ _ (sub_ne_zero.mp ne), ← hy]
      exact (c.reads (algebraMap K Ω) _).mul (isUnit_iff_ne_zero.mpr (pow_ne_zero _ ne))
    · intro hz
      exact ((hu.pow 2).map ρ).ne_zero ((congrArg _ (strike_zero p q)).symm.trans (congrFun hz 0))
  have ne : ρ ∘ δ (strike p q) ≠ 0 := by
    intro hz
    apply (hpq.map ρ).ne_zero
    have he (n) : ρ (δ (strike p q) n) = 0 := congrFun hz n
    simp [he]
  exact ⟨_, _, _, inferInstance, _, (h.delta.map ρ rfl).exists_nonzero ne⟩

lemma charts_generated [(model K).GeomConnected]
    (mob : Moves K) (c : Charts K) :
    Generated c.s ∧ Generated (rolls c.s) := by
  have := GS.IsAV.of_iso (asIso (A).localNeron.generic)
  refine propagate K (N) (((2:ℕ) • 𝟙 (N)).space) c.s ?_ (survivor K mob c)
  intro F _ f x
  change (N).pt _ at x
  have := charZero_of_injective_ringHom f.injective
  refine ⟨_, c.reads f x, κ_ne_zero _, ?_⟩
  obtain ⟨_, d, hd, he⟩ := duplication_field (went K f x)
  rw [← map_nsmul] at he
  rw [he]
  exact ⟨(c.reads f ((2:ℕ) • x)).mul (isUnit_iff_ne_zero.mpr hd),
    smul_ne_zero hd (κ_ne_zero _)⟩

/-- Integral coordinates reducing to a nonzero vector, representing a
Kummer point (over the algebraic closure). -/
def Represents (x : J.pts Ω) (v : Fin 4 → S) : Prop :=
  ρ ∘ v ≠ 0 ∧ ∃ z : Ω, z ≠ 0 ∧ (algebraMap S Ω) ∘ v = z • κ x

lemma rep_origin : Represents K 0 (ori S) :=
  ⟨fun e => by simpa [ori] using congrFun e 3,
   1, one_ne_zero, by rw [one_smul, κ_zero]; exact (ori_map _).symm⟩

lemma shows_rep (c : Charts K) (g : Generated c.s)
    (x : (N).pts S) (v : Fin 4 → S) (h : Represents K (visible K x) v) :
    Shows c.s x v :=
  Shows.of_generic _ Anti.tower Subtype.val_injective (by
    obtain ⟨z, nz, he⟩ := h.2
    rw [he]
    exact (c.reads _ _).mul (isUnit_iff_ne_zero.mpr nz))
    h.1 (g.field _)

def Clean : Prop :=
  ∀ (x : (N).pts S) (v : Fin 4 → S), Represents K (visible K x) v →
    ρ ∘ δ v ≠ 0 ∧ ((N).map ρ rfl x = 0 → ∀ i, i ≠ 3 → ρ (v i) = 0)

theorem clean [(model K).GeomConnected] (mob : Moves K) :
    Clean K := by
  obtain ⟨c⟩ := charts K
  obtain ⟨hs, ht⟩ := charts_generated K mob c
  intro x v h
  have w := shows_rep K c hs x v h
  refine ⟨(w.delta.map ρ rfl).ne ht, fun hx i hi => ?_⟩
  have wx : Shows c.s ((N).map ρ rfl x) (ρ ∘ v) := w.map ρ rfl
  have w0 : Shows c.s ((N).map ρ rfl 0) (ρ ∘ ori S) :=
    (shows_rep K c hs 0 (ori S) (by rw [map_zero]; exact rep_origin K)).map _ _
  rw [hx] at wx
  rw [map_zero] at w0
  obtain ⟨d, _, he⟩ := w0.ratio wx
  have hz : ori S i = 0 := by fin_cases i <;> first | rfl | contradiction
  exact (congrFun he.symm i).trans (by rw [Pi.smul_apply, comp_apply, hz, map_zero, smul_zero])

lemma lift_local (x : (A).pts K) :
    ∃ y : (N).pts S, Anti.up (A) y = (A).map (algebraMap K Ω) rfl x := by
  obtain ⟨z, rfl⟩ := (A).localNeron_spec.bijective_points.2 x
  refine ⟨(N).map (algebraMap R S) rfl z, ?_⟩
  let w : ((N).bc (algebraMap R K)).pt (.id K) :=
    (N).map (algebraMap R K) rfl z
  refine Eq.trans ?_ ((A).localNeron.generic.naturality (algebraMap K Ω) rfl w)
  change (A).localNeron.generic.app _ _ = _
  refine congrArg _ ?_
  change (N).map _ Anti.tower _ =
    (N).map _ rfl ((N).map (algebraMap R K) rfl z)
  erw [GS.map_map, GS.map_map]
  exact (N).map_congr Anti.tower _

variable {F : Type} [Field F] [CharZero F]
  {x : J.pts F} {k : Fin 4 → ℤ}

def via (i : F →+* Ω) : J.pts F →+ (A).galPts :=
  J.map i (Subsingleton.elim _ _)

lemma via_unRat (i : F →+* Ω) (x : J.pts F) :
    unRat (via K i x) = J.map i (Subsingleton.elim _ _) x :=
  J.map_map ..

lemma cast_red (p : ℕ) [CharP (LocalRes K) p] (m : ℤ) :
    ρ m = 0 ↔ (p : ℤ) ∣ m := by
  apply not_iff_not.mp
  rw [← Ne.eq_def, residue_ne_zero_iff_isUnit, ← map_intCast (algebraMap R S) m, isUnit_map_iff,
      ← residue_ne_zero_iff_isUnit, map_intCast]
  exact (CharP.intCast_eq_zero_iff (LocalRes K) p m).not

lemma localize (clean : Clean K)
    (p : ℕ) [CharP (LocalRes K) p] (hp : p.Prime)
    (m : Model x k) (prim : Prim k)
    (i : F →+* Ω) (y : (N).pts S) (hy : Anti.up (A) y = via K i x) :
    (∃ j, ¬ (p : ℤ) ∣ δ k j) ∧
    ((N).map ρ rfl y = 0 → ∀ j, j ≠ 3 → (p : ℤ) ∣ k j) := by
  obtain ⟨d, nd, e⟩ := m
  have hv : visible K y = J.map i (Subsingleton.elim _ _) x :=
    (congrArg unRat hy).trans (via_unRat ..)
  have h : Represents K (visible K y) (Int.castRingHom S ∘ k) := by
    constructor
    · obtain ⟨j, hj⟩ := prim p hp
      exact fun hz => hj ((cast_red K p _).mp (congrFun hz j))
    rw [hv, κ_map]
    refine ⟨i d, (_root_.map_ne_zero _).mpr nd, ?_⟩
    funext j
    have := congrArg i (congrFun e j)
    simpa using this
  obtain ⟨hn, hz⟩ := clean y _ h
  rw [δ_map] at hn
  refine ⟨?_, fun h j hj => (cast_red K p _).mp (hz h j hj)⟩
  by_contra! hd
  exact hn (funext fun j => (cast_red K p _).mpr (hd j))

lemma protected_at (clean : Clean K)
    (hp : (A).Good ∧ Nonempty (F →+* Ω) ∨ Nonempty (F →+* K))
    (p : ℕ) [CharP (LocalRes K) p] (hpp : p.Prime)
    (m : Model x k) (prim : Prim k) :
    ∃ j, ¬ (p : ℤ) ∣ δ k j := by
  rcases hp with ⟨g, ⟨i⟩⟩|⟨⟨j⟩⟩
  · obtain ⟨y, hy⟩ := (Anti.bij g).2 (via K i x)
    exact (localize K clean p hpp m prim i y hy).1
  obtain ⟨y, hy⟩ := lift_local K (J.map j (Subsingleton.elim _ _) x)
  exact (localize K clean p hpp m prim ((algebraMap K Ω).comp j) y
    (hy.trans (J.map_map ..))).1

lemma boundary (clean : Clean K) (g : (A).Good) [IsGalois ℚ F]
    (p : ℕ) [CharP (LocalRes K) p] (hpp : p.Prime)
    (odd : ((2 : ℕ) : LocalRes K) ≠ 0)
    (hush : ∀ x : (A).pts K, (2 : ℕ) • x = 0 → x = 0)
    (m : Model x k) (prim : Prim k) (i : F →+* Ω)
    (t : F) (ht : (i t)^2 = p)
    (neg : ∀ τ : Gal(F/ℚ), τ t = -t → τ • x = -x)
    (ram : ∃ σ ∈ localInertia K, σ (i t) = -i t) :
    ∀ j, j ≠ 3 → (p : ℤ) ∣ k j := by
  let z := via K i x
  have hz (σ : GalAbs K) (e : σ (i t) = -i t) : (A).galPts.ρ σ z = -z := by
    let := i.toAlgebra
    let τ := (σ.restrictScalars ℚ).restrictNormal F
    have ed (u) : i (τ u) = σ (i u) := (σ.restrictScalars ℚ).restrictNormal_commutes F u
    have et : τ t = -t := i.injective (by rw [ed, e, map_neg])
    have : (A).galPts.ρ σ z = via K i (τ • x) := by
      change J.map σ.toAlgHom.toRingHom (Subsingleton.elim _ _)
        (J.map i (Subsingleton.elim _ _) x) =
        J.map i (Subsingleton.elim _ _) (J.map τ.toAlgHom.toRingHom (Subsingleton.elim _ _) x)
      rw [GS.map_map, GS.map_map]
      exact (J.map_congr (RingHom.ext ed) _).symm
    rw [this, neg τ et, map_neg]
  obtain ⟨σ, hs, he⟩ := ram
  apply (localize K clean p hpp m prim i (Anti.ext g z)
    ((Anti.ext g).symm_apply_apply _)).2
  refine Anti.red_zero g odd hush z ?_ ⟨σ, hs, hz σ he⟩
  intro τ
  have sq : τ (i t) ^ 2 = (i t)^2 := by rw [← map_pow, ht, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
  · left
    have h := hz (τ*σ) (by change τ (σ (i t)) = _; rw [he, map_neg, e])
    rw [map_mul] at h
    change (A).galPts.ρ τ ((A).galPts.ρ σ z) = _ at h
    rwa [hz σ he, map_neg, neg_inj] at h
  · exact .inr (hz τ e)

end BSD.P8.VII.Twice.DVR

namespace BSD.P8.VII.Twice.DVR

open CategoryTheory Function Common LineBundle IsLocalRing

open BSDSpec.P8.VII
open scoped LocalNorm

variable {F : Type} [Field F] [NumberField F]

private lemma clean_p (p : Nat.Primes) : Clean ℚ_[p] := by
  have : (model ℚ_[p]).GeomConnected := Wind.model_connected p
  apply clean
  intro V hV
  obtain ⟨y, P, Q, he, hv, hu⟩ := Wind.mobility p test map_test (witnessed _) V hV
  refine ⟨y, P, Q, ?_, hv, hu⟩
  exact (congrArg unRat he).trans (by rw [map_add, unRat_pt, unRat_pt])

theorem stable_inTower (hf : InTower F)
    (x : J.pts F) (k : Fin 4 → ℤ) (m : Model x k) (p : Prim k) : Prim (δ k) := by
  let := Places.canonical F
  intro q hq
  let l : Nat.Primes := ⟨q, hq⟩
  have : Fact l.val.Prime := ⟨l.prop⟩
  have : CharP (LocalRes ℚ_[l]) l.val := by apply charP_localRes
  refine protected_at ℚ_[l] (clean_p l) ?_ l.val hq m p
  rcases (Tower.access hf).doors (ratPlace l) with ⟨⟨i⟩⟩|⟨g, -⟩
  · exact .inr ⟨i.toRingHom⟩
  · exact .inl ⟨g, ⟨(IsAlgClosed.lift (R := ℚ)).toRingHom⟩⟩

private lemma ramified (p : ℕ) [Fact p.Prime] (t : AlgebraicClosure ℚ_[p]) (ht : t^2 = p) :
    ∃ σ ∈ localInertia ℚ_[p], σ t = -t := by
  by_contra! h
  obtain ⟨y, hy⟩ := exists_norm_eq_of_inertia_fixed t (fun σ hs =>
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, ht, map_natCast])).resolve_right (h σ hs))
  have hn : ‖(p : ℚ_[p])‖ = ‖y^2‖ := by
    rw [← norm_algebraMap' (AlgebraicClosure ℚ_[p]), map_natCast, ← ht, norm_pow, norm_pow, hy]
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [Padic.norm_p, norm_pow] at hn
  have ny : y ≠ 0 := by rintro rfl; simp at hn; exact (Fact.out : p.Prime).ne_zero hn
  rw [Padic.norm_eq_zpow_neg_valuation ny, ← zpow_natCast, ← zpow_mul, ← zpow_neg_one,
    zpow_right_inj₀ (by linarith) hp.ne'] at hn
  omega

theorem boundary41 [IsGalois ℚ F] (t : F) (ht : t^2 = 41)
    (x : J.pts F) (k : Fin 4 → ℤ) (m : Model x k) (p : Prim k)
    (h : ∀ τ : Gal(F/ℚ), τ t = -t → τ • x = -x) :
    ∀ j, j ≠ 3 → 41 ∣ k j := by
  let l : Nat.Primes := ⟨41, by decide⟩
  have : Fact l.val.Prime := ⟨l.prop⟩
  have : CharP (LocalRes ℚ_[l]) l.val := by apply charP_localRes
  have spot := (Tower.first l (by decide)).mpr (.inl rfl)
  let i : F →+* AlgebraicClosure ℚ_[l] := (IsAlgClosed.lift (R := ℚ)).toRingHom
  have ht' : i t ^ 2 = l.val := by rw [← map_pow, ht, map_ofNat]; rfl
  exact boundary ℚ_[l] (clean_p l) (J.goodAt (ratPlace l) (by decide) (by decide))
    l.val l.prop ((CharP.cast_eq_zero_iff _ l.val 2).not.mpr (by decide))
    (Tower.silent _ ((Tower.order_local (by decide)).mpr spot.2))
    m p i t ht' h (ramified _ _ ht')

end BSD.P8.VII.Twice.DVR

end OAI.NumberTheory.BirchSwinnertonDyer
