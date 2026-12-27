module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Letter.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Letter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Relation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty.Swan

/-!
# Replaying the local computation

First, ramification.

Identify the groups in the statement with the usual internal
ramification groups. Projection of absolute upper groups takes care
of possible coarse-graining (Herbrand's theorem).
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

namespace BSDSpec.Sonar.Postcard.Letter

open Abelian Trace BSD BSD.Common NumberField Filter

variable {K : Type} [Field K] [NumberField K] [Places K]
  (v : FPlace K) (L : Ext K)

local notation "F" => standard K

omit [NumberField K] [Places K] in
private theorem restr_eq : restr L = (GalAbs.quotient L.val).toMonoidHom := by
  apply MonoidHom.ext
  intro σ
  exact AlgEquiv.ext fun x => L.val.injective
    ((σ.restrictNormal_commutes L x).trans (GalAbs.quotient_apply L.val σ x).symm)

private theorem lower_eq [NumberField L] [Places L] :
    lower F v L = (v.over L.val).lower K := by
  funext i
  have m : {x : 𝓞 L | ((F).prolong v).abs (x : L) < 1} =
      ((v.over L.val).asIdeal : Set (𝓞 L)) := by
    ext x
    change _ ↔ x ∈ (v.over L.val).asIdeal
    rw [← FPlace.abs_lt_one_iff_mem, v.abs_over]
    rfl
  rw [lower, m, Ideal.span_eq]
  rfl

private theorem lowers : Herbrand.IsLower (lower F v L) := by
  have := NumberField.of_module_finite K L
  let := Trace.choices L
  rw [lower_eq]
  exact FPlace.isLower ..

private theorem image_absUpper (u : ℝ) :
    (v.absUpper u).map (restr L) =
      lower F v L (lowerIndex F v L u) := by
  have := NumberField.of_module_finite K L
  let := Trace.choices L
  change _ = Herbrand.upper (lower F v L) u
  rw [restr_eq, v.map_absUpper, lower_eq]
  rfl

open scoped LocalNorm in
private theorem closed_absUpper (u : ℝ) :
    IsClosed (v.absUpper u : Set (GalAbs K)) := by
  have q : IsClosed (localUpper v.Completion u : Set (GalAbs v.Completion)) := by
    rw [localUpper, Subgroup.coe_iInf]
    exact isClosed_iInter fun L =>
      (Set.toFinite (localUpperOver v.Completion L u).carrier).isClosed.preimage
        (GalAbs.quotient L.val).continuous
  exact (q.isCompact.image v.loc.continuous).isClosed

public theorem upper_eq (u : ℝ) :
    upper F v u = v.absUpper u := by
  apply le_antisymm
  · intro σ hσ
    by_contra h
    have nh : {t | t * σ ∉ v.absUpper u} ∈ nhds (1 : GalAbs K) :=
      (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
        ((closed_absUpper v u).isOpen_compl.mem_nhds (by simpa using h))
    obtain ⟨L,hL⟩ := GalAbs.exists_quotient_ker_subset nh
    have : restr L σ ∈ (v.absUpper u).map (restr L) := by
      rw [image_absUpper]
      exact Subgroup.mem_iInf.mp hσ L
    obtain ⟨t,ht,e⟩ := this
    have hh : restr L (t*σ⁻¹) = 1 := by rw [map_mul, map_inv, e, mul_inv_cancel]
    rw [restr_eq] at hh
    exact hL (show t * σ⁻¹ ∈ _ from hh) (by simpa using ht)
  · apply le_iInf
    intro L
    rw [← image_absUpper]
    exact fun t ht => ⟨t,ht,rfl⟩

public abbrev send : GalAbs v.Completion →* Gal(L/K) :=
  (restr L).comp v.loc.toMonoidHom

public theorem send_open :
    IsOpen ((send v L).ker : Set (GalAbs v.Completion)) := by
  rw [send, restr_eq]
  exact (GalAbs.quotient_openKer L.val).preimage v.loc.continuous

public theorem send_phi : send v L (phi v) = geo F L v :=
  congrArg (restr L) (map_inv v.loc _)

public theorem send_imageI :
    (localInertia v.Completion).map (send v L) = imageI F v L := by
  rw [send, ← Subgroup.map_map]
  rfl

public theorem send_lower (u : ℝ) :
    (localUpper v.Completion u).map (send v L) =
      lower F v L (lowerIndex F v L u) := by
  rw [send, ← Subgroup.map_map]
  exact image_absUpper v L u

public theorem send_coprime
    (W : Subgroup (GalAbs v.Completion)) (hw : W ≤ localWild v.Completion)
    (ℓ : Nat.Primes) (hne : ℓ ≠ v.p) :
    (Nat.card (W.map (send v L)) : ZMod ℓ) ≠ 0 := by
  intro z
  have hres : (ℓ.val : LocalRes v.Completion) ≠ 0 := by
    have := v.charP_localRes
    rw [Ne, CharP.cast_eq_zero_iff _ v.p.val, Nat.prime_dvd_prime_iff_eq v.p.2 ℓ.2]
    exact fun h => hne (Subtype.ext h.symm)
  obtain ⟨⟨x,hx⟩,he⟩ := exists_prime_orderOf_dvd_card' _ ((ZMod.natCast_eq_zero_iff ..).mp z)
  obtain ⟨g,hg,rfl⟩ := hx
  obtain ⟨m,hc,hm⟩ := exists_pow_wild hres (hw hg)
    ((send_open v L).mem_nhds (send v L).ker.one_mem)
  rw [Padic.norm_natCast_eq_one_iff, ℓ.property.coprime_iff_not_dvd] at hc
  apply hc
  rw [← he]
  exact orderOf_dvd_of_pow_eq_one (Subtype.ext ((map_pow (send v L) g m).symm.trans hm))

public theorem reynolds
    (I : Subgroup (GalAbs v.Completion)) [I.Normal] (W : Subgroup Gal(L/K))
    (e : I.map (send v L) = W) :
    ∃ s : W → I, (∀ i, send v L (s i) = i) ∧
      ∀ U : Rho (GalAbs v.Completion), (send v L).ker ⊓ I ≤ U.ρ.ker →
        ∀ f, (Schur.fixed I U).char f = avg fun i => U.char (f * s i) := by
  let p : I →* W := ((send v L).comp I.subtype).codRestrict W fun i => e.le ⟨i,i.property,rfl⟩
  have surj : Function.Surjective p := by
    intro i
    obtain ⟨t,ht,eq⟩ := e.ge i.property
    exact ⟨⟨t,ht⟩,Subtype.ext eq⟩
  obtain ⟨s,hs⟩ := surj.hasRightInverse
  refine ⟨s, fun i => congrArg Subtype.val (hs i), ?_⟩
  intro U h f
  let := Fintype.ofFinite W
  have hk : p.ker ≤ U.ρ.ker.comap I.subtype :=
    fun i hi => h ⟨congrArg Subtype.val (show p i = 1 from hi),i.property⟩
  refine (trace_inertia U.ρ I p hk s hs (Schur.liftN I f)).trans ?_
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  rfl

public abbrev holds (U : Rho (GalAbs v.Completion)) (I : Subgroup (GalAbs v.Completion)) :=
  Module.finrank ℂ (inertiaSpace U.ρ I)

open MeasureTheory

private theorem correct {A : Points K} (P : Polynomial ℤ) (d : ℝ → ℕ) (c : ℚ)
    (hp : RightPoly F A v P)
    (hd : ∀ x : Pack v A, ∀ u, holds v x.U (localUpper v.Completion u) = d u)
    (hc : IntegrableOn (fun u => (2 : ℝ)*A.dim - d u) (Set.Ioi (-1)) ∧
      (c : ℝ) = ∫ u in Set.Ioi (-1 : ℝ), (2 : ℝ)*A.dim - d u)
    (nat : c = 0 ∨ ∃ x : Pack v A, x.U.dim = 2*A.dim ∧ ∃ m : ℕ,
      (∫ u in Set.Ioi (-1 : ℝ), (x.U.dim : ℝ) - holds v x.U (localUpper v.Completion u)) = m) :
    Correct F A v P d c := by
  have hnat : ∃ m : ℕ, c = m := by
    rcases nat with rfl | ⟨x, dim, m, e⟩
    · exact ⟨0, by simp⟩
    simp_rw [dim, hd, Nat.cast_mul, Nat.cast_ofNat] at e
    exact ⟨m, by exact_mod_cast hc.2.trans e⟩
  refine ⟨hp, ?_, hnat, hc⟩
  intro ℓ _ H hne u
  let x : Pack v A := ⟨ℓ,hne,H⟩
  have e : Representation.invariants (H.ρ.comp (upper F v u).subtype) =
      inertiaSpace x.U.ρ (localUpper v.Completion u) := by
    rw [upper_eq, FPlace.absUpper]
    ext z
    rw [Representation.mem_invariants, mem_inertiaSpace]
    exact ⟨fun h t ht => h ⟨v.loc t,t,ht,rfl⟩,
      by rintro h ⟨_,t,ht,rfl⟩; exact h t ht⟩
  rw [e]
  exact hd x u

public theorem stop : ∃ N, 0 < N ∧ lower F v L N = ⊥ :=
  ((eventually_gt_atTop 0).and (lowers v L).eventually_bot).exists

public theorem index_zero {u : ℝ} : lowerIndex F v L u = 0 ↔ u ≤ 0 :=
  Herbrand.psi_eq_zero _

/-- Upper step integral (as in `Herbrand.IsLower.integral`, here
allowing a special value at index zero). -/
public theorem integrate (g : ℕ) (d : ℕ → ℕ)
    (N : ℕ) (hn : 0 < N ∧ lower F v L N = ⊥)
    (tail : ∀ u : ℝ, 0 < u → lower F v L (lowerIndex F v L u) = ⊥ →
      d (lowerIndex F v L u) = 2*g) :
    IntegrableOn (fun u => (2 : ℝ)*g - d (lowerIndex F v L u)) (Set.Ioi (-1)) ∧
    (readConductor F v L g d N : ℝ) =
      ∫ u in Set.Ioi (-1 : ℝ), (2 : ℝ)*g - d (lowerIndex F v L u) := by
  let endp := Herbrand.endpoint (lower F v L)
  let S i := Set.Ioc (endp i) (endp (i+1))
  have mono : StrictMono endp := Herbrand.strictMono_endpoint _
  let f i := (S i).indicator (fun _ => (2 : ℝ)*g - d i)
  have eq : Set.EqOn (fun u => (2 : ℝ)*g - d (lowerIndex F v L u))
      (fun u => ∑ i ∈ Finset.range N, f i u) (Set.Ioi (-1)) := by
    intro u hu
    have m (i) : u ∈ S i ↔ lowerIndex F v L u = i := by
      cases i with
      | zero =>
        replace hu : -1 < u := hu
        simp [S, endp, hu, index_zero]
      | succ i => exact (Herbrand.psi_eq_succ _).symm
    dsimp only
    rw [Finset.sum_eq_single (lowerIndex F v L u)]
    · symm
      exact Set.indicator_of_mem ((m _).mpr rfl) _
    · exact fun i _ hi => Set.indicator_of_notMem (fun h => hi ((m i).mp h).symm) _
    · intro hl
      rw [Finset.mem_range, not_lt] at hl
      have hp : 0 < u := lt_of_not_ge (fun h => (hn.1.trans_le hl).ne'
        ((index_zero v L).mpr h))
      have bot := le_bot_iff.mp (((lowers v L).anti hl).trans (le_of_eq hn.2))
      simp [f, tail u hp bot]
  have hi (i) : IntegrableOn (f i) (Set.Ioi (-1)) := by
    refine Integrable.integrableOn ?_
    exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
  refine ⟨(integrableOn_congr_fun eq measurableSet_Ioi).mpr ?_, ?_⟩
  · exact integrable_finsetSum _ (fun i _ => hi i)
  rw [setIntegral_congr_fun measurableSet_Ioi eq, integral_finsetSum _ (fun i _ => hi i)]
  unfold readConductor
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  have sub : S i ⊆ Set.Ioi (-1) :=
    fun _ hu => (mono.monotone (Nat.zero_le i)).trans_lt hu.1
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr sub,
    setIntegral_const, Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr (mono (Nat.lt_succ_self i)).le),
    Herbrand.endpoint_sub, smul_eq_mul]

end BSDSpec.Sonar.Postcard.Letter

end

/-!
## Euler and profile readout from positive lifts

Given lifted positive-degree characteristic polynomials for a query,
we prove the recovery equation and output profile:
* Recover quietness on the specified inertia kernel just by comparing
  the lifted polynomials and using Cayley–Hamilton.
* Average on its invariants and on wild groups.
-/

set_option autoImplicit false

noncomputable section

namespace BSDSpec.Sonar.Postcard.Letter

open Trace Abelian BSD BSD.Common

variable {K : Type} [Field K] [NumberField K] [Places K]

local notation "F" => standard K

section Euler

variable {A : Points K} (v : FPlace K) (x : Pack v A) (ok : EulerOk A)

local notation "I" => localInertia v.Completion

include ok

open Polynomial in
private theorem euler_fixed {P : Polynomial ℤ} (hp : RightPoly F A v P) :
    toC P = ((Schur.fixed I x.U).ρ (phi v)).charpoly := by
  let := x.alg
  have ee : IsEuler A A.euler := Classical.epsilon_spec ok.euler.exists
  have hne : ¬ x.ℓ.val ∣ q ((F).index v) := mt (Prolong.dvd_q_iff v _).mp x.ne
  obtain ⟨_, hw⟩ := ee _ x.ℓ hne x.H
  obtain ⟨W,f,hW,hf,d⟩ := hw _ _ ((F).arithmetic v)
  have we : W = inertiaSpace x.U.ρ I := by
    ext a
    rw [hW, mem_inertiaSpace]
    simp_rw [← (F).mem_inertia v]
    constructor
    · exact fun h g hg => h (v.loc g) ⟨g,hg,rfl⟩
    · rintro h _ ⟨g,hg,rfl⟩
      exact h g hg
  subst W
  have fe : f = (Schur.fixed I x.U).ρ (phi v) := by
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rw [hf]
    change _ = x.H.ρ (v.loc (phi v)) a
    rw [phi, map_inv v.loc]
    rfl
  subst f
  refine hp.trans ?_
  rw [d, reverse, reverse_natDegree,
    natTrailingDegree_eq_zero.mpr (Or.inr (constant_ne_zero _ _)),
    Nat.sub_zero, reverse, reflect_reflect]

private theorem degree_fixed {P : Polynomial ℤ} (hp : RightPoly F A v P) :
    holds v x.U I = P.natDegree := by
  have h := congrArg Polynomial.natDegree (euler_fixed v x ok hp)
  rw [toC, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
    LinearMap.charpoly_natDegree] at h
  exact h.symm

end Euler

/-! ## Two averaging calculations -/

private theorem avg_map {α : Type} [Finite α] {R : Type} [CommRing R]
    (f : R →+* ℂ) (hf : Function.Injective f)
    (ℓ : Nat.Primes) (r : R →+* ZMod ℓ)
    (c : α → ℂ) (z : α → ZMod ℓ) (lift : ∀ i, ∃ a, f a = c i ∧ r a = z i)
    (unit : (Nat.card α : ZMod ℓ) ≠ 0)
    (d : ℕ) (h : (d : ℂ) = avg c) : (d : ZMod ℓ) = avg z := by
  let := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at unit
  have ne0 : Fintype.card α ≠ 0 := fun e => unit (by rw [e, Nat.cast_zero])
  choose b hb he using lift
  have eq : (d : R) * Fintype.card α = ∑ i, b i := by
    apply hf
    simp only [map_mul, map_natCast, map_sum, hb]
    exact (eq_div_iff (by exact_mod_cast ne0)).mp h
  apply (eq_div_iff unit).mpr
  simpa only [map_mul, map_natCast, map_sum, he] using congrArg r eq

section

variable (v : FPlace K) (A : Points K) (L : Ext K)
  (ℓ : Nat.Primes) (t : Gal(L/K) → Polynomial (ZMod ℓ))
  (D : Fin (2*A.dim) → imageI (standard K) v L → Polynomial ℤ)

local notation "I" => localInertia v.Completion

/-- Positive lifts are accurate; also table gives traces on inertia mod ℓ. -/
public structure Faithful : Prop where
  av : A.IsAV
  big : Big F v A.dim ℓ
  ok : EulerOk A
  shape : A.CountShape
  positive (x : Pack v A) (j : Fin (2*A.dim)) (i : imageI F v L) (a : GalAbs v.Completion)
    (ha : a ∈ I) (hi : send v L a = i) :
    toC (D j i) = (x.U.ρ (phi v ^ (j.val+1) * a)).charpoly
  traces : ∃ f : ℤ_[ℓ] →+* ℂ, Function.Injective f ∧
    ∀ x : Pack v A, ∀ a ∈ I, ∃ b, f b = x.U.char a ∧
      PadicInt.toZMod b = -(t (send v L a)).nextCoeff

private abbrev QuietJ := (send v L).ker ⊓ I

local notation "J" => QuietJ v L

variable {v A L ℓ t D} (h : Faithful v A L ℓ t D) (x : Pack v A)
include h

private theorem Faithful.dim : x.U.dim = 2*A.dim := by
  let := x.alg
  exact h.shape.dimH1 _ x.H

private theorem Faithful.tr (a) (ha : a ∈ J) : x.U.char a = x.U.char 1 := by
  apply trace_eq_missing _ _ (phi v) a 1 rfl
  rintro (_|n) hn hm
  · exact False.elim (by omega)
  · let j : Fin (2*A.dim) := ⟨n, hm.trans_eq (h.dim x)⟩
    unfold Rho.roots
    change (x.U.ρ (phi v ^ (j.val+1) * a)).charpoly.roots =
      (x.U.ρ (phi v ^ (j.val+1) * 1)).charpoly.roots
    rw [← h.positive x j 1 a ha.2 ha.1, ← h.positive x j 1 1 (I).one_mem (map_one _)]

private theorem Faithful.calm :
    J ⊓ localWild v.Completion ≤ x.U.ρ.ker ∧
    (∀ (j : Fin (2*A.dim)) (i : imageI F v L) (a : I), send v L a = i →
      ((toC (D j i)).roots.filter (fun z => ‖z‖ < (v.q^(j.val+1) : ℕ))).sum =
      (Schur.fixed J x.U).char (phi v ^ (j.val+1) * a)) := by
  have op := send_open v L
  have := (send v L).ker.quotient_finite_of_isOpen op
  obtain ⟨wild,low⟩ := slice h.av x J
    (((send v L).ker.isClosed_of_isOpen op).inter (isClosed_localInertia _))
    inf_le_right (rel_inter _ _) (h.tr x)
  refine ⟨wild, fun j i a ha => ?_⟩
  rw [h.positive x j i _ a.property ha, ← Rho.roots,
    low (j.val+1) (Nat.succ_pos _) a a.property, Rho.sum_roots]

private theorem Faithful.pack : Nonempty (Pack v A) := by
  let := Classical.choice (h.ok.algebra ℓ)
  exact ⟨⟨ℓ,h.big.2.1,Classical.choice (h.ok.h1 ℓ)⟩⟩

public theorem Faithful.recover {P : Polynomial ℤ} (hp : RightPoly F A v P)
    (hb : Box (2*A.dim) v.q P) (hne : P.coeff 0 ≠ 0) :
    Recover F v L A.dim D P := by
  obtain ⟨y⟩ := h.pack
  refine ⟨hb,hne,fun j => ?_⟩
  obtain ⟨s,hs,e⟩ := reynolds v L I _ (send_imageI v L)
  rw [euler_fixed v y h.ok hp, ← Rho.roots, Rho.sum_roots_pow,
    (Schur.fixed_fixed I y.U J inf_le_right).char_eq,
    e _ (Schur.fixed_ker J y.U)]
  exact congrArg avg (funext (fun i => ((h.calm y).2 j i (s i) (hs i)).symm))

private theorem Faithful.wild {u : ℝ} (hu : 0 < u) (P : Polynomial ℤ) :
    let S := localUpper v.Completion u
    let i := lowerIndex F v L u
    holds v x.U S = readDim F v L ℓ t P i ∧
    (lower F v L i = ⊥ → holds v x.U S = 2*A.dim) := by
  intro S i
  let W := lower F v L i
  have hw : S ≤ localWild _ := localUpper_le_wild _ hu
  have hi : S ≤ I := hw.trans (localWild_le_inertia _)
  have he : S.map (send v L) = W := send_lower v L u
  have hk : (send v L).ker ⊓ S ≤ x.U.ρ.ker :=
    (le_inf (inf_le_inf le_rfl hi) (inf_le_right.trans hw)).trans (h.calm x).1
  constructor
  · rw [readDim, _root_.ite_eq_right (show i ≠ 0 from mt (index_zero v L).mp hu.not_ge)]
    obtain ⟨f,hf,hf'⟩ := h.traces
    obtain ⟨s,hs,e⟩ := reynolds v L S W he
    have un : (Nat.card W : ZMod ℓ) ≠ 0 := by
      rw [← he]
      exact send_coprime v L S hw ℓ h.big.2.1
    have small : holds v x.U S < ℓ.val :=
      lt_of_le_of_lt (Submodule.finrank_le _)
        ((h.dim x).trans_lt ((Nat.le_add_right ..).trans_lt h.big.1))
    refine (ZMod.val_natCast_of_lt small).symm.trans (congrArg ZMod.val ?_)
    apply avg_map f hf ℓ PadicInt.toZMod (fun a : W => x.U.char (s a)) _ _ un
    · simpa only [Rho.char_one, one_mul] using! e x.U hk 1
    · intro a
      simpa only [hs a] using hf' x _ (hi (s a).property)
  · intro bot
    have hks : S ≤ x.U.ρ.ker := by
      intro a ha
      have : send v L a ∈ W := he.le ⟨a,ha,rfl⟩
      exact hk ⟨(show W ≤ ⊥ from bot.le) this,ha⟩
    exact (Schur.fixed_self S x.U hks).dim_eq.trans (h.dim x)

public theorem Faithful.read {P : Polynomial ℤ} (hp : RightPoly F A v P)
    (N : ℕ) (hn : 0 < N ∧ lower F v L N = ⊥) :
    let d := readDim F v L ℓ t P
    Correct F A v P (fun u => d (lowerIndex F v L u)) (readConductor F v L A.dim d N) := by
  intro d
  apply correct _ _ _ _ hp
  · intro y u
    rcases lt_or_ge 0 u with hu|hu
    · exact (h.wild y hu P).1
    · rw [localUpper_nonpos _ hu, degree_fixed v y h.ok hp]
      simp [d, readDim, (index_zero v L).mpr hu]
  · obtain ⟨y⟩ := h.pack
    apply integrate v L A.dim d N hn
    intro u hu bot
    exact (h.wild y hu P).1.symm.trans ((h.wild y hu P).2 bot)
  · obtain ⟨y⟩ := h.pack
    exact .inr ⟨y,h.dim y,Duty.monodromy y.U (h.tr y) (h.calm y).1 (send_open v L)⟩

end

open Polynomial in
public theorem good {A : Points K} (v : FPlace K) (ok : EulerOk A) (h : A.CountShape)
    (good : A.Good ((F).index v)) {P : Polynomial ℤ} (hp : RightPoly F A v P) :
    Correct F A v P (fun _ => 2*A.dim) 0 := by
  apply correct _ _ _ _ hp
  · intro x u
    let := x.alg
    have dim : x.U.dim = 2*A.dim := h.dimH1 _ x.H
    have deg : P.natDegree = 2*A.dim := by
      have dp := congrArg Polynomial.natDegree hp
      rw [toC, natDegree_map_eq_of_injective Int.cast_injective, reverse_natDegree,
        (h.good_iff _).mp good,
        natTrailingDegree_eq_zero.mpr (Or.inr (by rw [h.coeff]; exact one_ne_zero)),
        Nat.sub_zero] at dp
      exact dp
    have hl : localUpper v.Completion u ≤ localInertia _ := by
      rcases lt_or_ge 0 u with hu|hu
      · exact (localUpper_le_wild _ hu).trans (localWild_le_inertia _)
      · exact (localUpper_nonpos _ hu).le
    apply le_antisymm ((Submodule.finrank_le _).trans (le_of_eq dim))
    rw [← deg, ← degree_fixed v x ok hp]
    exact Submodule.finrank_mono (fun _ hz => mem_inertiaSpace _ _ |>.mpr
      (fun g hg => (mem_inertiaSpace _ _).mp hz g (hl hg)))
  · simp
  · exact .inl rfl

end BSDSpec.Sonar.Postcard.Letter

end
end OAI.NumberTheory.BirchSwinnertonDyer
