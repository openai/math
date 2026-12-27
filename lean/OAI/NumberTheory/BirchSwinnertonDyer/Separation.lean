module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Stream
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Density.Dilation
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Rho
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Rigidity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AVEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactAPI

/-!
# The separation theorem
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Recovery.Model.Density

open BSDSpec Trace Matrix Filter Common
open scoped Classical

/-! ## The rank bound used on each component -/

open CategoryTheory

section

variable {K : Type} [Field K] (A : GS K) [A.IsAV]
open Module

-- Evaluate on a complex basis chosen from the period lattice.
-- This embeds endomorphisms into g copies of a rank-2g lattice.
lemma end_rank [Algebra K ℂ] : finrank ℤ (A ⟶ A) ≤ 2 * A.dim ^ 2 := by
  obtain ⟨ι,b,hb⟩ : ∃ (ι : Type) (b : Basis ι ℂ (A.LieOver ℂ)), ∀ i, b i ∈ A.betti :=
    ⟨_,Basis.ofSpan A.span_betti.ge,fun i ↦ Basis.ofSpan_subset _ ⟨i,rfl⟩⟩
  have := Module.Finite.finite_basis b
  have : Fintype ι := Fintype.ofFinite _
  let f : (A ⟶ A) →ₗ[ℤ] (ι → A.betti) := AddMonoidHom.toIntLinearMap {
    toFun g i := g.onBetti ⟨b i, hb i⟩
    map_zero' := rfl
    map_add' _ _ := rfl
  }
  have hi : Function.Injective f := by
    intro g h he
    have e : g.lieOver ℂ = h.lieOver ℂ :=
      b.ext (fun i ↦ congrArg Subtype.val (congrFun he i))
    refine Faltings.bettiEnd_injective A (LinearMap.ext (fun x ↦ ?_))
    exact Subtype.ext (LinearMap.congr_fun e x.val)
  refine (LinearMap.finrank_le_finrank_of_injective hi).trans ?_
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, A.finrank_betti_av,
    ← finrank_eq_card_basis b, A.finrank_lieOver_eq]
  exact le_of_eq (by ring)

end

abbrev rep {K : Type} [Field K] [NumberField K] (A : GS K) [A.IsAV]
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : Rho (GalAbs K) :=
  Rho.of (A.ρVC ℓ)

lemma large_hom {K : Type} [Field K] [NumberField K] (A : GS K) [A.IsAV] :
    ∀ᶠ ℓ : Nat.Primes in cofinite, ∀ [Algebra ℚ_[ℓ] ℂ],
      (rep A ℓ).homDim (rep A ℓ) ≤ 2 * A.dim ^ 2 := by
  let := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toAlgebra
  filter_upwards [GS.Rigidity.large_end A] with ℓ h alg
  exact (GS.Rigidity.finrank_eq A A ℓ h.2).le.trans (end_rank A)

local notation "G" => GalAbs ℚ

def Control (S : Set G) (g : ℕ) (X : Rho G) : Prop :=
  ∃ (H : Type) (_ : Group H) (f : H →* G), (∀ x, f x ∈ S) ∧
    let V := X.pull f
    V.homDim V ≤ 2 * g ^ 2

lemma large_open (A : GS ℚ) [A.IsAV] {S : Set G} (hs : IsOpen S) (h1 : 1 ∈ S) :
    ∀ᶠ ℓ : Nat.Primes in cofinite, ∀ [Algebra ℚ_[ℓ] ℂ],
      Control S A.dim (rep A ℓ) := by
  obtain ⟨L,hL,hl⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp (hs.mem_nhds h1)
  let : NumberField L := NumberField.mk
  obtain ⟨i,hi⟩ := GalAbs.embedding_surjective L.val
  filter_upwards [large_hom (A.bc (algebraMap ℚ L))] with ℓ h alg
  refine ⟨_,_,(GalAbs.restrict i).toMonoidHom,fun x ↦ hl ?_,?_⟩
  · have : GalAbs.restrict i x ∈ (GalAbs.restrict i).range := ⟨x,rfl⟩
    rw [GalAbs.range_restrict, hi, IntermediateField.fieldRange_val] at this
    exact this
  · have e : ((rep A ℓ).pull (GalAbs.restrict i).toMonoidHom).Iso
        (rep (A.bc (algebraMap ℚ L)) ℓ) := ⟨A.resVpC ℓ i⟩
    rw [A.dim_bc] at h
    exact (e.homDim_eq e).le.trans h

/-! ## Counts on Frobenius -/

open BSDSpec.Recovery BSDSpec.Recovery.Model Polynomial

lemma det_factor {k : Type} [Field k] [Finite k] (A : GS k) [A.IsAV] (d : A.AVWeil) :
    (d.mixedPoly 1 1).eval 0 = ((Nat.card k : ℚ) ^ A.dim)⁻¹ := by
  obtain ⟨p,_⟩ := exists_aux_prime k
  apply (algebraMap ℚ ℚ_[p]).injective
  rw [map_inv₀, map_pow, map_natCast, ← Polynomial.eval_map_apply, map_zero,
    ← d.finiteFactor.charpoly, LinearMap.eval_charpoly, map_zero, zero_sub,
    ← neg_one_smul ℚ_[p], LinearMap.det_smul, A.finrank_Vp, pow_mul, neg_one_sq,
    one_pow, one_mul]
  exact d.det (d.isRealization_Vp p) (A.ffGeo_mul_arith p)

lemma constant_euler (A : AV ℚ) (v : FPlace ℚ) (hv : A.GoodAt v) :
    (A.euler v).eval 0 = ((v.q : ℂ) ^ A.dim)⁻¹ := by
  have := hv.isAV
  obtain ⟨d⟩ := (A.locAV v).special.nonempty_avWeil
  rw [(AV.AVEulerImpl.good_factor A v d).euler, ← map_zero (algebraMap ℚ ℂ),
    Polynomial.eval_map_apply, det_factor, v.card_localRes, AV.dim_special,
    AV.AVEulerImpl.dim_loc, map_inv₀,map_pow,map_natCast]

lemma normalized (T : Target) (p : Nat.Primes) :
    (T.scale p : ℂ) = (T.av.av.euler (ratPlace p)).eval 1 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have h : (T.scale p : ℂ) = (toC (T.P p)).eval (p:ℂ)⁻¹ := by
    change Rat.castHom ℂ _ = _
    rw [Target.scale, hom_eval₂, toC, eval_map]
    simp
    rw [Subsingleton.elim ((Rat.castHom ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]
  rw [h, T.toC_eq, eval_comp, eval_mul, eval_C, eval_X, mul_inv_cancel₀ hp]
  let := invertibleOne (α := ℂ)
  simpa using Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) 1 (T.av.av.euler (ratPlace p))

def packet (A : AV ℚ) (p : Nat.Primes) : Multiset ℂ :=
  (A.euler (ratPlace p)).roots.map (·⁻¹)

lemma packet_pure (A : AV ℚ) :
    ∀ᶠ p in cofinite, ∀ z ∈ packet A p, ‖z‖ = Real.sqrt p.val := by
  have good : ∀ᶠ p in cofinite, A.GoodAt (ratPlace p) := A.eventually_goodAt
  filter_upwards [good] with p hp z hz
  obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hz
  rw [norm_inv, A.weight_good _ hp hw, inv_inv]
  rfl

def reading (T : Target) (p : ℕ) (i : Bool) : ℚ := if i then T.scale p else T.raw p

lemma reads (T : Target) (p x) : accepts T p x ↔ ∃ i, x = reading T p i := by
  simp [accepts,reading]

lemma local_packet (T : Target) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    let A := T.av.av
    let V := rep A.toGS ℓ
    ∀ᶠ p in cofinite,
      let x := (ratPlace p).arithFrob
      V.roots x = packet A p ∧ ∀ i, value V i x = (reading T p i : ℂ) := by
  intro A V
  have good : ∀ᶠ p in cofinite, A.GoodAt (ratPlace p) := A.eventually_goodAt
  filter_upwards [good, eventually_cofinite_ne ℓ] with p hp hne x
  have e : A.euler (ratPlace p) = (V.ρ x⁻¹).charpoly := by
    rw [A.eulerCompatible.eq_frobPoly _ ℓ hne.symm,
      frobPoly_unramified _ _ _ (A.unram_ρVC _ hp _ hne.symm)]
    rfl
  constructor
  · rw [packet,e,← Rho.roots, ← Rho.roots_inv, inv_inv]
  rintro (_|_)
  · have a : value V false x * (V.ρ x⁻¹).charpoly.eval 0 = (V.ρ x⁻¹).charpoly.eval 1 := by
      simpa [value] using baseline V x⁻¹
    rw [← e, constant_euler _ _ hp] at a
    have hn : (p : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    change value V false x * ((p : ℂ) ^ _)⁻¹ = _ at a
    change _ = (T.raw p : ℂ)
    rw [Target.raw,T.g_av, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, normalized, ← a]
    rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hn), mul_one]
  · change (V.ρ x⁻¹).charpoly.eval 1 = _
    rw [← e]
    exact (normalized T p).symm

/-! ## Joint monodromy -/

open scoped BSD.ModuleTop in
lemma soft (A : GS ℚ) [A.IsAV] (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    Soft ℓ (rep A ℓ) := by
  refine soft_baseChange ℓ (A.ρV ℓ) (fun x f ↦ ?_)
  have g : Continuous (fun g ↦ (A.VpRep ℓ).ρ g x) :=
    CRep.continuous_ρ continuous_id' continuous_const
  exact f.continuous_of_finiteDimensional.comp g

lemma joint (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (X Y : Rho G)
    (hx : X.Semisimple) (hy : Y.Semisimple) (sx : Soft ℓ X) (sy : Soft ℓ Y) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n)
      (M : Subgroup (GL n ℂ)) (d : G →* M) (V W : Rho M), Monitor d ∧
      V.Regular ∧ W.Regular ∧ V.pull d = X ∧ W.pull d = Y := by
  let Z := X.prod Y
  let b := Module.finBasis ℂ Z
  let M := zcl (Z.toGL b).range
  let d : G →* M := zfactor _
  have h : Monitor d := {
    red := isReductive_zcl_range ((Z.iso_toGL b).semisimple_iff.mp (hx.prod hy))
    dense := zdense_zfactor _
    closed hc := Monodromy.soft_closed ((sx.prod sy).congr (Z.iso_toGL b)) hc
  }
  have e : (X.prod Y).Iso ((Rho.ofGL M.subtype).pull d) := Z.iso_toGL b
  obtain ⟨V,W,h'⟩ := (Rho.regular_ofGL M).exists_pull_prod h.dense e
  exact ⟨_,_,_,M,d,V,W,h,h'⟩

variable {n : Type} [Fintype n] [DecidableEq n] {M : Subgroup (GL n ℂ)}
  {d : G →* M} {V W : Rho M} {T U : Target}

structure Realizes (T : Target) (d : G →* M) (V : Rho M) : Prop where
  regular : V.Regular
  dim : V.dim = 2 * T.g
  local_eq : ∀ᶠ p in cofinite,
    let x := d (ratPlace p).arithFrob
    V.roots x = packet T.av.av p ∧ ∀ i, value V i x = (reading T p i : ℂ)

lemma realizes (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (hr : V.Regular)
    (e : V.pull d = rep T.av.av.toGS ℓ) : Realizes T d V := by
  refine ⟨hr,?_,?_⟩
  · change (V.pull d).dim = _
    rw [e,T.g_av]
    exact GS.finrank_VpC _ _
  have h := local_packet T ℓ
  dsimp only at h
  rw [← e] at h
  filter_upwards [h] with p hp
  refine ⟨hp.1, ?_⟩
  rintro (_|_)
  · exact hp.2 false
  · change (V.ρ (d _)⁻¹).charpoly.eval 1 = _
    rw [← map_inv]
    exact hp.2 true

lemma model (hne : ¬ T.A.Isogenous U.A) {S : Set G} (hs : IsOpen S) (h1 : 1 ∈ S) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n)
      (M : Subgroup (GL n ℂ)) (d : G →* M) (V W : Rho M), Monitor d ∧
      Realizes T d V ∧ Realizes U d W ∧ ¬ V.Iso W ∧
      Control S T.g (V.pull d) ∧ Control S U.g (W.pull d) := by
  let A := T.av.av.toGS
  let B := U.av.av.toGS
  obtain ⟨ℓ,hA,hB,hfull,hrig⟩ :=
    ((large_open A hs h1).and ((large_open B hs h1).and
      ((GS.Rigidity.large_full A B).and (A.large_rigidity B)))).exists
  let := padicComplex ℓ
  obtain ⟨n,_,_,M,d,V,W,h,r,s,e,f⟩ :=
    joint ℓ _ _ hfull.sa hfull.sb (soft A ℓ) (soft B ℓ)
  refine ⟨n,_,_,M,d,V,W,h,realizes ℓ r e,realizes ℓ s f,fun i ↦ ?_,?_,?_⟩
  · exact hne ((T.isogenous_iff U).mpr (hrig (show (rep A ℓ).Iso (rep B ℓ) from
      e ▸ f ▸ i.pull d)))
  · rw [e,T.g_av]; exact hA
  · rw [f,U.g_av]; exact hB

open Monitor

lemma end_bound {n' : Type} [Fintype n'] [DecidableEq n'] {M' : Subgroup (GL n' ℂ)}
    {d' : G →* M'} {V' : Rho M'}
    (h : Monitor d) (h' : Monitor d') (a : Realizes T d V) (b : Realizes T d' V')
    (hc : Control (visit d' ⁻¹' {1}) T.g (V.pull d)) :
    endSize V ≤ 2 * T.g ^ 2 := by
  obtain ⟨_,_,f,hf,hc⟩ := hc
  refine (endSize_le h h' b.regular ?_ f hf).trans hc
  filter_upwards [a.local_eq,b.local_eq] with p ha hb using ha.1.trans hb.1.symm

lemma counts (h : Monitor d) (a : Realizes T d V) (b : Realizes U d W)
    (hne : ¬ V.Iso W) :
    ∃ p, HasPrimeDensity (disagreement T U) p ∧
      (V.dim ≠ W.dim → p = 1) ∧
      (V.dim = W.dim → 2 ≤ p * (2 * ((endSize V : ℝ) + endSize W))) := by
  refine packets h a.regular b.regular hne ?_ _ ?_
  · obtain ⟨p,hA,hB,ha,hb⟩ := (a.local_eq.and (b.local_eq.and
      ((packet_pure T.av.av).and (packet_pure U.av.av)))).exists
    rw [← hA.1] at ha
    rw [← hB.1] at hb
    have := h.finite
    exact scalars h.red a.regular b.regular _ _
      (by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1)
              (by exact_mod_cast p.property.one_lt : (1:ℝ) < p)) ha hb
  · filter_upwards [a.local_eq,b.local_eq] with p ha hb
    simp only [ha.2,hb.2,disagreement,Set.mem_ofPred_eq,reads,Ne,Rat.cast_inj]
    constructor
    · exact fun h i j e ↦ h ⟨_,⟨i,rfl⟩,j,e⟩
    · rintro h ⟨_,⟨i,rfl⟩,j,e⟩
      exact h i j e

lemma result : Separation := by
  intro T U hne
  obtain ⟨n',_,_,M',d',_,_,h',a',b',-⟩ :=
    model hne isOpen_univ (Set.mem_univ _)
  obtain ⟨n,_,_,M,d,V,W,h,a,b,hi,hA,hB⟩ :=
    model hne (h'.open_visit {1}) (map_one _)
  obtain ⟨p,hp,hd,he⟩ := counts h a b hi
  rw [a.dim,b.dim] at hd he
  refine ⟨p,hp,?_,fun hn ↦ hd (by omega)⟩
  rw [delta, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  by_cases hg : T.g = U.g
  · specialize he (by omega)
    have hn : 0 ≤ p := by
      by_contra! hn
      exact (show (0 : ℝ) < 2 by norm_num).not_ge
        (he.trans (mul_nonpos_of_nonpos_of_nonneg hn.le (by positivity)))
    let g := max 1 (T.g : ℝ)
    have hb (x : ℕ) (hx : x ≤ 2 * T.g ^ 2) : (x : ℝ) ≤ 2 * g ^ 2 := by
      refine le_trans (b := 2 * (T.g : ℝ) ^ 2) (by exact_mod_cast hx) ?_
      gcongr
      exact le_max_right ..
    refine he.trans (mul_le_mul_of_nonneg_left ?_ hn)
    change _ ≤ 8 * g ^ 2
    linarith [hb _ (end_bound h h' a a' hA), hb (endSize W) (hg.symm ▸ end_bound h h' b b' hB)]
  · rw [hd (by omega)]
    nlinarith [le_max_left (1:ℝ) (T.g:ℝ)]

end BSD.P5.Recovery.Model.Density

namespace BSDSpec.Recovery.Model

public theorem separation : Separation :=
  BSD.P5.Recovery.Model.Density.result

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
