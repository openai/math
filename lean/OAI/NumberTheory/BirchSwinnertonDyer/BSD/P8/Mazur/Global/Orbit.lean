module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta.Delta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Speed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta.Manifest
import Mathlib.RingTheory.PowerSeries.Substitution
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# Local transitivity on nonzero p-torsion

Given the supersingular Frobenius law on the good model, we prove
transitivity (hence in particular irreducibility) directly,
using power series arcs.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Global

open Common Cubic Delta Comparator.Elliptic Y Arc PowerSeries IsLocalRing
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

/-! ### Specializing an Eisenstein relation -/

lemma prime_ker {L : Type} [Field L] [Algebra ℤ_[p] L]
    (f : R p →ₐ[ℤ_[p]] L) (hX : f X ≠ 0) {s : R p}
    (cs : constantCoeff s = p.val) (hs : f s = 0) :
    RingHom.ker f = Ideal.span {s} := by
  refine le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot
    (IsNoetherian.noetherian _) le_rfl ?_) ((Ideal.span_singleton_le_iff_mem ..).mpr hs)
  rw [jacobson_eq_maximalIdeal _ bot_ne_top]
  intro z (hz : f z = 0)
  have : constantCoeff z ∈ maximalIdeal ℤ_[p] :=
    fun h => ((isUnit_iff_constantCoeff.mpr h).map f).ne_zero hz
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
  obtain ⟨c, hc⟩ := this
  obtain ⟨u, hu⟩ := (X_dvd_iff (φ := z - s * C c)).mpr (by simp [cs, hc])
  have fu : f u = 0 := (mul_eq_zero.mp (show f X * f u = 0 by
    rw [← map_mul, ← hu, map_sub, map_mul, hz, hs, zero_mul, sub_self])).resolve_left hX
  exact Submodule.mem_sup.mpr
    ⟨s * C c, Ideal.mem_span_singleton.mpr ⟨_, rfl⟩,
      X * u, Ideal.mul_mem_mul X_prime.not_isUnit fu, by rw [← hu]; abel⟩

lemma conjugate_lift {Z B L M : Type} [CommRing Z] [CommRing B] [Field L] [Field M]
    [Algebra Z B] [Algebra Z L] [Algebra Z M] [IsAlgClosed M] [Algebra.IsAlgebraic Z L]
    (hinj : Function.Injective (algebraMap Z L))
    (f : B →ₐ[Z] L) (g : B →ₐ[Z] M) (h : RingHom.ker f = RingHom.ker g) :
    ∃ σ : L →+* M, ∀ x, σ (f x) = g x := by
  let I := RingHom.ker f
  have : I.IsPrime := RingHom.ker_isPrime f
  let F := Ideal.Quotient.liftₐ I f (fun _ => id)
  let G := Ideal.Quotient.liftₐ I g (fun _ hx => h.le hx)
  let := F.toAlgebra
  let := G.toAlgebra
  have : Module.IsTorsionFree (B ⧸ I) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (RingHom.lift_injective_of_ker_le_ideal I _ le_rfl)
  have : Module.IsTorsionFree (B ⧸ I) M :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (RingHom.lift_injective_of_ker_le_ideal I _ h.ge)
  have : IsScalarTower Z (B ⧸ I) L := .of_algebraMap_eq fun z => (F.commutes z).symm
  have : Algebra.IsAlgebraic (B ⧸ I) L := .extendScalars (fun x y e =>
    hinj ((F.commutes x).symm.trans ((congrArg F e).trans (F.commutes y))))
  let σ : L →ₐ[B ⧸ I] M := IsAlgClosed.lift
  exact ⟨σ.toRingHom, fun x => σ.commutes (Ideal.Quotient.mk I x)⟩

abbrev L (p : Primes) := AlgebraicClosure ℚ_[p]

lemma conjugate (f g : R p →ₐ[ℤ_[p]] L p)
    (h : RingHom.ker f = RingHom.ker g) :
    ∃ σ : GalAbs ℚ_[p], ∀ x, σ (f x) = g x := by
  have : Algebra.IsAlgebraic ℤ_[p] (L p) :=
    ⟨fun _ => (IsFractionRing.isAlgebraic_iff ℤ_[p] ℚ_[p] (L p)).mpr
      (Algebra.IsAlgebraic.isAlgebraic _)⟩
  have i : Function.Injective (algebraMap ℤ_[p] (L p)) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (L p)]
    exact (algebraMap ℚ_[p] (L p)).injective.comp (IsFractionRing.injective ..)
  obtain ⟨σ, hσ⟩ := conjugate_lift i f g h
  have c : σ.comp (algebraMap ℚ_[p] (L p)) = algebraMap ℚ_[p] (L p) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) ?_
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
    exact RingHom.ext (fun x =>
      (congrArg σ (f.commutes x).symm).trans ((hσ _).trans (g.commutes x)))
  let a : L p →ₐ[ℚ_[p]] L p := { σ with commutes' := DFunLike.congr_fun c }
  exact ⟨AlgEquiv.ofBijective a (Algebra.IsAlgebraic.algHom_bijective a), hσ⟩

/-! ### Arc parameterization of the reduction kernel -/

open scoped Integral in
lemma hit {K : Type} [NontriviallyNormedField K] [LocalFld K] [NormedAlgebra ℚ_[p] K]
    {x : R p} (h0 : constantCoeff x = 0) (h1 : IsUnit (coeff 1 x))
    (b : LocalInt K) (hb : b ∈ maximalIdeal (LocalInt K)) :
    ∃ f : R p →ₐ[ℤ_[p]] LocalInt K, f x = b := by
  obtain ⟨f, h⟩ := exists_ev p (1+b) (by simpa using hb)
  rw [t, map_add, map_one, add_right_inj] at h
  refine ⟨f.comp (substAlgHom (HasSubst.substInvOfIsUnit x h1)), ?_⟩
  rw [AlgHom.comp_apply, coe_substAlgHom, subst_substInvOfIsUnit_right x h0, h]

lemma on_unique {S : Type} [CommRing S] [IsLocalRing S]
    {V : WeierstrassCurve S} {P Q : Point V} {x z w : S}
    (h : On P x z) (k : On Q x w)
    (hx : residue S x = 0) (hz : residue S z = 0) (hw : residue S w = 0) : P = Q := by
  let u := Point.factor V x z + w * (V.a₃ - V.a₄*x - V.a₆*(z+w))
  have hu : IsUnit u := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff]
    simp [u, Point.factor, hx, hz, hw]
  have he := h.cube.trans k.cube.symm
  have : z = w := hu.mul_left_cancel (by
    dsimp only [u, Point.factor] at *
    linear_combination he)
  exact h.unq (this ▸ k)

variable {V : WeierstrassCurve ℤ_[p]} [V.IsElliptic]
variable {q : (grp V).pts (R p)}

open scoped LocalNorm
abbrev O (p : Primes) := LocalInt (L p)
local instance : Algebra ℤ_[p] (O p) := LocalInt.alg ℚ_[p] _

open scoped Integral in
lemma hit_along {K : Type} [NontriviallyNormedField K] [LocalFld K] [NormedAlgebra ℚ_[p] K]
    {x : R p} (h0 : constantCoeff x = 0) (h1 : IsUnit (coeff 1 x))
    (j : K →ₐ[ℚ_[p]] L p) (nj : ∀ z, ‖j z‖ = ‖z‖)
    (b : O p) (hb : b ∈ maximalIdeal (O p)) (r : K) (hr : j r = b) :
    ∃ f : R p →ₐ[ℤ_[p]] O p, f x = b := by
  have n : ‖r‖ < 1 :=
    calc ‖r‖ = ‖j r‖ := (nj r).symm
      _ < 1 := hr ▸ (LocalInt.mem_maximalIdeal_iff (x := b)).mp hb
  let y : LocalInt K := ⟨r, n.le⟩
  obtain ⟨f, h⟩ := hit h0 h1 y (LocalInt.mem_maximalIdeal_iff.mpr n)
  let i : LocalInt K →ₐ[ℤ_[p]] O p :=
    { LocalInt.map j.toRingHom nj with
      commutes' := fun z =>
        Subtype.ext (j.commutes (z : ℚ_[p])) }
  exact ⟨i.comp f, (congrArg i h).trans (Subtype.ext hr)⟩

open IntermediateField in
open scoped Integral in
lemma hit_arc {x : R p} (h0 : constantCoeff x = 0) (h1 : IsUnit (coeff 1 x))
    (b : O p) (hb : b ∈ maximalIdeal (O p)) : ∃ f : R p →ₐ[ℤ_[p]] O p, f x = b := by
  let K := ℚ_[p]⟮(b : L p)⟯
  have : FiniteDimensional ℚ_[p] K :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have : LocalFld K := by infer_instance
  exact hit_along (K := K) h0 h1 K.val (fun _ => rfl) b hb
    ⟨_, mem_adjoin_simple_self ℚ_[p] (b : L p)⟩ rfl

lemma specialize_arc (t : Tangent q (dg V))
    (P : (grp V).pts (O p)) (hP : (grp V).map (residue (O p)) rfl P = 0) :
    ∃ f : R p →ₐ[ℤ_[p]] (O p), (grp V).mapPts f q = P := by
  have ht : Tangent q ((1 : ℤ_[p]) • dg V) := by simpa
  obtain ⟨x, z, c, hx, dx, hz⟩ := coords ht
  obtain ⟨u, v, d⟩ := (xz_iff P).mp (by
    apply ((Plane.xz.chart V).contains_map_local_iff P (residue (O p)) rfl).mp
    have := (xz_iff _).mpr (show ∃ a b, On ((grp V).map (residue (O p)) rfl P) a b from
      hP.symm ▸ ⟨_, _, on_zero⟩)
    exact this)
  have e := d.forward (residue (O p)) rfl
  rw [hP] at e
  obtain ⟨hu, hv⟩ := e.eq on_zero
  obtain ⟨f, h⟩ := hit_arc hx (by rw [dx]; exact isUnit_one) u ((residue_eq_zero_iff _).mp hu)
  have c' : On ((grp V).mapPts f q) (f x) (f z) :=
    c.forward (g := algebraMap ℤ_[p] (O p)) f (RingHom.ext (f.commutes))
  rw [h] at c'
  refine ⟨f, (on_unique d c' hu hv ?_).symm⟩
  have hxz : x ∣ z := by
    obtain ⟨a, rfl⟩ := X_dvd_iff.mpr hx
    have : IsUnit a := isUnit_iff_constantCoeff.mpr (by simpa [coeff_one_mul] using
      (dx.symm ▸ isUnit_one : IsUnit (coeff 1 (X * a))))
    exact (associated_mul_unit_left _ _ this).dvd.trans (X_dvd_iff.mpr hz)
  obtain ⟨s, rfl⟩ := hxz
  rw [map_mul, h, map_mul, hu, zero_mul]

/-! ### Specializing to p-torsion -/

variable {a : ℤ} (h : Recurs (grp V) a) (ha : (p.val : ℤ) ∣ a)
open AlgebraicGeometry

section

variable {S : Type} [CommRing S] (T : WeierstrassCurve S) [T.IsElliptic]

public local instance smooth : (grp T).IsSmooth := by
  have := (space_good T).1
  exact ⟨⟨(space T).model, SmoothOfRelativeDimension.smooth 1 _⟩⟩

public local instance proper : IsProper (grp T).scheme.hom := by
  change IsProper (space T).scheme.hom
  infer_instance

public local instance separated : (grp T).Separated :=
  ⟨⟨(grp T).model, inferInstanceAs (IsSeparated (grp T).scheme.hom)⟩⟩

end

attribute [local instance] smooth proper separated

include h ha

lemma red {k : Type} [Field k] (i : ℤ_[p] →+* k) (hi : i p.val = 0)
    (x : (grp V).pt i) (hx : p.val • x = 0) : x = 0 := by
  have le : RingHom.ker PadicInt.toZMod ≤ RingHom.ker i := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    exact (Ideal.span_singleton_le_iff_mem ..).mpr hi
  have s : Function.Surjective (PadicInt.toZMod (p := p.val)) :=
    (fun n => ⟨(n.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩)
  let j := RingHom.liftOfSurjective PadicInt.toZMod s ⟨i, le⟩
  have e : j.comp PadicInt.toZMod = i :=
    RingHom.ext (RingHom.liftOfSurjective_comp_apply _ s ⟨i, le⟩)
  have u : (qfrob j).comp i = i := by rw [← e, ← RingHom.comp_assoc, qfrob_comp]
  let F := (grp V).map (qfrob j) u
  have recu : p.val • x - a • F x + F (F x) = 0 := by
    exact Delta.recurrence h j i e x u
  obtain ⟨b, hb⟩ := ha
  rw [hx, hb, mul_comm _ b, mul_smul, natCast_zsmul, ← map_nsmul, hx, map_zero, smul_zero,
    sub_zero, zero_add] at recu
  have inj : Function.Injective F := (grp V).map_injective_sep (qfrob j).injective u
  exact inj (inj (by rw [map_zero, map_zero, recu]))

lemma meets (t : Tangent q (dg V)) (P : (grp V).pts (L p))
    (hP : p.val • P = 0) :
    ∃ f : R p →ₐ[ℤ_[p]] L p, (grp V).mapPts f q = P := by
  let i : O p →ₐ[ℤ_[p]] L p :=
    { (algebraMap (O p) (L p)) with commutes' := fun _ => rfl }
  have bij : Function.Bijective ((grp V).mapPts i) :=
    (grp V).map_bijective_valuation
      (show (algebraMap (O p) (L p)).comp (algebraMap ℤ_[p] (O p)) =
        algebraMap ℤ_[p] (L p) from rfl)
  obtain ⟨y, rfl⟩ := bij.2 P
  have hy : p.val • y = 0 := bij.1 (by rw [map_nsmul, hP, map_zero])
  have rp : residue (O p) p.val = 0 := by
    apply LocalInt.residue_eq_zero.mpr
    rw [← LocalInt.norm_coe, Subring.coe_natCast,
        ← map_natCast (algebraMap ℚ_[p] (L p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨f, rfl⟩ := specialize_arc t y
    (red h ha _ (by rw [RingHom.comp_apply, map_natCast, rp]) _
      (by rw [← map_nsmul, hy, map_zero]))
  exact ⟨i.comp f, ((grp V).mapPts_mapPts ..).symm⟩

omit h ha

lemma tangent_multiple {S : Type} [CommRing S] {G : GS S} {P : G.pt C} {v : G.Lie}
    (t : Tangent P v) (n : ℕ) :
    Tangent (n • P) ((n : S) • v) := by
  induction n with
  | zero => simp [Tangent]
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_smul, one_smul, Tangent, map_add,
      ih, t, GS.Lie.add_val]

lemma moves_X (t : Tangent q (dg V)) (f : R p →ₐ[ℤ_[p]] L p)
    (h : (grp V).mapPts f q ≠ 0) : f X ≠ 0 := by
  intro hX
  have ht : Tangent q ((1 : ℤ_[p]) • dg V) := by simpa
  obtain ⟨x, z, c, hx, _, hz⟩ := coords ht
  have d : On ((grp V).mapPts f q) (f x) (f z) :=
    c.forward (g := algebraMap ℤ_[p] (L p)) f (RingHom.ext f.commutes)
  have ex := map_dvd f (X_dvd_iff.mpr hx)
  have ez := map_dvd f (X_dvd_iff.mpr hz)
  rw [hX, zero_dvd_iff] at ex ez
  rw [ex, ez] at d
  exact h (d.unq on_zero)

lemma common_prime (t : Tangent q (dg V)) :
    ∃ I, ∀ f : R p →ₐ[ℤ_[p]] L p, (grp V).mapPts f q ≠ 0 →
     p.val • (grp V).mapPts f q = 0 → RingHom.ker f = I := by
  have tt : Tangent (p.val • q) ((p.val : ℤ_[p]) • dg V) :=
    tangent_multiple t _
  obtain ⟨x, z, c, hx, dx, _⟩ := coords tt
  obtain ⟨s, rfl⟩ := X_dvd_iff.mpr hx
  refine ⟨Ideal.span {s}, fun f ne hn => ?_⟩
  have d : On ((grp V).mapPts f (p.val • q)) (f (X*s)) (f z) :=
    c.forward (g := algebraMap ℤ_[p] (L p)) f (RingHom.ext f.commutes)
  rw [map_nsmul, hn, map_mul] at d
  have hX := moves_X t f ne
  exact prime_ker f hX (by simpa [coeff_one_mul] using dx)
    ((mul_eq_zero.mp (d.eq on_zero).1).resolve_left hX)

include h ha

public theorem orbit (P Q : (grp V).pts (AlgebraicClosure ℚ_[p]))
    (hP : P ≠ 0) (hQ : Q ≠ 0) (kp : p.val • P = 0) (kq : p.val • Q = 0) :
    ∃ σ : GalAbs ℚ_[p], (grp V).mapPts (σ.toAlgHom.restrictScalars ℤ_[p]) P = Q := by
  obtain ⟨arc, t⟩ : ∃ arc : (grp V).pts (R p), Tangent arc (dg V) :=
    exists_tangent (dg V)
  obtain ⟨I, nil⟩ := common_prime t
  obtain ⟨f, rfl⟩ := meets h ha t P kp
  obtain ⟨g, rfl⟩ := meets h ha t Q kq
  obtain ⟨σ, e⟩ := conjugate f g ((nil f hP kp).trans (nil g hQ kq).symm)
  have eq : (σ.toAlgHom.restrictScalars ℤ_[p]).comp f = g := AlgHom.ext e
  exact ⟨σ, by rw [GS.mapPts_mapPts, eq]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Global
