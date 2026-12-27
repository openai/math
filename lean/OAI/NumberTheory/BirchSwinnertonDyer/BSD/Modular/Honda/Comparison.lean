module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.Reduction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Weak
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SpreadModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AVEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Proper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal

/-!
# Proof of the reduction hypothesis

Spread-out good model, comparison with Néron models and
specialization on Tate modules.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter CategoryTheory AlgebraicGeometry

namespace BSD.Modular.Honda

open Common

section

open Polynomial

private lemma opposite
    {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Algebra k ℂ] (p : Nat.Primes) (t : ℤ)
    (F L : Module.End k V) (h : L * F = 1)
    (eq : L.charpoly.map (algebraMap k ℂ) =
      X^2 - C ((t:ℂ)/p.val) * X + C (p.val:ℂ)⁻¹) :
    p.val • (1 : Module.End k V) - t • F + F * F = 0 := by
  have e : C (p.val : k) * L.charpoly =
      C (p.val : k) * X ^ 2 - C (t : k) * X + 1 := by
    apply Polynomial.map_injective (algebraMap k ℂ) (algebraMap k ℂ).injective
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_one,map_X,map_C,map_natCast (algebraMap k ℂ),map_intCast (algebraMap k ℂ),eq]
    rw [mul_add,mul_sub, ← mul_assoc _ _ X, ← map_mul, ← map_mul,
      mul_div_cancel₀ _ (cne p),mul_inv_cancel₀ (cne p),map_one]
  have e' := congrArg (aeval L) e
  rw [map_mul,LinearMap.aeval_self_charpoly,mul_zero,map_add,map_sub,map_mul,
    map_mul,map_one,map_pow,aeval_X,aeval_C,aeval_C,map_natCast,map_intCast] at e'
  have := congrArg (fun T => T * (F * F)) e'.symm
  have h' : L * (F * F) = F := by rw [← mul_assoc,h,one_mul]
  simpa only [add_mul,sub_mul,zero_mul,sq,mul_assoc,h',h,one_mul,
    nsmul_eq_mul,zsmul_eq_mul] using this

end

section

open GS

/-- Vanishing of the operator on the special fiber. -/
def Vanishes {R A : Type} [CommRing R] [CommRing A] (M : GS R) (r : R →+* A)
    (p : Nat.Primes) (t : ℤ) : Prop :=
  ∀ x, checkOp M r p t x = 0

lemma Vanishes.restrict {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {M : GS R} [M.Separated] {p : Nat.Primes} {t : ℤ} (r : R →+* A)
    {s : R →+* B} (h : Vanishes M s p t)
    (i : A →+* B) (hi : Function.Injective i) (he : i.comp r = s) :
    Vanishes M r p t :=
  fun _ => M.map_injective_sep (PowerSeries.map_injective _ hi) (arc_base he)
    (by rw [check_map,h,map_zero])

lemma Vanishes.of_iso {R A : Type} [CommRing R] [CommRing A] {M : GS R}
    {s : R →+* A} {N : GS A} (e : M.bc s ≅ N) {p : Nat.Primes} {t : ℤ}
    (h : Vanishes N (.id A) p t) :
    Vanishes M s p t := by
  change Vanishes (M.bc s) (.id A) p t
  intro x
  exact (isoPt e _).injective ((check_natural e.hom _ p t x).trans
    ((h _).trans (map_zero _).symm))

variable {k : Type} [Field k] [Finite k]

lemma stride_qfrob (p : Nat.Primes) [CharP k p] (hk : Nat.card k = p) :
    (stride (R := k) p).toRingHom = qfrob PowerSeries.C := by
  have hf : frobenius k p = .id k := by
    let := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card] at hk
    exact RingHom.ext fun x => show x ^ p.val = x by rw [← hk,FiniteField.pow_card]
  refine RingHom.ext fun s => ?_
  rw [qfrob_apply,hk]
  have eq : PowerSeries.map (frobenius k p) (stride p s) = s ^ p.val :=
    MvPowerSeries.map_frobenius_expand ..
  simpa [hf] using eq

def charExpr (G : GS k) (p : Nat.Primes) (t : ℤ) : End G :=
  p.val • (1 : End G) - t • G.arith + G.arith * G.arith

lemma vanish_frob (G : GS k) (p : Nat.Primes) [CharP k p] (hk : Nat.card k = p)
    (t : ℤ) (h : charExpr G p t = 0) : Vanishes G (.id k) p t := by
  have e (x) : shift G (.id k) p x = G.frob.app _ x :=
    G.map_congr (stride_qfrob p hk) x
  intro x
  simp only [checkOp,e]
  exact congrArg (fun g : G ⟶ G => g.app _ x) h

variable (G : GS k) [G.IsAV] (hd : G.dim = 1) (ℓ : Nat.Primes) [NeZero (ℓ.val : k)]
include hd

omit [Finite k] in
lemma vp_faithful (f : End G) (h : onVpEnd ℓ f = 0) : f = 0 := by
  by_contra hf
  have iso := (NatHom.finiteIsogeny_iff_surj f).mpr
    ⟨NatHom.surjective_one f hd.le hf,le_rfl⟩
  have inj : Function.Injective (onVpEnd ℓ f) :=
    (iso.isIsogeny.bijective_onVp ℓ).injective
  rw [h] at inj
  have : Subsingleton (G.Vp ℓ) := ⟨fun _ _ => inj rfl⟩
  have := G.finrank_Vp ℓ
  rw [Module.finrank_zero_of_subsingleton,hd] at this; omega

omit hd in
private lemma transfer_expr {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (n : ℕ) (t : ℤ) (r : R)
    (h : n • (1 : S) - t • f r + f r * f r = 0) :
    f (n • (1 : R) - t • r + r * r) = 0 := by
  rw [map_add,map_sub,map_nsmul,map_zsmul,map_one,map_mul,h]

open Polynomial in
lemma vanish_vp [Algebra ℚ_[ℓ] ℂ]
    (p : Nat.Primes) [CharP k p] (hk : Nat.card k = p)
    (t : ℤ) (eq : (G.ffGeo ℓ).charpoly.map (algebraMap ℚ_[ℓ] ℂ) =
      X^2 - C ((t:ℂ)/p.val) * X + C (p.val:ℂ)⁻¹) :
    Vanishes G (.id k) p t := by
  apply vanish_frob G p hk
  apply vp_faithful G hd ℓ
  unfold charExpr
  refine transfer_expr (onVpEnd ℓ) _ _ _ ?_
  exact opposite p t _ _ (G.ffGeo_mul_arith ℓ) eq

end

open AV.AVEulerImpl

variable (E : EC ℚ)

lemma char_rat (p : Nat.Primes) : CharP (LocalRes (ratPlace p).Completion) p :=
  (ratPlace p).charP_localRes

lemma special_vanish (p : Nat.Primes) (hg : E.GoodAt (ratPlace p))
    (t : ℤ) (hm : MatchFactor E p t) :
    Vanishes (E.locAV (ratPlace p)).special (.id _) p t := by
  let v := ratPlace p
  let ℓ := auxPrime v
  have : (E.locAV v).special.IsAV := hg.good.isAV
  have := neZero_aux v ℓ (auxPrime_ne v)
  let := padicComplex ℓ
  have : CharP (LocalRes v.Completion) p := char_rat p
  have hd : (E.locAV v).special.dim = 1 :=
    (E.locAV v).dim_special.trans ((dim_loc _ _).trans E.dim_eq_one)
  refine vanish_vp (E.locAV v).special hd ℓ p v.card_localRes t ?_
  rw [← (transfer _ v ℓ ((E.locAV v).specialRealization ℓ)).1,
    ← GS.frob_c]
  exact hm

lemma special_iso {R : Type} [CommRing R] (M : GS R) [M.IsSmooth] [M.GeomConnected]
    [h : IsProper M.scheme.hom]
    (r : R →+* ℚ) (e : M.bc r ≅ E.toGS)
    (v : FPlace ℚ) (f : R →+* LocalInt v.Completion)
    (hf : (algebraMap _ v.Completion).comp f = (algebraMap ℚ v.Completion).comp r) :
    Nonempty (M.bc ((IsLocalRing.residue _).comp f) ≅ (E.locAV v).special) := by
  let := r.toAlgebra
  let MM : GroupModel R E.toGS := ⟨M,e.hom⟩
  have : IsIso MM.generic := inferInstanceAs (IsIso e.hom)
  let N : GroupModel (LocalInt v.Completion) (E.locAV v).toGS :=
    MM.bc _ _ hf
  have : IsIso N.generic := MM.bc_generic_isIso _ _ hf
  have : N.scheme.IsSmooth := inferInstanceAs (M.bc f).IsSmooth
  have : N.scheme.GeomConnected := inferInstanceAs (M.bc f).GeomConnected
  have : IsProper N.scheme.scheme.hom :=
    MorphismProperty.of_isPullback (P := @IsProper) (M.space.isPullback_bc f) h
  exact ⟨(GS.baseChange (IsLocalRing.residue _)).mapIso
    (N.isNeron_of_proper.mapIso (E.locAV v).localNeron_spec (.refl _))⟩

lemma vanish_model {a : ℤ}
    (M : GS (Localization.Away a)) [M.IsSmooth] [M.GeomConnected]
    [IsProper M.scheme.hom] [M.Separated]
    (r : Localization.Away a →+* ℚ) (e : M.bc r ≅ E.toGS)
    (p : Nat.Primes) (ha : (a : ZMod p) ≠ 0)
    (hg : E.GoodAt (ratPlace p)) (t : ℤ) (hm : MatchFactor E p t)
    (s : Localization.Away a →+* ZMod p) :
    Vanishes M s p t := by
  let v := ratPlace p
  have : CharP (LocalRes v.Completion) p := char_rat p
  let j : ZMod p →+* LocalRes v.Completion := ZMod.castHom (dvd_refl _) _
  have hu : IsUnit (Int.castRingHom (LocalInt v.Completion) a) :=
    .of_map (IsLocalRing.residue _) _ (by
      simpa using (isUnit_iff_ne_zero.mpr ha).map j)
  let f : Localization.Away a →+* _ := IsLocalization.Away.lift a hu
  obtain ⟨g⟩ := special_iso E M r e v f
    (IsLocalization.ringHom_ext (Submonoid.powers a) (Subsingleton.elim ..))
  exact (Vanishes.of_iso g (special_vanish E p hg t hm)).restrict s j j.injective
    (IsLocalization.ringHom_ext (Submonoid.powers a) (Subsingleton.elim ..))

lemma eventually_nonzero {a : ℤ} (ha : a ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, (a : ZMod p) ≠ 0 := by
  have : ∀ᶠ p : Nat.Primes in cofinite, a.natAbs < p.val :=
    (Function.Injective.tendsto_cofinite Subtype.val_injective)
      (eventually_cofinite.mpr (by
        change Set.Finite {n | ¬ a.natAbs < n}
        simpa only [not_lt] using! Set.finite_Iic a.natAbs))
  filter_upwards [this] with p hp h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr ha) hp
    (by simpa using Int.natAbs_dvd_natAbs.mpr hd)

lemma palette_good :
    ∃ P : Palette E.toGS, ∀ᶠ p in cofinite, ∀ t, MatchFactor E p t → P.Good p t := by
  obtain ⟨a,ha,M,_,_,_,_,hp,⟨e⟩⟩ := GS.exists_model_away ℤ ℚ E.toGS
  have := hp inferInstance
  obtain ⟨P⟩ := exists_plate e
  refine ⟨P.palette,?_⟩
  have hg : ∀ᶠ p in cofinite, E.GoodAt (ratPlace p) := E.eventually_goodAt
  have ho : ∀ᶠ p in cofinite, ∀ i, algebraMap ℚ ℂ (P.off i) ∈ loc p :=
    eventually_all.mpr fun i => loc_eventually (rats_cast _)
  filter_upwards [hg,ho,eventually_nonzero (nonZeroDivisors.ne_zero ha)] with p hg ho ha t hm
  let s : Localization.Away a →+* loc p := IsLocalization.Away.lift a
    (IsLocalization.map_units _ (M := den p) ⟨_,ha⟩)
  exact P.good (s := s)
    (IsLocalization.ringHom_ext (Submonoid.powers a) (Subsingleton.elim ..))
    ho t (vanish_model E M _ e p ha hg t hm _)

lemma palette_trdeg (P : Palette E.toGS) :
    letI := P.c.a.toAlgebra
    Algebra.trdeg ℚ P.c.S ≤ 1 := by
  let := P.c.a.toAlgebra
  have : Nontrivial P.c.S := (P.c.lift P.origin).domain_nontrivial
  have : AlgebraicGeometry.IsIntegral E.space.scheme.left := E.integral_of_smooth_conn
  let := P.c.toFF.toAlgebra
  have := P.c.isFractionRing
  have : IsScalarTower ℚ P.c.S E.space.ff := .of_algebraMap_eq' P.c.toFF_a.symm
  have : Algebra.IsAlgebraic P.c.S E.space.ff :=
    (IsFractionRing.comap_isAlgebraic_iff (K := E.space.ff)).mpr inferInstance
  have hd : E.space.dim = 1 := E.dim_eq_one
  change Algebra.trdeg ℚ P.c.S ≤ 1
  rw [← Dimension.trdeg_invariant ℚ P.c.S E.space.ff, E.space.dim_eq_trdeg.2,hd,Nat.cast_one]

theorem obtain_honda :
    ∃ (P : Palette E.toGS) (v : E.Lie), P.Tuned v ∧
      ∀ᶠ p in cofinite, ∀ t, MatchFactor E p t → P.Criterion v p t := by
  obtain ⟨P,hP⟩ := palette_good E
  have : Nontrivial E.Lie := Module.finrank_pos_iff.mp
    (show 0 < Module.finrank ℚ _ by rw [E.finrank_lie,E.dim_eq_one]; decide)
  obtain ⟨v,hv⟩ := exists_ne (0 : E.Lie)
  obtain ⟨v,hv⟩ := P.exists_tuned v (fun h => hv (E.lieExtend_injective ℂ (by simpa)))
  refine ⟨P,v,hv,?_⟩
  let := P.c.a.toAlgebra
  filter_upwards [hv.criterion (palette_trdeg E P),hP] with p h k t ht
  exact h t (k t ht)

end BSD.Modular.Honda

end OAI.NumberTheory.BirchSwinnertonDyer
