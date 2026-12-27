module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.TwDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof

/-!
# Quadratic twisting on Tate modules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Nat (Primes)
open Module Polynomial CategoryTheory

set_option backward.isDefEq.respectTransparency false

variable (E T : EC ℚ) {p q : Primes}
variable {d : ℕ} [NeZero d] (χ : DirichletCharacter ℤ d)

local notation "Ω" => AlgebraicClosure ℚ

abbrev twistPoints {E T : EC ℚ} (i : E.toGS.bc (algebraMap ℚ Ω) ≅ T.toGS.bc (algebraMap ℚ Ω)) :
    E.pts Ω ≃+ T.pts Ω := GS.isoPt i (.id Ω)

/-- A quadratic twisting rule on geometric points. -/
def GeometricTwist : Prop :=
  ∃ i : E.toGS.bc (algebraMap ℚ Ω) ≅ T.toGS.bc (algebraMap ℚ Ω),
    ∀ (g : GalAbs ℚ) x, g • twistPoints i x = χ.geo g • twistPoints i (g • x)

open scoped TensorProduct

variable {E T χ}

theorem GeometricTwist.module (h : GeometricTwist E T χ) (p : Primes) :
    ∃ e : E.Vp p ≃ₗ[ℚ_[p]] T.Vp p, ∀ g x,
      T.ρV p g (e x) = (χ.geo g : ℚ_[p]) • e (E.ρV p g x) := by
  obtain ⟨j,h⟩ := h
  let i := twistPoints j
  let t : E.Tp p ≃ₗ[ℤ_[p]] T.Tp p :=
    { Tate.map (p:=p) i.toAddMonoidHom with
      invFun := Tate.map i.symm.toAddMonoidHom
      left_inv x := Tate.ext fun _ => i.symm_apply_apply _
      right_inv x := Tate.ext fun _ => i.apply_symm_apply _ }
  have ht (g) (x) : T.ρT p g (t x) = χ.geo g • t (E.ρT p g x) :=
    Tate.ext fun n => h g (x n)
  refine ⟨t.baseChange ℤ_[p] ℚ_[p] _ _,fun g x => ?_⟩
  induction x using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp [hx,hy]
  | tmul a x =>
    change a ⊗ₜ[ℤ_[p]] T.ρT p g (t x) =
      (χ.geo g : ℚ_[p]) • (a ⊗ₜ[ℤ_[p]] t (E.ρT p g x))
    rw [ht,Int.cast_smul_eq_zsmul,TensorProduct.tmul_smul]

private lemma trace_poly {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (f : V →ₗ[k] V) : f.charpoly.reverse.coeff 1 = -(LinearMap.trace k V f) := by
  let b := finBasis k V
  rw [LinearMap.trace_eq_matrix_trace _ b, ← LinearMap.charpoly_toMatrix f b,
    Matrix.reverse_charpoly, Matrix.coeff_charpolyRev_eq_neg_trace]

theorem trace_frob (E : EC ℚ) (hp : p ≠ q) :
    LinearMap.trace ℚ_[p] _ (frobOp true (E.ρV p) (ratPlace q)) =
      E.ap q / (q.val : ℚ_[p]) := by
  have : FiniteDimensional ℚ_[p] (E.Vp p) :=
    FiniteDimensional.of_finrank_pos (by rw [E.finrank_Vp_eq_two]; decide)
  apply neg_injective
  rw [← trace_poly, ← frobPoly_eq, ← E.eulerCompatible.map_eulerQ_padic _ p hp,
    EC.reverse_map,E.reverse_eulerQ,coeff_map]
  simp [eulerPoly, coeff_one, add_comp,sub_comp,mul_comp,pow_comp,mul_pow,div_eq_mul_inv]
  rw [← map_pow,coeff_C_mul,coeff_X_pow]
  simp

private lemma inertia_compare {e : E.Vp p ≃ₗ[ℚ_[p]] T.Vp p} {I}
    (he : ∀ g ∈ I, ∀ x, T.ρV p g (e x) = e (E.ρV p g x)) :
    ∃ f : (inertiaSpace (E.ρV p) I) ≃ₗ[ℚ_[p]] (inertiaSpace (T.ρV p) I),
      ∀ x, (f x).val = e x := by
  refine ⟨e.ofSubmodules _ _ ?_,fun _ => rfl⟩
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, e.injective.eq_iff, exists_eq_right]
  rw [mem_inertiaSpace,mem_inertiaSpace]
  exact forall_congr' fun g => forall_congr' fun hg => by rw [he g hg,e.injective.eq_iff]

theorem GeometricTwist.away (h : GeometricTwist E T χ) (hq : ¬ q.val ∣ d) :
    T.degree q = E.degree q ∧ T.ap q = χ q.val * E.ap q := by
  obtain ⟨p,hp⟩ := exists_ne q
  obtain ⟨e,he⟩ := h.module p
  have un (g) (hg : g ∈ (ratPlace q).inertia) (x) :
      T.ρV p g (e x) = e (E.ρV p g x) := by
    rw [he,χ.geo_inertia (ratPlace q) hq hg,Int.cast_one,one_smul]
  obtain ⟨f,hf⟩ := inertia_compare un
  refine ⟨?_,?_⟩
  · rw [degree_eq_finrank _ hp,degree_eq_finrank _ hp,f.finrank_eq]
  have eq : frobOp true (T.ρV p) (ratPlace q) =
      (χ q.val : ℚ_[p]) • f.conj (frobOp true (E.ρV p) (ratPlace q)) := by
    ext y : 1
    obtain ⟨x,rfl⟩ := f.surjective y
    rw [LinearMap.smul_apply, LinearEquiv.conj_apply_apply,f.symm_apply_apply]
    apply Subtype.ext
    rw [frobOp_apply,hf,he, FPlace.frob_true,χ.geo_geomFrob _ hq,
      Submodule.coe_smul,hf,frobOp_apply,FPlace.frob_true]
    rfl
  have eq' := congrArg (LinearMap.trace ℚ_[p] _) eq
  have hq0 : (q.val:ℚ_[p]) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  rw [map_smul,smul_eq_mul,LinearMap.trace_conj',trace_frob T hp,trace_frob E hp,
    ← mul_div_assoc,div_left_inj' hq0] at eq'
  exact_mod_cast eq'

theorem GeometricTwist.ram (h : GeometricTwist E T χ)
    (hχ : χ.IsPrimitive) (hq : q.val ∣ d) (good : E.degree q = 2) :
    T.degree q = 0 := by
  obtain ⟨p,hp⟩ := exists_ne q
  obtain ⟨e,he⟩ := h.module p
  obtain ⟨g,hg,hne⟩ := χ.exists_geo_inertia_ne_one (ratPlace q) hχ hq
  have ne : (χ.geo g : ℚ_[p]) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hne)
  have : FiniteDimensional ℚ_[p] (E.Vp p) :=
    FiniteDimensional.of_finrank_pos (by rw [E.finrank_Vp_eq_two]; decide)
  have top : inertiaSpace (E.ρV p) (ratPlace q).inertia = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [← degree_eq_finrank _ hp,good,E.finrank_Vp_eq_two])
  have bot : inertiaSpace (T.ρV p) (ratPlace q).inertia = ⊥ := by
    apply le_bot_iff.mp
    intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    have hx : x ∈ inertiaSpace (E.ρV p) (ratPlace q).inertia := by rw [top]; trivial
    have eq := he g x
    rw [(mem_inertiaSpace ..).mp hx g hg,(mem_inertiaSpace ..).mp hy g hg] at eq
    exact (smul_eq_zero.mp (show ((χ.geo g:ℚ_[p]) - 1) • e x = 0 by
      rw [sub_smul, one_smul, ← eq, sub_self])).resolve_left ne
  rw [degree_eq_finrank _ hp,bot,finrank_bot]

theorem GeometricTwist.twist (h : GeometricTwist E T χ) (hχ : χ.IsPrimitive)
    (good : ∀ q : Primes, q.val ∣ d → E.degree q = 2) : E.Twist T χ := by
  have hx (q : Primes) : χ q.val = 0 ↔ q.val ∣ d := by
    rw [MulChar.apply_eq_zero_iff, ZMod.isUnit_iff_coprime,q.prop.coprime_iff_not_dvd,not_not]
  constructor
  · intro q
    by_cases hq : q.val ∣ d
    · rw [(hx q).mpr hq,zero_mul]
      exact T.ap_of_zero (h.ram hχ hq (good q hq))
    exact (h.away hq).2
  intro q
  simp only [hx q]
  split_ifs with hq
  · exact h.ram hχ hq (good q hq)
  exact (h.away hq).1

theorem degree_isogenous (h : E.Isogenous T.toGS) (q : Primes) :
    E.degree q = T.degree q := by
  obtain ⟨p,hp⟩ := exists_ne q
  obtain ⟨f,hf⟩ := h
  obtain ⟨e,_⟩ := inertia_compare (e:=(hf.equivVp p).toLinearEquiv)
    (I:=(ratPlace q).inertia) fun g _ x => (GS.onVp_intertwines _ _ _ _).symm
  rw [degree_eq_finrank _ hp,degree_eq_finrank _ hp,e.finrank_eq]


theorem GeometricTwist.not_isogenous (h : GeometricTwist E T χ) (hχ : χ.IsPrimitive)
    (good : ∀ q : Primes, q.val ∣ d → E.degree q = 2) (hd : 1 < d) :
    ¬ E.Isogenous T.toGS := by
  obtain ⟨q,hq,dvd⟩ := Nat.exists_prime_and_dvd hd.ne'
  intro iso
  let v : Primes := ⟨q,hq⟩
  have := degree_isogenous iso v
  rw [good v dvd, h.ram hχ dvd (good v dvd)] at this
  contradiction

theorem GeometricTwist.geom (h : GeometricTwist E T χ) :
    E.GeomIsogenous T.toGS := GS.Isogenous.of_iso h.choose

theorem GeometricTwist.pre_iso (h : GeometricTwist E T χ) {F : EC ℚ} (i : F.toGS ≅ E.toGS) :
    GeometricTwist F T χ := by
  obtain ⟨e,h⟩ := h
  refine ⟨(GS.baseChange (algebraMap ℚ Ω)).mapIso i ≪≫ e,fun g x => ?_⟩
  change g • twistPoints e (i.hom.onPts Ω x) =
    χ.geo g • twistPoints e (i.hom.onPts Ω (g • x))
  rw [i.hom.onPts_smul,h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
