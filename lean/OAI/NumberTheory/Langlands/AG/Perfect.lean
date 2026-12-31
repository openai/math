module
import OAI.NumberTheory.Langlands.AG.AffineDescent

public import OAI.NumberTheory.Langlands.AG.Birational
public import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.PerfectionFlat
import OAI.NumberTheory.Langlands.AG.RedCore
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.PerfectMorph
import OAI.NumberTheory.Langlands.AG.RelativeProp
import OAI.NumberTheory.Langlands.AG.Finite

/-! # Perfection and normalization -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k}
  {p : ℕ} [Fact p.Prime] [ZeroCast k p]

namespace PerfectEquiv
variable [IsDomain A] [PerfectRing B p] {φ : A ⟶ B}

lemma domain_data (h : PerfectEquiv p (Spec.map φ)) :
    IsDomain B ∧ Function.Injective φ.hom := by
  obtain ⟨p', hp⟩ := h.isHomeomorph.surjective ((ptSpec A).symm ⊥)
  let q := ptSpec B p'
  have eq : primeMap φ q = ⊥ := by
    unfold q
    rw [← ptSpec_ptMap, hp, Homeomorph.apply_symm_apply]
  have hx (x) (hx : φ.hom x ∈ q.asIdeal) : x = 0 := show x ∈ (⊥ : PrimeSpectrum A).asIdeal from
    by rw [← eq]; exact hx
  have := q.nontrivial
  have := isReduced_of_pfrob_bij p B
  have hb (x : B) (h' : x ∈ q.asIdeal) : x = 0 := by
    obtain ⟨n, a, ha⟩ := (h.lift_power x).exists
    obtain rfl := hx a (ha.symm ▸ q.asIdeal.pow_mem_of_mem h' _ (pow_pos (Fact.out : p.Prime).pos n))
    exact (show IsNilpotent x from ⟨_, ha.symm.trans (map_zero _)⟩).eq_zero
  have : NoZeroDivisors B := ⟨fun {x y} e => ((inferInstance : q.asIdeal.IsPrime).mem_or_mem
    (e.symm ▸ q.asIdeal.zero_mem)).imp (hb x) (hb y)⟩
  exact ⟨NoZeroDivisors.to_isDomain _, (injective_iff_map_eq_zero _).mpr fun x e => hx x (by rw [e]; exact q.asIdeal.zero_mem)⟩

open scoped nonZeroDivisors

lemma integrallyClosed [IsIntegrallyClosed A] (h : PerfectEquiv p (Spec.map φ)) :
    IsIntegrallyClosed B := by
  obtain ⟨_, hi⟩ := h.domain_data
  let := φ.hom.toRingHom.toAlgebra
  have : Algebra.IsIntegral A B := by
    constructor
    intro b
    obtain ⟨n, a, ha⟩ := (h.lift_power b).exists
    have ha' : algebraMap A B a = _ := ha
    exact IsIntegral.of_pow (pow_pos (Fact.out : p.Prime).pos n) (ha' ▸ isIntegral_algebraMap)
  let K := FractionRing A
  let L := FractionRing B
  let j : K →ₐ[A] L := IsFractionRing.liftAlgHom (g := Algebra.ofId ..) (by
    change Function.Injective (algebraMap A L)
    rw [IsScalarTower.algebraMap_eq A B L]
    exact (IsFractionRing.injective B L).comp hi)
  rw [isIntegrallyClosed_iff L]
  intro x hx
  obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj B⁰ x
  change x * algebraMap B L b.val = algebraMap B L a at e
  obtain ⟨n, ⟨a', ha⟩, b', hb⟩ := ((h.lift_power a).and (h.lift_power b.val)).exists
  let y := algebraMap A K a' / algebraMap A K b'
  have he : j y = x ^ p ^ n := by
    change algebraMap A B _ = _ at ha hb
    rw [map_div₀, j.commutes, j.commutes, IsScalarTower.algebraMap_apply A B,
      IsScalarTower.algebraMap_apply A B L b', ha, hb, map_pow, map_pow]
    rw [div_eq_iff (pow_ne_zero _ (IsLocalization.map_units L b).ne_zero), ← mul_pow, e]
  have hy : IsIntegral A y := (isIntegral_algHom_iff j j.injective).mp
    (by rw [he]; exact isIntegral_trans _ (hx.pow _))
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hy
  have := ZeroCast.charP B p
  have : ZeroCast L p := .algebra B _ p
  have := ZeroCast.charP L p
  obtain ⟨z, hz⟩ := (iterateFrobeniusEquiv B p n).surjective (algebraMap A B c)
  change z ^ p ^ n = _ at hz
  refine ⟨z, iterateFrobenius_inj L p n ?_⟩
  change _ ^ p ^ n = x ^ p ^ n
  rw [← map_pow, hz, ← IsScalarTower.algebraMap_apply, ← j.commutes, hc, he]

end PerfectEquiv

variable (p) [PerfectRing k p] {X Y : Space k} {f : X ⟶ Y}

lemma NormalP.perfection_scheme [IsScheme X] (hn : NormalP X) : NormalP (X.perfection p) := by
  refine .local_of fun q => ?_
  obtain ⟨A, x, hx, _, _, hq⟩ := hn.exists_chart (ptMap (perfection.proj p X) q)
  change OpenImm (ofPoint x) at hx
  refine ⟨_, _, (hx.perfection p).etale, (hx.cartesian p).range_ptMap.ge
    ((range_ptMap_ofPoint _).ge hq), ?_⟩
  obtain ⟨B, ⟨e⟩⟩ := (show IsAffine (Spec A) from ⟨_, ⟨Iso.refl _⟩⟩).perfection p
  have : PerfectRing B p := (isPerfect_spec ..).mp ((OpenImm.of_isIso e.hom).isPerfect p)
  let g := e.hom ≫ perfection.proj p (Spec A)
  let φ := g.app (𝟙 B)
  have h : PerfectEquiv p (Spec.map φ) :=
    (show Spec.map φ = g from ofPoint_app_id g).symm ▸
      ((PerfectEquiv.of_isIso p _).comp (PerfectEquiv.proj p _))
  have := h.domain_data.1
  have := h.integrallyClosed
  exact .of_iso e.symm (.spec _)

lemma IsoAbove.perfection_open {s : Set Y.Pt} (h : IsoAbove f s) (hs : IsOpen s) :
    IsoAbove (f.perfection p) (ptMap (perfection.proj p Y) ⁻¹' s) := by
  let S := Y.onSet s
  have sq := (S.isPullback_preimage f).perfection p
  have : IsIso (S.preimageMap f) := iff_isIso.mp h
  have hi : IsIso ((S.preimageMap f).perfection p) :=
    inferInstanceAs (IsIso ((perfectionFunctor p).map _))
  intro A y hy
  obtain ⟨z, rfl, -⟩ := ((openImm_onSet hs).cartesian p).exists_app y ⟨(perfection.proj p Y).app y, hy⟩ rfl
  obtain ⟨inj, lift⟩ := (Space.isIso_iff_bijective _).mp hi A
  obtain ⟨x, rfl⟩ := lift z
  refine ⟨_, sq.w_app x, fun x' hx => ?_⟩
  obtain ⟨w, rfl, e⟩ := sq.exists_app x' _ hx
  exact congrArg _ (inj e)

lemma IsBirational.perfection (h : IsBirational f) : IsBirational (f.perfection p) := by
  obtain ⟨s, hs, hd, hi, h⟩ := h
  refine ⟨_, hs.preimage (continuous_ptMap _), hd.preimage
    (PerfectEquiv.proj p Y).isHomeomorph.isOpenMap, hi.perfection_open p hs, ?_⟩
  rw [← Set.preimage_comp, ← ptMap_comp', Hom.perfection_proj p f, ptMap_comp', Set.preimage_comp]
  exact h.preimage (PerfectEquiv.proj p X).isHomeomorph.isOpenMap

lemma IsNormalization.perfection [IsScheme Y] (h : IsNormalization f) :
    IsNormalization (f.perfection p) := by
  have := h.integral.representable.scheme
  exact ⟨h.normal.perfection_scheme p,
    (h.integral.universallyClosed.perfection p).integralMap (h.integral.affine.perfection p),
    h.birational.perfection p⟩

end OAI.NumberTheory.Langlands.AG
