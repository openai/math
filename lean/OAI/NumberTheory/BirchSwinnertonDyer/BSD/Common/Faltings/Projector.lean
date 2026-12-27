module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FaltingsShort
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Result
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.AnalyticHom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Rational projector

We apply the theta neighbor construction, algebraize, and apply
double-centralizer splitting to make a **geometric** projector.
This descends by ordinary averaging over the (bounded) Galois action
on geometric endomorphisms.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.Common.Faltings

open Filter CategoryTheory Function

/-- Every invariant subspace is projected onto by an endomorphism. -/
def Projects {K : Type} [Field K] (A : GS K) (p : Nat.Primes) : Prop :=
  ∀ H : Submodule (ZMod p) (A.Short p), (∀ σ x, x ∈ H → A.ρₙ p σ x ∈ H) →
    ∃ e : End A, (∀ x, e.short p x ∈ H) ∧ (∀ x ∈ H, e.short p x = x)

end BSD.Common.Faltings

end

noncomputable section

namespace BSD.Common.Faltings

open Filter CategoryTheory Function

variable (A : GS ℚ)

private abbrev K := AlgebraicClosure ℚ
private abbrev G := GalAbs ℚ
private abbrev E := A.HomOver A K

private def action : G →* Module.End ℤ (E A) where
  toFun σ := (GS.mapOverAddHom A A σ.toAlgHom).toIntLinearMap
  map_one' := rfl
  map_mul' σ τ := LinearMap.ext fun u => u.gal_mul σ τ

-- Closed fibers + Baire; cf. the local constancy argument in `P4.Coeff.isLocallyConstant_of_spec`.
private lemma compact_image {M : Type*} [Monoid M] [Countable M] (f : G →* M)
    (h : ∀ b, IsClosed {σ | f σ = b}) : (Set.range f).Finite := by
  obtain ⟨b, t, ht⟩ := nonempty_interior_of_iUnion_of_closed h (by ext; simp)
  apply IsLocallyConstant.range_finite
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  let i := t * σ⁻¹
  have hi : i * σ = t := inv_mul_cancel_right ..
  rw [← hi] at ht
  filter_upwards [(continuous_const.mul continuous_id).continuousAt
    (mem_interior_iff_mem_nhds.mp ht)] with τ hτ
  have mem := interior_subset ht
  have e : f (i * τ) = f (i * σ) := Eq.trans hτ (Eq.symm mem)
  replace e := congrArg (f i⁻¹ * ·) e
  simpa only [← map_mul, inv_mul_cancel_left] using e

private lemma point_lc [A.IsAV] (σ : G) (x : A.pts K) :
    ∀ᶠ τ in nhds σ, τ • x = σ • x := by
  have h : Tendsto (σ⁻¹ * ·) (nhds σ) (nhds 1) := by
    rw [← inv_mul_cancel σ]; exact tendsto_const_nhds.mul tendsto_id
  filter_upwards [h.eventually (A.gal_eventually_smul x)] with τ hx
  rwa [mul_smul, inv_smul_eq_iff] at hx

private lemma finite_action [A.IsAV] : (Set.range (action A)).Finite := by
  have : Module.Finite ℤ (E A) := finiteEnd _
  obtain ⟨_, _, h⟩ := Module.Finite.exists_fin' ℤ (Module.End ℤ (E A))
  have := h.countable
  apply compact_image
  intro b
  rw [isClosed_iff_frequently]
  intro σ hσ
  apply LinearMap.ext
  intro u
  apply GS.hom_ext_ac (a := RingHom.id K)
  intro y
  change A.pts K at y
  obtain ⟨x, rfl⟩ : ∃ x, σ • x = y := ⟨_, smul_inv_smul σ y⟩
  obtain ⟨τ, hb, hx, hx'⟩ := (hσ.and_eventually ((point_lc A σ x).and
    (point_lc A σ (u.onBase x)))).exists
  change action A τ = b at hb
  rw [← hb]
  change (u.gal σ).onBase _ = (u.gal τ).onBase _
  rw [u.gal_naturality, ← hx, u.gal_naturality, hx']

private def op (p : Nat.Primes) : E A →+ Module.End (ZMod p) (A.Short p) where
  toFun u := (ntors.map p u.onBase).toZModLinearMap p
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma covariant (p : Nat.Primes) (u : E A) (σ : G) (x : A.Short p) :
    op A p (action A σ u) x =
      A.ρₙ p σ (op A p u (A.ρₙ p σ⁻¹ x)) :=
  Subtype.ext (u.gal_onBase σ x.val)

private abbrev R := Set.range (action A)

private def shift (σ : G) : R A ≃ R A :=
  let s (i : G) (x : R A) : R A :=
    ⟨action A i * x.1, by obtain ⟨τ, h⟩ := x.2; exact ⟨i*τ, by rw [map_mul, h]⟩⟩
  ⟨s σ, s σ⁻¹,
    fun x => Subtype.ext (by
      change action A σ⁻¹ * (action A σ * _) = _
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]),
    fun x => Subtype.ext (by
      change action A σ * (action A σ⁻¹ * _) = _
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul])⟩

private def Projector {p : Nat.Primes} (H : Submodule (ZMod p) (A.Short p))
    (u : Module.End (ZMod p) (A.Short p)) : Prop :=
  (∀ x, u x ∈ H) ∧ (∀ x ∈ H, u x = x)

private lemma descend [Fintype (R A)] (p : Nat.Primes) (hp : Fintype.card (R A) < p.val)
    (H : Submodule (ZMod p) (A.Short p))
    (h : ∀ σ x, x ∈ H → A.ρₙ p σ x ∈ H)
    (u : E A) (hu : Projector A H (op A p u)) :
    ∃ e : End A, Projector A H (e.short p) := by
  let d : ZMod p := Fintype.card (R A)
  have hd : d ≠ 0 := (CharP.cast_eq_zero_iff _ p _).not.mpr
    (fun hh => hp.not_ge (Nat.le_of_dvd Fintype.card_pos hh))
  let v : E A := d⁻¹.val • ∑ i : R A, i.val u
  obtain ⟨e, he⟩ := GS.hom_descent v (fun σ => by
    change action A σ (_ • ∑ i : R A, i.val u) = _
    rw [map_nsmul, map_sum]
    exact congrArg (_ • ·) (Fintype.sum_equiv (shift A σ) _ _ (fun _ => rfl)))
  refine ⟨e, ?_⟩
  have eq : e.short p = d⁻¹ • ∑ i : R A, op A p (i.val u) := by
    change op A p (e.baseChange K) = _
    rw [he]
    unfold v
    rw [map_nsmul, map_sum, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  rw [eq]
  constructor
  · intro x
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    refine H.smul_mem _ (H.sum_mem fun i _ => ?_)
    obtain ⟨σ, hσ⟩ := i.prop
    rw [← hσ, covariant]
    exact h _ _ (hu.1 _)
  · intro x hx
    have hx' (i : R A) : op A p (i.val u) x = x := by
      obtain ⟨σ, hσ⟩ := i.prop
      rw [← hσ, covariant, hu.2 _ (h _ _ hx), map_inv]
      exact LinearEquiv.apply_symm_apply _ _
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, hx', Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
    exact inv_smul_smul₀ hd _

variable [A.IsAV]

private lemma complex_desc_bc (j : K →+* ℂ) (b : ℚ →+* ℂ)
    (e : j.comp (algebraMap ℚ K) = b) (u : End (A.bc b)) :
    ∃ v : E A, v.bcMap j e = u := by
  subst b
  let X : AV K := ⟨A.bc (algebraMap ℚ K), inferInstance⟩
  exact X.hom_desc_ac X j u

private lemma columns (j : K →ₐ[ℚ] ℂ)
    (f : (Fin 3 → A.LieOver ℂ) →ₗ[ℂ] A.LieOver ℂ)
    (h : ∀ X, (∀ i, A.expOver ℂ (X i) = 0) → A.expOver ℂ (f X) = 0) :
    ∃ e : Fin 3 → E A, ∀ (p : Nat.Primes) (X : Fin 3 → A.LieOver ℂ)
      (x : Fin 3 → A.Short p), (∀ i, A.expOver ℂ (X i) = A.mapPts j (x i).val) →
        A.expOver ℂ (f X) = A.mapPts j (∑ i, op A p (e i) (x i)).val := by
  let Y : AV ℂ := ⟨A.bc (algebraMap ℚ ℂ), inferInstance⟩
  have col (i : Fin 3) : ∃ v : E A, ∀ z,
      A.expOver ℂ (f (Pi.single i z)) =
      (v.mapOver j).onBase (A.expOver ℂ z) := by
    obtain ⟨u, hu⟩ := Y.hom_of_lattice Y (f ∘ₗ LinearMap.single ℂ (fun _ => A.LieOver ℂ) i) (by
      intro z hz
      exact h _ (fun k => by
        rw [LinearMap.single_apply]
        by_cases e : k = i
        · subst k; simpa using! hz
        · simp [e]))
    obtain ⟨v, hv⟩ := complex_desc_bc A _ _ j.comp_algebraMap u
    change v.mapOver j = u at hv
    refine ⟨v, fun z => ?_⟩
    rw [hv]
    have := u.app_exp z
    rw [hu] at this
    exact this.symm
  choose e he using col
  refine ⟨e, fun p X x hx => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single X, map_sum, map_sum]
  change _ = A.mapPts j ((ntors _ p).subtype (∑ i, op A p (e i) (x i)))
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [he, hx, (e i).mapOver_naturality]
    rfl

private lemma image_theta (j : K →ₐ[ℚ] ℂ) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ H : Submodule (ZMod p) (A.Short p),
      (∀ σ x, x ∈ H → A.ρₙ p σ x ∈ H) →
      ∃ e : Fin 3 → E A, ∀ y, y ∈ H ↔ ∃ x : Fin 3 → A.Short p,
        ∑ i, op A p (e i) (x i) = y := by
  filter_upwards [Theta.eventually_exists_map ⟨A, inferInstance⟩ j] with p hp H h
  let L := H.toAddSubgroup.map (ntors _ p).subtype
  obtain ⟨f, hf, ht⟩ := hp L
    (by rintro _ ⟨x, _, rfl⟩; exact x.prop)
    (by rintro σ _ ⟨x, hx, rfl⟩; exact ⟨_, h σ x hx, rfl⟩)
  obtain ⟨e, he⟩ := columns A j f hf
  refine ⟨e, fun y => ?_⟩
  have eq : (∃ X, (∀ i, p.val • A.expOver ℂ (X i) = 0) ∧
      A.expOver ℂ (f X) = A.mapPts j y.val) ↔ y ∈ H := by
    refine (Set.ext_iff.mp ht _).trans ?_
    simp only [Set.mem_image, (A.mapPts_injective j).eq_iff, exists_eq_right]
    exact AddSubgroup.mem_map_iff_mem (ntors _ p).subtype_injective
  rw [← eq]
  constructor
  · rintro ⟨X, hX, hy⟩
    have this (i) : ∃ z : A.Short p, A.expOver ℂ (X i) = A.mapPts j z.val := by
      obtain ⟨x, hx⟩ := (A.bijective_ntors_map _ j.comp_algebraMap p).2 ⟨_, hX i⟩
      exact ⟨x, congrArg Subtype.val hx.symm⟩
    choose x hx using this
    exact ⟨x, Subtype.ext (A.mapPts_injective j ((he p X x hx).symm.trans hy))⟩
  · rintro ⟨x, hy⟩
    have this (i) : ∃ Z, A.expOver ℂ Z = A.mapPts j (x i).val :=
      (A.bc (algebraMap _ ℂ)).surjective_exp_complex _
    choose X hX using this
    refine ⟨X, fun i => ?_, by rw [he p X x hX, hy]⟩
    rw [hX, ← map_nsmul, show p.val • (x i).val = 0 from (x i).prop, map_zero]

private lemma from_image {k V W D : Type*} [Field k] [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] (r : D → Module.End k V)
    {t : D → Module.End k W} (ht : Split t)
    (e : V ≃ₗ[k] W) (he : ∀ i x, e (r i x) = t i (e x))
    (H : Submodule k V) (a : Fin 3 → D)
    (h : ∀ y, y ∈ H ↔ ∃ x : Fin 3 → V, ∑ i, r (a i) (x i) = y) :
    ∃ d, (∀ x, r d x ∈ H) ∧ ∀ x ∈ H, r d x = x := by
  let J := H.map e.toLinearMap
  have inv (s : Module.End k W) (hs : ∀ d, Commute s (t d)) : ∀ y ∈ J, s y ∈ J := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨x, rfl⟩ := (h _).mp hv
    let z i := e.symm (s (e (x i)))
    refine ⟨_, (h _).mpr ⟨z, rfl⟩, ?_⟩
    change e _ = s (e _)
    simp only [map_sum, he, z, LinearEquiv.apply_symm_apply]
    exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (hs _).symm.eq _
  obtain ⟨d, hd, hd'⟩ := ht.projector J inv
  refine ⟨d, fun x => ?_, fun x hx => e.injective ((he d x).trans (hd' _ ⟨x, hx, rfl⟩))⟩
  obtain ⟨y, hy, hy'⟩ := hd (e x)
  exact e.injective (show e y = e (r d x) from hy'.trans (he d x).symm) ▸ hy

public lemma projects_rat : ∀ᶠ p : Nat.Primes in cofinite, Projects A p := by
  let B := A.bc (algebraMap ℚ K)
  let j : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let : Fintype (R A) := (finite_action A).fintype
  have big : ∀ᶠ p : Nat.Primes in cofinite, Fintype.card (R A) < p.val :=
    Subtype.val_injective.tendsto_cofinite.eventually
      (Nat.cofinite_eq_atTop.symm ▸ eventually_gt_atTop _)
  filter_upwards [image_theta A j, split_p B j.toRingHom, big] with p θ sp hp H h
  let ι := algebraMap K (AlgebraicClosure K)
  let m := B.map (f := .id K) (g := ι) ι rfl
  let e : A.Short p ≃ₗ[ZMod p] B.Short p :=
    .ofBijective ((ntors.map p m).toZModLinearMap p)
      (B.bijective_ntors_map ι rfl p)
  obtain ⟨a, ha⟩ := θ H h
  obtain ⟨d, hd⟩ := from_image (op A p) sp e
    (fun u x => Subtype.ext (u.naturality (f := .id K) (g := ι) ι rfl x.val).symm)
    H a ha
  exact descend A p hp H h d hd

end BSD.Common.Faltings

end
end OAI.NumberTheory.BirchSwinnertonDyer
