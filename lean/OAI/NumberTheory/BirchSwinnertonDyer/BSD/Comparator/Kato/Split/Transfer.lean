module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Split
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Transferring the length statement to the full group ring
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open BSDSpec.Kato
open P6
open Brand hiding Λ reduce
open Nat (Primes)
open Function
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

namespace Split
variable (W : Split p)

/-- Witnesses of a branch length theorem with semilinear comparison maps. -/
def Supports (τ : Branch p)
    {X Y V : Type} [AddCommGroup X] [Module W.Ω X] [AddCommGroup Y] [Module W.Ω Y]
    (i : X →ₗ[W.Ω] Y) (b : W.Ω) (z : V → Y)
    (C : Type) [AddCommGroup C] [Module W.Ω C] : Prop :=
  ∃ (X' : Type) (_ : AddCommGroup X') (_ : Module (Λ p) X')
    (Y' : Type) (_ : AddCommGroup Y') (_ : Module (Λ p) Y')
    (C' : Type) (_ : AddCommGroup C') (_ : Module (Λ p) C')
    (i' : X' →ₗ[Λ p] Y') (z' : V → Y')
    (x : W.Landing τ X X') (y : W.Landing τ Y Y') (_ : W.Landing τ C C'),
  (∀ t, y.f (i t) = i' (x.f t)) ∧
  (∀ v, ∃ c : Λ p, c ≠ 0 ∧ c • ((2 : Λ p) • y.f (z v) - z' v) = 0) ∧
  (∀ (w : Ideal (Λ p)) [w.IsPrime], w.height = 1 → (2 : Λ p) ∉ w →
    Nonempty (LocalizedModule w.primeCompl Y' ≃ₗ[Localization w.primeCompl]
      Localization w.primeCompl)) ∧
  Located i' (2 * W.cut τ b) z' C'

variable {X Y V C : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C]
  {X' Y' C' : Type} [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup C']

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open LocalizedModule hiding mk
local notation "frac" => LocalizedModule.mk
section
variable {R A : Type} [CommRing R] [CommRing A]
  [Module R X] [Module R Y] [Module R C] [Module A X'] [Module A Y'] [Module A C']

private theorem contains_of_equiv
    {i : X →ₗ[R] Y} {b : R} {z : V → Y}
    {i' : X' →ₗ[A] Y'} {b' : A} {z' : V → Y'}
    (e : R ≃+* A) (x : X ≃ₛₗ[(e : R →+* A)] X') (y : Y ≃ₛₗ[(e : R →+* A)] Y')
    (c : C ≃ₛₗ[(e : R →+* A)] C')
    (d : A) (hd : IsUnit d) (hb : b' = d * e b)
    (hi : ∀ t, y (i t) = i' (x t)) (hz : ∀ v, d • y (z v) = z' v)
    (h : Contains i' b' z' C') : Contains i b z C := by
  obtain ⟨⟨g⟩, finite, w, hw, len⟩ := h
  have lenC : Module.length R C = Module.length A C' := by
    apply WithBot.coe_injective
    rw [Module.coe_length, Module.coe_length]
    exact Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComap c)
  refine ⟨⟨?_⟩, lenC ▸ finite, x.symm ∘ w, ?_, ?_⟩
  · exact x.trans (g.trans e.toSemilinearEquiv.symm)
  · intro v t
    rw [← y.injective.eq_iff, ← hd.smul_left_cancel, hz, y.map_smulₛₗ, hi]
    rw [← mul_smul]
    change (d * e b) • i' (x t) = _ ↔ t = x.symm (w v)
    rw [← hb, hw, LinearEquiv.eq_symm_apply]
  · rw [lenC, ← len, Module.length_quotient, Module.length_quotient,
      ← Order.coheight_orderIso (Submodule.orderIsoMapComap x), Submodule.orderIsoMapComap_apply,
      Submodule.map_span, ← Set.range_comp]
    simp [Function.comp_def]

-- Fraction criterion: if denominators all lift and a semilinear map
-- has kernel and cokernel killed by denominators, then it induces an
-- additive isomorphism of localizations on the nose by fractions.
private theorem along
    {S : Submonoid R} {T : Submonoid A} {σ : R →+* A}
    (g : S →* T) (hg : ∀ s, (g s).val = σ s) (surj : Surjective g)
    (f : X →ₛₗ[σ] X') (ker : ∀ x, f x = 0 → ∃ s : S, s • x = 0)
    (lift : ∀ y, ∃ (t : T) (x : X), f x = t • y) :
    ∃ e : LocalizedModule S X ≃+ LocalizedModule T X',
      ∀ x s, e (frac x s) = frac (f x) (g s) := by
  have sm (s : S) (x) : f (s • x) = g s • f x := by
    change f (s.val • x) = (g s).val • f x
    rw [hg, f.map_smulₛₗ]
  let F (x : LocalizedModule S X) := x.liftOn (fun p => frac (f p.1) (g p.2)) (by
    rintro ⟨x, s⟩ ⟨y, t⟩ ⟨u, hu⟩
    refine mk_eq.mpr ⟨g u, ?_⟩
    simp only [← sm]
    exact congrArg f hu)
  have mk (x s) : F (frac x s) = frac (f x) (g s) := rfl
  have surjF : Surjective F := by
    intro y
    induction y with | _ y t =>
    obtain ⟨u, x, hx⟩ := lift y
    obtain ⟨s, hs⟩ := surj (u*t)
    exact ⟨frac x s, by rw [mk, hx, hs, mk_cancel_common_left]⟩
  have inj : Injective F := by
    intro x y
    induction x with | _ x s =>
    induction y with | _ y t =>
    rw [mk, mk, mk_eq, mk_eq]
    rintro ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := surj v
    simp only [← sm] at hv
    rw [← sub_eq_zero, ← map_sub] at hv
    obtain ⟨z, hz⟩ := ker _ hv
    exact ⟨z*u, by simpa only [mul_smul, smul_sub, sub_eq_zero] using hz⟩
  have add : ∀ x y, F (x+y) = F x + F y := by
    apply induction_on₂
    intro x y s t
    rw [mk_add_mk, mk, map_mul, map_add, sm, sm, mk, mk, mk_add_mk]
  exact ⟨⟨.ofBijective F ⟨inj, surjF⟩, add⟩, mk⟩

variable {S : Submonoid R} {T : Submonoid A} {σ : R →+* A}

private theorem along_ring
    (g : S →* T) (hg : ∀ s, (g s).val = σ s) (surj : Surjective g)
    (ker : ∀ x, σ x = 0 → ∃ s : S, s.val * x = 0) (lift : Surjective σ) :
    ∃ e : Localization S ≃+* Localization T,
      ∀ x s, e (Localization.mk x s) = Localization.mk (σ x) (g s) := by
  let f : R →ₛₗ[σ] A := { σ with map_smul' := σ.map_mul }
  obtain ⟨e, he⟩ := along g hg surj f ker (fun y => ⟨1, lift _⟩)
  change Localization S ≃+ Localization T at e
  change ∀ x s, e (Localization.mk x s) = Localization.mk (σ x) (g s) at he
  have mul (x y : Localization S) : e (x*y) = e x * e y := by
    induction x using Localization.induction_on
    induction y using Localization.induction_on
    rw [Localization.mk_mul, he, he, he, map_mul, map_mul, Localization.mk_mul]
  exact ⟨{ e with map_mul' := mul }, he⟩

private theorem along_module
    (g : S →* T) (hg : ∀ s, (g s).val = σ s) (surj : Surjective g)
    (e : Localization S ≃+* Localization T)
    (he : ∀ x s, e (Localization.mk x s) = Localization.mk (σ x) (g s))
    (f : X →ₛₗ[σ] X') (ker : ∀ x, f x = 0 → ∃ s : S, s • x = 0)
    (lift : ∀ y, ∃ (t : T) (x : X), f x = t • y) :
    ∃ h : LocalizedModule S X ≃ₛₗ[RingHomClass.toRingHom e] LocalizedModule T X',
      ∀ x s, h (frac x s) = frac (f x) (g s) := by
  obtain ⟨h, hh⟩ := along g hg surj f ker lift
  have sm (a) (x : LocalizedModule S X) : h (a • x) = e a • h x := by
    induction a using Localization.induction_on
    induction x with | _ x s =>
    rw [mk_smul_mk, hh, map_mul, f.map_smulₛₗ, he, hh, mk_smul_mk]
  exact ⟨{ h with map_smul' := sm }, hh⟩

-- Equality of two zeta elements in the branch localization,
-- under a compatibility which only holds up to torsion.
private theorem along_z [IsDomain A]
    (w : Ideal A) [w.IsPrime]
    (h : LocalizedModule w.primeCompl Y' ≃ₗ[Localization w.primeCompl]
      Localization w.primeCompl)
    {d : A} {y z : Y'} (hz : ∃ c : A, c ≠ 0 ∧ c • (d • y - z) = 0) :
    algebraMap A (Localization w.primeCompl) d • frac y (1 : w.primeCompl) = frac z 1 := by
  obtain ⟨c, hc, hz⟩ := hz
  have hc' := (IsLocalization.injective (Localization w.primeCompl)
    w.primeCompl_le_nonZeroDivisors).ne hc
  rw [map_zero] at hc'
  replace hz := congrArg (mkLinearMap w.primeCompl Y') hz
  rw [map_smul, map_sub, map_smul, map_zero, mkLinearMap_apply, mkLinearMap_apply] at hz
  rw [← IsScalarTower.algebraMap_smul (Localization w.primeCompl) c,
    ← IsScalarTower.algebraMap_smul (Localization w.primeCompl) d] at hz
  rw [← sub_eq_zero, ← h.injective.eq_iff, map_zero]
  exact (mul_eq_zero.mp (by rw [← smul_eq_mul, ← map_smul, hz, map_zero])).resolve_left hc'

end

variable [Module W.Ω X] [Module W.Ω Y] [Module W.Ω C]

private theorem member
    (v : Ideal W.Ω) [v.IsPrime] (away : (2 : W.Ω) ∉ v) :
    ∃ τ, W.coin τ ∉ v ∧ ∃ (w : Ideal (Λ p)) (_ : w.IsPrime),
      (2 : Λ p) ∉ w ∧ ∀ a, W.cut τ a ∈ w ↔ a ∈ v := by
  obtain ⟨τ, hτ⟩ : ∃ τ, W.coin τ ∉ v := by
    by_contra! hc
    rw [← W.sum_coin] at away
    exact away (v.sum_mem (fun τ _ => hc τ))
  refine ⟨τ, hτ, v.comap W.stem, inferInstance, ?_, ?_⟩
  · rwa [Ideal.mem_comap, map_ofNat]
  · intro a
    have hh (x) : W.coin τ * x ∈ v ↔ x ∈ v := by
      rw [Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance, or_iff_right hτ]
    rw [Ideal.mem_comap, ← hh, ← fold_apply, fold_cut, hh]

private theorem along_landing [Module (Λ p) X']
    (v : Ideal W.Ω) [v.IsPrime] (w : Ideal (Λ p)) [w.IsPrime]
    (τ : Branch p) (hτ : W.coin τ ∉ v) (away : (2 : Λ p) ∉ w)
    (g : v.primeCompl →* w.primeCompl) (hg : ∀ s, (g s).val = W.cut τ s) (surj : Surjective g)
    (e : Localization v.primeCompl ≃+* Localization w.primeCompl)
    (he : ∀ x s, e (Localization.mk x s) = Localization.mk (W.cut τ x) (g s))
    (t : W.Landing τ X X') :
    ∃ h : LocalizedModule v.primeCompl X ≃ₛₗ[RingHomClass.toRingHom e]
        LocalizedModule w.primeCompl X',
      ∀ x s, h (frac x s) = frac (t.f x) (g s) :=
  along_module g hg surj e he t.f
    (fun x hx => ⟨⟨W.coin τ, hτ⟩, t.ker x hx⟩)
    (fun y => ⟨⟨2, away⟩, t.lift y⟩)

/-- If length equality holds on each branch, and there are maps to
the branches as specified by `Supports`, it holds over the full
group ring (both statements are away from the prime 2). -/
theorem located_of_supports {i : X →ₗ[W.Ω] Y} {b : W.Ω} {z : V → Y}
    (h : ∀ τ, W.Supports τ i b z C) : Located i b z C := by
  intro v pv hv away
  obtain ⟨τ, hτ, w, pw, away', hw⟩ := W.member v away
  let g : v.primeCompl →* w.primeCompl :=
    { toFun := fun s => ⟨W.cut τ s, (hw s).not.mpr s.property⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
  have surj : Surjective g := by
    rintro ⟨t, ht⟩
    obtain ⟨s, rfl⟩ := W.surj_cut τ t
    exact ⟨⟨s, (hw s).not.mp ht⟩, rfl⟩
  have ker : ∀ a, W.cut τ a = 0 → ∃ s : v.primeCompl, s.val * a = 0 :=
    fun a ha => ⟨⟨W.coin τ, hτ⟩, (W.fold_cut τ a).symm.trans (by rw [ha, map_zero])⟩
  obtain ⟨e, he⟩ := along_ring (σ := (W.cut τ).toRingHom) g
    (fun _ => rfl) surj ker (W.surj_cut τ)
  have height : w.height = 1 := by
    have dim := ringKrullDim_eq_of_ringEquiv e
    rwa [IsLocalization.AtPrime.ringKrullDim_eq_height v,
      IsLocalization.AtPrime.ringKrullDim_eq_height w, WithBot.coe_inj, hv, eq_comm] at dim
  obtain ⟨X', _, _, Y', _, _, C', _, _, i', z', x, y, c, hi, hz, free, loc⟩ := h τ
  obtain ⟨u, hu⟩ := W.along_landing v w τ hτ away' g (fun _ => rfl) surj e he x
  obtain ⟨q, hq⟩ := W.along_landing v w τ hτ away' g (fun _ => rfl) surj e he y
  obtain ⟨r, _⟩ := W.along_landing v w τ hτ away' g (fun _ => rfl) surj e he c
  refine contains_of_equiv e u q r (algebraMap (Λ p) _ 2) ?_ ?_ ?_ ?_ (loc w height away')
  · exact IsLocalization.map_units _ (⟨2, away'⟩ : w.primeCompl)
  · have eb := he b 1
    rw [map_one] at eb
    rw [map_mul]
    exact congrArg (_ * ·) eb.symm
  · apply induction_on
    intro t s
    rw [hu, map_mk, map_mk, hq, hi]
  · obtain ⟨l⟩ := free w height away'
    intro t
    rw [hq, map_one]
    exact along_z w l (hz t)

end Split
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
