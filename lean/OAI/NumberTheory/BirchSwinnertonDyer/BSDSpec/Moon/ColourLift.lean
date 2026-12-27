module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.MoonLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.SpreadModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LiftPlus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PlusLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PlusAction
import Mathlib.FieldTheory.Finite.Basic

/-!
# Lifts of geometric Frobenius

Elementary functoriality (in particular restriction to open), and
cyclotomic calibration. For normal models, existence, uniqueness up
to inertia and conjugacy, and readings of the Frobenius factors.
-/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon

open AlgebraicGeometry CategoryTheory Trace
open Abelian

variable {X Y : Scheme.{0}} {k k' : Type} [Field k] [Field k']
    {η : Spec (.of k) ⟶ X} {θ : Spec (.of k) ⟶ Y}
    {x : X} {q : ℕ} {σ : Galois k}

namespace Lift

/-- Functoriality in both field and base. -/
lemma functorial (h : Lift η x q σ) (f : X ⟶ Y)
    {θ : Spec (.of k') ⟶ Y} {τ : Galois k'}
    (i : k' →+* k) (hc : η ≫ f = Spec.map (CommRingCat.ofHom i) ≫ θ)
    (I : AlgebraicClosure k' →+* AlgebraicClosure k)
    (hi : ∀ a, I (algebraMap k' _ a) = algebraMap k _ (i a))
    (ht : ∀ a, σ (I a) = I (τ a)) :
    Lift θ (f x) q τ := by
  obtain ⟨R, L, _, _, _, _, _, _, _, j, r, s, t, hj, hx, hσ, hs, hq⟩ := h
  refine ⟨R, L, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, j ≫ f, r.comp I, s, t, ?_,
    congrArg f hx, fun a => (hσ _).trans (congrArg r (ht a)), hs, hq⟩
  rw [← Category.assoc, hj, Category.assoc, hc, ← Category.assoc, ← Spec.map_comp]
  have he : CommRingCat.ofHom i ≫ CommRingCat.ofHom (r.comp (algebraMap k _)) =
      CommRingCat.ofHom ((r.comp I).comp (algebraMap k' _)) := by
    ext a; exact congrArg r (hi a).symm
  rw [he]

lemma map (h : Lift η x q σ) (f : X ⟶ Y) (hc : η ≫ f = θ) : Lift θ (f x) q σ :=
  h.functorial f (RingHom.id _) (hc.trans (by simp)) (RingHom.id _) (fun _ => rfl)
    (fun _ => rfl)

lemma conj (h : Lift η x q σ) (g : Galois k) : Lift η x q (g * σ * g⁻¹) :=
  h.functorial (𝟙 X) (RingHom.id _) (by simp) g.symm.toRingHom g.symm.commutes (by
    intro a
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    exact (g.symm_apply_apply _).symm)

lemma pow (h : Lift η x q σ) (n : ℕ) : Lift η x (q ^ n) (σ ^ n) := by
  obtain ⟨R, L, _, _, _, _, _, _, _, j, r, s, t, hj, hx, hσ, hs, hq⟩ := h
  suffices ∃ (u : R →+* R) (v : L →+* L),
      (∀ a, v (r a) = r ((σ ^ n) a)) ∧
      (∀ b, v (algebraMap R L b) = algebraMap R L (u b)) ∧
      (∀ b, IsLocalRing.residue R (u b) ^ (q ^ n) = IsLocalRing.residue R b) from
    this.elim fun u hu => hu.elim fun v hv =>
      ⟨R, L, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, j, r, u, v, hj, hx, hv⟩
  induction n with
  | zero =>
    simp only [pow_zero, pow_one]
    exact ⟨RingHom.id _, RingHom.id _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨u, v, hv, hu, hb⟩ := ih
    refine ⟨u.comp s, v.comp t, fun a => ?_, fun b => ?_, fun b => ?_⟩
    · rw [RingHom.comp_apply, hσ, hv, pow_succ, AlgEquiv.mul_apply]
    · rw [RingHom.comp_apply, hs, hu]; rfl
    · rw [RingHom.comp_apply, pow_succ, pow_mul, hb, hq]

end Lift

lemma lift_open (f : X ⟶ Y) [IsOpenImmersion f] (hc : η ≫ f = θ) :
    Lift η x q σ ↔ Lift θ (f x) q σ := by
  refine ⟨fun h => h.map f hc, ?_⟩
  rintro ⟨R, L, _, _, _, _, _, _, _, j, r, s, t, hj, hx, h⟩
  have hr : Set.range j ⊆ Set.range f := by
    rintro _ ⟨a, rfl⟩
    exact (IsLocalRing.specializes_closedPoint a).mem_open
      (f.isOpenEmbedding.isOpen_range.preimage j.continuous) ⟨x, hx.symm⟩
  let l := IsOpenImmersion.lift f j hr
  have hl : l ≫ f = j := IsOpenImmersion.lift_fac ..
  refine ⟨R, L, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, l, r, s, t, ?_,
    f.isOpenEmbedding.injective ?_, h⟩
  · rw [← cancel_mono f, Category.assoc, Category.assoc, hl, hc, hj]
  · change (l ≫ f) _ = _
    rwa [hl]

variable {V W : Rho (Galois k)}

lemma unram_open (f : X ⟶ Y) [IsOpenImmersion f] (hc : η ≫ f = θ) :
    Unram η V x ↔ Unram θ V (f x) := by
  simp only [Unram, lift_open f hc]

lemma fiber_open [FiniteTypeZ X] [FiniteTypeZ Y] (f : X ⟶ Y) [IsOpenImmersion f]
    (hc : η ≫ f = θ) (y : CP X) :
    fiber η V y = fiber θ V (y.map f) := by
  unfold fiber
  rw [CP.q_open, CP.val_map, show Lift η y y.q = Lift θ (f y) y.q from
    funext fun _ => propext (lift_open f hc)]

lemma Unram.mono (h : Unram η V x) (hw : V.ρ.ker ≤ W.ρ.ker) : Unram η W x :=
  fun _ hσ => hw (h _ hσ)

lemma Unram.iso (h : Unram η V x) (e : V.Iso W) : Unram η W x :=
  h.mono e.ker_eq.le

lemma Unram.ss (h : Unram η V x) : Unram η V.ss x :=
  h.mono V.ker_le_ss

lemma Unram.tprod (hv : Unram η V x) (hw : Unram η W x) : Unram η (V.tprod W) x :=
  fun σ h => V.le_ker_tprod W ⟨hv σ h, hw σ h⟩

lemma fiber_ss (η : Spec (.of k) ⟶ X) (V : Rho (Galois k)) :
    fiber η V.ss = fiber η V :=
  funext fun _ => V.roots_ss _

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {Λ : Factors X}

lemma Realizes.iso (h : Realizes η ℓ V Λ) (e : V.Iso W) : Realizes η ℓ W Λ := by
  obtain ⟨hw, U, hd, hu⟩ := h
  have hf : fiber η V = fiber η W := by unfold fiber; rw [e.roots_eq]
  exact ⟨e.char_eq ▸ hw, U, hd,
    fun x hx => ⟨(hu x hx).1.iso e, hf ▸ (hu x hx).2⟩⟩

lemma Realizes.ss (h : Realizes η ℓ V Λ) : Realizes η ℓ V.ss Λ := by
  obtain ⟨hw, U, hd, hu⟩ := h
  refine ⟨V.char_ss_fun.symm ▸ hw, U, hd, fun x hx => ⟨(hu x hx).1.ss, ?_⟩⟩
  rw [fiber_ss]
  exact (hu x hx).2

section Cyclo

open BSD.Common IsLocalRing

omit [Algebra ℚ_[ℓ] ℂ] in
private lemma enough (hk : (ℓ.val : k) ≠ 0) (i : ℕ) :
    HasEnoughRootsOfUnity (AlgebraicClosure k) (ℓ.val ^ i) := by
  have : NeZero ((ℓ.val ^ i : ℕ) : AlgebraicClosure k) :=
    ⟨by simpa using (map_ne_zero (algebraMap k (AlgebraicClosure k))).mpr (pow_ne_zero i hk)⟩
  infer_instance

lemma cyclo_naturality (i : AlgebraicClosure k →+* AlgebraicClosure k')
    (σ : Galois k) (τ : Galois k') (h : ∀ a, i (σ a) = τ (i a))
    (hk : (ℓ.val : k) ≠ 0) :
    cyclo k ℓ σ = cyclo k' ℓ τ := by
  suffices (cyc k ℓ σ).val = (cyc k' ℓ τ).val from
    congrArg ((algebraMap ℚ_[ℓ] ℂ).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])) this
  refine PadicInt.ext_of_toZModPow.mp fun j => ?_
  have hk' : (ℓ.val : k') ≠ 0 := by
    intro hf
    have hf' := congrArg (algebraMap k' (AlgebraicClosure k')) hf
    exact ((map_ne_zero (i.comp (algebraMap k _))).mpr hk) (by simpa using hf')
  have := enough hk
  have := enough hk'
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot
    (AlgebraicClosure k) (ℓ.val ^ j)
  apply ZMod.val_injective
  apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  have hσ : σ z = _ :=
    cyclotomicCharacter.spec ℓ.val σ.toRingEquiv z hz.pow_eq_one
  refine hσ.symm.trans (i.injective ?_)
  rw [h, map_pow]
  exact cyclotomicCharacter.spec ℓ.val τ.toRingEquiv (i z)
    (hz.map_of_injective i.injective).pow_eq_one

private lemma cast_eq {R : Type} [CommMonoid R] {z : R}
    {n a b : ℕ} [NeZero n] (hz : IsPrimitiveRoot z n) (he : z ^ a = z ^ b) :
    (a : ZMod n) = b := by
  apply ZMod.val_injective
  apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rwa [ZMod.val_natCast, ZMod.val_natCast,
    ← pow_eq_pow_mod _ hz.pow_eq_one, ← pow_eq_pow_mod _ hz.pow_eq_one]

private lemma residue_primitive {R : Type} [CommRing R] [IsLocalRing R] [IsDomain R]
    {n : ℕ} [NeZero n] {z : R} (hz : IsPrimitiveRoot z n)
    (hn : (n : ResidueField R) ≠ 0) :
    IsPrimitiveRoot (residue R z) n := by
  have : NeZero (n : ResidueField R) := ⟨hn⟩
  rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic _ (residue R)]
  exact (hz.isRoot_cyclotomic (Nat.pos_of_neZero n)).map

private lemma residue_ne_zero {R : Type} [CommRing R] [IsLocalRing R]
    (j : Spec (.of R) ⟶ X) {n : ℕ}
    (hx : (n : X.residueField (j (closedPoint R))) ≠ 0) :
    (n : ResidueField R) ≠ 0 := by
  let f := Spec.map (CommRingCat.ofHom (residue R)) ≫ j
  let w := Scheme.SpecToEquivOfField (ResidueField R) X f
  have hw : w.1 = j (closedPoint R) := congrArg j (comap_closedPoint (residue R))
  rw [← hw] at hx
  simpa using (map_ne_zero w.2.hom).mpr hx

/-- Calibration for a lift of the inverse q-power. -/
lemma Lift.cyclo_eq (h : Lift η x q σ)
    (hx : ringChar (X.residueField x) ≠ ℓ.val) :
    cyclo k ℓ σ = (q : ℂ)⁻¹ := by
  obtain ⟨R, L, _, _, _, _, _, _, _, j, r, s, t, -, rfl, hσ, hs, hq⟩ := h
  have hn : (ℓ.val : ResidueField R) ≠ 0 :=
    residue_ne_zero j (CharP.cast_ne_zero_of_ne_of_prime _ ℓ.prop hx)
  have hk : (ℓ.val : k) ≠ 0 := by
    intro hf
    have hL := congrArg (r.comp (algebraMap k _)) hf
    have hR : (ℓ.val : R) = 0 := IsFractionRing.injective R L (by simpa using hL)
    exact hn (by simpa using congrArg (residue R) hR)
  suffices (cyc k ℓ σ).val * q = (1 : ℤ_[ℓ]) by
    let i := (algebraMap ℚ_[ℓ] ℂ).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])
    apply eq_inv_of_mul_eq_one_left
    change i (cyc k ℓ σ).val * (q : ℂ) = 1
    rw [← map_natCast i, ← map_mul, this, map_one]
  refine PadicInt.ext_of_toZModPow.mp fun i => ?_
  have := enough hk
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot
    (AlgebraicClosure k) (ℓ.val ^ i)
  have hr := hz.map_of_injective r.injective
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff (R := R) |>.mp
    ((hr.isIntegral (Nat.pos_of_neZero _)).tower_top)
  have ha' : IsPrimitiveRoot a (ℓ.val ^ i) :=
    (ha.symm ▸ hr : IsPrimitiveRoot (algebraMap R L a) _).of_map_of_injective
      (IsFractionRing.injective R L)
  have hres := residue_primitive ha' (by simpa using pow_ne_zero i hn)
  let u := (cyc k ℓ σ).val.toZModPow i
  have hz' : σ z = z ^ u.val :=
    cyclotomicCharacter.spec ℓ.val σ.toRingEquiv z hz.pow_eq_one
  have hs' : s a = a ^ u.val :=
    IsFractionRing.injective R L (by rw [← hs, ha, hσ, hz', map_pow, map_pow, ha])
  rw [map_mul, map_natCast, map_one]
  have he : residue R a ^ (u.val * q) = residue R a ^ 1 := by
    rw [pow_mul, ← map_pow, ← hs', hq, pow_one]
  simpa using cast_eq hres he

end Cyclo

section Normal

open IsLocalRing

open BSD.Moon in
private lemma affine_places (R k : Type) [CommRing R] [Field k]
    [IsIntegrallyClosed R] [Algebra R k] [IsFractionRing R k]
    {F : Type} [Field F] [Finite F] (x : R →+* F) (n : ℕ) :
    let η := Spec.map (CommRingCat.ofHom (algebraMap R k))
    let y := Spec.map (CommRingCat.ofHom x) (closedPoint F)
    let q := Nat.card F ^ n
    (∃ σ, Lift η y q σ) ∧
    (∀ σ τ, Lift η y q σ → Lift η y q τ → ∃ g, Lift η y 1 ((g * σ * g⁻¹) * τ⁻¹)) := by
  have hp : ∃ φ : Galois F, ∀ a, φ a = a ^ (Nat.card F ^ n) := by
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
        obtain ⟨φ, hφ⟩ := ih
        let := Fintype.ofFinite F
        refine ⟨FiniteField.frobeniusAlgEquivOfAlgebraic F _ * φ, fun a => ?_⟩
        rw [AlgEquiv.mul_apply, hφ, pow_succ, pow_mul, Nat.card_eq_fintype_card]
        rfl
  obtain ⟨φ, hφ⟩ := hp
  dsimp only
  simp only [lift_iff_plus_ac, ← hφ, pow_one]
  constructor
  · obtain ⟨u, hu⟩ := Plus.lift k ((algebraMap F (AlgebraicClosure F)).comp x)
    obtain ⟨σ, hσ⟩ := Plus.transitive (φ.toRingEquiv.toRingHom.comp u) u (by
      rw [RingHom.comp_assoc, hu]; exact RingHom.ext fun a => φ.commutes (x a))
    exact ⟨σ, u, hu, fun a => DFunLike.congr_fun hσ a⟩
  · rintro σ τ ⟨u, hu, hσ⟩ ⟨v, hv, hτ⟩
    obtain ⟨g, hgu⟩ := Plus.transitive v u (hv.trans hu.symm)
    refine ⟨g, v, hv, fun a => φ.injective ?_⟩
    have hg b : v (Plus.act R g b) = u b := DFunLike.congr_fun hgu b
    rw [Plus.act_mul, Plus.act_mul, Plus.act_mul]
    simp only [RingHom.comp_apply]
    rw [hg, hσ, ← hg, ← RingHom.comp_apply (Plus.act R g), ← Plus.act_mul,
      mul_inv_cancel, Plus.act_one, RingHom.id_apply, ← hτ (Plus.act R τ⁻¹ a),
      ← RingHom.comp_apply (Plus.act R τ), ← Plus.act_mul, mul_inv_cancel, Plus.act_one,
      RingHom.id_apply]

private lemma places (h : NormalGeneric η)
    {F : Type} [Field F] [Finite F] (x : Spec (.of F) ⟶ X) (n : ℕ) :
    let y := x (closedPoint F)
    let q := Nat.card F ^ n
    (∃ σ, Lift η y q σ) ∧
    (∀ σ τ, Lift η y q σ → Lift η y q τ → ∃ g, Lift η y 1 ((g * σ * g⁻¹) * τ⁻¹)) := by
  obtain ⟨R, _, _, i, _, hx, hc, _, _, _⟩ := h.exists_chart (x (closedPoint F))
  have hr : Set.range x ⊆ Set.range i := by
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a (closedPoint F)]
  rw [← IsOpenImmersion.lift_fac i x hr]
  obtain ⟨j, hj⟩ := Spec.map_surjective (IsOpenImmersion.lift i x hr)
  rw [← hj]
  simp only [Scheme.Hom.comp_apply, ← lift_open i hc]
  exact affine_places R k j.hom n

lemma NormalGeneric.exists_lift_at (h : NormalGeneric η)
    {F : Type} [Field F] [Finite F] (x : Spec (.of F) ⟶ X) :
    ∃ σ, Lift η (x (closedPoint F)) (Nat.card F) σ := by
  simpa using (places h x 1).1

lemma NormalGeneric.exists_lift (h : NormalGeneric η) (x : X) [Finite (X.residueField x)] :
    ∃ σ, Lift η x (Nat.card (X.residueField x)) σ := by
  have hh := h.exists_lift_at (F := X.residueField x) (X.fromSpecResidueField x)
  erw [X.fromSpecResidueField_apply x (closedPoint (X.residueField x))] at hh
  exact hh

lemma Model.exists_lift (h : Model η) (x : CP X) :
    ∃ σ, Lift η x x.q σ :=
  have := h.ft
  h.toNormalGeneric.exists_lift x

lemma NormalGeneric.lift_conjugate (h : NormalGeneric η)
    [Finite (X.residueField x)] {n : ℕ} {σ τ : Galois k}
    (hσ : Lift η x (Nat.card (X.residueField x) ^ n) σ)
    (hτ : Lift η x (Nat.card (X.residueField x) ^ n) τ) :
    ∃ g, Lift η x 1 ((g * σ * g⁻¹) * τ⁻¹) := by
  have hc := (places h (F := X.residueField x) (X.fromSpecResidueField x) n).2 σ τ
  erw [X.fromSpecResidueField_apply x (closedPoint (X.residueField x))] at hc
  exact hc hσ hτ

lemma Unram.roots_eq (hv : Unram η V x) (h : NormalGeneric η)
    [Finite (X.residueField x)] {n : ℕ} {σ τ : Galois k}
    (hσ : Lift η x (Nat.card (X.residueField x) ^ n) σ)
    (hτ : Lift η x (Nat.card (X.residueField x) ^ n) τ) :
    V.roots σ = V.roots τ := by
  obtain ⟨g, hg⟩ := h.lift_conjugate hσ hτ
  have he : V.ρ (g * σ * g⁻¹) = V.ρ τ := calc
    _ = V.ρ (((g * σ * g⁻¹) * τ⁻¹) * τ) := by rw [inv_mul_cancel_right]
    _ = _ := by rw [map_mul, (hv _ hg : V.ρ _ = 1), one_mul]
  rw [← V.roots_conj g σ]
  unfold Rho.roots
  rw [he]

lemma Unram.fiber_pow {x : CP X} (hv : Unram η V x) (h : Model η)
    {n : ℕ} (hσ : Lift η x (x.q ^ n) σ) :
    (fiber η V x).map (· ^ n) = V.roots σ := by
  have := h.ft
  unfold fiber
  rw [← V.roots_pow]
  exact hv.roots_eq h.toNormalGeneric ((Classical.epsilon_spec (h.exists_lift x)).pow n) hσ

lemma Unram.fiber_eq {x : CP X} (hv : Unram η V x) (h : Model η)
    (hσ : Lift η x x.q σ) : fiber η V x = V.roots σ := by
  simpa using hv.fiber_pow h (n := 1) (σ := σ) (by simpa)

theorem liftGoal : LiftGoal := by
  intro _ _ _ η h x
  exact ⟨h.exists_lift x, fun _ hv _ hσ => hv.fiber_eq h hσ⟩

end Normal

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon
