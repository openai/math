module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Mask
import Mathlib.RingTheory.LocalProperties.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile

open TopologicalSpace Common.Hodge

variable {p : Nat.Primes} (h : EdgeProfile p)
    {S T : Type} [CommRing S] [CommRing T]

/-- The ring map focuses on the support at the indicated point. -/
def Focused (f : h.Punct →+* S) (g : WeilGroup p) : Prop :=
  g ∈ h.support ∧ ∀ U : Clopens (WeilGroup p), g ∈ U → f (h.mask U) = 1

lemma Focused.comp {h : EdgeProfile p} {f : h.Punct →+* S} {g : WeilGroup p}
    (hf : h.Focused f g) (j : S →+* T) :
    h.Focused (j.comp f) g :=
  ⟨hf.1, fun U m => by rw [RingHom.comp_apply, hf.2 _ m, map_one]⟩

lemma exists_focused [IsLocalRing S] (f : h.Punct →+* S) : ∃ g, h.Focused f g := by
  classical
  by_contra he
  have hn (g : h.support) :
      ∃ U : Clopens (WeilGroup p), (g : WeilGroup p) ∈ U ∧ IsUnit (f (1 - h.mask U)) := by
    have : ¬ h.Focused f g := fun hf => he ⟨g,hf⟩
    unfold Focused at this
    push Not at this
    obtain ⟨U,m,hu⟩ := this g.2
    refine ⟨U,m,?_⟩
    rw [map_sub, map_one]
    refine (IsLocalRing.isUnit_or_isUnit_of_add_one (sub_add_cancel ..)).resolve_right fun un => ?_
    apply hu
    apply un.mul_left_cancel
    rw [mul_one]
    exact (h.mask_idempotent U).map f
  choose U m hu using hn
  obtain ⟨s,cov⟩ := h.compact.elim_finite_subcover (fun g => (U g : Set _))
    (fun g => (U g).isClopen.isOpen) (fun g mg => by apply Set.mem_iUnion.mpr; exact ⟨⟨g,mg⟩,m _⟩)
  have eq : ∏ i ∈ s, (1 - h.mask (U i)) = 0 := by
    refine h.eqP_of_local fun g mg => ?_
    obtain ⟨i,mi,mg⟩ := Set.mem_iUnion₂.mp (cov mg)
    refine ⟨U i,mg,?_⟩
    rw [map_prod, map_zero]
    exact Finset.prod_eq_zero mi (by rw [map_sub, map_one, mask_one, sub_self])
  have un : IsUnit (f (∏ i ∈ s, (1 - h.mask (U i)))) := by
    rw [map_prod]
    exact IsUnit.prod_iff.mpr fun i _ => hu i
  rw [eq, map_zero] at un
  exact un.ne_zero rfl

lemma Focused.factor {h : EdgeProfile p} {f : h.Punct →+* S} {g : WeilGroup p}
    (hf : h.Focused f g) {U : Clopens (WeilGroup p)} (m : g ∈ U) :
    ∃ j : (h.restrict U).Punct →+* S, ∀ a, j (h.resP _ (h.restrict_le U) a) = f a := by
  let r := (h.resP _ (h.restrict_le U)).toRingHom
  have sur : Function.Surjective r := by
    intro b
    obtain ⟨a,e,_⟩ := h.splitP_extend U b
    exact ⟨a,e⟩
  have ker : RingHom.ker r ≤ RingHom.ker f := by
    intro a ka
    have z : h.mask U * a = 0 := by
      apply h.splitP_inj U
      · rw [map_mul, mask_one, one_mul, map_zero]; exact RingHom.mem_ker.mp ka
      · rw [map_mul, mask_zero, zero_mul, map_zero]
    rw [RingHom.mem_ker, ← one_mul (f a), ← hf.2 U m, ← map_mul, z, map_zero]
  exact ⟨r.liftOfSurjective sur ⟨f,ker⟩, fun a => r.liftOfSurjective_comp_apply ..⟩

/-- Elements vanish if they vanish after postcomposition with focused maps. -/
lemma zero_of_focused (f : h.Punct →+* S) (a : S)
    (van : ∀ {T : Type} [CommRing T] (j : S →+* T) g, h.Focused (j.comp f) g → j a = 0) :
    a = 0 := by
  refine eq_zero_of_localization a fun P _ => ?_
  obtain ⟨g,hg⟩ := h.exists_focused ((algebraMap S (Localization.AtPrime P)).comp f)
  exact van _ _ hg

/-- Vanishing in punctured-target tests, after a local clopen restriction. -/
lemma zero_of_restrict (f : h.R →+* S) (hx : IsUnit (f h.X)) (a : S)
    (van : ∀ g ∈ h.support, ∃ U : Clopens (WeilGroup p), g ∈ U ∧
      ∀ {T : Type} [CommRing T] (j : S →+* T) (f' : (h.restrict U).R →+* T),
        (∀ b, f' (h.res _ (h.restrict_le U) b) = j (f b)) → j a = 0) :
    a = 0 := by
  refine h.zero_of_focused (IsLocalization.Away.lift h.X hx) a ?_
  intro T _ j g hg
  obtain ⟨U,m,hv⟩ := van g hg.1
  obtain ⟨u,hu⟩ := hg.factor m
  apply hv j (u.comp (h.restrict U).toPunct.toRingHom)
  intro b
  change u ((h.restrict U).toPunct _) = _
  rw [← h.resP_toPunct, hu, RingHom.comp_apply]
  exact congrArg j (IsLocalization.Away.lift_eq ..)

private lemma mul_mask_dvd (U : Clopens (WeilGroup p)) (a : h.Laurent) (n : ℕ)
    (ha : (p : (h.restrict U).Laurent)^n ∣ h.resL _ (h.restrict_le U) a) :
    (p : h.Laurent)^n ∣ PComp.of p (h.mask U) * a := by
  refine h.pow_dvdL_of_local _ _ fun g _ => ?_
  by_cases m : g ∈ U
  · exact ⟨U, m, by rw [map_mul]; exact dvd_mul_of_dvd_right ha _⟩
  exact ⟨Uᶜ, m, by rw [map_mul, resL_of, mask_zero, map_zero, zero_mul]; exact dvd_zero _⟩

lemma focused_maskCont [IsHausdorff (pIdeal p S) S] (f : h.Laurent →+* S)
    {g : WeilGroup p} (hf : h.Focused (f.comp (PComp.of p)) g)
    (a : C(WeilGroup p, ℤ_[p])) :
    f (h.maskCont a) = f (algebraMap _ _ (a g)) := by
  rw [← sub_eq_zero, ← map_sub]
  refine pHaus p fun n => ?_
  obtain ⟨U,m,app⟩ := h.maskCont_spec a n g hf.1
  have d : (p : h.Laurent)^n ∣ PComp.of p (h.mask U) *
      (h.maskCont a - algebraMap _ _ (a g)) := by
    refine h.mul_mask_dvd U _ _ ?_
    rw [map_sub, AlgHom.commutes]
    exact app _ _ (by rw [support_restrict]; exact Set.inter_subset_left)
  have e := map_dvd f d
  rwa [map_pow, map_natCast, map_mul, show f (PComp.of p (h.mask U)) = 1 from hf.2 U m,
    one_mul] at e

/-! ## Extension by zero with denominator -/

namespace CanExtend

variable {h} {U : Clopens (WeilGroup p)} {w : h.R}
    (e : h.CanExtend U w)

/-- Transfer an element from the clopen piece with the given denominator. -/
def transfer (a : (h.restrict U).R) := (e a).choose

lemma res_transfer (a) :
    h.res _ (h.restrict_le U) (e.transfer a) =
      h.res _ (h.restrict_le U) w * a := (e a).choose_spec.1

lemma res_compl_transfer (a) :
    h.res _ (h.restrict_le Uᶜ) (e.transfer a) = 0 := (e a).choose_spec.2

lemma transfer_add (a b) :
    e.transfer (a + b) = e.transfer a + e.transfer b :=
  h.split_inj U _ _
    (by rw [map_add, res_transfer, res_transfer, res_transfer, mul_add])
    (by rw [map_add, res_compl_transfer, res_compl_transfer, res_compl_transfer, zero_add])

lemma transfer_mul (a : h.R) (b) :
    e.transfer (h.res _ (h.restrict_le U) a * b) = a * e.transfer b :=
  h.split_inj U _ _
    (by rw [map_mul, res_transfer, res_transfer, mul_left_comm])
    (by rw [map_mul, res_compl_transfer, res_compl_transfer, mul_zero])

lemma toPunct_transfer_one :
    h.toPunct (e.transfer 1) = h.toPunct w * h.mask U :=
  h.splitP_inj U _ _
    (by rw [resP_toPunct, res_transfer, mul_one, map_mul, resP_toPunct, mask_one, mul_one])
    (by rw [resP_toPunct, res_compl_transfer, map_zero, map_mul, mask_zero, mul_zero])

lemma transfer_add_compl (d : h.CanExtend Uᶜ w) :
    e.transfer 1 + d.transfer 1 = w := by
  apply h.split_inj U
  · have van : h.res _ (h.restrict_le U) (d.transfer 1) = 0 := by
      have hv := d.res_compl_transfer 1
      rwa [compl_compl] at hv
    rw [map_add, res_transfer, van, mul_one, add_zero]
  · rw [map_add, res_compl_transfer, res_transfer, mul_one, zero_add]

end CanExtend

/-! ## Stitching across clopens in infinitesimal neighborhoods -/

/-- Vanishes over a clopen piece, in all further test rings. -/
def VanOn (U : Clopens (WeilGroup p)) (f : h.R →+* S) (a : S) : Prop :=
  ∀ {T : Type} [CommRing T] (j : S →+* T) (f' : (h.restrict U).R →+* T),
    (∀ b, f' (h.res _ (h.restrict_le U) b) = j (f b)) → j a = 0

open scoped TensorProduct

private lemma killed_aux {R : Type} [CommRing R] [Algebra R S] [Algebra R T]
    (a : S) (tr : T →ₗ[R] R)
    (ha : ∀ {U : Type} [CommRing U] (j : S →+* U) (k : T →+* U),
      (∀ b : R, k (algebraMap _ _ b) = j (algebraMap _ _ b)) → j a = 0) :
    algebraMap _ S (tr 1) * a = 0 := by
  let j : S →ₐ[R] S ⊗[R] T := Algebra.TensorProduct.includeLeft
  let k : T →ₐ[R] S ⊗[R] T := Algebra.TensorProduct.includeRight
  have eq : a ⊗ₜ[R] (1 : T) = 0 :=
    ha j.toRingHom k.toRingHom fun b => (k.commutes b).trans (j.commutes b).symm
  have e := congrArg (TensorProduct.map (LinearMap.id (R := R) (M := S)) tr) eq
  rw [map_zero, TensorProduct.map_tmul, LinearMap.id_apply] at e
  rw [← Algebra.smul_def, ← TensorProduct.rid_tmul, e, map_zero]

lemma VanOn.killed {h : EdgeProfile p} {U : Clopens (WeilGroup p)}
    {f : h.R →+* S} {a : S} (ha : h.VanOn U f a)
    {w : h.R} (e : h.CanExtend U w) : f (e.transfer 1) * a = 0 := by
  let := f.toAlgebra
  let := (h.res _ (h.restrict_le U)).toRingHom.toAlgebra
  let tr : (h.restrict U).R →ₗ[h.R] h.R :=
    ⟨⟨e.transfer, e.transfer_add⟩, e.transfer_mul⟩
  exact killed_aux a tr ha

lemma stitch (U : Clopens (WeilGroup p)) :
    ∃ d : ℕ, ∀ {S : Type} [CommRing S] (f : h.R →+* S) (a : S),
      h.VanOn U f a → h.VanOn Uᶜ f a → f h.X ^ d * a = 0 := by
  classical
  obtain ⟨d,C⟩ := h.canExtend_many {U, Uᶜ} id
  have ep : h.CanExtend U (h.X ^ d) := C U (by simp)
  have en : h.CanExtend Uᶜ (h.X ^ d) := C Uᶜ (by simp)
  refine ⟨d, ?_⟩
  intro S _ f a hp hn
  rw [← map_pow, ← ep.transfer_add_compl en, map_add, add_mul,
    hp.killed ep, hn.killed en, add_zero]

private lemma thicken_aux {R : Type} [CommRing R] (x : R) (hx : IsRegular x)
    (f : R →+* S) (hf : IsNilpotent (f x)) (d : ℕ) :
    ∃ (T : Type) (_ : CommRing T) (g : R →+* T) (j : T →+* S),
      j.comp g = f ∧ IsNilpotent (g x) ∧ ∀ a, g x ^ d * a = 0 → j a = 0 := by
  obtain ⟨n,en⟩ := hf
  let I := Ideal.span {x ^ (d+n)}
  have van (a : R) (ha : x ^ n ∣ a) : f a = 0 := by simpa [en] using map_dvd f ha
  have sub (a : R) (ha : a ∈ I) : f a = 0 := by
    apply van
    exact (pow_dvd_pow x (Nat.le_add_left ..)).trans (Ideal.mem_span_singleton.mp ha)
  refine ⟨R ⧸ I, inferInstance, Ideal.Quotient.mk I, Ideal.Quotient.lift I f sub,
    RingHom.ext fun _ => Ideal.Quotient.lift_mk I f sub, ⟨d+n,?_⟩, ?_⟩
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  intro a
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.Quotient.lift_mk, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  intro h
  have hh := Ideal.mem_span_singleton.mp h
  rw [pow_add, (hx.pow d).left.dvd_cancel_left] at hh
  exact van _ hh

/-- Thicken a nilpotent test enough that vanishing over both clopen pieces
implies vanishing back in the original test. -/
lemma stitch_thicken (U : Clopens (WeilGroup p)) (f : h.R →+* S)
    (hp : IsUnit (p : S)) (hx : IsNilpotent (f h.X)) :
    ∃ (T : Type) (_ : CommRing T) (g : h.R →+* T) (j : T →+* S),
      j.comp g = f ∧ IsUnit (p : T) ∧ IsNilpotent (g h.X) ∧
        ∀ a, h.VanOn U g a → h.VanOn Uᶜ g a → j a = 0 := by
  obtain ⟨d,hd⟩ := h.stitch U
  let u := algebraMap h.R (Localization.Away (p : h.R))
  have rx : IsRegular (u h.X) :=
    isRegular_iff_mem_nonZeroDivisors.mpr
      (IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (p : h.R)) _
        h.isRegular_X.mem_nonZeroDivisors)
  have uf : IsUnit (f (p : h.R)) := by rwa [map_natCast]
  obtain ⟨T,_,g,j,e,hx,hk⟩ := thicken_aux (u h.X) rx (IsLocalization.Away.lift _ uf)
    (by rwa [IsLocalization.Away.lift_eq]) d
  refine ⟨T,_,g.comp u,j,?_,?_,hx, fun a hp hn => hk a (hd _ _ hp hn)⟩
  · rw [← RingHom.comp_assoc, e]
    exact RingHom.ext fun _ => IsLocalization.Away.lift_eq _ uf _
  · rw [← map_natCast (g.comp u)]
    exact (IsLocalization.Away.algebraMap_isUnit _).map g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile
