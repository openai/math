module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Ground
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt.AdicLocal

/-!
# An unramified DVR inside the ground valuation ring
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common

/-- Temporary data type for naming an abstract field. -/
structure UnramPackage (q : Nat.Primes) where
  K : Type
  [field : NontriviallyNormedField K]
  [complete : CompleteSpace K]
  [alg : NormedAlgebra K (Cp q)]
  [gal : MulSemiringAction (Gq q) K]
  discrete (x : K) : ‖x‖ < 1 → ‖x‖ ≤ (q.val : ℝ)⁻¹
  section_lift (a : kq q) : ∃ x : K, algebraMap _ (Cp q) x = teich a
  gq_map (σ : Gq q) (x : K) : algebraMap _ (Cp q) (σ • x) = σ • algebraMap _ _ x
  inertia (σ : Gq q) : σ ∈ Iq q → ∀ x : K, σ • x = x

namespace MakeUnram

variable (q : Nat.Primes)

private def gens : Set (Cp q) := Set.range teich
private def ring0 : Subring (Cp q) := Subring.closure (gens q)

private lemma ring0_le : ring0 q ≤ (localSubring (Cp q)).toSubring :=
  Subring.closure_le.mpr (by rintro _ ⟨a, rfl⟩; exact (teich_red a).le)

private lemma gens_smuls (σ : Gq q) : Set.MapsTo (σ • ·) (gens q) (gens q) := by
  rintro _ ⟨a,rfl⟩
  exact ⟨_, teich_gq σ a⟩

private def auto0 (σ : Gq q) : ring0 q →+* ring0 q :=
  let f := MulSemiringAction.toRingHom _ (Cp q) σ
  (f.comp (ring0 q).subtype).codRestrict _ fun x =>
    show (x : Cp q) ∈ (ring0 q).comap f from
      (show ring0 q ≤ (ring0 q).comap f from Subring.closure_le.mpr
        (fun _ h => Subring.subset_closure (gens_smuls _ σ h))) x.property

private lemma ext0 {R} [CommRing R] (f g : ring0 q →+* R)
    (h : ∀ a : kq q, ∀ hm, f ⟨teich a,hm⟩ = g ⟨teich a,hm⟩) (x : ring0 q) :
    f x = g x := by
  let S := f.eqLocus g
  have hy : ring0 q ≤ S.map (ring0 q).subtype := Subring.closure_le.mpr (by
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨_,Subring.subset_closure ⟨a,rfl⟩⟩, h a _, rfl⟩)
  obtain ⟨y, ey, hxy⟩ := hy x.property
  exact Subtype.ext hxy ▸ ey

/-- Frobenius modulo q in our multiplication-generated subring. -/
private lemma frob0 (x : ring0 q) : (q.val : ring0 q) ∣ auto0 q (Fq q) x - x^q.val := by
  let I : Ideal (ring0 q) := Ideal.span {(q.val : ring0 q)}
  let m := Ideal.Quotient.mk I
  suffices e : m (auto0 q (Fq q) x) = m (x^q.val) from
    Ideal.mem_span_singleton.mp (show _ ∈ I from Ideal.Quotient.eq.mp e)
  cases subsingleton_or_nontrivial (ring0 q ⧸ I)
  · exact Subsingleton.elim _ _
  have : CharP (ring0 q ⧸ I) q := (CharP.charP_iff_prime_eq_zero q.2).mpr (by
    rw [← map_natCast m]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
  rw [map_pow]
  refine ext0 q (m.comp (auto0 q (Fq q))) ((frobenius _ q).comp m) ?_ x
  intro a hm
  rw [RingHom.comp_apply, RingHom.comp_apply, frobenius_def, ← map_pow]
  apply congrArg m
  apply Subtype.ext
  change Fq q • teich a = teich a ^ q.val
  rw [← teich_gq, kq.smul_Fq, map_pow]

private lemma qpos : 0 < ‖(q.val : Cp q)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr q.2.ne_zero)

private lemma step {x} (hx : x ∈ ring0 q) (hx' : ‖x‖ < 1) :
    ∃ y ∈ ring0 q, ‖x‖ = ‖(q.val : Cp q)‖ * ‖y‖ := by
  by_cases h : x = 0
  · exact ⟨_, (ring0 q).zero_mem, by simp [h]⟩
  obtain ⟨y,hy⟩ := frob0 q ⟨x,hx⟩
  have e : Fq q • x - x^q.val = q.val * (y : Cp q) := congrArg Subtype.val hy
  refine ⟨_, y.property, ?_⟩
  rw [← norm_mul, ← e, sub_eq_add_neg]
  have lt : ‖-(x^q.val)‖ < ‖Fq q • x‖ := by
    rw [norm_neg, norm_pow, norm_gq]
    exact (pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr h) hx' q.2.one_lt).trans_eq (pow_one _)
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne', max_eq_left lt.le, norm_gq]

private lemma gap0 (x y : Cp q) (hx : x ∈ ring0 q) (hy : y ∈ ring0 q) (hlt : ‖x‖ < ‖y‖) :
    ‖x‖ ≤ ‖(q.val : Cp q)‖ * ‖y‖ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ((norm_nonneg x).trans_lt hlt) (norm_char_lt q)
  induction n generalizing x y with
  | zero => rw [pow_zero] at hn; exact (hn.not_ge (ring0_le _ hy)).elim
  | succ n ih =>
    have hy1 : ‖y‖ ≤ 1 := ring0_le _ hy
    obtain ⟨a, ha, ea⟩ := step q hx (hlt.trans_le hy1)
    rw [ea, mul_le_mul_iff_right₀ (qpos q)]
    rcases hy1.eq_or_lt with h | h
    · exact (show ‖a‖ ≤ 1 from ring0_le _ ha).trans_eq h.symm
    obtain ⟨b, hb, eb⟩ := step q hy h
    rw [eb]
    apply ih a b ha hb
    · rwa [ea, eb, mul_lt_mul_iff_right₀ (qpos q)] at hlt
    rwa [eb, pow_succ', mul_lt_mul_iff_right₀ (qpos q)] at hn

private def full : Subfield (Cp q) := (Subfield.closure (gens q)).topologicalClosure

private lemma gap {x} (hx : x ∈ full q) (hlt : ‖x‖ < 1) :
    ‖x‖ ≤ ‖(q.val : Cp q)‖ := by
  have hx' : x ∈ {z : Cp q | 1 ≤ ‖z‖} ∪ {z | ‖z‖ ≤ ‖(q.val : Cp q)‖} := by
    refine closure_minimal (s := (Subfield.closure (gens q) : Set (Cp q))) ?_
      ((isClosed_le continuous_const continuous_norm).union
        (isClosed_le continuous_norm continuous_const)) hx
    intro z hz
    change 1 ≤ ‖z‖ ∨ _
    apply or_iff_not_imp_left.mpr
    intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hz
    change ‖a/b‖ ≤ _
    by_cases e : b = 0
    · rw [e, div_zero, norm_zero]; exact (qpos q).le
    have hp := norm_pos_iff.mpr e
    rw [norm_div, not_le, div_lt_one hp] at h
    rw [norm_div, div_le_iff₀ hp]
    exact gap0 q a b ha hb h
  exact hx'.resolve_left hlt.not_ge

private lemma stab (σ : Gq q) : Set.MapsTo (σ • ·) (full q : Set (Cp q)) (full q) := by
  let S := Subfield.closure (gens q)
  refine Set.MapsTo.closure (s := (S : Set (Cp q))) (t := (S : Set (Cp q))) ?_ (continuous_const_smul _)
  exact (show S ≤ S.comap (MulSemiringAction.toRingHom _ _ σ) from
    Subfield.closure_le.mpr (fun _ h => Subfield.subset_closure (gens_smuls _ σ h)))

private lemma inert (σ : Gq q) (h : σ ∈ Iq q) : Set.EqOn (σ • ·) id (full q : Set (Cp q)) := by
  refine Set.EqOn.closure (s := (Subfield.closure (gens q) : Set (Cp q))) ?_
    (continuous_const_smul _) continuous_id'
  intro x hx
  change σ • x = x
  induction hx using Subfield.closure_induction with
  | mem _ hx =>
    obtain ⟨a,rfl⟩ := hx
    rw [← teich_gq, kq.smul_Iq h]
  | one => rw [smul_one]
  | add _ _ _ _ h₁ h₂ => rw [smul_add, h₁, h₂]
  | mul _ _ _ _ h₁ h₂ => rw [smul_mul', h₁, h₂]
  | neg _ _ e => rw [smul_neg, e]
  | inv _ _ e => rw [smul_inv'', e]

private instance : NontriviallyNormedField (full q) where
  non_trivial := by
    refine ⟨(q.val : full q)⁻¹, ?_⟩
    rw [norm_inv]
    exact (one_lt_inv₀ (qpos q)).mpr (norm_char_lt q)

private instance : NormedAlgebra (full q) (Cp q) where
  norm_smul_le x y := (norm_mul (x : Cp q) y).le

private instance : MulSemiringAction (Gq q) (full q) where
  smul σ x := ⟨σ • (x : Cp q), stab q σ x.property⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  smul_one _ := Subtype.ext (smul_one _)
  smul_mul _ _ _ := Subtype.ext (smul_mul' _ _ _)

/-- Seal the witness here. -/
opaque witness : UnramPackage q := {
  K := full q
  complete := (Subfield.isClosed_topologicalClosure _).completeSpace_coe
  discrete x h := (gap q x.property h).trans_eq (norm_char q)
  section_lift a := ⟨⟨_, Subfield.le_topologicalClosure _ (Subfield.subset_closure ⟨a,rfl⟩)⟩, rfl⟩
  gq_map _ _ := rfl
  inertia σ h x := Subtype.ext (inert q σ h x.property)
}

end MakeUnram


/-- A discretely valued absolutely unramified complete subfield with full residue. -/
def UK (q : Nat.Primes) : Type := (MakeUnram.witness q).K

namespace UK
variable (q : Nat.Primes)

instance : NontriviallyNormedField (UK q) := (MakeUnram.witness q).field
instance : NormedAlgebra (UK q) (Cp q) := (MakeUnram.witness q).alg
instance : MulSemiringAction (Gq q) (UK q) := (MakeUnram.witness q).gal
instance : CompleteSpace (UK q) := (MakeUnram.witness q).complete
instance : CharZero (UK q) := CharZero.of_module (Cp q)
instance : IsUltrametricDist (UK q) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  simpa only [← map_add, norm_algebraMap'] using IsUltrametricDist.norm_add_le_max
    (algebraMap _ (Cp q) x) (algebraMap _ (Cp q) y)

variable {q}

lemma discrete (x : UK q) (h : ‖x‖ < 1) : ‖x‖ ≤ (q.val : ℝ)⁻¹ :=
  (MakeUnram.witness q).discrete x h

lemma algebraMap_gq (σ : Gq q) (x : UK q) :
    algebraMap _ (Cp q) (σ • x) = σ • algebraMap _ _ x :=
  (MakeUnram.witness q).gq_map σ x

lemma norm_gq (σ : Gq q) (x : UK q) : ‖σ • x‖ = ‖x‖ := by
  rw [← norm_algebraMap' (Cp q), algebraMap_gq, Geo.norm_gq, norm_algebraMap']

lemma inertia {σ : Gq q} (h : σ ∈ Iq q) (x : UK q) : σ • x = x :=
  (MakeUnram.witness q).inertia σ h x

end UK

/-- The unramified integer ring. -/
abbrev UO (q : Nat.Primes) := LocalInt (UK q)

open IsLocalRing

lemma dvr_of_local {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsHausdorff (maximalIdeal R) R]
    (π : R) (hπ : π ≠ 0) (h : maximalIdeal R = Ideal.span {π}) :
    IsDiscreteValuationRing R := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨π, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal π hπ h, ?_⟩
  intro x hx
  by_contra! g
  apply hx
  apply IsHausdorff.haus' (I := maximalIdeal R)
  intro n
  rw [SModEq.zero, h, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    have : y ∈ maximalIdeal R := by rintro ⟨u, rfl⟩; exact g n ⟨u,hy.symm⟩
    rw [h, Ideal.mem_span_singleton] at this
    rw [hy, pow_succ]
    exact mul_dvd_mul_left _ this

variable (q : Nat.Primes)

instance : Algebra (UO q) (ballCp q) := LocalInt.alg _ _
instance : IsScalarTower (UO q) (ballCp q) (Cp q) := LocalInt.scalarTower _ _

lemma UO.toCp_norm (x : UO q) : ‖algebraMap _ (Cp q) x‖ = ‖x‖ :=
  norm_algebraMap' (Cp q) (x : UK q)
lemma UO.injective : Function.Injective (algebraMap (UO q) (Cp q)) :=
  (AddMonoidHomClass.isometry_of_norm _ (UO.toCp_norm q)).injective

lemma UO.norm_prime_lt : ‖(q.val : UO q)‖ < 1 := by
  rw [← UO.toCp_norm, map_natCast]
  exact norm_char_lt q

lemma UO.maximal : maximalIdeal (UO q) = Ideal.span {(q.val : UO q)} := by
  ext x
  rw [Ideal.mem_span_singleton, LocalInt.dvd_iff, LocalInt.mem_maximalIdeal_iff]
  refine ⟨fun h => ?_, fun h => h.trans_lt (UO.norm_prime_lt _)⟩
  rw [← UO.toCp_norm q q.val, map_natCast, norm_char]
  exact UK.discrete (x : UK q) h

instance : IsAdicComplete (maximalIdeal (UO q)) (UO q) := by
  rw [UO.maximal]
  exact LocalInt.isAdicComplete _ (UO.norm_prime_lt q)

instance : IsDiscreteValuationRing (UO q) :=
  dvr_of_local _ (Nat.cast_ne_zero.mpr q.2.ne_zero) (UO.maximal q)

lemma UO.irreducible : Irreducible (q.val : UO q) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (UO.maximal q)

variable {q}

/-- Reduction from the unramified integers. -/
def unred : UO q →+* kq q :=
  (redHom _).comp (algebraMap _ (ballCp q))

lemma unred_eval (x : UO q) : Red (algebraMap _ (Cp q) x) (unred x) :=
  red_int (algebraMap _ (ballCp q) x)

lemma unred_max {x : UO q} : unred x = 0 ↔ x ∈ maximalIdeal (UO q) := by
  rw [unred, RingHom.comp_apply, redHom_zero, LocalInt.mem_maximalIdeal_iff]
  change ‖algebraMap _ (Cp q) x‖ < 1 ↔ _
  rw [UO.toCp_norm]

lemma unred_zero {x : UO q} : unred x = 0 ↔ (q.val : UO q) ∣ x := by
  rw [unred_max, UO.maximal, Ideal.mem_span_singleton]

lemma unred_ne {x : UO q} : unred x ≠ 0 ↔ IsUnit x := by
  rw [Ne, unred_max, notMem_maximalIdeal]

private lemma unteich_exists (a : kq q) :
    ∃ x : UO q, algebraMap _ (Cp q) x = teich a := by
  obtain ⟨x,hx⟩ : ∃ x : UK q, algebraMap _ (Cp q) x = teich a :=
    (MakeUnram.witness q).section_lift a
  have : ‖x‖ ≤ 1 := by rw [← norm_algebraMap' (Cp q), hx]; exact (teich_red a).le
  exact ⟨⟨x,this⟩,hx⟩

/-- Teichmüller representatives in the unramified DVR. -/
@[no_expose]
def unteich : kq q →*₀ UO q where
  toFun a := (unteich_exists a).choose
  map_zero' := UO.injective q (by rw [(unteich_exists _).choose_spec, map_zero, map_zero])
  map_one' := UO.injective q (by rw [(unteich_exists _).choose_spec, map_one, map_one])
  map_mul' a b := by
    apply UO.injective q
    rw [(unteich_exists (a*b)).choose_spec, map_mul (algebraMap _ (Cp q)),
      (unteich_exists a).choose_spec, (unteich_exists b).choose_spec, map_mul]

lemma unteich_map (a : kq q) :
    algebraMap _ (Cp q) (unteich a) = teich a := (unteich_exists _).choose_spec

@[simp] lemma unred_unteich (a : kq q) : unred (unteich a) = a :=
  (unred_eval _).unique (teich_red _) (unteich_map a)

lemma unred_surjective (q : Nat.Primes) : Function.Surjective (unred (q := q)) :=
  fun a => ⟨_, unred_unteich a⟩

instance : MulSemiringAction (Gq q) (UO q) where
  smul σ x := ⟨σ • (x : UK q), (UK.norm_gq _ _).trans_le x.property⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  smul_one _ := Subtype.ext (smul_one _)
  smul_mul _ _ _ := Subtype.ext (smul_mul' _ _ _)

lemma UO.algebraMap_gq (σ : Gq q) (x : UO q) :
    algebraMap _ (Cp q) (σ • x) = σ • algebraMap _ _ x :=
  UK.algebraMap_gq σ x

lemma UO.inertia {σ : Gq q} (h : σ ∈ Iq q) (x : UO q) : σ • x = x :=
  Subtype.ext (UK.inertia h x)

lemma unred_gq (σ : Gq q) (x : UO q) : unred (σ • x) = σ • unred x :=
  (unred_eval _).unique ((unred_eval x).gq σ) (UO.algebraMap_gq σ x)

lemma unteich_gq (σ : Gq q) (a : kq q) : unteich (σ • a) = σ • unteich a := by
  apply UO.injective q
  rw [UO.algebraMap_gq, unteich_map, unteich_map, teich_gq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
