module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Completion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
Degree-one approximation outside S modulo unramified classes:
finite cokernel, vanishing if divisors are principal outside S;
effacement by a field extension unramified outside S.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.muRep

open Filter

variable {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes} {n : ℕ}

lemma tuple_divisor [NeZero n] (r : Ref K)
    (x : ∀ v : FPlace K, (muRep v.Completion n).H1)
    (hx : ∀ᶠ v in cofinite, x v = 0) :
    ∃ (d : FPlace K →₀ ℤ), ∀ v, ∃ y, x v = locAbsH1 n r (.finite v) (kummer K n y) ∧
      globalOrd v y = d v := by
  have h (v : FPlace K) : ∃ y, x v = locAbsH1 n r (.finite v) (kummer K n y) ∧ (x v = 0 → y = 0) := by
    by_cases hv : x v = 0
    · exact ⟨0,by simp [hv],fun _ ↦ rfl⟩
    obtain ⟨z,hz⟩ := surjective_locAbsH1 (n := n) r (.finite v) (x v)
    obtain ⟨y,rfl⟩ := kummer_surjective K n z
    exact ⟨_,hz.symm,fun h ↦ (hv h).elim⟩
  choose y hy hy' using h
  have hd : ∀ᶠ v in cofinite, globalOrd v (y v) = 0 := by
    filter_upwards [hx] with v hv using by rw [hy' v hv,map_zero]
  exact ⟨.ofSupportFinite _ hd, fun v ↦ ⟨_,hy v,rfl⟩⟩

lemma tuple_principalOut (hn : SupportedOn S n) (h : PrincipalOut K S)
    (r : Ref K) (x : ∀ v : FPlace K, (muRep v.Completion n).H1)
    (hx : ∀ᶠ v in cofinite, x v = 0) :
    ∃ c, ∀ (v : FPlace K), v.p ∉ S →
      localInertia v.Completion ≤ (x v - locAbsH1 n r (.finite v) c).ker := by
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨d,hd⟩ := tuple_divisor r x hx
  obtain ⟨z,hz⟩ := h d
  refine ⟨kummer K n z, fun v hv ↦ ?_⟩
  obtain ⟨y,e,hy⟩ := hd v
  rw [e, ← map_sub, ← map_sub, unram_locAbsH1_iff, inertia_kummer v (mt (hn v.p) hv),
    map_sub, hy, hz v hv, sub_self]
  exact dvd_zero _

lemma finite_tuple_cokernel (hn : SupportedOn S n) (r : Ref K) :
    ∃ E : Finset (∀ v : FPlace K, (muRep v.Completion n).H1),
    (∀ y ∈ E, ∀ᶠ v in cofinite, y v = 0) ∧
    ∀ x : (∀ v : FPlace K, (muRep v.Completion n).H1), (∀ᶠ v in cofinite, x v = 0) →
      ∃ y ∈ E, ∃ c, ∀ (v : FPlace K), v.p ∉ S →
        localInertia v.Completion ≤ (x v - y v - locAbsH1 n r (.finite v) c).ker := by
  classical
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨D,hD⟩ := exists_divisor_reps K
  choose u hu using fun v : FPlace K ↦ surjective_globalOrd v 1
  refine ⟨D.image (fun e v ↦ locAbsH1 n r (.finite v) (kummer K n (e v • u v))), ?_, ?_⟩
  · intro y hy
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hy
    have he : ∀ᶠ v in cofinite, e v = 0 := e.hasFiniteSupport
    filter_upwards [he] with v hv
    rw [hv, zero_smul,map_zero,map_zero]
  · intro x hx
    obtain ⟨d,hd⟩ := tuple_divisor r x hx
    obtain ⟨e,he,z,hz⟩ := hD d
    refine ⟨_,Finset.mem_image_of_mem _ he, kummer K n z, fun v hv ↦ ?_⟩
    obtain ⟨y,e',hy⟩ := hd v
    rw [e', ← map_sub, ← map_sub, ← map_sub, ← map_sub, unram_locAbsH1_iff,
      inertia_kummer v (mt (hn v.p) hv), map_sub,map_sub,map_zsmul,hu,hz,hy]
    simp

open IntermediateField in
lemma exists_root_unram (hn : SupportedOn S n) (x : Additive Kˣ)
    (h : ∀ v : FPlace K, v.p ∉ S → (n : ℤ) ∣ globalOrd v x) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Places L) (_ : Algebra K L),
      FieldUnram K L S ∧ ∃ y : Additive Lˣ, n • y = mapAddUnits K L x := by
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap K (AlgebraicClosure K) (x.toMul : K)) (NeZero.pos n)
  have hker : GalRam.subgroup K S ≤ (kummer K n x).ker :=
    GalRam.subgroup_le (CRep.H1.isClosed_ker _) fun v hv ↦
      (inertia_kummer v (mt (hn v.p) hv) x).mpr (h v hv)
  have hL : K⟮y⟯ ≤ fixedField (GalRam.subgroup K S) :=
    adjoin_simple_le_iff.mpr ((mem_fixedField_iff _ _).mpr fun σ hσ ↦
      fix_of_mem_kummer_ker x (hker hσ) y hy)
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) y)
  let := NumberField.of_module_finite K K⟮y⟯
  refine ⟨K⟮y⟯,_,_,inferInstance,_, (fieldUnram_iff_subgroup S K⟮y⟯.val).mpr ?_, ?_⟩
  · exact fun g hg z ↦ (mem_fixedField_iff _ _).mp (hL z.prop) g hg
  · have hy0 : y ≠ 0 := by intro he; simpa [he, NeZero.ne n] using hy.symm
    let z : K⟮y⟯ := ⟨y, mem_adjoin_simple_self _ _⟩
    have hz0 : z ≠ 0 := fun h ↦ hy0 (congrArg Subtype.val h)
    refine ⟨Additive.ofMul (Units.mk0 z hz0), Additive.toMul.injective (Units.ext ?_)⟩
    rw [toMul_nsmul,toMul_ofMul,Units.val_pow_eq_pow_val]
    exact Subtype.ext hy

private lemma norm_aux {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
    (v : FPlace K) (w : FPlace L) [NormedAlgebra v.Completion w.Completion]
    (ht : v.IsCompletionTower w) (m : ℕ) (hm : m ≠ 0) (x z : Additive Kˣ)
    (hz : globalOrd v x = (m : ℤ) * globalOrd v z)
    (y : Additive Lˣ) (hy : m • y = mapAddUnits K L x) :
    ‖algebraMap K v.Completion (z.toMul : K)‖ = ‖algebraMap L w.Completion (y.toMul : L)‖ := by
  rw [← nsmul_eq_mul, ← map_nsmul, globalOrd_eq, toMul_nsmul,
    Units.val_pow_eq_pow_val, map_pow, norm_pow] at hz
  have e := congrArg (fun a : Additive Lˣ ↦ (a.toMul : L)) hy
  simp only [toMul_nsmul, Units.val_pow_eq_pow_val, mapAddUnits_val] at e
  apply (pow_left_strictMonoOn₀ hm).injOn (norm_nonneg _) (norm_nonneg _)
  beta_reduce
  rw [← hz, ← norm_pow, ← map_pow, e, ← ht.comm_fin,norm_algebraMap']

lemma principalization (hn : SupportedOn S n)
    (x : ∀ v : FPlace K, (muRep v.Completion n).H1) (hx : ∀ᶠ v in cofinite, x v = 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Places L) (_ : Algebra K L),
      FieldUnram K L S ∧ ∃ c,
        ∀ (r : Ref L) (v : FPlace K) (w : FPlace L)
          [NormedAlgebra v.Completion w.Completion] (_ : v.IsCompletionTower w)
          (i : AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion),
          w.p ∉ S → localInertia w.Completion ≤
            (alongH1 n i (x v) - locAbsH1 n r (.finite w) c).ker := by
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨d,hd⟩ := tuple_divisor (Ref.canon K) x hx
  obtain ⟨k,e,b,hb⟩ := divisor_primary n d
  obtain ⟨L,_,_,_,_,hL,y,hy⟩ := exists_root_unram (hn.pow k) b
    (fun v _ ↦ ⟨_,hb v⟩)
  refine ⟨L,_,_,_,_,hL,kummer L n y, ?_⟩
  intro r v w _ ht i hw
  obtain ⟨u,hu⟩ := surjective_globalOrd v (e v)
  obtain ⟨z,hx',hz⟩ := hd v
  have hnorm := norm_aux v w ht _ (pow_ne_zero k hn.ne_zero) b (z - n • u) (by simp [hb,hz,hu]) y hy
  have he : kummer K n (z - n • u) = kummer K n z := by rw [map_sub, kummer_nsmul, sub_zero]
  rw [hx', ← he, locAbsH1_kummer, locAbsH1_kummer, alongH1_kummer, ← map_sub]
  apply unram_kummer_unit (norm_nat_one w (mt (hn w.p) hw))
  rw [toMul_sub, Units.val_div_eq_div_val, norm_div, mapAddUnits_val, norm_algebraMap',
    mapAddUnits_val, hnorm, mapAddUnits_val, div_self (by simp)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.muRep
