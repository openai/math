module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Sea
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Rift.Current
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Theta

/-!
# Archimedean mist readings of a Laurent germ
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge BSD.Modular.Geo Filter Topology
open scoped LaurentSeries PowerSeries

namespace BSD.P6.Spray.Drop

variable {p : Nat.Primes}

open BSD.Modular.GF UpperHalfPlane

def thru (Φ : Sea p ≃+* ℂ) : Cp p →+* ℂ :=
  (Φ : Sea p →+* ℂ).comp (algebraMap _ _)

def shot (Φ : Sea p ≃+* ℂ) : Rift p →+* ℂ⸨X⸩ :=
  (laurMap (thru Φ)).comp Rift.laur.toRingHom

lemma shot_coeff (Φ : Sea p ≃+* ℂ) (a : Rift p) (i : ℤ) :
    (shot Φ a).coeff i = thru Φ (Rift.coeff i a) := rfl

lemma shot_injective (Φ : Sea p ≃+* ℂ) : Function.Injective (shot Φ) :=
  (laurMap (thru Φ)).injective.comp Rift.laur_injective

lemma shot_C (Φ : Sea p ≃+* ℂ) (c : Cp p) :
    shot Φ (algebraMap _ _ c) = HahnSeries.C (thru Φ c) := by
  change laurMap _ (Rift.laur _) = _
  rw [AlgHom.commutes, laurMap_algebraMap, LaurentSeries.algebraMap_apply]

lemma shot_X_pow (Φ : Sea p ≃+* ℂ) (n : ℕ) :
    shot Φ (Rift.X ^ n) = HahnSeries.single (n:ℤ) 1 := by
  change laurMap (thru Φ) (Rift.laur _) = _
  rw [Rift.laur_X_pow, laurMap_single, map_one]

def Mists (Φ : Sea p ≃+* ℂ) (D : ℕ) (f : ℍ → ℂ) (a : Rift p) : Prop :=
  ∀ᶠ (z : ℍ) in atImInfty, Reads (shot Φ a) (qp D z) (f z)

namespace Mists

variable {Φ : Sea p ≃+* ℂ} {D : ℕ} {f g : ℍ → ℂ} {a b : Rift p}

lemma C (c : Cp p) : Mists Φ D (fun _ => thru Φ c) (algebraMap _ _ c) := by
  unfold Mists
  simp only [shot_C]
  exact .of_forall fun _ => Reads.C _

lemma zero : Mists Φ D (fun _ => 0) 0 := by simpa using (C (Φ:=Φ) (D:=D) 0)
lemma one : Mists Φ D (fun _ => 1) 1 := by simpa using (C (Φ:=Φ) (D:=D) 1)

lemma X : Mists Φ D (fun z => qp D z) Rift.X := by
  refine .of_forall fun z => ?_
  rw [← pow_one Rift.X, shot_X_pow]
  simpa using (Reads.single (z := qp D z) (1:ℕ) 1)

lemma congr (h : Mists Φ D f a) (e : f =ᶠ[atImInfty] g) : Mists Φ D g a := by
  filter_upwards [h,e] with z hz hz'
  rwa [← hz']

lemma cong (h : Mists Φ D f a) (e : ∀ z, f z = g z) : Mists Φ D g a :=
  h.congr (.of_forall e)

lemma neg (h : Mists Φ D f a) : Mists Φ D (fun z => -f z) (-a) := by
  filter_upwards [h] with z hz
  rw [map_neg]; exact hz.neg

lemma add (h : Mists Φ D f a) (k : Mists Φ D g b) :
    Mists Φ D (fun z => f z + g z) (a + b) := by
  filter_upwards [h,k] with z hz kz
  rw [map_add]; exact hz.add kz

lemma sub (h : Mists Φ D f a) (k : Mists Φ D g b) :
    Mists Φ D (fun z => f z - g z) (a - b) := by
  filter_upwards [h,k] with z hz kz
  rw [map_sub]; exact hz.sub kz

lemma mul (h : Mists Φ D f a) (k : Mists Φ D g b) :
    Mists Φ D (fun z => f z * g z) (a * b) := by
  filter_upwards [h,k] with z hz kz
  rw [map_mul]; exact hz.mul kz (qp_ne _)

lemma pow (h : Mists Φ D f a) (n : ℕ) :
    Mists Φ D (fun z => f z ^ n) (a ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (one (Φ:=Φ) (D:=D))
  | succ n ih => simp only [pow_succ]; exact ih.mul h

lemma sum {ι : Type*} (s : Finset ι) {f : ι → ℍ → ℂ} {a : ι → Rift p}
    (h : ∀ i ∈ s, Mists Φ D (f i) (a i)) :
    Mists Φ D (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp; exact zero
  | insert i s ni ih =>
    simp only [Finset.sum_insert ni]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma agree (h : Mists Φ D f a) (k : Mists Φ D g a) : f =ᶠ[atImInfty] g := by
  filter_upwards [h,k] with z hz kz
  exact hz.unique kz

variable [NeZero D]

lemma unique (h : Mists Φ D f a) (k : Mists Φ D f b) : a = b :=
  shot_injective Φ (Reads.unique_germ (qp_lim (NeZero.pos D)) h k)

lemma hasQ {f : Mer} (h : Mists Φ D f a) : f.HasQ D (shot Φ a) :=
  ⟨NeZero.pos _, h⟩

lemma theta {f : Mer} (h : Mists Φ D f a) :
    Mists Φ D (Mer.theta f) ((D : Cp p)⁻¹ • Rift.theta a) := by
  have : shot Φ ((D : Cp p)⁻¹ • Rift.theta a) = qtheta D (shot Φ a) := by
    ext i
    rw [coeff_qtheta, shot_coeff, shot_coeff, map_smul, Rift.coeff_theta,
      smul_eq_mul, map_mul, map_inv₀, map_natCast, map_mul, map_intCast, mul_comm, div_eq_mul_inv]
  unfold Mists
  rw [this]
  exact h.hasQ.theta.reads

lemma pull (h : Mists Φ D f a) {D' n : ℕ} (hn : 0 < n) (e : D' = n * D) :
    Mists Φ D' f (Rift.pull hn a) := by
  subst D'
  have : NeZero n := ⟨hn.ne'⟩
  have : shot Φ (Rift.pull hn a) = dilate n (shot Φ a) := by
    ext i
    by_cases hi : (n:ℤ) ∣ i
    · obtain ⟨j,rfl⟩ := hi
      rw [dilate_coeff_mul, shot_coeff, shot_coeff, Rift.coeff_pull_mul]
    · rw [dilate_coeff_vanish _ _ hi, shot_coeff, Rift.coeff_pull_zero _ _ hi, map_zero]
  filter_upwards [h] with z hz
  have q : qp (n * D) z ^ n = qp D z := by
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have : (D : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
    unfold qp Function.Periodic.qParam
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  rwa [this, reads_dilate, q]

end Mists

end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer
