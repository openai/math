module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor.Impl.VaporImpl

/-! # Leg coefficients -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor

open Common.Hodge P3 _root_.MeasureTheory MeasureTheory Disk Filter

variable {p : Nat.Primes} {a b : ℝ} {τ : ℕ}

lemma xi_pow_dvd {x : Brume p}
    (h : ∀ q i hi, eval q i hi (of p a b τ x) = 0) :
    Brume.xi p a b ^ τ ∣ x := by
  exact Impl.xi_pow_dvd h

lemma xi_Mist_pow_dvd {x : Mist p}
    (h : ∀ q i hi, eval q i hi (ofMist p a b τ x) = 0) :
    (Leg.band a b).xi p ^ τ ∣ x := by
  obtain ⟨y,hy⟩ := xi_pow_dvd (x := Brume.ofMist p x) h
  rw [SimpleFunc.dvd_iff]
  exact fun q => ⟨Brume.eval q y, by
    simpa [Brume.xi] using congrArg (Brume.eval q) hy⟩

lemma of_eq_zero (x : Brume p) :
    of p a b τ x = 0 ↔ Brume.xi p a b ^ τ ∣ x := by
  constructor
  · intro h
    exact xi_pow_dvd (fun q i hi => by rw [h, map_zero])
  · rintro ⟨y,rfl⟩
    rw [map_mul, of_xi_pow, zero_mul]

@[ext] lemma ext {x y : Vapor p a b τ}
    (h : ∀ q i hi, eval q i hi x = eval q i hi y) : x = y := by
  obtain ⟨n,z,hz⟩ := clear (x-y)
  rw [← sub_eq_zero]
  apply ((p_unit p a b τ).pow n).mul_left_cancel
  rw [hz, mul_zero, of_eq_zero]
  exact xi_pow_dvd (fun q i hi => by rw [← hz, map_mul, map_sub, h, sub_self, mul_zero])

lemma realize (a b : ℝ) (f : ℤ → SimpleFunc (Phase p) (Jet p τ)) :
    ∃ x : Vapor p a b τ, HasMist x ∧ ∀ q i hi, eval q i hi x = f i q := by
  exact Impl.realize a b f

lemma hasMist {x : Vapor p a b τ} (f : ℤ → SimpleFunc (Phase p) (Jet p τ))
    (h : ∀ q i hi, eval q i hi x = f i q) :
    HasMist x := by
  obtain ⟨y,hy,hy'⟩ := realize a b f
  have : x = y := ext fun q i hi => (h q i hi).trans (hy' q i hi).symm
  exact this.symm ▸ hy

lemma realizeG (a b : ℝ) (f : GJet p τ) :
    ∃ x : Vapor p a b τ, ∀ q i hi, eval q i hi x = f q.rep.g := by
  exact Impl.realizeG a b f

def viaG (a b : ℝ) (f : GJet p τ) : Vapor p a b τ := (realizeG a b f).choose

lemma eval_viaG (f : GJet p τ) (q i hi) : eval q i hi (viaG a b f) = f q.rep.g :=
  (realizeG a b f).choose_spec q i hi

def ofG (p : Nat.Primes) (a b : ℝ) (τ : ℕ) :
    GJet p τ →ₐ[ℚ_[p]] Vapor p a b τ where
  toFun f := viaG a b f
  map_zero' := ext fun q i hi => by simp [eval_viaG]
  map_one' := ext fun q i hi => by simp [eval_viaG]
  map_add' _ _ := ext fun q i hi => by simp [eval_viaG]
  map_mul' _ _ := ext fun q i hi => by simp [eval_viaG]
  commutes' _ := ext fun q i hi => by simp [eval_viaG]; rw [Algebra.smul_def, mul_one]

@[simp] lemma eval_ofG (f : GJet p τ) (q i hi) :
    eval q i hi (ofG p a b τ f) = f q.rep.g :=
  eval_viaG ..

lemma assoc_t (p : Nat.Primes) (a b : ℝ) (τ : ℕ) :
    Associated (of p a b τ (Brume.xi p a b))
      (ofG p a b τ (.const _ (algebraMap _ _ (BDRPlus.t p)))) := by
  have hex (i : ℤ) (jk : ℤ × ℤ) :
      ∃ u : (Jet p τ)ˣ, i ∈ Finset.Ico jk.1 jk.2 →
        legJ p τ i (AInf.xiProd p jk.1 jk.2) * u = algebraMap _ _ (BDRPlus.t p) := by
    by_cases h : i ∈ Finset.Ico jk.1 jk.2
    · obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp h
      obtain ⟨u,hu⟩ := (legPlus_xiProd_assoc p h₁ h₂).map (algebraMap _ (Jet p τ))
      exact ⟨u,fun _ => hu⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose f hf using hex
  let jk := (freq p a).pair (freq p b)
  obtain ⟨u,_,hu⟩ := realize a b fun i => jk.map fun z => (f i z).val
  obtain ⟨v,_,hv⟩ := realize a b fun i => jk.map fun z => ((f i z)⁻¹).val
  have eq : u * v = 1 := ext fun q i hi => by simp [hu, hv]
  refine ⟨⟨u,v,eq,(mul_comm v u).trans eq⟩, ?_⟩
  change _ * u = _
  exact ext fun q i hi => by
    rw [map_mul, hu, eval_of, Brume.eval_xi, eval_ofG]
    exact hf i (jk q) hi

section Shorten

variable {a' b' : ℝ} {τ' : ℕ} (h : Set.Ico a' b' ⊆ Set.Ico a b) (hτ : τ' ≤ τ)

include h in
lemma freqs_subset (q : Phase p) : freqs p a' b' q ⊆ freqs p a b q :=
  fun _ hi => (mem_freqs q).mpr (h ((mem_freqs q).mp hi))

include h hτ in
lemma of_xi_pow_of_le (p : Nat.Primes) :
    of p a' b' τ' (Brume.xi p a b ^ τ) = 0 :=
  ext fun q i hi => by
    rw [map_zero, eval_of, map_pow, Brume.eval_xi, map_pow]
    exact pow_eq_zero_of_le hτ (by
      rw [← map_pow]
      exact legJ_xiProd_pow p τ' (freqs_subset h q hi))

def shorten (h : Set.Ico a' b' ⊆ Set.Ico a b) (hτ : τ' ≤ τ) :
    Vapor p a b τ →ₐ[ℚ_[p]] Vapor p a' b' τ' :=
  lift (of p a' b' τ') (of_xi_pow_of_le h hτ p)

@[simp] lemma shorten_of (x : Brume p) :
    shorten h hτ (of p a b τ x) = of p a' b' τ' x :=
  lift_of ..

@[simp] lemma shorten_ofMist (x : Mist p) :
    shorten h hτ (ofMist p a b τ x) = ofMist p a' b' τ' x :=
  shorten_of ..

lemma eval_shorten (x : Vapor p a b τ) (q i hi) :
    eval q i hi (shorten h hτ x) =
      Jet.trunc hτ (eval q i (freqs_subset h q hi) x) := by
  have eq : ((eval q i hi).comp (shorten h hτ)) =
      ((Jet.trunc hτ).restrictScalars ℚ_[p]).comp (eval q i (freqs_subset h q hi)) :=
    hom_ext fun y => by simp [legJ_apply]
  exact DFunLike.congr_fun eq x

@[simp] lemma shorten_ofG (x : GJet p τ) :
    shorten h hτ (ofG p a b τ x) = ofG p a' b' τ' (GJet.trunc hτ x) :=
  ext fun q i hi => by simp [eval_shorten, GJet.trunc_apply]

end Shorten


lemma small_realizeG (p : Nat.Primes) (a b : ℝ) (τ : ℕ) :
    ∀ᶠ x in nhds (0 : GJet p τ), ∃ y : Brume p, ∀ q i hi,
      eval q i hi (of p a b τ y) = x q.rep.g := by
  exact Impl.small_realizeG p a b τ

lemma ofG_small (p : Nat.Primes) (a b : ℝ) (τ : ℕ) :
    ∀ᶠ x in nhds (0 : GJet p τ), ∃ y, ofG p a b τ x = of p a b τ y := by
  filter_upwards [small_realizeG p a b τ] with x ⟨y,hy⟩
  exact ⟨y,ext fun q i hi => by rw [eval_ofG, hy]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor
