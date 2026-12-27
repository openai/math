module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Rotor

/-!
Cyclotomic Euler input for patching.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Common Brand
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Universal twist on a branch. -/
def wind (τ : Branch p) : Γ →* Λ p := (Units.coeHom _).comp (gal τ)

/-- Twist with auxiliary characters indexed by m. -/
def gust (τ : Branch p) (m : Finset Primes) : Γ →* A p m :=
  (Units.coeHom _).comp (galAux τ m)

/-- Base representation twisted. -/
def lead (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) : RepMat Γ ι (Λ p) :=
  twistM (wind τ) (pushM (algebraMap ℤ_[p] (Λ p)) ρ)

/-- Twist on the auxiliary tower. -/
def crew (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) (m : Finset Primes) :
    RepMat Γ ι (A p m) :=
  twistM (gust τ m) (pushM (algebraMap ℤ_[p] (A p m)) ρ)

/-- Eligible auxiliary primes. -/
def Usable (p : Primes) (S avoid m : Finset Primes) : Prop :=
  ∀ q ∈ m, q ∉ S ∧ q ∉ avoid ∧ q ≠ p ∧ 0 < power p q

/-- Euler input. Relative cocycles compatibly on the whole auxiliary tower.

We impose norm relations for all inclusions and for the actual cocycles (not just
classes); these requirements are harmless in our applications. -/
structure Euler (S : Finset Primes) (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p)
    (z : Γ → ι → Λ p) where
  avoid : Finset Primes
  entry (m : Finset Primes) : Γ → ι → A p m
  init (g : Γ) (i : ι) : trim p ∅ (entry ∅ g i) = z g i
  rel {m : Finset Primes} :
    Usable p S avoid m → Relative (S ∪ m) (crew ρ τ m) (entry m)
  norm {m n : Finset Primes} (h : n ⊆ m) : Usable p S avoid m → ∀ g i,
    aug p h (entry m g i) =
      (∏ q ∈ m \ n, wheel ρ q (algebraMap ℤ_[p] (A p n)) (gust τ n)) * entry n g i

variable (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p)
    {S avoid m n : Finset Primes}

theorem Usable.empty : Usable p S avoid ∅ := by simp [Usable]

theorem Usable.subset (h : Usable p S avoid m) (e : n ⊆ m) :
    Usable p S avoid n :=
  fun q hq => h q (e hq)

theorem wind_apply (g : Γ) : wind τ g = (gal τ g).val := rfl

theorem gust_apply (g : Γ) : gust τ m g = (galAux τ m g).val := rfl

theorem lead_apply (g : Γ) :
    lead ρ τ g = wind τ g • (ρ g).map (algebraMap ℤ_[p] (Λ p)) := rfl

theorem crew_apply (g : Γ) :
    crew ρ τ m g = gust τ m g • (ρ g).map (algebraMap ℤ_[p] (A p m)) := rfl

theorem trim_gust (g : Γ) : trim p m (gust τ m g) = wind τ g :=
  trim_galAux ..

theorem aug_gust (h : n ⊆ m) (g : Γ) : aug p h (gust τ m g) = gust τ n g :=
  aug_galAux ..

theorem trim_crew :
    pushM (trim p m) (crew ρ τ m) = lead ρ τ := by
  ext
  simp only [pushM_apply, crew_apply, lead_apply, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, map_mul, trim_gust, trim_algebraMap]
  rfl

theorem aug_crew (h : n ⊆ m) :
    pushM (aug p h) (crew ρ τ m) = crew ρ τ n := by
  ext
  simp only [pushM_apply, crew_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    map_mul, aug_gust, aug_algebraMap]

theorem map_wheel {R A : Type} [CommRing R] [CommRing A]
    (f : R →+* A) (q : Primes) (i : ℤ_[p] →+* R) (χ : Γ →* R) :
    f (wheel ρ q i χ) = wheel ρ q (f.comp i) (pushC f χ) := by
  unfold wheel
  rw [RingHom.map_det, map_sub, map_one]
  congr 2
  ext
  exact map_mul f _ _

theorem trim_wheel (q : Primes) :
    trim p m (wheel ρ q (algebraMap ℤ_[p] (A p m)) (gust τ m)) =
      wheel ρ q (algebraMap ℤ_[p] (Λ p)) (wind τ) := by
  rw [map_wheel]
  congr 1
  · ext x : 1
    exact trim_algebraMap ..
  · ext g : 1
    exact trim_gust ..

theorem aug_wheel (h : n ⊆ m) (q : Primes) :
    aug p h (wheel ρ q (algebraMap ℤ_[p] (A p m)) (gust τ m)) =
      wheel ρ q (algebraMap ℤ_[p] (A p n)) (gust τ n) := by
  rw [map_wheel]
  congr 1
  · ext x : 1
    exact aug_algebraMap ..
  · ext g : 1
    exact aug_gust ..

theorem Euler.trim_entry {ρ : RepMat Γ ι ℤ_[p]} {τ : Branch p} {z : Γ → ι → Λ p}
    (e : Euler S ρ τ z) (h : Usable p S e.avoid m) (g : Γ) (i : ι) :
    trim p m (e.entry m g i) =
      (∏ q ∈ m, wheel ρ q (algebraMap ℤ_[p] (Λ p)) (wind τ)) * z g i := by
  rw [← trim_aug p (Finset.empty_subset m), e.norm _ h, map_mul, e.init, map_prod]
  simp only [Finset.sdiff_empty, trim_wheel]

theorem Euler.relative {ρ : RepMat Γ ι ℤ_[p]} {τ : Branch p} {z : Γ → ι → Λ p}
    (e : Euler S ρ τ z) :
    Relative S (lead ρ τ) z := by
  have hc : Continuous (trim p ∅) := by
    let f : A p ∅ →ₗ[Λ p] Λ p :=
      { (trim p ∅).toAddMonoidHom with
        map_smul' r x := by
          change trim p ∅ (_ • _) = r * trim p ∅ x
          rw [Algebra.smul_def, map_mul]
          rw [show algebraMap _ _ = scalar p ∅ from rfl, trim_scalar] }
    exact IsModuleTopology.continuous_of_linearMap f
  have H := (e.rel Usable.empty).push hc
  simpa [Function.comp_def, e.init, trim_crew] using H

theorem continuous_wind : Continuous (wind τ) :=
  Units.continuous_val.comp (continuous_gal τ)

theorem continuous_gust : Continuous (gust τ m) :=
  Units.continuous_val.comp (continuous_galAux τ m)

theorem Ready.relative_post {R : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {σ : RepMat Γ ι R}
    (h : Ready S σ) (x : ι → R) (hx : act (σ qbarConj) x = x) :
    Relative S σ (post σ x) where
  law := Law.post σ x
  continuous := (h.continuous.matrix_mulVec continuous_const).sub continuous_const
  quiet q hq g hg := by rw [post, h.quiet q hq g hg, one_act, sub_self]
  arch := by rw [post, hx, sub_self]

theorem wind_conj : wind τ qbarConj = sign τ :=
  gal_conj τ

theorem gust_conj : gust τ m qbarConj = sign τ :=
  galAux_conj τ m

theorem wind_quiet (hp : p ∈ S) : Quiet S (wind τ) 1 := by
  intro q hq g hg
  rw [wind_apply, gal_unram τ (by rintro rfl; exact hq hp) hg]
  rfl

theorem gust_quiet (hp : p ∈ S) : Quiet (S ∪ m) (gust τ m) 1 := by
  intro q hq g hg
  rw [Finset.mem_union, not_or] at hq
  rw [gust_apply, galAux_unram τ m (by rintro rfl; exact hq.1 hp) hq.2 hg]
  rfl

variable {ρ}

theorem Ready.lead (h : Ready S ρ) (hp : p ∈ S) : Ready S (lead ρ τ) :=
  (h.push PowerSeries.WithPiTopology.continuous_C).twist (continuous_wind τ) (wind_quiet τ hp)

theorem Ready.crew (h : Ready S ρ) (hp : p ∈ S) : Ready (S ∪ m) (crew ρ τ m) := by
  refine ((h.push ?_).mono Finset.subset_union_left).twist (continuous_gust τ) (gust_quiet τ hp)
  rw [IsScalarTower.algebraMap_eq ℤ_[p] (Λ p) (A p m)]
  exact (continuous_scalar p m).comp PowerSeries.WithPiTopology.continuous_C

theorem fixed_twist {A : Type} [CommRing A] (i : ℤ_[p] →+* A)
    (v : ι → ℤ_[p]) (hv : (sign τ : ℤ_[p]) • act (ρ qbarConj) v = v) :
    act ((sign τ : A) • ((ρ qbarConj).map i)) (i ∘ v) = i ∘ v := by
  let f : ℤ_[p] →ₛₗ[i] A := { i.toAddMonoidHom with map_smul' := map_mul i }
  change act _ (f ∘ v) = f ∘ v
  rw [smul_act, ← map_actₛₗ]
  refine Eq.trans ?_ (congrArg (fun w => f ∘ w) hv)
  funext j
  simp only [Pi.smul_apply, Function.comp_apply, map_smulₛₗ, map_intCast]

theorem Ready.lead_post (h : Ready S ρ) (hp : p ∈ S)
    (v : ι → ℤ_[p]) (hv : (sign τ : ℤ_[p]) • act (ρ qbarConj) v = v) :
    Relative S (Patch.lead ρ τ)
      (post (Patch.lead ρ τ) (algebraMap ℤ_[p] (Λ p) ∘ v)) := by
  apply (h.lead τ hp).relative_post
  rw [lead_apply, wind_conj]
  exact fixed_twist τ _ v hv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
