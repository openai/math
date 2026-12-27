module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Ferry

/-!
# Patched Euler family
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD Common

namespace BSD.P6.Patch

open Nat (Primes)
open Topology Filter Brand
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

variable {p : Primes} {S : Finset Primes} {m n : Finset Tape} {q r : Tape}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {ρ : RepMat Γ ι ℤ_[p]} {τ : Branch p}

theorem Mobile.usable (hm : Mobile p m) (S avoid : Finset Primes) :
    ∀ᶠ i in haze, Usable p S avoid (slice m i) := by
  have : ∀ᶠ i in haze, ∀ q ∈ m,
      q i ∉ S ∧ q i ∉ avoid ∧ q i ≠ p ∧ 0 < power p (q i) := by
    rw [eventually_all_finset]
    intro q hq
    have h := (hm.ret hq).moving
    exact (h.eventually S.eventually_cofinite_notMem).and
      ((h.eventually avoid.eventually_cofinite_notMem).and ((h.apart p).and ((hm.ret hq).power 1)))
  filter_upwards [this] with i hi q hq
  obtain ⟨s,hs,rfl⟩ := mem_slice.mp hq
  exact hi s hs

namespace Mobile
variable [Tight (Board p m)] (hm : Mobile p m)

theorem ferry_mul (a b : Convoy p m) :
    hm.ferry (fun i => a i * b i) = hm.ferry a * hm.ferry b :=
  map_mul hm.ferry a b

theorem ferry_add (a b : Convoy p m) :
    hm.ferry (fun i => a i + b i) = hm.ferry a + hm.ferry b :=
  map_add hm.ferry a b

theorem ferry_sub (a b : Convoy p m) :
    hm.ferry (fun i => a i - b i) = hm.ferry a - hm.ferry b :=
  map_sub hm.ferry a b

theorem ferry_sum {α : Type} (s : Finset α) (a : ∀ i, α → A p (slice m i)) :
    hm.ferry (fun i => ∑ j ∈ s, a i j) = ∑ j ∈ s, hm.ferry (fun i => a i j) := by
  rw [← map_sum]
  congr 1
  funext i
  simp

theorem ferry_prod {α : Type} (s : Finset α) (a : ∀ i, α → A p (slice m i)) :
    hm.ferry (fun i => ∏ j ∈ s, a i j) = ∏ j ∈ s, hm.ferry (fun i => a i j) := by
  rw [← map_prod]
  congr 1
  funext i
  simp

theorem ferry_det (M : ∀ i, Matrix ι ι (A p (slice m i))) :
    hm.ferry (fun i => (M i).det) =
      (Matrix.of fun j k => hm.ferry (fun i => M i j k)).det := by
  let D : Matrix ι ι (Convoy p m) := Matrix.of fun j k i => M i j k
  have e (i) : D.det i = (M i).det := (Pi.evalRingHom _ i).map_det D
  exact (congrArg hm.ferry (funext e).symm).trans (hm.ferry.map_det D)

theorem ferry_crew (h : Continuous ρ) (τ : Branch p) (g : G) (j k : ι) :
    hm.ferry (fun i => crew ρ τ (slice m i) (g i) j k) = sail ρ τ m g j k := by
  simp only [crew_apply,sail_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]
  rw [hm.ferry_mul,hm.ferry_gust]
  congr 1
  exact hm.ferry_zp ((h.matrix_elem j k).continuousAt.tendsto.comp (tendsto_blur g))

theorem ferry_wheel (h : Continuous ρ) (τ : Branch p) (q : Tape) :
    hm.ferry (fun i => wheel ρ (q i) (algebraMap _ _) (gust τ (slice m i))) =
      cost ρ τ m q := by
  have hc : Continuous (arithDual ρ) :=
    (κ_continuous p).smul (h.comp continuous_inv).matrix_transpose
  unfold wheel
  rw [ferry_det,cost_eq]
  congr 1
  ext j k : 1
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    pushM_apply, ferry_sub, ferry_mul, ← frob_apply, ferry_gust]
  congr 1
  · simp only [Matrix.one_apply]
    split
    · exact map_one _
    · exact map_zero _
  · congr 1
    exact hm.ferry_zp ((hc.matrix_elem j k).continuousAt.tendsto.comp
      (tendsto_blur (frob q)).inv)

end Mobile

namespace Euler

variable {z : Γ → ι → Λ p} (e : Euler S ρ τ z)

def seed (m : Finset Tape) (g : G) (j : ι) : Board p m :=
  across p m (fun i => e.entry (slice m i) (g i) j)

variable [Tight (Board p m)]

theorem seed_eq (hm : Mobile p m) (g j) :
    e.seed m g j = hm.ferry (fun i => e.entry (slice m i) (g i) j) := rfl

theorem seed_primal (hm : Mobile p m) (h : Continuous ρ) :
    Primal (arena S m) (sail ρ τ m) (e.seed m) where
  law g g' := by
    funext j
    let rhs : Convoy p m := fun i => e.entry (slice m i) (g i) j +
      act (crew ρ τ (slice m i) (g i)) (e.entry (slice m i) (g' i)) j
    rw [seed_eq e hm]
    refine Eq.trans (hm.ferry_congr (b := rhs) ?_) ?_
    · filter_upwards [hm.usable S e.avoid] with i hi
      exact congrFun ((e.rel hi).law _ _) j
    · simp only [rhs,act_apply,bill,smul_eq_mul,Pi.add_apply,hm.ferry_add,hm.ferry_sum,
        hm.ferry_mul,hm.ferry_crew h,seed_eq e hm]
  thin j := by
    have := Module.Finite.self (Board p m)
    apply Thin.of_tendsto (w := fun i g => Ferry.raise p m i (e.entry (slice m i) g j))
    · filter_upwards [hm.usable S e.avoid] with i hi
      exact (Ferry.continuous_raise ..).comp ((continuous_apply j).comp (e.rel hi).continuous)
    · intro g
      exact tendsto_across _
  quiet q hq g hg := by
    funext j
    rw [seed_eq e hm,Pi.zero_apply,← map_zero hm.ferry]
    apply hm.ferry_congr
    filter_upwards [hq,hg,hm.usable S e.avoid] with i hqi hgi hi
    rw [slice_arena] at hqi
    exact congrFun ((e.rel hi).quiet _ hqi _ hgi) j
  arch := by
    funext j
    rw [seed_eq e hm,Pi.zero_apply,← map_zero hm.ferry]
    apply hm.ferry_congr
    filter_upwards [hm.usable S e.avoid] with i hi
    exact congrFun (e.rel hi).arch j

theorem seed_init [Tight (Board p ∅)] (g j) :
    trimTo p ∅ (e.seed ∅ g j) = z (blur g) j := by
  apply tendsto_nhds_unique (trim_across _)
  rw [show slice (∅ : Finset Tape) = fun _ => ∅ from by funext; simp [slice]]
  simp only [e.init]
  exact (((continuous_apply j).comp e.relative.continuous).continuousAt.tendsto).comp
    (tendsto_blur g)

theorem dropTo_seed [Tight (Board p n)] (hm : Mobile p m) (h : Continuous ρ)
    (w : n ⊆ m) (g j) :
    dropTo p w (e.seed m g j) =
      (∏ q ∈ m \ n, cost ρ τ n q) * e.seed n g j := by
  have hn := hm.subset w
  let rhs : Convoy p n := fun i =>
    (∏ q ∈ m \ n, wheel ρ (q i) (algebraMap _ _) (gust τ (slice n i))) *
      e.entry (slice n i) (g i) j
  rw [seed_eq e hm, hm.dropTo_ferry]
  refine Eq.trans (hn.ferry_congr (b := rhs) ?_) ?_
  · filter_upwards [hm.usable S e.avoid,hm.inj] with i hu hi
    have s : slice m i \ slice n i = (m \ n).image (· i) :=
      (Finset.image_sdiff_of_injOn hi w).symm
    rw [e.norm _ hu,s,Finset.prod_image (hi.mono Finset.sdiff_subset)]
  · simp only [rhs,hn.ferry_mul,hn.ferry_prod,hn.ferry_wheel h,seed_eq e hn]

end Euler

end BSD.P6.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
