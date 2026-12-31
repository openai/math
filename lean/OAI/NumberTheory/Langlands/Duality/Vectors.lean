module

public import Mathlib.Topology.Instances.ZMod
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Standard-coordinate lattices

Used for the passage from finite to rational Tate duality formulas in Paper 9.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open Function Filter Topology

variable (p : ℕ) [Fact p.Prime] (I : Type)

abbrev Vec := I → ℤ_[p]
abbrev Red (n : ℕ) := I → ZMod (p ^ n)
abbrev RatVec := I → ℚ_[p]

def reduce (n : ℕ) : Vec p I →+ Red p I n where
  toFun x i := PadicInt.toZModPow n (x i)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def includeVec : Vec p I →+ RatVec p I where
  toFun x i := x i
  map_zero' := rfl
  map_add' _ _ := rfl

variable {p I} {n : ℕ}

theorem includeVec_injective : Injective (includeVec p I) :=
  fun _ _ h => funext fun _ => Subtype.ext (congrFun h _)

theorem reduce_surjective : Surjective (reduce p I n) := by
  intro x
  choose y hy using fun i => ZMod.ringHom_surjective (PadicInt.toZModPow n) (x i)
  exact ⟨y, funext hy⟩


theorem reduce_p_pow (n : ℕ) (x : Vec p I) :
    reduce p I n (p ^ n • x) = 0 := by
  rw [map_nsmul]
  ext i
  simp [nsmul_eq_mul]

theorem reduce_zero (n : ℕ) (x : Vec p I) :
    reduce p I n x = 0 ↔ ∃ y, p ^ n • y = x := by
  constructor
  · intro h
    have hd (i : I) : (p : ℤ_[p]) ^ n ∣ x i := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
      exact congrFun h i
    choose y hy using fun i => dvd_def.mp (hd i)
    exact ⟨y, funext fun i => by simp [hy]⟩
  · rintro ⟨_, rfl⟩
    apply reduce_p_pow

theorem reduce_of_le {m : ℕ} (h : m ≤ n) {x : Vec p I}
    (hx : reduce p I n x = 0) : reduce p I m x = 0 := by
  obtain ⟨y,rfl⟩ := (reduce_zero ..).mp hx
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_smul, reduce_p_pow]

theorem ext_reduce {x y : Vec p I}
    (h : ∀ n, reduce p I n x = reduce p I n y) : x = y :=
  funext fun _ => PadicInt.ext_of_toZModPow.mp (fun n => congrFun (h n) _)


theorem continuous_reduce : Continuous (reduce p I n) := by
  suffices c : Continuous (PadicInt.toZModPow (p := p) n) from
    continuous_pi fun _ => c.comp (continuous_apply _)
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_const_nhds.congr'
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine mem_of_superset (Metric.closedBall_mem_nhds x (zpow_pos hp (-(n : ℤ)))) ?_
  intro y hy
  simp only [Set.mem_ofPred]
  symm
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]
  simpa [Metric.mem_closedBall, dist_eq_norm_sub] using hy

theorem continuous_of_reduce {Y : Type} [TopologicalSpace Y]
    {f : Y → Vec p I} (h : ∀ n, Continuous (reduce p I n ∘ f)) : Continuous f := by
  have cb : IsClosedEmbedding (fun x : Vec p I => fun n => reduce p I n x) :=
    (continuous_pi fun _ => continuous_reduce).isClosedEmbedding (fun _ _ e =>
      ext_reduce (congrFun e))
  exact cb.isInducing.continuous_iff.mpr (continuous_pi h)


theorem pow_red (y : Red p I n) : p ^ n • y = 0 := by
  obtain ⟨x, rfl⟩ := reduce_surjective y
  rw [← map_nsmul, reduce_p_pow]

/-- Descend an additive map to the level-n quotient. -/
def descend (n : ℕ) {A : Type} [AddGroup A]
    (f : Vec p I →+ A) (h : ∀ x, p ^ n • f x = 0) :
    Red p I n →+ A :=
  (reduce p I n).liftOfSurjective reduce_surjective ⟨f, fun x hx => by
    obtain ⟨y,rfl⟩ := (reduce_zero ..).mp hx
    exact (map_nsmul f _ _).trans (h y)⟩

theorem descend_reduce {A : Type} [AddGroup A]
    (f : Vec p I →+ A) (h : ∀ x, p ^ n • f x = 0)
    (x) : descend n f h (reduce p I n x) = f x := by
  unfold descend AddMonoidHom.liftOfSurjective
  rw [AddMonoidHom.liftOfRightInverse_comp_apply]

def lower {m n : ℕ} (h : m ≤ n) : Red p I n →+ Red p I m :=
  descend n (reduce p I m) (fun x => by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_smul, pow_red])

theorem lower_reduce {m : ℕ} (h : m ≤ n) (x) :
    lower h (reduce p I n x) = reduce p I m x :=
  descend_reduce _ _ _


def raise : Red p I n →+ Red p I (n+1) :=
  descend n (p • reduce p I (n+1)) (fun x => by
    rw [AddMonoidHom.smul_apply, ← mul_smul, ← pow_succ, pow_red])

theorem raise_reduce (x) :
    raise (reduce p I n x) = reduce p I (n+1) (p • x) := by
  rw [raise, descend_reduce, AddMonoidHom.smul_apply, map_nsmul]

theorem raise_injective : Injective (raise (p := p) (I := I) (n := n)) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x,rfl⟩ := reduce_surjective x
  rw [raise_reduce, reduce_zero, reduce_zero]
  rintro ⟨y,h⟩
  rw [pow_succ', mul_smul] at h
  exact ⟨y, smul_right_injective _ (NeZero.ne p) h⟩

theorem raise_exact :
    Exact raise (lower (Nat.succ_pos n) : Red p I (n+1) →+ Red p I 1) := by
  intro x
  constructor
  · obtain ⟨x,rfl⟩ := reduce_surjective x
    rw [lower_reduce, reduce_zero, pow_one]
    rintro ⟨y,rfl⟩
    exact ⟨_, raise_reduce y⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := reduce_surjective x
    rw [raise_reduce, lower_reduce, reduce_zero, pow_one]
    exact ⟨x,rfl⟩

theorem card_red [Finite I] :
    Nat.card (Red p I n) = (p ^ n) ^ Nat.card I := by
  classical
  cases nonempty_fintype I
  simp [Red, Nat.card_eq_fintype_card, ZMod.card]

