module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Coeff
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Polynomial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.LocalAPI

/-!
One-variable interpolation along an affine orbit.

Let T(t)=bt+1 on ℤ_p with b=1 mod p². We use a difference
recursion peeling off the top degree via f(Tt)−b^j f(t).
If locally constant PMod-valued data satisfy the same recursion
as a degree <d polynomial, then they come from such a polynomial:
match the first d orbit points and propagate. This also lets us
use ordinary grid points as tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

namespace Tile

open Polynomial Filter Auto Topology

namespace Orbit

variable {p : Nat.Primes} {b : ℤ_[p]}

def Deep (b : ℤ_[p]) := (p.val:ℤ_[p])^2 ∣ b-1

def point (b : ℤ_[p]) (n : ℕ) := ∑ i ∈ Finset.range n, b^i

@[simp] theorem zero : point b 0 = 0 := by simp [point]

theorem add (n m : ℕ) : point b (n+m) = point b n + b^n * point b m := by
  simp [point, Finset.sum_range_add, pow_add, Finset.mul_sum]

theorem succ (n : ℕ) : point b (n+1) = b * point b n + 1 := by
  rw [add_comm n,add,pow_one,add_comm]; simp [point]

theorem mul (n m : ℕ) : point b (n*m) = point b n * point (b^n) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [show n*(m+1)=n+n*m by ring, add,ih,succ]; ring

theorem Deep.pow (h : Deep b) (m : ℕ) : Deep (b^m) := by
  unfold Deep
  rw [← geom_sum_mul]
  exact dvd_mul_of_dvd_right h _

theorem Deep.mod (h : Deep b) : PadicInt.toZMod b = 1 := by
  rw [← sub_eq_zero, ← map_one PadicInt.toZMod, ← map_sub, mod_eq_zero]
  exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h

private theorem coeff_unit (h : Deep b) :
    ∃ u : ℤ_[p], IsUnit u ∧ point b p.val = p.val * u := by
  have hc (n) : (p.val:ℤ_[p])^2 ∣ point b n - n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [add,Nat.cast_add,show point b 1 = 1 by simp [point], mul_one,Nat.cast_one,
        add_sub_add_comm]
      exact dvd_add ih (h.pow n)
  obtain ⟨a,ha⟩ := hc p.val
  refine ⟨1+p.val*a,(mod_nonzero_iff_unit _).mp (by simp),?_⟩
  linear_combination ha

theorem period (h : Deep b) (r n : ℕ)
    (d : (p.val:ℤ_[p])^r ∣ point b n) : p.val^r ∣ n := by
  induction r generalizing b n with
  | zero => simp
  | succ r ih =>
    rw [pow_succ'] at d
    have hz := (mod_eq_zero _).mpr (dvd_of_mul_right_dvd d)
    have pn : p.val ∣ n := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [point,h.mod] using hz
    obtain ⟨m,rfl⟩ := pn
    obtain ⟨u,hu,e⟩ := coeff_unit h
    have hp : (p.val:ℤ_[p]) ≠ 0 := by exact_mod_cast p.property.ne_zero
    rw [mul,e,mul_assoc,mul_dvd_mul_iff_left hp,hu.dvd_mul_left] at d
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (h.pow _) _ d)

theorem mod_inj (h : Deep b) (r : ℕ) :
    Set.InjOn (fun n => PadicInt.toZModPow r (point b n)) (Set.Iio (p.val^r)) := by
  intro n hn m hm e
  wlog le : n ≤ m generalizing n m
  · exact (this hm hn e.symm (by omega)).symm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have unit : IsUnit b := (mod_nonzero_iff_unit _).mp (by rw [h.mod]; simp)
  have t := (mod_pow_eq_zero r (point b (n+k)-point b n)).mp (by rw [map_sub]; exact sub_eq_zero.mpr e.symm)
  rw [add, add_sub_cancel_left,(unit.pow n).dvd_mul_left] at t
  change n+k < p.val^r at hm
  rw [Nat.eq_zero_of_dvd_of_lt (period h _ k t) (by omega),add_zero]

theorem injective (h : Deep b) : Function.Injective (point b) := by
  intro n m e
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (n+m) p.property.one_lt
  exact mod_inj h r (show n < _ by omega) (show m < _ by omega)
    (congrArg (PadicInt.toZModPow r) e)

theorem dense (h : Deep b) : DenseRange (point b) := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀
    (show 1 < (p.val:ℝ) by exact_mod_cast p.property.one_lt))
  let Z := ZMod (p.val^r)
  have inj : Function.Injective (fun n : Z => PadicInt.toZModPow r (point b n.val)) := by
    intro n m e
    exact ZMod.val_injective _ (mod_inj h r (ZMod.val_lt n) (ZMod.val_lt m) e)
  obtain ⟨n,hn⟩ := Finite.surjective_of_injective inj (PadicInt.toZModPow r x)
  refine ⟨n.val,lt_of_le_of_lt ?_ hr⟩
  rw [dist_eq_norm]
  exact (mod_pow_eq_zero_norm r (x-point b n.val)).mp (by rw [map_sub]; exact sub_eq_zero.mpr hn.symm)


variable {d : ℕ} {f g : ℤ_[p] → PMod p}

def peel (b : ℤ_[p]) (d : ℕ) (f : ℤ_[p] → PMod p) (t : ℤ_[p]) :=
  f (b*t+1) - b^d • f t

def Depth (b : ℤ_[p]) : ℕ → (ℤ_[p] → PMod p) → Prop
  | 0, f => ∀ t, f t = 0
  | d+1, f => Depth b d (peel b d f)

theorem samples_orbit (hf : Depth b d f) (hg : Depth b d g)
    (e : ∀ n < d, f (point b n) = g (point b n)) (n) :
    f (point b n) = g (point b n) := by
  induction d generalizing f g n with
  | zero =>
    rw [Depth] at hf hg; rw [hf,hg]
  | succ d ih =>
    rw [Depth] at hf hg
    have t := ih hf hg (fun n hn => by
      rw [peel,peel,← succ,e _ (by omega), e n (by omega)])
    induction n with
    | zero => exact e _ (by omega)
    | succ n ih =>
      have eq := t n
      rw [peel,peel,← succ,ih,sub_left_inj] at eq; exact eq

def LC (f : ℤ_[p] → PMod p) := ∀ t, ∀ᶠ u in 𝓝 t, f u = f t


theorem ext (h : Deep b) (hf : Depth b d f) (hg : Depth b d g)
    (lf : LC f) (lg : LC g)
    (e : ∀ n < d, f (point b n) = g (point b n)) :
    f = g := by
  funext t
  obtain ⟨n,hf',hg'⟩ := (dense h).mem_nhds ((lf t).and (lg t))
  rw [← hf',← hg']
  exact samples_orbit hf hg e n

theorem depth_zero : Depth b d 0 := by
  induction d with
  | zero => simp [Depth]
  | succ d ih =>
    have e : peel b d 0 = 0 := by funext t; simp [peel]
    rw [Depth,e]; exact ih

def sample (P : ℚ_[p][X]) (t : ℤ_[p]) := PMod.proj p (P.eval (t:ℚ_[p]))

theorem sample_lc (P : ℚ_[p][X]) : LC (sample P) := by
  intro t
  have c : Continuous (fun t : ℤ_[p] => P.eval (t:ℚ_[p])) :=
    P.continuous.comp continuous_subtype_val
  filter_upwards [c.continuousAt (x:=t) (Metric.ball_mem_nhds _ zero_lt_one)] with u hu
  rw [sample,sample,← sub_eq_zero, ← map_sub, PMod.proj_eq_zero, ← dist_eq_norm]
  exact (Metric.mem_ball.mp hu).le

private theorem drop {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (j : ℕ) (P : F[X])
    (hP : P.degree < ((j+1:ℕ):WithBot ℕ)) :
    ((P.comp (C c*X+C 1)) - C (c^j)*P).degree < (j : WithBot ℕ) := by
  have dc : (C c*X+C 1).degree = 1 := degree_linear hc
  have e₁ : (P.comp (C c*X+C 1)).degree = P.degree := by
    rw [degree_comp (by rw [dc]; exact zero_lt_one), dc,mul_one]
  have e₂ : (C (c^j)*P).degree = P.degree := degree_C_mul (pow_ne_zero _ hc)
  have le : P.degree ≤ j := by
    rcases eq_or_ne P 0 with rfl|h
    · simp
    · rw [degree_eq_natDegree h] at hP ⊢
      exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hP))
  rcases le.lt_or_eq with h|h
  · apply (degree_sub_le ..).trans_lt
    rwa [e₁,e₂,max_self]
  rw [← h, ← e₁]
  apply _root_.Polynomial.degree_sub_lt_left (e₁.trans e₂.symm)
  · rw [Ne, ← degree_eq_bot, e₁,h]
    simp
  · rw [leadingCoeff_comp (by rw [natDegree_linear hc]; decide),leadingCoeff_linear hc,
      leadingCoeff_mul,leadingCoeff_C,natDegree_eq_of_degree_eq_some h,mul_comm]

theorem sample_depth (h : Deep b) (P : ℚ_[p][X]) (hP : P.degree < d) :
    Depth b d (sample P) := by
  induction d generalizing P with
  | zero =>
    have : P = 0 := by simpa using hP
    simp [Depth,this,sample]
  | succ d ih =>
    have c : (b:ℚ_[p]) ≠ 0 := fun e =>
      ((mod_nonzero_iff_unit _).mp (by rw [h.mod]; simp)).ne_zero (PadicInt.ext (by simpa using e))
    rw [Depth]
    convert ih _ (drop c d P hP) using 1
    funext t
    rw [peel,sample,sample,sample, ← map_smul]
    rw [← map_sub, eval_sub, eval_comp, eval_add, eval_mul, eval_X, eval_C, eval_C, eval_mul, eval_C,
        Algebra.smul_def]
    rw [map_pow]
    push_cast
    rfl

theorem interpolate (h : Deep b) (hf : Depth b d f) (lc : LC f) :
    ∃ P : ℚ_[p][X], P.degree < d ∧ f = sample P := by
  choose v hv using fun n => PMod.proj_surjective (f (point b n))
  let w := fun n => (point b n : ℚ_[p])
  have inj : Set.InjOn w (Finset.range d) :=
    fun _ _ _ _ e => injective h (PadicInt.ext e)
  let P := Lagrange.interpolate (Finset.range d) w v
  have hP : P.degree < d := by simpa only [P,Finset.card_range] using Lagrange.degree_interpolate_lt v inj
  refine ⟨P,hP,ext h hf (sample_depth h _ hP) lc (sample_lc _) (fun n hn => ?_)⟩
  change _ = PMod.proj p ((Lagrange.interpolate (Finset.range d) w v).eval (w n))
  rw [Lagrange.eval_interpolate_at_node v inj (Finset.mem_range.mpr hn), hv]

theorem deep_one : Deep (1:ℤ_[p]) := by simp [Deep]

theorem grid (h : Deep b) (hf : Depth b (d+1) f) (lc : LC f)
    (P : ℚ_[p][X]) (hP : P.natDegree ≤ d)
    (e : ∀ n : ℕ, n ≤ d → f n = PMod.proj p (P.eval (n : ℚ_[p]))) :
    f = sample P := by
  obtain ⟨Q,hQ,rfl⟩ := interpolate h hf lc
  have hP' : P.degree < ((d+1:ℕ):WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP))
  refine ext deep_one (sample_depth deep_one _ hQ) (sample_depth deep_one _ hP') lc (sample_lc _) ?_
  intro n hn
  rw [show point (1:ℤ_[p]) n = n by simp [point], e n (Nat.le_of_lt_succ hn),sample]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Orbit
