module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Sea

/-!
# The toric tower
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge BSD.Modular.Geo Filter Topology
open scoped LaurentSeries PowerSeries

namespace BSD.P6.Spray.Drop

variable {p : Nat.Primes}

/-- Compatible roots of S. -/
structure Spire (p : Nat.Primes) where
  t : ℕ → Sea p
  zero : t 0 = Sea.S p
  succ : ∀ n, (t (n+1)) ^ p.val = t n

namespace Spire

variable (T : Spire p)
local notation "φ" => algebraMap (Brine p) (Sea p)

lemma pos (p : Nat.Primes) (n : ℕ) : 0 < p.val ^ n := pow_pos p.2.pos _

lemma t_pow (n k : ℕ) : T.t (n+k) ^ (p.val ^ k) = T.t n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ← add_assoc, T.succ, ih]

lemma root (n : ℕ) : T.t n ^ (p.val ^ n) = Sea.S p := by simpa [T.zero] using T.t_pow 0 n

lemma t_ne (n : ℕ) : T.t n ≠ 0 := by
  intro h
  have := T.root n
  rw [h, zero_pow (pos p n).ne'] at this
  exact Sea.S_ne_zero this.symm

def lift (n : ℕ) : Brine p →+* Sea p := Brine.pour (pos p n) (T.root n)

lemma norm_lift (n : ℕ) (x : Brine p) : ‖T.lift n x‖ = ‖x‖ := Brine.norm_pour ..

lemma lift_S (n : ℕ) : T.lift n (Brine.S p) = T.t n := Brine.pour_S ..

lemma lift_pull (n k : ℕ) (x : Brine p) :
    T.lift (n+k) (Brine.pull (pos p k) x) = T.lift n x :=
  Brine.pour_comp _ _ _ _ (by rw [pow_add, mul_comm]) _ (T.t_pow n k) x

lemma lift_zero (x : Brine p) : T.lift 0 x = φ x := by
  have := Brine.pour_pull (pos p 0) (T.root 0) x
  rwa [show Brine.pull (pos p 0) x = x from Brine.pull_one _] at this

private def raw : Set (Sea p) := {x | ∃ n y, T.lift n y = x}

private lemma raw_pair {x y} (hx : x ∈ T.raw) (hy : y ∈ T.raw) :
    ∃ n a b, T.lift n a = x ∧ T.lift n b = y := by
  obtain ⟨n, a, rfl⟩ := hx
  obtain ⟨m, b, rfl⟩ := hy
  refine ⟨n+m, _, Brine.pull (pos p n) b, T.lift_pull .., ?_⟩
  rw [add_comm, T.lift_pull]

@[no_expose] def U : IntermediateField (Brine p) (Sea p) where
  carrier := T.raw
  zero_mem' := ⟨0, 0, map_zero _⟩
  one_mem' := ⟨0, 1, map_one _⟩
  add_mem' hx hy := by
    obtain ⟨n, a, b, rfl, rfl⟩ := T.raw_pair hx hy
    exact ⟨_, _, map_add ..⟩
  mul_mem' hx hy := by
    obtain ⟨n, a, b, rfl, rfl⟩ := T.raw_pair hx hy
    exact ⟨_, _, map_mul ..⟩
  inv_mem' := by
    rintro _ ⟨n, a, rfl⟩; exact ⟨_, _, map_inv₀ ..⟩
  algebraMap_mem' x := ⟨0, x, T.lift_zero x⟩

lemma mem {x} : x ∈ T.U ↔ ∃ n y, T.lift n y = x := by rfl

lemma t_mem (n : ℕ) : T.t n ∈ T.U := ⟨_, _, T.lift_S _⟩

private lemma lift_eq (n : ℕ) (x : Brine p) :
    T.lift n x = ∑ i : Fin (p.val^n), φ (Brine.slice i x) * T.t n ^ i.val :=
  Brine.pour_eq ..

instance : Algebra.IsAlgebraic (Brine p) T.U where
  isAlgebraic := by
    rintro ⟨_, n, x, rfl⟩
    apply IntermediateField.isAlgebraic_iff.mpr
    let A := algebraicClosure (Brine p) (Sea p)
    suffices T.lift n x ∈ A from mem_algebraicClosure_iff.mp this
    have ht : T.t n ∈ A := by
      apply mem_algebraicClosure_iff.mpr
      apply IsAlgebraic.of_pow (pos p n)
      rw [T.root]; exact isAlgebraic_algebraMap (Brine.S p)
    rw [T.lift_eq]
    exact A.sum_mem fun _ _ => A.mul_mem (A.algebraMap_mem _) (pow_mem ht _)

lemma frost (x : T.U) (hx : ‖x‖ ≤ 1) :
    ∃ y : T.U, ‖y‖ ≤ 1 ∧ ‖x - y ^ p.val‖ ≤ ‖(p.val : Cp p)‖ := by
  obtain ⟨_, n, a, rfl⟩ := x
  change ‖T.lift n a‖ ≤ 1 at hx
  rw [T.norm_lift] at hx
  obtain ⟨y, hy, h⟩ := Brine.frost _ hx
  refine ⟨⟨T.lift (n+1) y, _, _, rfl⟩, (T.norm_lift ..).trans_le hy, ?_⟩
  have e : T.lift (n+1) (Brine.pull p.2.pos a) = T.lift n a :=
    Brine.pour_comp _ _ _ _ (by rw [pow_succ']) _ (T.succ n) _
  change ‖T.lift n a - T.lift (n+1) y ^ p.val‖ ≤ _
  rw [← e, ← map_pow, ← map_sub, T.norm_lift]
  exact h

private lemma extend {K : Type*} [Nonempty K] (f : ℕ → Brine p → K)
    (hf : ∀ n k x, f (n+k) (Brine.pull (pos p k) x) = f n x) :
    ∃ l : Sea p → K, ∀ n x, l (T.lift n x) = f n x := by
  classical
  choose m b he using fun x : T.U => T.mem.mp x.property
  refine ⟨fun x => if hx : x ∈ T.U then f (m ⟨x, hx⟩) (b ⟨x, hx⟩) else Classical.ofNonempty,
    fun n x => ?_⟩
  let a : T.U := ⟨_, n, x, rfl⟩
  dsimp only
  rw [_root_.dite_eq_left (show T.lift n x ∈ T.U from a.property)]
  change f (m a) (b a) = _
  rw [← hf n (m a), ← hf (m a) n, add_comm (m a)]
  congr 1
  apply (T.lift (n + m a)).injective
  rw [T.lift_pull, add_comm, T.lift_pull, he]

/-- Changing the tower by deck translations comes from a geometric action. -/
theorem transitive (T' : Spire p) : ∃ g : Zephyr p, g.res = 1 ∧ ∀ n, g • T.t n = T'.t n := by
  obtain ⟨f, hf⟩ := T.extend (fun n => T'.lift n) T'.lift_pull
  have h (x : Brine p) : f (φ x) = φ x := by rw [← T.lift_zero, hf, T'.lift_zero, T.lift_zero]
  let v : T.U →+* Sea p := {
    toFun := fun x => f x.val
    map_zero' := by simpa using h 0
    map_one' := by simpa using h 1
    map_add' x y := by
      change f (x.val + y.val) = f x.val + f y.val
      obtain ⟨n, a, b, ha, hb⟩ := T.raw_pair x.property y.property
      rw [← ha, ← hb, ← map_add, hf, hf, hf, map_add]
    map_mul' x y := by
      change f (x.val * y.val) = f x.val * f y.val
      obtain ⟨n, a, b, ha, hb⟩ := T.raw_pair x.property y.property
      rw [← ha, ← hb, ← map_mul, hf, hf, hf, map_mul] }
  obtain ⟨g, hg, he⟩ := Zephyr.extend 1 T.U.val.toRingHom v
    (fun _ => rfl) (fun _ => by rw [one_smul]; exact h _)
  refine ⟨g, hg, fun n => (he ⟨_, T.t_mem n⟩).trans ?_⟩
  change f (T.t n) = _
  rw [← T.lift_S, hf, T'.lift_S]

private theorem exists_constant :
    ∃ f : Sea p → Cp p, ∀ n x, f (T.lift n x) = Brine.coeff 0 x :=
  T.extend _ (fun n k x => by simpa using Brine.coeff_pull (pos p k) 0 x)

/-- Constant coefficient on the toric field. junk outside the field. -/
@[no_expose] def constant : Sea p → Cp p := T.exists_constant.choose

lemma constant_lift (n : ℕ) (x : Brine p) :
    T.constant (T.lift n x) = Brine.coeff 0 x :=
  T.exists_constant.choose_spec ..

lemma norm_constant_le {x} (hx : x ∈ T.U) : ‖T.constant x‖ ≤ ‖x‖ := by
  obtain ⟨n, x, rfl⟩ := hx
  rw [constant_lift, norm_lift]; exact Brine.norm_coeff_le ..

lemma constant_sub {x y} (hx : x ∈ T.U) (hy : y ∈ T.U) :
    T.constant (x-y) = T.constant x - T.constant y := by
  obtain ⟨n, a, b, rfl, rfl⟩ := T.raw_pair hx hy
  rw [← map_sub, constant_lift, constant_lift, constant_lift, Brine.coeff_sub]

lemma constant_cp (x : Cp p) : T.constant (algebraMap _ _ x) = x := by
  rw [IsScalarTower.algebraMap_apply _ (Brine p), ← T.lift_zero, constant_lift,
    Brine.coeff_zero_constant]

lemma torsion_cp {x : Sea p} {N : ℕ} (hN : 0 < N) (hx : x ^ N = 1) :
    ∃ y : Cp p, algebraMap _ _ y = x := by
  have h : x ∈ algebraicClosure (Cp p) (Sea p) :=
    mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hN (by rw [hx]; exact isAlgebraic_one))
  rwa [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure (Cp p) _),
    IntermediateField.mem_bot] at h

private def ratio (g : Zephyr p) (n : ℕ) : Sea p := (g • T.t n) / T.t n

private lemma ratio_pow (g : Zephyr p) (n k : ℕ) :
    T.ratio g (n+k) ^ (p.val ^ k) = T.ratio g n := by
  rw [ratio, div_pow, ← smul_pow', T.t_pow, ratio]

private lemma ratio_cp (g : Zephyr p) (n : ℕ) :
    ∃ y : Cp p, algebraMap _ _ y = T.ratio g n := by
  apply torsion_cp (pos p n)
  rw [ratio, div_pow, ← smul_pow', T.root, Zephyr.smul_S, div_self Sea.S_ne_zero]

private lemma constant_cover (n : ℕ) (a : Fin (p.val^n) → Brine p) :
    let y := ∑ i, φ (a i) * T.t n ^ i.val
    y ∈ T.U ∧ T.constant y = Brine.coeff 0 (a ⟨0, pos p n⟩) := by
  dsimp only
  let x := ∑ i, Brine.pull (pos p n) (a i) * Brine.S p ^ i.val
  have h : T.lift n x = _ := Brine.pour_cover (pos p n) (T.root n) a
  rw [← h]
  refine ⟨⟨_, _, rfl⟩, ?_⟩
  rw [constant_lift, ← Brine.slice_cover (pos p n) a, Brine.coeff_slice]
  simp [x]

lemma smul_constant (g : Zephyr p) {x} (hx : x ∈ T.U) :
    g • x ∈ T.U ∧ T.constant (g • x) = g.res • T.constant x := by
  obtain ⟨n, x, rfl⟩ := hx
  obtain ⟨z, hz⟩ := T.ratio_cp g n
  let w := algebraMap (Cp p) (Brine p) z
  have he : g • T.t n = φ w * T.t n := by
    rw [IsScalarTower.algebraMap_apply _ (Brine p), ratio] at hz
    rw [show φ w = _ from hz, div_mul_cancel₀ _ (T.t_ne n)]
  let a := fun i : Fin (p.val^n) => (g.res • Brine.slice i x) * w ^ i.val
  have h : g • T.lift n x = ∑ i, φ (a i) * T.t n ^ i.val := by
    rw [lift_eq, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i _
    dsimp only [a]
    rw [smul_mul', Zephyr.smul_brine, smul_pow', he, mul_pow, map_mul, map_pow, mul_assoc]
  rw [h, constant_lift]
  refine (T.constant_cover n a).imp_right (fun h => h.trans ?_)
  simp [a, Brine.coeff_smul, Brine.coeff_slice]

lemma agree (g h : Zephyr p) (hr : g.res = h.res)
    (ht : ∀ n, g • T.t n = h • T.t n) {x} (hx : x ∈ T.U) :
    g • x = h • x := by
  obtain ⟨n, x, rfl⟩ := hx
  rw [lift_eq]; simp only [Finset.smul_sum, smul_mul', smul_pow', Zephyr.smul_brine, hr, ht]

private lemma pow_smul_aux (g : Zephyr p) {x y : Sea p}
    (hx : g • x = y*x) (hy : g • y = y) (k : ℕ) : g^k • x = y^k*x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, ih, smul_mul', smul_pow', hy, hx, pow_succ, mul_assoc]

/-- Extract a root modulo action on U. -/
lemma root_action (g : Zephyr p) (hg : g.res = 1) (n : ℕ) (ht : g • T.t n = T.t n) :
    ∃ h : Zephyr p, h.res = 1 ∧ ∀ x ∈ T.U, h ^ (p.val ^ n) • x = g • x := by
  let T' : Spire p := {
    t m := T.ratio g (m+n) * T.t m
    zero := by rw [zero_add, ratio, ht, div_self (T.t_ne _), one_mul, T.zero]
    succ m := by
      rw [mul_pow, add_right_comm m 1 n, T.succ]
      exact congrArg (· * _) (by simpa using T.ratio_pow g (m+n) 1) }
  obtain ⟨h, hr, he⟩ := T.transitive T'
  refine ⟨h, hr, fun _ hx => T.agree _ _ (by rw [map_pow, hr, hg, one_pow]) ?_ hx⟩
  intro m
  rw [pow_smul_aux h (y := T.ratio g (m+n)) (he m), T.ratio_pow, ratio,
    div_mul_cancel₀ _ (T.t_ne m)]
  obtain ⟨z, hz⟩ := T.ratio_cp g (m+n)
  rw [← hz, Zephyr.smul_cp, hr, one_smul]

end Spire
end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer
