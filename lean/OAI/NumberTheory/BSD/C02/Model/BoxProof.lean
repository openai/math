module
public import OAI.NumberTheory.BSD.C02.Model.BoxFacts
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Box
import OAI.NumberTheory.BSD.C02.Model.DLen
import OAI.NumberTheory.BSD.C02.Charge.Pair
import OAI.NumberTheory.RankCircuits.Rectangle.Local.Axes

/-!
# Rectangle algebra

Proof of `BoxFacts`. We use regular pairs and multiplicity computations
from `OAI.NumberTheory.RankCircuits.Rectangle.Local`.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open NumberField RankCircuits RankCircuits.WPrism
open scoped Pointwise

variable {p : Nat.Primes}

namespace RingPrism

variable (P : RingPrism p)

lemma pair : Bi (p.val : P.R) P.u :=
  bi_prime P.p_prime (.of_ne_zero P.p_prime.ne_zero)
    (.of_ne_zero P.u_prime.ne_zero) P.p_ndvd

lemma lift_iff {M : Type} [AddCommGroup M] [Module P.R M]
    {U : Submodule P.R M} {x : M} {k d : ℕ} :
    x ∈ P.liftSub k d U ↔
      ∃ a, ∃ b ∈ U, x = (p.val : P.R) ^ k • a + P.u ^ d • b := by
  rw [liftSub, pSub, sup_comm, Submodule.mem_sup]
  simp_rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨_, ⟨a, _, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, b, hb, rfl⟩
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨_, ⟨a, trivial, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩

lemma grid_iff {k n : ℕ} {x : P.R} :
    x ∈ P.gridBox k n ↔ ∃ a b, x = (p.val : P.R)^k * a + P.u ^ n * b :=
  mem_box

lemma grid_eq (k n) : P.gridBox k n = P.liftSub k n ⊤ := by
  ext x
  simp only [P.grid_iff, lift_iff, Submodule.mem_top, true_and, smul_eq_mul]

variable {X : Type}

lemma lift_top {x : X → P.R} {k n} :
    x ∈ P.liftSub k n ⊤ ↔ ∀ i, x i ∈ P.gridBox k n := by
  simp only [lift_iff, Submodule.mem_top, true_and, grid_iff]
  constructor
  · rintro ⟨a, b, rfl⟩ i
    exact ⟨a i, b i, rfl⟩
  · intro h
    choose a b e using h
    exact ⟨a, b, funext e⟩

lemma len_grid (k n) :
    P.DLen ⊤ (P.gridBox k n) ((k : ℝ) * n * P.μ) := by
  rw [← Nat.cast_mul]
  apply P.dLen_of_q_pow
  have e : mult (p.val : P.R) P.u = P.q := by
    rw [mult, rix_top, box, ← P.maximal]
  exact (P.pair.mult_powers k n).trans (congrArg (· ^ (k*n)) e)

lemma len_lift_top (X : Type) [Finite X] (k n) :
    P.DLen (M := X → P.R) ⊤ (P.liftSub k n ⊤)
      (Nat.card X * ((k : ℝ) * n * P.μ)) := by
  rw [show P.liftSub k n ⊤ = lanes X (P.gridBox k n) by ext; rw [P.lift_top, mem_lanes]]
  exact (P.len_grid k n).lanes_top X

variable {U V : Submodule P.R (X → P.R)} {k : ℕ}

lemma comap_lift (h : P.pSub k ≤ U) (d : ℕ) :
    (P.liftSub k d U).comap (DistribSMul.toLinearMap P.R (X → P.R) (P.u ^ d)) = U := by
  ext x
  change P.u ^ d • x ∈ P.liftSub k d U ↔ _
  rw [lift_iff]
  constructor
  · rintro ⟨a, b, hb, e⟩
    have pc (i : X) : (p.val : P.R)^k ∣ x i - b i := by
      have ei : P.u ^ d * x i = (p.val : P.R)^k * a i + P.u ^ d * b i := congrFun e i
      exact (P.pair.powers k d).cancel ⟨a i, by rw [mul_sub, ei, add_sub_cancel_right]⟩
    choose c hc using pc
    have hs : x - b ∈ P.pSub k :=
      (Submodule.mem_smul_pointwise_iff_exists ..).mpr ⟨c, trivial, (funext hc).symm⟩
    exact (sub_add_cancel x b) ▸ U.add_mem (h hs) hb
  · intro hx
    exact ⟨0, x, hx, by rw [smul_zero, zero_add]⟩

lemma len_lift (h : P.pSub k ≤ V) (d : ℕ) :
    P.dlen (P.liftSub k d U) (P.liftSub k d V) = P.dlen U V := by
  let W := P.liftSub k d V
  let f := DistribSMul.toLinearMap P.R (X → P.R) (P.u ^ d)
  have e : W.comap f = V := P.comap_lift h d
  change P.dlen (U.map f ⊔ P.pSub k) W = _
  calc
    _ = P.dlen ((U.map f ⊔ P.pSub k) ⊔ W) W := (P.dlen_sup_left ..).symm
    _ = P.dlen (U.map f ⊔ W) W := by
        rw [sup_assoc, sup_eq_right.mpr (show P.pSub k ≤ W from P.pSub_le_liftSub)]
    _ = _ := by rw [P.dlen_sup_left, ← P.dlen_comap, e]

end RingPrism

/-- The power estimate used for branch complements, and later for
the radix and crossing formulas. -/
public lemma power_box {R : Type} [CommRing R] {z x y : R} {b m k n : ℕ}
    (h : z ∈ box x (y ^ b)) (hm : m ≤ k) (hn : n ≤ (k - m + 1) * b) :
    z ^ k ∈ box (x ^ m) (y ^ n) :=
  have e : y ^ n ∣ (y ^ b) ^ (k - m + 1) := by
    rw [← pow_mul, mul_comm b]
    exact pow_dvd_pow y hn
  box_mono dvd_rfl e (box_pow h (by omega))

namespace BranchPacket

variable {P : RingPrism p} {F : Type} [Field F] [NumberField F]
  {v : FinEmb F p} (B : BranchPacket P v)

lemma len_kernel (i m n) :
    P.DLen ⊤ (B.kernelB i m n) ((m : ℝ) * n * P.μ) := by
  rw [← Nat.cast_mul]
  apply P.dLen_of_q_pow
  exact ((B.bp.beta_U i).mult_powers m n).trans
    (congrArg (· ^ (m*n)) (B.bp.mult_beta_U i))

lemma mem_kernel
    {ι : Type} [Finite ι] (b : Module.Basis ι ℤ (𝓞 F)) {i m k c N n x}
    (hc : B.RectComp i m k c N) (hn : n ≤ N) :
    x ∈ B.kernelB i m n ↔ ∀ a, Over.coord b a (c * x) ∈ P.gridBox k n := by
  change x ∈ Ideal.span {B.β i ^ m, (Over.ofL F P.u)^n} ↔ _
  rw [← map_pow]
  refine mem_pair_rect_iff b ?_ (fun _ => (P.pair.powers k n).symm.cancel) x
  rw [map_pow, map_pow, map_natCast]
  exact (pow_dvd_pow _ hn).trans hc

lemma comp_of_mem {R : Type} [CommRing R] {x y z : R} (h : z ∈ box x y) :
    ∃ c, y ∣ x * c - z := by
  obtain ⟨c, t, rfl⟩ := mem_box.mp h
  exact ⟨c, -t, by rw [mul_neg, sub_add_eq_sub_sub, sub_self, zero_sub]⟩

lemma rect_exists {i : Node F P.J} {m k N : ℕ}
    (hm : m ≤ k) (hN : N ≤ (k - m + 1) * P.e i.1) :
    ∃ c, B.RectComp i m k c N := by
  have h : B.bp.pi ∈ box (B.bp.β i) (B.bp.U ^ (B.bp.e i.1)) := by
    rw [← B.bp.box_switch (B.bp.beta_dvd_X i)]
    exact box_right _ _
  exact comp_of_mem (power_box h hm hN)

end BranchPacket

public theorem boxFacts : BoxFacts where
  gridBox_eq := RingPrism.grid_eq
  mem_liftSub_top := RingPrism.lift_top
  dLen_gridBox := RingPrism.len_grid
  dLen_liftSub_top := RingPrism.len_lift_top
  comap_liftSub := RingPrism.comap_lift
  dlen_liftSub := RingPrism.len_lift
  dLen_kernelB := BranchPacket.len_kernel
  mem_kernelB := BranchPacket.mem_kernel
  exists_rectComp := BranchPacket.rect_exists

end OAI.NumberTheory.BSD.C02
