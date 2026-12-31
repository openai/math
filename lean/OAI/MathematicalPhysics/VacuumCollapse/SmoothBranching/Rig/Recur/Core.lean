module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Recur.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Schauder

/-!
# The sequence recurrence: weighted stability, existence and shadowing (Nf, Nj)

Basic theory shared by the strong and weak lenses, using

* a transverse stability hypothesis (uniform inverse estimate on differences),
* a small Lipschitz bound on longitudinal increments, with a possibly sharper coupling
  bound `γ` from transverse variables.

Work on any interval of ℤ with exponential weights on both sides of a reference index.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Recur

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

open Set Filter Topology
open Hb (End)

def steps (k i : ℤ) : ℝ := |((i-k : ℤ) : ℝ)|
def w (a : ℝ) (k i : ℤ) : ℝ := Real.exp (a * steps k i)

structure Scale where
  /-- Transverse stability constant. -/
  L : ℝ
  /-- Max weight rate. -/
  σ : ℝ
  one : 1 ≤ L
  pos : 0 < σ
  slow : Real.exp σ ≤ 2

namespace Scale
variable (S : Scale)

/-- Min weight rate, separated to allow higher regularity estimates. -/
def η : ℝ := S.σ / 100000
def D : ℝ := 2 / S.η
def C : ℝ := S.L * (8*S.D*S.L + 1)

lemma L0 : 0 < S.L := one_pos.trans_le S.one
lemma η0 : 0 < S.η := by unfold η; rarith [S.pos]
lemma η_lt : S.η < S.σ := by unfold η; rarith [S.pos]

lemma η_mem : S.η ∈ Icc S.η S.σ := left_mem_Icc.mpr S.η_lt.le
lemma σ_mem : S.σ ∈ Icc S.η S.σ := right_mem_Icc.mpr S.η_lt.le
lemma rate_pos {a} (ha : a ∈ Icc S.η S.σ) : 0 < a := S.η0.trans_le ha.1

lemma Dη : S.D * S.η = 2 := div_mul_cancel₀ _ S.η0.ne'
lemma D1 : 1 ≤ S.D := (le_div_iff₀ S.η0).mpr (by rarith [S.slow, S.η_lt, Real.add_one_le_exp S.σ])
lemma D0 : 0 < S.D := one_pos.trans_le S.D1

lemma DL : 1 ≤ S.D * S.L := one_le_mul_of_one_le_of_one_le S.D1 S.one

lemma C_DL : 4*S.D*S.L ≤ S.C := by
  unfold C
  rarith [S.DL, S.one, S.one * S.DL]

lemma C1 : 1 ≤ S.C := by rarith [S.C_DL, S.DL]
lemma C0 : 0 < S.C := one_pos.trans_le S.C1

/-- Permitted longitudinal increment smallness. -/
def δ : ℝ := (8 * (S.D * S.L))⁻¹

lemma δ0 : 0 < S.δ := inv_pos.mpr (by rarith [S.DL])
lemma δ1 : S.δ ≤ 1 := inv_le_one_of_one_le₀ (by rarith [S.DL])

lemma absorb : 8 * (S.D * S.L) * S.δ = 1 :=
  mul_inv_cancel₀ (show 0 < 8 * (S.D * S.L) by rarith [S.DL]).ne'

end Scale

def Inner (I : Set ℤ) (i : ℤ) : Prop := i-1 ∈ I ∧ i+1 ∈ I

namespace Ops
variable (o : Ops)

/-- Step residual. -/
def du (p : Track) (i : ℤ) := (p (i+1)).1 - (p i).1 - o.F i (p i, (p (i+1)).2)

open Classical in
/-- Transverse residual. -/
def dx (I : Set ℤ) (p : Track) (i : ℤ) :=
  (p i).2 - if Inner I i then o.G i (p (i-1), p i, (p (i+1)).2) else 0

/-- Weighted estimate for transverse variables. -/
def XStable (S : Scale) : Prop :=
  ∀ {I : Set ℤ} {k}, I.OrdConnected → k ∈ I →
  ∀ {a}, a ∈ Icc S.η S.σ → ∀ {Z}, 0 ≤ Z → ∀ {p q : Track},
    (∀ i ∈ I, |(p i).1 - (q i).1| ≤ Z * w a k i) →
    (∀ i ∈ I, ‖o.dx I p i - o.dx I q i‖ ≤ Z * w a k i) →
    ∀ i ∈ I, ‖(p i).2 - (q i).2‖ ≤ S.L * Z * w a k i

/-- Basic recurrence hypotheses. -/
structure Good (K : ℝ) (S : Scale) (γ : ℝ) : Prop where
  nonneg : 0 ≤ γ
  small : γ ≤ S.δ
  F_bd (i p) : |o.F i p| ≤ K
  G_bd (i p) : ‖o.G i p‖ ≤ K
  F_lip (i p q) : |o.F i p - o.F i q| ≤ S.δ * |p.1.1 - q.1.1| + γ * ‖p-q‖
  F_cont (i) : Continuous (o.F i)
  G_cont (i) : Continuous (o.G i)
  xStable : o.XStable S

end Ops

variable {I : Set ℤ} {k i j : ℤ} {a : ℝ} {S : Scale}

/-! ## Index weights -/

lemma steps_comm (k i : ℤ) : steps k i = steps i k := by
  unfold steps
  simp only [Int.cast_sub]
  exact abs_sub_comm ..

lemma steps_triangle (k i j : ℤ) : steps k j ≤ steps k i + steps i j := by
  rw [steps_comm k, steps_comm k, steps_comm i j]
  simp only [steps, Int.cast_sub]
  exact abs_sub_le ..

lemma steps_nth (s k n) : steps k (nth s k n) = n := by
  cases s <;> simp [steps, nth]

lemma steps_nth_sub (s k) {n m : ℕ} (h : n ≤ m) :
    steps (nth s k m) (nth s k n) = (m : ℝ)-n := by
  have h' : (n : ℝ) ≤ m := Nat.cast_le.mpr h
  cases s <;> simp only [steps, nth, Int.cast_sub, Int.cast_add, Int.cast_natCast]
  · rw [abs_of_nonpos (by rarith [h'])]
    rarith
  · rw [abs_of_nonneg (by rarith [h'])]
    rarith

lemma w_comm (a k i) : w a k i = w a i k := by unfold w; rw [steps_comm]

lemma w_pos : 0 < w a k i := Real.exp_pos _

lemma w_one (ha : 0 ≤ a) : 1 ≤ w a k i :=
  Real.one_le_exp (mul_nonneg ha (abs_nonneg _))

lemma w_self : w a k k = 1 := by simp [w, steps]

lemma w_triangle (ha : 0 ≤ a) (k i j) : w a k j ≤ w a k i * w a i j := by
  unfold w
  rw [← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (steps_triangle k i j) ha)

namespace Scale

lemma exp_le (S : Scale) (ha : a ≤ S.σ) : Real.exp a ≤ 2 :=
  (Real.exp_le_exp.mpr ha).trans S.slow

lemma w_neighbor (ha : a ∈ Icc S.η S.σ) (h : steps i j = 1) :
    w a k j ≤ w a k i * 2 := by
  refine (w_triangle (S.rate_pos ha).le k i j).trans (mul_le_mul_of_nonneg_left ?_ w_pos.le)
  rw [w, h, mul_one]
  exact S.exp_le ha.2

lemma w_add (ha : a ∈ Icc S.η S.σ) : w a k (i+1) ≤ w a k i * 2 :=
  w_neighbor ha (by simp [steps])

lemma w_sub (ha : a ∈ Icc S.η S.σ) : w a k (i-1) ≤ w a k i * 2 :=
  w_neighbor ha (by simp [steps])

lemma w_two (ha : a ∈ Icc S.η S.σ) (hi : |i-k| ≤ 2) : w a k i ≤ 4 := by
  have d : steps k i ≤ 2 := by unfold steps; exact_mod_cast hi
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left d (S.rate_pos ha).le)).trans ?_
  rw [mul_two, Real.exp_add, show (4:ℝ) = 2*2 by norm_num]
  exact mul_self_le_mul_self (Real.exp_pos _).le (S.exp_le ha.2)

end Scale

lemma steps_add (h : k ≤ i) : steps k (i+1) = steps k i + 1 := by
  have h' : (k : ℝ) ≤ i := Int.cast_le.mpr h
  simp only [steps, Int.cast_sub, Int.cast_add, Int.cast_one]
  rw [abs_of_nonneg (by rarith [h']), abs_of_nonneg (by rarith [h'])]
  rarith

lemma steps_sub (h : i ≤ k) : steps k (i-1) = steps k i + 1 := by
  have h' : (i : ℝ) ≤ k := Int.cast_le.mpr h
  simp only [steps, Int.cast_sub, Int.cast_one]
  rw [abs_of_nonpos (by rarith [h']), abs_of_nonpos (by rarith [h'])]
  rarith

/-- Bound discrete integration with an exponential weight. -/
theorem Scale.integrate (hI : I.OrdConnected) (hk : k ∈ I) (ha : a ∈ Icc S.η S.σ)
    {Z : ℝ} (u : ℤ → ℝ) (hu : |u k| ≤ Z)
    (hd : ∀ i ∈ I, i+1 ∈ I → |u (i+1) - u i| ≤ Z * w a k i) :
    ∀ i ∈ I, |u i| ≤ S.D * Z * w a k i := by
  have hZ := (abs_nonneg _).trans hu
  have hD : S.D + 2 ≤ S.D * Real.exp a := by
    rarith [S.Dη, S.D0 * ha.1, S.D0 * Real.add_one_le_exp a]
  have step (i j) (h : steps k j = steps k i + 1)
      (hi : |u i| ≤ S.D * Z * w a k i)
      (hj : |u j - u i| ≤ Z * (w a k i * 2)) :
      |u j| ≤ S.D * Z * w a k j := by
    have hw : w a k j = w a k i * Real.exp a := by
      unfold w
      rw [h, mul_add, mul_one, Real.exp_add]
    rw [hw, ← sub_add_cancel (u j) (u i)]
    refine (abs_add_le ..).trans ?_
    rarith [hi, hj, hD * hZ * show 0 < w a k i from w_pos]
  intro i
  refine Int.inductionOn' i k ?_ ?_ ?_
  · intro _
    rw [w_self, mul_one]
    rarith [hu, S.D1 * hZ]
  · intro i hi ih hj
    have h := hI.out hk hj (mem_Icc.mpr ⟨hi, by omega⟩)
    refine step _ _ (steps_add hi) (ih h) ((hd _ h hj).trans ?_)
    rarith [hZ * show 0 < w a k i from w_pos]
  · intro i hi ih hj
    have h := hI.out hj hk (mem_Icc.mpr ⟨by omega, hi⟩)
    have hh := hd _ hj
    rw [sub_add_cancel, abs_sub_comm] at hh
    exact step _ _ (steps_sub hi) (ih h)
      ((hh h).trans (mul_le_mul_of_nonneg_left (Scale.w_sub ha) hZ))

/-- Least weighted bound, when some nonnegative bound exists. -/
lemma least_bound (f : ℤ → ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ I, f i ≤ B * w a k i) :
    ∃ U : ℝ, 0 ≤ U ∧ (∀ i ∈ I, f i ≤ U * w a k i) ∧
      ∀ V, 0 ≤ V → (∀ i ∈ I, f i ≤ V * w a k i) → U ≤ V := by
  let s : Set ℝ := {V | 0 ≤ V ∧ ∀ i ∈ I, f i ≤ V * w a k i}
  have hs : s.Nonempty := ⟨B, hB, h⟩
  have hb : 0 ∈ lowerBounds s := fun _ hv => hv.1
  refine ⟨sInf s, le_csInf hs hb, fun i hi => ?_, fun V h0 hv => csInf_le ⟨_, hb⟩ ⟨h0, hv⟩⟩
  exact (div_le_iff₀ w_pos).mp (le_csInf hs fun V hV => (div_le_iff₀ w_pos).mpr (hV.2 i hi))

namespace Ops

/-! ## Stability -/

variable {K γ : ℝ} {o : Ops} {p q : Track} (g : o.Good K S γ)

namespace Good
include g

theorem K0 : 0 ≤ K := (abs_nonneg _).trans (g.F_bd 0 0)
theorem one : γ ≤ 1 := g.small.trans S.δ1

omit g in
private theorem integrate_diff (hI : I.OrdConnected) (hk : k ∈ I) (ha : a ∈ Icc S.η S.σ)
    {A : ℝ} (hu : |(p k).1 - (q k).1| ≤ A)
    (hd : ∀ i ∈ I, i+1 ∈ I → |o.du p i - o.du q i| ≤ A * w a k i)
    (E : ℝ) (hE : 0 ≤ E)
    (hf : ∀ i ∈ I, i+1 ∈ I →
      |o.F i (p i, (p (i+1)).2) - o.F i (q i, (q (i+1)).2)| ≤ E * w a k i) :
    ∀ i ∈ I, |(p i).1 - (q i).1| ≤ S.D * (A + E) * w a k i := by
  refine Scale.integrate hI hk ha (fun i => (p i).1 - (q i).1)
    (hu.trans (le_add_of_nonneg_right hE)) ?_
  intro i hi hj
  have hh := abs_le.mp (hd i hi hj)
  unfold du at hh
  exact abs_le.mpr ⟨by rarith [hh, abs_le.mp (hf i hi hj)], by rarith [hh, abs_le.mp (hf i hi hj)]⟩

private theorem absorb {A B U : ℝ} (hA : 0 ≤ A) (hU : 0 ≤ U)
    (h : U ≤ S.D * (A + (S.δ * U + γ * (2 * (S.L * (U + B)))))) :
    U ≤ 4*S.D*S.L * (A + γ*B) := by
  rarith [h, S.absorb * U, S.D0 * S.one * S.δ0 * hU,
    S.DL * S.δ0 * hU, S.δ0 * hU, S.D0 * S.L0 * g.small * hU,
    S.D0 * S.one * hA, S.DL * hA, hA]

/-- Weighted stability with a finer estimate on the longitude. -/
theorem stability (hI : I.OrdConnected) (hk : k ∈ I) (ha : a ∈ Icc S.η S.σ)
    {A B : ℝ} (hB : A ≤ B)
    (hu : |(p k).1 - (q k).1| ≤ A)
    (hd : ∀ i ∈ I, i+1 ∈ I → |o.du p i - o.du q i| ≤ A * w a k i)
    (hx : ∀ i ∈ I, ‖o.dx I p i - o.dx I q i‖ ≤ B * w a k i) :
    ∀ i ∈ I, ‖p i - q i‖ ≤ S.C * B * w a k i ∧
      |(p i).1 - (q i).1| ≤ S.C * (A + γ*B) * w a k i := by
  have hA := (abs_nonneg _).trans hu
  have hB0 := hA.trans hB
  have h2 : 0 ≤ 2*K := by rarith [g.K0]
  have h0 := integrate_diff hI hk ha hu hd _ h2 (fun i _ _ =>
    (abs_sub _ _).trans ((add_le_add (g.F_bd i _) (g.F_bd i _)).trans (by
      rw [← two_mul]
      exact le_mul_of_one_le_right h2 (w_one (S.rate_pos ha).le))))
  obtain ⟨U, hU, ub, least⟩ := least_bound (fun i => |(p i).1 - (q i).1|)
    (mul_nonneg S.D0.le (add_nonneg hA h2)) h0
  let L := S.L * (U+B)
  have hL : U ≤ L := (le_add_of_nonneg_right hB0).trans
    (le_mul_of_one_le_left (add_nonneg hU hB0) S.one)
  have xb := g.xStable hI hk ha (add_nonneg hU hB0)
    (fun i hi => (ub i hi).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hB0) w_pos.le))
    (fun i hi => (hx i hi).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hU) w_pos.le))
  have pb i (hi : i ∈ I) : ‖p i - q i‖ ≤ L * w a k i :=
    max_le ((ub i hi).trans (mul_le_mul_of_nonneg_right hL w_pos.le)) (xb i hi)
  have hL0 := hU.trans hL
  have E : 0 ≤ S.δ * U + γ * (2 * L) := by rarith [S.δ0 * hU, g.nonneg * hL0]
  have hu' := g.absorb hA hU <| least _ (mul_nonneg S.D0.le (add_nonneg hA E)) <|
    integrate_diff hI hk ha hu hd _ E (by
      intro i hi hj
      refine (g.F_lip ..).trans ?_
      rw [add_mul, mul_assoc S.δ, mul_assoc γ]
      refine add_le_add (mul_le_mul_of_nonneg_left (ub i hi) S.δ0.le)
        (mul_le_mul_of_nonneg_left (max_le ((pb i hi).trans ?_) ((xb _ hj).trans ?_)) g.nonneg)
      · change L * _ ≤ 2*L * _
        rarith [hL0 * show 0 < w a k i from w_pos]
      · rw [mul_comm 2 L, mul_assoc L 2, mul_comm 2]
        exact mul_le_mul_of_nonneg_left (Scale.w_add ha) hL0)
  have hl : L ≤ S.C * B := by
    have h1 : A + γ*B ≤ B+B := by rarith [hB, g.one * hB0]
    have h2 := hu'.trans (mul_le_mul_of_nonneg_left h1 (by rarith [S.DL]))
    unfold L Scale.C
    rarith [S.L0 * h2]
  have huu := hu'.trans (mul_le_mul_of_nonneg_right S.C_DL
    (add_nonneg hA (mul_nonneg g.nonneg hB0)))
  exact fun i hi => ⟨(pb i hi).trans (mul_le_mul_of_nonneg_right hl w_pos.le),
    (ub i hi).trans (mul_le_mul_of_nonneg_right huu w_pos.le)⟩

end Good

theorem Sol.du (h : o.Sol I q) (hi : i ∈ I) (hj : i+1 ∈ I) : o.du q i = 0 := by
  rw [Ops.du, h.step hi hj]
  rarith

theorem Sol.dx (h : o.Sol I q) (hi : i ∈ I) (hj : Inner I i) : o.dx I q i = 0 := by
  rw [Ops.dx, ite_eq_left hj, h.side hi hj.1 hj.2, sub_self]

theorem dx_of_not_inner (o : Ops) (q : Track) (hj : ¬Inner I i) : o.dx I q i = (q i).2 := by
  rw [dx, ite_eq_right hj, sub_zero]

theorem Good.stability_sol (g : o.Good K S γ) (hI : I.OrdConnected) (hk : k ∈ I)
    (ha : a ∈ Icc S.η S.σ) (hp : o.Sol I p) (hq : o.Sol I q)
    {A B : ℝ} (hB : A ≤ B)
    (hu : |(p k).1 - (q k).1| ≤ A)
    (hx : ∀ i ∈ I, ¬Inner I i → ‖(p i).2 - (q i).2‖ ≤ B * w a k i) :
    ∀ i ∈ I, ‖p i - q i‖ ≤ S.C * B * w a k i ∧
      |(p i).1 - (q i).1| ≤ S.C * (A + γ*B) * w a k i := by
  have hA := (abs_nonneg _).trans hu
  refine g.stability hI hk ha hB hu (fun i hi hj => ?_) (fun i hi => ?_)
  · rw [hp.du hi hj, hq.du hi hj, sub_self, abs_zero]
    exact mul_nonneg hA w_pos.le
  · by_cases hj : Inner I i
    · rw [hp.dx hi hj, hq.dx hi hj, sub_self, norm_zero]
      exact mul_nonneg (hA.trans hB) w_pos.le
    · rw [dx_of_not_inner _ _ hj, dx_of_not_inner _ _ hj]
      exact hx i hi hj

/-! ## Solving with boundary data -/

/-- Solve at a specified longitude with specified transverse boundary. -/
structure Fits (o : Ops) (I : Set ℤ) (k : ℤ) (z : Q) (q : Track) : Prop where
  sol : o.Sol I q
  at_k : (q k).1 = z.1
  edge {i : ℤ} : i ∈ I → ¬Inner I i → (q i).2 = z.2

variable {s : End} {z z' : Q}

lemma fits_univ_iff : o.Fits univ k z q ↔ o.Sol univ q ∧ (q k).1 = z.1 :=
  ⟨fun h => ⟨h.sol, h.at_k⟩,
    fun h => ⟨h.1, h.2, fun _ hj => (hj ⟨mem_univ _, mem_univ _⟩).elim⟩⟩

lemma inner_tail (hi : i ∈ tail s k) : Inner (tail s k) i ↔ i ≠ k := by
  cases s <;> simp only [Inner, tail, mem_Ici, mem_Iic] at * <;> omega

lemma fits_tail_iff : o.Fits (tail s k) k z q ↔ o.Sol (tail s k) q ∧ q k = z := by
  refine ⟨fun h => ⟨h.sol, Prod.ext h.at_k ?_⟩, ?_⟩
  · exact h.edge (mem_tail ..) (by rw [inner_tail (mem_tail ..)]; simp)
  · rintro ⟨h,rfl⟩
    refine ⟨h, rfl, fun {i} hi hj => ?_⟩
    rw [inner_tail hi, not_ne_iff] at hj
    rw [hj]

lemma ord_tail (s k) : (tail s k).OrdConnected := by
  cases s
  · exact ordConnected_Ici
  · exact ordConnected_Iic

namespace Good
include g

lemma fits_lip (hI : I.OrdConnected) (hk : k ∈ I)
    (hp : o.Fits I k z p) (hq : o.Fits I k z' q) (hi : i ∈ I) :
    ‖p i - q i‖ ≤ S.C * ‖z-z'‖ * w S.η k i := by
  refine (g.stability_sol hI hk S.η_mem hp.sol hq.sol le_rfl ?_ ?_ i hi).1
  · rw [hp.at_k, hq.at_k]
    exact norm_fst_le (z-z')
  · intro j hj hj'
    rw [hp.edge hj hj', hq.edge hj hj']
    exact (norm_snd_le (z-z')).trans
      (le_mul_of_one_le_right (norm_nonneg _) (w_one S.η0.le))

lemma fits_unique (hI : I.OrdConnected) (hk : k ∈ I)
    (hp : o.Fits I k z p) (hq : o.Fits I k z q) (hi : i ∈ I) : p i = q i := by
  simpa [sub_eq_zero] using g.fits_lip hI hk hp hq hi

theorem fits_exists (I k z) : ∃ q, o.Fits I k z q := by
  classical
  -- Longitudinal update toward the anchor k; enforce the equation even outside I.
  let f (i : ℤ) (q : Track) := o.F i (q i, (q (i+1)).2)
  let u (i : ℤ) (q : Track) :=
    if i < k then (q (i+1)).1 - f i q
    else if k < i then (q (i-1)).1 + f (i-1) q
    else z.1
  let x (i : ℤ) (q : Track) :=
    if Inner I i then o.G i (q (i-1), q i, (q (i+1)).2) else z.2
  let H (q : Track) : Track := fun i => (u i q, x i q)
  have Hc : Continuous H := by
    have e i : Continuous (fun q : Track => q i) := continuous_apply i
    have fc i : Continuous (f i) := (g.F_cont _).comp ((e _).prodMk (e _).snd)
    refine continuous_pi fun i => Continuous.prodMk (show Continuous (u i) from ?_)
      (show Continuous (x i) from ?_)
    · unfold u
      split_ifs
      · exact (e _).fst.sub (fc _)
      · exact (e _).fst.add (fc _)
      · exact continuous_const
    · unfold x
      split_ifs
      · exact (g.G_cont _).comp ((e _).prodMk ((e _).prodMk (e _).snd))
      · exact continuous_const
  let r i := max K ‖z‖ + K * steps k i
  have r0 i : max K ‖z‖ ≤ r i :=
    le_add_of_nonneg_right (mul_nonneg g.K0 (abs_nonneg _))
  have rz i := (le_max_right ..).trans (r0 i)
  have rd i j (h : steps k i = steps k j + 1) : r j + K = r i := by
    unfold r
    rw [h]
    rarith
  let T : Set Track := univ.pi fun i => Metric.closedBall 0 (r i)
  have tn : T.Nonempty := ⟨fun _ => z, fun i _ => mem_closedBall_zero_iff.mpr (rz i)⟩
  have hm : MapsTo H T T := by
    intro q hq i _
    have qb j := (norm_fst_le (q j)).trans (mem_closedBall_zero_iff.mp (hq j (mem_univ j)))
    have fb j : |f j q| ≤ K := g.F_bd _ _
    refine mem_closedBall_zero_iff.mpr (max_le (show |u i q| ≤ _ from ?_)
      (show ‖x i q‖ ≤ _ from ?_))
    · unfold u
      split_ifs with hi hi'
      · refine (abs_sub ..).trans ((add_le_add (qb _) (fb _)).trans_eq (rd _ _ ?_))
        simpa using steps_sub (show i+1 ≤ k by omega)
      · refine (abs_add_le ..).trans ((add_le_add (qb _) (fb _)).trans_eq (rd _ _ ?_))
        simpa using steps_add (show k ≤ i-1 by omega)
      · exact (norm_fst_le z).trans (rz i)
    · unfold x
      split_ifs
      · exact (g.G_bd ..).trans ((le_max_left ..).trans (r0 i))
      · exact (norm_snd_le z).trans (rz i)
  obtain ⟨q, _, h⟩ := schauder tn (convex_pi fun _ _ => convex_closedBall ..)
    (isCompact_univ_pi fun _ => isCompact_closedBall ..) Hc.continuousOn hm
  have hu i : (q i).1 = u i q := congrArg Prod.fst (congrFun h.symm i)
  have hx i : (q i).2 = x i q := congrArg Prod.snd (congrFun h.symm i)
  unfold u at hu
  unfold x at hx
  refine ⟨q, ⟨?_, ?_⟩, ?_, fun _ hi => (hx _).trans (ite_eq_right hi)⟩
  · intro i _ _
    by_cases hi : i < k
    · exact (eq_sub_iff_add_eq.mp ((hu _).trans (ite_eq_left hi))).symm
    · have hh := hu (i+1)
      rw [ite_eq_right (by omega), ite_eq_left (by omega), add_sub_cancel_right] at hh
      exact hh
  · intro i _ h₁ h₂
    exact (hx _).trans (ite_eq_left (show Inner I i from ⟨h₁,h₂⟩))
  · simpa using hu k

/-! ## Center and half solutions -/

lemma center_fits (k z) : o.Fits univ k z (o.center k · z.1) :=
  fits_univ_iff.mpr (Classical.epsilon_spec
    ((exists_congr fun _ => fits_univ_iff).mp (g.fits_exists univ k z)))

lemma half_fits (s k z) : o.Fits (tail s k) k z (o.half s k · z) :=
  fits_tail_iff.mpr (Classical.epsilon_spec
    ((exists_congr fun _ => fits_tail_iff).mp (g.fits_exists (tail s k) k z)))

lemma center_sol (k t) : o.Sol univ (o.center k · t) := (g.center_fits k (t,0)).sol
lemma half_sol (s k z) : o.Sol (tail s k) (o.half s k · z) := (g.half_fits s k z).sol

lemma center_self (k t) : (o.center k k t).1 = t := (g.center_fits k (t,0)).at_k
lemma half_self (s k z) : o.half s k k z = z := (fits_tail_iff.mp (g.half_fits s k z)).2

lemma center_bd (k i t) : ‖(o.center k i t).2‖ ≤ K := by
  rw [(g.center_sol k t).side (mem_univ i) (mem_univ _) (mem_univ _)]
  exact g.G_bd ..

lemma center_eq (h : o.Sol univ q) (k i) : o.center k i (q k).1 = q i :=
  g.fits_unique ordConnected_univ (mem_univ k) (g.center_fits k (q k))
    (fits_univ_iff.mpr ⟨h,rfl⟩) (mem_univ i)

lemma center_comp (k i j t) : o.center i j (o.center k i t).1 = o.center k j t :=
  g.center_eq (g.center_sol k t) i j

lemma half_eq (h : o.Sol (tail s k) q) (hi : i ∈ tail s k) :
    o.half s k i (q k) = q i :=
  g.fits_unique (ord_tail s k) (mem_tail ..) (g.half_fits s k (q k))
    (fits_tail_iff.mpr ⟨h,rfl⟩) hi

lemma half_lip (hi : i ∈ tail s k) (z z') :
    ‖o.half s k i z - o.half s k i z'‖ ≤ S.C * ‖z-z'‖ * w S.η k i :=
  g.fits_lip (ord_tail ..) (mem_tail ..) (g.half_fits ..) (g.half_fits ..) hi

lemma center_lip (k i t t') :
    ‖o.center k i t - o.center k i t'‖ ≤ S.C * |t-t'| * w S.η k i := by
  have e : ‖((t,0) : Q) - (t',0)‖ = |t-t'| := by simp [Prod.norm_def]
  rw [← e]
  exact g.fits_lip ordConnected_univ (mem_univ k) (g.center_fits k (t,0))
    (g.center_fits k (t',0)) (mem_univ i)

lemma center_cont (k i) : Continuous (o.center k i) := by
  refine LipschitzWith.continuous
    (K := NNReal.mk (S.C * w S.η k i) (mul_nonneg S.C0.le w_pos.le))
    (LipschitzWith.of_dist_le_mul fun t t' => ?_)
  rw [dist_eq_norm, Real.dist_eq, NNReal.coe_mk, mul_right_comm]
  exact g.center_lip ..

lemma increasing (k i) : StrictMono fun t => (o.center k i t).1 := by
  let f t := (o.center k i t).1
  have he : Function.LeftInverse (fun t => (o.center i k t).1) f := by
    intro t
    change (o.center i k (f t)).1 = t
    unfold f
    rw [g.center_comp, g.center_self]
  have inj : Function.Injective f := Function.LeftInverse.injective he
  refine ((g.center_cont k i).fst.strictMono_of_inj inj).resolve_right (fun h => ?_)
  let B := S.D * K * w S.η k i
  have bd t : |f t - t| ≤ B := by
    refine Scale.integrate ordConnected_univ (mem_univ k) S.η_mem
      (fun j => (o.center k j t).1 - t) ?_ ?_ i (mem_univ i)
    · simpa [g.center_self] using g.K0
    · intro j hj hj'
      rw [(g.center_sol k t).step hj hj', sub_sub_sub_cancel_right, add_sub_cancel_left]
      exact (g.F_bd ..).trans (le_mul_of_one_le_right g.K0 (w_one S.η0.le))
  have hB : 0 ≤ B := (abs_nonneg _).trans (bd 0)
  have hh : f (B+1) < f (-B) := h (by rarith [hB])
  rarith [hh, abs_le.mp (bd (B+1)), abs_le.mp (bd (-B))]

/-! ## Half-line shadowing -/

/-- Match the longitude at some index `j`. -/
lemma shadow_at (hj : j ∈ tail s k) (hi : i ∈ tail s k)
    (hd : steps k i + steps j i = steps j k) (z) :
    let c := (o.center k · (o.labelAt s k j z))
    let B := S.C * ‖z.2 - (c k).2‖ * w (-S.σ) k i
    ‖o.half s k i z - c i‖ ≤ B ∧ |(o.half s k i z).1 - (c i).1| ≤ γ * B := by
  intro c B
  let A := ‖z.2 - (c k).2‖
  have hc : o.Sol (tail s k) c := (g.center_sol ..).mono (subset_univ _)
  have ha : 0 ≤ A * w (-S.σ) j k := mul_nonneg (norm_nonneg _) w_pos.le
  have h₁ : |(o.half s k j z).1 - (c j).1| ≤ 0 := by
    unfold c
    rw [labelAt, g.center_comp, g.center_self, sub_self, abs_zero]
  have h₂ l (hl : l ∈ tail s k) (hl' : ¬Inner (tail s k) l) :
      ‖(o.half s k l z).2 - (c l).2‖ ≤ A * w (-S.σ) j k * w S.σ j l := by
    rw [inner_tail hl, not_ne_iff] at hl'
    rw [hl', g.half_self, mul_assoc]
    unfold w
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  have hh := g.stability_sol (ord_tail ..) hj S.σ_mem (g.half_sol ..) hc ha h₁ h₂ i hi
  have hw : w (-S.σ) k i = w (-S.σ) j k * w S.σ j i := by
    unfold w
    rw [← Real.exp_add, ← hd]
    exact congrArg Real.exp (by rarith)
  have hb : B = S.C * A * (w (-S.σ) j k * w S.σ j i) := by rw [← hw]
  rw [hb]
  exact ⟨hh.1.trans_eq (by rarith), hh.2.trans_eq (by rarith)⟩

omit g in
private lemma steps_sum (s k) {n m : ℕ} (h : n ≤ m) :
    steps k (nth s k n) + steps (nth s k m) (nth s k n) = steps (nth s k m) k := by
  rw [steps_nth, steps_nth_sub _ _ h, steps_comm, steps_nth]
  rarith

lemma labelAt_cauchy (s k z) {n m : ℕ} (hn : n ≤ m) :
    dist (o.labelAt s k (nth s k n) z) (o.labelAt s k (nth s k m) z) ≤
      S.C^2 * γ * (‖z.2‖ + K) * Real.exp ((S.η-S.σ)*n) := by
  let i := nth s k n
  let t := o.labelAt s k (nth s k m) z
  let u := (o.half s k i z).1
  let v := (o.center k i t).1
  have huv : |u-v| ≤ γ * (S.C * (‖z.2‖ + K) * w (-S.σ) k i) := by
    refine (g.shadow_at (nth_mem_tail ..) (nth_mem_tail ..) (steps_sum s k hn) z).2.trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ S.C0.le) w_pos.le) g.nonneg
    exact (norm_sub_le ..).trans (add_le_add le_rfl (g.center_bd ..))
  have he : (o.center i k v).1 = t := by
    unfold v
    rw [g.center_comp, g.center_self]
  change dist (o.center i k u).1 t ≤ _
  rw [← he, Real.dist_eq]
  refine (norm_fst_le (o.center i k u - o.center i k v)).trans ((g.center_lip ..).trans ?_)
  have hw : Real.exp ((S.η-S.σ)*n) = w S.η i k * w (-S.σ) k i := by
    unfold w i
    rw [← Real.exp_add, steps_comm, steps_nth]
    exact congrArg Real.exp (by rarith)
  rw [hw]
  rarith [huv * S.C0 * show 0 < w S.η i k from w_pos]

omit g in
lemma label_rate (S : Scale) (D : ℝ) :
    Tendsto (fun n : ℕ => D * Real.exp ((S.η-S.σ)*n)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (sub_neg.mpr S.η_lt))
  simpa only [mul_zero, Function.comp_apply] using h.const_mul D

theorem labelAt_tendsto (s k z) :
    Tendsto (fun n => o.labelAt s k (nth s k n) z) atTop (𝓝 (o.label s k z)) := by
  have h : CauchySeq (fun n => o.labelAt s k (nth s k n) z) := by
    refine cauchySeq_of_le_tendsto_0 _ (fun n m N hn hm => ?_)
      (label_rate S (2*(S.C^2 * γ * (‖z.2‖ + K))))
    refine (dist_triangle _ (o.labelAt s k (nth s k N) z) _).trans ?_
    rw [dist_comm (o.labelAt s k (nth s k n) z)]
    exact (add_le_add (g.labelAt_cauchy s k z hn)
      (g.labelAt_cauchy s k z hm)).trans_eq (by rw [mul_assoc 2, two_mul])
  obtain ⟨_, ht⟩ := cauchySeq_tendsto_of_complete h
  rw [label, ht.limUnder_eq]
  exact ht

lemma labelAt_error (s k z n) :
    dist (o.labelAt s k (nth s k n) z) (o.label s k z) ≤
      S.C^2 * γ * (‖z.2‖ + K) * Real.exp ((S.η-S.σ)*n) :=
  le_of_tendsto (tendsto_const_nhds.dist (g.labelAt_tendsto ..))
    ((eventually_ge_atTop n).mono fun _ hn => g.labelAt_cauchy _ _ _ hn)

theorem shadow (hi : i ∈ tail s k) (z) :
    let c := (o.center k · (o.label s k z))
    let B := 4*S.C * ‖z.2 - (c k).2‖ * w (-S.σ) k i
    ‖o.half s k i z - c i‖ ≤ B ∧ |(o.half s k i z).1 - (c i).1| ≤ γ * B := by
  have h n (hn : steps k i + steps (nth s k n) i = steps (nth s k n) k) :=
    g.shadow_at (nth_mem_tail ..) hi hn z
  have hd : ∀ᶠ n in atTop, steps k i + steps (nth s k n) i = steps (nth s k n) k := by
    obtain ⟨m,rfl⟩ := exists_nth hi
    exact (eventually_ge_atTop m).mono (fun _ hn => steps_sum s k hn)
  have tc j := (g.center_cont k j).continuousAt.tendsto.comp (g.labelAt_tendsto s k z)
  have tb := (((tc k).snd_nhds.const_sub z.2).norm.const_mul S.C).mul_const (w (-S.σ) k i)
  have h₁ := le_of_tendsto_of_tendsto (((tc i).const_sub (o.half s k i z)).norm)
    tb (hd.mono fun n hn => (h n hn).1)
  have h₂ := le_of_tendsto_of_tendsto (((tc i).fst_nhds.const_sub (o.half s k i z).1).abs)
    (tb.const_mul γ) (hd.mono fun n hn => (h n hn).2)
  have b : ∀ x : V 2, S.C * ‖x‖ * w (-S.σ) k i ≤ 4*S.C * ‖x‖ * w (-S.σ) k i :=
    fun x => by rarith [S.C0 * norm_nonneg x * show 0 < w (-S.σ) k i from w_pos]
  exact ⟨h₁.trans (b _), h₂.trans (mul_le_mul_of_nonneg_left (b _) g.nonneg)⟩

/-- On a finite interval match at a midpoint. -/
lemma shadow_fin {l r : ℤ} (hr : l ≤ r) (h : o.Sol (Icc l r) q) :
    ∃ t, ∀ i ∈ Icc l r,
      |(q i).1 - (o.center l i t).1| ≤ γ * (4*S.C) * (max ‖(q l).2‖ ‖(q r).2‖ + K) := by
  let m := (l+r)/2
  have hm : m ∈ Icc l r := by unfold m; exact ⟨by omega, by omega⟩
  let Z := max ‖(q l).2‖ ‖(q r).2‖ + K
  have hZ : 0 ≤ Z := add_nonneg ((norm_nonneg _).trans (le_max_left ..)) g.K0
  have wl := w_pos (a := S.σ) (k := m) (i := l)
  have wr : w S.σ m l ≤ w S.σ m r := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ S.pos.le)
    unfold steps
    exact_mod_cast (show |l-m| ≤ |r-m| by unfold m abs; omega)
  refine ⟨(o.center m l (q m).1).1, fun i hi => ?_⟩
  rw [g.center_comp]
  have hw : w S.σ m i ≤ w S.σ m l * 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left S.slow wl.le)
    unfold w
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ht : steps m i ≤ steps m l + 1 := by
      obtain ⟨_,_⟩ := hi
      unfold steps
      exact_mod_cast (show |i-m| ≤ |l-m| + 1 by unfold m abs; omega)
    rarith [ht * S.pos]
  let B := Z / w S.σ m l
  have hB : 0 ≤ B := div_nonneg hZ wl.le
  have hwB : B * w S.σ m i ≤ 2*Z := by
    rw [mul_comm 2]
    refine (mul_le_mul_of_nonneg_left hw hB).trans_eq ?_
    rw [← mul_assoc, div_mul_cancel₀ _ wl.ne']
  let c := (o.center m · (q m).1)
  have hu : |(q m).1 - (c m).1| ≤ 0 := by
    unfold c; rw [g.center_self, sub_self, abs_zero]
  have hx j (hj : j ∈ Icc l r) (hj' : ¬Inner (Icc l r) j) :
      ‖(q j).2 - (c j).2‖ ≤ B * w S.σ m j := by
    have he : Z = B * w S.σ m l := (div_mul_cancel₀ _ wl.ne').symm
    unfold Z at he
    refine (norm_sub_le ..).trans ?_
    simp only [Inner, mem_Icc] at hj hj'
    rcases (by omega : j = l ∨ j = r) with rfl | rfl
    · exact (add_le_add (le_max_left ..) (g.center_bd ..)).trans_eq he
    · exact ((add_le_add (le_max_right ..) (g.center_bd ..)).trans_eq he).trans
        (mul_le_mul_of_nonneg_left wr hB)
  have hc : o.Sol (Icc l r) c := (g.center_sol ..).mono (subset_univ _)
  refine (g.stability_sol ordConnected_Icc hm S.σ_mem h hc hB hu hx i hi).2.trans ?_
  change _ ≤ γ * _ * Z
  rarith [hwB * S.C0 * g.nonneg, hZ * S.C0 * g.nonneg]

theorem core : o.Core K (4*S.C) S.σ γ where
  center_cont := g.center_cont
  labelAt_tendsto := g.labelAt_tendsto
  center_sol := g.center_sol
  center_self := g.center_self
  center_eq := g.center_eq
  increasing := g.increasing
  center_bd := g.center_bd
  center_lip hi t t' := (g.center_lip ..).trans (by
    rarith [Scale.w_two S.η_mem hi * S.C0 * abs_nonneg (t-t')])
  half_sol := g.half_sol
  half_self := g.half_self
  half_eq h _ hi := g.half_eq h hi
  half_lip h hi z z' := (g.half_lip h ..).trans (by
    rarith [Scale.w_two S.η_mem hi * S.C0 * norm_nonneg (z-z')])
  shadow := g.shadow
  shadow_fin := g.shadow_fin

end Good

/-! ## Base convergence -/

variable {ι : Type} {l : Filter ι} {O : ι → Ops}

private lemma uniform_w {f : ι → ℤ → ℝ} (hf : ∀ i, Tendsto (f · i) l (𝓝 0))
    {M : ℝ} (hM : ∀ᶠ j in l, ∀ i, f j i ≤ M) (ha : 0 < a) (k : ℤ) {b} (hb : 0 < b) :
    ∀ᶠ j in l, ∀ i, f j i ≤ b * w a k i := by
  obtain ⟨n, hn⟩ := exists_int_gt (M / (b * a))
  have ef : ∀ᶠ j in l, ∀ i ∈ Icc (k-n) (k+n), f j i ≤ b * w a k i :=
    (eventually_all_finite (finite_Icc ..)).mpr fun i _ =>
      (hf i).eventually (ge_mem_nhds (mul_pos hb w_pos))
  filter_upwards [hM, ef] with j hM' hj i
  by_cases h : i ∈ Icc (k-n) (k+n)
  · exact hj i h
  have ht : n ≤ steps k i := by
    unfold steps
    rw [mem_Icc] at h
    exact_mod_cast (show n ≤ |i-k| by unfold abs; omega)
  rw [div_lt_iff₀ (mul_pos hb ha)] at hn
  unfold w
  rarith [hM' i, hn, ht * hb * ha, Real.add_one_le_exp (a * steps k i) * hb, hb]

structure Varies (l : Filter ι) (O : ι → Ops) (o : Ops) (K : ℝ) (S : Scale) (γ : ℝ) : Prop where
  good : o.Good K S γ
  ev : ∀ᶠ j in l, (O j).Good K S γ
  F (i : ℤ) (p : Edge) : Tendsto (fun j => (O j).F i p) l (𝓝 (o.F i p))
  G (i : ℤ) (p : Q × Edge) : Tendsto (fun j => (O j).G i p) l (𝓝 (o.G i p))

namespace Varies
variable (h : Varies l O o K S γ)
include h

lemma fits (hI : I.OrdConnected) (hk : k ∈ I)
    {Z : ι → Q} (hz : Tendsto Z l (𝓝 z)) {P : ι → Track}
    (hp : ∀ᶠ j in l, (O j).Fits I k (Z j) (P j)) (hq : o.Fits I k z q)
    (hi : i ∈ I) : Tendsto (fun j => P j i) l (𝓝 (q i)) := by
  let e i := (q i, (q (i+1)).2)
  let t i := (q (i-1), e i)
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨b,hb,hb'⟩ := exists_between (div_pos hε (mul_pos S.C0 (show 0 < w S.η k i from w_pos)))
  rw [lt_div_iff₀ (mul_pos S.C0 w_pos), mul_left_comm, ← mul_assoc] at hb'
  have ez : ∀ᶠ j in l, dist (Z j) z < b := Metric.tendsto_nhds.mp hz b hb
  have ef : ∀ᶠ j in l, ∀ i, dist ((O j).F i (e i)) (o.F i (e i)) ≤ b * w S.η k i := by
    refine uniform_w ?_ (M := K+K) ?_ S.η0 k hb
    · intro i
      exact tendsto_iff_dist_tendsto_zero.mp (h.F ..)
    · filter_upwards [h.ev] with j gj i
      rw [Real.dist_eq]
      exact (abs_sub ..).trans (add_le_add (gj.F_bd ..) (h.good.F_bd ..))
  have eg : ∀ᶠ j in l, ∀ i, dist ((O j).G i (t i)) (o.G i (t i)) ≤ b * w S.η k i := by
    refine uniform_w ?_ (M := K+K) ?_ S.η0 k hb
    · intro i
      exact tendsto_iff_dist_tendsto_zero.mp (h.G ..)
    · filter_upwards [h.ev] with j gj i
      rw [dist_eq_norm]
      exact (norm_sub_le ..).trans (add_le_add (gj.G_bd ..) (h.good.G_bd ..))
  filter_upwards [ez, ef, eg, hp, h.ev] with j hzj hfj hgj hpj gj
  rw [dist_eq_norm] at hzj ⊢
  refine (gj.stability hI hk S.η_mem le_rfl ?_ ?_ ?_ i hi).1.trans_lt hb'
  · rw [hpj.at_k, hq.at_k]
    exact (norm_fst_le _).trans hzj.le
  · intro m hm hm'
    rw [hpj.sol.du hm hm', du, hq.sol.step hm hm', add_sub_cancel_left,
      zero_sub, neg_sub]
    exact hfj m
  · intro m hm
    by_cases he : Inner I m
    · rw [hpj.sol.dx hm he, dx, ite_eq_left he, hq.sol.side hm he.1 he.2, zero_sub, neg_sub]
      exact hgj m
    · rw [dx_of_not_inner _ _ he, dx_of_not_inner _ _ he, hpj.edge hm he, hq.edge hm he]
      exact (norm_snd_le _).trans (hzj.le.trans
        (le_mul_of_one_le_right hb.le (w_one S.η0.le)))

theorem center (k i) {T : ι → ℝ} {t} (ht : Tendsto T l (𝓝 t)) :
    Tendsto (fun j => (O j).center k i (T j)) l (𝓝 (o.center k i t)) :=
  h.fits (P := fun j i => (O j).center k i (T j)) ordConnected_univ (mem_univ k)
    (ht.prodMk_nhds tendsto_const_nhds)
    (h.ev.mono fun j gj => gj.center_fits k (T j,0)) (h.good.center_fits k (t,0)) (mem_univ i)

theorem half (hi : i ∈ tail s k) {Z : ι → Q} (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun j => (O j).half s k i (Z j)) l (𝓝 (o.half s k i z)) :=
  h.fits (P := fun j i => (O j).half s k i (Z j)) (ord_tail ..) (mem_tail ..) hz
    (h.ev.mono fun _ gj => gj.half_fits ..) (h.good.half_fits ..) hi

theorem label (s k) {Z : ι → Q} (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun j => (O j).label s k (Z j)) l (𝓝 (o.label s k z)) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have h3 : 0 < ε/3 := by rarith [hε]
  obtain ⟨n, hn⟩ := ((Good.label_rate S (S.C^2 * γ * (‖z.2‖ + K))).eventually
    (gt_mem_nhds h3)).exists
  have hh : Tendsto (fun j => (O j).labelAt s k (nth s k n) (Z j)) l
      (𝓝 (o.labelAt s k (nth s k n) z)) :=
    (h.center _ _ (h.half (nth_mem_tail ..) hz).fst_nhds).fst_nhds
  have e : ∀ᶠ j in l,
      S.C^2 * γ * (‖(Z j).2‖ + K) * Real.exp ((S.η-S.σ)*n) < ε/3 :=
    ((((hz.snd_nhds.norm.add_const _).const_mul _).mul_const _).eventually (gt_mem_nhds hn))
  filter_upwards [h.ev, e, Metric.tendsto_nhds.mp hh _ h3] with j gj he ht
  refine (dist_triangle4 _ ((O j).labelAt s k (nth s k n) (Z j))
    (o.labelAt s k (nth s k n) z) _).trans_lt ?_
  rw [dist_comm ((O j).label ..)]
  rarith [(gj.labelAt_error s k (Z j) n).trans_lt he, ht,
    (h.good.labelAt_error s k z n).trans_lt hn]

end Varies

/-! ## Verifying stability -/

lemma dx_le {A B : ℝ} (hd : ‖o.dx I p i - o.dx I q i‖ ≤ A) (hB : 0 ≤ B)
    (hg : Inner I i →
      ‖o.G i (p (i-1), p i, (p (i+1)).2) - o.G i (q (i-1), q i, (q (i+1)).2)‖ ≤ B) :
    ‖(p i).2 - (q i).2‖ ≤ A + B := by
  unfold dx at hd
  split_ifs at hd with he
  · rw [sub_sub_sub_comm] at hd
    exact (norm_le_norm_sub_add ..).trans (add_le_add hd (hg he))
  · rw [sub_zero, sub_zero] at hd
    exact hd.trans (le_add_of_nonneg_right hB)

lemma least_transverse (hg : ∀ i z, ‖o.G i z‖ ≤ K) (ha : 0 ≤ a)
    {Z} (hZ : 0 ≤ Z)
    (hd : ∀ i ∈ I, ‖o.dx I p i - o.dx I q i‖ ≤ Z * w a k i) :
    ∃ X : ℝ, 0 ≤ X ∧ (∀ i ∈ I, ‖(p i).2 - (q i).2‖ ≤ X * w a k i) ∧
      ∀ V, 0 ≤ V → (∀ i ∈ I, ‖(p i).2 - (q i).2‖ ≤ V * w a k i) → X ≤ V := by
  have hK := (norm_nonneg _).trans (hg 0 0)
  have hB := add_nonneg hK hK
  refine least_bound _ (add_nonneg hZ hB) fun i hi =>
    (dx_le (hd i hi) hB fun _ => (norm_sub_le ..).trans (add_le_add (hg ..) (hg ..))).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right hB (w_one ha))

namespace Strong

theorem xStable {δ} (h : o.Strong K δ γ) (hK : 1 ≤ K) (hL : 8*K ≤ S.L) : o.XStable S := by
  intro J k _ _ a ha Z hZ p q hu hd
  obtain ⟨X, hX, xb, least⟩ := least_transverse h.G_bd (S.rate_pos ha).le hZ hd
  have k0 : 0 ≤ K := zero_le_one.trans hK
  let B := K * (Z*2) + (1/8) * ((Z+X)*2)
  have hB : 0 ≤ B := by unfold B; positivity
  suffices est : X ≤ Z + B by
    have x : X ≤ S.L * Z := by
      unfold B at est
      rarith [est, hK * hZ, hL * hZ, hZ]
    exact fun i hi => (xb i hi).trans (mul_le_mul_of_nonneg_right x w_pos.le)
  refine least _ (add_nonneg hZ hB) fun i hi => ?_
  rw [add_mul]
  refine dx_le (hd i hi) (mul_nonneg hB w_pos.le) (fun he => ?_)
  have w0 : 0 < w a k i := w_pos
  have hw : w a k i ≤ w a k i * 2 := by rarith [w0]
  have pb j (hj : j ∈ J) (hj' : w a k j ≤ w a k i * 2) :
      ‖p j - q j‖ ≤ (Z+X) * (w a k i * 2) :=
    max_le
      ((hu j hj).trans (mul_le_mul (le_add_of_nonneg_right hX) hj' w_pos.le (add_nonneg hZ hX)))
      ((xb j hj).trans (mul_le_mul (le_add_of_nonneg_left hZ) hj' w_pos.le (add_nonneg hZ hX)))
  have e : B * w a k i = K * (Z * (w a k i * 2)) + (1/8) * ((Z+X) * (w a k i * 2)) := by
    unfold B; rarith
  rw [e]
  refine (h.G_lip ..).trans (add_le_add
    (mul_le_mul_of_nonneg_left (max_le ?_ ?_) k0)
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  · exact (hu _ he.1).trans (mul_le_mul_of_nonneg_left (Scale.w_sub ha) hZ)
  · exact (hu _ hi).trans (mul_le_mul_of_nonneg_left hw hZ)
  · exact max_le (pb _ he.1 (Scale.w_sub ha)) (max_le (pb i hi hw)
      ((norm_snd_le (p (i+1) - q (i+1))).trans (pb _ he.2 (Scale.w_add ha))))

/-- Strong regime implies the hypotheses of the basic theory. -/
theorem good (h : o.Strong K S.δ γ) (hK : 1 ≤ K) (hL : 8*K ≤ S.L) :
    o.Good K S γ := by
  refine ⟨h.nonneg, h.small, h.F_bd, h.G_bd, h.F_lip, ?_, ?_, h.xStable hK hL⟩
  · intro i
    refine LipschitzWith.continuous (K := NNReal.mk (S.δ + γ) (add_nonneg S.δ0.le h.nonneg))
      (LipschitzWith.of_dist_le_mul fun p q => ?_)
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_mk, add_mul]
    exact (h.F_lip ..).trans (add_le_add (mul_le_mul_of_nonneg_left
      ((norm_fst_le _).trans (norm_fst_le (p-q))) S.δ0.le) le_rfl)
  · intro i
    refine LipschitzWith.continuous (K := NNReal.mk (K + 1/8) (by rarith [hK]))
      (LipschitzWith.of_dist_le_mul fun p q => ?_)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mk, add_mul]
    exact (h.G_lip ..).trans (add_le_add (mul_le_mul_of_nonneg_left
      (max_le
        ((norm_fst_le _).trans (norm_fst_le (p-q)))
        ((norm_fst_le _).trans ((norm_fst_le _).trans (norm_snd_le (p-q)))))
      (zero_le_one.trans hK)) le_rfl)

end Strong
end Ops

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Recur
