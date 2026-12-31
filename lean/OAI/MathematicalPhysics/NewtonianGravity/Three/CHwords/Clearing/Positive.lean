module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Clearing.Layer
import OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Clearing.High

noncomputable section

/-!
## Positive characters

Tools for the clearing proof. Let `P` be a submonoid of a rational BCH
group. Take a Lie subalgebra `U` in which we can find logs of denominators
for `P` (property `Clears`). Suppose the signed subgroup is full,
and consider subspaces of finite codimension in the Lie algebra.

* `separation`: one can cut down `U` to a subspace `V` containing the
  brackets, preserving the clearing property, as long as there are no
  nonzero characters of the quotient nonnegative on the positives in `U`.
* `extension`: in the other direction, if a subspace of such a quotient
  corresponds to a space with clearing, nonnegative characters on that
  subspace can be extended.

Both follow easily by induction over one-dimensional steps and the fact
that two numbers of opposite signs can be cancelled by positive integer
multipliers (thanks to rationality). Also we show that padding allows the
action on nonnegative characters.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Clearing

open BCH LinearMap

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
  {U V W Z : Submodule ℚ L}

/-- The additive step `U/V`. -/
structure Step (U V : Submodule ℚ L) : Prop where
  le : V ≤ U
  lie : ∀ {x y}, x ∈ U → y ∈ U → ⁅x, y⁆ ∈ V

namespace Step
variable (h : Step U V)
include h

theorem narrow (a : V ≤ W) (b : W ≤ U) : Step W V :=
  ⟨a, fun x y => h.lie (b x) (b y)⟩

variable [LieRing.IsNilpotent L] {x y : G L}

theorem error (hx : x.log ∈ U) (hy : y.log ∈ U) :
    (x * y).log - (x.log + y.log) ∈ V := by
  rw [log_mul (classLE_bound L)]
  have hl : ∀ z ∈ [x.log, y.log], z ∈ U := by simp [hx, hy]
  simpa using trunc_tail_mem (xs := [x.log, y.log]) (bound_pos L)
    (fun _ s _ t => h.lie (hl _ s) (hl _ t))
    (fun _ s _ t => h.lie (hl _ s) (h.le t))

theorem closed (hx : x.log ∈ U) (hy : y.log ∈ U) : (x * y).log ∈ U :=
  (U.sub_mem_iff_left (U.add_mem hx hy)).mp (h.le (h.error hx hy))

theorem character {M : Type*} [AddCommGroup M] [Module ℚ M] {f : L →ₗ[ℚ] M}
    (fv : V ≤ ker f) (hx : x.log ∈ U) (hy : y.log ∈ U) :
    f (x * y).log = f x.log + f y.log := by
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  exact fv (h.error hx hy)

end Step

variable [LieRing.IsNilpotent L] {P : Submonoid (G L)}
  {ℓ : L →ₗ[ℚ] ℝ} {f : L ≃ₗ⁅ℚ⁆ L}

structure Positive (P : Submonoid (G L)) (U V : Submodule ℚ L)
    (ℓ : L →ₗ[ℚ] ℝ) : Prop where
  vanishes : V ≤ ker ℓ
  nonneg : ∀ x ∈ P, x.log ∈ U → 0 ≤ ℓ x.log

theorem power {x : G L} (hx : x.log ∈ U) (n : ℕ) : (x ^ n).log ∈ U :=
  log_pow x n ▸ nsmul_mem hx n

/-- A character that vanishes on the positives vanishes on all of `U`. -/
theorem annihilate (h : Step U V) (full : Full (signed P)) (clear : Clears P U)
    (lv : V ≤ ker ℓ) (lp : ∀ x ∈ P, x.log ∈ U → ℓ x.log = 0) :
    U ≤ ker ℓ := by
  intro x hx
  obtain ⟨n, hn, gn⟩ := full.exists_pow (exp x)
  obtain ⟨a, ha, ax, pa⟩ := clear.left _ gn
  have ux := power (x := exp x) hx n
  have e := lp _ pa (h.closed ax ux)
  rw [h.character lv ax ux, lp a ha ax, zero_add, log_pow, log_exp,
    map_nsmul, nsmul_eq_mul, mul_eq_zero] at e
  exact e.resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-! ## Padded automorphisms -/

theorem arch {a b : ℝ} (h : ∀ n : ℕ, 0 ≤ a + n • b) : 0 ≤ b := by
  by_contra! hn
  obtain ⟨n, k⟩ := exists_nat_gt (a / (-b))
  rw [div_lt_iff₀ (neg_pos.mpr hn), mul_neg, ← nsmul_eq_mul, lt_neg_iff_add_neg] at k
  exact k.not_ge (h n)

/-- Padded symmetry preserving both spaces in the step. -/
structure Symmetry (P : Submonoid (G L)) (U V : Submodule ℚ L)
    (f : L ≃ₗ⁅ℚ⁆ L) : Prop where
  pad : Padded P f
  top : ∀ x ∈ U, f x ∈ U
  bot : ∀ x ∈ V, f x ∈ V

theorem Positive.compose (p : Positive P U V ℓ) (h : Step U V) (clear : Clears P U)
    (s : Symmetry P U V f) :
    Positive P U V (ℓ.comp f.toLieHom.toLinearMap) := by
  refine ⟨fun _ hx => p.vanishes (s.bot _ hx), fun x hx ux => ?_⟩
  obtain ⟨a, _, b, _, ua, ub, hp⟩ := s.pad.adjust clear
  refine arch (a := ℓ a.log + ℓ b.log) (fun n => ?_)
  have unm : (mapEquiv f (x ^ n)).log ∈ U := s.top _ (power ux n)
  have r := p.nonneg _ (hp _ (P.pow_mem hx n)) (h.closed (h.closed ua unm) ub)
  rw [h.character p.vanishes (h.closed ua unm) ub, h.character p.vanishes ua unm,
    map_pow, log_pow, map_nsmul, add_right_comm] at r
  exact r

theorem Positive.orbit (p : Positive P U V ℓ) (h : Step U V) (clear : Clears P U)
    (s : Symmetry P U V f) {x : G L} (hx : x ∈ P) (ux : x.log ∈ U) (n : ℕ) :
    0 ≤ ℓ (f^[n] x.log) := by
  induction n generalizing ℓ with
  | zero => exact p.nonneg _ hx ux
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih (p.compose h clear s)

/-- Translation along a line, modulo `V`. -/
theorem Positive.slope (p : Positive P U V ℓ) (h : Step U V) (clear : Clears P U)
    (s : Symmetry P U V f) {x : G L} (hx : x ∈ P) (ux : x.log ∈ U) {y : L}
    (a : f x.log - x.log - y ∈ V) (b : f y - y ∈ V) : 0 ≤ ℓ y := by
  have bound (n : ℕ) : 0 ≤ ℓ x.log + n • ℓ y := by
    induction n generalizing ℓ with
    | zero => rw [zero_smul, add_zero]; exact p.nonneg _ hx ux
    | succ n ih =>
      have m := p.vanishes a
      have k := p.vanishes b
      rw [mem_ker, map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add'] at m
      rw [mem_ker, map_sub, sub_eq_zero] at k
      rw [succ_nsmul', ← add_assoc, ← m, ← k]
      exact ih (p.compose h clear s)
  exact arch bound

/-- Along a shear action a positive character must be constant: otherwise
its values along the powered action could not stay nonnegative. -/
theorem Positive.shear (p : Positive P U V ℓ) (h : Step U V) (clear : Clears P U)
    (full : Full (signed P))
    (s : Symmetry P U V f) (s' : Symmetry P U V f.symm)
    (square : ∀ x, f (f x - x) - (f x - x) ∈ V) :
    ∀ x ∈ U, ℓ (f x - x) = 0 := by
  let δ := ℓ.comp (f.toLieHom.toLinearMap - LinearMap.id)
  suffices U ≤ ker δ from this
  apply annihilate h full clear
  · exact fun x hx => p.vanishes (V.sub_mem (s.bot x hx) hx)
  · intro x hx ux
    let y := f x.log - x.log
    have a : f.symm x.log - x.log - (-y) ∈ V := by
      have m := s'.bot _ (square x.log)
      rw [map_sub, LieEquiv.symm_apply_apply, map_sub, LieEquiv.symm_apply_apply] at m
      rwa [sub_neg_eq_add, add_comm, ← neg_sub x.log, ← sub_eq_add_neg]
    have b : f.symm (-y) - (-y) ∈ V := by
      have m := s'.bot _ (square x.log)
      rw [map_sub, LieEquiv.symm_apply_apply] at m
      rwa [map_neg, neg_sub_neg]
    change ℓ (f x.log - x.log) = 0
    exact le_antisymm
      (show ℓ y ≤ 0 by rw [← neg_nonneg, ← map_neg]; exact p.slope h clear s' hx ux a b)
      (p.slope h clear s hx ux (by rw [sub_self]; exact V.zero_mem) (square x.log))

/-! ## Taking one hyperplane at a time -/

omit [LieRing.IsNilpotent L] in
theorem cuts [Module.Finite ℚ (L ⧸ Z)] (vu : Z ≤ U) (mot : Submodule ℚ L → Prop)
    (base : mot Z)
    (step : ∀ W, Z ≤ W → W ≤ U → ∀ k : L →ₗ[ℚ] ℚ, Z ≤ ker k → ¬ W ≤ ker k →
      mot (W ⊓ ker k) → mot W) :
    mot U := by
  let b := Module.finBasis ℚ (L ⧸ Z)
  let c (i) := (b.coord i).comp Z.mkQ
  have ind (s : Finset _) (W : Submodule ℚ L) (vw : Z ≤ W) (wu : W ≤ U)
      (det : ∀ x ∈ W, (∀ i ∈ s, c i x = 0) → x ∈ Z) : mot W := by
    induction s using Finset.induction_on generalizing W with
    | empty =>
      have wv : W ≤ Z := fun x hx => det x hx (fun i h => (Finset.notMem_empty i h).elim)
      rwa [le_antisymm wv vw]
    | @insert i s _ ih =>
      have vk : Z ≤ ker (c i) := by
        intro x hx
        have e : Z.mkQ x = 0 := by rw [← mem_ker, Submodule.ker_mkQ]; exact hx
        change b.coord i (Z.mkQ x) = 0
        rw [e, map_zero]
      have m : mot (W ⊓ ker (c i)) :=
        ih _ (le_inf vw vk) (inf_le_left.trans wu) (fun x hx k => det x hx.1 (by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | h
          · exact hx.2
          · exact k j h))
      by_cases h : W ≤ ker (c i)
      · rwa [inf_eq_left.mpr h] at m
      · exact step W vw wu _ vk h m
  refine ind Finset.univ U vu le_rfl ?_
  intro x _ hx
  rw [← Z.ker_mkQ, mem_ker]
  exact b.ext_elem fun i => by rw [map_zero]; exact hx i (Finset.mem_univ i)

structure Signs (P : Submonoid (G L)) (U : Submodule ℚ L) (k : L →ₗ[ℚ] ℚ) : Prop where
  pos : ∃ x ∈ P, x.log ∈ U ∧ 0 < k x.log
  neg : ∃ x ∈ P, x.log ∈ U ∧ k x.log < 0

theorem cancel {a b : ℚ} (ha : 0 < a) (hb : b < 0) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m • a + n • b = 0 := by
  let r := -b / a
  have h : 0 < r := div_pos (neg_pos.mpr hb) ha
  have p : 0 < r.num := Rat.num_pos.mpr h
  refine ⟨r.num.toNat, r.den, Int.pos_iff_toNat_pos.mp p, r.den_pos, ?_⟩
  rw [nsmul_eq_mul, nsmul_eq_mul, ← Int.cast_natCast, Int.toNat_of_nonneg p.le,
    ← Rat.den_mul_eq_num, mul_assoc, show r * a = -b from div_mul_cancel₀ _ ha.ne',
    mul_neg, neg_add_cancel]

variable {k : L →ₗ[ℚ] ℚ}

theorem Signs.correct (s : Signs P U k) (h : Step U V) (vk : V ≤ ker k)
    {x : G L} (hx : x ∈ P) (ux : x.log ∈ U) :
    ∃ y ∈ P, y.log ∈ U ∧ k x.log + k y.log = 0 := by
  have aux : ∃ y ∈ P, y.log ∈ U ∧ ∃ m n : ℕ, 0 < m ∧ m • k x.log + n • k y.log = 0 := by
    rcases lt_trichotomy 0 (k x.log) with p | p | p
    · obtain ⟨y, hy, uy, py⟩ := s.neg
      obtain ⟨m, n, hm, _, e⟩ := cancel p py
      exact ⟨y, hy, uy, m, n, hm, e⟩
    · exact ⟨x, hx, ux, 1, 0, Nat.zero_lt_one, by rw [zero_smul, add_zero, one_smul, ← p]⟩
    · obtain ⟨y, hy, uy, py⟩ := s.pos
      obtain ⟨n, m, _, hm, e⟩ := cancel py p
      exact ⟨y, hy, uy, m, n, hm, (add_comm ..).trans e⟩
  obtain ⟨y, hy, uy, _ | m, n, hm, e⟩ := aux
  · exact (Nat.lt_irrefl 0 hm).elim
  refine ⟨_, P.mul_mem (P.pow_mem hx m) (P.pow_mem hy n), h.closed (power ux m) (power uy n), ?_⟩
  rwa [h.character vk (power ux m) (power uy n), log_pow, log_pow, map_nsmul, map_nsmul,
    ← add_assoc, ← succ_nsmul']

theorem Signs.clears (s : Signs P U k) (h : Step U V) (vk : V ≤ ker k)
    (c : Clears P U) : Clears P (U ⊓ ker k) where
  left x hx := by
    obtain ⟨a, ha, ua, xa⟩ := c.left x hx
    obtain ⟨y, hy, uy, e⟩ := s.correct h vk ha ua
    exact ⟨_, P.mul_mem hy ha,
      ⟨h.closed uy ua, (h.character vk uy ua).trans ((add_comm ..).trans e)⟩,
      by rw [mul_assoc]; exact P.mul_mem hy xa⟩
  right x hx := by
    obtain ⟨a, ha, ua, xa⟩ := c.right x hx
    obtain ⟨y, hy, uy, e⟩ := s.correct h vk ha ua
    exact ⟨_, P.mul_mem ha hy,
      ⟨h.closed ua uy, (h.character vk ua uy).trans e⟩,
      by rw [← mul_assoc]; exact P.mul_mem xa hy⟩

theorem signs_of_clears (h : Step U V) (vk : V ≤ ker k)
    (full : Full (signed P)) (c : Clears P (U ⊓ ker k)) (ne : ¬ U ≤ ker k) :
    Signs P U k := by
  obtain ⟨x, ux, nx⟩ := Set.not_subset.mp ne
  have hit (r : ℚ) : ∃ a ∈ P, a.log ∈ U ∧ ∃ b : ℚ, 0 < b ∧ k a.log = b * r := by
    let y := (r / k x) • x
    have ky : k y = r := (map_smul k _ _).trans (div_mul_cancel₀ _ nx)
    obtain ⟨n, hn, yn⟩ := full.exists_pow (exp y)
    obtain ⟨a, _, ⟨ua, ka⟩, pa⟩ := c.left _ yn
    have uy : (exp y ^ n).log ∈ U := power (U.smul_mem _ ux) n
    refine ⟨_, pa, h.closed ua uy, _, Nat.cast_pos.mpr hn, ?_⟩
    rw [h.character vk ua uy, show k a.log = 0 from ka,
      zero_add, log_pow, log_exp, map_nsmul, ky, nsmul_eq_mul]
  constructor
  · obtain ⟨_, ha, ua, _, hb, e⟩ := hit 1
    exact ⟨_, ha, ua, by rwa [e, mul_one]⟩
  · obtain ⟨_, ha, ua, _, hb, e⟩ := hit (-1)
    exact ⟨_, ha, ua, by rwa [e, mul_neg_one, neg_lt_zero]⟩

/-! ### One-dimensional positive extension -/

def adjust (ℓ : L →ₗ[ℚ] ℝ) (k : L →ₗ[ℚ] ℚ) (c : ℝ) : L →ₗ[ℚ] ℝ :=
  ℓ - k.smulRight c

omit [LieRing.IsNilpotent L] in
theorem agree (ℓ : L →ₗ[ℚ] ℝ) (c : ℝ) {x : L} (z : k x = 0) :
    adjust ℓ k c x = ℓ x := by
  change ℓ x - k x • c = _
  rw [z, zero_smul, sub_zero]

omit [LieRing.IsNilpotent L] in
theorem sat (x : L) (c : ℝ) :
    0 ≤ adjust ℓ k c x ↔ c * ↑(k x) ≤ ℓ x := by
  change 0 ≤ ℓ x - k x • c ↔ _
  rw [sub_nonneg, Rat.smul_def, mul_comm]

theorem slope_le (h : Step U V) (vk : V ≤ ker k)
    (p : Positive P (U ⊓ ker k) V ℓ) {x y : G L} (hx : x ∈ P) (ux : x.log ∈ U)
    (hy : y ∈ P) (uy : y.log ∈ U) (kx : 0 < k x.log) (ky : k y.log < 0) :
    ℓ y.log / k y.log ≤ ℓ x.log / k x.log := by
  obtain ⟨m, n, hm, _, e⟩ := cancel kx ky
  have z : k (x ^ m * y ^ n).log = 0 := by
    rw [h.character vk (power ux m) (power uy n), log_pow, log_pow, map_nsmul, map_nsmul, e]
  let c : ℝ := ℓ y.log / k y.log
  have lv : V ≤ ker (adjust ℓ k c) :=
    fun v hv => (agree ℓ c (vk hv)).trans (p.vanishes hv)
  have cy : adjust ℓ k c y.log = 0 := by
    change ℓ y.log - k y.log • c = 0
    rw [Rat.smul_def, mul_comm, div_mul_cancel₀ _ (Rat.cast_ne_zero.mpr ky.ne), sub_self]
  have a := p.nonneg _ (P.mul_mem (P.pow_mem hx m) (P.pow_mem hy n))
    ⟨h.closed (power ux m) (power uy n), z⟩
  rw [← agree ℓ c z, h.character lv (power ux m) (power uy n),
    log_pow, log_pow, map_nsmul, map_nsmul, cy, smul_zero, add_zero,
    nsmul_eq_mul, mul_nonneg_iff_of_pos_left (Nat.cast_pos.mpr hm), sat] at a
  exact (le_div_iff₀ (Rat.cast_pos.mpr kx)).mpr a

theorem Signs.extend (s : Signs P U k) (h : Step U V) (vk : V ≤ ker k)
    (p : Positive P (U ⊓ ker k) V ℓ) :
    ∃ l, Positive P U V l ∧ ∀ x ∈ U ⊓ ker k, l x = ℓ x := by
  let B := {a : ℝ | ∃ x ∈ P, x.log ∈ U ∧ k x.log < 0 ∧ a = ℓ x.log / k x.log}
  have ne : B.Nonempty := let ⟨_, h, u, neg⟩ := s.neg; ⟨_, _, h, u, neg, rfl⟩
  have upper {x} (hx : x ∈ P) (ux : x.log ∈ U) (kx : 0 < k x.log) :
      ℓ x.log / k x.log ∈ upperBounds B := by
    rintro _ ⟨_, hy, uy, ky, rfl⟩
    exact slope_le h vk p hx ux hy uy kx ky
  have bd : BddAbove B := let ⟨_, h, u, pos⟩ := s.pos; ⟨_, upper h u pos⟩
  refine ⟨adjust ℓ k (sSup B), ⟨fun _ hv => (agree _ _ (vk hv)).trans (p.vanishes hv),
    fun x hx ux => ?_⟩, fun _ hy => agree _ _ hy.2⟩
  rcases lt_trichotomy (k x.log) 0 with a | a | a
  · rw [sat, ← div_le_iff_of_neg (Rat.cast_lt_zero.mpr a)]
    exact le_csSup bd ⟨_, hx, ux, a, rfl⟩
  · rw [agree _ _ a]; exact p.nonneg x hx ⟨ux, a⟩
  · rw [sat, ← le_div_iff₀ (Rat.cast_pos.mpr a)]
    exact csSup_le ne (upper hx ux a)

/-- Positive extension at a clearing subspace. -/
theorem extension (h : Step U V) (full : Full (signed P)) (vz : V ≤ Z) (zu : Z ≤ U)
    (fd : Module.Finite ℚ (L ⧸ Z)) (c : Clears P Z) (p : Positive P Z V ℓ) :
    ∃ l, Positive P U V l ∧ ∀ x ∈ Z, l x = ℓ x := by
  refine cuts zu (fun W => ∃ l, Positive P W V l ∧ ∀ x ∈ Z, l x = ℓ x)
    ⟨_, p, fun _ _ => rfl⟩ ?_
  rintro W zw wu k zk ne ⟨_, ip, e⟩
  have z : Z ≤ W ⊓ ker k := le_inf zw zk
  have st := h.narrow (vz.trans zw) wu
  have vk := vz.trans zk
  obtain ⟨_, jp, j⟩ := (signs_of_clears st vk full (c.mono z) ne).extend st vk ip
  exact ⟨_, jp, fun x hx => (j x (z hx)).trans (e x hx)⟩

/-! ### No separating functional implies clearing -/

def Rigid (P : Submonoid (G L)) (U V : Submodule ℚ L) :=
  ∀ ℓ, Positive P U V ℓ → U ≤ ker ℓ

theorem Rigid.negative (rigid : Rigid P U V) (vk : V ≤ ker k) (ne : ¬ U ≤ ker k) :
    ∃ x ∈ P, x.log ∈ U ∧ k x.log < 0 := by
  by_contra! no
  let ℓ := (Algebra.linearMap ℚ ℝ).comp k
  have app (x : L) : ℓ x = k x := rfl
  have ke : ker ℓ = ker k := Submodule.ext fun x => by
    rw [mem_ker, mem_ker, app, Rat.cast_eq_zero]
  refine ne (ke ▸ rigid ℓ ⟨ke ▸ vk, fun x hx ux => ?_⟩)
  rw [app]
  exact Rat.cast_nonneg.mpr (no x hx ux)

theorem Rigid.signs (rigid : Rigid P U V) (vk : V ≤ ker k) (ne : ¬ U ≤ ker k) :
    Signs P U k := by
  refine ⟨?_, rigid.negative vk ne⟩
  have h : ker (-k) = ker k := Submodule.ext fun _ => by
    rw [mem_ker, mem_ker, LinearMap.neg_apply, neg_eq_zero]
  obtain ⟨x, hx, ux, nx⟩ := rigid.negative (k := -k) (h ▸ vk) (h ▸ ne)
  exact ⟨x, hx, ux, neg_lt_zero.mp nx⟩

/-- If there are no nonzero positive characters, clearing passes to the
lower space. -/
theorem separation (h : Step U V) (fd : Module.Finite ℚ (L ⧸ V)) (c : Clears P U)
    (hyp : ∀ ℓ, Positive P U V ℓ → U ≤ ker ℓ) : Clears P V := by
  refine cuts h.le (fun W => Clears P W → Rigid P W V → Clears P V)
    (fun b _ => b) ?_ c hyp
  intro W vw wu k vk ne ih cw rw'
  have s := rw'.signs vk ne
  have st := h.narrow vw wu
  refine ih (s.clears st vk cw) ?_
  intro l p
  obtain ⟨_, jp, e⟩ := s.extend st vk p
  intro x hx
  rw [mem_ker, ← e x hx]
  exact rw' _ jp hx.1

end OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Clearing

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Clearing
namespace Setup

open PolyHam MvPolynomial

variable {d : ℕ} {R L : Type*}
  [CommRing R] [Poisson R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra ℚ L] [LieRing.IsNilpotent L]
  [NeZero d]
  (D : Setup d R L)

open LinearMap

/-! ## Spaces of logs

`weight L j` is lower central term j (starting with the full algebra at
zero). It is split into monomials. `D.tail n` is the subalgebra with offset
degrees 1 through n absent.
-/

def band (n j : ℕ) : Submodule ℚ L := D.tail n ⊔ weight L j

/-- For degree n + 1. When j ≤ k this amounts to the following requirements:
degrees 1 through n are in lower central term k;
degree n + 1 is in term j. -/
def zoneAt (n j k : ℕ) := D.band n k ⊓ D.band (n + 1) j

theorem step_band (n j : ℕ) : Step (D.band n j) (D.band n (j + 1)) where
  le := sup_le_sup_left (weight_anti (Nat.le_succ j)) _
  lie hx hy := by
    obtain ⟨_, ax, _, bx, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨_, ay, _, by', rfl⟩ := Submodule.mem_sup.mp hy
    rw [lie_add, add_lie]
    let V := D.band n (j + 1)
    have t : D.tail n ≤ V := le_sup_left
    have w : weight L (j + 1) ≤ V := le_sup_right
    refine V.add_mem (V.add_mem (t (D.tail_lie ax ay)) ?_) (w (lie_weight _ _ by'))
    rw [← lie_skew]
    exact V.neg_mem (w (lie_weight _ _ bx))

theorem step (n j k : ℕ) :
    Step (D.zoneAt n j k) (D.zoneAt n (j + 1) (k + 1)) where
  le := inf_le_inf (D.step_band n k).le (D.step_band (n + 1) j).le
  lie hx hy := ⟨(D.step_band n k).lie hx.1 hy.1, (D.step_band (n + 1) j).lie hx.2 hy.2⟩

theorem tail_le (n j k : ℕ) : D.tail (n + 1) ≤ D.zoneAt n j k :=
  le_inf ((D.tail_anti (Nat.le_succ n)).trans le_sup_left) le_sup_left

theorem diagonal (n j : ℕ) : D.zoneAt n j j = D.band (n + 1) j :=
  inf_eq_right.mpr (sup_le_sup (D.tail_anti (Nat.le_succ n)) le_rfl)

variable {D} {f : L ≃ₗ⁅ℚ⁆ L} {g : Sp d ℚ} {n j k : ℕ}

theorem map_band (t : ∀ x ∈ D.tail n, f x ∈ D.tail n) :
    ∀ x ∈ D.band n j, f x ∈ D.band n j := by
  intro x hx
  obtain ⟨_, a, _, b, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (t _ a) (weight_map f b)

theorem Over.map_zone (e : D.Over f g) :
    ∀ x ∈ D.zoneAt n j k, f x ∈ D.zoneAt n j k :=
  fun _ hx => ⟨map_band (fun _ => e.tail) _ hx.1, map_band (fun _ => e.tail) _ hx.2⟩

theorem project_axis {x} (hx : x ∈ D.band (n + 1) j) :
    D.proj (axis (n + 1)) x ∈ D.zoneAt n j k :=
  ⟨(show D.tail n ≤ D.band n k from le_sup_left)
      (D.proj_tail (by rw [axis_degree]; exact Nat.lt_succ_self n) _),
    (show weight L j ≤ D.band (n + 1) j from le_sup_right)
      (D.proj_mem hx (by rw [axis_degree]; exact Nat.succ_pos n)
        (by rw [axis_degree]))⟩

/-! ## Squeezing to isolate a degree's axis component -/

open Filter (Tendsto atTop)

variable {ℓ : L →ₗ[ℚ] ℝ} {u : ℚˣ}

theorem squeeze_lt {m : Index d} (le : m.degree ≤ n) (ne : m ≠ axis n) :
    squeezeWt 0 m < n := by
  by_contra! h
  rw [squeezeWt_apply] at h
  have e : axis n ≤ m := Finsupp.single_le_iff.mpr (by omega)
  obtain ⟨r, rfl⟩ := exists_add_of_le e
  rw [map_add, axis_degree] at le
  exact ne (by rw [(Finsupp.degree_eq_zero_iff _).mp (show r.degree = 0 by omega), add_zero])

def obs (ℓ : L →ₗ[ℚ] ℝ) (f : L ≃ₗ⁅ℚ⁆ L) (t : ℚ) (x : L) (j : ℕ) : ℝ :=
  (↑(t ^ j : ℚ)) * ℓ (f^[j] x)

omit [LieRing.IsNilpotent L] in
theorem obs_eq (ℓ : L →ₗ[ℚ] ℝ) {x : L} {r : ℚ}
    (e : f x = r • x) (t : ℚ) (j : ℕ) :
    obs ℓ f t x j = (↑(t * r) : ℝ) ^ j * ℓ x := by
  have h : f^[j] x = r ^ j • x := by
    induction j with
    | zero => rw [Function.iterate_zero_apply, pow_zero, one_smul]
    | succ j ih => rw [Function.iterate_succ_apply', ih, map_smul, e, pow_succ, mul_smul]
  rw [obs, h, map_smul, Rat.smul_def, ← mul_assoc, ← Rat.cast_mul, ← mul_pow, Rat.cast_pow]

theorem limit (e : D.Over f (Sp.squeeze 0 u)) (hu : 1 < (u : ℚ))
    (t : D.tail n ≤ ker ℓ) (x : L) :
    Tendsto (obs ℓ f ((u : ℚ) ^ n)⁻¹ x) atTop (nhds (ℓ (D.proj (axis n) x))) := by
  let lim (x) := Tendsto (obs ℓ f ((u : ℚ) ^ n)⁻¹ x) atTop (nhds (ℓ (D.proj (axis n) x)))
  obtain ⟨p, hp, rfl⟩ := D.onto x
  refine D.split.induction (f := fun q => lim (D.q q)) hp ?_ ?_
  · intro m y hy
    have eig : f (D.q (monomial m y)) = (u : ℚ) ^ squeezeWt 0 m • D.q (monomial m y) := by
      rw [← e _ hy, push_squeeze_monomial, map_smul]
    unfold lim
    rw [show obs _ _ _ _ = _ from funext (obs_eq ℓ eig ((u : ℚ) ^ n)⁻¹)]
    have up := lt_trans zero_lt_one hu
    rcases eq_or_ne m (axis n) with rfl | ne
    · rw [D.proj_self hy, show squeezeWt 0 (axis n : Index d) = n from squeezeWt_p _ _,
        zpow_natCast, inv_mul_cancel₀ (pow_pos up n).ne']
      simp only [Rat.cast_one, one_pow, one_mul]
      exact tendsto_const_nhds
    rw [D.proj_eq _ hy, coeff_monomial, ite_eq_right ne, map_zero, map_zero, map_zero]
    rcases le_or_gt m.degree n with k | k
    · let r : ℚ := ((u : ℚ) ^ n)⁻¹ * (u : ℚ) ^ squeezeWt 0 m
      have rpos : 0 < r := mul_pos (inv_pos.mpr (pow_pos up _)) (zpow_pos up _)
      have rlt : r < 1 := by
        unfold r
        rw [inv_mul_lt_one₀ (pow_pos up n), ← zpow_natCast]
        exact zpow_lt_zpow_right₀ hu (squeeze_lt k ne)
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (r : ℝ))
        (Rat.cast_nonneg.mpr rpos.le) (by rw [← Rat.cast_one (α := ℝ)]; exact Rat.cast_lt.mpr rlt)
      simpa only [zero_mul] using h.mul_const (ℓ (D.q (monomial m y)))
    · have z := mem_ker.mp (t (D.monomial_tail hy (.inr k)))
      simp only [z, mul_zero]
      exact tendsto_const_nhds
  · intro a b ha hb
    unfold lim at ha hb ⊢
    rw [map_add, map_add, map_add]
    refine (ha.add hb).congr (fun j => ?_)
    have eadd : f^[j] (D.q a + D.q b) = f^[j] (D.q a) + f^[j] (D.q b) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        simp only [Function.iterate_succ_apply', ih, map_add]
    rw [obs, obs, obs, eadd, map_add, mul_add]

abbrev Good (D : Setup d R L) (n j k : ℕ) := Clears D.P (D.zoneAt n j k)

abbrev Pos (D : Setup d R L) (n j k : ℕ) (ℓ : L →ₗ[ℚ] ℝ) :=
  Positive D.P (D.zoneAt n j k) (D.zoneAt n (j + 1) (k + 1)) ℓ

theorem tail_vanish (p : D.Pos n j k ℓ) : D.tail (n + 1) ≤ ker ℓ :=
  (D.tail_le ..).trans p.vanishes

theorem axis_nonneg (c : D.Good n j k) (p : D.Pos n j k ℓ)
    (x) (hx : x ∈ D.P) (ux : x.log ∈ D.zoneAt n j k) :
    0 ≤ ℓ (D.proj (axis (n + 1)) x.log) := by
  obtain ⟨u, hu, f, (e : D.Over _ _), pf, _⟩ := D.squeeze
  apply ge_of_tendsto' (limit e hu (tail_vanish p) x.log)
  intro r
  unfold obs
  have up := lt_trans zero_lt_one hu
  exact mul_nonneg
    (Rat.cast_nonneg.mpr (pow_nonneg (inv_pos.mpr (pow_pos up _)).le _))
    (p.orbit (D.step ..) c ⟨pf, e.map_zone, e.map_zone⟩ hx ux r)

/-! ## Vanishing on the axis

For a clearing `zoneAt n j k`, consider the positive characters of
the step increasing both weight indices by one. We show that they must
vanish on the degree-(n + 1) axis slot in weight `j`, for every `k ≥ j`.
-/

theorem at_diagonal (c : D.Good n j j) (p : D.Pos n j j ℓ)
    {z} (hz : monomial (axis (n + 1)) z ∈ D.reps (weight L j)) :
    ℓ (D.q (monomial (axis (n + 1)) z)) = 0 := by
  have t := tail_vanish p
  rw [Pos, D.diagonal, D.diagonal] at p
  rw [Good, D.diagonal] at c
  obtain ⟨y, hy, ky, e⟩ := D.lift hz
  obtain ⟨g, shear⟩ := D.test n
  have kill := p.shear (D.step_band ..) c D.full
    ⟨shear.pad, map_band shear.tail, map_band shear.tail⟩
    ⟨shear.pad', map_band shear.inverse, map_band shear.inverse⟩
    (fun x => (show D.tail (n + 1) ≤ D.band (n + 1) (j + 1) from le_sup_left) (shear.square x))
  obtain ⟨r, hr, m⟩ := shear.move _ hy.1 ky
  have w : weight L j ≤ D.band (n + 1) j := le_sup_right
  have k := t m
  rw [mem_ker, map_sub, kill _ (w hy.2), sub_eq_zero, map_smul, e] at k
  exact (smul_eq_zero.mp k.symm).resolve_left hr

theorem axis_zone {z}
    (hz : monomial (axis (n + 1)) z ∈ D.reps (weight L j)) :
    D.q (monomial (axis (n + 1)) z) ∈ D.zoneAt n j k := by
  have w : weight L j ≤ D.band (n + 1) j := le_sup_right
  rw [← D.proj_self hz.1]
  exact project_axis (w hz.2)

theorem axis_zero_of_pos (jk : j ≤ k) (c : D.Good n j k) (p : D.Pos n j k ℓ)
    {z} (hz : monomial (axis (n + 1)) z ∈ D.reps (weight L j)) :
    ℓ (D.q (monomial (axis (n + 1)) z)) = 0 := by
  induction k, jk using Nat.le_induction generalizing ℓ with
  | base => exact at_diagonal c p hz
  | succ k _ ih =>
    let π := D.proj (axis (n + 1))
    -- Squeeze out the axis component of the obstruction.
    have pp : Positive D.P (D.zoneAt n j (k + 1)) (D.zoneAt n (j + 1) (k + 1)) (ℓ.comp π) :=
      ⟨fun _ hx => p.vanishes (project_axis hx.2), axis_nonneg c p⟩
    -- Release one layer for lower degrees, maintaining positivity.
    have inc : D.zoneAt n j (k + 1) ≤ D.zoneAt n j k :=
      inf_le_inf (D.step_band n k).le le_rfl
    obtain ⟨_, lp, e⟩ := extension (D.step n j k) D.full
      (inf_le_inf le_rfl (D.step_band (n + 1) j).le) inc
      (D.cofinite (D.tail_le ..)) c pp
    have h := ih (c.mono inc) lp
    rwa [e _ (axis_zone hz), comp_apply, D.proj_self hz.1] at h

/-! ## Split to kill obstruction on entire degree -/

theorem mono_zero_of_pos (jk : j ≤ k) (c : D.Good n j k) (p : D.Pos n j k ℓ)
    {m : Index d} (deg : m.degree = n + 1)
    {z} (hz : monomial m z ∈ D.reps (weight L j)) :
    ℓ (D.q (monomial m z)) = 0 := by
  let U : Submodule ℚ L := ⨅ l, ⨅ (_ : D.Pos n j k l), ker l
  have ue (x) : x ∈ U ↔ ∀ l, D.Pos n j k l → l x = 0 := by
    simp only [U, Submodule.mem_iInf, mem_ker]
  have sp : Split (D.reps U) := by
    apply D.split_reps
    intro g f e pf x hx
    refine (ue _).mpr fun _ pos => ?_
    exact (ue _).mp hx _ (pos.compose (D.step ..) c ⟨pf, e.map_zone, e.map_zone⟩)
  have d' : m.degree = (axis (n + 1) : Index d).degree := by rw [deg, axis_degree]
  have h := (D.split_weight j).move hz d'
  have u : monomial (axis (n + 1)) z ∈ D.reps U :=
    ⟨h.1, (ue _).mpr (fun _ pos => axis_zero_of_pos jk c pos h)⟩
  exact (ue _).mp (sp.move u d'.symm).2 ℓ p

theorem band_end (zero : weight L k = ⊥) : D.band n k = D.tail n := by
  rw [band, zero, sup_bot_eq]

theorem all_zero (jk : j ≤ k) (c : D.Good n j k)
    (zero : weight L k = ⊥) (p : D.Pos n j k ℓ) : D.zoneAt n j k ≤ ker ℓ := by
  intro x hx
  have t : x ∈ D.tail n := by rw [← band_end zero]; exact hx.1
  obtain ⟨q, ⟨hq, kq⟩, rfl⟩ := t
  rw [as_sum q, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have a := D.split.part hq m
  by_cases deg : m.degree = n + 1
  · refine mono_zero_of_pos jk c p deg ⟨a, ?_⟩
    have h : D.proj m (D.q q) ∈ weight L j :=
      D.proj_mem hx.2 (deg.symm ▸ Nat.succ_pos n) deg.le
    rw [D.proj_eq m hq] at h
    exact h
  · apply tail_vanish p (D.monomial_tail a _)
    have h := mem_zone.mp kq m (mem_support_iff.mp hm)
    omega

/-! ## Remove the next degree in every layer -/

theorem next (c : D.Good n j k) (jk : j ≤ k) (zero : weight L k = ⊥) :
    D.Good n (j + 1) k := by
  have h := separation (D.step n j k) (D.cofinite (D.tail_le ..)) c
    (fun _ pos => all_zero jk c zero pos)
  exact h.mono (inf_le_inf (D.step_band n k).le le_rfl)

theorem remove (c : Clears D.P (D.tail n)) (zero : weight L k = ⊥) :
    Clears D.P (D.tail (n + 1)) := by
  have all (j) (jk : j ≤ k) : D.Good n j k := by
    induction j with
    | zero =>
      unfold Good zoneAt
      rwa [band_end zero, band, weight_zero, sup_top_eq, inf_top_eq]
    | succ j ih =>
      exact next (ih (Nat.le_of_succ_le jk)) (Nat.le_of_succ_le jk) zero
  have h := all k le_rfl
  rwa [Good, diagonal, band_end zero] at h

variable (D)

/-- One can find a positive left factor clearing any finitely many prescribed
sign errors, with log free of offset degrees 1 through `n`. See
`Clears.finite` for usage. -/
public theorem clears (n : ℕ) : Clears D.P (D.tail n) := by
  induction n with
  | zero => exact D.tail_zero.symm ▸ clears_top _
  | succ n ih => exact remove ih weight_end

end Setup

end OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Clearing
