module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tiny
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Contract
import OAI.Analysis.VectorCalculus.PlanarTurns
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Sorting lanes for local rigid motions

Here we work purely on a unit-periodic cell, not yet worrying about
realization or boundaries.

We give a variant of "Moving a packet and setting its scalar gain" in
Paper I that does not even require moving one lane at a time; a bounded
number of shears can implement any permutation, or move all to new
positions. We can even specify an orientation (cyclic permutation) for
each lane independently.

We tip one layout so the first coordinates separate quantitatively:
a common change of frame consisting of two shears (linear on the
region of interest). Thus we can translate lanes independently, to
waypoints on the diagonal, by plateau shears in this frame. Then
rotate about those waypoints, finally reverse-park into the target
layout. See `route_turn`.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
open scoped FastVector Analysis.NormEstimates.FastNormed

namespace VorticityPreparation.LocalizedVorticity.SlotMove

@[expose] public section

/-- Elementary shear of coordinate `j`, controlled by coordinate `k`. -/
def shear (j k : Fin 3) (a : ℝ → ℝ) (x : R3) : R3 :=
  x + a (x k) • unitVec j

/-- Ideal unit-periodic shear program. Length and effect are indices. -/
inductive Program (Q : ℝ) : ℕ → (R3 → R3) → Prop where
  | atom (j k : Fin 3) (h : j ≠ k) {a} (ha : TinyProfile Q a) : Program Q 1 (shear j k a)
  | comp {n m f g} (hf : Program Q n f) (hg : Program Q m g) :
      Program Q (n + m) (f ∘ g)

end

variable {Q ρ : ℝ} {ι : Type*}

theorem Program.inverse {n : ℕ} {f : R3 → R3} (hf : Program Q n f) :
    ∃ g, Function.LeftInverse g f ∧ Program Q n g := by
  induction hf with
  | atom _ _ h ha =>
    refine ⟨_, fun x => ?_, .atom _ _ h ha.neg⟩
    simp [shear, unitVec_apply, Ne.symm h]
  | comp _ _ ih jh =>
    obtain ⟨_, il, ig⟩ := ih
    obtain ⟨_, jl, jg⟩ := jh
    rw [Nat.add_comm]
    exact ⟨_, il.comp jl, .comp jg ig⟩

/-! ## Profile construction -/

def Separated (ρ : ℝ) (c : ι → ℝ) : Prop :=
  (∀ i, |c i| ≤ 0.41) ∧ ∀ i j, i ≠ j → 16 * ρ ≤ dist (c i) (c j)

public structure Allowance (Q ρ : ℝ) : Prop where
  large : 10 ^ 7 ≤ Q
  rad : 1 / Q ≤ (4 * ρ - 2 * ρ) / 8192
  pos : 0 < ρ
  small : ρ ≤ 0.001

theorem Allowance.profile (h : Allowance Q ρ) {c v : ι → ℝ}
    (hc : Separated ρ c) (hv : ∀ i, |v i| ≤ 1) (n : ℕ) :
    ∃ a, TinyProfile Q a ∧ ∀ i x, dist x (c i) ≤ 2 * ρ → a x = v i * (x - c i) ^ n :=
  TinyProfile.marks (s := 8 * ρ) (by lintrop [h.pos]) (by lintrop [h.pos])
    (by lintrop [h.pos]) (by lintrop [h.small]) (fun i => by lintrop [hc.1 i, h.small])
    (fun i j ne => by lintrop [hc.2 i j ne]) (le_trans (by norm_num) h.large) h.rad hv n

/-! ## Choosing a change of frame -/

/-- Avoid near cancellation in x + ty. In a spaced grid of choices
of t, at most one is bad. -/
theorem one_of_two {x y D t s : ℝ} (hd : 10 ≤ D) (ht : |t| ≤ 0.01)
    (hgap : 10 ≤ D * |t - s|) :
    |x| + |y| ≤ D * |x + t * y| ∨ |x| + |y| ≤ D * |x + s * y| := by
  by_contra! h
  have h₁ : 10 * |y| < (|x| + |y|) + (|x| + |y|) := by
    refine (mul_le_mul_of_nonneg_right hgap (abs_nonneg _)).trans_lt ?_
    rw [mul_assoc, ← abs_mul, sub_mul, ← add_sub_add_left_eq_sub _ _ x]
    exact (mul_le_mul_of_nonneg_left (abs_sub _ _) (by lintrop [hd])).trans_lt
      (by rw [mul_add]; exact add_lt_add h.1 h.2)
  have h₂ : |x| ≤ |x + t * y| + 0.01 * |y| := by
    have h' := abs_sub (x + t * y) (t * y)
    rw [add_sub_cancel_right, abs_mul] at h'
    exact h'.trans (by gcongr)
  refine h.1.not_ge ?_
  lintrop [h₁, h₂, mul_le_mul_of_nonneg_right hd (abs_nonneg (x + t * y)), abs_nonneg y]

theorem choose_scalar [Fintype ι] (x y : ι → ℝ) {D : ℝ}
    (hd : 1000 * ((Fintype.card ι : ℝ) + 1) ≤ D) :
    ∃ t : ℝ, |t| ≤ 0.01 ∧ ∀ i, |x i| + |y i| ≤ D * |x i + t * y i| := by
  have d : 10 ≤ D := by lintrop [hd, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  have dp : 0 < D := lt_of_lt_of_le (by norm_num) d
  by_contra! h
  let t (j : Fin (Fintype.card ι + 1)) : ℝ := 10 * j.val / D
  have ht (j) : |t j| ≤ 0.01 := by
    unfold t
    rw [abs_of_nonneg (by positivity), div_le_iff₀ dp]
    have : (j.val : ℝ) < (Fintype.card ι : ℝ) + 1 := by exact_mod_cast j.isLt
    lintrop [hd, this]
  choose f bad using fun j => h _ (ht j)
  obtain ⟨j, k, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have gap : 10 ≤ D * |t j - t k| := by
    unfold t
    rw [← sub_div, ← mul_sub, abs_div, abs_of_pos dp, mul_div_cancel₀ _ dp.ne', abs_mul,
      abs_of_pos (by norm_num), ← Nat.dist_eq]
    exact le_mul_of_one_le_right (by norm_num) (Nat.pairwise_one_le_dist (Fin.val_injective.ne ne))
  have bj := bad j
  rw [eq] at bj
  exact (one_of_two d (ht j) gap).elim bj.not_ge (bad k).not_ge

public structure Layout (ρ D : ℝ) (u : ι → R3) : Prop where
  box : ∀ i j, |u i j| ≤ 0.4
  sep : ∀ i j, i ≠ j → D ^ 2 * (16 * ρ) ≤ dist (u i) (u j)

def proj (t s : ℝ) (x : R3) := x 0 + t * x 1 + s * x 2

theorem proj_add (t s : ℝ) (x y : R3) : proj t s (x + y) = proj t s x + proj t s y := by
  simp only [proj, PiLp.add_apply, mul_add]
  abel

variable {t s D : ℝ}

theorem proj_size (ht : |t| ≤ 0.01) (hs : |s| ≤ 0.01) {x : R3} {r : ℝ}
    (h : ∀ j, |x j| ≤ r) : |proj t s x| ≤ 1.02 * r := by
  unfold proj
  refine (abs_add_le ..).trans ((add_le_add_left (abs_add_le ..) _).trans ?_)
  rw [abs_mul, abs_mul]
  exact (add_le_add (add_le_add (h _) (mul_le_mul ht (h _) (abs_nonneg _) (by norm_num)))
    (mul_le_mul hs (h _) (abs_nonneg _) (by norm_num))).trans (by lintrop [])

/-- The D² factor in the separation hypothesis lets
a slight tipping of the first coordinate separate all lanes. -/
theorem project [Fintype ι] (d : 1000 * ((Fintype.card ι : ℝ) ^ 2 + 1) ≤ D)
    {u : ι → R3} (hu : Layout ρ D u) :
    ∃ t s, |t| ≤ 0.01 ∧ |s| ≤ 0.01 ∧ Separated ρ (fun i => proj t s (u i)) := by
  let x (p : ι × ι) := u p.1 - u p.2
  obtain ⟨t, ht, ty⟩ := choose_scalar (fun p => x p 0) (fun p => x p 1) (D := D)
    (by simpa [sq] using d)
  obtain ⟨s, hs, sz⟩ := choose_scalar (fun p => x p 0 + t * x p 1) (fun p => x p 2) (D := D)
    (by simpa [sq] using d)
  refine ⟨t, s, ht, hs, fun i => (proj_size ht hs (hu.box i)).trans (by norm_num), ?_⟩
  have one : 1 ≤ D := by lintrop [d, sq_nonneg (Fintype.card ι : ℝ)]
  intro i j ne
  have eq : proj t s (u i) - proj t s (u j) = proj t s (x (i, j)) := by
    change _ = proj t s (u i - u j)
    rw [sub_eq_iff_eq_add, ← proj_add, sub_add_cancel]
  rw [Real.dist_eq, eq]
  apply le_of_mul_le_mul_left _ (show 0 < D ^ 2 by positivity)
  refine (hu.sep i j ne).trans ?_
  rw [dist_eq_norm_sub, sq, mul_assoc]
  refine (norm_le_sum_coord (x (i, j))).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (sz (i, j)) (zero_le_one.trans one)))
  rw [Fin.sum_univ_three, mul_add]
  exact add_le_add (ty _) (le_mul_of_one_le_left (abs_nonneg _) one)

/-! ## Parking on the diagonal -/

def diagonal (x : ℝ) : R3 := WithLp.toLp 2 fun _ => x

theorem shear_apply (j k a x) (l : Fin 3) :
    shear j k a x l = if l = j then x l + a (x k) else x l := by
  simp [shear, unitVec_apply]
  split <;> simp_all

theorem tip (h : Allowance Q ρ) (ht : |t| ≤ 0.01) (hs : |s| ≤ 0.01) :
    ∃ f, Program Q 2 f ∧ ∀ (x ξ : R3), (∀ j, |x j| ≤ 0.41) → ‖ξ‖ ≤ ρ →
      f (x + ξ) = !₂[proj t s x + proj t s ξ, x 1 + ξ 1, x 2 + ξ 2] := by
  have linear {t : ℝ} (ht : |t| ≤ 0.01) :
      ∃ a, TinyProfile Q a ∧ ∀ x, |x| ≤ 0.45 → a x = t * x := by
    simpa using TinyProfile.monomial h.large (ht.trans (by norm_num)) 1
  obtain ⟨a, ha, ta⟩ := linear ht
  obtain ⟨b, hb, sb⟩ := linear hs
  refine ⟨_, (Program.atom 0 2 (by decide) hb).comp
    (.atom 0 1 (by decide) ha), fun x ξ hx hr => ?_⟩
  have box j : |(x + ξ) j| ≤ 0.45 := (abs_add_le ..).trans
    ((add_le_add (hx j) ((PiLp.norm_apply_le ..).trans hr)).trans (by lintrop [h.small]))
  have y : a (x 1 + ξ 1) = t * _ := ta _ (box 1)
  have z : b (x 2 + ξ 2) = s * _ := sb _ (box 2)
  rw [Function.comp_apply, ← proj_add]
  ext j
  fin_cases j <;> simp [shear_apply, y, z, proj]

theorem Allowance.shift (h : Allowance Q ρ) {keys x y : ι → ℝ} (hs : Separated ρ keys)
    (hx : ∀ i, |x i| ≤ 0.45) (hy : ∀ i, |y i| ≤ 0.45) :
    ∃ a, TinyProfile Q a ∧ ∀ i u, |u| ≤ 2 * ρ → ∀ v,
      x i + v + a (keys i + u) = y i + v := by
  obtain ⟨a, ha, e⟩ := h.profile hs (v := fun i => y i - x i)
    (fun i => (abs_sub ..).trans (by lintrop [hx i, hy i])) 0
  refine ⟨a, ha, fun i u hu v => ?_⟩
  rw [e i _ (by simpa [Real.dist_eq] using hu), pow_zero, mul_one]
  abel

/-- To send balls to diagonal waypoints (c,c,c), tip to make
their first coordinates separate, then
* set y and z to c keyed by x,
* set x to its target (in tipped frame) keyed by y,
* un-tip. -/
theorem park (h : Allowance Q ρ)
    {u : ι → R3} (hu : Layout ρ D u)
    (ht : |t| ≤ 0.01) (hs : |s| ≤ 0.01) (hx : Separated ρ (fun i => proj t s (u i)))
    {c : ι → ℝ} (hc : Separated ρ c) :
    ∃ f, Program Q 7 f ∧ ∀ i ξ, ‖ξ‖ ≤ ρ → f (u i + ξ) = diagonal (c i) + ξ := by
  have box i j := (hu.box i j).trans (by norm_num : (0.4 : ℝ) ≤ 0.41)
  have diag i j : |diagonal (c i) j| ≤ 0.41 := hc.1 i
  have g : (0.41 : ℝ) ≤ 0.45 := by norm_num
  have cc i := (hc.1 i).trans g
  obtain ⟨a, ha, y⟩ := h.shift hx (fun i => (box i 1).trans g) cc
  obtain ⟨b, hb, z⟩ := h.shift hx (fun i => (box i 2).trans g) cc
  obtain ⟨d, hd, x⟩ := h.shift hc (fun i => (hx.1 i).trans g)
    (fun i => (proj_size ht hs (diag i)).trans (by norm_num))
  obtain ⟨_, f, map⟩ := tip h ht hs
  obtain ⟨_, left, inv⟩ := f.inverse
  refine ⟨_, inv.comp ((Program.atom 0 1 (by decide) hd).comp
    ((Program.atom 2 0 (by decide) hb).comp
     ((Program.atom 1 0 (by decide) ha).comp f))),
    fun i ξ hξ => ?_⟩
  simp only [Function.comp_apply]
  refine (congrArg _ ?_).trans (left _)
  rw [map _ _ (box i) hξ, map _ _ (diag i) hξ]
  have w j : |ξ j| ≤ ρ := (PiLp.norm_apply_le ..).trans hξ
  have p := (proj_size ht hs w).trans (by lintrop [h.pos] : _ ≤ 2 * ρ)
  have q := (w 1).trans (by lintrop [h.pos] : _ ≤ 2 * ρ)
  ext j
  fin_cases j <;> simp [shear_apply, y i _ p, z i _ p, x i _ q] <;> rfl

/-!
## Independent lane-wise rotations at diagonal waypoints

For a family of waypoints of the form (x,x,x) along the diagonal,
with separated x within the pitch box, we can use cutoff linear
ramps to program cyclic rotations about any subset.

Two signed swaps suffice, three shears per swap.
-/

variable {c : ι → ℝ}

/-- Perform `g i` relative to waypoint i. Each shear at most doubles
the excursion; to compose words, ask only for a germ on a neighborhood
smaller by a factor 2^n using the full length. -/
def Can (Q ρ : ℝ) (c : ι → ℝ) (n : ℕ) (g : ι → R3 → R3) : Prop :=
  ∃ f, Program Q n f ∧
    (∀ i ξ, ‖g i ξ‖ ≤ 2 ^ n * ‖ξ‖) ∧
    ∀ i ξ, 2 ^ n * ‖ξ‖ ≤ ρ →
      f (diagonal (c i) + ξ) = diagonal (c i) + g i ξ

theorem Can.seq {m n : ℕ} {g g' : ι → R3 → R3}
    (h : Can Q ρ c m g) (h' : Can Q ρ c n g') :
    Can Q ρ c (m + n) (fun i ξ => g' i (g i ξ)) := by
  obtain ⟨_, p, norm, eq⟩ := h
  obtain ⟨_, p', norm', eq'⟩ := h'
  rw [Nat.add_comm]
  refine ⟨_, p'.comp p, fun i ξ => ?_, fun i ξ hx => ?_⟩
  · rw [pow_add, mul_assoc]
    exact (norm' ..).trans (mul_le_mul_of_nonneg_left (norm ..) (by positivity))
  · rw [pow_add, mul_assoc] at hx
    rw [Function.comp_apply, eq, eq']
    · exact le_trans (mul_le_mul_of_nonneg_left (norm ..) (by positivity)) hx
    · exact (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))).trans hx

theorem Can.change {n : ℕ} {g g' : ι → R3 → R3}
    (h : Can Q ρ c n g) (eq : ∀ i ξ, g i ξ = g' i ξ) : Can Q ρ c n g' :=
  (show g = g' from funext fun i => funext (eq i)) ▸ h

section
variable (b : Allowance Q ρ) (hc : Separated ρ c)
include b hc

theorem can_step (j k : Fin 3) (ne : j ≠ k) {t : ι → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    Can Q ρ c 1 (fun i => shear j k (t i * ·)) := by
  obtain ⟨a, ha, eq⟩ := b.profile hc ht 1
  refine ⟨_, Program.atom j k ne ha, fun i ξ => ?_, fun i ξ hx => ?_⟩
  · dsimp only
    rw [shear, pow_one, two_mul]
    refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
    rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ht i)).trans (PiLp.norm_apply_le ξ k)
  · rw [shear, PiLp.add_apply]
    change _ + a (c i + ξ k) • _ = _
    dsimp only
    rw [eq i, pow_one, add_sub_cancel_left, add_assoc, shear]
    rw [Real.dist_eq, add_sub_cancel_left]
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le ..).trans (by lintrop [b.pos, hx])

theorem can_cycle (t : ι → Prop) [DecidablePred t] :
    Can Q ρ c 6 (fun i ξ => if t i then cyc3 ξ else ξ) := by
  have up (j k) (ne : j ≠ k) := can_step b hc j k ne (t := fun i => if t i then 1 else 0)
    (fun i => by split <;> norm_num)
  have dn (j k) (ne : j ≠ k) := can_step b hc j k ne (t := fun i => if t i then -1 else 0)
    (fun i => by split <;> norm_num)
  -- (y,-x,z), then (y,z,x).
  refine up 0 1 (by decide) |>.seq (dn 1 0 (by decide)) |>.seq (up 0 1 (by decide))
    |>.seq (up 1 2 (by decide)) |>.seq (dn 2 1 (by decide))
    |>.seq (up 1 2 (by decide)) |>.change ?_
  intro i ξ
  split
  · ext j
    fin_cases j <;> simp [shear_apply]
  · simp [shear]

open Terminal

theorem turn (t : ι → Fin 3) :
    ∃ f, Program Q 12 f ∧ ∀ i ξ, 2 ^ 12 * ‖ξ‖ ≤ ρ →
      f (diagonal (c i) + ξ) = diagonal (c i) + cycle (t i) ξ := by
  have a : Can Q ρ c 12 (fun i => cycle (t i)) :=
    (can_cycle b hc (fun i => t i ≠ 0) |>.seq (can_cycle b hc (fun i => t i = 1))).change (by
      intro i ξ
      generalize t i = k
      fin_cases k
      · rfl
      · exact cyc3_cyc3 ξ
      · rfl)
  obtain ⟨f, p, _, eq⟩ := a
  exact ⟨f, p, eq⟩

end

open Terminal
variable [Fintype ι]

/-- Sort in, turn, sort out. We need separation growing like
`(number of lanes)^4` in units of lane radius. -/
public theorem route_turn (b : Allowance Q ρ) {u v : ι → R3}
    (d : 1000 * ((Fintype.card ι : ℝ) ^ 2 + 1) ≤ D)
    (hu : Layout ρ D u) (hv : Layout ρ D v) (spins : ι → Fin 3) :
    ∃ f, Program Q 26 f ∧ ∀ i ξ, 2 ^ 12 * ‖ξ‖ ≤ ρ →
      f (u i + ξ) = v i + cycle (spins i) ξ := by
  obtain ⟨_, _, ht, hs, keys⟩ := project d hu
  obtain ⟨_, _, ht', hs', keys'⟩ := project d hv
  -- Use the first projection's keys for diagonal waypoints.
  obtain ⟨_, f, inbound⟩ := park b hu ht hs keys keys
  obtain ⟨_, f', via⟩ := park b hv ht' hs' keys' keys
  obtain ⟨_, left, outbound⟩ := f'.inverse
  obtain ⟨_, r, rotate⟩ := turn b keys spins
  refine ⟨_, outbound.comp (r.comp f), fun i ξ hx => ?_⟩
  have one : ‖ξ‖ ≤ ρ := by lintrop [hx, norm_nonneg ξ]
  rw [Function.comp_apply, Function.comp_apply, inbound i ξ one, rotate i ξ hx, ← via]
  · exact left _
  · rwa [LinearIsometryEquiv.norm_map]

end VorticityPreparation.LocalizedVorticity.SlotMove

/-! ## Orienting the axes in physical realization -/

namespace VorticityPreparation.LocalizedVorticity.Moving

open PotentialSynthesis Terminal Real in
/-- Proper orientation for directing a shear. -/
public theorem align {a b : Fin 3} (h : a ≠ b) :
    ∃ O : R3 ≃ₗᵢ[ℝ] R3, O.toLinearMap.det = 1 ∧ O (unitVec 0) = unitVec a ∧
      ∀ x, O.symm x 2 = x b := by
  have c (x : R3) (i : Fin 3) : (cycle a).symm x i = x (i + a) := by
    fin_cases a <;> fin_cases i <;> rfl
  have cases : b = 2 + a ∨ b = 1 + a := by clear c; revert h; revert a b; decide
  rcases cases with rfl | rfl
  · exact ⟨cycle a, cycle_det _, cycle_axis _, fun x => c x 2⟩
  -- Insert a quarter-turn.
  let T := ISynth.turnIso (norm_unitVec 0) (-(π / 2))
  refine ⟨T.trans (cycle a), ?_, ?_, fun x => ?_⟩
  · have d : (cycle a).toLinearMap.det = 1 := cycle_det _
    exact (LinearMap.det_comp _ _).trans (by rw [d, ISynth.turnIso_det, one_mul])
  · have h : T (unitVec 0) = unitVec 0 := by ext i; fin_cases i <;> simp [T, ISynth.turn_x]
    change cycle a (T _) = _; rw [h, cycle_axis]
  · change T.symm ((cycle a).symm x) 2 = _
    simpa [T, ISynth.turn_x] using c x 1

end VorticityPreparation.LocalizedVorticity.Moving

end

end OAI.MathematicalPhysics.NavierStokes
