module
public import OAI.MathematicalPhysics.NewtonianGravity.One.ModeLinear

/-!
# Positivity of scalar transfers

Paper I §B. The scalar transfer preserves the nonnegative orthant in
gap-momentum coordinates. We also record how strict positivity propagates.
Consequences:

* For a period visiting all leaves with the desired return rates,
  the leading mode lies in the strictly positive cone up to sign.
* Given valid periods with a positively oriented leading mode,
  we get positivity for central frames, starting near the fixed
  `SiteCone.anchor` (unit gaps, zero momenta).
-/

public section
noncomputable section

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
open Filter

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open SiteRow
open Y (station traveler)

variable {p : ℕ}
local notation "Row" => SiteRow (Fin p)

namespace SiteCone

structure Nonneg (x : Row) : Prop where
  gaps (j) : 0 ≤ x.1 j
  moms (j) : 0 ≤ x.2 j

@[expose] def Bright (x : Row) : Prop := ∀ j, 0 < x.1 j

structure Strict (x : Row) : Prop where
  bright : Bright x
  moms (j) : 0 < x.2 j

/-- Positivity propagated along one edge, from an input already in the cone. -/
structure Link (l : Leg p) (x y : Row) : Prop where
  nonneg : Nonneg y
  gap (j) : 0 < x.1 j → 0 < y.1 j
  mom (j) : 0 < x.2 j → 0 < y.2 j
  visit : 0 < x.1 l.leaf → 0 < y.2 l.leaf
  spread (j) : 0 < x.2 j → Bright y

variable {l : Leg p} {x y : SiteRow (Fin p)}

lemma Strict.nonneg (hx : Strict x) : Nonneg x :=
  ⟨fun j => (hx.bright j).le, fun j => (hx.moms j).le⟩

lemma Link.bright (h : Link l x y) (hx : Bright x) : Bright y :=
  fun j => h.gap j (hx j)

lemma Nonneg.eq_zero_of_neg (hx : Nonneg x) (hx' : Nonneg (-x)) : x = 0 := by
  apply Prod.ext
  · ext j
    exact le_antisymm (neg_nonneg.mp (hx'.gaps j)) (hx.gaps j)
  · ext j
    exact le_antisymm (neg_nonneg.mp (hx'.moms j)) (hx.moms j)

lemma Link.scale (h : Link l x y) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Link l x (SiteRow.scale a b y) where
  nonneg := ⟨fun j => mul_nonneg ha.le (h.nonneg.gaps j),
    fun j => mul_nonneg hb.le (h.nonneg.moms j)⟩
  gap j hj := mul_pos ha (h.gap j hj)
  mom j hj := mul_pos hb (h.mom j hj)
  visit hj := mul_pos hb (h.visit hj)
  spread j hj i := mul_pos ha (h.spread j hj i)

open scoped Topology
variable {A : Type*} {F : Filter A} {f : A → SiteRow (Fin p)}

private lemma coord {u : V p} {g : A → V p}
    (hg : Tendsto g F (𝓝 u)) (i) :
    Tendsto (fun a => g a i) F (𝓝 (u i)) :=
  ((EuclideanSpace.proj i).continuous.tendsto _).comp hg

lemma Bright.eventually (hx : Bright x) (hf : Tendsto f F (𝓝 x)) :
    ∀ᶠ a in F, Bright (f a) := by
  unfold Bright
  exact eventually_all.mpr fun j => (coord hf.fst_nhds j).eventually (lt_mem_nhds (hx j))

lemma Strict.eventually (hx : Strict x) (hf : Tendsto f F (𝓝 x)) :
    ∀ᶠ a in F, Strict (f a) := by
  have hm : ∀ᶠ a in F, ∀ j, 0 < (f a).2 j :=
    eventually_all.mpr fun j => (coord hf.snd_nhds j).eventually (lt_mem_nhds (hx.moms j))
  filter_upwards [hx.bright.eventually hf, hm] with a h h'
  exact ⟨h, h'⟩

lemma nonneg_of_tendsto [F.NeBot] (hf : Tendsto f F (𝓝 x))
    (hn : ∀ᶠ a in F, Nonneg (f a)) : Nonneg x :=
  ⟨fun j => ge_of_tendsto (coord hf.fst_nhds j) (hn.mono fun _ h => h.gaps j),
    fun j => ge_of_tendsto (coord hf.snd_nhds j) (hn.mono fun _ h => h.moms j)⟩

end SiteCone
open SiteCone

namespace Leg

/-! ### One leg -/

-- Station signs: momentum at the base points in the opposite direction.
private def σ : StationIx p → ℝ
  | none => -1
  | some _ => 1

private lemma σ_src (l : Leg p) : σ l.src = -l.sign := by
  obtain ⟨_, _|_⟩ := l
  · rfl
  · exact (neg_neg 1).symm

private lemma σ_dst (l : Leg p) : σ l.dst = l.sign := by
  obtain ⟨_, _|_⟩ := l <;> rfl

private lemma base (x : Row) : σ (p := p) none * mom none x = ∑ j, x.2 j := by
  rw [σ, mom_none, neg_one_mul, neg_neg]

private lemma station_nonneg {x : Row} (hx : Nonneg x) (i : StationIx p) :
    0 ≤ σ i * mom i x := by
  cases i with
  | none =>
    rw [base]
    exact Finset.sum_nonneg fun j _ => hx.moms j
  | some j =>
    rw [σ, one_mul, mom_some]
    exact hx.moms j

variable (l : Leg p) {m : Mass (SplitIx p)} (hm : m.Pos)
include hm

private lemma traveler_eq (t : ℝ) (x : Row) :
    l.sign * mom traveler (l.departS m t x) =
      m traveler * (1/t * x.1 l.leaf +
        (m (station l.dst))⁻¹ * (σ l.dst * mom l.dst x)) := by
  rw [σ_dst, ← mul_vel hm, mul_left_comm,
    sub_eq_iff_eq_add.mp (l.vel_dst hm t x), endVS_apply,
    mul_add, ← mul_assoc, ← mul_div_assoc, sign_mul_self,
    vel_apply, ← l.mom_start hm t x l.dst_ne_src, mul_left_comm]

private lemma leaf_eq (t : ℝ) (x : Row) :
    (l.S m t x).2 l.leaf = x.2 l.leaf + l.sign * mom traveler (l.departS m t x) := by
  have cases : some l.leaf = l.dst ∧ l.sign = 1 ∨ some l.leaf = l.src ∧ l.sign = -1 := by
    obtain ⟨_, _|_⟩ := l
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  rw [← mom_some, ← mom_some]
  rcases cases with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h, h', one_mul, l.mom_dst hm]
  · rw [h, h', neg_one_mul, l.mom_end hm t x l.dst_ne_src.symm, l.mom_src hm,
      add_neg_cancel_right]

lemma other_momentum (t : ℝ) (x : Row) {j : Fin p} (hj : j ≠ l.leaf) :
    (l.S m t x).2 j = x.2 j := by
  have h : some j ≠ l.src ∧ some j ≠ l.dst := by
    obtain ⟨k, _|_⟩ := l
    · exact ⟨Option.some_ne_none _, fun e => hj (Option.some.inj e)⟩
    · exact ⟨fun e => hj (Option.some.inj e), Option.some_ne_none _⟩
  rw [← mom_some, ← mom_some, l.mom_end hm t x h.2, l.mom_start hm t x h.1]

variable {t : ℝ} (ht : 0 < t) {x : SiteRow (Fin p)} (hx : Nonneg x)
include ht hx

private lemma traveler_nonneg : 0 ≤ l.sign * mom traveler (l.departS m t x) := by
  rw [l.traveler_eq hm]
  exact mul_nonneg (hm _).le (add_nonneg
    (mul_nonneg (one_div_pos.mpr ht).le (hx.gaps _))
    (mul_nonneg (inv_pos.mpr (hm _)).le (station_nonneg hx _)))

lemma mom_le (j) : x.2 j ≤ (l.S m t x).2 j := by
  by_cases hj : j = l.leaf
  · rw [hj, l.leaf_eq hm]
    exact le_add_of_nonneg_right (l.traveler_nonneg hm ht hx)
  · exact (l.other_momentum hm t _ hj).ge

private lemma station_le (i) :
    σ i * mom i x ≤ σ i * mom (station i) (l.departS m t x) := by
  by_cases hi : i = l.src
  · rw [hi, l.mom_src hm t, mul_add, σ_src]
    apply add_le_of_nonpos_right
    rw [neg_mul, neg_nonpos]
    exact l.traveler_nonneg hm ht hx
  · rw [l.mom_start hm t x hi]

lemma gap_lower (j : Fin p) :
    x.1 j + t * ((m none)⁻¹ * ∑ k, x.2 k) ≤ (l.S m t x).1 j := by
  rw [← gap_some (x := l.S m t x), l.gap_S hm ht, gap_some]
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_left _ ht.le
  rw [sub_eq_add_neg, vel_apply, vel_apply, ← mul_neg]
  have h₁ := (station_nonneg hx (some j)).trans (l.station_le hm ht hx _)
  have h₂ := l.station_le hm ht hx none
  rw [σ, one_mul] at h₁
  rw [base, σ, neg_one_mul] at h₂
  exact (mul_le_mul_of_nonneg_left h₂ (inv_pos.mpr (hm _)).le).trans
    (le_add_of_nonneg_left (mul_nonneg (inv_pos.mpr (hm _)).le h₁))

lemma gap_le (j) : x.1 j ≤ (l.S m t x).1 j :=
  le_trans (le_add_of_nonneg_right (mul_nonneg ht.le
    (mul_nonneg (inv_pos.mpr (hm none)).le
      (Finset.sum_nonneg (s := Finset.univ) fun k _ => hx.moms k)))) (l.gap_lower hm ht hx j)

lemma link_S : Link l x (l.S m t x) where
  nonneg := ⟨fun j => (hx.gaps j).trans (l.gap_le hm ht hx j),
    fun j => (hx.moms j).trans (l.mom_le hm ht hx j)⟩
  gap j hj := hj.trans_le (l.gap_le hm ht hx j)
  mom j hj := hj.trans_le (l.mom_le hm ht hx j)
  visit hj := by
    rw [l.leaf_eq hm, l.traveler_eq hm]
    exact add_pos_of_nonneg_of_pos (hx.moms _) (mul_pos (hm _)
      (add_pos_of_pos_of_nonneg (mul_pos (one_div_pos.mpr ht) hj)
        (mul_nonneg (inv_pos.mpr (hm _)).le (station_nonneg hx _))))
  spread j hj i := by
    refine lt_of_lt_of_le ?_ (l.gap_lower hm ht hx i)
    exact add_pos_of_nonneg_of_pos (hx.gaps i) (mul_pos ht (mul_pos (inv_pos.mpr (hm _))
      (Finset.sum_pos' (fun k _ => hx.moms k) ⟨j, Finset.mem_univ _, hj⟩)))

lemma link_stepS {g : Gain} (hg : g.Pos) : Link l x (l.stepS m g t x) := by
  rw [stepS_apply]
  exact (l.link_S hm ht hx).scale (inv_pos.mpr hg.1) (inv_pos.mpr hg.2)

end Leg

/-! ### Along a chain -/

namespace SiteCone

variable {P : ℕ}

structure Chain (r : Fin P → Leg p) (y : Fin (P+1) → Row) : Prop where
  start : Nonneg (y 0)
  link (i) : Link (r i) (y i.castSucc) (y i.succ)

namespace Chain

variable {r : Fin P → Leg p} {y : Fin (P+1) → SiteRow (Fin p)}

lemma mk_induction (h₀ : Nonneg (y 0))
    (hs : ∀ i : Fin P, Nonneg (y i.castSucc) → Link (r i) (y i.castSucc) (y i.succ)) :
    Chain r y := by
  have hy (i) : Nonneg (y i) := by
    induction i using Fin.induction with
    | zero => exact h₀
    | succ i h => exact (hs i h).nonneg
  exact ⟨h₀, fun i => hs i (hy _)⟩

variable (h : Chain r y)
include h

lemma nonneg (i) : Nonneg (y i) := by
  induction i using Fin.induction with
  | zero => exact h.start
  | succ i _ => exact (h.link i).nonneg

lemma gap (j) : Monotone (fun i => 0 < (y i).1 j) :=
  Fin.monotone_iff_le_succ.mpr fun i => (h.link i).gap j

lemma mom (j) : Monotone (fun i => 0 < (y i).2 j) :=
  Fin.monotone_iff_le_succ.mpr fun i => (h.link i).mom j

lemma bright (hb : Bright (y 0)) (i) : Bright (y i) :=
  fun j => h.gap j (Fin.zero_le i) (hb j)

lemma spread (i : Fin P) {j} (hj : 0 < (y 0).2 j) : Bright (y (Fin.last P)) :=
  have hb := (h.link i).spread j (h.mom j (Fin.zero_le _) hj)
  fun k => h.gap k (Fin.le_last _) (hb k)

variable (hv : ∀ j, ∃ i, (r i).leaf = j)
include hv

lemma visit {j} (hj : 0 < (y 0).1 j) : 0 < (y (Fin.last P)).2 j := by
  obtain ⟨i, rfl⟩ := hv j
  exact h.mom _ (Fin.le_last _) ((h.link i).visit (h.gap _ (Fin.zero_le _) hj))

lemma strict_last (hb : Bright (y 0)) : Strict (y (Fin.last P)) :=
  ⟨h.bright hb _, fun j => h.visit hv (hb j)⟩

/-- A closed nonzero chain visiting every leaf must lie in the strict cone. -/
lemma strict_of_closed (hc : y (Fin.last P) = y 0) (hn : y 0 ≠ 0) : Strict (y 0) := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < (y 0).2 j := by
    by_contra! h₂
    apply hn
    apply Prod.ext
    · ext j
      apply le_antisymm _ (h.start.gaps j)
      exact le_of_not_gt fun he => (h₂ j).not_gt (hc ▸ h.visit hv he)
    · ext j
      exact le_antisymm (h₂ j) (h.start.moms j)
  obtain ⟨i, _⟩ := hv j
  exact hc ▸ h.strict_last hv (hc ▸ h.spread i hj)

end Chain
end SiteCone
end OAI.MathematicalPhysics.NewtonianGravity.One

namespace OAI.MathematicalPhysics.NewtonianGravity.One

/-! ### Dominant return map and its rank-one limit -/

open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastBoxCLM

variable {p P : ℕ}
local notation "Row" => SiteRow (Fin p)

namespace RowEnd

/-- Target return matrix with prescribed basis, rates and multiplier. -/
@[expose] def target (B : RowEnd p) (r : Fin p → ℝ) (χ : ℝ) : RowEnd p :=
  B * diag r (fun i => χ / r i) * B.inverse

lemma target_apply {B : RowEnd p} (hB : B.IsInvertible)
    (r : Fin p → ℝ) (χ : ℝ) (x : Row) :
    B.target r χ (B x) = B (diag r (fun i => χ / r i) x) := by
  rw [target, mul_apply_eq_comp, mul_apply_eq_comp, hB.inverse_apply_self]

lemma target_col {B : RowEnd p} (hB : B.IsInvertible)
    (r : Fin p → ℝ) (χ : ℝ) (i) :
    B.target r χ (B.col i) = r i • B.col i := by
  rw [col, target_apply hB, diag_horiz, map_smul]

variable [NeZero p]

structure Rates (r : Fin p → ℝ) : Prop where
  leading : r 0 = 1
  pos (i) : 0 < r i
  anti : StrictAnti r

structure Dominant (T B : RowEnd p) (r : Fin p → ℝ) (χ : ℝ) : Prop extends Rates r where
  invertible : B.IsInvertible
  eqn : T = B.target r χ
  chi_pos : 0 < χ
  gap (i) : χ < r i ^ 2

namespace Dominant

variable {T B : RowEnd p} {r : Fin p → ℝ} {χ : ℝ} (h : Dominant T B r χ)

private lemma tendsto_decay {a : ℝ} (ha : 0 < a) (ha' : a < 1) (b : ℝ) :
    Tendsto (fun n : ℕ => a ^ n * b) atTop (𝓝 0) := by
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha').mul_const b

omit [NeZero p] in
private lemma tendsto_v {f : ℕ → V p} {x : V p}
    (hf : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (x i))) :
    Tendsto f atTop (𝓝 x) :=
  ((PiLp.continuous_toLp 2 _).tendsto x.ofLp).comp
    (show Tendsto (fun n => (f n).ofLp) atTop (𝓝 x.ofLp) from tendsto_pi_nhds.mpr hf)

omit [NeZero p] in
private lemma tendsto_row {f : ℕ → Row} {x : Row}
    (h₁ : ∀ i, Tendsto (fun n => (f n).1 i) atTop (𝓝 (x.1 i)))
    (h₂ : ∀ i, Tendsto (fun n => (f n).2 i) atTop (𝓝 (x.2 i))) :
    Tendsto f atTop (𝓝 x) :=
  (tendsto_v (f := fun n => (f n).1) h₁).prodMk_nhds (tendsto_v (f := fun n => (f n).2) h₂)

include h

lemma fixed : T (B.col 0) = B.col 0 := by
  rw [h.eqn, target_col h.invertible, h.leading, one_smul]

private lemma pull (x : Row) :
    B.inverse (T x) = diag r (fun i => χ / r i) (B.inverse x) := by
  rw [h.eqn, target, mul_apply_eq_comp, mul_apply_eq_comp,
    h.invertible.inverse_apply_self]

private lemma fst_pow (x : Row) (n : ℕ) (i) :
    (B.inverse ((T^n) x)).1 i = r i ^ n * (B.inverse x).1 i := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul]; rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, h.pull, diag_fst_apply, ih, pow_succ', mul_assoc]

private lemma snd_pow (x : Row) (n : ℕ) (i) :
    (B.inverse ((T^n) x)).2 i = (χ / r i) ^ n * (B.inverse x).2 i := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul]; rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, h.pull, diag_snd_apply, ih, pow_succ', mul_assoc]

private lemma tendsto_pull (x : Row) :
    Tendsto (fun n : ℕ => B.inverse ((T^n) x)) atTop
      (𝓝 ((B.inverse x).1 0 • horiz 0)) := by
  apply tendsto_row
  · intro i
    simp only [h.fst_pow, horiz, Prod.smul_fst, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply]
    split
    · subst i
      simp only [h.leading, one_pow, one_mul, mul_one]
      exact tendsto_const_nhds
    next hi =>
      rw [mul_zero]
      exact tendsto_decay (h.pos i)
        ((h.anti ((Fin.zero_le i).lt_of_ne (Ne.symm hi))).trans_eq h.leading) _
  · intro i
    simp only [h.snd_pow, horiz, Prod.smul_snd, smul_zero, PiLp.zero_apply]
    have hlt : χ / r i < r i := (div_lt_iff₀ (h.pos i)).mpr (by rw [← sq]; exact h.gap i)
    exact tendsto_decay (div_pos h.chi_pos (h.pos i))
      (hlt.trans_le ((h.anti.antitone (Fin.zero_le i)).trans_eq h.leading)) _

/-- Powers converge to the rank-one projector. -/
lemma tendsto_pow (x : Row) :
    Tendsto (fun n : ℕ => (T^n) x) atTop (𝓝 ((B.inverse x).1 0 • B.col 0)) := by
  simpa only [Function.comp_def, h.invertible.self_apply_inverse, map_smul, col] using
    (B.continuous.tendsto _).comp (h.tendsto_pull x)

open SiteCone

private lemma projection (x : Row) (hx : Nonneg x)
    (ht : ∀ x, Nonneg x → Nonneg (T x)) :
    Nonneg ((B.inverse x).1 0 • B.col 0) := by
  apply nonneg_of_tendsto (h.tendsto_pow x)
  apply Eventually.of_forall
  intro n
  induction n with
  | zero => rw [pow_zero]; exact hx
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact ht _ ih

private lemma project_col (a : ℝ) :
    (B.inverse (a • B.col 0)).1 0 = a := by
  rw [col, map_smul, h.invertible.inverse_apply_self]
  simp only [horiz, Prod.smul_fst, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
    PiLp.single_apply, ite_true, mul_one]

variable (ht : ∀ x, Nonneg x → Nonneg (T x))
include ht

/-- The leading coefficient cannot vanish on the interior: otherwise,
perturbing slightly in both directions along the leading mode would put
a nonzero vector and its negative in the cone. -/
private lemma coeff_ne (x : Row) (hx : Strict x) :
    (B.inverse x).1 0 ≠ 0 := by
  intro e
  have hs : ∀ᶠ t : ℝ in 𝓝 0, Nonneg (t • B.col 0) := by
    have hc : Tendsto (fun t : ℝ => x + t • B.col 0) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ => x + t • B.col 0) :=
        continuous_const.add (continuous_id'.smul continuous_const)
      simpa only [zero_smul, add_zero] using hc.tendsto (0 : ℝ)
    filter_upwards [hx.eventually hc] with t hs
    simpa only [map_add, Prod.fst_add, PiLp.add_apply, e, zero_add, h.project_col] using
      h.projection _ hs.nonneg ht
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ)
  obtain ⟨t, ⟨ht', ht''⟩, hp⟩ :=
    (((hs.and (hn.eventually hs)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  rw [neg_smul] at ht''
  have c := h.project_col t
  rw [ht'.eq_zero_of_neg ht'', map_zero] at c
  exact (show 0 < t from hp).ne c

/-- Positivity improving along fixed vectors forces the leading vector
to be strictly positive up to sign. -/
lemma strict_projection (x : Row) (hx : Strict (T x))
    (hs : ∀ y, Nonneg y → T y = y → y ≠ 0 → Strict y) :
    Strict ((B.inverse x).1 0 • B.col 0) := by
  have e : (B.inverse (T x)).1 0 = (B.inverse x).1 0 := by
    rw [h.pull, diag_fst_apply, h.leading, one_mul]
  rw [← e]
  apply hs _ (h.projection _ hx.nonneg ht)
  · rw [map_smul, h.fixed]
  · intro he
    have c := h.project_col ((B.inverse (T x)).1 0)
    rw [he, map_zero] at c
    exact h.coeff_ne ht (T x) hx c.symm

end Dominant
end RowEnd

open SiteCone

namespace SiteCone

/-- Unit gaps with zero momenta, useful when going in both directions. -/
@[expose] def anchor (p : ℕ) : SiteRow (Fin p) :=
  (WithLp.toLp 2 (fun _ => 1), 0)

lemma nonneg_anchor : Nonneg (anchor p) := ⟨fun _ => zero_le_one, fun _ => le_rfl⟩
lemma bright_anchor : Bright (anchor p) := fun _ => zero_lt_one

lemma Strict.of_smul {x : Row} {a : ℝ} (hx : Strict (a • x)) (ha : 0 < a) :
    Strict x :=
  ⟨fun j => pos_of_mul_pos_right (hx.bright j) ha.le,
    fun j => pos_of_mul_pos_right (hx.moms j) ha.le⟩

lemma Strict.orientation [NeZero p] {x : Row} {a : ℝ} (hx : Strict (a • x)) :
    Strict x ∨ Strict (-x) := by
  have h : 0 < a * x.1 0 := hx.bright 0
  rcases mul_pos_iff.mp h with h | h
  · exact Or.inl (hx.of_smul h.1)
  · exact Or.inr (Strict.of_smul (by rw [neg_smul_neg]; exact hx) (neg_pos.mpr h.1))

end SiteCone

namespace Route

variable (r : Route p P) {m : Mass (SplitIx p)} {g : Gain} {t : Fin P → ℝ}
  (hm : m.Pos) (hg : g.Pos) (ht : ∀ i, 0 < t i) (hv : ∀ j, ∃ i, (r i).leaf = j)
include hm hg ht

lemma chain {x : Row} (hx : Nonneg x) : Chain r (fun i => r.pre m g t i x) := by
  apply Chain.mk_induction
  · rw [pre_zero]
    exact hx
  · intro i hi
    rw [pre_succ, mul_apply_eq_comp]
    exact (r i).link_stepS hm (ht i) hi hg

lemma bright_pre {x : Row} (hx : Nonneg x) (hb : Bright x) (i) : Bright (r.pre m g t i x) :=
  (r.chain hm hg ht hx).bright (by rw [pre_zero]; exact hb) i

lemma bright_S_pre {x : Row} (hx : Nonneg x) (hb : Bright x) (i : Fin P) :
    Bright ((r i).S m (t i) (r.pre m g t i.castSucc x)) :=
  ((r i).link_S hm (ht i) ((r.chain hm hg ht hx).nonneg _)).bright
    (r.bright_pre hm hg ht hx hb _)

include hv

lemma strict_last {x : Row} (hx : Nonneg x) (hb : Bright x) :
    Strict (r.pre m g t (Fin.last _) x) :=
  (r.chain hm hg ht hx).strict_last hv (by rw [pre_zero]; exact hb)

lemma strict_projection [NeZero p] {B : RowEnd p} {rate : Fin p → ℝ} {χ : ℝ}
    (d : RowEnd.Dominant (r.pre m g t (Fin.last _)) B rate χ) :
    Strict ((B.inverse (anchor p)).1 0 • B.col 0) := by
  apply d.strict_projection (fun _ hx => (r.chain hm hg ht hx).nonneg _)
    _ (r.strict_last hm hg ht hv nonneg_anchor bright_anchor)
  intro y hy ey ny
  have ho : r.pre m g t 0 y = y := by rw [pre_zero]; rfl
  have hs := (r.chain hm hg ht hy).strict_of_closed hv (ey.trans ho.symm) (ho.symm ▸ ny)
  rwa [ho] at hs

end Route

/-! ### Central frame positivity -/

namespace HalfModes

variable [NeZero p] {A : Type}

/-- Positive leading coefficient at the center and positive gaps
throughout all legs on all words. -/
structure Positive (M : HalfModes p P A) (m : Mass (SplitIx p)) (r : Row) : Prop where
  leading : 0 < (M.base.inverse r).1 0
  src {n} (w : Fin n → A) (a : A) (i : Fin P) (j : Fin p) :
    0 < (M.pre m a i.castSucc (M.cycle n (M.prodChi w) r)).1 j
  dst {n} (w : Fin n → A) (a : A) (i : Fin P) (j : Fin p) :
    0 < ((M.route i).S m (M.dur m a i)
      (M.pre m a i.castSucc (M.cycle n (M.prodChi w) r))).1 j

namespace Valid

variable {M : HalfModes p P A} {m : Mass (SplitIx p)}
  (v : M.Valid m) (hm : m.Pos)

include v

lemma dominant (a : A) :
    RowEnd.Dominant (M.pre m a (Fin.last _)) M.base M.rate (M.chi a) where
  leading := v.rate_zero
  pos := v.rate_pos
  anti := v.rate_anti
  invertible := v.base_symplectic.isInvertible
  eqn := by
    rw [v.return_eq]
    simp only [cycle, pow_one, RowEnd.target]
  chi_pos := v.chi_pos a
  gap := v.gap a

private structure First (M : HalfModes p P A) (m : Mass (SplitIx p))
    (a : A) (r : Row) : Prop where
  src (i : Fin P) : Bright (M.pre m a i.castSucc r)
  dst (i : Fin P) : Bright ((M.route i).S m (M.dur m a i) (M.pre m a i.castSucc r))
  last : Strict (M.pre m a (Fin.last _) r)

omit v [NeZero p] in
private lemma First.eventually {a : A} {r : Row} (h : First M m a r) :
    ∀ᶠ x in 𝓝 r, First M m a x := by
  have c (i) := (M.pre m a i).continuous.tendsto r
  have hs : ∀ᶠ x in 𝓝 r, ∀ i : Fin P, Bright (M.pre m a i.castSucc x) :=
    eventually_all.mpr fun i => (h.src i).eventually (c _)
  have hd : ∀ᶠ x in 𝓝 r, ∀ i : Fin P,
      Bright ((M.route i).S m (M.dur m a i) (M.pre m a i.castSucc x)) :=
    eventually_all.mpr fun i => (h.dst i).eventually
      ((((M.route i).S m (M.dur m a i)).continuous.tendsto _).comp (c _))
  filter_upwards [hs, hd, h.last.eventually (c _)] with x hx hy hz
  exact ⟨hx, hy, hz⟩

include hm

private lemma first {r : Row} (hr : Nonneg r) (hb : Bright r) (a : A) :
    First M m a r where
  src _ := M.route.bright_pre hm (v.gain_pos a) (v.duration_pos a) hr hb _
  dst _ := M.route.bright_S_pre hm (v.gain_pos a) (v.duration_pos a) hr hb _
  last := M.route.strict_last hm (v.gain_pos a) (v.duration_pos a) v.visits hr hb

private lemma positive_of_first {r : Row} (hl : 0 < (M.base.inverse r).1 0)
    (h : ∀ a, First M m a r) :
    M.Positive m r := by
  have allWords {n} (w : Fin n → A) : ∀ a, First M m a (M.cycle n (M.prodChi w) r) := by
    induction n with
    | zero =>
      rw [prodChi_zero, v.cycle_zero]
      exact h
    | succ n ih =>
      rw [prodChi_succ, v.cycle_succ, mul_apply_eq_comp]
      have hs := (ih (w ∘ Fin.castSucc) (w (Fin.last _))).last
      exact v.first hm hs.nonneg hs.bright
  exact ⟨hl, fun w a i => (allWords w a).src i, fun w a i => (allWords w a).dst i⟩

variable [NeZero P] [Nonempty A]

lemma leading_anchor : 0 < (M.base.inverse (anchor p)).1 0 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have hs := M.route.strict_projection hm (v.gain_pos a) (v.duration_pos a) v.visits
    (v.dominant a)
  have hb := (v.tests a 0).src.gap_pos 0
  rw [Fin.castSucc_zero, pre_zero] at hb
  exact pos_of_mul_pos_left (hs.bright 0) hb.le

/-- Strict positivity at the end of the first period suffices to propagate
through arbitrary further words. Thus, to get positivity in a neighborhood,
we need only check finitely many tests. -/
lemma eventually_positive [Finite A] :
    ∀ᶠ r in 𝓝 (anchor p), M.Positive m r := by
  have hl : ∀ᶠ r in 𝓝 (anchor p), 0 < (M.base.inverse r).1 0 :=
    (SiteCone.coord (M.base.inverse.continuous.tendsto _).fst_nhds 0).eventually
      (lt_mem_nhds (v.leading_anchor hm))
  have hs : ∀ᶠ r in 𝓝 (anchor p), ∀ a, First M m a r :=
    eventually_all.mpr fun a => (v.first hm nonneg_anchor bright_anchor a).eventually
  exact (hl.and hs).mono fun _ h => v.positive_of_first hm h.1 h.2

end Valid
end HalfModes
end OAI.MathematicalPhysics.NewtonianGravity.One
