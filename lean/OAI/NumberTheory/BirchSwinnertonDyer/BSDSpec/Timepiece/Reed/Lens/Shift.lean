module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.LensAPI

/-!
# Depth approximation

Approximate real depths from below by rational depths (keeping
rational ones fixed), with convergence of bills.
-/

noncomputable section
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Lens

open BSD BSD.Common.Hodge
open Filter Topology
open scoped Classical

variable {p : Nat.Primes} {M I : Type} [Fintype I]
variable {n : I → ℕ}
variable {T : Test (Cp p) M} {j : ℕ}

private def eps (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

private theorem ep (j : ℕ) : 0 ≤ eps j := by unfold eps; positivity

private theorem depth_exists (b : Ball (Cp p)) :
    ∃ d : ℕ → ℝ, Monotone d ∧ ∀ j,
      0 ≤ d j ∧ d j ≤ b.depth ∧ b.depth - eps j ≤ d j ∧
        (∃ q : ℚ, d j = ↑q) ∧ (b.Rational → d j = b.depth) := by
  by_cases h : b.Rational
  · exact ⟨fun _ => b.depth, monotone_const, fun j =>
      ⟨b.nonneg, le_rfl, sub_le_self _ (ep j), h, fun _ => rfl⟩⟩
  have anti j : b.depth - eps j < b.depth - eps (j + 1) :=
    sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)) _
  choose q lo hi using fun j => exists_rat_btwn (anti j)
  refine ⟨fun j => max 0 (q j : ℝ), monotone_nat_of_le_succ (fun j =>
    max_le_max le_rfl ((hi j).trans (lo (j + 1))).le), fun j =>
      ⟨le_max_left .., max_le b.nonneg ((hi j).le.trans (sub_le_self _ (ep _))),
        (lo j).le.trans (le_max_right ..), ⟨max 0 (q j), by push_cast; rfl⟩, fun hh => (h hh).elim⟩⟩

private def approxB (j : ℕ) (b : Ball (Cp p)) : Ball (Cp p) :=
  ⟨b.center, (depth_exists b).choose j, ((depth_exists b).choose_spec.2 j).1⟩

private theorem exactB (j : ℕ) {b : Ball (Cp p)} (h : b.Rational) : approxB j b = b := by
  have e := ((depth_exists b).choose_spec.2 j).2.2.2.2 h
  cases b
  exact Ball.mk.injEq .. |>.mpr ⟨rfl, e⟩

private theorem smallB (j : ℕ) (T : Test (Cp p) M) :
    {μ | approxB j (T.balls μ) ≠ .unit} ⊆ {μ | T.balls μ ≠ .unit} :=
  fun _ h e => h (e ▸ exactB j (b := .unit) ⟨0, (Rat.cast_zero).symm⟩)

def snap (j : ℕ) (T : Test (Cp p) M) : Test (Cp p) M :=
  ⟨approxB j ∘ T.balls, T.finite.subset (smallB _ T), T.cost⟩

theorem snap_cost : (snap j T).cost = T.cost := by unfold snap; rfl

theorem snap_rat (j) (T : Test (Cp p) M) : (snap j T).Rational :=
  fun μ => ((depth_exists (T.balls μ)).choose_spec.2 j).2.2.2.1

theorem snap_fixed (h : T.Rational) : snap j T = T := by
  cases T
  exact Test.mk.injEq .. |>.mpr ⟨funext fun μ => exactB j (h μ), rfl⟩

variable (τ : Tuning) (w : M → ℝ)

private theorem lat_depth {B C : I → Ball (Cp p)}
    (e : ∀ i, (B i).center = (C i).center) (h : ∀ i, (B i).depth ≤ (C i).depth) {d} :
    testLat n B d ≤ testLat n C d := by
  refine testLat_fee (add_le_of_nonpos_right (Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (le_contact.mpr ⟨⟨le_rfl, h i⟩, ?_⟩))))
  rw [e, chord_self]
  exact le_top

theorem bill_snap_pair {j l : ℕ} (h : j ≤ l) (T : Test (Cp p) M) :
    bill τ w {snap j T, snap l T} = bill τ w {snap j T} := by
  have sub : ({snap j T} : Finset _) ⊆ {snap j T, snap l T} := by simp
  refine le_antisymm ?_ (bill_mono τ w sub)
  obtain ⟨_, _, a, ha, hc⟩ := cover_exists {snap j T, snap l T}
  refine bill_contra τ w a ha (fun T ht => hc T (sub ht)) hc
    (Eventually.of_forall fun k x hx => ?_)
  simp only [mem_page, Finset.mem_singleton, Finset.mem_insert, forall_eq, forall_eq_or_imp] at hx ⊢
  exact ⟨hx.1, hx.2, lat_depth (B := (snap j T).balls ∘ a) (C := (snap l T).balls ∘ a)
    (fun _ => rfl)
    (fun i => (depth_exists (T.balls (a i))).choose_spec.1 h) hx.2⟩

private theorem penalty (hw : ∀ μ, 0 < w μ) (a : I → M) (k j : ℕ) (T : Test (Cp p) M) :
    ∑ i, (deg w a k i : ℝ) *
      ((T.balls (a i)).depth - contact p (T.balls (a i)) ((snap j T).balls (a i)))
      ≤ k * ((∑ i, w (a i)) * eps j) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg
  · exact Nat.floor_le (mul_nonneg (by positivity) (hw _).le)
  · refine sub_le_comm.mp (le_contact.mpr ⟨⟨sub_le_self _ (ep _),
      ((depth_exists _).choose_spec.2 j).2.2.1⟩, ?_⟩)
    exact (chord_self (T.balls (a i)).center).ge.trans' le_top
  · positivity
  · exact ep _

theorem tendsto_snap (hw : ∀ μ, 0 < w μ) (F : Finset (Test (Cp p) M)) :
    Tendsto (fun j => bill τ w (F.image (snap j))) atTop (𝓝 (bill τ w F)) := by
  obtain ⟨_, _, a, ha, hc⟩ := cover_exists F
  have hs j : ∀ T ∈ F.image (snap j), T.On a := by
    intro T hx₀
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hx₀
    exact (smallB j T).trans (hc T hT)
  let r := ∑ i, w (a i)
  have u : Tendsto (fun j => bill τ w F + r * eps j) atTop (𝓝 (bill τ w F)) := by
    have t : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_zero, add_zero] using (t.const_mul r).const_add (bill τ w F)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
  · intro j
    refine bill_contra τ w a ha (hs j) hc (Eventually.of_forall fun k x hx => ?_)
    obtain ⟨h₀, hx⟩ := mem_page.mp hx
    refine mem_page.mpr ⟨h₀, fun T ht =>
      lat_depth ?_ ?_ (hx (snap j T) (Finset.mem_image_of_mem (snap j) ht))⟩
    · exact fun _ => rfl
    · exact fun i => ((depth_exists (T.balls (a i))).choose_spec.2 j).2.1
  · intro j
    refine le_of_tendsto_of_tendsto (tendsto_fee τ w a ha (hs j))
      ((tendsto_fee τ w a ha hc).add_const _) ?_
    have nn : 0 ≤ r * eps j :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => (hw _).le) (ep _)
    filter_upwards [τ.pos] with k hk
    apply fee_shrink hk nn
    intro c hc x hx
    obtain ⟨h₀, hx⟩ := mem_plate.mp hx
    refine mem_plate.mpr ⟨scale_ball
      ((WithTop.coe_le_coe.mpr (mul_nonneg hk.le nn)).trans hc) h₀, fun T ht => ?_⟩
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ht
    refine testLat_fee ?_ (smul_testLat hc (hx T hT))
    rw [snap_cost, add_comm]
    exact add_le_add_left (penalty w hw a k j T) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Lens
