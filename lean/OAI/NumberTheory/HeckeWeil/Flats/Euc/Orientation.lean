module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Beacon
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Cycle

/-! The finite orientation frame.

Choose `m` then `L` for `Cycle` estimates, choose finite palette by `beacon`, round caps up
slightly to positive rationals (positive integer lengths unchanged), and finally choose
large catalyst weight `h` to handle the case of significant deficit.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

lemma cover (x ε : ℝ) (h : 0 ≤ x) (pos : 0 < ε) :
    ∃ q : ℚ, 0 < q ∧ x ≤ q ∧ (q : ℝ) ≤ x + ε ∧
      ∀ n : ℕ, 0 < n → x = n → q = n := by
  by_cases t : ∃ n : ℕ, 0 < n ∧ x = n
  · obtain ⟨n, p, rfl⟩ := t
    exact ⟨n, by positivity, by simp, by push_cast; linarith,
      fun i _ e => by exact_mod_cast e⟩
  · obtain ⟨q, l, u⟩ := exists_rat_btwn (show x < x + ε by linarith)
    exact ⟨q, by exact_mod_cast h.trans_lt l, l.le, u.le,
      fun i p e => (t ⟨i, p, e⟩).elim⟩

lemma axisDist {k : ℕ} (i : Fin k) (m : ℕ) :
    dist ((m : ℝ) • unit i) ((-(m : ℝ)) • unit i) = ((2 * m : ℕ) : ℝ) := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, norm_unit, mul_one, Real.norm_of_nonneg]
  · push_cast; ring
  · rw [sub_neg_eq_add]; positivity

instance [Laws] : FrameAPI where
  orientation k k0 short η pos := by
    classical
    obtain ⟨m, pay⟩ := exists_nat_gt (3 * (k : ℝ) / η)
    have mp : 0 < m := by
      exact_mod_cast (show 0 < (m : ℝ) from (lt_of_le_of_lt (by positivity) pay))
    let L := 4 * m ^ 3
    have lp : 0 < L := by unfold L; positivity
    obtain ⟨c, works⟩ := beacon k0 short L pos
    have M_pos := lp.trans_le c.le
    choose cap cp cap_lo cap_hi round using
      fun x y : c.t => cover (dist x.val y.val) _ dist_nonneg c.pos
    obtain ⟨h, hh⟩ := exists_nat_gt ((1 + (k : ℝ) * L) / c.ε)
    have hp : 0 < (h : ℝ) := (lt_trans (by have := c.pos; positivity) hh)
    let f : Frame k := {
      M := c.M
      L
      h
      m
      M_pos
      L_pos := lp
      h_pos := by exact_mod_cast hp
      m_pos := mp
      le := c.le
      Site := c.t
      finite := c.finite.to_subtype
      center := ⟨_, c.zero⟩
      diode := fun a => ⟨_, c.lamp a⟩
      plus := fun i => ⟨_, c.plus i⟩
      minus := fun i => ⟨_, c.minus i⟩
      mark := Subtype.val
      mark_center := rfl
      mark_plus := fun i => smul_unit i _
      mark_minus := fun i => smul_unit i _
      cap
      cap_pos := cp
      cap_mark := cap_lo
      cap_cost := fun i =>
        (round ⟨_, c.plus i⟩ ⟨_, c.minus i⟩ (2 * c.M) (by positivity)
          (axisDist i c.M)).trans (by simp)
      splice := 1 / m
      splice_pos := by positivity }
    have cost : f.Costs η := by
      constructor
      · intro a
        have e := round f.center (f.diode a) L lp (by
          change dist 0 (lamp (L : ℝ) a) = _
          unfold lamp; split <;> simp [norm_smul])
        change (cap f.center (f.diode a) : ℝ) ≤ (L : ℝ)
        rw [e]
        simp
      · change (m : ℝ) * ((1 / m : ℚ) : ℝ) ≤ _
        push_cast
        field_simp; exact le_rfl
      · simp [f, L]
      · exact ((div_lt_iff₀' pos).mp pay).le
    refine ⟨f, cost.valid ?_⟩
    -- Edge estimate by cases on deficit.
    intro S p r s pair
    rw [show f.h = h by rfl, show f.L = L by rfl]
    by_cases good : 2 * f.credit - (f.catalyst p r + f.catalyst p s) ≤ c.ε
    swap
    · let a : Axis k := (false, ⟨0, k0⟩)
      use a
      have nn : 0 ≤ (k : ℝ) * f.probe p r s a := mul_nonneg (by positivity) (d_nn ..)
      have b := ((div_lt_iff₀ c.pos).mp hh).trans
        (mul_lt_mul_of_pos_left (not_le.mp good) hp)
      linarith [pair.link f.center]
    -- Small deficit: apply `Beacon`.
    let row : Bool → f.Row S := fun b => if b then s else r
    have fits (b) : f.Fits p (row b) := by
      cases b
      · exact pair.source
      · exact pair.target
    have loss (b) : f.credit - f.catalyst p (row b) ≤ c.ε := by
      unfold row
      split <;> linarith only [good, pair.source.credit, pair.target.credit]
    let base (x : Space k) : c.t := if h : x ∈ c.t then ⟨x, h⟩ else f.center
    let q := p.pull (fun a : Bool × Space k => row a.1 (base a.2))
    have pull (a b) {x y} (hx : x ∈ c.t) (hy : y ∈ c.t) :
        q.d (a, x) (b, y) = p.d (row a ⟨x, hx⟩) (row b ⟨y, hy⟩) := by
      simp [q, base, hx, hy]
    have holds : c.Holds q := by
      constructor
      · intro b x hx y hy
        rw [pull _ _ hx hy]
        exact (fits b _ _).trans (cap_hi _ _)
      · intro x hx; rw [pull _ _ hx hx]; exact pair.link ⟨_, hx⟩
      · intro b j
        rw [d_comm, pull _ _ (c.plus j) (c.minus j)]
        exact sub_le_iff_le_add'.mp (((fits b).defect j).trans (loss b))
    obtain ⟨a, axis⟩ := works q holds
    rw [pull _ _ c.zero c.zero, pull _ _ c.zero (c.lamp a)] at axis
    change p.d (r f.center) (s f.center) + _ ≤ k * f.probe p r s a + η at axis
    refine ⟨a, ?_⟩
    linarith only [axis, mul_le_mul_of_nonneg_left pair.credit hp.le]

end OAI.NumberTheory.HeckeWeil.Flats.Euc
