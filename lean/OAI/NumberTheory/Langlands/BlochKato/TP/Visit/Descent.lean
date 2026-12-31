module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Season

/-!
# Return flight and cooling
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Tower Reel Filter Set

variable {E : Point} {F : Flight E} {W : ℕ}

namespace Reel.Live
variable {R : Reel E} {K : ℕ} {m : ℝ}

private theorem move (a : R.Live) (h : R.Price K m) (p : 0 ≤ m)
    {v w u q} (c : Clip v w q) (d : Clip v u q) (e : span u = 1)
    {r} (l : 0 < r) :
    Fare E ((R.T w).B r)
      (R.comp v q w u ⁻¹' (R.T u).B (((2^K)^2)*r)) (m/2) := by
  have f := a.cut h p d (show 0 < 2^K * r by positivity) le_rfl
  rw [e, mul_one, ← mul_assoc, ← pow_two] at f
  exact (f.pull (R.i _ _)).onSet (h.rise c.pos c.le r l)

theorem cruise (a : R.Live) (h : R.Price K m) (p : 0 ≤ m) (q : Purse) (j : Fin W)
    {r} (l : 0 < r) :
    Fare E ((R.T (brim q j)).B r)
      (R.back q j ⁻¹' (R.T 0).B (((2^K)^4)*r)) m := by
  rw [show (4:ℕ)=2+2 from rfl, pow_add, mul_assoc]
  have f := a.move h p (leaf_out j) (clip j) span_zero
    (show 0 < (2^K)^2*r by positivity)
  exact ((a.move h p (clip_brim q j) (leaf_in j) (span_leaf j) l).trans
    (f.pull _)).up (by linarith)

end Reel.Live

theorem eventually_absorb (C : ℝ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ n : ℕ in atTop, C ≤ ε * n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C/ε))]
    with n h using (div_le_iff₀' p).mp h

namespace Exhibit.Season
variable {G : Exhibit F} (a : G.Season)
include a

private theorem freeze_one (i : Probe) (D : ℕ) {δ ε b : ℝ}
    (l : 0 < δ) (e : 0 < ε) (p : 1 ≤ b) :
    ∀ᶠ n in atTop, ∀ j : Fin (size n),
      Fare E (F.Xeno (b * slipstream n) (rest j) ∩ F.Lite i.1 i.2 (rest j) (jump n ^ D))
        (F.S.toe F.q j ⁻¹' F.cold i (δ / jump n)) (ε * n) := by
  let η : ℝ := ε / 2 / (D + 2)
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨C, c, h⟩ := a.flies.back i.1 i.2 b η i.2.2 p hp
  filter_upwards [slip_lim ((2^G.K)^4*C) l, eventually_absorb (C+G.m i.title)
    (half_pos e)] with n hn fee j
  rw [mul_assoc] at hn
  have cp := mul_pos (zero_lt_one.trans_le c) (slip_pos n)
  have lr := (slip_le n).trans (one_le_pow₀ (jump_ge n) (n:=D))
  have live := a.live i.title
  have f : Fare E _ (F.Lite i.1 i.2 (rest j) (C * slipstream n)) _ :=
    Fare.mk
      (add_nonneg (by positivity)
        (mul_nonneg hp.le (Real.log_nonneg ((one_le_div (slip_pos _)).mpr lr))))
      (((live _ (clip_brim F.q j).pos).tight cp).pre (E.equivar_linearMap _))
      (h _ (span_rest_ge j) _ _ (slip_pos _) lr)
  have next := (live.cruise (a.price _) (a.mass _) F.q j cp).pull (F.read i.1 i.2 (rest j))
  refine ((f.trans next).give ?_).up ?_
  · intro x hx
    change G.post i.title _ (F.S.toe _ _ x) ∈ ((G.showAt i.title).T 0).B _
    rw [← a.sol.toe_map (a.splits _) (a.nat _)]
    exact (live _ (by simp)).mono (by positivity) hn hx
  · have hη := mul_le_mul_of_nonneg_left (slip_log D n) hp.le
    rw [← mul_assoc, show η * (D+2) = ε/2 by unfold η; field_simp] at hη
    linarith only [hη, fee]

theorem descend (D : ℕ) {b ε : ℝ} (p : 1 ≤ b) (e : 0 < ε) :
    ∃ s, ∀ᶠ n in atTop, ∀ j : Fin (size n),
      Fare E (F.Peak D s j ∩ F.Xeno (b * slipstream n) (rest j))
        (F.S.toe F.q j ⁻¹' (F.S.T 0).B (jump n)⁻¹) (ε * n) := by
  obtain ⟨s, δ, l, h⟩ := a.chill D (ε/2) (half_pos e)
  let η := ε/2 / ((s.card : ℝ) + 1)
  have hp : 0 < η := by unfold η; positivity
  refine ⟨s, ?_⟩
  filter_upwards [(eventually_all_finset s).mpr (fun i _ => a.freeze_one i D l hp p)] with n f j
  let S := F.Peak D s j ∩ F.Xeno (b * slipstream n) (rest j)
  have all := Fare.pack s (fun i hi =>
    (f i hi j).onSet (C:=S) (fun _ x => ⟨x.2, x.1.2 i hi⟩))
  refine (all.step (((h n).pull (F.S.toe F.q j)).onSet (fun _ x =>
    ⟨x.1.1.1, fun i hi => mem_iInter₂.mp x.2 i hi⟩))).up ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← add_mul]
  have q : (s.card+1 : ℝ) * η = ε/2 := by unfold η; field_simp
  exact mul_le_mul_of_nonneg_right (by linarith only [q, hp]) (by positivity)
