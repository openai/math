module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook.Wallet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Bits
import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook.Robust

/-!
# Codes for radar assays

Take tables and coupons with enough moment slack. The last
rounding in a table is for the prescribed (jittered) sample itself.
Part of TP AV.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook

/-! ## Table to pattern -/
section
open Real Light

/-- Numerical margins for turning a table with loss δ and
a comb with error parameter ε into a pattern. -/
private structure Slack (n h L : ℕ) (μ m B C W δ ε : ℝ) : Prop where
  enough : μ + 1 / (L:ℝ) ≤ (1-δ) * (m-ε)
  keeps : δ ≤ 1
  room : B * (1+W) ≤ L
  budget : 1 ≤ B
  coeff : 0 ≤ W
  size : L * 40 ≤ n
  precision (p : ℕ) : p < 40*n → exp (C * (p+1:ℝ)) * √h * ε ≤ 1

private lemma robust {x y x₀ y₀ E ε : ℝ} (hn : 0 ≤ E) (he : E * ε ≤ 1)
    (gap : 2 ≤ E * |x₀-y₀|) (hx : |x-x₀| ≤ ε/2) (hy : |y-y₀| ≤ ε/2) :
    1 ≤ E * |x-y| := by
  have tri : |x₀-y₀| ≤ |x-y| + ε := by
    rw [abs_sub_comm] at hx
    linarith [abs_sub_le x₀ x y, abs_sub_le x₀ y y₀]
  linarith [mul_le_mul_of_nonneg_left tri hn]

private lemma cap {L n p : ℕ} (size : L * 40 ≤ n) (hp : p < 40*n) :
    L * (p+1) ≤ (n+1)^30 :=
  calc
    _ ≤ L * (40*n) := Nat.mul_le_mul_left _ hp
    _ ≤ n^2 := by rw [← mul_assoc, sq]; gcongr
    _ ≤ (n+1)^30 := by gcongr <;> omega

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {J : Type} {c : Comb K}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma kept_mass (a : Code c J) :
    a.total.moment = ∑ i ∈ a.good, (c.F i).moment := by
  simp only [Profile.moment, Code.total, Profile.sum_apply, Finset.mul_sum]
  refine MeasureTheory.integral_finsetSum _ (fun i _ => ?_)
  have hi := ((c.F i).weight 1).integrable
  rw [funext ((c.F i).weight_apply 1)] at hi
  simpa only [one_mul] using hi

variable {R : Rates K}

private lemma pick (ok : c.OK R) (a : Code c J) {p j b x}
    (hx : 0 < a.piece p j b x) :
    ∃ i ∈ a.good, a.bit p j i = b ∧ a.piece p j b x = c.F i x := by
  rw [Code.piece, Profile.sum_apply] at *
  obtain ⟨i,hi,hix⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => (c.F i).nonneg_apply x)).mp hx
  obtain ⟨hin,hb⟩ := Finset.mem_filter.mp hi
  refine ⟨i,hin,hb,Finset.sum_eq_single_of_mem i hi (fun k _ hne => ?_)⟩
  by_contra hk
  exact Set.disjoint_left.mp (ok.sep hne)
    (subset_tsupport _ hk) (subset_tsupport _ hix.ne')

private lemma piece_le (ok : c.OK R) (a : Code c J) (p j b) :
    a.piece p j b ≤ c.P := by
  intro x
  rcases le_or_gt (a.piece p j b x) 0 with hx|hx
  · exact hx.trans (c.P.nonneg_apply _)
  obtain ⟨i, -, -, e⟩ := pick ok a hx
  exact e.le.trans (ok.le i x)

private lemma piece_gentle (ok : c.OK R) (a : Code c J) (p j b) :
    Gentle (a.piece p j b) := by
  rw [Code.piece]
  exact Finset.sum_induction _ Gentle (fun _ _ => Gentle.add) Gentle.zero
    (fun i _ => (ok.small i).gentle)

variable {n h L : ℕ} {μ m B C W δ ε : ℝ}
  {X : TimeGroup K → Matrix J J ℝ}

private lemma row (ok : c.OK R) (sl : Slack n h L μ m B C W δ ε)
    (w : Wallet X h m B C W c.P)
    (loss : c.loss ≤ ε) (i : J)
    (sampled : ∀ j, c.Sampled (fun x => X x i j) (ε/2))
    {off : J → ℝ}
    (T : Table n (√h) C δ (fun t => (c.F t).moment)
      (fun j t => X (c.tag t) i j) off) :
    Pattern c (fun j t => ⌊factor n * X (c.tag t) i j + off j⌋) n h L μ := by
  let a : Code c J := ⟨T.good, fun p _ => T.z p, T.bit⟩
  have hW := sl.coeff
  have hB := sl.budget
  have bl : B ≤ L :=
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hW)).trans sl.room
  have hl := hB.trans bl
  refine ⟨a, ?_, w.moment.2.le.trans bl, ?_, ?_, ?_⟩
  · rw [kept_mass]
    refine sl.enough.trans (le_trans ?_ T.keeps)
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr sl.keeps)
    rw [sub_le_comm]
    exact (sub_le_sub_right w.moment.1.le _).trans ((le_max_right ..).trans loss)
  · intro j t _
    exact T.read j t (w.small i j _ (ok.pos t))
  · intro p _ j
    refine (T.decay p).trans ?_
    rw [factor]
    gcongr
    exact le_mul_of_one_le_left (by positivity) hl
  · intro p hp j
    have u : 1 ≤ (p+1:ℝ) := by simp
    have pu : p+1 ≤ (p+1)^10 := Nat.le_self_pow (by decide) _
    refine ⟨W * h * (p+1), L * (p+1), ?_, ?_, Nat.mul_pos (by exact_mod_cast hl) (by omega),
      Nat.mul_le_mul_left L pu, cap sl.size hp, ?_⟩
    · refine w.coupon i j u (piece_gentle ok ..) (piece_gentle ok ..)
        (piece_le ok a p j _) (piece_le ok a p j _) ?_
      intro x y hx hy
      obtain ⟨t,ht,h0,e⟩ := pick ok a hx
      obtain ⟨t',-,h1,e'⟩ := pick ok a hy
      have ne : a.bit p j t ≠ a.bit p j t' := by rw [h0,h1]; decide
      exact robust (by positivity) (sl.precision p hp) (T.gap p j t t' ht ne)
        (sampled j t x (e ▸ hx)) (sampled j t' y (e' ▸ hy))
    · have wl : W ≤ L := calc
        _ ≤ 1+W := le_add_of_nonneg_left zero_le_one
        _ ≤ B * (1+W) := le_mul_of_one_le_left (by positivity) hB
        _ ≤ L := sl.room
      gcongr
      exact_mod_cast pu
    · rw [show (h:ℝ) + W * h * (p+1) = h * (1+W*(p+1)) by ring]
      apply w.cover (le_add_of_nonneg_right (by positivity))
      push_cast
      calc
        _ ≤ B * ((p+1)+W*(p+1)) := by gcongr
        _ = B * (1+W) * (p+1) := by ring
        _ ≤ L * (p+1:ℝ) := mul_le_mul_of_nonneg_right sl.room (by positivity)

end

/-! ## Application on radar assays -/

open Real Light Filter Studio Gait
open Echo.Radar (delta)
open scoped _root_.Topology Gait.Echo.Low

variable {μ m B δ W C : ℝ}

-- Assay precision beats exponential scale losses.
private lemma fine (D : ℝ) :
    Tendsto (fun n : ℕ => exp (D*n) * delta n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have big : Tendsto (fun n : ℕ => 10 * √(10 * n) - D) atTop atTop :=
    tendsto_atTop_add_const_right _ (-D)
      ((tendsto_sqrt_atTop.comp (hn.const_mul_atTop (by norm_num))).const_mul_atTop (by norm_num))
  refine (tendsto_exp_neg_atTop_nhds_zero.comp (hn.atTop_mul_atTop₀ big)).congr' (.of_forall ?_)
  intro n
  simp only [delta, Nat.cast_mul, Nat.cast_ofNat, ← exp_add, Function.comp_apply]
  congr 1
  ring

private lemma calibrate (budget : 1 ≤ B) (hw : 0 ≤ W) (hc : 0 < C) (keeps : δ ≤ 1)
    (gap : μ < (1-δ)*m) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ h : ℕ, ∀ᶠ n in atTop, Slack n h L μ m B C W δ (delta n) := by
  have tg : Tendsto (fun L : ℕ => μ + 1 / (L:ℝ)) atTop (𝓝 μ) := by
    simpa using tendsto_const_nhds (x := μ) |>.add
      (tendsto_const_div_atTop_nhds_zero_nat 1)
  obtain ⟨L,l2,room,margin⟩ := ((eventually_ge_atTop 2).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (B * (1+W)))).and
      (tg.eventually (gt_mem_nhds gap)))).exists
  refine ⟨L,l2,fun h => ?_⟩
  have td : Tendsto delta atTop (𝓝 0) := by simpa using fine 0
  have left : Tendsto (fun n => (1-δ)*(m-delta n)) atTop (𝓝 ((1-δ)*m)) := by
    simpa using (td.const_sub m).const_mul (1-δ)
  have right : Tendsto (fun n : ℕ => exp (C*40*n)*√h*delta n) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_right_comm _ (delta _) _] using (fine (C*40)).mul_const (√h)
  filter_upwards [eventually_ge_atTop (L*40),
    left.eventually (le_mem_nhds margin), right.eventually (ge_mem_nhds zero_lt_one)]
    with n size enough good
  refine ⟨enough,keeps,room,budget,hw,size,fun p hp => le_trans ?_ good⟩
  have d0 : 0 < delta n := exp_pos _
  rw [mul_assoc C]
  gcongr
  exact_mod_cast hp

private lemma reliable {I : Type} [Fintype I] {x w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {N : ℕ} (j : Echo.Jitter N x w) :
    Reliable w ((N:ℝ)⁻¹) (fun i => Clear N (x i + j.offset)) :=
  ⟨j.bad, (j.le hw).trans_eq (div_eq_inv_mul ..), fun _ => j.good⟩

private lemma kit {I : Type} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) : JitterKit w := by
  intro x N hN
  obtain ⟨j⟩ := Echo.Jitter.nonempty hN x w
  exact ⟨_, j.mem, reliable hw j⟩

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {J : Type} {r : Echo.Radar K J}

private lemma tickets {n h L : ℕ} {e : Seam K} (reads : r.Reads n e (r.comb n e))
    (sl : Slack n h L μ m B C W δ (delta n)) (back : μ < 1 → B = 1)
    (w : Wallet r.X h m B C W (r.comb n e).P) (tab : TableSupply J n (√h) C δ) :
    Tickets r n h L μ e := by
  refine ⟨reads, ?_, ?_⟩
  · intro lt
    simpa only [mul_one] using w.cover le_rfl (by rw [back lt, one_mul] : B * 1 ≤ 1)
  intro i
  have fac : (Echo.factor n:ℝ) = factor n := by
    rw [Echo.factor_low, Nat.cast_pow, Nat.cast_ofNat, factor]
  have sm : r.sample n e i =
      fun j t => ⌊factor n * r.X ((r.comb n e).tag t) i j + r.offset n e i j⌋ := by
    funext j t
    rw [Echo.Radar.sample, fac]
  rw [sm]
  have hw (t) : 0 ≤ ((r.comb n e).F t).moment :=
    MeasureTheory.integral_nonneg (fun _ => mul_nonneg (exp_pos _).le (Profile.nonneg_apply _ _))
  refine row reads.ok sl w reads.loss i (reads.sampled i)
    (Classical.choice (tab _ _ _ hw (kit hw) (fun j => (r.jitter n e i j).mem) ?_))
  intro j
  rw [← fac, Echo.Radar.offset]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using reliable hw (r.jitter n e i j)

public theorem bind [Fintype J] (s : Supply r.X) (hm : 0 < μ) (hm' : μ ≤ 1) : Bits r μ := by
  obtain ⟨B,budget,lt,back⟩ : ∃ B, 1 ≤ B ∧ μ < B ∧ (μ < 1 → B = 1) := by
    rcases hm'.eq_or_lt with rfl|lt
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, le_rfl, lt, fun _ => rfl⟩
  obtain ⟨m,mm,mb⟩ := exists_between lt
  -- Fraction to retain: choose 1 - δ strictly between μ/m and one.
  have mp := hm.trans mm
  obtain ⟨δ,hd,keeps,gap⟩ : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ μ < (1-δ)*m := by
    obtain ⟨a,l,r⟩ := exists_between ((div_lt_one mp).mpr mm)
    refine ⟨1-a, sub_pos.mpr r, sub_le_self _ ((div_pos hm mp).trans l).le, ?_⟩
    rw [sub_sub_cancel]
    exact (div_lt_iff₀ mp).mp l
  obtain ⟨C,hc,t⟩ := tables J hd
  obtain ⟨W,hw,g⟩ := s (zero_lt_one.trans_le budget) mb hc
  obtain ⟨L,l2,slack⟩ := calibrate budget hw hc keeps gap
  refine ⟨L,l2,fun h hp => ?_⟩
  have h1 : 1 ≤ (h:ℝ) := by exact_mod_cast hp
  obtain ⟨e,card,ge⟩ := g h h1
  refine ⟨e,card,?_⟩
  filter_upwards [t (√h) (one_le_sqrt.mpr h1), slack h] with n tab sl
  intro reads
  exact tickets reads sl back (ge reads.ok.large.gentle reads.seam) tab

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook
