module
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Bounds

/-!
# Geometric sandwich: asymptotics and conclusion
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sand
open C04 C04.Raster Jet Filter

private def fac := map (fun i => (i+1).factorial) atTop

private lemma grows : Tendsto (fun N : ℕ => (N : ℝ)) fac atTop := by
  rw [fac, tendsto_map'_iff]
  exact tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (Nat.self_le_factorial _)) tendsto_id)

private lemma pos : ∀ᶠ N in fac, 0 < N :=
  eventually_map.mpr (Eventually.of_forall fun _ => Nat.factorial_pos _)

private lemma dvd {a : ℕ} (ha : 0 < a) : ∀ᶠ N in fac, a ∣ N :=
  eventually_map.mpr ((eventually_ge_atTop a).mono fun _ hi =>
    Nat.dvd_factorial ha (hi.trans (Nat.le_succ _)))

private lemma even : ∀ᶠ N in fac, Even N := by
  simpa only [even_iff_two_dvd] using dvd (by decide : 0 < 2)

private lemma slackens (b : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in fac, b < N * a :=
  (grows.eventually (eventually_gt_atTop (b/a))).mono fun _ => (div_lt_iff₀ ha).mp

private lemma integer {a : ℝ} (ha : 0 ≤ a) (hr : RatReal a) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ N : ℕ in fac, d ∣ ⌊N*a⌋₊ ∧ (⌊N*a⌋₊ : ℝ) = N*a := by
  obtain ⟨q,rfl⟩ := hr
  have e : (q.den : ℝ) * q = q.num := by exact_mod_cast q.den_mul_eq_num
  have hz : 0 ≤ (q.num : ℝ) := e ▸ mul_nonneg (Nat.cast_nonneg _) ha
  have en : (q.num.toNat : ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ q.num by exact_mod_cast hz)
  filter_upwards [dvd (Nat.mul_pos hd q.den_pos)] with N hN
  obtain ⟨m,rfl⟩ := hN
  rw [show ((d * q.den * m : ℕ) : ℝ) * q = ↑(d * (q.num.toNat * m)) by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,en,←e]; ring,
    Nat.floor_natCast]
  exact ⟨dvd_mul_right .., rfl⟩

variable {E : Curve} {g R : ℕ} {w : WI} {r : Chart g}

private lemma mortar [CubeLaw] (hr : Ready R w r)
    {L : ℕ} {b : WallId → Site E} (hL : 0 < L) (hb : ∀ l, b l ∈ E.grid L) :
    ∀ᶠ N in fac, Nonempty (Mortar g L N b w) := by
  have rat l : RatReal (w l) := hr.legal.mem l
  filter_upwards [(eventually_all_finset w.support).mpr (fun l _ =>
    integer (div_nonneg (hr.legal.nonneg l) (sq_nonneg _))
      ((rat l).div ((RatReal.natCast L).pow 2)) (by positivity : 0 < 2*L^2))]
    with N h
  exact mortar_exists hr.legal hL hb (fun l => ⌊N * (w l / L^2)⌋₊)
    (fun l hl => ⟨dvd_of_mul_left_dvd (h l hl).1,
      even_iff_two_dvd.mpr (dvd_of_mul_right_dvd (h l hl).1), (h l hl).2⟩)

private lemma fit_balance (hr : Ready R w r) (m N : ℕ) {d : Fin g → ℕ}
    (h : ∀ i, N * r.a i = d i + ((8*m : ℕ) : ℝ)) :
    N • wallWidth g w + ((8*m) • r.φ.sq + (board d).pull r.φ) =
      board (fun _ => N*R) := by
  have hd : (N : ℝ) • HMat.diag r.a = (8*m) • 1 + board d := by
    rw [←board_const, board_add, board, ←HMat.diag_smul]
    congr 1
    ext i; rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Nat.cast_add, h, add_comm]
  have e := congrArg (fun x => x.pull r.φ) hd
  rw [HMat.smul_pull, HMat.add_pull, width_nsmul_pull, HMat.one_pull,
    Nat.cast_smul_eq_nsmul] at e
  rw [←e, ←smul_add, add_comm, wallWidth, ←Raster.Frame.width, hr.balance,
    Nat.cast_smul_eq_nsmul, ←mul_smul, board_const]

private lemma fit (hr : Ready R w r) (H : Header E r) :
    ∀ᶠ N in fac, ∀ c, TracksAge N (8*H.m) (targetSlot r H.m N c) ∧
      Fit H w N (sourceSlot g R N c) (targetSlot r H.m N c) := by
  filter_upwards [pos, even, eventually_all.mpr (fun i =>
    (integer (hr.apos i).le (hr.arat i) (by decide : 0 < 2)).and
      (slackens ((8*H.m : ℕ) : ℝ) (hr.apos i)))] with N hN he h c
  have lt i : 8*H.m < ⌊N * r.a i⌋₊ :=
    Nat.cast_lt (α := ℝ) |>.mp ((h i).2.trans_eq (h i).1.2.symm)
  have e : TracksAge N (8*H.m) (targetSlot r H.m N c) :=
    ⟨hN, fun i => by
      dsimp only [targetSlot]
      rw [Nat.cast_sub (lt i).le, sub_add_cancel, (h i).1.2]⟩
  refine ⟨e, hr.toValid, fun _ => Nat.mul_pos hN hr.Rpos,
    fun i => Nat.sub_pos_of_lt (lt i), fun _ => he.mul_right _, fun i => ?_,
    fit_balance hr _ N e.degree⟩
  exact (Nat.even_sub (lt i).le).mpr (iff_of_true
    (even_iff_two_dvd.mpr (h i).1.1)
    ((show Even 8 from ⟨4,rfl⟩).mul_right _))

variable [BandAPI]

private lemma cheap (E : Curve) (a : Fin g → ℝ) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ N : ℕ in fac, ∀ d : Fin g → ℕ, (∀ i, d i ≤ N * a i) →
      price E d ≤ N * x := by
  let c := ∑ i, rate E * Real.sqrt (a i)
  filter_upwards [((Real.tendsto_sqrt_atTop.comp grows).eventually
    (eventually_ge_atTop (c/x)))] with N h d hd
  have h' : c ≤ Real.sqrt N * x := (div_le_iff₀ hx).mp h
  calc
    _ ≤ Real.sqrt N * c := by
      unfold c; rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [mul_left_comm, ←Real.sqrt_mul (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hd i)) (rate_pos E).le
    _ ≤ _ := by
      simpa only [←mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)] using
        mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg N)

private lemma paid (H : Header E r) (hr : Ready R w r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ), 0 < L →
      ∀ᶠ N in fac, ∀ c,
        Funds E (quote H w L N (sourceSlot g R N c) (targetSlot r H.m N c))
          (N * (C / L^2)) := by
  have hsz : 0 ≤ szRate E := by unfold szRate; positivity
  have htot : 0 ≤ total w := Finset.sum_nonneg (fun l _ => hr.legal.nonneg l)
  let c := total w * szRate E + 3
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨k,hk,h⟩ := funds E
  refine ⟨k*c, by positivity, fun L hL => ?_⟩
  have hx : (0:ℝ) < 1 / L^2 := by positivity
  filter_upwards [cheap E (fun _ : Fin g => (R:ℝ)) hx, cheap E r.a hx,
    slackens H.cost hx, slackens 1 (by positivity : 0 < c / L^2)] with N hs ht hh hb copies
  rw [mul_div_assoc, mul_left_comm]
  refine h _ hb.le _ ?_
  have hs := hs (sourceSlot g R N copies).deg (fun _ => by simp [sourceSlot])
  have ht := ht (targetSlot r H.m N copies).deg (fun i =>
    (Nat.cast_le.mpr (Nat.sub_le ..)).trans (Nat.floor_le (mul_nonneg
      (Nat.cast_nonneg _) (hr.apos i).le)))
  unfold quote c
  linear_combination hs + ht + hh.le

public theorem sandwichThm
    [BandBasis] [Curve.WidthRank] [CubeLaw] [Unary] [JetDivision] [JetRowThm] :
    SandwichThm where
  spec := by
    intro E g R _ hR
    have hx (k : ℕ) : 0 < slack (2^k) / 2 := by unfold slack; positivity
    choose sp mist using fun k => mist_exists E g hR (hx k)
    refine ⟨sp, fun k _ => (mist k).closed, ?_, ?_⟩
    · intro k _
      have h : ∀ᶠ N in fac, ∀ c, (sp k).Pair E.adapt (sourceSlot g R N c) (2^k) := by
        filter_upwards [pos, even, slackens (2*drag g 0 + g) (hx k)] with N hN he hs c
        exact (mist k).pair hN he (by linarith only [hs])
      exact eventually_map.mp h
    · intro w r hr
      obtain ⟨H⟩ := exists_header E hr.toValid
      obtain ⟨C,hC,hc⟩ := paid H hr
      refine ⟨H.m, C, hC, fun k _ b hb => ?_⟩
      have hL : 0 < 2^k := by positivity
      suffices ∀ᶠ N in fac, ∀ c, ∃ M, (sp k).Stable E.adapt (sourceSlot g R N c)
        (targetSlot r H.m N c) (2^k) b w r (N * (C / ((2^k : ℕ) : ℝ)^2)) M
        from eventually_map.mp this
      filter_upwards [even, mortar hr hL hb, fit hr H, hc _ hL, slackens
        (drag g 0 + g + g * (H.degree : ℝ) + drag g (8*H.m)) (hx k)]
        with N he wall hfit pay hs c
      obtain ⟨W⟩ := wall
      exact stable H W finProdFinEquiv (mist k) (hfit c).1 he
        (by linarith only [hs]) (hfit c).2 (pay c)

end OAI.NumberTheory.BSD.RADCOM.Sand
