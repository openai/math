module

public import OAI.MathematicalPhysics.NewtonianGravity.One.World
public import OAI.MathematicalPhysics.NewtonianGravity.IndexNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ
import OAI.MathematicalPhysics.NewtonianGravity.NC.Field
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateCore

/-!
# Computing schedules and quotas from measurements

Paper I §§ZC, M. Two uses of robust computation at the scale of the focus
encounter.

* Given `Heard`, so masses and the invariant are cheap, we can pick up
  a linearly deep schedule prefix exactly (`known`).
* We can decide whether to miss given the deciding coordinate (or a cheap
  proxy for it) off the guard region (`free_compare`).

Here "cheap" accuracy can be taken to be just one power for invoking
robustness (the interface needs √n bits of measurement). Internal computed
words needn't themselves be on the good set; the true inputs are.
At the end of this file we deduce that the basic construction scales
(including choices of spin widths etc.) are cheap too. This part reduces
directly to `Song.Known` via the now available score; even arbitrary
polynomial bit precision in these scales would be possible.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem

open Filter NC

variable {α : Type}

/-! ## Recovery at a fixed parameter -/

section Recovery

variable {C : Ctx α} {m : NC.Mode} {w : α → RWord}
  {r : ℕ} {t : Test r} {ι : Type} [Fintype ι] {μ : ι → ℝ} {z : α → ℝ}
  {i j : α → ℕ}

private theorem pairQ (hw : Runs m C w) (k : ℕ) :
    RunsQ m C (fun a =>
      let b := (w a)[k]?.getD (0, 0)
      (b.1 : ℝ) / b.2) := by
  dsimp only; nc

private theorem realQ (hw : Runs m C w) :
    RunsQ m C (fun a => unword ℝ (w a)) :=
  pairQ hw 0

private theorem massQ (hw : Runs m C w) (b : ι) :
    RunsQ m C (fun a => unword (ι → ℝ) (w a) b) :=
  pairQ hw (Coord.rowIndex ι 1 (b, 0)).val

private theorem sqrtBits (n : ℕ) :
    (2 ^ n : ℝ) ^ (-(1 : ℝ)) ≤ ((2 : ℝ) ^ n.sqrt)⁻¹ := by
  rw [Real.rpow_neg_one]
  exact inv_anti₀ (pow_pos zero_lt_two _) (pow_le_pow_right₀ one_le_two n.sqrt_le_self)

theorem hasSample_of_word (hw : Runs .nc C w)
    (he : ∀ᶠ a in C.l, dist (z a) (unword ℝ (w a)) ≤ (2 ^ C.n a : ℝ) ^ (-(1 : ℝ))) :
    HasSample C z :=
  ⟨_, realQ hw, he.mono fun _ ha => ha.trans (sqrtBits _)⟩

theorem sampled {G : Set ℝ}
    (hn : Tendsto C.n C.l atTop) (hg : ∀ᶠ a in C.l, z a ∈ G)
    {wm wz : α → RWord} (hm : Runs .nc C wm) (hz : Runs .nc C wz)
    (em : ∀ᶠ a in C.l, dist μ (unword (ι → ℝ) (wm a)) ≤ (2 ^ C.n a : ℝ) ^ (-(1 : ℝ)))
    (ez : ∀ᶠ a in C.l, dist (z a) (unword ℝ (wz a)) ≤ (2 ^ C.n a : ℝ) ^ (-(1 : ℝ))) :
    Sample C μ G z := by
  refine ⟨hn, hg, fun b => ⟨_, massQ hm b, em.mono fun a ha => ?_⟩,
    hasSample_of_word hz ez⟩
  exact (dist_le_pi_dist μ (unword _ _) b).trans (ha.trans (sqrtBits _))

theorem runs_ghostDepth (hi : Runs m C i) (hj : Runs m C j) :
    Runs m C (fun a => ghostDepth (i a) (j a)) := by
  simp only [ghostDepth, ghostBits, ← Nat.lt_size]
  nc

private theorem readTape {J : ℕ} (hr : t.Robust μ J) (s : Side)
    (hn : Tendsto C.n C.l atTop) (hg : ∀ᶠ a in C.l, z a ∈ t.good)
    {b : ℝ} (hb : 0 ≤ b)
    (hm : Approx (.rate b) C 1 (fun _ => μ)) (hz : Approx (.rate b) C 1 z)
    {c : α → ℕ} {τ : α → Ghost}
    (hc : Runs (.rate b) C c) (pc : C.Poly c)
    (hmsg : Runs (.rate b) C (fun a => (τ a).label (c a) (i a)))
    (hi : Runs (.rate b) C i) (hp : C.Poly i)
    (hl : ∀ᶠ a in C.l, i a ≤ (J + 1) * C.n a) :
    Runs (.rate (b + ((J : ℝ) + 1)⁻¹)) C (fun a => t.sched (z a) (c a) (τ a) s (i a)) := by
  obtain ⟨wm, hm, em⟩ := hm
  obtain ⟨wz, hz, ez⟩ := hz
  -- Feed the robustness algorithm the measurements, indices and short ghost message.
  refine (((hc.pair hi).pair hmsg).pair (hm.pair hz)).rate_supply ?_ hb (by positivity)
  exact hr.sched s (sampled hn hg Runs.extra.snd.fst Runs.extra.snd.snd em ez)
    ⟨Runs.extra.fst.fst.fst, pc⟩ ⟨Runs.extra.fst.fst.snd, hp⟩ Runs.extra.fst.snd hl

private theorem readStop {J : ℕ} (hr : t.Robust μ J)
    (hn : Tendsto C.n C.l atTop) (hg : ∀ᶠ a in C.l, z a ∈ t.good)
    (hm : Approx m C 1 (fun _ => μ)) (hz : Approx m C 1 z)
    (hi : Runs m C i) (pi : C.Poly i) (hj : Runs m C j) (pj : C.Poly j) :
    ∃ q, RunsQ m C q ∧ ∀ᶠ a in C.l,
      |t.stop (z a) (i a) (j a) - q a| ≤ (((i a : ℝ) + j a + 1) ^ (100 : ℕ))⁻¹ := by
  obtain ⟨wm, hm, em⟩ := hm
  obtain ⟨wz, hz, ez⟩ := hz
  have data := (hi.pair hj).pair (hm.pair hz)
  obtain ⟨q, ⟨w, hw, ew⟩, e⟩ := hr.stop (C := C.more _ data.small)
    (sampled hn hg Runs.extra.snd.fst Runs.extra.snd.snd em ez)
    ⟨Runs.extra.fst.fst, pi⟩ ⟨Runs.extra.fst.snd, pj⟩
  exact ⟨q, ⟨w, data.supply hw, ew⟩, e⟩

private theorem readPast {J : ℕ} (hr : t.Robust μ J)
    (hn : Tendsto C.n C.l atTop) (hg : ∀ᶠ a in C.l, z a ∈ t.good)
    (hm : Approx m C 1 (fun _ => μ)) (hz : Approx m C 1 z)
    (hi : Runs m C i) (pi : C.Poly i) (hj : Runs m C j) (pj : C.Poly j) :
    Runs m C (fun a => t.past (z a) (i a) (j a)) := by
  obtain ⟨wm, hm, em⟩ := hm
  obtain ⟨wz, hz, ez⟩ := hz
  apply ((hi.pair hj).pair (hm.pair hz)).supply
  exact hr.past (sampled hn hg Runs.extra.snd.fst Runs.extra.snd.snd em ez)
    ⟨Runs.extra.fst.fst, pi⟩ ⟨Runs.extra.fst.snd, pj⟩

end Recovery

variable {P : Problem} {S : Late P.Outer α} {q : α → P.Query}

namespace Here

theorem fiber_theme (h : Here S q) :
    ∀ᶠ o in S.outer, ∀ᶠ a in S.fiber o, (q a).song.toTheme = P.theme o.k :=
  h.fiber_o.mono fun _ ho => ho.mono fun _ => congrArg (fun a : P.Outer => P.theme a.k)

theorem poly_n (h : Here S q) :
    ∀ᶠ o in S.outer, (S.ctx o).Poly (fun a => (q a).n) :=
  (S.eventually_l.mp h.size).mono fun _ ho =>
    ((IsPoly.const 2).mul IsPoly.self).mono (ho.mono fun _ => And.left)

theorem poly_h (h : Here S q) :
    ∀ᶠ o in S.outer, (S.ctx o).Poly (fun a => (q a).h) :=
  h.poly_n.mono fun _ ho => ho.mono (Eventually.of_forall fun _ => (q _).h_le_n)

theorem poly_c (h : Here S q) :
    ∀ᶠ o in S.outer, (S.ctx o).Poly (fun a => (q a).x.c) :=
  h.poly_h.mono fun _ ho => ho.mono (Eventually.of_forall fun _ => (q _).c_le_h)

theorem poly_i (h : Here S q) :
    ∀ᶠ o in S.outer, (S.ctx o).Poly (fun a => (q a).i.natAbs) :=
  h.poly_h.mono fun _ ho => ho.mono (Eventually.of_forall fun _ => (q _).i_le_h)

private theorem robust (h : Here S q) (J : Three.Knobs → ℕ) :
    ∀ᶠ o in S.outer, o.test.Robust P.m (J o.k) :=
  (P.outer_robust J).filter_mono h.outer

private theorem valid (h : Here S q) :
    ∀ᶠ o in S.outer, ∀ᶠ a in (S.ctx o).l, (q a).x.Valid :=
  S.eventually_l.mp (h.query.eventually P.query_valid)

private theorem good (h : Here S q) :
    ∀ᶠ o in S.outer, ∀ᶠ a in (S.ctx o).l, (q a).x.z ∈ o.test.good := by
  filter_upwards [h.valid, h.fiber_o] with o hv he
  exact (hv.and he).mono fun _ h => h.2 ▸ h.1.good

end Here

namespace Heard

/-! ## Stopping -/

theorem free_past (h : Heard S q) :
    Free S (fun a => (q a).past) := by
  intro r hp
  filter_upwards [h.robust (fun _ => 0), h.fiber_o, h.good, h.poly_c, h.poly_i, h.center r hp,
    h.idx r hp, h.mass.approx r hp 1, h.z.approx r hp 1]
    with o hro ho hgood pc pi hc hi hm hz
  have hb := readPast hro (S.big o) hgood hm hz hc pc (by nc) pi
  have hb' : Runs (.rate (r * S.rate o)) (S.ctx o)
      (fun a => (q a).x.p (q a).i.natAbs) :=
    hb.congr (ho.mono fun _ h => by rw [← h]; rfl)
  change Runs _ _ (fun a => decide ((q a).i ≤ 0) && (q a).x.p (q a).i.natAbs)
  nc

private theorem separate {e x s y z w : ℝ}
    (hg : e ≤ |x - y|) (hs : 4 * |x - s| ≤ e)
    (hz : 4 * |s - z| ≤ e) (hw : 4 * |y - w| ≤ e) :
    z < w ↔ x < y := by
  constructor <;> intro h <;> est [hg, hs, hz, hw, h]

private theorem errors :
    ∀ᶠ h : ℕ in atTop,
      4 * (((h : ℝ) + 1) ^ (100 : ℕ))⁻¹ ≤ ((h : ℝ) ^ (90 : ℕ))⁻¹ ∧
      ∀ n : ℕ, h ≤ 2 * n → 4 * (2 ^ n : ℝ) ^ (-(2 : ℝ)) ≤ ((h : ℝ) ^ (90 : ℕ))⁻¹ := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 90 (r := 2) one_lt_two
  filter_upwards [eventually_ge_atTop 4, ht.eventually (gt_mem_nhds
    (show (0 : ℝ) < 1 / 4 from by est))] with h hh he
  have hh' : 4 ≤ (h : ℝ) := by exact_mod_cast hh
  have hp : 0 < (h : ℝ) ^ (90 : ℕ) := pow_pos (by est [hh']) _
  have bridge {x y : ℝ} (hx : 0 < x) (hy : 4 * x ≤ y) : 4 * y⁻¹ ≤ x⁻¹ := by est [hx, hy]
  refine ⟨bridge hp ?_, fun n hn => ?_⟩
  · calc
      _ ≤ (h : ℝ) ^ (90 + 1 : ℕ) := by
        rw [pow_succ' _ 90]; exact mul_le_mul_of_nonneg_right hh' hp.le
      _ ≤ (h : ℝ) ^ (100 : ℕ) := pow_le_pow_right₀ (by est [hh']) (by decide)
      _ ≤ _ := pow_le_pow_left₀ (by est) (by est) _
  · rw [Real.rpow_neg (by positivity), Real.rpow_two, ← pow_mul, Nat.mul_comm]
    change (h : ℝ) ^ (90 : ℕ) / 2 ^ h < 1 / 4 at he
    apply bridge hp
    rw [div_lt_div_iff₀ (pow_pos zero_lt_two _) (by est), one_mul, mul_comm] at he
    exact he.le.trans (pow_le_pow_right₀ one_le_two hn)

/-- Assuming the measured score `s` is cheap and close to the deciding score
`x`, with a guard when the decision matters, comparing against the quota
is free. (This comparison does not request stopping on the past end;
there we have the separate discrete request.) -/
theorem free_compare (h : Heard S q) {x s : α → ℝ} (hs : Cheap S s)
    (hg : ∀ᶠ a in S.l,
      ((q a).i ≤ 0 ∧ 0 ≤ x a) ∨
      0 < (q a).i ∧
        (((q a).h : ℝ) ^ (90 : ℕ))⁻¹ ≤ |x a - (q a).x.q (q a).i.toNat| ∧
        4 * |x a - s a| ≤ (((q a).h : ℝ) ^ (90 : ℕ))⁻¹) :
    Free S (fun a => x a < (q a).x.q (q a).i.toNat) := by
  intro r hp
  have he := h.query.eventually (P.tendsto_h.eventually errors)
  filter_upwards [h.robust (fun _ => 0), h.fiber_o, h.valid, h.good,
    S.eventually_l.mp hg, S.eventually_l.mp h.size, S.eventually_l.mp he,
    h.poly_c, h.poly_i, h.center r hp, h.idx r hp, h.mass.approx r hp 1,
    h.z.approx r hp 1, hs.approx r hp 2]
    with o hro ho hv hgood hg hb he pc pi hc hi hm hz hs
  obtain ⟨w, hw, ew⟩ := readStop hro (S.big o) hgood hm hz hc pc (by nc) pi
  obtain ⟨z, hz, ez⟩ := hs
  have hy : Runs (.rate (r * S.rate o)) (S.ctx o) (fun a => 0 < (q a).i) := by nc
  refine (hy.and ((realQ hz).lt hw)).iff_congr ?_
  filter_upwards [ew, ez, ho, hv, hg, hb, he] with a ew ez ho hv hg hb he
  rcases hg with ⟨hi, hx⟩ | ⟨hi, hg, hs⟩
  · rw [Int.toNat_of_nonpos hi, hv.quota.zero]
    exact iff_of_false (fun h => hi.not_gt h.1) hx.not_gt
  · rw [and_iff_right hi]
    apply separate hg hs
    · exact (mul_le_mul_of_nonneg_left ez (by est)).trans
        (he.2 _ ((q a).h_le_n.trans hb.1))
    · have hh : (q a).i.toNat = (q a).i.natAbs := by omega
      rw [← ho] at ew
      rw [hh]
      refine (mul_le_mul_of_nonneg_left ew (by est)).trans ?_
      have H : ((q a).h : ℝ) = (q a).x.c + ((q a).i.natAbs : ℝ) := Nat.cast_add ..
      simpa only [H] using he.1

/-! ## Scheduling -/

variable {dep : α → ℕ}

private lemma choose_budget (r : ℝ) (hr : 0 < r) (k : Three.Knobs) (b : ℕ) :
    ∃ J ≥ b, ((J : ℝ) + 1)⁻¹ ≤ r * k.prog := by
  have hk : 0 < k.prog := k.lo_pos _
  have ht : Tendsto (fun J : ℕ => ((J : ℝ) + 1)⁻¹) atTop (nhds 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ((eventually_ge_atTop b).and (ht.eventually (ge_mem_nhds (mul_pos hr hk)))).exists

private lemma poly_depth {o : P.Outer} {b : ℕ}
    (hp : ∀ᶠ a in S.fiber o, dep a ≤ b * S.n a) : (S.ctx o).Poly dep :=
  ((IsPoly.const b).mul IsPoly.self).mono hp

/-- Exact access to a schedule prefix. Depth may be linear with coefficient
an arbitrary function of the design knobs (but not of the test). Thus we can
cover predictors needing data many scales out; and in fact with the delayed
cost allowance we need not explicitly amortize/cache positive-rate schedule
requests. For every desired fraction of the rate unit we can eventually
charge even this entire prefix a smaller fraction. -/
theorem free_take (h : Heard S q)
    (hd : Free S dep)
    (hp : ∃ B : Three.Knobs → ℕ, ∀ᶠ o in S.outer, ∀ᶠ a in S.fiber o, dep a ≤ B o.k * S.n a) :
    Free S (fun a => (q a).song.take (dep a)) := by
  intro r hr
  obtain ⟨B, hp⟩ := hp
  have hr2 := half_pos hr
  choose J hJ hc using fun k => choose_budget _ hr2 k (B k)
  filter_upwards [h.robust J, h.fiber_o, h.good, hd r hr, hp,
    h.mass.approx _ hr2 1, h.z.approx _ hr2 1, h.center _ hr2, h.poly_c, h.listen B _ hr2]
    with o hro ho hg hd hp hm hz cen pc msg
  refine Song.Known.runsTake hd (poly_depth hp) ?_
  intro β D p e i hi hb
  have hn : Tendsto D.n D.l atTop :=
    (funext e.n) ▸ ((S.big o).comp e.tendsto)
  have hl : ∀ᶠ a in D.l, i a ≤ (J o.k + 1) * D.n a := by
    filter_upwards [hb, e.tendsto.eventually hp] with a h1 h2
    rw [← e.n]
    exact h1.trans (h2.trans (Nat.mul_le_mul_right _ ((hJ o.k).trans (Nat.le_succ _))))
  have hc' : (r / 2) * S.rate o + ((J o.k : ℝ) + 1)⁻¹ ≤ r * S.rate o := by
    rw [h.rate]
    est [hc o.k]
  refine Runs.rate_mono ?_ hc'
  have me : Runs (.rate ((r / 2) * S.rate o)) D
      (fun a => (q (p a)).x.ghost.label (q (p a)).x.c (i a)) := by
    refine ((msg.lift e).take (runs_ghostDepth (cen.lift e) hi.up)).congr ?_
    filter_upwards [hb, e.tendsto.eventually hp, e.tendsto.eventually ho] with a hb hp ho
    subst o
    rw [Run.msg_eq, Ghost.label_take _ _ (hb.trans hp)]
  have read (s) := readTape hro s hn (e.tendsto.eventually hg)
    (mul_nonneg hr2.le (S.rate_pos o).le)
    (hm.lift e) (hz.lift e) (cen.lift e) (e.poly pc) me hi.up
    ((e.poly (poly_depth hp)).mono hb) hl
  refine (((read .future).pair (read .past)).pair
    (me.rate_mono (le_add_of_nonneg_right (by positivity)))).congr ?_
  exact (e.tendsto.eventually ho).mono fun _ h => by
    subst o
    dsimp only [Song.note]
    rw [Run.msg_eq]
    rfl

theorem known (h : Heard S q)
    (hd : Free S dep)
    (hp : ∃ B : Three.Knobs → ℕ, ∀ᶠ o in S.outer, ∀ᶠ a in S.fiber o, dep a ≤ B o.k * S.n a)
    (r : ℝ) (hr : 0 < r) :
    ∀ᶠ o in S.outer, Song.Known (.rate (r * S.rate o)) (S.ctx o) (fun a => (q a).song) dep := by
  filter_upwards [h.center r hr, h.poly_c, hd r hr, hp.choose_spec, h.free_take hd hp r hr]
    with o hc pc hd pd ht
  exact ⟨hc, pc, hd, poly_depth pd, ht⟩

theorem free_h (h : Heard S q) : Free S (fun a => (q a).h) := by
  intro r hr
  filter_upwards [h.center r hr, h.idx r hr] with o hc hi
  change Runs _ _ (fun a => (q a).x.c + (q a).i.natAbs)
  nc

theorem free_n (h : Heard S q) : Free S (fun a => (q a).n) := by
  intro r hr
  filter_upwards [h.free_h r hr, h.fiber_o] with o hh ho
  exact ((Runs.const (P.l o.k)).mul hh).congr (ho.mono fun _ h => by rw [← h]; rfl)

/-! ## Scales -/

private theorem of_safe (h : Heard S q) {f : P.Query → ℝ}
    (hb : ∀ b, f b ≤ b.L)
    (hs : ∀ r : ℝ, 0 < r → ∀ᶠ o in S.outer,
      SafeScale (.rate (r * S.rate o)) (S.ctx o) (fun a => f (q a))) :
    Cheap S (fun a => f (q a)) := by
  refine ⟨⟨2, ?_⟩, fun r hr p => (hs r hr).mono fun _ ho => ho.runs.approx p⟩
  have hp : ∀ᶠ a in S.l, 0 < f (q a) :=
    S.eventually_l.mpr ((hs 1 zero_lt_one).mono fun _ ho => ho.guard.pos)
  filter_upwards [hp, h.size] with a hp ha
  rw [Real.norm_of_nonneg hp.le, Real.rpow_two, Late.L, ← pow_mul, Nat.mul_comm]
  exact (hb _).trans (pow_le_pow_right₀ one_le_two ha.1)

private theorem safe_L (h : Heard S q) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ o in S.outer, SafeScale (.rate (r * S.rate o)) (S.ctx o) (fun a => (q a).L) := by
  filter_upwards [h.free_n r hr, h.poly_n] with o hn hp
  exact ⟨Song.Known.powTwo hn hp,
    (Guarded.const zero_lt_one).mono (Eventually.of_forall fun _ => (q _).one_le_L)⟩

private theorem safe_V (h : Heard S q) (r : ℝ) (hp : 0 < r) :
    ∀ᶠ o in S.outer, SafeScale (.rate (r * S.rate o)) (S.ctx o) (fun a => (q a).V) := by
  filter_upwards [h.known h.free_h ⟨fun _ => 2,
    (S.eventually_l.mp h.size).mono fun _ ho =>
      ho.mono fun a ha => (q a).h_le_n.trans ha.1⟩ r hp, h.fiber_theme, h.idx r hp, h.poly_i]
    with o hk ht hi pi
  exact ⟨hk.V ht hi pi (Eventually.of_forall fun _ =>
      (Nat.div_le_self ..).trans (q _).i_le_h),
    (Guarded.const zero_lt_one).mono (Eventually.of_forall fun _ => (q _).one_le_V)⟩

private theorem safe_w (h : Heard S q) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ o in S.outer, SafeScale (.rate (r * S.rate o)) (S.ctx o) (fun a => (q a).w) :=
  (h.safe_L r hr).mono fun _ hl => hl.rpow (RunsR.ratCast _).neg

theorem cheap_L (h : Heard S q) : Cheap S (fun a => (q a).L) :=
  of_safe h (fun _ => le_rfl) h.safe_L

theorem cheap_V (h : Heard S q) : Cheap S (fun a => (q a).V) :=
  of_safe h Query.V_le_L h.safe_V

theorem cheap_w (h : Heard S q) : Cheap S (fun a => (q a).w) :=
  of_safe h (fun b => b.w_le_one.trans b.one_le_L) h.safe_w

theorem cheap_lo (h : Heard S q) (i : ℕ) :
    Cheap S (fun a => (q a).L ^ ((q a).k.lo i)) := by
  refine of_safe h (f := fun b => b.L ^ (b.k.lo i)) (fun b =>
    Real.rpow_le_self_of_one_le b.one_le_L (b.k.lo_le_one i)) ?_
  intro r hr
  filter_upwards [h.safe_L r hr, h.fiber_o] with o hl ho
  refine (hl.rpow (p := o.k.lo i) (.ratCast _)).congr ?_
  exact ho.mono fun _ h => by rw [← h]

theorem cheap_a (h : Heard S q) : Cheap S (fun a => (q a).a) := h.cheap_lo _

theorem cheap_u (h : Heard S q) : Cheap S (fun a => (q a).u) := h.cheap_lo _

theorem cheap_t (h : Heard S q) : Cheap S (fun a => (q a).t) := by
  refine of_safe h (fun b => b.t_le_one.trans b.one_le_L) ?_
  intro r hp
  filter_upwards [h.safe_L r hp, h.safe_w r hp, h.safe_V r hp] with o hl hw hv
  have hf : SafeScale _ _ (fun a => (q a).factor) :=
    ((hl.pow _).div (hl.pow _)).div (hv.pow _)
  exact ((hl.pow _).div (hf.mul (hl.mul (hw.pow _)))).rpow (by nc)

end Heard
end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
