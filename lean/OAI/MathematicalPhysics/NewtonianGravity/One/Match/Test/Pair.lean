module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Coupling
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bits
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
import OAI.MathematicalPhysics.NewtonianGravity.Geographic.Full
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.Bound
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match.Test

open Two.Final (Access Loc)
open Three (TerminalSite Dim Knobs scaleL)
open Two.Final.Match Geographic NC Filter Metric
open scoped RealInnerProductSpace Topology FastNormed FastBox FastCoord FastMatch

variable {D : Dim} {d : ℕ} (T : Test D) (l : ℕ)

/-! ## Closing equation -/

abbrev Panel (d : ℕ) := Goal d × (Seek d × Both (Orbit d))

def residual (p : Panel D.d) :=
  let i := T.flip .near
  let j := T.flip .far
  let a := p.2.2.1
  let b := p.2.2.2
  let t := p.2.1.2
  let shape := reflect _ j b.2 - carry p.1.2.1 t (reflect _ i a.2)
  (((a.1, b.1), shape), axial j t b) - ((p.1.1, 0), p.1.2.2)

section
variable {E : Type} [FastBox E] [Coord E] {x : E}
variable {v : E → V d} {c : E → Center d} {t : E → ℝ}

@[local nc] theorem reflect_nc (i : Bool) :
    NCConst (reflect d i) := by
  cases i <;> simp only [reflect, cond] <;> nc

@[local nc] theorem swivel_nc (ht : NCAt t x) (hc : NCAt c x) :
    NCAt (fun a => swivel d (t a) (c a)) x := by
  unfold swivel
  split <;> nc

theorem carry_nc (hd : d = 2 ∨ d = 3) (hx : v x = axis d 0)
    (hv : NCAt v x) (ht : NCAt t x) (hc : NCAt c x) :
    NCAt (fun a => carry (v a) (t a) (c a)) x := by
  unfold carry
  nc
  · rw [hx, real_inner_self_eq_norm_sq]
    positivity
  · rw [hx, shortestRot_self]
    exact stereo_ne hd _

@[local nc] theorem axial_nc {o : E → Orbit d} (j : Bool)
    (ht : NCAt t x) (ho : NCAt o x) :
    NCAt (fun a => axial j (t a) (o a)) x := by
  unfold axial
  split <;> nc
end

attribute [local nc] reflect_nc carry_nc axial_nc

theorem residual_nc : NCAt T.residual (T.ask.1.1, T.ideal) := by
  unfold residual
  nc [D.hd]
  rfl

theorem carry_axis (hd : d = 2 ∨ d = 3) (t : ℝ) (c : Center d) :
    carry (axis d 0) t c = swivel d t c := by
  simp only [carry, shortestRot_self]
  exact stereoInv_stereo hd _

/-! ## Inputs to the equation -/

abbrev Request (d : ℕ) := Ask d × Both (Orbit d)
abbrev Trial (d : ℕ) := Request d × Seek d

def base : Request D.d := (T.ask, 0)
def seed : Trial D.d := (T.base, T.seek)

def coord (s : Slot) (p : Trial d) := loc s p.1.1 p.2

/-- Finite-column readings. -/
def actual (n : ℕ) (s : Slot) (p : Trial D.d) :=
  (T.site s).read (T.acc s) (index l n s) (coord s p)

/-- Both sets of orbit readings, with noise subtracted. -/
def probe (n : ℕ) (p : Trial D.d) : Panel D.d :=
  (p.1.1.1.1, p.2, (both fun s => (T.actual l n s p).1.1) - p.1.2)

def limit (p : Trial D.d) : Panel D.d :=
  (p.1.1.1.1, p.2, (both fun s =>
    ((T.site s).plaque (T.acc s) (coord s p)).1) - p.1.2)

def eqn (n : ℕ) (p : Trial D.d) := T.residual (T.probe l n p)

def eqnLim (p : Trial D.d) := T.residual (T.limit p)

theorem coord_seed (s : Slot) : coord s T.seed = (T.site s).center (T.acc s) :=
  loc_ask T s

theorem limit_base (x : Seek D.d) :
    T.limit (T.base, x) = (T.ask.1.1, x, T.orbits x.1) := by
  simp only [limit, base, sub_zero]
  rfl

theorem limit_seed : T.limit T.seed = (T.ask.1.1, T.ideal) :=
  limit_base T T.seek

theorem eqnLim_base (x : Seek D.d) :
    T.eqnLim (T.base, x) = T.testRead x - ((T.speeds, 0), 0) := by
  rw [eqnLim, limit_base]
  simp only [residual, ask, carry_axis D.hd]
  rfl

section
variable {E F : Type} [PseudoMetricSpace E] [PseudoMetricSpace F]
variable {x y : E × F} {c : ℝ}

theorem both_le (h : dist x.1 y.1 ≤ c) (g : dist x.2 y.2 ≤ c) : dist x y ≤ c :=
  le_trans Prod.dist_eq.le (max_le h g)

theorem fst_le (h : dist x y ≤ c) : dist x.1 y.1 ≤ c := by
  rw [Prod.dist_eq] at h; exact (max_le_iff.mp h).1

theorem snd_le (h : dist x y ≤ c) : dist x.2 y.2 ≤ c := by
  rw [Prod.dist_eq] at h; exact (max_le_iff.mp h).2
end

theorem dist_loc (s : Slot) (q q' : Ask d) (x x' : Seek d) :
    dist (loc s q x) (loc s q' x') ≤ max (dist q q') (dist x x') := by
  apply both_le
  · exact le_max_of_le_left ((s.dist_get_le q.1.2 q'.1.2).trans (snd_le (fst_le le_rfl)))
  apply both_le
  · exact le_max_of_le_left ((s.dist_get_le q.2 q'.2).trans (snd_le le_rfl))
  · exact le_max_of_le_right ((s.dist_get_le x.1 x'.1).trans (fst_le le_rfl))

theorem coord_conv (s : Slot) :
    CConv 2 (atTop : Filter ℕ) T.seed (fun _ => coord s) (coord s) := by
  have h := cConv_id (k := 2) (l := (atTop : Filter ℕ)) (x := T.seed)
  cases s
  · exact h.fst.fst.fst.snd.fst.prodMk (h.fst.fst.snd.fst.prodMk h.snd.fst.fst)
  · exact h.fst.fst.fst.snd.snd.prodMk (h.fst.fst.snd.snd.prodMk h.snd.fst.snd)

/-! ## Convergence -/

theorem index_top (s : Slot) : Tendsto (fun n => index l n s) atTop atTop := by
  cases s
  · exact tendsto_id
  · exact tendsto_add_atTop_nat l

theorem lag_pos (k : Knobs) (n : ℕ) : 0 < lag k n := Real.rpow_pos_of_pos (by positivity) _

theorem lag_geom (k : Knobs) (n : ℕ) :
    lag k n = ((2 : ℝ) ^ (-k.b)) ^ n := by
  unfold lag scaleL
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

theorem lag_top (k : Knobs) : Tendsto (lag k) atTop (𝓝 0) := by
  simp only [funext (lag_geom k)]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (by positivity)))

theorem lag_index (k : Knobs) (n : ℕ) (s : Slot) : lag k (index l n s) ≤ lag k n := by
  rw [lag_geom, lag_geom]
  apply pow_le_pow_of_le_one (by positivity)
  · exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (by positivity))).le
  · cases s <;> simp [index]

variable {k : Knobs}

namespace PortOK
variable {t : TerminalSite D} {a : Access D.d} (h : PortOK k t a)
include h

theorem patch : t.patch a ∈ 𝓝 (t.center a) := closedBall_mem_nhds _ h.solid.pos

theorem close :
    ∃ C ≥ 0, ∀ᶠ n in atTop, ∀ x ∈ t.patch a,
      CBound 2 (fun y => (t.read a n y).1 - t.plaque a y) x (C * lag k n) := by
  obtain ⟨A, hA⟩ := h.solid.close
  obtain ⟨B, hB⟩ := h.depth
  refine ⟨|A| * |B|, by positivity, ?_⟩
  filter_upwards [hA, hB] with n hn hd
  intro x hx
  apply (hn x hx).mono
  rw [mul_assoc]
  have hp := (lag_pos k n).le
  exact mul_le_mul (le_abs_self A) (hd.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp))
    (hp.trans hd.1) (abs_nonneg _)

theorem conv :
    CConv 2 atTop (t.center a) (fun n y => (t.read a n y).1) (t.plaque a) := by
  obtain ⟨A, hA⟩ := h.solid.plaque
  obtain ⟨C, -, hC⟩ := h.close
  apply (cConv_nat (k := 2)).mpr
  refine ⟨(hA _ (mem_of_mem_nhds h.patch)).contDiffAt, _, h.patch, fun ε hε => ?_⟩
  filter_upwards [hC, ((lag_top k).const_mul C).eventually_le_const
    (show C * 0 < ε by simpa)] with n hn hlt
  exact fun y hy => (hn y hy).mono hlt
end PortOK

namespace Ready
variable {T} (h : T.Ready k)
include h

theorem actual_conv (s : Slot) :
    CConv 2 atTop T.seed (fun n p => (T.actual l n s p).1)
      (fun p => (T.site s).plaque (T.acc s) (coord s p)) := by
  have hc := (h.port s).conv.reindex (index_top l s)
  rw [← coord_seed] at hc
  exact hc.comp (coord_conv T s)

theorem probe_conv : CConv 2 atTop T.seed (T.probe l) T.limit := by
  have hi := cConv_id (k := 2) (l := (atTop : Filter ℕ)) (x := T.seed)
  have ha := (h.actual_conv l .near).fst.prodMk (h.actual_conv l .far).fst
  exact hi.fst.fst.fst.fst.prodMk (hi.snd.prodMk (ha.sub hi.fst.snd))

theorem conv : CConv 2 atTop T.seed (T.eqn l) T.eqnLim := by
  apply (h.probe_conv l).comp_left
  rw [limit_seed]
  exact T.residual_nc.analyticAt.contDiffAt.eventually (by decide)

/-- At the base, limiting equation has the regular derivative. -/
theorem inv :
    (fderiv ℝ (fun x => T.eqnLim (T.base, x)) T.seek).IsInvertible := by
  simp only [eqnLim_base, fderiv_sub_const]
  exact h.full.2

end Ready

/-! ## Solution branch -/

def solve (n : ℕ) (p : Request D.d) :=
  rootNear (fun x => T.eqn l n (p, x)) T.seek

def solveLim (p : Request D.d) :=
  rootNear (fun x => T.eqnLim (p, x)) T.seek

def observe (n : ℕ) (p : Request D.d) :=
  (T.probe l n (p, T.solve l n p)).2

def answer (n : ℕ) (q : Ask D.d) : Answer D.d :=
  (T.observe l n (q, 0),
   both fun s => (T.actual l n s ((q, 0), T.solve l n (q, 0))).2)

namespace Ready
variable {T} (h : T.Ready k)
include h

theorem persistence :
    ImplicitConv 2 atTop T.base T.seek (T.eqn l) T.eqnLim (T.solve l) T.solveLim :=
  (h.conv l).implicit (by decide) (by rw [eqnLim_base, h.eqn, sub_self]) h.inv

theorem tends : Tendsto (fun z => T.solve l z.1 z.2) (atTop ×ˢ 𝓝 T.base) (𝓝 T.seek) := by
  rw [← (h.persistence l).center]
  exact (h.persistence l).conv.tendsto

theorem observe_conv :
    CConv 2 atTop T.base (T.observe l) (fun p => (T.limit (p, T.solveLim p)).2) := by
  have hp := h.persistence l
  have hq := h.probe_conv l
  rw [seed, ← hp.center] at hq
  exact (hq.comp (p := fun y => (y, T.solveLim y)) (cConv_id.prodMk hp.conv)).snd

theorem goodTrial : ∀ᶠ p in 𝓝 T.seed, ∀ s, coord s p ∈ (T.site s).patch (T.acc s) := by
  apply eventually_all.mpr
  intro s
  have hcoord := (coord_conv T s).contDiffAt.continuousAt
  rw [ContinuousAt, coord_seed] at hcoord
  exact hcoord.eventually (h.port s).patch

end Ready

abbrev late := (atTop : Filter ℕ) ×ˢ 𝓝 T.ask
def run (n : ℕ) (q : Ask D.d) : Trial D.d := ((q, 0), T.solve l n (q, 0))

theorem atBase : Tendsto (fun z => (z.2, 0)) T.late (𝓝 T.base) :=
  tendsto_snd.prodMk_nhds tendsto_const_nhds

theorem probe_run (n : ℕ) (q : Ask D.d) :
    T.probe l n (T.run l n q) = (q.1.1, (T.answer l n q).1) := rfl

theorem observe_orbit (n : ℕ) (q : Ask D.d) :
    (T.answer l n q).1.2 = both fun s => (T.actual l n s (T.run l n q)).1.1 :=
  sub_zero _

namespace Ready
variable {T} (h : T.Ready k)
include h

theorem atSeed :
    Tendsto (fun z => T.run l z.1 z.2) T.late (𝓝 T.seed) := by
  have ht : Tendsto (fun z => (z.1, z.2, 0)) T.late (atTop ×ˢ 𝓝 T.base) :=
    tendsto_fst.prodMk T.atBase
  have hs := (h.tends l).comp ht
  have hp := T.atBase.prodMk_nhds hs
  exact hp

theorem run_good : ∀ᶠ z in T.late, ∀ s,
    coord s (T.run l z.1 z.2) ∈ (T.site s).patch (T.acc s) :=
  (h.atSeed l).eventually h.goodTrial

theorem solved : ∀ᶠ z in T.late, T.Solved l z.1 z.2 (T.answer l z.1 z.2) := by
  have ht : Tendsto (fun z => (z.1, z.2, 0)) T.late (atTop ×ˢ 𝓝 T.base) :=
    tendsto_fst.prodMk T.atBase
  have hn : ∀ᶠ p in 𝓝 T.seed, ∀ s, dist p T.seed ≤ (T.site s).rad (T.acc s) / 2 :=
    eventually_all.mpr fun s => closedBall_mem_nhds _ (half_pos (h.port s).solid.pos)
  filter_upwards [ht.eventually (h.persistence l).solves, (h.atSeed l).eventually hn] with z he hz
  change T.eqn l z.1 (T.run l z.1 z.2) = 0 at he
  rw [Test.eqn, probe_run] at he
  simp only [residual, sub_eq_zero, Prod.mk.injEq] at he
  refine ⟨?_, ?_, ?_, ?_, he.1.2.symm, he.2⟩
  · intro s
    have hn' := fst_le (snd_le (hz s))
    have hslot := (s.dist_get_le _ _).trans hn'
    simp only [seed, seek, Slot.get_both] at hslot
    exact hslot
  · intro s
    rw [observe_orbit, Slot.get_both]
    rfl
  · intro s
    cases s <;> rfl
  · intro s
    cases s
    · exact congrArg Prod.fst he.1.1
    · exact congrArg Prod.snd he.1.1

end Ready

/-! ## Rate of recovery

The wide placements in `q` do not enter limiting plaque data.
Retaining those placements but with the first part of the request
reset to the test, consider artificial noise making the finite orbit
readings at the test roots exactly the test readings. This noise is
small at the column convergence rate.
-/

def control (q : Ask D.d) : Trial D.d := (((T.ask.1, q.2), 0), T.seek)

def noisy (n : ℕ) (q : Ask D.d) : Request D.d :=
  ((T.ask.1, q.2), (both fun s => (T.actual l n s (T.control q)).1.1) - T.ideal.2)

theorem probe_noisy (n : ℕ) (q : Ask D.d) :
    T.probe l n (T.noisy l n q, T.seek) = (T.ask.1.1, T.ideal) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  let a := both fun s => (T.actual l n s (T.control q)).1.1
  change a - (a - T.ideal.2) = T.ideal.2
  exact sub_sub_cancel ..

theorem control_tends :
    Tendsto (fun z => T.control z.2) T.late (𝓝 T.seed) := by
  have hs : Tendsto Prod.snd T.late (𝓝 T.ask) := tendsto_snd
  exact ((tendsto_const_nhds.prodMk_nhds hs.snd_nhds).prodMk_nhds tendsto_const_nhds).prodMk_nhds
    tendsto_const_nhds

namespace Ready
variable {T} (h : T.Ready k)
include h

theorem control_rate (s : Slot) : ∃ K ≥ 0, ∀ᶠ z in T.late,
    dist (T.actual l z.1 s (T.control z.2)).1.1 (s.get T.ideal.2) ≤ K * lag k z.1 := by
  obtain ⟨C, hC, hc⟩ := (h.port s).close
  refine ⟨C, hC, ?_⟩
  filter_upwards [tendsto_fst.eventually ((index_top l s).eventually hc),
    T.control_tends.eventually h.goodTrial] with z hz ht
  have hb := (hz _ (ht s)).norm_le
  rw [← dist_eq_norm_sub] at hb
  cases s <;>
    exact (fst_le hb).trans (mul_le_mul_of_nonneg_left (lag_index l k z.1 _) hC)

theorem noisy_rate : ∃ K ≥ 1, ∀ᶠ z in T.late,
    dist (z.2, 0) (T.noisy l z.1 z.2) ≤ K * (lag k z.1 + dist z.2.1 T.ask.1) := by
  obtain ⟨A, -, hA⟩ := h.control_rate l .near
  obtain ⟨B, -, hB⟩ := h.control_rate l .far
  let K := max 1 (max A B)
  have hk : 1 ≤ K := le_max_left ..
  have hk0 : 0 ≤ K := zero_le_one.trans hk
  refine ⟨K, hk, ?_⟩
  filter_upwards [hA, hB] with z ha hb
  have hp := (lag_pos k z.1).le
  apply both_le
  · apply both_le
    · exact (le_add_of_nonneg_left hp).trans (le_mul_of_one_le_left (by positivity) hk)
    · change dist z.2.2 z.2.2 ≤ _
      rw [dist_self]
      positivity
  · change dist 0 ((both fun s => (T.actual l z.1 s (T.control z.2)).1.1) - T.ideal.2) ≤ _
    rw [dist_zero_left, ← dist_eq_norm_sub]
    apply both_le
    · exact ha.trans (mul_le_mul (le_max_of_le_right (le_max_left ..))
        (le_add_of_nonneg_right dist_nonneg) hp hk0)
    · exact hb.trans (mul_le_mul (le_max_of_le_right (le_max_right ..))
        (le_add_of_nonneg_right dist_nonneg) hp hk0)

theorem noisy_tends :
    Tendsto (fun z => T.noisy l z.1 z.2) T.late (𝓝 T.base) := by
  obtain ⟨K, -, hK⟩ := h.noisy_rate l
  apply T.atBase.congr_dist
  refine squeeze_zero' (.of_forall (fun _ => dist_nonneg)) hK ?_
  have hs : Tendsto Prod.snd T.late (𝓝 T.ask) := tendsto_snd
  simpa only [dist_self, add_zero, mul_zero] using!
    (((lag_top k).comp tendsto_fst).add
      (hs.fst_nhds.dist (tendsto_const_nhds (x := T.ask.1)))).const_mul K

theorem observe_noisy :
    ∀ᶠ z in T.late, T.observe l z.1 (T.noisy l z.1 z.2) = T.ideal := by
  have ht : Tendsto (fun z => (z.1, T.noisy l z.1 z.2, T.seek))
      T.late (atTop ×ˢ 𝓝 (T.base, T.seek)) :=
    tendsto_fst.prodMk ((h.noisy_tends l).prodMk_nhds tendsto_const_nhds)
  filter_upwards [ht.eventually (h.persistence l).unique] with z hu
  have he : T.eqn l z.1 (T.noisy l z.1 z.2, T.seek) = 0 := by
    rw [Test.eqn, probe_noisy, ← limit_seed]
    change T.eqnLim (T.base, T.seek) = 0
    rw [eqnLim_base, h.eqn, sub_self]
  have hs : T.seek = T.solve l z.1 (T.noisy l z.1 z.2) := hu he
  rw [observe, ← hs, probe_noisy]

/-- Recovery estimate, ignoring the wide input in the mismatch. -/
theorem close : ∃ C : ℝ, ∀ᶠ z in T.late,
    dist (T.answer l z.1 z.2).1 T.ideal ≤ C * (lag k z.1 + dist z.2.1 T.ask.1) := by
  obtain ⟨A, -, hA⟩ := h.noisy_rate l
  obtain ⟨B, hB, r, hr, hL⟩ := (h.observe_conv l).lipschitz (by decide)
  refine ⟨B * A, ?_⟩
  filter_upwards [hA, h.observe_noisy l, tendsto_fst.eventually hL,
    (h.noisy_tends l).eventually (ball_mem_nhds _ hr),
    T.atBase.eventually (ball_mem_nhds _ hr)] with z ha he hl hn hb
  rw [← he, mul_assoc]
  exact (hl _ hb _ hn).trans (mul_le_mul_of_nonneg_left ha hB.le)

end Ready

/-! ## Package estimates -/

variable {T}

theorem patch_event {p : ℕ × Ask D.d → Prop} (hp : ∀ᶠ z in T.late, p z) :
    ∀ᶠ K in atTop, ∀ᶠ n in atTop, ∀ q ∈ T.patch K, p (n, q) := by
  obtain ⟨_, hN, _, hU, hg⟩ := eventually_prod_iff.mp hp
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [tendsto_inv_atTop_zero.eventually_le_const hr] with K hK
  filter_upwards [hN] with n hn
  exact fun q hq => hg hn (h (ball_subset_ball hK hq))

theorem dist_of_bound {E : Type} [FastBox E] {f : E → ℝ} {M : ℝ} {s : Set E} {x y : E}
    (h : ∀ z ∈ s, CBound 2 f z M) (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s) :
    dist (f x) (f y) ≤ M * dist x y := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  exact hs.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h z hz).contDiffAt.differentiableAt (by decide))
    (fun z hz => (h z hz).norm_fderiv_le (by decide)) hy hx

theorem Ready.works (h : T.Ready k) :
    ∀ᶠ K in atTop, ∀ᶠ n in atTop, T.Works k l ⟨T.answer l, K⟩ n := by
  obtain ⟨A, hc⟩ := h.close l
  obtain ⟨B, -, r, hr, hLip⟩ := (h.observe_conv l).lipschitz (by decide)
  have ht : ∀ᶠ n in atTop, ∀ s, ∀ x ∈ (T.site s).patch (T.acc s),
      CBound 2 (fun y => ((T.site s).read (T.acc s) (index l n s) y).2) x
        (fee k (index l n s)) :=
    eventually_all.mpr fun s => (index_top l s).eventually (h.port s).solid.turn
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop A, eventually_ge_atTop B,
    patch_event (h.solved l), patch_event hc, patch_event (h.run_good l),
    patch_event (T.atBase.eventually (ball_mem_nhds _ hr))]
    with K hk ha hb hs hC hp hball
  filter_upwards [hs, hC, hp, hball, hLip, ht] with n hs hC hp hball hl ht
  have lip : ∀ q ∈ T.patch K, ∀ q' ∈ T.patch K,
      dist (T.answer l n q).1 (T.answer l n q').1 ≤ K * dist q q' := by
    intro q hq q' hq'
    apply (hl _ (hball q hq) _ (hball q' hq')).trans
    apply mul_le_mul hb _ dist_nonneg (zero_le_one.trans hk)
    exact both_le le_rfl (by simp)
  refine ⟨hs, ?_, lip, ?_, ?_⟩
  · exact fun q hq => (hC q hq).trans (mul_le_mul_of_nonneg_right ha
      (add_nonneg (lag_pos k n).le dist_nonneg))
  · intro s q hq
    change |s.get (T.answer l n q).2| ≤ _
    rw [(hs q hq).yaw]
    exact (ht s _ (hp q hq s)).norm_le
  · intro s q hq q' hq'
    change dist (s.get (T.answer l n q).2) (s.get (T.answer l n q').2) ≤ _
    rw [(hs q hq).yaw, (hs q' hq').yaw]
    apply (dist_of_bound (ht s) (convex_closedBall _ _) (hp q hq s) (hp q' hq' s)).trans
    refine mul_le_mul_of_nonneg_left ?_ (ht s _ (hp q hq s)).nonneg
    exact (dist_loc ..).trans <| max_le (le_mul_of_one_le_left dist_nonneg hk)
      (fst_le (lip _ hq _ hq'))

/-! ## NC evaluation -/

namespace Ready
variable {ι : Type} {C : Ctx ι} {n : ι → ℕ} {p : ι → Trial D.d}
variable (h : T.Ready k)
include h

theorem actual_nc (s : Slot) (hn : Runs .nc C n) (hnp : C.Poly n) (hnt : Tendsto n C.l atTop)
    (hp : RunsR .nc C p)
    (hg : ∀ᶠ i in C.l, coord s (p i) ∈ (T.site s).patch (T.acc s)) :
    RunsR .nc C (fun i => T.actual l (n i) s (p i)) := by
  have hi : Runs .nc C (fun i => index l (n i) s) := by
    cases s
    · exact hn
    · simp only [index]; nc
  have hip : C.Poly (fun i => index l (n i) s) := by
    cases s
    · exact hnp
    · exact hnp.add (.const l)
  have hc : RunsR .nc C (fun i => coord s (p i)) := by
    cases s <;> simp only [coord, loc, Slot.get] <;> nc
  exact (h.port s).solid.read hi hip hc ((index_top l s).comp hnt) hg

theorem probe_nc (hn : Runs .nc C n) (hnp : C.Poly n) (hnt : Tendsto n C.l atTop)
    (hp : RunsR .nc C p)
    (hg : ∀ᶠ i in C.l, ∀ s, coord s (p i) ∈ (T.site s).patch (T.acc s)) :
    RunsR .nc C (fun i => T.probe l (n i) (p i)) := by
  have ha s := h.actual_nc l s hn hnp hnt hp (hg.mono fun _ h => h s)
  unfold probe both
  nc [ha .near, ha .far]

theorem eqn_nc :
    ∃ s ∈ 𝓝 T.seed, ∀ {ι : Type} {C : Ctx ι} {n : ι → ℕ},
      Runs .nc C n → C.Poly n → Tendsto n C.l atTop →
      RunsROn .nc C (fun i => T.eqn l (n i)) (fun _ => s) := by
  obtain ⟨u, hu, hnc⟩ := T.residual_nc.nc
  rw [← limit_seed] at hu
  obtain ⟨a, ha, b, hb, hw⟩ := mem_prod_iff.mp <|
    ((h.probe_conv l).tendsto.eventually hu).and (tendsto_snd.eventually h.goodTrial)
  refine ⟨b, hb, ?_⟩
  intro ι C n hn hnp hnt κ C' r hr p hp hg
  have ht := hnt.comp hr.tendsto
  have hd := ((ht.eventually ha).and hg).mono fun i hi => hw (a := (n (r i), p i)) hi
  have hp' := h.probe_nc l (hn.lift hr) (hr.poly hnp) ht hp (hd.mono fun _ h => h.2)
  exact hnc hp' (hd.mono fun _ h => h.1)

theorem solve_nc :
    ∃ t ∈ 𝓝 T.base, ∀ {ι : Type} {C : Ctx ι} {n : ι → ℕ},
      Runs .nc C n → C.Poly n → Tendsto n C.l atTop →
      RunsROn .nc C (fun i => T.solve l (n i)) (fun _ => t) := by
  obtain ⟨s, hs, hf⟩ := h.eqn_nc l
  obtain ⟨t, ht, hg⟩ := RunsROn.of_implicit_uniform hs (h.conv l) h.inv (h.tends l)
    (h.persistence l).solves
  exact ⟨t, ht, fun hn hnp hnt => hg hnt (hf hn hnp hnt)⟩

theorem solution : ∀ᶠ K in atTop, T.Solution k l ⟨T.answer l, K⟩ := by
  obtain ⟨t, ht, hsolve⟩ := h.solve_nc l
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ‖T.ideal‖, h.works l,
    patch_event ((T.atBase.eventually ht).and (h.run_good l))]
    with K hk hb hw hpatch
  refine ⟨hk, hb, hw, ?_⟩
  intro ι C n q hn hnp hnt hq hqK
  have hd := ((hnt.eventually hpatch).and hqK).mono fun i hi => hi.1 (q i) hi.2
  have hr : RunsR .nc C (fun i => (q i, (0 : Both (Orbit D.d)))) := by nc
  have hp : RunsR .nc C (fun i => T.run l (n i) (q i)) :=
    hr.pair (hsolve hn hnp hnt (.refl _) hr (hd.mono fun _ h => h.1))
  have ho := h.probe_nc l hn hnp hnt hp (hd.mono fun _ h => h.2)
  have ha s := h.actual_nc l s hn hnp hnt hp (hd.mono fun _ h => h.2 s)
  exact ho.snd.pair ((ha .near).snd.pair (ha .far).snd)

end Ready

/-- There is a local solver at each sufficiently regular test. -/
public theorem Ready.solver (h : T.Ready k) : ∃ P, T.Solution k l P := by
  obtain ⟨_, hP⟩ := (h.solution l).exists
  exact ⟨_, hP⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Match.Test
