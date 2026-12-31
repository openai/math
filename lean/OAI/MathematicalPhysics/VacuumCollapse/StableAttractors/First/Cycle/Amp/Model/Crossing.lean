module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Model.Horizon
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalSolve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.OneWay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Model

set_option autoImplicit false

/-!
# Crossing horizons

In preparation for varying the launch:

* conservation of the homothetic momentum `charge`;
* uniqueness of a crossing on either horizon in the transverse case
  (nonzero charge), and regularity of the corresponding hitting map;
* a scale-invariant cutoff on crossings supported away from grazing
  and dark rays.
-/

open Drive Cyl Solve Filter Topology
open Red hiding T
open scoped Accelerate FastAdditive FastGear

open Function

@[expose] public section
open Extensions
variable (a : Model) {s : Side} {z : RayPt}

def run := rayFlow a.u.g

lemma runs (hz : z ∈ rays) (r) : a.run r z ∈ rays := (a.wild.flows hz r).2
lemma run_zero (hz : z ∈ rays) : a.run 0 z = z := a.wild.zero hz
lemma undo (hz : z ∈ rays) (r) : a.run (-r) (a.run r z) = z := by
  rw [run, ← a.wild.add hz, add_neg_cancel, a.wild.zero hz]

lemma time_deriv (hz : z ∈ rays) (r) :
    HasDerivAt (fun t => (a.run t z).1 0) (len (a.run r z).1) r := by
  simpa [rayField, wind] using! hasDerivAt_pi.mp (a.wild.deriv hz r).fst 0

/-! ### Conservation

Reinsert full null momenta. Then x'·p = 0 by mass shell,
and x·p' = 0 by homogeneity of g.
-/

open Coord in
private lemma homothetic {x p : ℝ → X 4} {r d : ℝ}
    (hx : x r ≠ 0) (h : NullAt a.u.g x p d Set.univ r) :
    HasDerivAt (fun t => x t ⬝ᵥ p t) 0 r := by
  have hg : MetricAt 1 a.u.g (x r) := ((a.tempAt hx).of_le a.room_one).metricAt
  have v := (hasDerivWithinAt_univ.mp h.deriv).dotProd
    (hasDerivWithinAt_univ.mp (hamAt_iff.mp h.toHamAt)).snd
  rw [smul_dotProduct, dotProduct_comm, ← Mat.bil_eq_dot, h.null,
    Prod.smul_snd, dotProduct_smul, fullRhs_snd_dot hg,
    radial_zero (fun _ l => a.base.css _ l _)] at v
  simpa using v

private lemma charge_deriv (hz : z ∈ rays) (r) :
    HasDerivAt (fun t => a.charge (a.run t z)) 0 r := by
  have n := a.runs hz r
  have h : Ray.AlongAt a.u.g 0 (fun t => (a.run t z).1 0)
      (fun t => ((a.run t z).1.tail, (a.run t z).2)) (len (a.run r z).1) Set.univ r := by
    refine ⟨a.good n.1 n.2, (a.time_deriv hz r).hasDerivWithinAt, ?_⟩
    have df : HasDerivAt (fun t => a.run t z) (rayField a.u.g (a.run r z)) r :=
      a.wild.deriv hz r
    have dx := (X.tailL 3).hasFDerivAt.comp_hasDerivAt _ df.fst
    simpa [rayField, wind] using! dx.prodMk df.snd
  have e := h.nullAt
  simp only [Ray.event, Ray.momentum, X.cons_tail] at e
  exact a.homothetic n.1 e

lemma conserves (hz : z ∈ rays) (r) : a.charge (a.run r z) = a.charge z := by
  nth_rw 2 [← a.run_zero hz]
  exact is_const_of_deriv_eq_zero (fun t => (a.charge_deriv hz t).differentiableAt)
    (fun t => (a.charge_deriv hz t).deriv) _ _

lemma charge_reg (hz : z ∈ rays) : CAt a.q a.charge z := by
  have h := (dot.contDiff.contDiffAt.comp z (a.cov_reg hz)).clm_apply
    (contDiffAt_fst (p := z))
  exact h

lemma run_reg (hz : z ∈ rays) (r) : CAt a.q (uncurry a.run) (r, z) :=
  a.wild.flow_reg hz r fun x hx =>
    (a.seed.reg.fst.fst.2 _ hx).lower
      (by exact_mod_cast show a.q+1 ≤ fee a.q by unfold fee; omega)

/-! ### Crossings -/

private lemma negative_at_roots {f : ℝ → ℝ} (c : Continuous f)
    (d : ∀ t, f t = 0 → ∃ d < (0:ℝ), HasDerivAt f d t)
    {r t} (h : f r = 0) (k : f t = 0) : r = t := by
  exact le_antisymm
    (not_lt.mp fun l => (OneWay.down l c.continuousOn (fun x _ => d x) k.le).ne h)
    (not_lt.mp fun l => (OneWay.down l c.continuousOn (fun x _ => d x) h.le).ne k)

/-- Along the orbit through z, cross horizon s at time r
(nonzero-charge crossings only). Time here is the multiscale
flow parameter; this makes crossing time invariant under scalings. -/
structure Crossing (z : RayPt) (s : Side) (r : ℝ) : Prop where
  mem : z ∈ rays
  live : a.charge z ≠ 0
  zero : gap s (a.run r z).1 = 0

def Hits (z : RayPt) := ∃ s r, a.Crossing z s r

variable {a} {r t : ℝ}

lemma Crossing.hits (h : a.Crossing z s r) : a.Hits z := ⟨_, _, h⟩

lemma Crossing.tail (h : a.Crossing z s r) : (a.run r z).1.tail ≠ 0 :=
  tail_ne (a.runs h.mem r).1 h.zero

lemma Crossing.neg (h : a.Crossing z s r) : s.sign * a.charge z < 0 := by
  refine lt_of_le_of_ne ?_ (mul_ne_zero (by cases s <;> norm_num [Side.sign]) h.live)
  rw [← a.conserves h.mem r]
  exact a.charge_sign (a.runs h.mem r).1 h.zero _

lemma Crossing.deriv (h : a.Crossing z s r) :
    ∃ d, a.normal s (a.run r z).1 * d < 0 ∧
      HasDerivAt (fun t => gap s (a.run t z).1) d r := by
  have n := a.runs h.mem r
  refine ⟨_, ?_, ((gap_reg h.tail).diff le_top).hasFDerivAt.comp_hasDerivAt (l := gap s) _
    (show HasDerivAt (fun t => (a.run t z).1) (rayField a.u.g (a.run r z)).1 r from
      (a.wild.deriv h.mem r).fst)⟩
  rw [rayField, Prod.smul_fst, map_smul, smul_eq_mul, mul_left_comm,
    a.normal_wind n.1 n.2 h.zero, a.signed_charge]
  rw [Prod.mk.eta, a.conserves h.mem r]
  exact mul_neg_of_pos_of_neg (len_pos.mpr n.1)
    (mul_neg_of_pos_of_neg (a.clock_pos n.1 n.2) h.neg)

/-- Charge selects which horizon; on it all crossings have the
same orientation. -/
lemma Crossing.unique (h : a.Crossing z s r) {s'} (k : a.Crossing z s' t) :
    s = s' ∧ r = t := by
  have ss : s = s' := by
    have e := h.neg
    have f := k.neg
    cases s <;> cases s' <;> try rfl
    all_goals simp only [Side.sign, neg_mul, one_mul] at e f; linarith only [e, f]
  subst s'
  let c := a.normal s (a.run r z).1
  have nc : c ≠ 0 := a.normal_ne (a.runs h.mem r).1 h.zero
  refine ⟨rfl, negative_at_roots (f := fun u => c * gap s (a.run u z).1) ?_ ?_
    (by rw [h.zero, mul_zero]) (by rw [k.zero, mul_zero])⟩
  · have f : Continuous (fun u => (a.run u z).1) :=
      continuous_iff_continuousAt.mpr fun _ => (a.wild.deriv h.mem _).continuousAt.fst
    unfold gap graph
    fun_prop
  · intro u hu
    have g : a.Crossing z s u := ⟨h.mem, h.live, (mul_eq_zero.mp hu).resolve_left nc⟩
    obtain ⟨d, v, f⟩ := g.deriv
    refine ⟨_, ?_, f.const_mul _⟩
    have p := a.normal_sign (a.runs h.mem r).1 h.zero (a.runs h.mem u).1 g.zero
    rcases mul_pos_iff.mp p with ⟨e, l⟩ | ⟨e, l⟩
    · exact mul_neg_of_pos_of_neg e (neg_of_mul_neg_right v l.le)
    · exact mul_neg_of_neg_of_pos e (pos_of_mul_neg_right v l.le)

private lemma stable_zero (a : Model) (hz : z ∈ rays) {f : X 4 → ℝ}
    (hf : CAt a.q f (a.run r z).1) (zero : f (a.run r z).1 = 0) {d}
    (hd : HasDerivAt (fun t => f (a.run t z).1) d r) (ne : d ≠ 0) :
    ∃ g, g z = r ∧ CAt a.q g z ∧ ∀ᶠ y in 𝓝 z, f (a.run (g y) y).1 = 0 := by
  let F : RayPt × ℝ → ℝ := fun x => f (a.run x.2 x.1).1
  have reg : CAt a.q F (z, r) :=
    hf.comp (f := fun x : RayPt × ℝ => (a.run x.2 x.1).1) _
      (((a.run_reg hz r).comp (f := fun x => (x.2, x.1)) (z, r)
        (contDiffAt_snd.prodMk contDiffAt_fst)).fst)
  obtain ⟨g, c, e, v, -⟩ := reg.implicit_solution_real a.room_one hd ne
  exact ⟨g, e, c, v.mono fun _ p => p.trans zero⟩

lemma Crossing.stable (h : a.Crossing z s r) :
    ∃ g, g z = r ∧ CAt a.q g z ∧ ∀ᶠ y in 𝓝 z, a.Crossing y s (g y) := by
  obtain ⟨d, l, p⟩ := h.deriv
  obtain ⟨g, e, w, f⟩ := a.stable_zero h.mem ((gap_reg h.tail).lower le_top) h.zero p
    (right_ne_zero_of_mul l.ne)
  refine ⟨g, e, w, ?_⟩
  filter_upwards [f, rays_ev h.mem, (a.charge_reg h.mem).continuousAt.eventually_ne h.live] with _ m n k
  exact ⟨n, k, m⟩

lemma return_stable (a : Model) (hz : z ∈ rays) (h : (a.run r z).1 0 = 0) :
    ∃ g, g z = r ∧ CAt a.q g z ∧ ∀ᶠ y in 𝓝 z, (a.run (g y) y).1 0 = 0 :=
  a.stable_zero (f := fun x => x 0) hz (by unfold CAt; fun_prop) h (a.time_deriv hz r)
    (len_pos.mpr (a.runs hz r).1).ne'

lemma time_strict (a : Model) (hz : z ∈ rays) : StrictMono (fun t => (a.run t z).1 0) :=
  strictMono_of_deriv_pos fun t =>
    (a.time_deriv hz t).deriv.symm ▸ len_pos.mpr (a.runs hz t).1

def scale (b c : ℝ) (z : RayPt) := (b • z.1, c • z.2)

variable {b c : ℝ}

lemma undo_scale (hb : 0 < b) (hc : 0 < c) (z) :
    scale b⁻¹ c⁻¹ (scale b c z) = z := by simp [scale, hb.ne', hc.ne']

lemma scale_mem (hb : 0 < b) (hc : 0 < c) (hz : z ∈ rays) :
    scale b c z ∈ rays := ⟨smul_ne_zero hb.ne' hz.1, smul_ne_zero hc.ne' hz.2⟩

lemma scale_run (a : Model) (hb : 0 < b) (hc : 0 < c) (hz : z ∈ rays) (r) :
    a.run r (scale b c z) = scale b c (a.run r z) := by
  rw [run, scale, a.wild.flow_scale hb hc hz, a.seed.css.fst.fst b hb]
  rfl

lemma scale_live (hb : 0 < b) (hc : 0 < c) (hq : a.charge z ≠ 0) :
    a.charge (scale b c z) ≠ 0 := by
  simpa [charge, scale, a.cov_scale _ _ hb hc, smul_dotProduct, dotProduct_smul, hb.ne', hc.ne']

lemma Crossing.scale_crossing (h : a.Crossing z s r) (hb : 0 < b) (hc : 0 < c) :
    a.Crossing (scale b c z) s r := by
  refine ⟨scale_mem hb hc h.mem, scale_live hb hc h.live, ?_⟩
  rw [a.scale_run hb hc h.mem]
  have g := h.zero
  simp [scale, gap, graph, len_smul, abs_of_pos hb] at g ⊢
  linear_combination b * g

lemma hits_scale (a : Model) (hb : 0 < b) (hc : 0 < c) : a.Hits (scale b c z) ↔ a.Hits z := by
  constructor <;> rintro ⟨s, r, h⟩
  · rw [← undo_scale hb hc z]; exact (h.scale_crossing (inv_pos.mpr hb) (inv_pos.mpr hc)).hits
  · exact (h.scale_crossing hb hc).hits

/-! ### Local diffeomorphism between launch and horizon -/

def drop (z : RayPt) : Deck := (z.1.tail, z.2)
def start (d : Deck) := (X.cons 0 d.1, d.2)

lemma drop_reg (k z) : CAt k drop z := by unfold CAt drop; fun_prop
lemma start_reg (k z) : CAt k start z := by unfold CAt start; fun_prop

variable {d : Deck}
lemma start_mem (n : d.1 ≠ 0) (p : d.2 ≠ 0) : start d ∈ rays :=
  ⟨(fun e => n (by simpa [start] using congrArg X.tail e)), p⟩

lemma start_drop (h : z.1 0 = 0) : start (drop z) = z :=
  Prod.ext (X.ext_tail (by simp [start, h]) (by simp [start, drop])) rfl

lemma drop_end (h : gap s z.1 = 0) : endpt s (drop z) = z :=
  Prod.ext (gap_eq h).symm rfl

/-- Hit map and local inverse, in coordinates on launch and horizon.
Both hitting times are regular by transversality. -/
structure Passage (a : Model) (s : Side) (d : Deck) (p q : Deck → Deck) : Prop where
  reg : CAt a.q p d
  inv : CAt a.q q (p d)
  left : ∀ᶠ y in 𝓝 d, q (p y) = y
  walks : ∀ᶠ y in 𝓝 d, ∃ t, a.Crossing (start y) s t ∧ p y = drop (a.run t (start y))

lemma Crossing.passage (h : a.Crossing (start d) s r) : ∃ p q, Passage a s d p q := by
  obtain ⟨f, e, hf, w⟩ := h.stable
  let z : Deck → RayPt := fun y => a.run (f (start y)) (start y)
  have zs : CAt a.q z d := by
    have u := (a.run_reg h.mem (f (start d))).comp d
      ((hf.comp _ (start_reg _ _)).prodMk (start_reg _ _))
    exact u
  have zd : z d = a.run r (start d) := by simp [z, e]
  have m : z d ∈ rays := zd.symm ▸ a.runs h.mem r
  obtain ⟨g, -, hg, u⟩ := a.return_stable (r := -r) m (by
    rw [zd, a.undo h.mem]; simp [start])
  let ret := fun v => a.run (g v) v
  refine ⟨drop ∘ z, drop ∘ ret ∘ endpt s, (drop_reg _ _).comp _ zs, ?_, ?_, ?_⟩
  · have retreg : CAt a.q ret (endpt s (drop (z d))) := by
      rw [drop_end (by rw [zd]; exact h.zero)]
      have p := (a.run_reg m (g (z d))).comp (f := fun y => (g y, y)) (z d) (hg.prodMk contDiffAt_id)
      exact p
    exact (drop_reg _ _).comp _ (retreg.comp _ (end_reg (zd.symm ▸ h.tail) s _))
  · filter_upwards [(start_reg 0 d).continuousAt.eventually w, zs.continuousAt.eventually u]
      with y wy uy
    have eg : g (z y) = -f (start y) := (a.time_strict (a.runs wy.mem _)).injective
      (uy.trans (by rw [a.undo wy.mem]; simp [start]))
    simp only [comp_apply, drop_end (show gap s (z y).1 = 0 from wy.zero), ret, eg, z, a.undo wy.mem]
    simp [drop, start]
  · exact ((start_reg 0 d).continuousAt.eventually w).mono fun _ wy => ⟨_, wy, rfl⟩

/-! ### Localizing away from grazing rays

Take a cutoff on the space of crossings simultaneously away from charge zero
and zero brightness. Positive brightness ensures each such crossing can be
traced back to launch. After normalizing space-time and momentum, this gives
a compact set on which return time varies continuously, preventing escape at
the edges of the hitting region.
-/

variable (a)

/-- Charge squared times brightness, on double normalization to spheres.
This will control the cutoff at the received end. -/
def quality (z : RayPt) :=
  a.charge z ^ 2 * a.u.b z.1 z.2 * len z.2 ^ 2 / len z.1 ^ 2

lemma quality_pos (hz : z ∈ rays) :
    0 < a.quality z ↔ a.charge z ≠ 0 ∧ 0 < a.u.b z.1 z.2 := by
  rw [quality, div_pos_iff_of_pos_right (pow_pos (len_pos.mpr hz.1) 2),
    mul_pos_iff_of_pos_right (pow_pos (len_pos.mpr hz.2) 2), mul_pos_iff]
  simp [sq_pos_iff, sq_nonneg]

lemma quality_scale (hb : 0 < b) (hc : 0 < c) (z) :
    a.quality (scale b c z) = a.quality z := by
  have e : a.u.b (b • z.1) = a.u.b z.1 := congrFun (a.seed.css.snd b hb) z.1
  simp only [quality, scale, charge, e, a.cov_scale _ _ hb hc, a.gas.hom _ _ _ hc,
    len_smul, abs_of_pos hb, abs_of_pos hc, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp (disch := first | exact hb.ne' | exact hc.ne')

lemma quality_reg (hz : z ∈ rays) : CAt a.q a.quality z :=
  ((((a.charge_reg hz).pow 2).mul (a.breg hz)).mul
    (((contDiffAt_len hz.2).comp z contDiffAt_snd).pow 2)).div
      (((contDiffAt_len hz.1).comp z contDiffAt_fst).pow 2)
      (pow_ne_zero _ (len_ne_zero.mpr hz.1))

lemma time_compact {δ : ℝ} (pos : 0 < δ) {w : ℋ RayPt} {t : ℋ ℝ}
    (hw : Ev (w ∈ rays ∧ δ ≤ a.quality w ∧ (a.run t w).1 0 = 0)) :
    ∃ t₀, Cv t t₀ := by
  let y : ℋ RayPt := (ang w.1, ang w.2)
  have hy : Ev (y ∈ StableAttractors.shell 4 ×ˢ StableAttractors.shell 3) :=
    hw.mono fun h => ⟨ang_mem h.1.1, ang_mem h.1.2⟩
  have u : Ev (y ∈ rays ∧ δ ≤ a.quality y ∧ (a.run t y).1 0 = 0) := by
    evt [hw]
    have i := inv_pos.mpr (len_pos.mpr hw.1.1)
    have j := inv_pos.mpr (len_pos.mpr hw.1.2)
    refine ⟨scale_mem i j hw.1, hw.2.1.trans_eq (a.quality_scale i j w).symm, ?_⟩
    change (a.run t (scale (len w.1)⁻¹ (len w.2)⁻¹ w)).1 0 = 0
    rw [a.scale_run i j hw.1]
    simp [scale, hw.2.2]
  obtain ⟨z, hz, c⟩ := exists_cv_mem ((isCompact_shell 4).prod (isCompact_shell 3)) hy
  have m : z ∈ rays := ⟨ne_zero_of_mem_shell hz.1, ne_zero_of_mem_shell hz.2⟩
  have p : 0 < a.quality z := pos.trans_le (ge_of_tendsto
    ((a.quality_reg m).continuousAt.tendsto.comp c) (u.mono fun h => h.2.1))
  obtain ⟨r, e⟩ := a.room.reaches a.large a.gas a.flowZero _ _ ((a.quality_pos m).mp p).2.ne'
  obtain ⟨g, -, reg, h⟩ := a.return_stable m e
  refine ⟨_, (reg.continuousAt.tendsto.comp c).congr' ?_⟩
  filter_upwards [c.eventually h, u] with _ h u
  exact (a.time_strict u.1).injective (h.trans u.2.2.symm)

/-- At launch points approaching a miss, any hits eventually fail
a fixed quality threshold. The issue is that hit times in general
might escape. But the quality lower bound gives compactness of time
to launch; now take limits in the crossing equation. -/
lemma miss_side {δ : ℝ} (pos : 0 < δ) (s : Side)
    (hz : z ∈ rays) (miss : ¬ a.Hits z) :
    ∀ᶠ y in 𝓝 z, ∀ r, y.1 0 = 0 → a.Crossing y s r → a.quality (a.run r y) < δ := by
  by_contra! freq
  obtain ⟨y, c, e⟩ := exists_follows freq
  obtain ⟨t, h⟩ := Ev.exists_iff.mp e
  have tsub : ∃ r, Cv (-t) r := by
    apply a.time_compact pos (w := a.run t y)
    evt [h]
    exact ⟨a.runs h.2.1.mem t, h.2.2, by rw [a.undo h.2.1.mem]; exact h.1⟩
  obtain ⟨r, cr⟩ := tsub
  have ct : Cv t (-r) := by simpa using cr.neg
  have w : Cv (a.run t y) (a.run (-r) z) := by
    have := (a.run_reg hz _).continuousAt.tendsto.comp (ct.prodMk_nhds c)
    exact this
  have m := a.runs hz (-r)
  have p := pos.trans_le (ge_of_tendsto ((a.quality_reg m).continuousAt.tendsto.comp w)
    (h.mono fun e => e.2.2))
  refine miss ⟨s, -r, hz, ?_, ?_⟩
  · rw [← a.conserves hz (-r)]
    exact ((a.quality_pos m).mp p).1
  · have f : Continuous (gap s) := by unfold gap graph; fun_prop
    exact tendsto_nhds_unique_of_eventuallyEq
      (f.continuousAt.tendsto.comp w.fst_nhds) tendsto_const_nhds
      (h.mono fun e => e.2.1.zero)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Model
