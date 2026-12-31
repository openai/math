module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment.Plan
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment.Readings
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment.Twins
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment.Paths

/-!
# Running the solver in a camera

All inputs ordinary-real here. Fixed hardware, orders and basic test costs;
the camera itself may vary as precision becomes finer. `Desk`: amplify single-
and block-stability to full launch with synchronization. See `openDesk`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment

set_option autoImplicit false

noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.PDE SmoothBranching.Interior SmoothBranching.Interior.Nonlinear
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

open scoped SmoothBranching.FastInstances.Normed
open SmoothBranching.Interior.Camera

@[expose] public section

def Arm (c : Camera) (χ : V 3 → ℝ) (m d : ℕ) (h : ℝ) : Prop :=
  let plant := c.rig ⟨χ, m, fun _ => h ^ d⟩
  plant.OneCycle ∧ plant.Blocks (fun b => Long.back b h)

structure Ready (g : Console) (F : Short.Frame Cassette) (f : Format) : Prop where
  book : f.book.Ok g
  valid : Short.Valid g.hardware F
  cutoff : Short.Cutoff f.χ
  order : 50 ≤ f.k
  gap : f.k + 20 ≤ f.j
  power : (f.j+1)*f.j ≤ f.d

def Desk (g : Console) (F : Short.Frame Cassette) (f : Format) (h : ℝ) : Prop :=
  ∀ c : Camera, c.toConsole = g →
    Arm c f.χ f.j f.d h → Arm c f.χ f.k f.d h →
    (∀ i, c.Exposed f.book.toStockroom i) →
    (∀ i, Short.Coeff (c.rig reset) F i h f.j) →
    (∀ i, ∀ x ∈ slab c.I, jnorm f.j ((c.rig reset).defect i) x ≤ f.ε h ^ 20) →
    ∃ B > 0, ∀ᶠ a in atTop, ∃ run, Lines (c.rig (f.keys h)) f.k (f.ε h) B a run

end

variable {g : Console} {F : Short.Frame Cassette} {f : Format}

lemma Ready.high (p : Ready g F f) : 50 ≤ f.j :=
  p.order.trans ((Nat.le_add_right ..).trans p.gap)

public lemma Ready.positive (p : Ready g F f) : 0 < f.d :=
  lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) ((by decide : 0 < 50).trans_le p.high)) p.power

def stride (h : ℝ) := ⌊(Short.span h)^5⌋₊ + 1

lemma slow : Tendsto stride (𝓝[>] 0) atTop := by
  have span : Tendsto Short.span (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have pow := (tendsto_pow_atTop (by decide : 5 ≠ 0)).comp span
  exact tendsto_atTop_mono (fun _ => Nat.le_succ _) (tendsto_nat_floor_atTop.comp pow)

variable {c : Camera} {χ : V 3 → ℝ} {m d : ℕ} {h : ℝ}

lemma Arm.ends (p : Arm c χ m d h) :
    ∀ᶠ i in atTop, EndsAt (c.rig ⟨χ, m, fun _ => h^d⟩) m (h^d) (stride h) i := by
  filter_upwards [p.2] with i hi
  unfold EndsAt
  have eq : i+1-stride h = Long.back i h := by unfold stride Long.back; omega
  rw [eq]
  exact hi

/-- Margin for pointwise base-jet loss. -/
lemma power_loss {j : ℕ} {b : ℝ} (pow : (j+1)*j ≤ d)
    (hp : 0 < h) (le : h ≤ 1/2) (bp : 0 ≤ b) (hb : b ≤ (h^j)⁻¹) :
    (1 + b)^j ≤ (h^d)⁻¹ := by
  have one := le.trans (by norm_num : (1 : ℝ)/2 ≤ 1)
  have two : 2 ≤ h⁻¹ := by
    calc
      2 = ((1 : ℝ)/2)⁻¹ := by norm_num
      _ ≤ _ := inv_anti₀ hp le
  have pos := pow_pos hp j
  have lo : 1 ≤ (h^j)⁻¹ := (inv_one (G := ℝ)).symm.trans_le (inv_anti₀ pos (pow_le_one₀ hp.le one))
  have high : 1 + b ≤ (h^(j+1))⁻¹ := by
    apply (add_le_add lo hb).trans
    rw [pow_succ, mul_inv_rev, ← two_mul]
    exact mul_le_mul_of_nonneg_right two (inv_pos.mpr pos).le
  apply (pow_le_pow_left₀ (add_nonneg zero_le_one bp) high j).trans
  rw [inv_pow, ← pow_mul]
  exact inv_anti₀ (pow_pos hp d) (pow_le_pow_of_le_one hp.le one pow)

-- Instance shortcut here and in Provider

public lemma cassette_dim : FiniteDimensional ℝ Cassette := by infer_instance

attribute [local instance] cassette_dim

public theorem openDesk [WaveAPI] [FinitePropagation] (p : Ready g F f) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Desk g F f h := by
  let C := f.book.readingCost f.j
  let N := (8 + 2/f.book.r) * C
  have cp : 0 < C := p.book.reading_pos _
  have np : 0 < N := by have := p.book.rpos; unfold N; positivity
  have hk : 10 ≤ f.k := le_trans (by decide) p.order
  have j1 : 1 ≤ f.j := le_trans (by decide) p.high
  have batch : Batch g.hardware f.j F.compact f.book.r C :=
    ⟨p.high, p.valid.margin, p.valid.period, p.valid.compact,
      p.valid.dom, p.book.rpos, cp⟩
  have q : Real.exp (-g.T) < 1 := Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos ((mul_pos (by norm_num) batch.margin).trans batch.period))
  have slow_q := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le q).comp slow
  have here : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have zero : Tendsto f.ε (𝓝[>] 0) (𝓝 0) := by
    unfold Format.ε
    simpa only [zero_pow p.positive.ne'] using here.pow f.d
  have right : Tendsto f.ε (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨zero, mem_of_superset self_mem_nhdsWithin
      (fun x (hx : 0 < x) => pow_pos hx f.d)⟩
  filter_upwards [self_mem_nhdsWithin, here.eventually (ge_mem_nhds (show (0 : ℝ)<1/2 by norm_num)),
    zero.eventually (ge_mem_nhds (show (0 : ℝ)<1/16 by norm_num)),
    slow_q.eventually (ge_mem_nhds (show (0 : ℝ)<1/4 by norm_num)),
    right.eventually (twins batch F.low hk p.gap np)]
    with h (hp : 0 < h) half small long rule c hg high low exposed coeff defect
  subst g
  let s := c.rig (f.keys h)
  have late : ∀ᶠ i in atTop, Slot s f.k (f.ε h) i := by
    filter_upwards [high.1] with i brief
    have e := exposed i
    have test : CycleTests s F.compact F.low f.book.r C i :=
      ⟨(coeff i).low.compact, (coeff i).low.low,
        fun x hx => power_loss p.power hp half (jnorm_nonneg ..)
          ((coeff i).high f.j ⟨j1, le_rfl⟩ x hx),
        defect i, param_reg p.book.toCabinet (f.keys h) e.warm _,
        p.book.estimates e (f.keys h) _, brief⟩
    exact rule s i rfl rfl rfl test (feedback p.book e (f.keys h))

  obtain ⟨a₀, all⟩ := eventually_atTop.1 (late.and (high.ends.and low.ends))
  refine ⟨stride h, Nat.succ_pos _, eventually_atTop.2 ⟨a₀, fun a ha => ?_⟩⟩
  have mach : Machine s f.k (f.ε h) (stride h) a :=
    ⟨(Nat.le_add_right ..).trans p.gap, batch.margin, batch.period,
      ⟨p.cutoff.1, p.cutoff.2.1⟩, fun _ => rfl, pow_pos hp _, small, Nat.succ_pos _, long,
      fun i hi => (all i (ha.trans hi)).1,
      matches_all p.book.toCabinet (f.keys h),
      fun i hi => (all i (ha.trans hi)).2.1,
      fun i hi => (all i (ha.trans hi)).2.2⟩
  exact mach.lines

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment
