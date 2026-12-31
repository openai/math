module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APICalibration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Anch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIFerry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Ref.Flow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Chart

/-!
# Exit and launch density

Compare the exit density, read at the marker on full-disk exits, back
to the news integral along compact-core scri. In particular we needn't
assume calibration of the metric in the exit chart all the way to the
late cutoff. We then combine with propagation to launch, pasting pieces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Ref

set_option autoImplicit false

noncomputable section
section
open scoped Extensions.Matrix FilterAll RealArith Ultra.Grow

open Filter Set Cartan Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Comparing integrals -/

/-- A half-news source on the compact calibration, and observation by a signal
on a distant slab. Allow early onset before the rim. -/
structure Beam (l : Sleeve) (z : Depth) (a : ℝ) (P σ : Hy (ℝ → News)) : Prop where
  early : a ≤ l.early
  source : Source z z.cheap P
  continuous : Through a (z.R / 20) σ
  decay (u : Hy ℝ) : In a (z.R / 20) u → ‖σ u‖ ≲[z.cheap] (u + (1 - a))⁻¹
  reads (u : Hy ℝ) : Ev (a ≤ u) → u ≲[z.cheap] 1 →
    ‖σ u - (if l.early ≤ u then (2 : ℝ) • P (l.tick u) else 0)‖ ≺[z.cheap] 1

namespace Beam

lemma ret_one (l : Sleeve) : l.ret 1 = l.early := by
  simp [Sleeve.ret]

lemma ret_tick (l : Sleeve) (u : ℝ) : l.ret (l.tick u) = u := by
  rw [Sleeve.ret, Sleeve.tick, inv_inv]; rarith

lemma tick_ret (l : Sleeve) (s : ℝ) : l.tick (l.ret s) = s := by
  rw [Sleeve.tick, Sleeve.ret, show _ - _ + _ = s⁻¹ by rarith, inv_inv]

lemma ret_anti (l : Sleeve) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    l.ret t ≤ l.ret s := by
  unfold Sleeve.ret; gcongr

lemma ret_der (l : Sleeve) {s : ℝ} (hs : 0 < s) :
    HasDerivAt l.ret (-(s ^ 2)⁻¹) s :=
  (hasDerivAt_inv hs.ne').const_add _

lemma horizon (z : Depth) (u : ℝ) : Ev (u ≤ z.R / 20) := by
  ugrow [deep z, z.positive]

variable (l : Sleeve) (z : Depth)

lemma scale : l.tick (z.R / 20) ≐ z.R⁻¹ := by
  unfold Sleeve.tick; ugrow [deep z]

lemma small : l.tick (z.R / 20) ≺[z.cheap] 1 := by
  ugrow [scale l z, tiny_cut z]

lemma start : Safe z (l.tick (z.R / 20)) where
  tick := .of_le (by unfold Sleeve.tick; ugrow [deep z, z.positive]) (by ugrow [small l z])
  enough := (scale l z).2

variable {l z} {s : Hy ℝ}

lemma safe (hs : In (l.tick (z.R / 20)) 1 s) : Safe z s :=
  (start l z).between .one hs

lemma maps (hs : In (l.tick (z.R / 20)) 1 s) : Ev (l.ret s ∈ Icc l.early (z.R / 20)) :=
  filter_all _ => ⟨(ret_one l).ge.trans (ret_anti l ¡(safe hs).pos ¡(safe hs).tick.tick_le),
    (ret_anti l ¡(start l z).pos (¡(hs.icc (start l z).tick.tick_le)).1).trans
      (ret_tick l _).le⟩

variable {a : ℝ} {P σ : Hy (ℝ → News)} (b : Beam l z a P σ)
include b

lemma mid : In a (z.R / 20) l.early := .of_le (.of_forall b.early) (horizon ..)

lemma stays (hs : In (l.tick (z.R / 20)) 1 s) : In a (z.R / 20) (l.ret s) :=
  (In.of_icc (maps hs)).trans b.mid .stop

lemma through : Through a (z.R / 20) (fun u => fluxSq (σ u)) :=
  fun u hu => filter_all _ => fluxSq_c.continuousAt.comp ¡(b.continuous u hu)

/-- Before the rim cut. -/
lemma before : (∫ u in a..l.early, fluxSq (σ u)) ≺[z.cheap] 1 := by
  simp only [intervalIntegral.integral_symm l.early a]
  suffices (∫ u in l.early..a, fluxSq (σ u)) ≺[z.cheap] 1 by ugrow [this]
  refine (b.through.cut b.mid .start).off (by ugrow []) (fun u hu => ?_)
    (fun u hu far => ?_)
  · have hu' := hu.trans b.mid .start
    have shift : Ev (1 ≤ u + (1 - a)) := by
      filter_upwards [(hu'.icc (horizon ..)).left] with i hi
      rarith [hi]
    ugrow [shift, b.decay u hu', fluxSq_cost (σ u)]
  · obtain ⟨left, right⟩ := ev_and.mp (hu.symm.icc (.of_forall b.early))
    have ub : u ≲[z.cheap] 1 := by ugrow [left, right]
    have early : Ev (¬ l.early ≤ u) := by ugrow [far, right]
    have e : Ev (‖σ u - (if l.early ≤ u then (2 : ℝ) • P (l.tick u) else 0)‖ = ‖σ u‖) :=
      early.mono fun h => by rw [ite_eq_right h, sub_zero]
    ugrow [e, b.reads u left ub, fluxSq_cost (σ u)]

/-- Reticking the late part. -/
lemma late :
    Ev (∫ u in l.early..z.R / 20, fluxSq (σ u) =
      ∫ t in l.tick (z.R / 20)..1, fluxSq (σ (l.ret t)) / t ^ 2) := by
  have e : Ev (∫ t in l.tick (z.R / 20)..1, -(fluxSq (σ (l.ret t)) / t ^ 2) =
      ∫ u in z.R / 20..l.early, fluxSq (σ u)) := by
    refine subst_integral l.ret (fun t => -(t ^ 2)⁻¹) (.of_forall (ret_tick ..))
      (.of_forall (ret_one l)) (fun t ht => (safe ht).pos.mono (ret_der l))
      (fun t ht => ?_) (fun t ht => b.through _ (b.stays ht))
      (fun _ _ => .of_forall (by intro i; simp only [mul_neg, div_eq_mul_inv]))
    exact (safe ht).pos.mono fun pos =>
      ((continuousAt_id.pow 2).inv₀ (pow_ne_zero _ pos.ne')).neg
  filter_upwards [e] with i e
  rw [intervalIntegral.integral_symm, ← e, intervalIntegral.integral_neg, neg_neg]

lemma through_late :
    Through (l.tick (z.R / 20)) 1 (fun t => fluxSq (σ (l.ret t)) / t ^ 2) := by
  intro t ht
  filter_upwards [b.through _ (b.stays ht), (safe ht).pos] with i c pos
  exact (c.comp (ret_der l pos).continuousAt).div (continuousAt_id.pow 2) (pow_ne_zero _ pos.ne')

lemma late_cost (hs : In (l.tick (z.R / 20)) 1 s) : ‖σ (l.ret s)‖ ≲[z.cheap] s := by
  have shift : Ev (s⁻¹ ≤ l.ret s + (1 - a)) := by
    refine .of_forall ?_; intro i; unfold Sleeve.ret; rarith [b.early]
  ugrow [shift, (safe hs).pos, b.decay _ (b.stays hs)]

lemma near (hs : In (l.tick (z.R / 20)) 1 s) (hu : 1 ≲[z.cheap] s) :
    fluxSq (σ (l.ret s)) / s ^ 2 - watts s (P s) ≺[z.cheap] 1 := by
  have e : Ev (‖σ (l.ret s) - (if l.early ≤ l.ret s then (2 : ℝ) • P (l.tick (l.ret s)) else 0)‖
      = ‖σ (l.ret s) - (2 : ℝ) • P s‖) :=
    (maps hs).left.mono fun h => by rw [ite_eq_left h, tick_ret]
  have near : ‖σ (l.ret s) - (2 : ℝ) • P s‖ ≺[z.cheap] 1 := by
    ugrow [e, b.reads _ ((b.stays hs).icc (horizon ..)).left (by unfold Sleeve.ret; ugrow [hu])]
  have cost : ‖(2 : ℝ) • P s‖ ≲[z.cheap] s := by
    simp only [norm_smul]; ugrow [b.source.cost (safe hs)]
  simp only [watts, show (4 : ℝ) = 2 ^ 2 by norm_num, ← fluxSq_smul, ← sub_div]
  ugrow [fluxSq_sub (σ (l.ret s)) ((2 : ℝ) • P s), b.late_cost hs, near, cost, hu]

lemma compare :
    (∫ u in a..z.R / 20, fluxSq (σ u)) - fluence P z.R⁻¹ 1 ≺[z.cheap] 1 := by
  have shift : fluence P z.R⁻¹ (l.tick (z.R / 20)) ≺[z.cheap] 1 := by
    ugrow [b.source.fluence_cost .cut (start l z), small l z, tiny_cut z]
  have lit := b.source.lit (start l z) .one
  have err : (∫ t in l.tick (z.R / 20)..1, fluxSq (σ (l.ret t)) / t ^ 2 - watts t (P t))
      ≺[z.cheap] 1 := by
    refine (b.through_late.sub lit.through).off (by ugrow [small l z]) (fun t ht => ?_)
      (fun t ht far => b.near ht (by ugrow [small l z, far]))
    ugrow [fluxSq_cost (σ (l.ret t)), b.late_cost ht, b.source.cost (safe ht), watts_cost t (P t)]
  have e : Ev ((∫ u in a..z.R / 20, fluxSq (σ u)) - fluence P z.R⁻¹ 1 =
      (∫ u in a..l.early, fluxSq (σ u)) - fluence P z.R⁻¹ (l.tick (z.R / 20)) +
        (∫ t in l.tick (z.R / 20)..1, fluxSq (σ (l.ret t)) / t ^ 2 - watts t (P t))) :=
    filter_all _ => by
      rw [¡(b.through.split b.mid), ¡b.late, ← ¡(b.source.add .cut (start l z) .one),
          ¡(b.through_late.sub_int lit.through)]
      unfold fluence watts; rarith
  ugrow [shift, err, e, b.before]

end Beam

/-! ## Signal decay in the integration range -/

lemma TF_c : Continuous (fun p : V 3 × Mat 4 4 => scrTF p.1 p.2) := by
  unfold scrTF scrProj; fun_prop

lemma TF_smul (θ : V 3) (g : Mat 4 4) (r : ℝ) :
    scrTF θ (r • g) = r • scrTF θ g := by
  simp only [scrTF, Matrix.submatrix_smul, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, mul_div_assoc, mul_smul, smul_sub]

lemma TF_cost {θ : Hy (V 3)} (hθ : Angle θ) (g : Hy (Mat 4 4)) : ‖scrTF θ g‖ ≲ ‖g‖ := by
  let v : Hy (Mat 4 4) := ‖g‖⁻¹ • g
  obtain ⟨_, _, hx⟩ := hθ.near
  obtain ⟨_, hv⟩ := has_near (u := v) (by simp only [v, norm_smul]; ugrow [])
  have k : ‖scrTF θ v‖ ≲ 1 := near_cost ((hx.prodMk hv).map_nhds TF_c.continuousAt)
  have e : Ev (‖scrTF θ g‖ = ‖‖g‖‖ * ‖scrTF θ v‖) := by
    refine .of_forall ?_; intro i
    have e : ‖g‖ • v = g := by
      by_cases h : g = 0
      · simp only [h, norm_zero, zero_smul]
      · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _
    rw [← norm_smul, ← TF_smul, e]
  ugrow [k, e]

open Past

lemma shift_pd (b : Band) (g : Rep) (p : V 4) :
    pd 0 g p = pd 0 (LR.dev (Canvas.shift (-b.shift) g)) (b.shifted p) := by
  have e : tx (-b.shift) (0 : V 3) = -tx b.shift 0 := by
    simpa only [neg_zero] using tx_neg b.shift (0 : V 3)
  unfold LR.dev
  rw [pd_sub_const]
  unfold pd Canvas.shift Band.shifted
  rw [fderiv_comp_add_right, e, add_neg_cancel_right]

/-- A time derivative costs inverse retarded time. -/
lemma pd_chart {a : Hy ℝ} {p : Hy (V 4)} {g : Hy Rep}
    (hp : Ev (0 < ret p)) (h : LR.J 1 a g p) :
    Ev (ContinuousAt (pd 0 g) p) ∧ ‖pd 0 g p‖ ≲ a * (ret p)⁻¹ := by
  have good : LR.Good p := hp.mono fun h => sub_pos.mp h
  have le : Ev (ret p ≤ LR.Q p) := good.ev.mono LR.Inside.sub_le_Q
  have j := h.pd (k := 0) good 0
  refine ⟨(j.reg good).ev.mono (fun c => c.continuousAt), ?_⟩
  ugrow [j.val good, le, hp]

lemma ret_shift (b : Band) (p : V 4) : ret (b.shifted p) = ret p + b.shift := by
  simp only [ret, Band.shifted, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero]
  rarith

variable [Request] [Design] [Scene] {b : Band} {c : Hy Cabin} {p : Hy (V 4)}
  {g : Hy Rep} {θ : Hy (V 3)} {R u : Hy ℝ}

lemma pd_decay (hp : Ev (b.early ≤ ret p)) (h : ExitBounds ∞ b R g p) :
    Ev (ContinuousAt (pd 0 g) p) ∧ ‖pd 0 g p‖ ≲[Launch.bh] R⁻¹ * (ret p + b.shift)⁻¹ := by
  let v : Hy Rep := LR.dev (Canvas.shift (-b.shift) g)
  let a : Hy ℝ := jnorm 1 (v ∘ LR.chart (b.shifted p)) 0
  have jet := (h 1 (by decide)).1
  have J : LR.J 1 a v (b.shifted p) := ⟨jet.cd, .rfl⟩
  have pos : Ev (0 < ret (b.shifted p)) := hp.mono fun h => by
    rw [ret_shift, Band.shift]; rarith [h]
  obtain ⟨cont, cost⟩ := pd_chart pos J
  constructor
  · filter_upwards [cont] with i hi
    rw [funext (shift_pd b g)]
    exact hi.comp (continuousAt_id.add continuousAt_const)
  · have base : a ≲[Launch.bh] R⁻¹ := jet.bound
    have e : Ev (‖pd 0 g p‖ = ‖pd 0 v (b.shifted p)‖) :=
      .of_forall (congrArg _ (shift_pd b g p))
    simp only [ret_shift] at cost
    ugrow [cost, base, e]

lemma screen_decay (hp : Ev (b.early ≤ ret p)) (h : ExitBounds ∞ b R g p)
    (ne : Ev (sp p ≠ 0)) (rad_cost : rad (sp p) ≲ R) :
    Ev (ContinuousAt (screenSignal g) p) ∧
    ‖screenSignal g p‖ ≲[Launch.bh] (ret p + b.shift)⁻¹ := by
  obtain ⟨cont, cost⟩ := pd_decay hp h
  constructor
  · filter_upwards [cont, ne] with i c ne
    have ang := (contDiffAt_dir (k := 0) ne).continuousAt.comp continuous_sp.continuousAt
    have screen := TF_c.continuousAt.comp (ang.prodMk c)
    have rad' : ContinuousAt (rad ∘ sp) p := (continuous_rad.comp continuous_sp).continuousAt
    exact rad'.smul screen
  · simp only [screenSignal, norm_smul]
    ugrow [rad_cost, cost, TF_cost (.unit (ne.mono rad_dir)) (pd 0 g p)]

lemma small_ball (h : GoodR R) : m * R ≺ 1 := by
  have cheap := (huge_base h.positive h.large.strict).same_poly
  have down : m ≲ r0 := .of_le (.of_forall m_pos.le)
    (.of_forall (scale_lt (by decide) (by decide) (by decide)).le)
  ugrow [cheap, down, h.small]

def mark (r : ℝ) (x : V 3) (t : ℝ) := tx (2 * r) ((2 * r - t) • x)

omit [Request] [Design] [Scene] in
lemma mark_c (r : ℝ) (x : V 3) : Continuous (mark r x) := by
  change Continuous (fun t => txCLE 3 (2 * r, (2 * r - t) • x))
  fun_prop

open scoped Real

lemma mark_decay (full : b.full = true) (h : Ready ∞ g b c)
    (hθ : Ev (rad θ = 1)) (hu : Ev (u ∈ Icc b.early (c.R / 20))) :
    Ev (ContinuousAt (c.signal ∘ mark c.R θ) u) ∧
    ‖c.signal (mark c.R θ u)‖ ≲[Launch.bh] (u + b.shift)⁻¹ := by
  let p : Hy (V 4) := mark c.R θ u
  have pos := h.radius.positive
  have time : Ev (p 0 = 2 * c.R) := .of_forall (tx_zero ..)
  have width : Ev (0 < 2 * c.R - u) := filter_all _ => by rarith [¡pos, ¡hu.right]
  have rad' : Ev (rad (sp p) = 2 * c.R - u) := filter_all _ => by
    rw [show p = mark c.R θ u from rfl, mark, sp_tx, rad_smul, abs_of_pos ¡width, ¡hθ, mul_one]
  have ne : Ev (sp p ≠ 0) := filter_all _ => rad_pos_iff.mp (¡rad' ▸ ¡width)
  have cost : rad (sp p) ≲ c.R := by ugrow [rad', hu.left, hu.right, h.radius.large]
  have ball : Ev (m * rad (sp p) ≤ π / 2) := by
    ugrow [small_ball h.radius, cost, fixed_lower π Real.pi_pos.ne',
      show Ev (0 < π) from .of_forall Real.pi_pos]
  have slab : Ev (p ∈ c.slab b) := filter_all _ =>
    ⟨¡ball, ⟨by rarith [¡time, ¡pos], by rarith [¡time, ¡pos]⟩, .inl full⟩
  have t : Ev (ret p = u) := filter_all _ => by rw [ret, ¡time, ¡rad', sub_sub_cancel]
  have hp : Ev (b.early ≤ ret p) := filter_all _ => by rw [¡t]; exact ¡hu.left
  obtain ⟨cont, dec⟩ := screen_decay hp (h.bounds p slab hp) ne cost
  constructor
  · unfold p at cont
    exact cont.mono fun h => h.comp (mark_c _ _).continuousAt
  · exact dec.trans (.of_ev_eq (filter_all _ => by rw [¡t]))

/-! ## Ferry -/

variable {M : Model} {f : Hy Rig} {ρ : ℝ} {z : Depth}

lemma crossing_density (shape : z.cheap = Launch.bh)
    (field : Calm M ρ z f)
    (full : b.full = true) (ready : Ready ∞ g b c) (same : Ev (c.R = z.R))
    (early : b.early ≤ M.sl.early) (reads : Reads M.sl z f b c) (hθ : Ev (rad θ = 1)) :
    c.density b θ - fluor M.sl f z.R θ ≺[z.cheap] 1 := by
  let σ : Hy (ℝ → News) := c.signal ∘ mark c.R θ
  have interval {u : Hy ℝ} (hu : In b.early (z.R / 20) u) :
      Ev (u ∈ Icc b.early (c.R / 20)) :=
    filter_all _ => by rw [¡same]; exact ¡(hu.icc (Beam.horizon ..))
  have beam : Beam M.sl z b.early (half M f θ) σ := {
    early
    source := field.source (.unit hθ)
    continuous := fun _ hu => (mark_decay full ready hθ (interval hu)).1
    decay := fun _ hu => by rw [shape]; exact (mark_decay full ready hθ (interval hu)).2
    reads := fun u au ub => reads θ u (hθ.and au) ub
  }
  have e : Ev (c.density b θ - fluor M.sl f z.R θ =
      (∫ u in b.early..z.R / 20, fluxSq (σ u)) - fluence (half M f θ) z.R⁻¹ 1) :=
    same.mono fun h => by rw [← h]; rfl
  ugrow [e, beam.compare]

omit [Request] [Design] [Scene] in
lemma all_pow {x : Hy ℝ} (hx : ∀ n : ℕ, x ≲ z.h ^ n) : x ≺[z.cheap] 1 := by
  have huge := huge_h z
  refine huge.strict_poly_iff.mpr fun d hd => ?_
  obtain ⟨d₀, e⟩ := std_zero_iff.mp hd
  obtain ⟨n, hn⟩ := exists_nat_gt d₀
  have le : Ev (z.h⁻¹ ^ d ≤ (z.h ^ n)⁻¹) := filter_all _ => by
    rw [← inv_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (¡huge.one_lt).le ((¡e).le.trans hn.le)
  have cost := hx (n + 1)
  simp only [pow_succ] at cost
  ugrow [cost, le, huge.rpow_pos d, z.tiny]

variable [CoastAPI] [PadAPI] [CurveAPI] [ScriAPI] [Align.Arenas]

open Align

lemma ferry_density {T : Type} [TopologicalSpace T] {U : Set T} {d} {F : Hy (T → Rig)}
    (crew : Crew U M d ρ z F) {C : Hy (T → Cabin)} (k : Crossing U M z F b C)
    {x : Hy T} (hx : Ev (x ∈ U)) {Z : Hy Rep}
    (de : Trek.Density b (C x) arena.fill Z) {s : Hy ℝ}
    (hs : Ev (|s - r0| ≤ r0 / 10 ∧ rad θ = 1)) :
    Launch.launchDensity Z arena.fill s θ - fluor M.sl (F x) z.R θ ≺[Launch.bh] 1 := by
  have e [i : UIdx] : z.h = h := congrFun crew.shape i
  have shape : z.cheap = Launch.bh := by simp only [Depth.cheap, e]
  have common : Ev ((C x).R = z.R) := filter_all _ => (¡k.ready.common) _ ¡hx
  have u := crossing_density shape (calm crew.quiet (crew.blend _ hx))
    k.ready.full (k.ready.ready _ hx) common k.early (k.read _ hx) hs.right
  have v : Launch.launchDensity Z arena.fill s θ - (C x).density b θ ≺[z.cheap] 1 :=
    all_pow fun n => by simp only [e]; exact de.transfer _ _ n hs
  rw [← shape]
  have sum : Ev ((Launch.launchDensity Z arena.fill s θ - (C x).density b θ) +
      ((C x).density b θ - fluor M.sl (F x) z.R θ) =
      Launch.launchDensity Z arena.fill s θ - fluor M.sl (F x) z.R θ) :=
    .of_forall (sub_add_sub_cancel ..)
  ugrow [u, v, sum]

public theorem makeFerry [CrossingAPI] [Trek.API] [Piece.PasteAPI] [Sky.AnchAPI] : FerryAPI := by
  constructor
  intro T _ U M d ρ z f crew
  obtain ⟨b, c, k⟩ := CrossingAPI.cross crew
  obtain ⟨Z, family, segs⟩ := Trek.API.family _ _ _ _ crew.nonempty k.ready
  refine ⟨Z, fun x hx => (family x hx).1,
    filter_all _ => fun x hx => ((¡segs) x hx).1, ?_, ?_⟩
  · filter_upwards [k.arrive, segs] with i arr segs x hx
    obtain ⟨P, ok, anch, a, top⟩ := arr x hx
    obtain ⟨s, S⟩ := (segs x hx).2
    obtain ⟨R, _, _, t⟩ := Piece.PasteAPI.paste ok S.piece_ok top S.bottom
    exact ⟨R, t.ok, Sky.AnchAPI.paste t anch, _, t.liftTop S.top_mark⟩
  · exact fun x _ _ h => ferry_density crew k h.left (family x h.left).2 h.right

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.Ref.makeFerry

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Ref
