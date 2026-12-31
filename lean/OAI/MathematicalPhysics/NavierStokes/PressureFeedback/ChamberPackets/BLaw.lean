module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RB.Desk.Returns
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.AlgebraOfSoftBall


open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set Function
open scoped ContDiff Topology
open scoped Analysis.NormEstimates.FastNormed FastVector PressureFeedback.ChamberPackets.FastPacket

namespace PressureFeedback.ChamberPackets.RB

open Cargo

variable {p : CostBounds}

structure Edge (p : CostBounds) (s t : Slot) : Prop where
  src : s.Ok
  dst : t.Ok
  le : s ≤ t
  gap : (p.S ^ (1.129 : ℝ))⁻¹ ≤ t.loss - s.loss

theorem three [p.Ready] {s t : Slot} (hs : s.Ok) (ht : t.Ok)
    (hle : s ≤ t)
    (h : s.loss + p.S ^ (-1.128 : ℝ) ≤ t.loss) :
    ∃ u v, Edge p s u ∧ Edge p u v ∧ Edge p v t := by
  let gap := (p.S ^ (1.129 : ℝ))⁻¹
  have hg : 0 ≤ gap := by unfold gap; spend []
  let next (s : Slot) : Slot := ⟨s.tier, s.loss + gap⟩
  have step (s) : s ≤ next s := ⟨le_rfl, le_add_of_nonneg_right hg⟩
  let u := next s
  let v := next u
  have h₃ : v.loss + gap ≤ t.loss := by
    change _ + _ + _ + gap ≤ _
    rw [add_assoc, add_assoc]
    exact (add_le_add le_rfl (by unfold gap; spend [])).trans h
  have end_ : v ≤ t := ⟨hle.1, (le_add_of_nonneg_right hg).trans h₃⟩
  have hsu : s ≤ u := step _
  have huv : u ≤ v := step _
  have hu : u.Ok := ⟨hs.1.trans hsu.2, huv.2.trans (end_.2.trans ht.2)⟩
  have hv : v.Ok := ⟨hu.1.trans huv.2, end_.2.trans ht.2⟩
  exact ⟨u, v, ⟨hs, hu, hsu, le_sub_iff_add_le'.mpr le_rfl⟩,
    ⟨hu, hv, huv, le_sub_iff_add_le'.mpr le_rfl⟩,
    ⟨hv, ht, end_, le_sub_iff_add_le'.mpr h₃⟩⟩

namespace Desk

variable (d : Desk p)

abbrev travel := d.f.travel d.c

/-- Induced momentum. -/
def twist (z : WallField) : WallField := fun t x => cross (z t x) (d.f.launch x)

/-- Projected velocity in spatial components evaluated at labels. -/
def vel (m : WallField) (t : ℝ) : R3 → R3 :=
  project (d.f.Y₀ t) (placed (d.f.Y₀ t) (m t))

def iv : ℝ → R3 → Mat 3 3 := fun t x => (d.f.F₀ t x).inverse

structure Fed : Prop where
  texture : d.f.Textured d.c
  level : d.l = 100
  coerces : Coerces d.c d.f

theorem moves : Moves d.f.Y₀ := d.h.woven.panel.moves 0

theorem twist_add (x y) : d.twist (x + y) = d.twist x + d.twist y := by
  funext t z
  exact cross_add_left ..

theorem twist_zero : d.twist 0 = 0 := by
  funext t x
  exact cross_zero_left _

theorem twist_prim {x} (hx : Good x) :
    d.twist (prim d.a d.f.b x) = prim d.a d.f.b (d.twist x) := by
  funext t z
  exact (hx.prim_map ((crossCLM ℝ).flip (d.f.launch z)) ..).symm

theorem taper_here : d.c.wall.Here d.c.wall.taper :=
  (Wall.taper_kept d.ok.wall_pos).weaken d.ok.wall_pos (by norm_num)

theorem travel_here (m) : d.c.wall.Here (d.travel m) :=
  d.taper_here.smul _

theorem travel_zero : d.travel 0 = 0 := by
  have e (t) : placed (d.f.Y₀ t) 0 = 0 := by funext x; simp [placed]
  funext t x
  simp [travel, Staff.travel, e, project_zero]

variable {m n : WallField}

theorem travel_add [KernelTheory]
    (gm : Good m) (gn : Good n)
    (hm : d.c.wall.Here m) (hn : d.c.wall.Here n) :
    d.travel (m + n) = d.travel m + d.travel n := by
  funext t x
  have e : placed (d.f.Y₀ t) (m t + n t) =
      placed (d.f.Y₀ t) (m t) + placed (d.f.Y₀ t) (n t) := by
    funext y
    simp [placed]
  have a := d.moves.project_add t ((d.moves.good_placed gm).smooth t)
    ((d.moves.good_placed gn).smooth t) ((hm.placed _).compact t) ((hn.placed _).compact t)
  simp [travel, Staff.travel, e, a, smul_add]

def coat := d.c.wall.taper • d.iv

theorem coat_kept : d.c.wall.Here d.coat :=
  d.taper_here.smul _

theorem travel_apply (t x) :
    d.travel m t x = d.coat t x (d.vel m t x) := rfl

theorem lens (t x) : d.c.wall.lens t x = 1 ∨ 1.72 * d.c.wall.D < ‖x‖ :=
  (le_or_gt _ _).imp_left fun hx => Wall.lens_one d.ok.wall_pos _ (hx.trans
    (mul_le_mul_of_nonneg_right (by norm_num) d.ok.wall_pos.le))

theorem travel_lensed (t x) :
    d.travel m t x = d.coat t x ((d.c.wall.lens • d.vel m) t x) := by
  rw [travel_apply]
  rcases d.lens t x with h|h
  · rw [Pi.smul_apply', Pi.smul_apply', h, one_smul]
  · rw [d.coat_kept _ _ h]
    rfl

theorem k400 : d.k ≤ 400 := d.bound.trans (by decide)
theorem n400 : d.n ≤ 400 := (Nat.le_succ _).trans d.k400

variable {s s' : Slot} {b : ℝ} [p.Ready]

theorem nominal {k} : Displacement d.c k s d.f.Y₀ d.f.Y₀ 0 where
  here := by rw [sub_self]; exact Wall.Kept.zero
  small := by spend []
  bound := by rw [sub_self]; exact PlusBall.zero

theorem response [KernelLaw p] (e : Edge p s s') {k} (hk : k ≤ 390) :
    ResponseBound d.c d.f.Y₀ k s s' :=
  KernelLaw.response d.ok d.h.sustains hk e.src e.dst e.le
    (le_sub_iff_add_le'.mp (le_trans (by spend []) e.gap))

namespace Fed

variable {d} (h : d.Fed)
include h

theorem lens_cost (hs : s.Ok) :
    PlusBall d.c d.k s (d.c.wall.lens • d.iv) (p.a 890) :=
  (h.texture.inverse.order (d.hk.2.trans (by decide))).slot d.ok hs.zero_le

theorem coat_cost (hs : s.Ok) :
    PlusBall d.c d.k s d.coat (p.a 900) := by
  have hh := h.lens_cost hs
  have hk : d.k + 1 ≤ 400 := Nat.succ_le_succ d.bound |>.trans (by decide)
  have hp := (PlusBall.taper d.ok hs hk).smul hh d.ok hs hk
  refine (hp.weaken (by spend [])).congr fun t x => ?_
  simp only [coat, Pi.smul_apply']
  rcases d.lens t x with hx|hx
  · rw [hx, one_smul]
  · rw [d.taper_here _ _ hx]
    simp

variable [KernelLaw p]

theorem vel_cost (e : Edge p s s') (hm : Ball d.c d.k s m b)
    (here : d.c.wall.Here m) :
    Ball d.c d.k s' (d.c.wall.lens • d.vel m) (p.a 900 * b) := by
  have hh := (h.lens_cost e.src).ball.transp
  have hp : Ball d.c d.k s (fun t => placed (d.f.Y₀ t) (m t))
      (p.a 880.15 * (p.a 890 * b)) := by
    refine (hh.clm hm d.ok e.src d.k400).congr fun t x => ?_
    simp only [placed, Pi.smul_apply']
    rcases d.lens t x with hx|hx
    · rw [hx, one_smul]
      rfl
    · rw [here _ _ hx, map_zero, map_zero]
  exact ((d.response e d.bound).projected d.nominal hp
    (here.placed _)).weaken (by spend [hm.nonneg])

theorem travel_cost (e : Edge p s s') (hm : Ball d.c d.k s m b)
    (here : d.c.wall.Here m) :
    Ball d.c d.k s' (d.travel m) (p.a 901 * b) :=
  have hc := h.coat_cost e.dst
  have hz := hc.ball.clm (h.vel_cost e hm here) d.ok e.dst d.k400
  (hz.weaken (by spend [hm.nonneg])).congr d.travel_lensed

theorem travel_plus (e : Edge p s s') (gm : Good m)
    (here : d.c.wall.Here m)
    (hm : Ball d.c d.n s (fun t => curl (m t)) b) :
    PlusBall d.c d.n s' (d.travel m) (p.a 901 * b) := by
  have hc := (h.coat_cost e.dst).order (Nat.le_succ d.n)
  have hz := (d.response e ((Nat.le_succ _).trans d.bound)).velocity d.nominal hm here.curl
  refine ((hc.clm hz d.ok e.dst d.k400).weaken (by spend [hm.nonneg])).congr fun t x => ?_
  rw [travel_lensed, Pi.smul_apply', vel, d.moves.project_placed t (gm.diff _)]
  rfl

end Fed

/-! ### Divergence -/

variable [KernelTheory]

omit [p.Ready] in
private theorem travel_div (gm : Good m) (here : d.c.wall.Here m)
    (t x) (dc : Differentiable ℝ (d.coat t)) :
    coordDivergence (d.travel m t) x =
      mtrace ((fderiv ℝ (d.coat t) x).flip ((d.c.wall.lens • d.vel m) t x)) := by
  have sm := (d.moves.good_placed gm).smooth t
  have compact := (here.placed d.f.Y₀).compact t
  have dv : Differentiable ℝ (d.vel m t) :=
    (d.moves.smooth_project t sm compact).differentiable (by simp)
  have hv : mtrace (fderiv ℝ (d.vel m t ∘ invFun (d.f.Y₀ t)) (d.f.Y₀ t x)) = 0 :=
    congrFun (d.moves.div_project t sm compact) _
  rw [fderiv_comp _ (dv _) (d.moves.good_inv.diff t _),
      d.moves.fderiv_inv_apply, d.moves.inv_apply] at hv
  have hz : mtraceCLM ℝ ((d.coat t x).comp (fderiv ℝ (d.vel m t) x)) = 0 := by
    rw [coat, Pi.smul_apply', Pi.smul_apply', ContinuousLinearMap.smul_comp,
        map_smul, mtraceCLM_apply, mtrace_comp, iv]
    exact (congrArg (_ • ·) hv).trans (smul_zero _)
  change mtraceCLM ℝ (fderiv ℝ (fun x => d.coat t x (d.vel m t x)) x) = _
  rw [fderiv_clm_apply (dc _) (dv _), map_add, hz, zero_add, mtraceCLM_apply]
  rcases d.lens t x with hx|hx
  · rw [Pi.smul_apply', Pi.smul_apply', hx, one_smul]
  · have : fderiv ℝ (d.coat t) x = 0 := d.coat_kept.fderiv t x hx
    rw [this]
    rfl

theorem Fed.travel_div_cost [KernelLaw p] {d : Desk p}
    (h : d.Fed) (e : Edge p s s') (hm : Ball d.c d.k s m b)
    (here : d.c.wall.Here m) :
    Ball d.c d.k s' (fun t => coordDivergence (d.travel m t)) (p.a 901 * b) := by
  have hc := h.coat_cost e.dst
  let φ : (R3 →L[ℝ] Mat 3 3) ≃ₗᵢ[ℝ] (R3 →L[ℝ] Mat 3 3) :=
    ContinuousLinearMap.flipₗᵢ ℝ R3 R3 R3
  have hf := hc.grad.map_one _ φ.toLinearIsometry.norm_toContinuousLinearMap_le
  have hp := hf.clm (h.vel_cost e hm here) d.ok e.dst d.k400
  exact (hp.mtrace.weaken (by spend [hm.nonneg])).congr fun t x =>
    d.travel_div (hm.good d.ok) here t x (hc.diff d.ok _)

end Desk

/-!
## Ferrying the momentum return into the ball

Here we solve the momentum equation in wall labels, up to a small
residual (Paper III, RB). Its active part lives just over the cabins.
For the incoming displacement we first convert its components according
to the wall-to-flat label map; then we atomize and apply packet return.
An atom of moderate degree fits within the degree and QC limits of
that return; it can reenter with one unit extra degree before
probe truncation.
-/

namespace Desk

variable (d : Desk p)

/-! ### Crossing the chart -/

def L : R3 → Mat 3 3 := fderiv ℝ d.c.h

/-- Apply `L` to displacement. -/
def board (z : WallField) : WallField := fun t x => d.L x (z t x)

/-- Take a momentum from flat to wall. -/
def ferry (K : Field) : WallField :=
  fun t x => transp (d.L x) (d.c.push (slice (K t) 0) x)

def θ := d.c.push (slice d.f.η 0)

/-- Momentum in wall components induced by (already boarded)
displacement. -/
def load (z : WallField) : WallField :=
  fun t x => transp (d.L x) (cross (z t x) (d.θ x))

/-- Momentum induced by displacement in a flat calculation. -/
def flat (Z : Field) : Field := fun t z => cross (Z t z) (d.f.η z)

theorem active_zero : cabins d.c 0 ⊆ d.c.C 1000 :=
  d.ok.cabins_inside (by norm_num) (by norm_num)

theorem active_slot {s : Slot} (hs : s.Ok) : cabins d.c 0 ⊆ s.core d.c :=
  (d.ok.cabins_inside (by norm_num) le_rfl).trans (hs.subset_core d.ok.toFlatOk)

theorem launch_out {x} (hx : x ∉ d.c.e '' cabins d.c 0) : d.f.launch x = 0 :=
  not_not.mp fun he => hx (d.h.woven.support he)

theorem θ_out {x} (hx : x ∉ d.c.e '' cabins d.c 0) : d.θ x = 0 :=
  d.ok.push_vanish (d.hr.eta_lives.support _) hx

theorem load_board (z) : d.load (d.board z) = d.twist z := by
  funext t x
  rw [load, board, transp_cross_left, twist]
  by_cases hx : x ∈ d.c.e '' cabins d.c 0
  · obtain ⟨y, hy, rfl⟩ := hx
    have hc := d.active_zero hy
    rw [d.h.woven.launch_eq hc, θ, d.ok.push_e _ hc]
    rfl
  · rw [d.launch_out hx, d.θ_out hx, map_zero]

theorem load_add (x y) : d.load (x + y) = d.load x + d.load y := by
  funext t z
  simp [load, cross_add_left]

theorem ferry_flat (Z) :
    d.ferry (d.flat Z) = d.load (fun t => d.c.push (slice (Z t) 0)) := by
  funext t x
  have e := d.ok.push_bilin (crossCLM ℝ).flip (slice (Z t) 0)
    ((d.hr.eta_lives.support 0).trans d.active_zero)
  exact congrArg (transp (d.L x)) (congrFun e x)

theorem ferry_add (K K') : d.ferry (K + K') = d.ferry K + d.ferry K' := by
  funext t x
  simp [ferry, Camera.push, slice, smul_add]

theorem ferry_prim {K} (h : Good K) : d.ferry (prim d.a d.f.b K) =
    prim d.a d.f.b (d.ferry K) := by
  funext t x
  let M := (transp (d.L x)).comp (d.c.edge x • (1 : Mat 3 3))
  exact (h.prim_map M d.a d.f.b t (d.c.h x, 0)).symm

/-! ### The feedback commutes on active zones -/

theorem iv_flat (t) {x} (hx : x ∈ d.c.C 1000) :
    (d.f.F t (x, 0)).inverse = d.L (d.c.e x) * d.iv t (d.c.e x) := by
  rw [iv, ← d.h.woven.panel.frame_change d.h.woven.chart t hx, L, ← mul_assoc,
    d.h.woven.chart.dh_de hx, one_mul]

variable {d} {K Z : Field}

theorem Tight.live₀ (h : d.Tight K) (t) :
    support (slice (K t) 0) ⊆ d.c.C 1000 :=
  ((h.core t).support _).trans (d.ok.C.mono (by norm_num))

theorem Tight.ferry_out (h : d.Tight K) (t) {x} (hx : x ∉ d.c.e '' d.c.C 1000) :
    d.ferry K t x = 0 := by
  rw [ferry, d.ok.push_vanish (h.live₀ t) hx, map_zero]

theorem Tight.ferry_here (h : d.Tight K) : d.c.wall.Here (d.ferry K) := by
  intro t x hx
  apply h.ferry_out
  rintro ⟨y, hy, rfl⟩
  exact hx.not_ge (d.ok.inside_of_le hy (by norm_num))

theorem Tight.placed_eq (h : d.Tight K) (t) :
    placed (d.f.Y₀ t) (d.ferry K t) =
      d.c.push (fun x => transp (d.f.F t (x, 0)).inverse (K t (x, 0))) := by
  funext x
  by_cases hx : x ∈ d.c.e '' d.c.C 1000
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [d.ok.push_e _ hy, d.iv_flat _ hy, transp_mul, placed, ferry, d.ok.push_e _ hy]
    rfl
  · rw [placed, h.ferry_out _ hx, map_zero]
    refine (d.ok.push_vanish ?_ hx).symm
    intro y hy
    apply h.live₀ t
    intro he
    change K t (y, 0) = 0 at he
    exact hy (by simp [he])

theorem Tight.velocity_wall (h : d.Tight K) (t x) :
    d.vel (d.ferry K) t (d.c.e x) = velocity d.c d.f.toStaffView K t (x, 0) := by
  rw [vel, h.placed_eq]
  rfl

/-- The active kick in wall components is exactly the induced
momentum of the displacement slope. -/
theorem Tight.ferry_kick (h : d.Tight K) :
    d.ferry (Cargo.kick d.c d.f.toStaffView K) = d.twist (d.travel (d.ferry K)) := by
  funext t x
  by_cases hx : x ∈ d.c.e '' cabins d.c 0
  · obtain ⟨y, hy, rfl⟩ := hx
    have hc := d.active_zero hy
    rw [ferry, d.ok.push_e _ hc, slice, Cargo.kick, d.iv_flat _ hc, mul_apply_eq_comp,
        transp_cross_left, twist, d.h.woven.launch_eq hc, travel_apply, coat, Pi.smul_apply',
        Pi.smul_apply', Wall.taper_one d.ok.wall_pos _ (d.ok.inside_of_le hc (by norm_num)),
        one_smul, h.velocity_wall]
    rfl
  · rw [twist, d.launch_out hx, cross_zero_right, ferry, d.ok.push_vanish _ hx, map_zero]
    intro y hy
    by_contra he
    exact hy (by rw [slice, Cargo.kick, d.hr.eta_lives y he, cross_zero_right])

/-! ### Estimates and residual -/

variable {s s' : Slot} {b : ℝ} {g m : WallField}

def error (d : Desk p) (g m : WallField) :=
  m - (d.load g + prim d.a d.f.b (d.twist (d.travel m)))

theorem good_twist (d : Desk p) (hm : Good m) : Good (d.twist m) :=
  hm.cross (.of_contDiff d.h.woven.launch)

variable [p.Ready]

theorem L_cost (d : Desk p) (hs : s.Ok) :
    Ball d.c d.k s (fun _ => d.L) (p.a 880.8) :=
  d.h.jac.ball d.ok hs d.k400

theorem board_cost (d : Desk p) (hs : s.Ok) (hg : Ball d.c d.k s g b) :
    Ball d.c d.k s (d.board g) (p.a 881 * b) :=
  ((d.L_cost hs).clm hg d.ok hs d.k400).weaken (by spend [hg.nonneg])

theorem L_strong (d : Desk p) :
    Strong p d.k (fun _ x => transp (d.L x)) (p.a 881) :=
  ((d.L_cost Slot.ok_zero).transp.strong d.ok Slot.ok_zero d.k400).weaken (by spend [])

theorem load_strong (d : Desk p) (hg : Strong p d.k g b) :
    Strong p d.k (d.load g) (p.a 886 * b) := by
  have := toe_le p
  have hh := d.η_pack.bank d.ok d.k400 d.law (by omega) 0
  exact (d.L_strong.clm (hg.bilin (crossCLM ℝ) hh)).weaken
    (by spend [hg.nonneg, norm_nonneg (crossCLM ℝ), norm_crossCLM_le (𝕜 := ℝ)])

theorem ferry_reentry {a N} (hs : s.Ok) (ht : s.tier = d.tier)
    (ha : 0 ≤ a) (hN : N ≤ 1000 * p.M)
    (hk : d.Pack N K (s.discount a * b) (p.infl a * b)) (hl : d.Tight K) :
    Ball d.c d.k s (d.ferry K) (p.a 881 * b) := by
  have hw : d.c.A d.l ⊆ s.wide d.c :=
    (d.ok.A.mono (d.hl.2.trans (by norm_num))).trans
      (d.ok.AW.trans (d.ok.W.mono (add_nonneg (by norm_num) hs.1)))
  have hp : Packet d.c d.k (d.c.w s.tier) N K (s.discount a * b) (p.infl a * b) := by
    rw [ht]
    exact hk
  have hb := hp.enter_push d.ok hs d.k400 hN ha (fun t => (hl.zoned t).mono hw)
  exact ((d.L_cost hs).transp.clm hb d.ok hs d.k400).weaken (by spend [hp.cash])

variable [KernelTheory] [KernelLaw p]

theorem Reply.ferry_error {X : Field} {N q ε}
    (h : d.Reply (d.flat X) K Z N b q ε)
    (good : Good (d.travel (d.ferry K))) :
    Strong p d.k (d.error (fun t => d.c.push (slice (X t) 0)) (d.ferry K))
      (p.a 888 * ε) := by
  have hε := nn (h.fits 0 0)
  have he := congrArg d.ferry h.dynamic
  have gk := d.good_kick h.velocity.good
  have gf : Good (d.ferry (d.kick Z)) :=
    d.L_strong.good.clm ((gk.slice 0).push d.ok.toChartOk)
  rw [d.ferry_add, d.ferry_flat, d.ferry_prim gk] at he
  rw [error]
  nth_rw 1 [he]
  rw [add_sub_add_left_eq_sub, ← gf.prim_sub (d.good_twist good)]
  have hh : Strong p d.k (d.ferry (d.kick Z) - d.twist (d.travel (d.ferry K))) (p.a 887.1 * ε) := by
    refine ⟨gf.sub (d.good_twist good), fun t => ?_⟩
    have hp := (h.kick_error t 0).push d.ok.toChartOk d.k400 (mapsTo_univ _ univ)
    refine via ((d.L_strong.sharp t).clm_apply hp) (by spend [hε]) ?_
    rw [← h.tight.ferry_kick]
    intro x
    simp [ferry, Camera.push, smul_sub]
  exact (hh.prim d.ha.2).weaken (by spend [hε, sub_nonneg.mpr d.ha.2, d.short])

/-! ### Solving the wall momentum equation -/

def Crossing (d : Desk p) (s s' : Slot) (g : WallField) (b : ℝ) : Prop :=
  ∃ m, Ball d.c d.k s m (p.a 906 * b) ∧ d.c.wall.Here m ∧
    Ball d.c d.k s' (d.error g m) (b / p.V ^ 30)

theorem Crossing.add (h : d.Fed) (e : Edge p s s') {g' b'}
    (hg : d.Crossing s s' g b) (hg' : d.Crossing s s' g' b') :
    d.Crossing s s' (g + g') (b + b') := by
  obtain ⟨m, hm, here, he⟩ := hg
  obtain ⟨n, hn, here', he'⟩ := hg'
  refine ⟨m + n, by rw [mul_add]; exact hm.add hn, here.add here', ?_⟩
  have gm := d.good_twist ((h.travel_cost e hm here).good d.ok)
  have gn := d.good_twist ((h.travel_cost e hn here').good d.ok)
  have eq : d.error (g + g') (m + n) = d.error g m + d.error g' n := by
    rw [error, d.load_add, d.travel_add (hm.good d.ok) (hn.good d.ok) here here',
        d.twist_add, gm.prim_add gn, add_add_add_comm (d.load g), add_sub_add_comm]
    rfl
  rw [eq, add_div]
  exact he.add he'

omit [KernelTheory] [KernelLaw p] in
theorem Crossing.discard (e : Edge p s s') (hb : 0 ≤ b)
    (hg : Strong p d.k (d.load g) (p.a 886 * (s.eps p * b))) :
    d.Crossing s s' g b := by
  refine ⟨0, Ball.zero' (by spend [hb]), Wall.Kept.zero, ?_⟩
  rw [error, d.travel_zero, d.twist_zero, prim_zero, add_zero, zero_sub]
  exact .bad (hg.neg.weaken (by spend [hb, Slot.eps_jump e.gap]))

theorem Crossing.core (h : d.Fed) (e : Edge p s s') (ht : s.tier = d.tier)
    {a X} (ha : 0 ≤ a) (ha' : a ≤ p.S ^ 3)
    (hp : d.Pack p.M X (s.discount a * b) (p.infl a * b))
    (hz : ∀ t, Zoned (X t) (s.wide d.c)) :
    d.Crossing s s' (fun t => d.c.push (slice (X t) 0)) b := by
  have hb := hp.cash
  have hd := s.discount_le_one ha
  have htiny := toe_le p
  have hw : s.wide d.c ⊆ d.c.W 1000 :=
    d.ok.W.mono ((add_le_add le_rfl e.src.2).trans (by norm_num))
  have ratio : p.a 885.1 * (p.infl a * b) ≤ p.x 18 * (p.a 885.1 * (s.discount a * b)) := by
    spend [hb, s.discount_low ha', p.infl_upper ha']
  have request : d.Request (d.flat X) (p.M + toe p)
      (p.a 885.1 * (s.discount a * b)) (p.a 885.1 * (p.infl a * b)) :=
    { size := by omega
      term := hp.momentum (by omega)
      tight := momentum_tight (fun t => (hz t).mono hw)
      floor := by spend [hb, hd, p.one_le_infl ha]
      ceiling := by spend [hb, ratio] }
  obtain ⟨K, Z, j⟩ := d.returns request (.inr ⟨h.level, by omega, ratio, h.coerces⟩)
  have hm : Ball d.c d.k s (d.ferry K) (p.a 906 * b) := by
    have mk : d.Pack (p.M + toe p + p.M) K (s.discount (a + 1) * (p.a 905.1 * b))
        (p.infl (a + 1) * (p.a 905.1 * b)) :=
      j.momentum.relax (by spend [hb, s.discount_step a]) (by rw [p.infl_step]; spend [hb])
    exact (ferry_reentry e.src ht (by positivity) (by omega) mk j.tight).weaken (by spend [hb])
  refine ⟨d.ferry K, hm, j.tight.ferry_here, ?_⟩
  have good := (h.travel_cost e hm j.tight.ferry_here).good d.ok
  exact .bad ((j.ferry_error good).weaken (by spend [hb, hd, e.dst.le_eps p]))

theorem crossing (h : d.Fed) (e : Edge p s s') (ht : s.tier = d.tier)
    (hg : Ball d.c d.k s g b) : d.Crossing s s' g b := by
  induction hg using Ball.casesSmall (E := R3) d.ok e.src d.k400 with
  | bad hg =>
    exact .discard e hg.cash (d.load_strong hg)
  | @ext g b hg hzero =>
    have h0 : d.load g = 0 := by
      funext t x
      rw [load]
      by_cases hx : x ∈ d.c.e '' cabins d.c 0
      · obtain ⟨y, hy, rfl⟩ := hx
        rw [(hzero y (d.active_slot e.src hy)).self_of_nhds t, cross_zero_left, map_zero]
        rfl
      · rw [d.θ_out hx, cross_zero_right, map_zero]
        rfl
    refine .discard e hg.nonneg ?_
    rw [h0]
    exact Strong.zero.weaken (by spend [hg.nonneg])
  | core a ha ha' hp _ hz =>
    rw [ht] at hp
    exact .core h e ht ha ha' hp hz
  | add _ _ ih jh =>
    exact .add h e ih jh

end Desk

/-!
## The position parametrix

Conclusion of the Euler return argument (Paper III, RB).
We take an approximate momentum solve and commute to a position
solve with residual on its slope.

Also upgrade it to an unscaled derivative budget. First get the
divergence cheaply from the position equation; then the curl
of induced momentum (launch is active-horizontal); then all
first derivatives, thanks to smoothing in the latter formulation of
the slope.
-/

namespace Desk

variable {d : Desk p} {s u v t : Slot} {b : ℝ} {g z r : WallField}

private theorem div_position {g w : WallField} (hg : Good g) (hw : Good w) (a b t x) :
    coordDivergence ((g + prim a b w) t) x =
      coordDivergence (g t) x + prim a b (fun t => coordDivergence (w t)) t x := by
  refine (coordDivergence_op.add (hg.diff t x) ((hw.prim a b).diff t x)).trans ?_
  congr 1
  change mtraceCLM ℝ (fderiv ℝ _ x) = _
  rw [hw.fderiv_prim]
  exact (hw.fderiv.prim_map (mtraceCLM ℝ) ..).symm

variable [p.Ready]

theorem Fed.curl_twist (h : d.Fed) (e : Edge p u v)
    (hz : Ball d.c d.k u z b) (hd : Ball d.c d.n u (fun t => coordDivergence (z t)) b) :
    Ball d.c d.n v (fun t => curl (d.twist z t)) (p.a 900 * b) := by
  have hk := (Nat.le_succ _).trans d.hk.2
  have l := (h.texture.launch.order (hk.trans (by decide))).slot d.ok e.dst.zero_le
  have ls := d.h.woven.support.trans (image_mono (d.active_slot e.src))
  have h₁ := hz.advect l.ball d.ok d.h.jac e.src e.dst d.k400 e.le.1 e.gap
    (fun _ => ls) (fun _ => d.h.horizontal)
  have h₂ := l.grad.clm ((hz.order (Nat.le_succ _)).slot d.ok e.le) d.ok e.dst d.n400
  have h₃ := (hd.slot d.ok e.le).smul l.ball d.ok e.dst d.n400
  refine (((h₁.sub h₂).sub h₃).weaken (by spend [hz.nonneg])).congr ?_
  intro t x
  have hl := d.h.woven.launch.differentiable (by simp)
  change curl (fun y => cross (z t y) (d.f.launch y)) x = _
  rw [curl_cross (hz.diff d.ok _ _) (hl _), d.h.woven.closed, Pi.zero_apply, zero_smul, add_zero,
      advect_eq_jacobian, advect_eq_jacobian, jacobian_eq_fderiv, jacobian_eq_fderiv]
  rfl

end Desk

/-- Request both versions of the solve at once. The residual
has Plus bound regardless of Plus bound on the free term. -/
def Output (c : Camera p) (f : Staff) (n : ℕ) (a : ℝ) (s t : Slot)
    (g : WallField) (b : ℝ) : Prop :=
  ∃ z r,
    Ball c (n + 1) t z (p.a 910 * b) ∧
    (PlusBall c n s g b → PlusBall c n t z (p.a 910 * b)) ∧
    PlusBall c n t r (b / p.V ^ 5) ∧
    c.wall.Here z ∧ c.wall.Here r ∧
    z = g + prim a f.b (f.thrust c z + r)

variable [p.Ready] [KernelTheory] [KernelLaw p]

namespace Desk

theorem Fed.output {d : Desk p} {s u v t : Slot} {g : WallField} {b}
    (h : d.Fed) (i : Edge p s u) (j : Edge p u v) (k : Edge p v t)
    (ht : s.tier = d.tier)
    (hg : Ball d.c d.k s g b) (sg : d.c.wall.Here g) :
    Output d.c d.f d.n d.a s t g b := by
  obtain ⟨m, hm, sm, herr⟩ :=
    crossing h i ht (d.board_cost i.src hg)

  let z := g + prim d.a d.f.b (d.travel m)
  let err := m - d.twist z
  let r := d.travel err
  have sz : d.c.wall.Here z := sg.add ((d.travel_here _).prim _ _)
  have sw : d.c.wall.Here (d.twist z) := sz.cross d.f.η₀
  have se : d.c.wall.Here err := sm.sub sw
  have hu := j.le.trans k.le
  have hs := i.le.trans hu
  have hb := hg.nonneg
  have hshort : 0 ≤ d.f.b - d.a ∧ d.f.b - d.a ≤ 2 := ⟨sub_nonneg.mpr d.ha.2, d.short⟩

  have travel := h.travel_cost i hm sm
  have gt := travel.good d.ok
  have hz : Ball d.c d.k u z (p.a 907 * b) :=
    ((hg.slot d.ok i.le).add (travel.prim d.ok d.ha.2)).weaken (by spend [hb, hshort])
  have gw := d.good_twist (hz.good d.ok)
  have he : Ball d.c d.k u err ((p.a 881 * b) / p.V ^ 30) := by
    rw [error, d.load_board] at herr
    unfold err z
    rw [d.twist_add, d.twist_prim gt]
    exact herr
  have hr : PlusBall d.c d.n t r (b / p.V ^ 5) :=
    have raw := h.travel_cost j he se
    ((raw.plus d.ok d.h.jac j.dst d.n400).slot d.ok k.le).weaken (by spend [hb])
  have eq : z = g + prim d.a d.f.b (d.f.thrust d.c z + r) := by
    change z = g + prim _ _ (d.travel (d.twist z) + d.travel err)
    have : d.twist z + err = m := add_sub_cancel ..
    rw [← d.travel_add gw (he.good d.ok) sw se, this]

  refine ⟨z, r, (hz.slot d.ok hu).weaken (by spend [hb]), ?_, hr, sz, d.travel_here _, eq⟩
  intro hg'
  -- Plus upgrade. First the divergence, then curl of induced momentum.
  have hd : Ball d.c d.n u (fun t => coordDivergence (z t)) (p.a 907 * b) := by
    have cheap := (h.travel_div_cost i hm sm).order (Nat.le_succ d.n)
    have raw := (hg'.divg.slot d.ok i.le).add (cheap.prim d.ok d.ha.2)
    exact (raw.weaken (by spend [hb, hshort])).congr (div_position (hg.good d.ok) gt _ _)
  have curl := h.curl_twist j hz hd
  have slope := (h.travel_plus k gw sw curl).add hr d.ok
  have full := (hg'.slot d.ok hs).add (slope.prim d.ok d.ha.2) d.ok
  rw [eq]
  exact full.weaken (by spend [hb, hshort])

end Desk

theorem law (p : CostBounds) [p.Ready] [KernelLaw p] : ReturnLaw p where
  regenerates := regenerates Desk.returns
  posits {c f} h hc hw := by
    obtain ⟨r, hr⟩ := h.axes
    have both {n a s t} (hk : n + 1 ∈ Icc 2 350) (ha : a ∈ f.period)
        (hs : Slot.Ok s) (ht : Slot.Ok t) (hle : s ≤ t)
        (step : s.loss + p.S ^ (-1.128 : ℝ) ≤ t.loss) {g b}
        (hg : Ball c (n + 1) s g b) (sg : c.wall.Here g) :
        Output c f n a s t g b := by
      let d : Desk p :=
        { c, f, h, r, hr, n, hk, a, ha
          tier := s.tier
          l := 100
          hl := ⟨le_rfl, by norm_num⟩ }
      have fed : d.Fed := ⟨hw, rfl, hc⟩
      obtain ⟨_, _, i, j, k⟩ := three hs ht hle step
      exact fed.output i j k rfl hg sg
    constructor
    · rintro (_|n) a s t hk ha hs ht hle step g b hg sg
      · exact (by have := hk.1; omega)
      obtain ⟨z, w, hz, _, hw, hend⟩ := both hk ha hs ht hle step hg sg
      exact ⟨z, w, hz, hw.scaled, hend⟩
    · intro n a s t hk ha hs ht hle step g b hg sg
      have hk' : n + 1 ∈ Icc 2 350 :=
        ⟨hk.1.trans (Nat.le_succ _), Nat.succ_le_succ hk.2⟩
      obtain ⟨z, w, _, hz, hend⟩ := both hk' ha hs ht hle step hg.scaled sg
      exact ⟨z, w, hz hg, hend⟩

end PressureFeedback.ChamberPackets.RB

namespace PressureFeedback.ChamberPackets

theorem returnLawTheory [KernelLawTheory] [KernelTheory] : ReturnLawTheory where
  provided := (provided_ready.and KernelLawTheory.provided).mono (by
    rintro p ⟨_, _⟩
    exact RB.law p)

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
