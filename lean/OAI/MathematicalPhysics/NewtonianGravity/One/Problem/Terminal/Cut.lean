module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Design
import OAI.MathematicalPhysics.NewtonianGravity.Three.RayCut.Ray
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Units
import OAI.MathematicalPhysics.NewtonianGravity.One.TrainNC
import OAI.MathematicalPhysics.NewtonianGravity.CoreNC
import OAI.MathematicalPhysics.NewtonianGravity.EpochProof
import OAI.MathematicalPhysics.NewtonianGravity.Triple.Scale.TripleScale
import OAI.MathematicalPhysics.NewtonianGravity.StickIdx.Stick
import OAI.MathematicalPhysics.NewtonianGravity.One.Train
import OAI.MathematicalPhysics.NewtonianGravity.Two.Escape
import OAI.MathematicalPhysics.NewtonianGravity.Triple.BasicProps
import OAI.MathematicalPhysics.NewtonianGravity.Pass
import OAI.MathematicalPhysics.NewtonianGravity.Triple.Split.TripleBridge
import OAI.MathematicalPhysics.NewtonianGravity.Geographic.Full
import OAI.MathematicalPhysics.NewtonianGravity.Spinor.SpinorFrame
import OAI.MathematicalPhysics.NewtonianGravity.One.Reset
import OAI.MathematicalPhysics.NewtonianGravity.Three.CoreBasic
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Terminal cut analysis

* From cut coordinates to K launches
* Terminal signal and image
* Soundness of a dispatch
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Terminal

open Set Filter Triple NC
open Three (CrossingAPI)
open scoped RealInnerProductSpace Topology
open scoped FastNormed FastBox FastBoxCLM FastCoord

variable {P : Problem}

namespace Row

variable {r : Row P} {x : Cut P.D}

public lemma abs_sign (r : Row P) : |r.sign| = 1 := by
  unfold sign
  cases r.flip
  · exact abs_one
  · exact (abs_neg _).trans abs_one

lemma Cert.side (h : r.Cert) : r.C.side = r.s := by
  refine h.valid.side.trans ?_
  have h : (!r.a.recv) = (r.s == .future) := h.out
  revert h
  cases r.s <;> cases r.a.recv <;> decide

lemma Cert.split' (h : r.Cert) : r.C.cut.split = Train.split r.site := h.split

lemma epochOK (hx : x ∈ r.dom) :
    Three.EpochOK r.I r.C.cut (r.args x) :=
  Three.RayCut.epochOK hx

lemma u_pos (hx : x ∈ r.dom) : (r.u x).Pos :=
  hx.1.units_pos

lemma loc_args : (r.args x).loc r.I = r.loc x :=
  Three.RayCut.loc_args

lemma source (hx : x ∈ r.dom) : r.loc x ∈ r.C.source :=
  Three.RayCut.source hx

lemma orth (hx : x ∈ r.dom) : IsOrth (r.frame x) := by
  intro v
  rw [frame, smul_apply, norm_smul, Real.norm_eq_abs, abs_sign, one_mul]
  exact (Spinor.isRot_frame P.D.hd (epochOK hx).good.spin).isOrth v

/-! ### Regularity -/

public lemma nc_start (hx : x ∈ r.dom) : NCAt r.start x := by
  have h := epochOK hx
  have a : NCAt r.args x := Three.RayCut.ncAt_args hx
  have l : NCAt r.loc x := Three.RayCut.ncAt_loc hx
  have hv := h.cut_true
  rw [loc_args] at hv
  have p : NCAt r.pt x :=
    (((a.andThen h.nc_H).pair l).andThen (Two.EpochCut.ncAt_vars _)).andThen
      (Two.EpochCut.Good.ncDecode P.D.hd hv)
  have b := a.snd.fst
  have y := b.fst
  have u : NCAt r.u x := (a.fst.pair y).andThen h.good.ncAt_units
  have s : NCAt (fun _ => r.sign) x := by
    unfold sign
    cases r.flip
    · exact .one
    · exact .neg .one
  have f : NCAt r.frame x := s.smul
    (NCAt.Spinor_frame P.D.hd b.snd h.good.spin)
  have w := (f.andThen (ncAt_mapPt _)).clm_apply p
  have z := (u.andThen (Scale.ncAt_pt (u_pos hx) P.D.d)).clm_apply w
  have e := z.pair (s.smul y)
  exact e

public lemma analytic_start (hx : x ∈ r.dom) : AnalyticAt ℝ r.start x :=
  (nc_start hx).analyticAt

lemma ray {d : ℕ} {b : Bin d} (hb : b.1 ≠ 0) :
    AnalyticAt ℝ Bin.ray b :=
  (Bin.ncAt_ray NCAt.id hb).analyticAt

lemma heat {d : ℕ} (k : ℝ) {b : Bin d} (hb : b.1 ≠ 0) :
    AnalyticAt ℝ (Bin.H k) b := by
  have h := (Bin.ncAt_H (NCAt.id (x := (k, b))).fst NCAt.id.snd hb).analyticAt
  have p : AnalyticAt ℝ (fun b => (k, b)) b := analyticAt_const.prod analyticAt_id
  have e := h.fun_comp_of_eq p rfl
  exact e

variable {J : Set (Cut P.D)} {p : Permit}

lemma Remote.c_pos (h : r.Remote J p) : 0 < p.C :=
  zero_lt_one.trans_le h.range.one_le

lemma Remote.isolated (h : r.Remote J p) (hx : r.Ready p x) :
    K.Isolated P.t P.m r.site r.s (r.start x).1 p.C :=
  h.range.isolated _ _ _ hx.cone hx.bound

public lemma Remote.analytic_message (h : r.Remote J p) (hx : r.Ready p x) :
    AnalyticAt ℝ r.message x := by
  have a := analytic_start hx.mem
  have c := inv_pos.mpr h.c_pos
  have iso := h.isolated hx
  have f := (iso.abound.analyticAt c).fun_comp_of_eq (analyticAt_const.prod (AnalyticAt.ngFst a)) rfl
  have hn := norm_pos_iff.mp (c.trans_le iso.radius.1)
  have b := AnalyticAt.ngSnd f
  have g := (ray hn).fun_comp_of_eq b rfl
  have i := (heat (P.t.k P.m) hn).fun_comp_of_eq b rfl
  have e := (AnalyticAt.ngSnd a).prod (((AnalyticAt.ngFst f).prod g).prod i.fun_neg)
  unfold message signal
  dsimp only
  exact e

public lemma Remote.near (h : r.Remote J p) (hx : r.Ready p x) :
    ∀ᶠ y in 𝓝 x, r.Ready p y := by
  have a := (analytic_start hx.mem).continuousAt.fst
  filter_upwards [
    (Three.RayCut.isOpen_dom _ _).mem_nhds hx.mem,
    a.eventually ((Far.open_cone _ _ _ _ (zero_le_one.trans h.pos)).mem_nhds hx.cone),
    a.fst.fst.norm.eventually (gt_mem_nhds hx.bound)] with y hy hc hb
  exact ⟨hy, hc, hb⟩

lemma apo (hx : x ∈ r.dom) :
    ⟪(r.start x).1.1.2, (r.start x).1.2.2⟫ = 0 := by
  have hv := (epochOK hx).cut_true
  rw [loc_args] at hv
  have hs : ⟪(r.pt x).1.2, (r.pt x).2.2⟫ = 0 :=
    (Two.EpochCut.Good.isApo hv).stop
  change ⟪(r.u x).pos • r.frame x (r.pt x).1.2,
    (r.u x).vel • r.frame x (r.pt x).2.2⟫ = 0
  rw [real_inner_smul_left, real_inner_smul_right, (orth hx).inner_map_map, hs, mul_zero, mul_zero]

/-! ### Physical compatibility -/

open Three.Slot

abbrev split (r : Row P) := Train.split r.site

structure Live (r : Row P) (x : Cut P.D) : Prop where
  mem : x ∈ r.dom
  phys : Phys x.1
  weights : x.1.w = r.setup.w

lemma Live.mass (h : r.Live x) : x.1.w.mass r.I = P.m := by
  rw [h.weights]
  exact P.setup_m _

lemma args_inputs : (r.args x).1 = x.1 := rfl
lemma emb_args : (Three.epochCrossing r.I r.C.cut).emb (r.args x) = r.state x := rfl

lemma Live.read (h : r.Live x) (hc : CrossingAPI) (hr : r.Cert) :
    r.I.read r.split P.m x.1.lam (r.sign • r.state x) = r.start x := by
  have he := hc.read (a := r.args x) h.phys h.mem.2.2
  rw [loc_args, args_inputs, emb_args] at he
  rw [map_smul, ← h.mass, split, ← hr.split', he]
  let Q := (r.args x).2.1.2.frame
  exact Prod.ext (map_smul (r.u x).pt r.sign (mapPt Q (r.pt x))).symm rfl

lemma Live.write (h : r.Live x) (hc : CrossingAPI) (hr : r.Cert) :
    r.I.write r.split P.m x.1.lam (r.start x) = r.sign • r.state x := by
  have he := (hc.epoch _ _).centered (a := r.args x) h.phys h.mem.2.2
  rw [args_inputs, emb_args] at he
  rw [← h.read hc hr]
  apply r.I.write_read_centered _ P.m_pos h.phys.1.ne'
  rw [map_smul, ← h.mass, he, smul_zero]

lemma read_move (r : Row P) (g : P.D.Symmetry) (z : P.D.State) (ε : ℝ) :
    r.I.read r.split P.m ε (g.state z) =
      K.moveInput g.action g.extR (r.I.read r.split P.m ε z) := by
  change r.I.read r.split P.m ε
    (g.action ^ 2 • (rotatePhase g.extR z).1,
      g.action⁻¹ • (rotatePhase g.extR z).2) = _
  rw [r.I.read_scale, r.I.read_rotate]
  rfl

lemma Live.move (h : r.Live x) (hc : CrossingAPI) (hr : r.Cert)
    (g : P.D.Symmetry) (hg : g.Diag) {y} (hy : r.Live y)
    (hl : y.1.lam = x.1.lam) (he : y = Three.RayCut.act g x) :
    r.start y = K.moveInput g.action g.extR (r.start x) := by
  subst y
  have s : r.state (Three.RayCut.act g x) = g.state (r.state x) :=
    Three.RayCut.state_act hc g hg h.phys h.mem hy.mem
  rw [← hy.read hc hr, hl, s, ← map_smul, read_move, h.read hc hr]

/-! ### Isolated launches -/

lemma pt_zero (hc : CrossingAPI) (hf : x.1.1 = 0) :
    r.pt x = r.C.cut.pt (-1 / 2, r.loc x) := by
  rw [pt, hc.epochH_zero]
  exact congrArg (fun ξ => ξ.2.2) hf

def μ (r : Row P) := r.setup.w.mu

lemma mass (hw : x.1.w = r.setup.w) : (r.loc x).1.mass = r.μ := by
  change x.1.w.mu = _
  rw [hw]
  rfl

lemma μ_pos (r : Row P) : r.μ.Pos := r.setup.pos.mu

lemma triple (hw : x.1.w = r.setup.w) :
    (r.u x).mass • r.μ = r.I.triple P.m := by
  have h : (r.u x).mass = r.I.M P.m :=
    (congrArg Three.Dim.Weights.M hw).trans (P.setup_M _)
  have m : r.μ = r.I.unitMass P.m := P.setup_mu _
  rw [h, m]
  exact r.I.M_smul_unitMass P.m_pos

lemma k_units (hx : x ∈ r.dom) (hw : x.1.w = r.setup.w) :
    P.t.k P.m = (r.u x).pos * (r.u x).vel ^ 2 * r.split.k r.μ := by
  rw [(u_pos hx).vel_sq, ← r.split.k_units _ (u_pos hx), triple hw]
  exact (P.t.k_dock ..).symm

lemma far (h : r.Cert) :
    ∃ H : ℝ, 1 < H ∧ ∀ x ∈ r.C.source,
      Two.EndRange r.split x.1.mass r.s H (P.farRule r.k H) (r.C.cut.pt (-1 / 2, x)) := by
  rw [split, ← h.split', ← h.side]
  exact h.far

end Row

public lemma hasPermits (hc : CrossingAPI) (hk : K.Spec) : HasPermits P := by
  intro r hr J hj hs
  obtain ⟨H, hH, hf⟩ := Row.far hr
  have e := Far.boost_spec P r.k (zero_lt_one.trans hH)
  obtain ⟨hR, h⟩ := Far.cutoff_spec P hk e.one_le
  have c : ContinuousOn (fun x => ‖(r.start x).1.1.1‖) J := fun _ hx =>
    (Row.analytic_start (hs hx)).continuousAt.fst.fst.fst.norm.continuousWithinAt
  obtain ⟨S, hS⟩ := hj.bddAbove_image c
  obtain ⟨C, hC⟩ := h (S+1)
  refine ⟨⟨_, _, _, _⟩, e.large, hR, hC, fun x hx hz hw hu =>
    ⟨hs hx, ?_, (hS (mem_image_of_mem _ hx)).trans_lt (lt_add_one _)⟩⟩
  have hy := hs hx
  have g := hf _ (Row.source hy)
  rw [Row.mass hw, ← Row.pt_zero hc hz] at g
  exact e.cone hH (zero_le_one.trans hR) hu g (Row.k_units hy hw) (Row.orth hy)

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Terminal

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Terminal

open Set Filter Triple Geographic
open scoped RealInnerProductSpace Topology
open scoped FastNormed FastBox FastBoxCLM FastCoord

/-! ### Compatibility of K with escape -/

section

variable {d : ℕ} {s : Split} {μ : M} {u : Scale}

lemma inner_two (a b : ℝ) (x y : V d) :
    ⟪a • x, b • y⟫ = (a*b) * ⟪x, y⟫ := by
  rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

lemma lift_apo (hu : u.Pos) {z : Pt d}
    (h : s.IsApo (u.mass • μ) (u.pt z)) :
    s.IsApo μ z := by
  let y := z.1.2
  let v := z.2.2
  refine ⟨(s.pt_mem_dom μ hu).mp h.dom, ?_, ?_⟩
  · have e : ⟪u.pos • y, u.vel • v⟫ = 0 := h.stop
    rw [inner_two] at e
    exact (mul_eq_zero.mp e).resolve_left (mul_pos hu.pos hu.vel).ne'
  · have e := h.strict
    rw [Scale.pt_apply] at e
    dsimp only [Prod.smul_snd] at e
    have r : u.pos * (u.vel / u.time) = u.vel * u.vel := by
      rw [div_eq_mul_inv, mul_comm u.vel, ← mul_assoc, ← hu.vel_mul_time,
        mul_assoc u.vel, mul_inv_cancel₀ hu.time.ne', mul_one]
    rw [inner_two, s.accel_units μ hu, Prod.smul_snd, inner_two, r, ← mul_add] at e
    exact neg_of_mul_neg_right e (mul_pos hu.vel hu.vel).le

variable {x : Pt d} {dir : Side} {w : ℝ} {r : Rays d}

/-- Passage to an apocenter. -/
def Reaches (s : Split) (m : M) (x : Pt d) (t : ℝ) (z : Pt d) :=
  s.Pass m t x z ∧ s.IsApo m z

lemma side_times (dir : Side) (a b : ℝ) :
    dir.time (a*b) = a * dir.time b := by
  cases dir <;> simp [Side.time]

/-- Follow a sequence in scaled units back through escape. -/
lemma lift_sequence (hu : u.Pos)
    (E : Two.Escape s μ (-1/2) (s.ord μ x) dir w r)
    {t : ℕ → ℝ} {p : ℕ → Pt d} (ht : Tendsto t atTop atTop)
    (h : ∀ n, Reaches s (u.mass • μ) (u.pt x) (dir.time (t n)) (u.pt (p n))) :
    Tendsto p atTop (Two.apoFilter s μ (-1/2) (s.ord μ x) dir) := by
  have ht' : Tendsto (fun n => u.time⁻¹ * t n) atTop atTop :=
    ht.const_mul_atTop (inv_pos.mpr hu.time)
  intro A hA
  refine (ht'.eventually (Two.eventually_apoFilter.mp hA)).mono fun n hA =>
    hA (p n) (lift_apo hu (h n).2) ((s.pass_ord_iff E.mass).mpr
      ⟨(s.pass_pt_iff E.mass hu).mp ?_, ((s.good_ord E.mass).mp E.good).2⟩)
  rw [side_times, mul_inv_cancel_left₀ hu.time.ne']
  exact (h n).1

lemma bin_ray {m : M} {z : Pt d} (h : s.IsApo m z) :
    Bin.ray (Triple.binary d z) = innerRay z :=
  Prod.ext rfl h.momentum.symm

lemma inner_scaled (hu : u.Pos) (z : Pt d) :
    innerRay (u.pt z) = scaleRay d u.action (innerRay z) :=
  hu.pos_mul_vel ▸ innerRay_scale hu.pos u.vel z

lemma limits (hu : u.Pos)
    (E : Two.Escape s μ (-1/2) (s.ord μ x) dir w r)
    {t : ℕ → ℝ} {q : ℕ → Pt d} (ht : Tendsto t atTop atTop)
    (h : ∀ n, Reaches s (u.mass • μ) (u.pt x) (dir.time (t n)) (q n)) :
    Tendsto (fun n => (q n).2.1) atTop (𝓝 (u.vel • dir.time w • r.1.1)) ∧
    Tendsto (fun n => Bin.ray (Triple.binary d (q n))) atTop
      (𝓝 (scaleRay d u.action r.2)) := by
  obtain ⟨p, rfl⟩ : ∃ p : ℕ → Pt d, q = fun n => u.pt (p n) :=
    ⟨fun n => u.inverse.pt (q n), funext fun n => (Scale.pt_inverse_pt hu _).symm⟩
  have t := lift_sequence hu E ht h
  refine ⟨(E.outer_vel.comp (t.mono_right Two.apoFilter_le_tail)).const_smul _, ?_⟩
  have l := ((scaleRay d u.action).continuous.tendsto _).comp (E.apo_ray.comp t)
  exact l.congr fun n => ((bin_ray (h n).2).trans (inner_scaled hu _)).symm

variable {ι κ : Type} {T : Train ι κ} {m : Mass ι} {i : Option κ}

lemma norm_vel_sq (dir : Side) (a b c : ℝ) {v : V d} (hv : ‖v‖ = 1) :
    ‖a • b • dir.time c • v‖^2 = a^2 * (b^2 * c^2) := by
  rw [norm_smul, norm_smul, norm_smul, hv, mul_one, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
  cases dir
  · rfl
  · rw [Side.time_past, neg_sq]

lemma balance {a b c v w : ℝ}
    (he : a + b / 2 * (c^2 * (v^2 * w^2)) = v^2 * (-1/2)) (hm : b * c^2 = 1) :
    -a = v^2 * (1 + w^2) / 2 := by
  rw [← mul_assoc (b / 2), div_mul_eq_mul_div, hm, ← eq_sub_iff_add_eq] at he
  rw [he]
  ring

lemma side_velocity (dir : Side) (a b c : ℝ) (v : V d) :
    a • b • dir.time c • v = (dir.time a * b * c) • v := by
  rw [smul_smul, smul_smul]
  cases dir
  · rfl
  · rw [Side.time_past, Side.time_past, mul_neg, neg_mul, neg_mul]

variable [Fintype ι]

lemma compatible (hu : u.Pos) (hm : m.Pos)
    (hm' : u.mass • μ = (T.dock i).triple m)
    (E : Two.Escape (Train.split i) μ (-1/2) ((Train.split i).ord μ x) dir w r)
    {C : ℝ} (hC : 0 < C) (hk : K.Isolated T m i dir (u.pt x) C)
    (ha : ⟪(u.pt x).1.2, (u.pt x).2.2⟫ = 0) :
    let (v, b) := K.far T m i dir (u.pt x)
    v = (dir.time (T.rel m i) * u.vel * w) • r.1.1 ∧
    b.ray = scaleRay d u.action r.2 ∧
    -b.H (T.k m) = Train.bindingOf u w := by
  dsimp only
  have a := hk.sequence ha
  dsimp only [K.ApoSequence] at a
  obtain ⟨t, q, ht, h, hv, hb⟩ := a
  have reaches (n : ℕ) : Reaches (Train.split i) (u.mass • μ)
      (u.pt x) (dir.time (t n)) (q n) := by
    rw [hm']
    obtain ⟨ht, hf, hd, hs, hq⟩ := h n
    have pos := hm'.symm ▸ hu.mass_smul E.mass
    refine ⟨((Train.split i).pass_write_iff pos).mp ?_, hd, hs, hq⟩
    rw [← hf]
    exact pos.pass_flow ht
  obtain ⟨v, b⟩ := limits hu E ht reaches
  have vel := tendsto_nhds_unique hv (v.const_smul _)
  have rad := norm_pos_iff.mp ((inv_pos.mpr hC).trans_le hk.radius.1)
  refine ⟨vel.trans (side_velocity ..),
    tendsto_nhds_unique ((Row.ray rad).continuousAt.tendsto.comp hb) b, ?_⟩
  have he := hk.energy ha
  dsimp only at he
  have H := ((Train.split i).good_ord E.mass).mp E.good
  rw [vel, norm_vel_sq _ _ _ _ E.rays.1.1, ← hm', Split.H_pt _ _ hu, H.2, ← hu.vel_sq] at he
  exact balance he (T.red_mul_rel_sq hm i)

end

/-! ### Ray convention and scale -/

lemma rotate_scale {d : ℕ} (R : V d →L[ℝ] V d) (a : ℝ) (x : Rays d) :
    rotate R (scaleRays d a x) = scaleRays d a (rotate R x) :=
  Prod.ext (Prod.ext rfl (map_smul R a x.1.2)) (Prod.ext rfl (map_smul R a x.2.2))

lemma rotate_smul {d : ℕ} (R : V d →L[ℝ] V d) (s : ℝ) (x : Rays d) :
    rotate (s • R) x = s • rotate R x := rfl

lemma frame_change {d : ℕ} (hd : d = 2 ∨ d = 3)
    (θ φ s : ℝ) (w : Spinor d) (sh : Center d)
    {j a i : ℝ} (ha : a ≠ 0) (hj : j = a * i) :
    rotate (s • (Spinor.yaw (-θ) (Spinor.yaw φ w)).frame)
      (reduced θ j (Center.scaleP d a sh)) =
    scaleRays d a (s • rotate w.frame (reduced φ i sh)) := by
  rw [hj, reduced_scaleP hd ha, rotate_scale, rotate_smul,
    Spinor.frame_yaw hd, rotate_mul, ← reduced_shift hd, neg_add_cancel,
    Spinor.frame_yaw hd, rotate_mul, ← reduced_azimuth hd]

lemma circ_rescale {p v : ℝ} (hv : 0 < v) (b k : ℝ) :
    Kepler.action (p * v^2 * k) (-(v^2 * (1+b^2) / 2)) =
      p * v * (k / Real.sqrt (1+b^2)) := by
  rw [Kepler.action, neg_mul_neg, mul_comm (2:ℝ), div_mul_cancel₀ _ (by norm_num),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hv.le]
  field_simp

/-! ### Reading escape from cut coordinates -/

namespace Row

variable {P : Problem} {r : Row P} {x : Cut P.D}

def speed (x : Cut P.D) := x.2.2.1.1
def shape (x : Cut P.D) := x.2.2.1.2
def action (r : Row P) (x : Cut P.D) := Two.endAction r.split r.μ (speed x)
def circ (r : Row P) (x : Cut P.D) := P.t.circOf P.m (r.u x) (speed x)

lemma action_pos : 0 < action r x := by
  have h := r.split.k_pos r.μ_pos
  unfold action Two.endAction
  positivity

lemma circ_eq (hx : x ∈ r.dom) (hw : x.1.w = r.setup.w) :
    circ r x = (r.u x).action * action r x := by
  have hu := u_pos hx
  rw [circ, Train.circOf, k_units hx hw, ← hu.pos_mul_vel]
  exact circ_rescale hu.vel _ _

lemma ratio (hx : x ∈ r.dom) (hw : x.1.w = r.setup.w)
    {w : Spinor P.D.d} {φ : ℝ} (hy : x.2.1.2 = Spinor.yaw φ w) :
    (r.loc x).1.1 = action r x * (w.I / circ r x) := by
  change x.2.1.2.I / (r.u x).action = _
  rw [hy, Spinor.I_yaw P.D.hd, circ_eq hx hw, ← div_div,
    mul_comm (r.action x), div_mul_cancel₀ _ action_pos.ne']

def yaw (r : Row P) (x : Cut P.D) := r.C.yaw (r.loc x)

def readout (r : Row P) (x : Cut P.D) :=
  reduced (yaw r x) (r.loc x).1.1 (Center.scaleP P.D.d (action r x) (shape x))

def axes (r : Row P) (x : Cut P.D) (w : Spinor P.D.d) (φ : ℝ) :=
  r.sign • rotate w.frame (reduced φ (w.I / circ r x) (shape x))

lemma readout_eq (hx : x ∈ r.dom) (hw : x.1.w = r.setup.w)
    {w : Spinor P.D.d} {φ : ℝ} (hy : x.2.1.2 = Spinor.yaw φ w) :
    rotate (r.frame x) (readout r x) =
      scaleRays P.D.d (action r x) (axes r x w φ) := by
  have he : r.frame x =
      r.sign • (Spinor.yaw (-yaw r x) (Spinor.yaw φ w)).frame :=
    by rw [← hy]; rfl
  rw [he]
  exact frame_change P.D.hd _ φ _ w _ action_pos.ne' (ratio hx hw hy)

lemma escape (hc : Three.CrossingAPI) (hr : r.Cert)
    (hx : x ∈ r.dom) (hf : x.1.1 = 0) (hw : x.1.w = r.setup.w) :
    Two.Escape r.split r.μ (-1/2)
      (r.split.ord r.μ (mapPt (r.frame x) (r.pt x)))
      r.s (speed x) (rotate (r.frame x) (readout r x)) := by
  rw [← Split.mapR_ord _ r.μ_pos (orth hx)]
  have h : Two.Escape r.split r.μ (-1/2) (r.split.ord r.μ (r.pt x))
      r.s (speed x) (readout r x) := by
    unfold readout action
    rw [split, ← hr.split', ← hr.side, pt_zero hc hf, ← mass hw]
    have e : r.C.label (r.loc x) = x.2.2 := Three.RayCut.label hx
    have j := r.C.escape (source hx)
    rw [e] at j
    exact j
  exact h.map _ (orth hx)

lemma message_eq (hc : Three.CrossingAPI) (hr : r.Cert)
    {J} {p} (h : r.Remote J p) (hy : r.Ready p x)
    (hf : x.1.1 = 0) (hw : x.1.w = r.setup.w)
    {w : Spinor P.D.d} {φ : ℝ} (hs : x.2.1.2 = Spinor.yaw φ w) :
    r.message x =
      (r.sign • x.2.1.1,
        P.t.image P.m r.site r.s r.sign (r.u x) w (x.2.2.1, φ),
        Train.bindingOf (r.u x) x.2.2.1.1) := by
  have hx := hy.mem
  have E := escape hc hr hx hf hw
  rw [readout_eq hx hw hs] at E
  have k := compatible (T := P.t) (m := P.m) (i := r.site)
    (u_pos hx) P.m_pos (triple hw) E h.c_pos (h.isolated hy) (apo hx)
  dsimp only at k
  dsimp only [message, signal]
  have e : scaleRay P.D.d (r.u x).action
      (scaleRays P.D.d (action r x) (axes r x w φ)).2 =
      ((axes r x w φ).2.1, circ r x • (axes r x w φ).2.2) := by
    rw [circ_eq hx hw]
    exact Prod.ext rfl (smul_smul (r.u x).action (r.action x) (axes r x w φ).2.2)
  dsimp only [start]
  rewrite [k.1, k.2.2, k.2.1, e]
  dsimp only [Train.image, Look.speed, Look.yaw, Look.shape, axes, scaleRays_apply, scaleRay_apply,
    speed, circ, shape]

end Row

namespace Job

variable {P : Problem} {T : Table P} {q : P.Query} {p : Panel P.D} {s : Side} {x : Call P.D}

public lemma Valid.message (h : (job q p s).Valid T) (hc : Three.CrossingAPI)
    (hy : (job q p s).r.Ready (T (job q p s).r).permit ((job q p s).shadow x)) :
    (job q p s).r.message ((job q p s).shadow x) = q.image p s x := by
  let y := (job q p s).e.y x.2.1.1 x.2.1.2
  have hs : ((job q p s).shadow x).2.1.2 =
      Spinor.yaw x.2.2.2 (q.shifted p s x.2.1.2) := by
    rw [Query.shifted, ← Spinor.yaw_add P.D.hd, add_comm]
    rfl
  have hu : (job q p s).r.u ((job q p s).shadow x) = P.t.units P.m q.site y x.1 :=
    P.simple_units _ _ (job q p s).r.abs_sign y
  have he : (job q p s).r.sign • ((job q p s).shadow x).2.1.1 = y := by
    change (job q p s).r.sign • (job q p s).r.sign • y = y
    rw [smul_smul, ← sq, ← sq_abs, Row.abs_sign, one_pow, one_smul]
  rw [Row.message_eq hc h.fit.cert h.fit.remote hy rfl rfl hs, hu, he]
  rfl

end Job

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Terminal

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Terminal

open Set Filter
open Three.Terminal
open scoped Topology
open scoped FastNormed FastBox FastBoxCLM FastCoord

section Inversion
open scoped ContDiff

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Analyticity and neighborhoods descend under the coordinate change. -/
lemma descend {z : E × F → G} {x : E × F} {r : E × G → H}
    (hz : AnalyticAt ℝ z x)
    (hi : (fderiv ℝ (fun b => z (x.1, b)) x.2).IsInvertible)
    (hr : AnalyticAt ℝ (fun y => r (y.1, z y)) x) :
    AnalyticAt ℝ r (x.1, z x) ∧
    map (fun y => (y.1, z y)) (𝓝 x) = 𝓝 (x.1, z x) := by
  have hw : (ω : ℕ∞ω) ≠ 0 := by decide
  have h := hz.hasStrictFDerivAt
  have he : fderiv ℝ (fun b => z (x.1, b)) x.2 =
      fderiv ℝ z x ∘L .inr ℝ E F :=
    (h.hasFDerivAt.comp (f := Prod.mk x.1) x.2 (hasFDerivAt_prodMk_right ..)).fderiv
  rw [he] at hi
  let φ := h.implicitFunctionDataOfProdDomain hi
  let f := fun y => (y.1, z y)
  obtain ⟨L, hφ⟩ : ∃ L : (E × F) ≃L[ℝ] (G × E),
      HasStrictFDerivAt φ.prodFun L.toContinuousLinearMap φ.pt :=
    ⟨_, φ.hasStrictFDerivAt⟩
  have ep : φ.pt = x := h.pt_implicitFunctionDataOfProdDomain hi
  have ef : φ.prodFun = fun y => (z y, y.1) := by
    funext y
    rw [φ.prodFun_apply, show φ.leftFun = _ from h.leftFun_implicitFunctionDataOfProdDomain hi,
      show φ.rightFun = _ from h.rightFun_implicitFunctionDataOfProdDomain hi]
  rw [ep, ef] at hφ
  let e := ContinuousLinearEquiv.prodComm ℝ G E
  have hd : HasStrictFDerivAt f (L.trans e).toContinuousLinearMap x :=
    e.hasStrictFDerivAt.comp x hφ
  refine ⟨?_, hd.map_nhds_eq_of_equiv⟩
  have hc : ContDiffAt ℝ ω f x := (analyticAt_fst.prod hz).contDiffAt
  refine (hr.comp_of_eq (hc.to_localInverse hd.hasFDerivAt hw).analyticAt
    hd.localInverse_apply_image).congr ?_
  exact hd.eventually_right_inverse.mono fun _ h => congrArg r h

end Inversion

variable {P : Problem} {T : Table P}

namespace Job

variable {j : Job P} {x y : Call P.D}

/-! ### Processor virtuals -/

lemma dz_label {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Job P) (f : Look P.D.d → E) (b : Look P.D.d) :
    fderiv ℝ (fun c => f (j.label c)) b = fderiv ℝ f (j.label b) := by
  have e : j.label = fun c => (0, j.p.angle j.s) + c :=
    funext fun c => Prod.ext (zero_add c.1).symm rfl
  rw [e]
  exact fderiv_comp_add_left _

public lemma dz (j : Job P) (T : Table P) (x : Call P.D) :
    (j.send T).dz x = j.r.inst.dz j.r.a j.n j.h (j.arg x) :=
  dz_label j (fun b =>
    (j.r.inst.term j.r.a j.n j.h ((j.arg x).1, (j.arg x).2.1, b)).1) x.2.2

public lemma Valid.invertible (h : j.Valid T) (hx : j.Clear T x) :
    ((j.send T).dz x).IsInvertible := by
  rw [dz]
  have g := (h.point hx).bij
  exact ⟨ContinuousLinearEquiv.ofBijective _
    (LinearMap.ker_eq_bot.mpr g.1) (LinearMap.range_eq_top.mpr g.2), rfl⟩

lemma L_pos (j : Job P) : 0 < j.L :=
  pow_pos (by norm_num) _

lemma rad_pos (j : Job P) : 0 < j.L ^ (-8 * j.r.k.A) :=
  Real.rpow_pos_of_pos j.L_pos _

lemma Valid.analytic (h : j.Valid T) (hx : j.Clear T x) :
    AnalyticAt ℝ j.z x ∧ AnalyticAt ℝ j.cut x := by
  have i : AnalyticAt ℝ (fun x => x) x := analyticAt_id
  have e := AnalyticAt.ngFst i
  have b := AnalyticAt.ngSnd (AnalyticAt.ngSnd i)
  have w := (analyticAt_const (v := j.r.setup.w)).prod e
  have f := hx.analytic.fun_comp_of_eq (AnalyticAt.ngFst (AnalyticAt.ngSnd i)) rfl
  have a : AnalyticAt ℝ j.arg x :=
    w.prod (f.prod ((AnalyticAt.ngFst b).prod (analyticAt_const.fun_add (AnalyticAt.ngSnd b))))
  have s : AnalyticAt ℝ j.solution x :=
    ((h.point hx).estimate.analyticAt j.rad_pos).fun_comp a
  have v := AnalyticAt.ngSnd s
  exact ⟨AnalyticAt.ngFst s,
    (analyticAt_const.prod w).prod ((AnalyticAt.ngFst v).prod
      ((AnalyticAt.ngFst b).prod (AnalyticAt.ngSnd v)))⟩

lemma Clear.launch (hx : j.Clear T x) (h : j.Valid T) :
    AnalyticAt ℝ j.launch x :=
  (Row.analytic_start (h.fit.sub (h.cut_mem hx))).fun_comp (h.analytic hx).2

/-! ### Injectivity -/

lemma yaw_eq {a x y : ℝ} (hx : |x| < 1) (hy : |y| < 1)
    {m : ℤ} (h : a + y = a + x + laps m) : y = x := by
  have he : y - x = 2 * Real.pi * m := by
    rw [add_assoc] at h
    rw [add_left_cancel h, add_sub_cancel_left]
    rfl
  have d := (abs_sub _ _).trans_lt (add_lt_add hy hx)
  by_cases hm : m = 0
  · rw [hm, Int.cast_zero, mul_zero] at he
    exact sub_eq_zero.mp he
  · have hπ : 1 + 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    rw [he, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at d
    have hm' : (1:ℝ) ≤ |(m:ℝ)| := by
      exact_mod_cast (Int.one_le_abs hm)
    exact (d.not_ge (hπ.trans (le_mul_of_one_le_right (by positivity) hm'))).elim

lemma Clear.unique (hx : j.Clear T x) (hy : j.Clear T y)
    (he : x.1 = y.1) (hc : x.2.1 = y.2.1)
    (hl : ∃ m, (j.arg y).2.2 = shift (laps m) (j.arg x).2.2) :
    x = y := by
  obtain ⟨m, hm⟩ := hl
  obtain ⟨b, t⟩ := Prod.mk.inj hm
  have a : y.2.2.2 = x.2.2.2 := yaw_eq hx.yaw hy.yaw t
  exact Prod.ext he (Prod.ext hc (Prod.ext b.symm a.symm))

lemma arg_eq (j : Job P) (he : x.1 = y.1) :
    (j.arg x).1 = (j.arg y).1 :=
  Prod.ext rfl he

lemma Valid.card (h : j.Valid T) : InjOn (j.send T).card (j.good T) := by
  intro x hx y hy eq
  have cx := (of_good hx).1
  have cy := (of_good hy).1
  obtain ⟨he, hc, hz⟩ : x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ j.z x = j.z y :=
    (Prod.mk.inj eq).imp_right Prod.mk.inj
  refine cx.unique cy he hc
    (h.branch.box_inj cx.mem cy.mem (j.arg_eq he) (Prod.ext ?_ ?_))
  · exact congrArg (Function.uncurry j.e.base) hc
  · exact hz

lemma Valid.unique (h : j.Valid T) (hx : j.Clear T x) (hy : j.Clear T y)
    (he : x.1 = y.1) (hs : j.r.state (j.cut x) = j.r.state (j.cut y)) :
    x = y := by
  obtain ⟨hb, hl⟩ := h.branch.cut_inj hx.mem hy.mem (j.arg_eq he) hs
  refine hx.unique hy he ?_ hl
  exact (hx.authentic.unique hy.authentic
    (hb.imp (congrArg Prod.fst) (congrArg Prod.fst))).symm

/-! ### Symmetry -/

lemma Valid.live (h : j.Valid T) (hx : j.Clear T x) :
    j.r.Live (j.cut x) :=
  ⟨h.fit.sub (h.cut_mem hx), ⟨inv_pos.mpr j.L_pos, rfl⟩, rfl⟩

lemma Valid.symmetry (h : j.Valid T) (hc : Three.CrossingAPI)
    (hx : j.Clear T x) (hy : j.Clear T y)
    (g : P.D.Symmetry) (hg : g.Diag)
    (he : j.arg y = g.coords (j.arg x)) :
    j.z y = j.z x ∧ j.launch y = K.moveInput g.action g.extR (j.launch x) := by
  have hs : j.solution y = ((j.solution x).1, g.base (j.solution x).2.1, (j.solution x).2.2) := by
    have hz := hy.mem
    rw [he] at hz
    rw [solution, he]
    exact h.branch.equivariant g hg _ hx.mem hz
  refine ⟨by rw [z, hs]; rfl,
    (h.live hx).move hc h.fit.cert g hg (h.live hy) rfl ?_⟩
  let param (b : Args P.D) := P.D.physical j.n b.1.1 b.1.2
  change (param (j.arg y), (j.solution y).2.1, (j.arg y).2.2.1, (j.solution y).2.2) = _
  rw [hs, he]
  exact Prod.ext (g.inputs_phys hg j.L⁻¹ (j.arg x).1.1 (j.arg x).1.2).symm rfl

lemma Valid.reset (h : j.Valid T) (hc : Three.CrossingAPI)
    (g : Gr P.D.d) (hg : 0 < g.sigma)
    (hr : let ac := g.resetFull x.2.1
          j.e.base ac.1 ac.2 = g.resetBase (j.e.base x.2.1.1 x.2.1.2))
    (hx : j.Clear T x) (hy : j.Clear T (g.resetView x)) :
    j.z (g.resetView x) = j.z x ∧
      j.launch (g.resetView x) = K.moveInput g.sigma g.R (j.launch x) := by
  obtain ⟨F, hF, ha, hr', he, hb⟩ := g.symmetry P.D hg
  rw [← ha, ← hr']
  apply h.symmetry hc hx hy F hF
  rw [← hb] at hr
  dsimp only [arg, Gr.resetView, Three.Dim.Symmetry.coords]
  rw [he]
  dsimp only at hr
  rw [hr]

/-! ### Physical installation -/

lemma Valid.state (h : j.Valid T) (hx : x ∈ j.good T) :
    (j.send T).state ((j.send T).card x) = j.write (j.launch x) :=
  congrArg (j.write ∘ j.launch) (h.card.leftInvOn_invFunOn hx)

lemma Valid.physical (h : j.Valid T) (hc : Three.CrossingAPI) (hx : x ∈ j.good T) :
    (j.send T).state ((j.send T).card x) =
      toPhysical j.e.speed j.r.sign (j.r.state (j.cut x)) := by
  have hw := (h.live (of_good hx).1).write hc h.fit.cert
  rw [h.state hx]
  rw [toPhysical, smul_apply, ← map_smul, ← hw]
  rfl

variable {q : P.Query} {p : Panel P.D} {s : Side}
local notation "J" => (job q p s)

lemma Valid.stint (h : (J).Valid T) (ht : Prepared T)
    (hx : x ∈ (J).good T) :
    Stint P.m q.V (J).work (s == .future)
      ((q.enc p).state (s == .future) x.1 (x.2.1, (J).z x))
      (((J).send T).state (((J).send T).card x)) := by
  have hp := (h.point (of_good hx).1).realizes.self_of_nhds.pass
  have hm : ((J).arg x).1.1.mass (J).r.setup.idx = P.m := P.setup_m _
  rw [hm] at hp
  have hs : (J).r.a.out = (s == .future) := h.fit.cert.out
  rw [← hs, Enc.state, q.embed_eq, h.physical ht.crossing hx]
  dsimp only [processor, box, arg] at hp
  exact ht.load.stint q hp

lemma Valid.small (h : (J).Valid T) (hx : (J).Clear T x) :
    ‖(J).z x‖ ≤ q.a ^ (-1/8000 : ℝ) := by
  rw [Query.a, ← Real.rpow_mul q.L_pos.le,
    show q.k.A * (-1/8000 : ℝ) = -q.k.A/8000 by ring]
  exact (h.point hx).z.norm_le (J).rad_pos

lemma Valid.soundAt (h : (J).Valid T) (ht : Prepared T)
    (hx : x ∈ (J).good T) :
    SoundAt q p s ((J).send T) x := by
  obtain ⟨c, r⟩ := of_good hx
  have hz := (h.analytic c).1
  have hl := c.launch h
  have hi := h.invertible c
  have hs := h.small c
  refine ⟨hz, hl, hs, hi, r.cone, r.bound, Row.apo r.mem, (h.state hx).symm,
    h.stint ht hx, ?_⟩
  have bound : ‖(J).z x‖ ≤ 2 :=
    hs.trans ((Real.rpow_le_one_of_one_le_of_nonpos q.one_le_a (by norm_num)).trans one_le_two)
  have push : AnalyticAt ℝ (fun y => (x.1, y)) x.2 := analyticAt_const.prod analyticAt_id
  have nh : ∀ᶠ y in 𝓝 x.2, (x.1, y) ∈ (J).good T :=
    push.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hx)
  obtain ⟨ha, hm⟩ := descend (r := fun w => ((J).send T).state (x.1, w))
    (hz.fun_comp_of_eq push rfl) hi
    (((((J).write.analyticAt _).comp hl).comp_of_eq push rfl).congr
      (nh.mono fun _ hy => (h.state hy).symm))
  apply ht.load.transfer (c.warm.sectionOk (s == .future) _ bound) ha
  rw [← hm, eventually_map]
  exact nh.mono fun _ hy => (h.stint ht hy).pass

lemma phys_inj (q : P.Query) {sign : ℝ} (hs : |sign| = 1) :
    Function.Injective (toPhysical (ι := P.D.Body) (d := P.D.d) q.V sign) := by
  have hne := abs_pos.mp (hs.symm ▸ zero_lt_one)
  intro x y h
  rw [toPhysical, smul_apply, smul_apply] at h
  have e := congrArg (similarity q.V) (smul_right_injective _ hne h)
  rwa [similarity_similarity, similarity_similarity, mul_inv_cancel₀ q.V_pos.ne',
    similarity_one, similarity_one] at e

public lemma Valid.sound (h : (J).Valid T) (ht : Prepared T) :
    Sound q p s ((J).send T) := by
  refine ⟨h.fit.remote.large, h.fit.remote.range, isOpen_interior,
    fun hx => h.soundAt ht hx, ?_, ?_⟩
  · intro x y hx hy he eq
    have cx := (of_good hx).1
    have cy := (of_good hy).1
    rw [h.physical ht.crossing hx, h.physical ht.crossing hy] at eq
    rw [h.unique cx cy he (phys_inj q (J).r.abs_sign eq)]
  · exact fun g _ hg hr hx hy =>
      h.reset ht.crossing g hg hr (of_good hx).1 (of_good hy).1

end Job

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Terminal
