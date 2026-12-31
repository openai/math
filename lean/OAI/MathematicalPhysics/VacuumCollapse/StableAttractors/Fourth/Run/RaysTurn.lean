module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Bin.RunLink
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Box.OptInverseLaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Lift -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysGap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Bin.Valid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Section -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Transfer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Scope.MacroUnlock -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysRedshift -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

-- internal

/-!
# Optical fan to ideal turn

A marker at a through-ribbon crossing is allowed to steer provided
it is near the optical fan on both sides of the shutter. Here we
recover the ideal course-change rule used for scanning.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run

set_option autoImplicit false

open Scan

/-- The corresponding node in chart coordinates on the spacetime cylinder.
Same as `Spot.state` in Fourth.Run.Chart (which needn't be imported here). -/
@[expose] public def Spot.node (p : Spot) (B : Box) : Scan.Node :=
  Scan.Node.mk (B.y p.x) (B.untangent p.x p.ξ)

-- begin internal

namespace FanTurn
open scoped Dominance EvRW Price VDom

open scoped Accelerate FastAdditive
open Ep Kit Ep.Stage Scan.Stage Seam
open Real (log)

variable [Epoch] {l : ℋ Lens}

def e : ℝ := -(0.05 * (Ep.a * Ep.dr))

lemma neg : e < 0 := by unfold e; price only [toll_pos]

lemma pad : K.Mag e (shutter ^ (0.05 : ℝ)) := by
  unfold e; dominance only [shutter_mag, Ev.all shutter_pos]

lemma error : K.Bd e Spot.error := by
  unfold Spot.error e; dominance only [shutter_mag, toll_pos, Ev.all shutter_pos]

lemma fuzzy {r : ℋ ℝ} (h : K.Bd e r) : Ev (|r| ≤ fuzz) := by
  unfold fuzz
  unfold e at h
  dominance only [h, shutter_mag, toll_pos, Ev.all shutter_pos]

lemma pay {x y : ℋ ℝ} (hx : Ev (x ≠ 0)) (d : K.g.Dom (x - y) (K.val ^ e * x)) :
    K.Bd e (log x - log y) := by
  have n : Ev (y ≠ 0) := by dominance only [hx, d, neg]
  have h := (hx.and n).mono fun ⟨nx, ny⟩ => log_bound nx ny
  dominance only [hx, d, neg, h]

local notation "I" => (Region.interior)

/-- Data for one side of a turn, with position and direction costs paid,
and pairing label compared with log of generator charge. -/
structure Side (l : ℋ Lens) (x : ℋ Node) (τ : ℋ ℝ) : Prop where
  ok : Ev x.ok
  pt : Ev (dist x.pt l.pt ≤ fuzz)
  dir : Ev (∃ p ∈ l.bend.fan, dist x.dir p ≤ fuzz)
  fare : K.Bd e (label (I).scene l.bend x - log τ)

lemma side [Stage] {x : ℋ Node} {τ k : ℋ ℝ} {u : ℋ (X 3)}
    (ok : Ev l.Ok) (hk : Ev (0 < k)) (nt : Ev (τ < 0))
    (unit : Ev (len u = 1)) (fan : Ev (u ∈ l.bend.fan))
    (pos : K.Bd e (x.pt - l.pt)) (mom : K.Bd e (k • x.p - u))
    (scale : K.Bd e (k * τ - pair l u)) :
    Side l x τ := by
  let y : ℋ Node := Node.mk l.pt u
  have freq : Ev (y.freq = 1) := unit
  obtain ⟨-, -, oo, g⟩ := gap_of_mom (m := 0) (u := y) (v := x.dil k)
    (by dominance only [freq]) neg
    (by simp only [y, Node.pt_mk]; change K.Bd _ (l.pt - x.pt); vdom [pos])
    (by change K.Bd _ (u - k • x.p); vdom [mom])
  have live : Ev x.ok := by
    evt [oo, hk]
    rw [Node.ok, Node.freq_dil _ hk] at oo
    exact pos_of_mul_pos_right oo hk.le
  have j : Ev (dist x.dir u ≤ y.gap (x.dil k) ∧
      |log k + x.lf| ≤ y.gap (x.dil k)) := by
    evt [live, hk, freq]
    obtain ⟨-, d, a⟩ := Node.gap_le_iff.mp (le_refl (y.gap (x.dil k)))
    rw [Node.dir_dil _ hk, show y.dir = y.freq⁻¹ • y.p from rfl, freq, inv_one, one_smul, dist_comm] at d
    rw [Node.lf_dil live hk, Node.lf, freq, Real.log_one, zero_sub, abs_neg] at a
    exact ⟨d, a⟩
  obtain ⟨d, a⟩ := Ev.and_iff.mp j
  have close : K.Bd e (dist x.dir u) := by vdom [g, d]
  refine ⟨live, ?_, ?_, ?_⟩
  · exact (fuzzy (r := dist x.pt l.pt) (by vdom [pos])).mono fun z => le_of_abs_le z
  · evt [fuzzy close, fan] with b fan
    exact ⟨u, fan, le_of_abs_le b⟩
  have f : Fan l u := ⟨ok, unit, _, fan, by vdom []⟩
  have f' : Fan l x.dir := ⟨ok, live.mono Node.len_dir, _, fan, by vdom [close, neg]⟩
  have shift : K.Bd e (log (pair l u) - (log k + log τ)) := by
    evrw [← (hk.and nt).mono (fun h => Real.log_mul h.1.ne' h.2.ne)]
    exact pay (by vdom [f.bounds.2]) (by vdom [f.bounds.2, scale])
  change K.Bd e (x.lf + log (pair l x.dir) - log τ)
  vdom [f'.lip f, close, shift, a, g]

variable {c : Clock} {m : ℝ} {b : ℋ (Bin Region.interior)}
  {y : ℋ (X 4)} {u : ℋ (X 3)}

def g (B : Box) (y : X 4) := ER.tensor B.g (B.y y)

local notation "B" => (b.deck.host)
local notation "g₁" => (g b.deck.host y)
local notation "g₂" => (stationI l.pt)
local notation "v₁" => (Ray.vel g₁ 0 u)
local notation "J" => (Box.J B y)

/-- Pinned geometry at a strong point y, with an ideal fan direction u
aligned with the longitudinal plane in this box. -/
structure Pin (c : Clock) (m : ℝ) (b : ℋ (Bin I))
    (l : ℋ Lens) (y : ℋ (X 4)) (u : ℋ (X 3)) : Prop where
  valid : Bin.Valid c m b
  ok : Ev l.Ok
  optical : Optical (b.slab c.d) b.deck.host y
  pos : K.Bd e (b.deck.host.y y - l.pt)
  guide : K.Bd e (b.deck.host.gen y - l.bend.vel)
  unit : Ev (len u = 1)
  fan : Ev (u ∈ l.bend.fan)
  aim : ∃ t : ℋ ℝ, K.Mag 0 t ∧
    K.Bd e ((b.deck.host.J y).mv (X.cons 1 (X.cons t 0)) -
      t • Ray.clock (stationI l.pt) 0 u • Ray.vel (stationI l.pt) 0 u)

namespace Pin

variable (h : Pin c m b l y u)
include h

lemma le : Ev (c.S.val ≤ K.val) := h.valid.rich.r_le_k

lemma lift : c.S.Lift K := .of_le h.le

lemma bounds : K.g.Dom u 1 ∧ K.g.Dom (1 : ℋ ℝ) ‖u‖ := unit_bounds _ h.unit

lemma straight : Ev ((B).D y = axis (X 4) 1) :=
  (h.valid.section_ok.generator.and h.optical.dom).mono fun ⟨p, q⟩ => p _ q

lemma dom : Ev (y ∈ b.deck.dom) := by
  evt [h.optical.dom, h.valid.stage.valid] with d v
  rwa [← v.same]

lemma lapse : K.Mag 0 ((B).lapse y) := by
  have n : Ev ((B).lapse y ≠ 0) :=
    (h.valid.section_ok.valid.and h.optical.dom).mono fun ⟨v, d⟩ =>
      (inv_pos.mpr (v.L_U _ d)).ne'
  have i := h.valid.stage.easy
  dominance only [h.lift.bd (i.lapse _ h.dom), h.lift.bd (i.lapse_inv _ h.dom), n]

lemma safe : Ev ((I).safeAt (0.25 * c.δ) ((B).y y)) :=
  (h.valid.stage.safe.and h.optical.dom).mono fun ⟨s, d⟩ => s _ (.inl ⟨y, d, rfl⟩)

lemma field : Ev (g₁ = ER.tensor (I).host ((B).y y)) := by
  evt [h.valid.stage.host] with a
  rw [g, a.1]

lemma adm₁ : K.g.Adm g₁ := by
  have w := h.valid.clock.scope.forecast.weather _ h.safe
  constructor
  · evrw [h.field]
    exact w.temporal.mono fun h => h.eventually_temporal.self_of_nhds
  · evrw [h.field]
    dominance only [h.lift.bd w.size]

variable [Stage]

omit h in
lemma adm₂ : K.g.Adm g₂ :=
  ⟨(adm _).temporal, by dominance only [(adm l.pt).size]⟩

lemma geometry : K.Bd e (g₁ - g₂) := by
  evrw [h.field]
  have sh : K.Bd (-(Ep.a * Ep.dr)) (stationI ((B).y y) - ER.tensor (I).host ((B).y y)) := by
    let w : TapeIdx (Fin 4) 1 := ⟨[], by simp⟩
    exact (h.valid.clock.scope.forecast.horizon _ h.safe).shadow.mono_left
      (Ev.all (norm_le_pi_norm (tape 1 stationI ((B).y y) - tape 1 (ER.tensor (I).host) ((B).y y)) w))
  have lip := lip_inner ((B).y y) l.pt
  have sh' := sh.mono (show -(Ep.a * Ep.dr) ≤ e from by unfold e; price only [toll_pos])
  vdom [sh', lip, h.pos]

lemma comparison :
    K.Bd e (v₁ - Ray.vel g₂ 0 u) ∧
      K.Bd e (Ray.cov g₁ 0 u - Ray.cov g₂ 0 u) ∧ K.g.Dom (Ray.cov g₁ 0 u) 1 := by
  have t := Gauge.Twin.pair h.adm₁.bd adm₂.bd h.geometry.dom
  have d := Gauge.Twin.pair (d := K.val ^ e) h.bounds.1 h.bounds.1 (by vdom [])
  have q := t.cov h.adm₁ adm₂ d h.bounds.2 h.bounds.2
  exact ⟨.of_dom (t.vel h.adm₁ adm₂ d h.bounds.2 h.bounds.2).diff,
    .of_dom q.diff, q.left.val⟩

local notation "p₀" => (Box.tangent B y u)

/-- The ideal fan momentum, converted to a tangential momentum,
has generator charge equal up to small error to its bend pairing. -/
lemma charge : K.Bd e (p₀ 0 - pair l u) := by
  let ξ₁ : ℋ (X 4) := Ray.cov g₁ 0 u
  let ξ₂ : ℋ (X 4) := Ray.cov g₂ 0 u
  have j : Ev (p₀ 0 = ξ₁ ⬝ᵥ (B).gen y) := by
    evt [h.straight] with s
    change (J).tp.mv ξ₁ 1 = _
    rw [← Mat.bil_axis_left, Mat.tp_bil, Mat.bil_eq_dot, Box.gen, s]
  evrw [j]
  change K.Bd e (ξ₁ ⬝ᵥ (B).gen y - ξ₂ ⬝ᵥ l.bend.vel)
  rw [show (fun [Cur] => ξ₁ ⬝ᵥ (B).gen y - ξ₂ ⬝ᵥ l.bend.vel) =
    fun [Cur] => ξ₁ ⬝ᵥ ((B).gen y - l.bend.vel) + (ξ₁ - ξ₂) ⬝ᵥ l.bend.vel by
      funext; rw [dotProduct_sub, sub_dotProduct]; abel]
  dominance +defeq only [h.comparison, dot_bd K.g ξ₁ ((B).gen y - l.bend.vel),
    dot_bd K.g (ξ₁ - ξ₂) l.bend.vel, h.guide, bend_finite h.ok]

lemma target : Output K (b.slab c.d) B y p₀ := by
  have low : K.Lo 0 (p₀ 0) := by
    have f : Fan l u := ⟨h.ok, h.unit, _, h.fan, by vdom []⟩
    dominance only [h.charge, f.bounds, neg]
  refine ⟨h.optical, ?_, ?_, low⟩
  · dominance only [h.lift.dom (h.valid.section_ok.tangent_low h.optical u), h.bounds]
  · evt [(h.valid.section_ok.tangent_angle h.optical u).1, low.ne_zero] with a n
    exact lt_of_le_of_ne a n

/-- Its transverse velocity is small. -/
lemma transverse_vel (i : Fin 2) :
    K.Bd e ((J).inv.mv v₁ i.succ.succ) := by
  let v : ℋ (X 4) := Ray.vel g₂ 0 u
  let k : ℋ ℝ := Ray.clock g₂ 0 u
  have a : K.g.Adm g₂ := adm₂
  have top : K.g.Dom v 1 := by vdom! [a.vel u, h.bounds]
  have time : K.Mag 0 k := by
    have q : K.g.Dom u (v 0) := a.lo_vel u
    have j : Ev (k = (v 0)⁻¹) := a.temporal.mono fun g => Ray.clock_eq g _ _
    have d : K.g.Dom (v 0) 1 := top.clm (.proj 0)
    dominance only [j, q, h.bounds, d]
  obtain ⟨t, m, z⟩ := h.aim
  let w : ℋ (X 4) := X.cons 1 (X.cons t 0)
  -- Test aim against the i-th transverse covector. Kills w in box coordinates.
  let r : ℋ (X 4) := (J).inv i.succ.succ
  have hi : K.Bd 0 r := by
    have inv := h.lift.bd (h.valid.section_ok.inv h.optical.dom)
    exact Scale.Bd.of_dom (inv.dom.clm (.proj i.succ.succ))
  change K.Bd e ((J).mv w - t • k • v) at z
  have test : K.Bd e (r ⬝ᵥ ((J).mv w - t • k • v)) := by
    dominance only [z, hi, dot_bd K.g r ((J).mv w - t • k • v)]
  simp_rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at test
  have kill : Ev (r ⬝ᵥ (J).mv w = 0) := by
    evt [h.valid.section_ok.valid, h.optical.dom] with a d
    change (J).inv.mv ((J).mv w) i.succ.succ = _
    rw [Mat.inv_mv_mv (a.det_J _ d)]; rfl
  have ideal : K.Bd e (r ⬝ᵥ v) := by dominance +defeq only [test, kill, time, m]
  have cost := dot_bd K.g r (v₁ - v)
  simp_rw [dotProduct_sub] at cost
  change K.Bd e (r ⬝ᵥ v₁)
  dominance +defeq only [cost, hi, h.comparison.1, ideal]

omit h [Epoch] [Stage] in
lemma identity (box : Box) (x : X 4) (v : X 3)
    (h : box.Valid) (d : x ∈ box.dom) (hp : box.depth x = 1)
    (st : box.D x = axis (X 4) 1) (i : Fin 2) :
    box.transverse x (box.tangent x v) i =
      -box.lapse x * (box.J x).inv.mv (Ray.vel (g box x) 0 v) i.succ.succ := by
  have z := Box.inverse_law h d st 1
  rw [one_smul] at z
  let p := (box.J x).tp.mv (Ray.cov (g box x) 0 v)
  have m : (box.J x).inv.mv (Ray.vel (g box x) 0 v) = (box.metric x).inv.mv p := by
    rw [Box.metric, hp, inv_one, one_smul]
    exact (Mat.inv_pull_mv _ (h.det_J _ d) _).symm
  rw [m, Mat.mv, Fin.sum_univ_succ, Fin.sum_univ_succ, z.symm _ 0, z.row,
    ite_eq_right (by fin_cases i <;> decide), zero_mul, zero_add,
    show (Fin.succ 0 : Fin 4) = 1 from rfl, z.symm _ 1, z.ty]
  simp_rw [z.yy, one_mul]
  change box.shift i x * p 1 - box.lapse x * (∑ j, box.gamma i j x * p j.succ.succ) = _
  have n : box.lapse x ≠ 0 := (inv_pos.mpr (h.L_U _ d)).ne'
  field_simp
  ring

lemma transverse (i : Fin 2) : K.Bd e ((B).transverse y p₀ i) := by
  have z : Ev ((B).transverse y p₀ i =
      -(B).lapse y * (J).inv.mv v₁ i.succ.succ) := by
    evt [h.valid.section_ok.valid, h.valid.section_ok.depth, h.optical.dom, h.straight]
      with v d m s
    exact identity _ _ _ v m (d _ m) s i
  dominance only [z, h.lapse, h.transverse_vel i]

/-- Generator charge and transverse velocities determine tangential momentum. -/
lemma determine {p : ℋ Spot} {k : ℋ ℝ}
    (charge : Ev (k * p.τ = p₀ 0))
    (nearby : Ev (∀ i, |(B).transverse y p.ξ i| ≤ Spot.error * |p.τ|)) :
    K.Bd e (k • p.ξ - p₀) := by
  let q : ℋ (X 3) := k • p.ξ - p₀
  let r : ℋ (X 2) := X.tail q
  have tie (i : Fin 2) : K.Bd e (∑ j, (B).gamma i j y * r j) := by
    have z : Ev (k * (B).transverse y p.ξ i - (B).transverse y p₀ i =
        -(B).lapse y * (∑ j, (B).gamma i j y * r j)) := by
      evt [charge]
      have a : ∀ j, r j = k * p.ξ j.succ - p₀ j.succ := fun _ => rfl
      rw [Box.transverse, Box.transverse]
      unfold Spot.τ at charge
      rw [← charge]
      simp only [a, Fin.sum_univ_two]
      ring
    have hi : K.Bd 0 (p₀ 0) := Scale.Bd.of_dom (h.target.bd.dom.clm (.proj 0))
    dominance only [z, charge, hi, h.transverse i, h.lapse, error, nearby.mono (fun f => f i)]
  obtain ⟨C, bd, g⟩ := h.valid.stage.ell_host
  let f : ℋ (X 2) := fun i => ∑ j, (B).gamma i j y * r j
  have bq : K.Bd e f := Scale.Bd.of_dom (Gauge.Dom.pi (fun i => (tie i).dom))
  have test : Ev (‖r‖ ^ 2 ≤ C * (r ⬝ᵥ f)) := by
    evt [g, h.optical.dom] with g d
    apply (g.2 _ d r).trans
    refine le_of_eq (congrArg (C * ·) ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have norm : Ev (‖q‖ = ‖r‖) := by
    evt [charge]
    have z : q 0 = 0 := sub_eq_zero.mpr charge
    conv_lhs => rw [← X.cons_tail q, X.norm_cons, z, norm_zero, max_eq_right (norm_nonneg _)]
  change K.Bd e q
  dominance only [dot_bd K.g r f, bq, test, norm, bd]

lemma finish {p : ℋ Spot} (neg_p : Ev (p.τ < 0)) (inside : Bin.Inner b p.x)
    (near : K.Bd e (p.x - y))
    (nearby : Ev (∀ i, |(B).transverse y p.ξ i| ≤ Spot.error * |p.τ|)) :
    Side l (p.node B) p.τ := by
  -- Scale to match generator charge with the ideal marker.
  let k : ℋ ℝ := p₀ 0 / p.τ
  have kp : Ev (0 < k) :=
    (h.target.neg.and neg_p).mono fun ⟨v, w⟩ => div_pos_of_neg_of_neg v w
  have same : Ev (k * p.τ = p₀ 0) := neg_p.mono fun n => div_mul_cancel₀ _ n.ne
  have o := h.valid.optical inside
  have align := h.determine same nearby
  have target : Output K (b.slab c.d) B p.x (k • p.ξ) :=
    ⟨o, by vdom [align, h.target.bd, neg], (kp.and neg_p).mono fun ⟨a, n⟩ => mul_neg_of_pos_of_neg a n,
      h.target.lo.congr (same.mono Eq.symm)⟩
  have s := h.valid.section_ok
  refine side h.ok kp neg_p h.unit h.fan ?_ ?_ ?_
  · simp only [Spot.node, Node.pt_mk]
    vdom [h.lift.dom (s.y_lip o.dom h.optical.dom), h.pos, near]
  · have d : K.g.Dom ((p.x, k • p.ξ) - (y, p₀)) (K.val ^ e) := near.dom.prodMk align.dom
    have cost := Scale.Bd.of_dom ((s.untangent_lip h.le target h.target).trans d.norm)
    -- Both momenta come from the normalized markers.
    have right := s.untangent_tangent h.optical h.target.neg
    have a := s.tangent_smul o (p.node B).p (kp.mono le_of_lt)
    have t : Ev ((B).tangent p.x (p.node B).p = p.ξ) := s.tangent_untangent o neg_p
    evrw [t] at a
    have n : Ev ((B).tangent p.x (k • (p.node B).p) 0 < 0) := by
      evrw [a]
      exact target.neg
    have left := s.untangent_tangent o n
    evrw [a] at left
    evrw [← left]
    evrw [right] at cost
    exact cost
  · evrw [same]
    exact h.charge
end Pin

lemma turn [Stage] {R : Region} {b : ℋ (Bin R)}
    (v : Bin.Valid c m b) (real : Ev (b.free = false)) {p q : ℋ Spot}
    (inside : Bin.Inner b p.x) (n : Ev (p.τ < 0)) (close : Ev (Spot.Close Spot.error p q))
    (f : Ev (p.Fan b.deck)) (g : Ev (q.Fan b.deck)) :
    Ev (∃ bend, Turn R.scene fuzz bend (p.node b.deck.host) (q.node b.deck.host)) := by
  obtain ⟨_, reg⟩ := v.stage.registered real
  obtain ⟨l, h, pin⟩ := reg.pins
  have ok := (Ev.and_iff.mp h).1
  have : R = I := by
    obtain ⟨y, s⟩ := Ev.exists_iff.mp f
    exact (pin y (Ev.and_iff.mp s).1).1
  subst R
  have both (r : ℋ Spot) (i : Bin.Inner b r.x) (n : Ev (r.τ < 0)) (f : Ev (r.Fan b.deck)) :
      Side l (r.node b.deck.host) r.τ := by
    simp only [Spot.Fan, Ev.exists_iff, Ev.and_iff] at f
    obtain ⟨y, s, d, tiny⟩ := f
    have near : K.Bd e (r.x - y) := by vdom [d, error]
    have j : Bin.Inner b y := by
      unfold Bin.Inner at *
      vdom [near, i, neg]
    obtain ⟨-, pos, guide, t, θ, tax, belt, aim⟩ := pin y s
    have cast : Ev (Cast.fan l θ).Ok := ok.and (Ev.and_iff.mp belt).2
    refine Pin.finish (u := (Cast.fan l θ).z.2)
      ⟨v, ok, v.optical j, ?_, ?_, ?_, ?_, _, tax, ?_⟩ n i near tiny
    · dominance only [pos, pad]
    · have w : Ev (Ray.event 1 (Ray.rhs stationI 0 l.t l.z) = l.bend.vel) :=
        velocity (c := .rule l) ok
      evrw [w] at guide
      dominance only [guide, pad]
    · exact (atlas.and cast).mono fun ⟨a, c⟩ => (a.flight c).unit
    · exact belt.mono fun ⟨_, a⟩ => ⟨θ, a, rfl⟩
    · have w : Ev (Ray.event 1 (Ray.rhs stationI 0 l.t (Cast.fan l θ).z) =
          Ray.clock (stationI l.pt) 0 (Cast.fan l θ).z.2 •
          Ray.vel (stationI l.pt) 0 (Cast.fan l θ).z.2) := velocity (c := .fan l θ) cast
      evrw [w] at aim
      dominance only [aim, pad]
  obtain ⟨d, t⟩ := Ev.and_iff.mp close
  have n' : Ev (q.τ < 0) := by vdom [n, t, error, neg]
  have i : Bin.Inner b q.x := by
    unfold Bin.Inner at *
    vdom [inside, d, error, neg]
  obtain ⟨a, b', c', α⟩ := both p inside n f
  obtain ⟨u, v, w, β⟩ := both q i n' g
  have fee : K.Bd e (label (I).scene l.bend (q.node b.deck.host) -
      label (I).scene l.bend (p.node b.deck.host)) := by
    vdom [α, β, pay (y := q.τ) (n.mono LT.lt.ne) (by dominance only [error, t])]
  evt [a, b', c', u, v, w, ok, fuzzy fee] with a d f u v w ok cost
  exact ⟨l.bend, a, u, ⟨l, ok, rfl⟩, d, v, f, w, cost⟩

end FanTurn

-- end internal

public section

/-- Fan steering implies a turn at an ideal bend. -/
theorem fan_turn : Usually (
    ∀ {R : Region} {c : Clock} {m : ℝ} {b : ℋ (Bin R)}, Bin.Valid c m b →
    Ev (b.free = false) →
    ∀ {p q : ℋ Spot}, Bin.Inner b p.x → Ev (p.τ < 0) →
    Ev (Spot.Close Spot.error p q) → Ev (p.Fan b.deck) → Ev (q.Fan b.deck) →
    Ev (∃ bend, Turn R.scene fuzz bend (p.node b.deck.host) (q.node b.deck.host))) := /-impl-/
  Stage.usually.mono (fun _ => FanTurn.turn)
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run
