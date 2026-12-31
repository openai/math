module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Leg
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Escape
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Dilation
import OAI.MathematicalPhysics.NewtonianGravity.Triple.BasicProps
import OAI.MathematicalPhysics.NewtonianGravity.Geographic.Full
import OAI.MathematicalPhysics.NewtonianGravity.CAt.AutoCAt
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Triple.Scale.TripleScale
import OAI.MathematicalPhysics.NewtonianGravity.Tangency

/-!
# Intrinsic odd transports and the hyperbolic atlas

Using the geographic end readings of §W. At a middle slice point with
hyperbolic escape to D, we have an analytic leg to a wave port, by
`ShoreSpec`. Though a particular choice of leg is local, the *odd*
transport is intrinsic. Indeed the center labels are intrinsic by
uniqueness of end data, and they're all that's needed for computing
the odd transport.

In particular we get clean scaling rules: the same scale change applies
to the spin and second center coordinate, while the first center
coordinate is dimensionless. Up to scalars that's `stretch`; it's the
same rule at middle slice and at infinity.

These intrinsic transports give the hyperbolic Atlas and Hinge data for
§S. We leave to later the comparison with ports at the parabolic seam.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Wave

open Set Filter Euler Hol Triple Geographic
open scoped Topology ContDiff Matrix.Norms.Operator FastNormed FastBox

/-! ## Reading the center -/

/-- There's an escaping end with center coordinate z (in arbitrary yaw). -/
def Reads (m : Wedge) (D : Wall) (h : ℝ) (x : RPt 2) (j : ℝ) (z : Center 2) : Prop :=
  ∃ θ w, Escape D.split m h x .future w (reduced θ j z)

private theorem center_eq {z z' : Center 2} {j θ θ' : ℝ}
    (h : reduced θ j z = reduced θ' j z') : z = z' := by
  rw [← readZ_reduced (.inl rfl) (reducedOK_two j z) θ, h,
    readZ_reduced (.inl rfl) (reducedOK_two j z')]

variable {m : Wedge} {D M : Wall} {h : ℝ}

theorem Reads.unique {x j z z'} (e : Reads m D h x j z) (e' : Reads m D h x j z') :
    z = z' := by
  obtain ⟨_, _, e⟩ := e
  obtain ⟨_, _, e'⟩ := e'
  exact center_eq (e.unique e').2

theorem escape_back {x y : RPt 2} {δ θ j z w}
    (a : Hop m h x y δ)
    (e : Escape D.split m h y .future w (reduced θ j z)) :
    Escape D.split m h x .future w (reduced (δ.2 + θ) j z) := by
  rw [reduced_shift (.inl rfl)]
  exact (e.map _ (isRot_azimuth (.inl rfl) δ.2).norm_map).pass a.pass.symm

/-! ## Checking dilation covariance on apo-filter observations -/

open scoped RealInnerProductSpace in
private theorem apo_scale {s : Split} {z : Pt 2} {u : Scale} (hu : u.Pos)
    (ha : s.IsApo m z) : s.IsApo (u.mass • m) (u.pt z) := by
  refine ⟨(s.pt_mem_dom m hu).mpr ha.dom, ?_, ?_⟩
  · change ⟪u.pos • z.1.2, u.vel • z.2.2⟫ = _
    vector [ha.stop]
  · change ⟪u.vel • z.2.2, u.vel • z.2.2⟫ +
      ⟪u.pos • z.1.2, (s.accel _ (u.pos • z.1)).2⟫ < _
    rw [s.accel_units m hu]
    refine Eq.trans_lt ?_ (mul_neg_of_pos_of_neg (sq_pos_of_pos hu.vel) ha.strict)
    vector [hu.vel_mul_time, hu.time]

private theorem filter_scale (hm : m.Pos) (s : Split) {u : Scale} (hu : u.Pos) (x : RPt 2) :
    Tendsto u.pt (apoFilter s m h x .future)
      (apoFilter s (u.mass • m) (u.energy * h) (u.rpt m x) .future) := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro S hS
  have e := eventually_apoFilter.mp (eventually_mem_set.mpr hS)
  apply eventually_apoFilter.mpr
  filter_upwards [(tendsto_id.const_mul_atTop hu.time).eventually e] with t ht p ha hp
  apply ht _ (apo_scale hu ha)
  rw [← Scale.rpt_ord hm hu]
  exact (Scale.pass_rpt_iff hm hu).mpr hp

private theorem reads_scale {x : RPt 2} {j z z'} {σ : ℝ} (hs : 0 < σ)
    (e : Reads m D h x j z)
    (e' : Reads m D (h / σ ^ 2) ((dilation σ).rpt m x) (σ * j) z') :
    z' = Center.scaleP 2 σ z := by
  obtain ⟨θ, w, e⟩ := e
  obtain ⟨θ', w', e'⟩ := e'
  apply center_eq (θ := θ') (θ' := θ) (j := σ * j)
  rw [reduced_scaleP (.inl rfl) hs.ne']
  have hu := pos_dilation hs
  have scale := filter_scale (h := h) e.mass D.split hu x
  rw [dilation_mass, one_smul, dilation_energy, inv_mul_eq_div] at scale
  have := e.apo
  apply tendsto_nhds_unique_of_eventuallyEq (e'.apo_rays.comp scale)
    ((scaleRays 2 σ).continuous.continuousAt.tendsto.comp e.apo_rays)
  apply Eventually.of_forall
  intro p
  have eq := rays_scale hu.pos (dilation σ).vel p
  rw [hu.pos_mul_vel, dilation_action] at eq
  exact eq

/-! ## Reversal on odd matrices -/

/-- Same reversal map at middle and port. -/
def flipJ (x : JSect) : JSect :=
  (-x.1, (x.2.1.1, -x.2.1.2), x.2.2.1, -x.2.2.2)

theorem flipJ_middle (x : JSect) : flipJ x = (-x.1, Middle.rev x.2) := rfl
theorem flipJ_port (x : JSect) : flipJ x = (-x.1, Port.rev 2 x.2) := by rfl
theorem flipJ_col (p) : flipJ (onCol p) = onCol (reverse p) := by
  rw [flipJ, onCol_apply, onCol_apply, reverse]
  vector

theorem flipJ_smooth (x) : CAt ∞ flipJ x := by unfold flipJ; cd

private theorem act_flipJ (p j x y) : act (oddD flipJ p) (j, x, y) = (-j, x, -y) := by
  rw [act_oddD, inclOdd_apply, projOdd_apply]
  unfold flipJ
  fd

def N := oddD flipJ 0

theorem flipJ_odd (p) : oddD flipJ p = N := by
  apply act_ext; rintro ⟨j, x, y⟩; rw [N, act_flipJ, act_flipJ]

private theorem NN : N * N = 1 := by
  apply act_ext; rintro ⟨j, x, y⟩
  rw [N, act_mul, act_flipJ, act_flipJ, act_one, neg_neg, neg_neg]

private theorem N_unit : UnitMat N := by
  have t := congrArg Matrix.det NN
  rw [Matrix.det_mul, Matrix.det_one] at t
  exact left_ne_zero_of_mul (t.trans_ne one_ne_zero)

theorem N_inv : N⁻¹ = N := by
  calc
    _ = N⁻¹ * (N * N) := by rw [NN, mul_one]
    _ = _ := N_unit.inv_mul_cancel N

theorem reversal_special {g} (h : Special g) : Special (adj N g) := by
  have s : HasSpin N (-1) := by
    rintro ⟨j, x, y⟩
    rw [N, act_flipJ, neg_one_mul]
  exact s.adj_special N_unit h

theorem adj_inverse {n} (hu : UnitMat n) (g) : adj n g⁻¹ = (adj n g)⁻¹ := by
  simp only [adj_apply, Matrix.mul_inv_rev, hu.inv_inv, mul_assoc]

theorem reversal_inverse (g) : adj N g⁻¹ = (adj N g)⁻¹ := adj_inverse N_unit g

theorem reversal_mul (g h) : adj N (g * h) = adj N g * adj N h := N_unit.adj_product g h

private theorem commute (ρ) : N * stretch ρ = stretch ρ * N := by
  apply act_ext; rintro ⟨j, x, y⟩
  rw [N, act_mul, act_mul, act_stretch, act_flipJ, act_flipJ, act_stretch]

/-! ## Intrinsic projection and local agreement with legs -/

/-- Projection from middle to wave center (dummy second pair). -/
@[no_expose] def shade (m : Wedge) (D M : Wall) (h : ℝ) (x : JSect) : Sect :=
  (Classical.epsilon (Reads m D h (m.middle M h x) x.1), 0)

theorem shade_eq {x : JSect} {z} (e : Reads m D h (m.middle M h x) x.1 z) :
    shade m D M h x = (z, 0) :=
  Prod.ext ((Classical.epsilon_spec ⟨z, e⟩).unique e) rfl

/-- Odd derivative from middle launch to wave data at the future end. -/
def outgoing (m : Wedge) (D M : Wall) (h : ℝ) := odd (shade m D M h)

/-- Reversed: from middle launch to wave data at the past end. -/
def incoming (m : Wedge) (D M : Wall) (h : ℝ) (p : Plane) :=
  adj N (outgoing m D M h (reverse p))

structure GoodShade (m : Wedge) (D M : Wall) (h : ℝ) (p : Plane) : Prop where
  smooth : CAt ∞ (shade m D M h) (onCol p)
  reports : ∀ᶠ x in 𝓝 (onCol p), Reads m D h (m.middle M h x) x.1 (shade m D M h x).1
  col : ∀ᶠ q in 𝓝 p, shade m D M h (onCol q) = 0
  special : Special (outgoing m D M h p)

/-- A description of escape by a leg to a wave port. -/
structure Shot (m : Wedge) (D M : Wall) (h : ℝ) (H : Harbor) (L : Leg) (p : Plane) : Prop where
  split : H.split = D.split
  wave : H.IsWave
  leg : IsLeg m h (m.middle M h) (shore H m h) L p
  safe : ∀ᶠ x in 𝓝 (onCol p), H.safe 2 m h (keepSpin L.f x)

variable {p : Plane}

namespace Shot
variable {H : Harbor} {L : Leg} (s : Shot m D M h H L p)
include s

private theorem escape :
    ∀ᶠ x in 𝓝 (onCol p),
      ∃ θ, Escape D.split m h (m.middle M h x) .future
        (escapeSpeed D.split m h (L.f x).2.1) (reduced θ x.1 (L.f x).1) := by
  filter_upwards [s.safe, s.leg.hop] with x u a
  have e := s.wave.escape u .future
  rw [s.split] at e
  exact ⟨_, escape_back a e⟩

private theorem report :
    ∀ᶠ x in 𝓝 (onCol p), Reads m D h (m.middle M h x) x.1 (L.f x).1 :=
  s.escape.mono fun _ ⟨_, e⟩ => ⟨_, _, e⟩

private theorem eq :
    shade m D M h =ᶠ[𝓝 (onCol p)] fun x => ((L.f x).1, 0) :=
  s.report.mono fun _ e => shade_eq e

private theorem odd_eq : outgoing m D M h p = odd L.f p := by
  unfold outgoing
  rw [odd_congr s.eq]
  apply act_ext
  intro v
  have d := s.leg.diff
  rw [act_odd (by cd [d]), act_odd d]
  fd [d]

private theorem slice :
    SliceAt ∞ m h (portForm 2) (shore H m h) (onCol (L.even p)) :=
  H.slice (s.leg.keep ▸ s.safe.self_of_nhds) _

private theorem good (mid : MiddleSpec) (hm : m.Pos) (hp : 0 < p.1) :
    GoodShade m D M h p where
  smooth := CAt.congr_of_eventuallyEq (by cd [s.leg.smooth]) s.eq
  reports := s.report.mono fun _ e => by rw [shade_eq e]; exact e
  col := by
    filter_upwards [onCol.continuous.continuousAt.eventually s.eq, s.leg.collinear]
      with x e c
    rw [e, c]; rfl
  special := by
    rw [s.odd_eq]
    exact s.leg.special (mid.slice hm M h 0 hp) s.slice

end Shot

theorem good_shade (S : ShoreSpec) (mid : MiddleSpec) (hm : m.Pos)
    (g : Hyper m D M h p) : GoodShade m D M h p := by
  obtain ⟨H, L, hs, w, -, e⟩ := S.hyper hm g
  obtain ⟨l, s, _⟩ := e.self_of_nhds
  exact Shot.good ⟨hs, w, l, s⟩ mid hm g.pos

private theorem terminal (S : ShoreSpec) (mid : MiddleSpec) (hm : m.Pos)
    (g : Hyper m D M (1 / 2) p) :
    ∃ f, Terminal m D M (m.middle M (1 / 2)) (outgoing m D M (1 / 2)) p f := by
  obtain ⟨H, L, hs, w, a, e⟩ := S.hyper hm g
  have ev := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually e
  obtain ⟨l, u, _⟩ := ev.self_of_nhds
  have s : Shot m D M _ H (L (1 / 2)) p := ⟨hs, w, l, u⟩
  refine ⟨_, ?_, l.collinear, ev.mono fun _ t => t.2.2, ?_,
    l.preserves (mid.slice hm _ _ _ g.pos) s.slice, l.reflection, ?_⟩
  · exact a.comp (analyticAt_const.prod analyticAt_id)
  · exact ev.mono fun _ t => (Shot.odd_eq ⟨hs, w, t.1, t.2.1⟩).symm
  · filter_upwards [s.escape] with x e
    obtain ⟨_, e⟩ := e
    have t := e.speed.pow 2
    rw [escapeSpeed, Real.sq_sqrt (by positivity), add_comm, show (2 : ℝ) * (1 / 2) = 1 by vector] at t
    exact t

private theorem analytic (S : ShoreSpec) (hm : m.Pos) (g : Hyper m D M h p) :
    AnalyticAt ℝ (Function.uncurry (action m D M)) (h, p) ∧
    AnalyticAt ℝ (Function.uncurry (outgoing m D M)) (h, p) := by
  obtain ⟨H, L, hs, w, a, e⟩ := S.hyper hm g
  constructor
  · have atLeg : AnalyticAt ℝ
        (fun x : ℝ × Plane => ((L x.1).f (onCol x.2)).2.1) (h, p) := by cd [a]
    exact atLeg.congr (e.mono fun _ t => t.2.2)
  · have joint : AnalyticAt ℝ
        (Function.uncurry (fun x : ℝ × Plane => (L x.1).f)) ((h, p), onCol p) :=
      by unfold Function.uncurry; cd [a]
    exact (analytic_odd_param (a := Prod.snd) joint analyticAt_snd).congr
      (e.mono fun _ t => (Shot.odd_eq ⟨hs, w, t.1, t.2.1⟩).symm)

/-! ## Scaling transports -/

private def inflate (σ : ℝ) (p : Plane) := (σ * p.1, p.2)

private def grow (σ : ℝ) (x : JSect) : JSect :=
  (σ * x.1, (x.2.1.1, σ * x.2.1.2), σ * x.2.2.1, x.2.2.2)

private theorem grow_col (σ p) : grow σ (onCol p) = onCol (inflate σ p) := by
  rw [grow, onCol_apply, onCol_apply, inflate]
  vector

private theorem grow_diff (σ x) : DifferentiableAt ℝ (grow σ) x := by
  unfold grow; cd

private theorem grow_odd {σ : ℝ} (hs : 0 < σ) (p) :
    oddD (grow σ) p = σ • stretch (σ ^ 2) := by
  apply act_ext
  rintro ⟨j, x, y⟩
  rw [map_smul, smul_apply, act_stretch, Real.sqrt_sq hs.le,
    act_oddD, inclOdd_apply, projOdd_apply]
  unfold grow
  fd
  vector [hs]

private theorem shade_grow {σ : ℝ} (hm : m.Pos) (hs : 0 < σ)
    (g : GoodShade m D M h p)
    (g' : GoodShade m D M (h / σ ^ 2) (inflate σ p)) :
    keepSpin (shade m D M (h / σ ^ 2)) ∘ grow σ =ᶠ[𝓝 (onCol p)]
      grow σ ∘ keepSpin (shade m D M h) := by
  have t : Tendsto (grow σ) (𝓝 (onCol p)) (𝓝 (onCol (inflate σ p))) := by
    rw [← grow_col]; exact (grow_diff ..).continuousAt
  filter_upwards [g.reports, t.eventually g'.reports] with x e e'
  have mscale : m.middle M (h / σ ^ 2) (grow σ x) = _ := m.middle_scale hm _ _ _ _ hs
  rw [mscale] at e'
  exact Prod.ext rfl (Prod.ext (reads_scale hs e e') (Prod.ext (mul_zero σ).symm rfl))

private theorem outgoing_scale {σ : ℝ} (hm : m.Pos) (hs : 0 < σ)
    (g : GoodShade m D M h p)
    (g' : GoodShade m D M (h / σ ^ 2) (inflate σ p)) :
    outgoing m D M (h / σ ^ 2) (inflate σ p) = adj (stretch (σ ^ 2)) (outgoing m D M h p) := by
  have d := diff_keepSpin (g.smooth.differentiableAt (by decide))
  have d' := diff_keepSpin (g'.smooth.differentiableAt (by decide))
  have zero : keepSpin (shade m D M h) (onCol p) = onCol 0 :=
    Prod.ext rfl g.col.self_of_nhds
  have e := oddD_congr (shade_grow hm hs g g')
  rw [oddD_comp (grow_diff ..) (grow_col ..) d'
        (g'.col.mono fun _ h => Prod.ext rfl (congrArg Prod.fst h)),
      oddD_comp d zero (grow_diff ..)
        (.of_forall fun _ => by rw [grow_col]; rfl),
      grow_odd hs, grow_odd hs, mul_smul_comm, smul_mul_assoc] at e
  have eq := smul_right_injective _ hs.ne' e
  rw [adj_apply, outgoing, outgoing, odd, odd, ← eq, mul_assoc, (stretch_unit (sq_pos_of_pos hs)).mul_inv,
    mul_one]

private theorem leg_scale (S : ShoreSpec) (mid : MiddleSpec) (hm : m.Pos)
    (g : Hyper m D M h p) {σ : ℝ} (hs : 0 < σ) :
    Hyper m D M (h / σ ^ 2) (inflate σ p) ∧
    action m D M (h / σ ^ 2) (inflate σ p) = σ * action m D M h p ∧
    outgoing m D M (h / σ ^ 2) (inflate σ p) = adj (stretch (σ ^ 2)) (outgoing m D M h p) := by
  have r : rad m (inflate σ p) = σ * rad m p := by unfold rad inflate; vector
  have e : start m M (h / σ ^ 2) (inflate σ p) = start m M h p := by
    unfold start; rw [r, mul_pow, ← mul_assoc,
      div_mul_cancel₀ _ (sq_pos_of_pos hs).ne']; rfl
  have g' : Hyper m D M (h / σ ^ 2) (inflate σ p) :=
    ⟨mul_pos hs g.pos, by rw [e]; exact g.hyper⟩
  refine ⟨g', ?_, outgoing_scale hm hs (good_shade S mid hm g) (good_shade S mid hm g')⟩
  have v : m.speed D (σ * rad m p) (start m M h p) =
      m.speed D (rad m p) (start m M h p) / σ := by
    unfold Wedge.speed; vector
  unfold action
  rw [e, r, v, div_pow, ← mul_div_assoc, ← sub_div, Real.sqrt_div' _ (sq_nonneg _),
      Real.sqrt_sq hs.le]
  vector

/-! ## Atlas -/

/-- Vertices: past and future actions. Edge transport: past end to future end.
Atlas domain: both ends hyperbolic to D (no gate code restriction). -/
def atlas (m : Wedge) (D M : Wall) : Atlas where
  dom := domain m D M
  vert h p := (action m D M h (reverse p), action m D M h p)
  tran h p := outgoing m D M h p * (incoming m D M h p)⁻¹

variable (S : ShoreSpec) (mid : MiddleSpec) (hm : m.Pos)
include S mid hm

private theorem incoming_special (g : Hyper m D M h (reverse p)) :
    Special (incoming m D M h p) :=
  reversal_special (good_shade S mid hm g).special

private theorem atlas_scale (g : (h, p) ∈ domain m D M)
    {σ : ℝ} (hs : 0 < σ) :
    (h / σ ^ 2, inflate σ p) ∈ domain m D M ∧
    (atlas m D M).vert (h / σ ^ 2) (inflate σ p) = σ • (atlas m D M).vert h p ∧
    (atlas m D M).tran (h / σ ^ 2) (inflate σ p) =
      adj (stretch (σ ^ 2)) ((atlas m D M).tran h p) := by
  obtain ⟨g₁, v₁, o₁⟩ := leg_scale S mid hm g.1 hs
  obtain ⟨g₂, v₂, o₂⟩ := leg_scale S mid hm g.2 hs
  refine ⟨⟨g₁, g₂⟩, Prod.ext v₁ v₂, ?_⟩
  dsimp only [atlas, incoming]
  have u := stretch_unit (sq_pos_of_pos hs)
  rw [o₂, show reverse (inflate σ p) = inflate σ (reverse p) by rfl,
    o₁, u.adj_product, adj_inverse u, ← adj_mul, commute, adj_mul]

omit mid in
private theorem incoming_analytic (g : Hyper m D M h (reverse p)) :
    AnalyticAt ℝ (fun x : ℝ × Plane => action m D M x.1 (reverse x.2)) (h, p) ∧
    AnalyticAt ℝ (Function.uncurry (incoming m D M)) (h, p) := by
  constructor
  · cd [(analytic S hm g).1, smooth_reverse]
  · unfold Function.uncurry incoming
    have a : AnalyticAt ℝ (fun x : ℝ × Plane => outgoing m D M x.1 (reverse x.2)) (h, p) := by
      cd [(analytic S hm g).2, smooth_reverse]
    exact ((adj N).analyticAt _).comp a

theorem isAtlas (tail : TailSpec) (D M) : IsAtlas (atlas m D M) where
  isOpen := isOpen_domain hm tail
  special g := (good_shade S mid hm g.2).special.mul (incoming_special S mid hm g.1).inv
  scale g ρ hp := by
    have h := atlas_scale S mid hm g (Real.sqrt_pos.mpr hp)
    rw [Real.sq_sqrt hp.le] at h
    exact h
  vert := by
    rintro ⟨h, p⟩ g
    exact (incoming_analytic S hm g.1).1.prod (analytic S hm g.2).1
  tran := by
    rintro ⟨h, p⟩ g
    exact (analytic S hm g.2).2.mul ((incoming_special S mid hm g.1).unit.analytic.comp_of_eq
      (incoming_analytic S hm g.1).2 rfl)

omit S mid hm in
private theorem at_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × Plane → F} (hf : AnalyticAt ℝ f (h, p)) :
    AnalyticAt ℝ (fun x => f (h, x)) p := hf.comp (analyticAt_const.prod analyticAt_id)

theorem hinge (c : ∃ t f, Crossing m D M (atlas m D M) h p t f) :
    Hinge m D M (m.middle M (1 / 2)) (atlas m D M) h p := by
  refine ⟨fun _ => Iff.rfl, fun _ => rfl, c, incoming m D M (1 / 2), outgoing m D M (1 / 2),
    ?_, ?_, fun g => terminal S mid hm g, fun _ => rfl⟩
  · intro q g
    have a := incoming_analytic S hm g
    exact ⟨at_slice a.1, at_slice a.2, incoming_special S mid hm g⟩
  · intro q g
    have a := analytic S hm g
    exact ⟨at_slice a.1, at_slice a.2, (good_shade S mid hm g).special⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Wave

/-!
# Passage surface at a symmetric gate

From a leg to the shore at a symmetric double gate, make a smooth
surface of local passage data, with parameters still the arbitrary
middle launch plane points near that gate.

If reparametrized smoothly by inlet and outlet bindings in any
subpatch, this gives valid physical passages. To verify this we compose
the reversed inverse leg with the forward one; at the collinear points
the yaw is zero, and positivity of the time is open.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Surface

open Hol Wave Euler Triple Set Filter
open scoped Topology ContDiff Matrix.Norms.Operator FastNormed FastBox

variable (L K : Leg)

def entry (q : Plane) := reverse (L.even (reverse q))

def labels (q : Plane) := ((entry L q).1, (L.even q).1)

/-- Phases and odd transport of the composed passage. -/
def data (q : Plane) : Plane × Mat :=
  (((entry L q).2, (L.even q).2),
    odd L.f q * adj N (odd K.f (L.even (reverse q))))

private def toMid (x : JSect) := flipJ (keepSpin K.f (flipJ x))

private def journey (x : JSect) := L.f (toMid K x)

private def fee (x : JSect) :=
  (-(K.fee (flipJ x)).1, (K.fee (flipJ x)).2) + L.fee (toMid K x)

private theorem flipJ_flipJ (x : JSect) : flipJ (flipJ x) = x := by
  simp only [flipJ, neg_neg]

private theorem flipJ_entry (p) :
    flipJ (onCol (entry L p)) = onCol (L.even (reverse p)) := by
  rw [flipJ_col, entry, reverse_reverse]

private theorem keep_journey :
    keepSpin (journey L K) = keepSpin L.f ∘ toMid K := by
  funext x
  exact Prod.ext (neg_neg x.1).symm rfl

variable {L K}
variable {m : Wedge} {D M : Wall} {h : ℝ} {H : Harbor}

section
variable {A : Deck} {p : Plane}
  (l : ToShore m h A H L K p) (r : ToShore m h A H L K (reverse p))

include r

private theorem halfHit :
    keepSpin K.f (onCol (L.even (reverse p))) = onCol (reverse p) := by
  rw [r.back.keep, r.back_even.1]

private theorem hit : toMid K (onCol (entry L p)) = onCol p := by
  rw [toMid, flipJ_entry, halfHit r, flipJ_col, reverse_reverse]

private theorem mid_c : CAt ∞ (toMid K) (onCol (entry L p)) :=
  (flipJ_smooth _).comp _ (r.back.spin.pre (flipJ_smooth _) (flipJ_entry L p))

include l

private theorem smooth : CAt ∞ (journey L K) (onCol (entry L p)) :=
  l.leg.smooth.pre (mid_c r) (hit r)

private theorem smooth_fee : CAt ∞ (fee L K) (onCol (entry L p)) := by
  have a := r.back.smoothFee.pre (flipJ_smooth _) (flipJ_entry L p)
  exact (a.fst.neg.prodMk a.snd).add (l.leg.smoothFee.pre (mid_c r) (hit r))

private theorem odd_journey :
    odd (journey L K) (entry L p) = (data L K p).2 := by
  rw [odd, keep_journey, oddD_comp ((mid_c r).differentiableAt (by decide)) (hit r)
    (diff_keepSpin l.leg.diff)
    (l.leg.collinear.mono fun _ e => Prod.ext rfl e)]
  have c : DifferentiableAt ℝ (keepSpin K.f ∘ flipJ) (onCol (entry L p)) :=
    (r.back.spin.pre (flipJ_smooth _) (flipJ_entry L p)).differentiableAt (by decide)
  have e : (keepSpin K.f ∘ flipJ) (onCol (entry L p)) = onCol (reverse p) := by
    rw [Function.comp_apply, flipJ_entry, halfHit r]
  have f (x) := (flipJ_smooth x).differentiableAt (by decide)
  rw [show toMid K = flipJ ∘ (keepSpin K.f ∘ flipJ) from rfl,
    oddD_comp c e (f _) (.of_forall fun _ => by rw [flipJ_col]; rfl),
    oddD_comp (f _) (flipJ_entry L p) (diff_keepSpin r.back.diff)
      (r.back.collinear.mono fun _ e => Prod.ext rfl e),
    flipJ_odd, flipJ_odd]
  dsimp only [data]
  rw [adj_apply, N_inv, mul_assoc N]
  rfl

private theorem journey_col : journey L K (onCol (entry L p)) = (0, L.even p) := by
  rw [journey, hit r]
  exact l.leg.col

private theorem fee_col :
    fee L K (onCol (entry L p)) = (L.time (reverse p) + L.time p, 0) := by
  rw [fee, flipJ_entry, hit r]
  refine Prod.ext ?_ ?_
  · change -K.time (L.even (reverse p)) + _ = _
    rw [r.back_even.2, neg_neg]; rfl
  · rw [Prod.snd_add]
    exact (congrArg₂ (· + ·) r.back.yaw.self_of_nhds l.leg.yaw.self_of_nhds).trans (zero_add _)

omit l r in
theorem cAt_odd {f : JSect → Sect} (hf : CAt ∞ f (onCol p)) : CAt ∞ (odd f) p :=
  (onCol.continuous.continuousAt.eventually hf.ev).mono fun _ d => contDiff_odd d (by simp)

theorem smooth_data : CAt ∞ (data L K) p := by
  have ca : CAt ∞ (adj N) (odd K.f (L.even (reverse p))) :=
    ContDiff.cAt (adj N).contDiff
  have rev : CAt ∞ reverse p := ContDiff.cAt (smooth_reverse.of_le le_top)
  have a := r.leg.even.comp _ rev
  have b : CAt ∞ (entry L) p :=
    (ContDiff.cAt (smooth_reverse.of_le le_top)).comp _ a
  exact (b.snd.prodMk l.leg.even.snd).prodMk
    ((cAt_odd l.leg.smooth).mul (ca.pre ((cAt_odd r.back.smooth).pre a rfl) rfl))

end

structure Ready (m : Wedge) (M : Wall) (h : ℝ) (H : Harbor)
    (L K : Leg) (p : Plane) : Prop where
  left : ToShore m h (m.middle M h) H L K p
  right : ToShore m h (m.middle M h) H L K (reverse p)
  pos : 0 < p.1
  time : 0 < L.time (reverse p) + L.time p

variable {p : Plane}

theorem Ready.eventually (g : Ready m M h H L K p) :
    ∀ᶠ q in 𝓝 p, Ready m M h H L K q := by
  have rev := smooth_reverse.continuous.continuousAt (x := p)
  filter_upwards [g.left.eventually, rev.eventually g.right.eventually,
    continuousAt_fst.eventually (lt_mem_nhds g.pos),
    ((g.right.leg.time.continuousAt.comp rev).add g.left.leg.time.continuousAt).eventually
      (lt_mem_nhds g.time)] with q a b c d
  exact ⟨a, b, c, d⟩

private theorem safe (g : Ready m M h H L K p) :
    ∀ᶠ x in 𝓝 (onCol (entry L p)), H.safe 2 m h x := by
  have c : H.safe 2 m h (flipJ (onCol (entry L p))) := by
    rw [flipJ_entry]; exact g.right.safeCol
  have b : H.safe 2 m h (onCol (entry L p)) := by
    rw [← flipJ_flipJ (onCol (entry L p)), flipJ_port]
    exact H.safe_rev c
  exact (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
    ((H.isOpen_safe 2).eventually_mem (x := (m, h, onCol (entry L p))) b)

private theorem middle_half (mid : MiddleSpec) (hm : m.Pos)
    (g : Ready m M h H L K p) :
    ∀ᶠ x in 𝓝 (onCol (entry L p)),
      Hop m h (H.shore 2 .past m h x) (m.middle M h (toMid K x))
        (-(K.fee (flipJ x)).1, (K.fee (flipJ x)).2) := by
  have t := (flipJ_smooth _).arrive (flipJ_entry L p)
  have b := (mid_c g.right).arrive (hit g.right)
  filter_upwards [safe g, t.eventually g.right.back.hop,
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds b)).eventually
      (mid.valid hm M h 0 p g.pos)] with x safe back valid
  have shore_eq :
      shore H m h (flipJ x) = revR 2 (H.shore 2 .past m h x) := by
    rw [flipJ_port]
    exact H.shore_rev safe .past
  have mid_eq : m.middle M h (keepSpin K.f (flipJ x)) =
      revR 2 (m.middle M h (toMid K x)) := by
    conv_lhs => rw [← flipJ_flipJ (keepSpin K.f (flipJ x)), flipJ_middle]
    exact mid.rev valid
  change Hop m h _ _ _ at back
  rw [shore_eq, mid_eq] at back
  have e := (back.rev hm (.inl rfl)).symm hm (.inl rfl)
  simpa only [revR_revR, show ∀ a b : ℝ, -(a, b) = (-a, -b) from fun _ _ => rfl, neg_neg] using e

private theorem journey_flow (mid : MiddleSpec) (hm : m.Pos)
    (g : Ready m M h H L K p) :
    ∀ᶠ x in 𝓝 (onCol (entry L p)),
      H.safe 2 m h x ∧ H.safe 2 m h (keepSpin (journey L K) x) ∧
      ContinuousAt (fee L K) x ∧
      Hop m h (H.shore 2 .past m h x)
        (H.shore 2 .future m h (keepSpin (journey L K) x)) (fee L K x) ∧
      0 < (fee L K x).1 := by
  have b := (mid_c g.right).arrive (hit g.right)
  have c := smooth_fee g.left g.right
  have pos : 0 < (fee L K (onCol (entry L p))).1 := by
    rw [fee_col g.left g.right]; exact g.time
  filter_upwards [middle_half mid hm g, safe g, b.eventually g.left.safe,
    b.eventually g.left.leg.hop, c.ev, c.fst.continuousAt.eventually (lt_mem_nhds pos)]
    with x left hx hy right sm pos
  rw [keep_journey]
  change ContDiffAt ℝ ∞ (fee L K) x at sm
  change Hop m h _ _ _ at right
  exact ⟨hx, hy, sm.continuousAt, left.trans right hm (.inl rfl), pos⟩

/-- A parametrization by the two binding labels gives a valid passage germ at the dock. -/
theorem valid (mid : MiddleSpec) (hm : m.Pos)
    {T : Plane → Plane} {z : Plane} (g : Ready m M h H L K (T z))
    (a : CAt ∞ T z)
    (lab : ∀ᶠ u in 𝓝 z, labels L (T u) = u) :
    (dock H m h).valid (data L K ∘ T) z := by
  have t : ∀ᶠ u in 𝓝 z,
      inlet (data L K ∘ T) u = entry L (T u) ∧
      outlet (data L K ∘ T) u = L.even (T u) ∧
      Ready m M h H L K (T u) := by
    filter_upwards [lab, a.continuousAt.eventually g.eventually] with u e r
    have b := congrArg Prod.fst e.symm
    have c := congrArg Prod.snd e.symm
    exact ⟨Prod.ext b rfl, Prod.ext c rfl, r⟩
  refine ⟨journey L K, fee L K, ⟨?_, ((smooth_data g.left g.right).comp z a).ev, ?_⟩, ?_, ?_⟩
  · rw [t.self_of_nhds.1]
    exact (smooth g.left g.right).ev
  · filter_upwards [t] with u h
    obtain ⟨e, f, r⟩ := h
    rw [e, f]
    exact ⟨journey_col r.left r.right, odd_journey r.left r.right⟩
  · rw [t.self_of_nhds.1]
    exact journey_flow mid hm g
  · filter_upwards [t] with u h
    obtain ⟨e, _, r⟩ := h
    rw [e, fee_col r.left r.right]

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Surface
