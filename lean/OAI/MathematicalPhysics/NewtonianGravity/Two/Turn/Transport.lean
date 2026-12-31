module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.LinearSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.LegSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom.Profiles
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom.Projection
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Triple
import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
open Triple Real Set Filter Transmission
open Euler hiding State

/-! ## The normalized ODE -/

def Solves (ν : ℝ) (v r : ℝ → ℝ) (z : ℝ → State) : Prop :=
  ∀ t, HasDerivAt z (rhs ν (v t) (r t) (z t)) t

def Transfer (ν : ℝ) (v r : ℝ → ℝ) (a t : ℝ) (x y : State) : Prop :=
  ∃ z, Solves ν v r z ∧ z a = x ∧ z t = y

private lemma gen_add (k v : ℝ) (x y : Pair) :
    gen k v (x+y) = gen k v x + gen k v y := by
  simp only [gen, Prod.fst_add, Prod.snd_add, mul_add]
  exact Prod.ext (add_add_add_comm ..) (add_add_add_comm ..)

private lemma gen_smul (k v c : ℝ) (x : Pair) :
    gen k v (c • x) = c • gen k v x := by
  apply Prod.ext <;>
    simp only [gen, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> est

private lemma rhs_add (ν v r : ℝ) (x y : State) :
    rhs ν v r (x+y) = rhs ν v r x + rhs ν v r y := by
  simp only [rhs, Prod.fst_add, Prod.snd_add, gen_add, smul_add]
  exact Prod.ext (Prod.ext (add_sub_add_comm ..) rfl) (add_add_add_comm ..)

private lemma rhs_smul (ν v r c : ℝ) (x : State) :
    rhs ν v r (c • x) = c • rhs ν v r x := by
  simp only [rhs, Prod.smul_fst, Prod.smul_snd, gen_smul, smul_comm (2*r) c,
    ← smul_sub, ← smul_add]
  rfl

private def rhsL (ν v r : ℝ) : State →L[ℝ] State :=
  LinearMap.toContinuousLinearMap
    { toFun := rhs ν v r
      map_add' := rhs_add ν v r
      map_smul' := rhs_smul ν v r }

variable {ν : ℝ} {v r : ℝ → ℝ} {z w : ℝ → State} {a t : ℝ}

private lemma rhsL_cont (ν : ℝ) (hv : Continuous v) (hr : Continuous r) :
    Continuous (fun t => rhsL ν (v t) (r t)) := by
  have hc := hv.const_mul (3/2)
  have hg (k : ℝ) (x : Pair) : Continuous (fun t => gen k (v t) x) :=
    ((hc.neg.mul continuous_const).add continuous_const).prodMk
      (continuous_const.add (hc.mul continuous_const))
  have hs (x : Pair) := (hr.const_mul 2).smul (continuous_const (y := x))
  refine continuous_clm_apply.2 fun z => ?_
  change Continuous (fun t => rhs ν (v t) (r t) z)
  exact (((hg _ _).sub (hs _)).prodMk (hg _ _)).prodMk ((hg _ _).add (hs _))

private lemma linear_unique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : ℝ → X →L[ℝ] X} (hc : Continuous A) {f g : ℝ → X}
    (hf : ∀ t, HasDerivAt f (A t (f t)) t)
    (hg : ∀ t, HasDerivAt g (A t (g t)) t) (he : f a = g a) : f = g := by
  funext t
  obtain ⟨p, hp⟩ := exists_lt (min a t)
  obtain ⟨q, hq⟩ := exists_gt (max a t)
  obtain ⟨C, hC⟩ := isCompact_Icc (a := p) (b := q) |>.exists_bound_of_continuousOn hc.continuousOn
  have h x (hx : x ∈ Ioo p q) : LipschitzOnWith C.toNNReal (A x) univ :=
    ((A x).lipschitzWith.weaken (by
      simpa using Real.toNNReal_le_toNNReal (hC x (Ioo_subset_Icc_self hx)))).lipschitzOnWith
  obtain ⟨pa, pt⟩ := lt_min_iff.mp hp
  obtain ⟨qa, qt⟩ := max_lt_iff.mp hq
  exact ODE_solution_unique_of_mem_Ioo h ⟨pa, qa⟩
    (fun x _ => ⟨hf x, trivial⟩) (fun x _ => ⟨hg x, trivial⟩) he ⟨pt, qt⟩

lemma Solves.unique (hv : Continuous v) (hr : Continuous r)
    (hz : Solves ν v r z) (hw : Solves ν v r w) (he : z a = w a) : z = w :=
  linear_unique (rhsL_cont ν hv hr) hz hw he

lemma Solves.add (hz : Solves ν v r z) (hw : Solves ν v r w) :
    Solves ν v r (fun t => z t + w t) :=
  fun t => ((hz t).add (hw t)).congr_deriv (rhs_add ..).symm

lemma Solves.smul (hz : Solves ν v r z) (c : ℝ) : Solves ν v r (fun t => c • z t) :=
  fun t => ((hz t).const_smul c).congr_deriv (rhs_smul ..).symm

variable {x x' y y' : State}

lemma Transfer.symm (h : Transfer ν v r a t x y) : Transfer ν v r t a y x :=
  let ⟨_, hz, ha, ht⟩ := h
  ⟨_, hz, ht, ha⟩

lemma Transfer.smul (h : Transfer ν v r a t x y) (c : ℝ) :
    Transfer ν v r a t (c • x) (c • y) := by
  obtain ⟨_, hz, rfl, rfl⟩ := h
  exact ⟨_, hz.smul c, rfl, rfl⟩

lemma Transfer.add (h : Transfer ν v r a t x y) (h' : Transfer ν v r a t x' y') :
    Transfer ν v r a t (x+x') (y+y') := by
  obtain ⟨_, hz, rfl, rfl⟩ := h
  obtain ⟨_, hw, rfl, rfl⟩ := h'
  exact ⟨_, hz.add hw, rfl, rfl⟩

lemma Transfer.follow (hv : Continuous v) (hr : Continuous r)
    (h : Transfer ν v r a t x y) (hz : Solves ν v r z) (he : z a = x) :
    z t = y := by
  obtain ⟨w, hw, rfl, rfl⟩ := h
  rw [hz.unique hv hr hw he]

lemma Transfer.unique (hv : Continuous v) (hr : Continuous r)
    (h : Transfer ν v r a t x y) (h' : Transfer ν v r a t x y') : y = y' := by
  obtain ⟨_, hz, rfl, rfl⟩ := h
  exact h'.follow hv hr hz rfl

lemma linear_of_transfer (hv : Continuous v) (hr : Continuous r)
    {F : State → State} (h : ∀ x, Transfer ν v r a t x (F x)) :
    IsLinearMap ℝ F where
  map_add x y := (h _).unique hv hr ((h x).add (h y))
  map_smul c x := (h _).unique hv hr ((h x).smul c)

/-! ## Normalization of ports -/

/-- Multiply velocity coordinate. -/
@[no_expose] def velocity (b : ℝ) : Pair →L[ℝ] Pair :=
  (ContinuousLinearMap.fst ..).prod (b • ContinuousLinearMap.snd ..)

lemma velocity_apply (b : ℝ) (z : Pair) : velocity b z = (z.1, b * z.2) := by
  exact Eq.refl _

lemma velocity_cancel {b : ℝ} (hb : b ≠ 0) (z : Pair) :
    velocity b (velocity b⁻¹ z) = z := by
  rw [velocity_apply, velocity_apply]
  exact Prod.ext rfl (mul_inv_cancel_left₀ hb _)

lemma velocity_cancel' {b : ℝ} (hb : b ≠ 0) (z : Pair) :
    velocity b⁻¹ (velocity b z) = z := by
  simpa only [inv_inv] using velocity_cancel (inv_ne_zero hb) z

def bendD (b : ℝ) : Center 3 →L[ℝ] Center 3 :=
  (velocity b).prodMap (velocity b)

/-- From normalized to port units. -/
def raw (b : ℝ) : State →L[ℝ] Port 3 :=
  (bendD b).prodMap (velocity b)

/-- From ports to normalized, not including √ρ. -/
def normalized (b : ℝ) : Port 3 →L[ℝ] State := raw b⁻¹

variable {b : ℝ}

lemma raw_normalized (hb : b ≠ 0) (x) : raw b (normalized b x) = x :=
  Prod.ext (Prod.ext (velocity_cancel hb _) (velocity_cancel hb _)) (velocity_cancel hb _)

lemma normalized_raw (hb : b ≠ 0) (x) : normalized b (raw b x) = x :=
  Prod.ext (Prod.ext (velocity_cancel' hb _) (velocity_cancel' hb _)) (velocity_cancel' hb _)

/-! ## Vertical test -/

section
open Hom Geographic

private lemma iso_plane : IsIso planeIncl := norm_planeIncl

private lemma yaw_plane (θ) (x) :
    plane planeIncl θ x = azimuth 3 θ (planeIncl x) :=
  (azimuth_planeIncl θ x).symm

private lemma cart_real : cart 1 = axis 2 0 := by
  ext i
  rw [axis_apply]
  fin_cases i
  · exact cart_zero 1
  · exact cart_one 1

private lemma cart_imag : cart Complex.I = axis 2 1 := by
  ext i
  rw [axis_apply]
  fin_cases i
  · exact cart_zero _
  · exact cart_one _

private lemma exists_meridian (θ : ℝ) :
    ∃ i : Lift 3, IsIso i ∧
      i (axis 2 0) = plane planeIncl θ (axis 2 0) ∧ i (axis 2 1) = axis 3 2 := by
  let e := Equiv.swap (1 : Fin 3) 2
  let F : V 3 ≃ₗᵢ[ℝ] V 3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let g := F.toLinearIsometry.toContinuousLinearMap
  have hg (i : Fin 3) : g (axis 3 i) = axis 3 (e i) := by
    rw [axis_fin, axis_fin]
    exact LinearIsometryEquiv.piLpCongrLeft_single _ _ _
  refine ⟨(azimuth 3 θ).comp (g.comp planeIncl),
    fun x => ((isRot_azimuth (.inr rfl) θ).norm_map _).trans
      ((F.norm_map _).trans (norm_planeIncl x)), ?_, ?_⟩
  · rw [yaw_plane]
    simp only [ContinuousLinearMap.comp_apply, planeIncl_axis_zero]
    exact congrArg (azimuth 3 θ) (hg 0)
  · simp only [ContinuousLinearMap.comp_apply, planeIncl_axis_one]
    have h1 : g (axis 3 1) = axis 3 2 := hg 1
    rw [h1, azimuth_axis_two]

private def northTest (m : Wedge) : Q 3 := Space.push m (0, axis 3 2)

variable {m : Wedge} {P : Track} {h j : ℝ}

section
variable (g : Space.Good m)
include g

private lemma pair_probe (u : V 3) (q : Q 3) :
    pairing 3 (Space.push m (0, u)) q = inner ℝ u (Space.pull m q).2 := by
  rw [pairing_comm, g.pairing_push, pairing_comm, pairing_apply, inner_zero_left, zero_add]

private lemma basis_x (i : Lift 3) (x : ℂ) :
    basis m.frame i (x, 0) = Space.push m (i (cart x), 0) := by
  refine (g.push_plane i (x, 0)).symm.trans ?_
  rw [cartQ_apply, mapQ_apply]
  dsimp only
  rw [map_zero, map_zero]

private lemma basis_y (i : Lift 3) (x : ℂ) :
    basis m.frame i (0, x) = Space.push m (0, i (cart x)) := by
  refine (g.push_plane i (0, x)).symm.trans ?_
  rw [cartQ_apply, mapQ_apply]
  dsimp only
  rw [map_zero, map_zero]

private lemma test_vertical (ho : m.frame.Good) (C : P.Complete m.frame.b h j) (a t) :
    P.Test m.frame planeIncl a t m.frame.k₂ (northTest m) := by
  obtain ⟨i, hi, hx, hy⟩ := exists_meridian (P.fee m.frame.b a t).2
  have he : basis m.frame i (1, 0) = P.E m.frame planeIncl a t := by
    rw [Track.E, basis_x g, basis_x g, cart_real, hx]
    rfl
  have hb : basis m.frame i (0, Complex.I) = northTest m := by
    rw [basis_y g, cart_imag, hy]
    rfl
  rw [← hb]
  refine (C.reg t).test_of_basis ho iso_plane hi (Track.mat_imag _) he ?_
  rw [Track.F, basis_x g, basis_y g, pair_probe g, g.pull_push]
  exact inner_zero_right _

end

/-! ## Project and read all three modes -/

private def proj (P : Track) (m : Wedge) (a t : ℝ) (x : Pt 3) : State :=
  let z := P.projectW m.frame planeIncl a t x
  ((z.1, P.proj m.frame.b t (northTest m) x), z.2)

private lemma east_gen (m : Wedge) (v) :
    Hom.gen m.frame.k₂ v = Transmission.gen (-m.nu) v := by
  funext z
  rw [Hom.gen, m.frame_k₂, show 1 - m.nu - 1 = -m.nu by est]
  rfl

private lemma long_gen (m : Wedge) (v) :
    Hom.gen m.frame.k₁ v = Transmission.gen (2*m.nu) v := by
  funext z
  rw [Hom.gen, m.frame_k₁, add_sub_cancel_left]
  rfl

section
variable (g : Space.Good m) (ho : m.frame.Good) (C : P.Complete m.frame.b h j)
include g ho C

private lemma proj_solves {u : ℝ → Pt 3} (H : P.Variation m.frame planeIncl a u) :
    Solves m.nu P.V P.S (fun t => proj P m a t (u t)) := by
  intro t
  have d₁ := Track.projectW_solution C ho iso_plane H t
  have hconst : HasDerivAt (fun _ => northTest m) ((0 : ℝ) • northTest m) t := by
    rw [zero_smul]; exact hasDerivAt_const t _
  have d₂ := H.d_proj C ho iso_plane (test_vertical g ho C a t) hconst
  rw [coupled, east_gen, long_gen] at d₁
  rw [east_gen, zero_smul, add_zero] at d₂
  exact (d₁.fst.prodMk d₂).prodMk d₁.snd

variable {ρ : ℝ}

omit g ho C in
private lemma weighted_eq (b ρ : ℝ) (x : Pair) :
    weighted b ρ x = √ρ • velocity b⁻¹ x := by
  rw [weighted, normPair, velocity_apply, div_eq_inv_mul]

omit g ho C in
private def ReadsPort (P : Track) (m : Wedge) (a t ρ : ℝ) (x : Pt 3) (z : Port 3) : Prop :=
  Reads ρ (P.realTest m.frame planeIncl a t) x z.2 ∧
  Reads ρ (P.imagTest m.frame planeIncl a t) x z.1.1 ∧
  Reads ρ (northTest m) x z.1.2

private lemma proj_end {x v : Pt 3} {r : ℝ} {z : Port 3}
    (hx : v + r • Split.A.vec m.frame.m (P.state m.frame planeIncl a t) = x)
    (hr : P.R t = ρ) (hz : ReadsPort P m a t ρ x z) :
    proj P m a t v = √ρ • normalized m.frame.b z := by
  have hp := Track.projectW_end C ho iso_plane (z := (z.1.1, z.2)) hx hr hz.1 hz.2.1
  have hv := (test_vertical g ho C a t).project C ho iso_plane hx hr hz.2.2
  rw [proj, hp, hv]
  simp only [weightedW, weighted_eq]
  rfl

end

/-! ## At the equator -/

private def central (θ j : ℝ) : FullPort :=
  FullPort.yaw θ (FullPort.plane (j, 0))

private lemma central_zero (j : ℝ) : central 0 j = FullPort.plane (j, 0) :=
  add_zero _

private lemma central_att (θ j : ℝ) :
    attFrame (central θ j).1 = azimuth 3 θ := by
  rw [attFrame]
  change frame 3 (0+θ) (0+0) = _
  rw [zero_add, zero_add, frame, neg_zero, turn_zero, mul_one]

private lemma central_port (θ j : ℝ) : (central θ j).2 = 0 := by
  simp only [central, FullPort.yaw, FullPort.plane, Prod.snd_add, add_zero, map_zero]

private lemma reads_at (g : Space.Good m) {x : Pt 3} {ρ : ℝ} {z : Port 3}
    (hq : (Space.pull m x.1).2 = ρ^2 • azimuth 3 (P.fee m.frame.b a t).2 (Space.w z))
    (hv : (Space.pull m x.2).2 = ρ⁻¹ • azimuth 3 (P.fee m.frame.b a t).2 (Space.p z)) :
    ReadsPort P m a t ρ x z := by
  let R := azimuth 3 (P.fee m.frame.b a t).2
  have hr : IsOrth R := (isRot_azimuth (.inr rfl) _).isOrth
  have h (n : Fin 3) :
      Reads ρ (Space.push m (0, R (axis 3 n))) x (Space.w z n, Space.p z n) := by
    constructor
    · rw [pair_probe g, hq, real_inner_smul_right, hr.inner_map_map, inner_axis_left_fin]
    · rw [pair_probe g, hv, real_inner_smul_right, hr.inner_map_map, inner_axis_left_fin]
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  rw [Space.w_zero, Space.p_zero] at h₀
  rw [Space.w_one, Space.p_one] at h₁
  rw [Space.w_two, Space.p_two, show R (axis 3 (2:Fin 3)) = _ from azimuth_axis_two _ _] at h₂
  rw [ReadsPort, Track.realTest, Track.imagTest, Track.rot, basis_y g, basis_y g,
    cart_real, cart_imag, yaw_plane, yaw_plane, planeIncl_axis_zero, planeIncl_axis_one]
  exact ⟨h₀, h₁, h₂⟩

variable {s s' : Side} {ρ σ : ℝ}

section
variable (g : Space.Good m) (ho : m.frame.Good) (C : P.Complete m.frame.b h j)
include g ho C

private def graph (m : Wedge) (s : Side) (ρ : ℝ) (p : ℝ × FullPort) : Pt 3 :=
  Space.cut m s ρ p.1 p.2

private lemma at_cut (c : P.Cut t s ρ) {p : ℝ → ℝ × FullPort} {dp : ℝ × FullPort}
    (ep : p 0 = (h, central (P.fee m.frame.b a t).2 j))
    (hon : Space.On m ρ (p 0).1 (p 0).2)
    (hp : HasDerivAt p dp 0) :
    (graph m s ρ ∘ p) 0 = P.state m.frame planeIncl a t ∧
    ∃ x, HasDerivAt (graph m s ρ ∘ p) x 0 ∧ ReadsPort P m a t ρ x dp.2.2 := by
  have hf : DifferentiableAt ℝ (graph m s ρ) (p 0) :=
    (g.analytic_cut s hon).differentiableAt.comp (p 0)
      ((differentiableAt_const ρ).prodMk differentiableAt_id)
  refine ⟨?_, _, hf.hasFDerivAt.comp_hasDerivAt 0 hp, ?_⟩
  · rw [Function.comp_apply, ep, (C.reg t).state_eq ho c]
    dsimp only [graph, central]
    rw [g.cut_yaw, g.cut_plane]
    have he : P.rot m.frame planeIncl a t =
        (azimuth 3 (P.fee m.frame.b a t).2).comp planeIncl :=
      ContinuousLinearMap.ext fun x => yaw_plane _ _
    rw [he, mapPt_mapPt]
  · have hz : (p 0).2.2 = 0 := by rw [ep]; exact central_port _ _
    have ha : attFrame (p 0).2.1 = azimuth 3 (P.fee m.frame.b a t).2 := by
      rw [ep]; exact central_att _ _
    apply reads_at g
    · rw [← ha]; exact g.pos_df s hon hz dp
    · rw [← ha]; exact g.vel_df s hon hz dp

open scoped Topology

/-- Along a homographic arc, the variation of the output port is governed by
the normalized ODE. The profile P here is complete (its pace is one).
We state this for an input curve with given tangent and given output-port
derivative, so it's flexible about attitude and energy variations. -/
theorem Leg.transfer {L : Leg} {δ : Pair}
    (D : P.Span m.frame.b h j a t s s' ρ σ δ)
    (hp : L.Planar h j 0 0 δ)
    {f : ℝ → ℝ × FullPort} {df : ℝ × FullPort} {dw : Port 3}
    (ef : f 0 = (h, FullPort.plane (j, 0)))
    (hat : ∀ᶠ r in 𝓝 0, L.At m s ρ s' σ (f r).1 (f r).2)
    (hf : HasDerivAt f df 0)
    (hw : HasDerivAt (fun r => (L.out (f r).1 (f r).2).2) dw 0) :
    Transfer m.nu P.V P.S a t (√ρ • normalized m.frame.b df.2.2)
      (√σ • normalized m.frame.b dw) := by
  have h0 := hat.self_of_nhds
  let out := fun p : ℝ × FullPort => L.out p.1 p.2
  let q := fun r => ((f r).1, out (f r))
  let dq := (df.1, fderiv ℝ out (f 0) df)
  have h_out : HasDerivAt (out ∘ f) dq.2 0 :=
    h0.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hf
  have hq : HasDerivAt q dq 0 := hf.fst.prodMk h_out
  have ew : dw = dq.2.2 := hw.unique h_out.snd
  obtain ⟨ex, x, hx, rx⟩ := at_cut g ho C D.source (a := a)
    (by rw [P.fee_self, Prod.snd_zero, central_zero]; exact ef)
    h0.source hf
  have eq : q 0 = (h, central (P.fee m.frame.b a t).2 j) := by
    dsimp only [q, out]; rw [ef, D.fee]
    exact Prod.ext rfl hp.out_plane
  obtain ⟨ex', x', hx', rx'⟩ := at_cut g ho C D.target eq h0.target hq
  have H : Joined m (P.fee m.frame.b a t).1
      (P.state m.frame planeIncl a a) (P.state m.frame planeIncl a t) x x' := by
    refine ⟨(fun p : ℝ × FullPort => L.time p.1 p.2) ∘ f, graph m s ρ ∘ f, graph m s' σ ∘ q,
      ?_, ex, ex', h0.analytic_time.differentiableAt.comp 0 hf.differentiableAt,
      hx, hx', hat.mono (fun _ k => ((pass_iff g.pos).mp k.pass).1)⟩
    rw [Function.comp_apply, ef, D.fee]; exact hp.time_plane
  obtain ⟨u, hu, ha, r, ht⟩ := C.transfer ho iso_plane H
  rw [ew]
  exact ⟨_, proj_solves g ho C hu,
    proj_end g ho C (r := 0) (by rw [zero_smul, add_zero]; exact ha) D.source.radius rx,
    proj_end g ho C ht D.target.radius rx'⟩

end
end

/-! ## Corner transfer -/

section
open Hom
variable {s : Side} {m : Wedge}

theorem Transfer.radial (hk₁ : -1/8 < m.frame.k₁) (hk₂ : m.frame.k₂ < -1/8)
    (ht : Hom.freq m.frame.k₂ * t = 2 * π)
    (H : Transfer m.nu (fun _ => s.time 1) (fun _ => 0) 0 (s.time t) x y) :
    y.1 = x.1 ∧ saddle s 1 m.frame.k₁ y.2 =
      (exp (μ m.frame.k₁ * t) * (saddle s 1 m.frame.k₁ x.2).1,
       exp (-μ m.frame.k₁ * t) * (saddle s 1 m.frame.k₁ x.2).2) := by
  obtain ⟨z, hz, rfl, rfl⟩ := H
  simp only [Solves, rhs, mul_zero, zero_smul, sub_zero, add_zero, ← east_gen, ← long_gen] at hz
  have h1 : Primary s m.frame.k₂ (fun x => (z x).1.1) := fun t => (hz t).fst.fst
  have h2 : Primary s m.frame.k₂ (fun x => (z x).1.2) := fun t => (hz t).fst.snd
  have h3 : Primary s m.frame.k₁ (fun x => (z x).2) := fun t => (hz t).snd
  exact ⟨Prod.ext (h1.period hk₂ ht) (h2.period hk₂ ht), h3.as_saddle hk₁ t⟩

end
end OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
