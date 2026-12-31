module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Wall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Exterior.Ready
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.WavesHem

/-!
# Exterior gauge and wave inverses

We work at a normalized mode of the exterior problem. In addition to
the wave data the mode contains the choice of a slice for symmetric
two-tensors. The operators in the wave-gauge reduction of `Waves` then
come with the bounds and exact inverses needed to make that reduction
work in families. Compare the wave constraints, transport inversions
and temporal projection in the paper; here the inverses are exact by
a convergent Neumann argument.

* First-order gauges: always non-characteristic by the choice of slice.
* Waves: pure (use transport along pencil) or mixed (non-characteristic).
* Augmented Einstein solve: a normalized system, solved by fixed point.

This file also finishes off the collar key input, by checking coarse
bounds. Ends with the proof of `Mono.Theory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc AxK
open scoped FastAdd

-- This file is internal to the proof of Mono.Theory. As we are working
-- with the same setting throughout (e.g., Cartesian zoom vector spaces),
-- we carry along assumptions internally even for lemmas not needing them.

set_option linter.unusedSectionVars false

open Waves (X M)
open scoped Matrix

variable [Zoom] [ArcTheory] [ElemTheory] [PorchTheory] [SpoolTheory] [Waves.GaugeTheory]
  [GenericTheory] [IntegrationTheory] {I I₀ : Type} [Reps I I₀] {D : Desk I X}
variable {p q : ℝ}

/-- Data for an exterior mode. -/
structure Ship (I : Type) where
  E : Exterior
  φ : I → X → K
  μ : I → K
  θ : I → X → KV 4
  T : I → X → KV 4
  ρ : I → K
  Δ : I → X → K

namespace Ship

variable (s : Ship I)

/-- Basic assumptions. Enough for Rack and Axle. -/
structure Ready (D : Desk I X) : Prop where
  base : s.E.Ready
  lined : D.Lined
  patch : Patch D s.E
  slice : Slice D s.θ s.T
  mode : Mode D s.φ s.μ s.θ
  valid : D.Live fun i _ => s.ρ i ≠ 0
  square : SquareLaw D s.E.inverse s.φ s.μ s.ρ s.Δ

/-- The pure-wave case. -/
structure Ray (D : Desk I X) (t : Tilt) (j : Bool) : Prop where
  full : D.M = s.E.sea
  curtain : Curtain D s.E t j
  leading : Leading D s.E t j s.θ
  one (i) : s.ρ i = 1
  delta : D.Has 0.010 s.Δ

/-- The mixed-wave case. -/
structure Split (D : Desk I X) : Prop where
  spacing : D.Has 0.09 fun i _ => s.ρ i
  delta : D.Has (-0.005) s.Δ
  reciprocal : Reciprocal D (-0.005) s.Δ

/-- Full assumptions. -/
structure Sailing (D : Desk I X) : Prop extends s.Ready D where
  course : (∃ t j, s.Ray D t j) ∨ s.Split D

variable {s} {P : Pad I}

theorem Ready.narrow (h : s.Ready D) (k : P ≤ D.P) :
    s.Ready (D.narrow P) :=
  have p := Desk.pull_narrow k
  ⟨h.base,h.lined.narrow k,⟨h.patch.cozy,h.patch.sub,h.patch.nonneg,h.patch.cost⟩,
    h.slice.pull p,h.mode.pull p,p.live h.valid,p.live h.square⟩

theorem Sailing.narrow (h : s.Sailing D) (k : P ≤ D.P) :
    s.Sailing (D.narrow P) := by
  refine ⟨h.toReady.narrow k, ?_⟩
  have p := Desk.pull_narrow k
  rcases h.course with ⟨t,j,r⟩|r
  · exact .inl ⟨t,j,r.full,r.curtain.pull p (fun _ _ _ _ w => w),r.leading.pull p,r.one,p.has r.delta⟩
  · exact .inr ⟨p.has r.spacing,p.has r.delta,r.reciprocal.pull p⟩

/-! ## Operators of the wave-gauge system -/

variable (s)

abbrev g := s.E.physical
abbrev m (i : I) := KC.ofK (s.μ i)
abbrev r (i : I) := KC.ofK (s.ρ i)
abbrev theta (i : I) := colorV (s.θ i)
abbrev vector (i : I) := colorV (s.T i)

abbrev square (x : X) := KC.ofK (omega x ^ 2)
abbrev defect (i : I) (x : X) := square x * KC.ofK (s.Δ i x)

abbrev rack (i : I) := Waves.Rack s.g (s.vector i)
abbrev axle (i : I) := Waves.Axle s.g (s.vector i)
abbrev aug (i : I) := Waves.Aug s.g (s.vector i)

abbrev sym (h : I → X → M) (i : I) (x : X) :=
  Waves.sym (h i x)

abbrev anti (h : I → X → M) (i : I) (x : X) :=
  Waves.anti (h i x)

abbrev slice (h : I → X → M) (i : I) (x : X) :=
  Waves.slice (s.vector i x) (h i x)

abbrev jump (v : I → X → Waves.V) (i : I) :=
  Waves.jump s.g (s.vector i) (v i)

/-- Trace reversal with factor as on the RHS of the normalized wave. -/
abbrev rev (h : I → X → M) (i : I) (x : X) :=
  (-2 * s.m i * s.r i) • Waves.rev (s.g x) (h i x)

abbrev nRack (v : I → X → Waves.V) (i : I) :=
  Waves.nRack s.g (s.vector i) (s.m i) (s.theta i) (v i)

abbrev nAxle (v : I → X → Waves.V) (i : I) :=
  Waves.nAxle s.g (s.vector i) (s.m i) (s.theta i) (v i)

abbrev nL (v : I → X → Waves.V) (i : I) :=
  Waves.nL s.g (s.m i) (s.theta i) (v i)

abbrev nD (h : I → X → M) (i : I) :=
  Waves.nD s.g (s.m i) (s.theta i) (h i)

abbrev nB (h : I → X → M) (i : I) :=
  Waves.nB s.g (s.m i) (s.theta i) (h i)

abbrev nH (v : I → X → Waves.V) (i : I) :=
  Waves.nH s.g (s.m i) (s.theta i) (v i)

abbrev nC (h : I → X → M) (i : I) :=
  Waves.nC s.g (s.m i) (s.theta i) (h i)

abbrev nP (v : I → X → Waves.V) (i : I) :=
  Waves.nP s.g (s.m i) (s.r i) (s.theta i) (s.defect i) (v i)

abbrev nF (h : I → X → M) (i : I) :=
  Waves.nF s.g (s.m i) (s.r i) (s.theta i) (s.defect i) (h i)

abbrev Links (D : Desk I X) (i : I) :=
  Waves.GaugeLinks (D.sheet i) s.g (s.vector i)
    (s.m i) (s.r i) (s.theta i) (s.defect i) (fun x => KC.wave (s.φ i x))

end Ship

/-! ## Coarse bounds for differential operators -/

abbrev Desk.Ready.oven (d : D.Ready) := Oven.fringe d.cozy d.lined

section
variable {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
variable {Z Z₀ : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  [Reps Z Z₀] [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀]
variable [Module KC Y] [IsScalarTower K KC Y] [Bins Y] [Binned Y] [Racked Y]
variable [Module KC Z] [IsScalarTower K KC Z] [Bins Z] [Binned Z] [Racked Z]

theorem Desk.Has.keeps {f : I → X → Y} (h : D.Has p f) (d : D.Ready) :
    d.oven.Keeps p f :=
  (Oven.fringe_keeps ..).mpr h

theorem bounded {d : D.Ready} {A : I → (X → Y) → X → Z}
    (h : Cooks d.oven p A) :
    Bounded D p (fun f i => A i (f i)) where
  runs k := add_comm p _ ▸ h.hem k
  map_sub u v _ hi _ hx _ := h.sub_hem u.choose_spec v.choose_spec hi hx

theorem Bounded.at_zero {A : (I → X → Y) → I → X → Z} (b : Bounded D p A) :
    D.Same (A 0) 0 := by
  simpa only [sub_self] using b.map_sub Desk.Runner.zero Desk.Runner.zero

theorem scales {d : D.Ready} {A : I → (X → Y) → X → Z} {φ μ}
    (h : Cooks d.oven p A) (m : Tone D φ μ) :
    Scales D (fun i => Phased D.M.s (φ i) (A i)) :=
  Scales.phased d m
    (fun _ hi _ hx hw _ k c => h.map_smul (Oven.fringe_tame _ _ hi.1 hx hw) c k)
    (fun _ _ _ => h.of_eventually_zero _)

/-- Missing ingredient in the collar key proof. -/
theorem coarse {r c a : ℝ} (k : Collar D r c) (ha : a ≤ c)
    {L : I → Coeff Y} (b : CollarBound D a L) :
    Coarse D L := by
  let d := k.ready
  have g := b.g.colorM.keeps d
  have j : ∀ t u v, d.oven.Holds (-a) (fun i => (L i).j t u v) := b.j
  have cost : d.oven.cost = c := k.cost
  have fee := k.fee
  unfold wallFee at fee
  constructor
  · exact (bounded (Waves.cooks_YY g j b.k)).mono (by
      rw [cost,le_min_iff,le_min_iff]
      constructor
      · linarith only [fee]
      constructor <;> linarith only [fee,ha])
  · intro θ h
    have t := h.colorV.keeps d
    apply bounded (d := d)
    exact .add (.add
      ((Waves.cooks_walkY g t).mono (by rw [cost]; linarith only [fee]))
      ((Cooks.input.smul (Waves.holds_bendY g t)).mono (by rw [cost]; linarith only [fee])))
      ((Waves.cooks_driftY j t).mono (by linarith only [fee,ha]))

end

/-! ## Coefficients and gauge identities -/

namespace Ship
variable {s : Ship I}

namespace Ready
variable (h : s.Ready D)
include h

theorem desk : D.Ready := ⟨h.lined,h.patch.cozy⟩

abbrev oven := h.desk.oven

theorem fromSea {Y Y₀ : Type} [Prices Y] [Arcs Y] [Reps Y Y₀]
    {f : X → Y} (k : Fringe s.E.sea.pad p f) :
    D.Has p (fun _ => f) :=
  (k.restrict (Mesh.pad_mono h.patch.sub)).right.restrict Pad.cut_le

theorem omega_sq : D.Has 0 (fun _ => Ship.square) := by
  have b := h.fromSea h.base.belt.fringe_omega
  unfold Ship.square
  simp only [pow_two]
  exact ((b.mul b).mono (by rw [zero_add])).ofK

theorem unit_omega : UnitCost D (2*wallFee) (fun _ => Ship.square) := by
  refine ⟨fun _ _ _ hx _ => (KC.ofK_eq_zero _).not.mpr <|
    pow_ne_zero _ (omega_pos_sea (h.patch.sub.1 hx)).ne',?_⟩
  simp only [Ship.square, ← KC.ofK_inv, ← inv_pow]
  simp only [pow_two]
  have b := h.fromSea h.base.belt.fringe_omega_inv_sea
  exact ((b.mul b).mono (by linarith only)).ofK

theorem det {x} (hx : x ∈ D.M.s) : (s.g x).det ≠ 0 :=
  h.base.physical_det (h.patch.sub.1 hx)

/-- At regular fibers the normalized operators satisfy the gauge
identities, with the **physical** metric. -/
theorem links {i} (hi : i ∈ D.Reg) (ne : (D.sheet i).Nonempty) : s.Links D i := by
  have hr : s.r i ≠ 0 :=
    let ⟨x,hx⟩ := ne
    (KC.ofK_eq_zero _).not.mpr (h.valid i hi x hx.1 hx.2)
  have g : Waves.Sea (D.sheet i) s.g :=
    ⟨fun _ hx => (h.fromSea h.base.physical).holAt h.desk hi.1 hx.1 hx.2,
      fun x _ => h.base.physical_symm x, fun _ hx => h.det hx.1⟩
  refine Waves.GaugeTheory.links (h.desk.room hi.1) g
    (fun _ hx => h.slice.field.colorV.holAt h.desk hi.1 hx.1 hx.2)
    (h.mode.genuine h.desk hi ne hr (fun x hx => ?_))
  have inv : (s.g x)⁻¹ = Ship.square x • colorM (s.E.inverse i) x := by
    change ((((omega x ^ 2)⁻¹ • s.E.g x).map (algebraMap K KC)))⁻¹ = _
    have mem := h.patch.sub.1 hx.1
    have nz := pow_ne_zero 2 (omega_pos_sea mem).ne'
    have det' := (h.base.ground.report.metric (h.base.dom mem)).det.low.ne_zero
    have e : ((omega x ^ 2)⁻¹ • s.E.g x)⁻¹ = (omega x ^ 2) • (s.E.g x)⁻¹ :=
      Matrix.inv_eq_left_inv (by
        rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ nz,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det'),one_smul])
    rw [EE.Spot.inv_map_field (algebraMap K KC), e]
    ext _ _ : 1
    exact KC.ofK_mul ..
  rw [defect,h.square.color hi x hx,inv,Matrix.smul_mulVec,dotProduct_smul,
    smul_eq_mul,mul_left_comm]

/-- Allowance for the metric and slice coefficients. -/
abbrev fare : ℝ := 100 * σG

theorem fetch : Waves.Fetch h.oven fare (fun _ => s.g) where
  nonneg := by norm_num [fare]
  cost := h.patch.cost.trans (by norm_num [fare,wallFee])
  met := by unfold fare; rw [← neg_mul]; exact (h.fromSea h.base.physical).keeps h.desk
  u := by unfold fare; rw [← neg_mul]; exact (h.fromSea h.base.physical_inv).keeps h.desk

theorem vector_keeps : h.oven.Keeps (-fare) s.vector := by
  unfold fare; rw [← neg_mul]; exact h.slice.field.colorV.keeps h.desk

theorem theta_keeps : h.oven.Keeps (-0.005) s.theta :=
  h.mode.theta.colorV.keeps h.desk

theorem scale_has : D.Has 0.09 (fun i _ => s.m i) := h.mode.scale.ofK

theorem scale_holds : h.oven.Holds 0.09 (fun i _ => s.m i) := h.scale_has

theorem rack_cooks : Cooks h.oven (-6*fare) s.rack := h.fetch.rack h.vector_keeps

theorem axle_cooks : Cooks h.oven (-4*fare) s.axle := h.fetch.axle h.vector_keeps

theorem aug_cooks : Cooks h.oven (-9*fare) s.aug := h.fetch.aug h.vector_keeps

theorem rack_scales : Scales D (fun i => Phased D.M.s (s.φ i) (s.rack i)) :=
  scales h.rack_cooks h.mode.toTone

theorem axle_scales : Scales D (fun i => Phased D.M.s (s.φ i) (s.axle i)) :=
  scales h.axle_cooks h.mode.toTone

theorem aug_scales : Scales D (fun i => Phased D.M.s (s.φ i) (s.aug i)) :=
  scales h.aug_cooks h.mode.toTone

theorem sym_bound : Bounded D 0 sym :=
  bounded (d := h.desk) Waves.cooks_sym

theorem anti_bound : Bounded D 0 anti :=
  bounded (d := h.desk) Waves.cooks_anti

theorem slice_bound : Bounded D (-0.001) s.slice :=
  (bounded (Waves.cooks_slice h.vector_keeps)).mono (by norm_num [fare])

theorem jump_bound : Bounded D (-0.001) s.jump :=
  (bounded (h.fetch.jump h.vector_keeps)).mono (by norm_num [fare])

theorem L_bound : Bounded D (-0.006) s.nL :=
  bounded <| Cooks.add
    ((h.fetch.deform.smul h.scale_holds).mono (by norm_num [fare]))
    (((Waves.cooks_eeSym h.theta_keeps).pref .I).mono (by norm_num [fare]))

theorem D_bound : Bounded D (-0.006) s.nD :=
  bounded <| Cooks.add
    ((h.fetch.div.smul h.scale_holds).mono (by norm_num [fare]))
    (((Waves.cooks_sigDiv h.fetch.u h.theta_keeps).pref .I).mono (by norm_num [fare]))

theorem B_bound : Bounded D (-0.006) s.nB :=
  bounded <| Cooks.add
    ((h.fetch.errB.smul h.scale_holds).mono (by norm_num [fare]))
    (((h.fetch.sigB h.theta_keeps).pref .I).mono (by norm_num [fare]))

theorem H_bound : Bounded D (-0.006) s.nH :=
  bounded <| Cooks.add
    ((h.fetch.errH.smul h.scale_holds).mono (by norm_num [fare]))
    (((h.fetch.sigH h.theta_keeps).pref .I).mono (by norm_num [fare]))

theorem C_bound : Bounded D (-0.007) s.nC :=
  (h.D_bound.comp (bounded h.fetch.rev)).mono (by norm_num [fare])

/-! ## First-order inverses -/

private theorem rank {a b : I → X → Waves.V}
    (ha : h.oven.Keeps p a) (hb : h.oven.Keeps q b) (le : -0.006 ≤ p + q)
    (e : D.On fun i x => a i x ⬝ᵥ b i x = s.theta i x ⬝ᵥ s.vector i x) :
    Invertible D (-0.016) (fun v i x => Waves.rankOne (a i x) (b i x) (v i x)) := by
  let z (i : I) (x : X) := KC.ofK ((s.θ i x ⬝ᵥ s.T i x)⁻¹)
  have hz : h.oven.Holds (-0.005) z := h.slice.reciprocal.has.ofK
  have eq : D.On fun i x => z i x * (a i x ⬝ᵥ b i x) = 1 := by
    intro i hi x hx w
    have e' : s.theta i x ⬝ᵥ s.vector i x = KC.ofK (s.θ i x ⬝ᵥ s.T i x) := by
      simp only [dotProduct,theta,vector,colorV,KC.ofK_sum,KC.ofK_mul]
    unfold z
    rw [e i hi x hx w,e',← KC.ofK_mul,
      inv_mul_cancel₀ (h.slice.reciprocal.nonzero i hi x hx w), KC.ofK_one]
  exact Invertible.explicit (bounded (Waves.cooks_rankOne ha hb))
    ((bounded (Waves.cooks_rankInv ha hb hz)).mono
      (le_min (by norm_num) (by linarith only [le])))
    (fun _ _ i hi x hx w => Waves.rankOne_inv (eq i hi x hx w) _)
    (fun _ _ i hi x hx w => Waves.rankInv_one (eq i hi x hx w) _)

theorem rack_zero : D.Same (s.nRack 0) 0 :=
  (h.D_bound.comp h.jump_bound).at_zero

theorem axle_zero : D.Same (s.nAxle 0) 0 :=
  (h.slice_bound.comp h.L_bound).at_zero

theorem rack_inverse : Invertible D (-0.016) s.nRack :=
  have a := h.rank (h.fetch.u.mulVec h.theta_keeps) (h.fetch.met.mulVec h.vector_keeps)
    (by norm_num [fare])
    (fun _ _ x hx _ => Waves.rack_dot (h.base.physical_symm x) (h.det hx) ..)
  a.perturb (bounded (h.rack_cooks.smul h.scale_holds)) (by norm_num [fare])
    (fun _ _ _ _ _ _ _ => (Waves.nRack_eq ..).trans (add_comm _ _))

theorem axle_inverse : Invertible D (-0.016) s.nAxle :=
  have a := h.rank h.vector_keeps h.theta_keeps (by norm_num [fare])
    (fun _ _ _ _ _ => dotProduct_comm ..)
  a.perturb (bounded (h.axle_cooks.smul h.scale_holds)) (by norm_num [fare])
    (fun _ _ _ _ _ _ _ => (Waves.nAxle_eq ..).trans (add_comm _ _))

theorem rack_returns :
    ReturnsRaw D (fun i => Phased D.M.s (s.φ i) (s.rack i)) :=
  h.rack_inverse.phased (by norm_num) h.desk (h.scale_has.mono (by norm_num)) h.mode.live_ne
    (fun _ u _ hi x hx w => (h.links hi ⟨x,hx,w⟩).rack_rot (u.nice h.desk hi.1) x ⟨hx,w⟩)
    (fun _ _ _ => h.rack_cooks.of_eventually_zero _)

theorem rack_key : Key D (fun i => Phased D.M.s (s.φ i) (s.rack i)) :=
  Key.of_narrow h.rack_scales (fun _ k => (h.narrow k).rack_returns)

theorem axle_returns :
    ReturnsRaw D (fun i => Phased D.M.s (s.φ i) (s.axle i)) :=
  h.axle_inverse.phased (by norm_num) h.desk (h.scale_has.mono (by norm_num)) h.mode.live_ne
    (fun _ u _ hi x hx w => (h.links hi ⟨x,hx,w⟩).axle_rot (u.nice h.desk hi.1) x ⟨hx,w⟩)
    (fun _ _ _ => h.axle_cooks.of_eventually_zero _)

theorem axle_key : Key D (fun i => Phased D.M.s (s.φ i) (s.axle i)) :=
  Key.of_narrow h.axle_scales (fun _ k => (h.narrow k).axle_returns)

end Ready

end Ship

/-! ## Carrier inversion -/

section
variable {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
variable [Module KC Y] [IsScalarTower K KC Y] [Bins Y] [Binned Y] [Racked Y]

theorem Invertible.from_kernel {A : (I → X → Y) → I → X → Y}
    (b : Bounded D p A)
    (solve : ∀ ⦃r f⦄, D.Runs r f → ∃ h, D.Runs (r+q) h ∧ D.Same (A h) f)
    (ker : ∀ ⦃h⦄, D.Runner h → D.Same (A h) 0 → D.Same h 0) :
    Invertible D q A where
  solve k := solve k
  compare {r f f' h h'} u v e t c := by
    have z := u.sub v
    have ac : D.Close r (A h) (A h') := (e.close _).trans (c.trans (t.symm.close _))
    have k : D.Runs r (A (h - h')) :=
      (b.runner z).runs fun i hi x hx w => by
        rw [Pi.zero_apply,Pi.zero_apply,sub_zero,b.map_sub u v i hi x hx w]
        exact ac i hi x hx w
    obtain ⟨g,gk,e'⟩ := solve k
    have s := ker (z.sub gk.runner) <| (b.map_sub z gk.runner).trans fun i hi x hx w => by
      rw [Pi.sub_apply,Pi.sub_apply,e' i hi x hx w,sub_self]
      rfl
    intro i hi x hx w
    have d : h i x - h' i x - g i x = 0 := s i hi x hx w
    rw [sub_eq_zero.mp d]
    exact (gk.slice hi).price hx

/-- Invert `i` times the transport, given the carrier theorem. -/
theorem Carries.inverse [PriceSMul KC Y] {L : (X → Y) → X → Y}
    (c : Carries D L) (l : D.Lined) (b : Bounded D p (fun f i => L (f i))) :
    Invertible D (-0.0001) (fun f i x => KC.I • L (f i) x) := by
  apply Invertible.from_kernel (b.smul (Fringe.const Price.I) l)
  · intro q f k
    obtain ⟨h,u,e⟩ := c.solve (k.smul_zero (show D.Has 0 (fun _ _ => -KC.I) from Fringe.const Price.I.neg) l)
    refine ⟨h,u,fun i hi x hx _ => ?_⟩
    change KC.I • L (h i) x = _
    rw [e i hi x hx, smul_smul,mul_neg, KC.I_mul_I,neg_neg,one_smul]
  · intro h u e
    have z := c.kernel u.choose_spec <| by
      intro i hi x hx
      by_cases w : (i,x) ∈ D.W
      · have eq : KC.I • L (h i) x = 0 := e i hi x hx w
        exact (smul_eq_zero.mp eq).resolve_left KC.I_ne_zero
      · exact (b.runner u).vanish hi hx w
    exact fun i hi x hx _ => z i hi x hx

end

/-! ## Wave inverses

The argument is identical for both tensor ranks.
-/

namespace Ship

variable {s : Ship I}
open Ready

theorem Sailing.spacing (h : s.Sailing D) : D.Has 0 (fun i _ => s.r i) := by
  rcases h.course with ⟨_,_,k⟩|k
  · simp only [r,k.one,KC.ofK_one]
    exact Fringe.const .one
  · exact k.spacing.ofK.mono (by norm_num)

theorem Sailing.rev_bound (h : s.Sailing D) : Bounded D 0.089 s.rev :=
  have c : D.Has (0+0.09+0) (fun i _ => -2 * s.m i * s.r i) :=
    ((Fringe.const (Price.ofNat 2).neg).mul h.scale_has).mul h.spacing
  ((bounded h.fetch.rev).smul c h.lined).mono (by norm_num [fare])

abbrev leading (s : Ship I) (t : Tilt) (j : Bool) :=
  colorV ((s.E.f.pen t).dq j)

theorem Ready.has_leading (h : s.Ready D) (t : Tilt) (j : Bool) :
    D.Has 0 (fun _ => s.leading t j) :=
  (h.fromSea (h.base.brine.texture t j).dq).colorV

theorem Ray.error {t j} (k : s.Ray D t j) (h : s.Ready D) :
    D.Has 0.010 (fun i x => s.theta i x - s.leading t j x) := by
  refine (h.mode.theta.colorV.sub ((h.has_leading t j).mono (by norm_num))).reprice ?_
  rintro ⟨i,x⟩ ⟨⟨hi,hx⟩,w⟩
  change Price _ (s.theta i x - s.leading t j x)
  refine price_pi_iff.mpr (fun a => ?_)
  rw [Pi.sub_apply, theta, Ship.leading, colorV, colorV, ← KC.ofK_sub]
  exact (price_pi_iff.mp (k.leading i hi x hx w) a).ofK

theorem Split.unit (k : s.Split D) (h : s.Ready D) :
    UnitCost D (2*wallFee + 0.005) s.defect := by
  apply h.unit_omega.mul
  exact ⟨fun i hi x hx w => (KC.ofK_eq_zero _).not.mpr (k.reciprocal.nonzero i hi x hx w),
    by simp only [← KC.ofK_inv]; exact k.reciprocal.has.ofK⟩

section
variable {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
variable [Module KC Y] [IsScalarTower K KC Y] [Bins Y] [Binned Y] [Racked Y]
variable [PriceSMul KC Y]

/-- Both normalized wave operators have this form. -/
abbrev wave (s : Ship I) (A : (X → Y) → X → Y)
    (tr : (X → Waves.V) → (X → Y) → X → Y) (f : I → X → Y) (i : I) (x : X) :=
  (s.m i * s.r i) • A (f i) x + (KC.I * s.r i) • tr (s.theta i) (f i) x -
    s.defect i x • f i x

theorem Sailing.wave_inverse (h : s.Sailing D)
    {A : (X → Y) → X → Y} {tr : (X → Waves.V) → (X → Y) → X → Y}
    (a : Bounded D (-0.001) (fun f i => A (f i)))
    (b : ∀ ⦃q θ⦄, D.Has q θ → Bounded D (q-4*fare) (fun f i => tr (θ i) (f i)))
    (c : ∀ ⦃t j⦄, s.Ray D t j → Carries D (tr (s.leading t j)))
    (sub : ∀ ⦃θ η x⦄, HolAt θ x → HolAt η x → ∀ f,
      tr (fun y => θ y - η y) f x = tr θ f x - tr η f x) :
    Invertible D (-0.006) (s.wave A tr) := by
  have e := a.smul (c := fun i _ => s.m i * s.r i) (h.scale_has.mul h.spacing) h.lined
  have t := h.mode.theta.colorV
  rcases h.course with ⟨u,j,k⟩|k
  · -- Leading transport; error comes from the raw wave,
    -- the phase tilt error, and a small defect.
    have l := h.has_leading u j
    have v := ((c k).inverse h.lined (b l)).mono (q := -0.006) (by norm_num)
    have g := (b (k.error h.toReady)).smul (c := fun i _ => KC.I * s.r i)
      ((Fringe.const Price.I).mul h.spacing) h.lined
    have d : D.Has (0+0.010) s.defect := h.omega_sq.mul k.delta.ofK
    refine Invertible.perturb v
      (((e.mono (q := 0.009) (by norm_num)).add (g.mono (by norm_num [fare]))).sub
        ((Bounded.input.smul d h.lined).mono (by norm_num))) (by norm_num) ?_
    intro f _ i hi x hx w
    have eq := sub (t.holAt h.desk hi hx w) (l.holAt h.desk hi hx w) (f i)
    have r1 : s.r i = 1 := by rw [r,k.one,KC.ofK_one]
    simp only [wave,Pi.add_apply,Pi.sub_apply,r1,mul_one,eq,smul_sub]
    abel
  · -- Invert the mixed symbol; both wave and transport are errors.
    have v := (((k.unit h.toReady).neg).invertible (Y := Y) h.lined).mono
      (q := -0.006) (by norm_num [wallFee])
    have g := (b t).smul (c := fun i _ => KC.I * s.r i)
      ((Fringe.const Price.I).mul k.spacing.ofK) h.lined
    refine Invertible.perturb v
      ((e.mono (q := 0.08) (by norm_num)).add (g.mono (by norm_num [fare])))
      (by norm_num) ?_
    intro f _ i _ x _ _
    simp only [wave,Pi.add_apply,neg_smul]
    abel

end

variable [CarrierTheory]

theorem Sailing.P_inverse (h : s.Sailing D) : Invertible D (-0.006) s.nP :=
  h.wave_inverse ((bounded h.fetch.waveP).mono (by norm_num [fare]))
    (fun _ _ u => bounded (h.fetch.trV (u.keeps h.desk)))
    (fun _ _ k => (CarrierTheory.transports h.base k.full h.lined k.curtain).1)
    (fun _ _ _ => Waves.trV_sub s.g)

theorem Sailing.F_inverse (h : s.Sailing D) : Invertible D (-0.006) s.nF :=
  h.wave_inverse ((bounded h.fetch.waveF).mono (by norm_num [fare]))
    (fun _ _ u => bounded (h.fetch.trM (u.keeps h.desk)))
    (fun _ _ k => (CarrierTheory.transports h.base k.full h.lined k.curtain).2)
    (fun _ _ _ => Waves.trM_sub s.g)

theorem Ready.F_zero (h : s.Ready D) : D.Same (s.nF 0) 0 := by
  intro i _ x _ _
  have a : Waves.F s.g 0 x = 0 := h.fetch.waveF.map_zero i x
  have b : Waves.trM s.g (s.theta i) 0 x = 0 := (h.fetch.trM h.theta_keeps).map_zero i x
  simp only [nF,Pi.zero_apply,Waves.nF,a,b,smul_zero,add_zero,sub_self]

end Ship

/-! ## Pairs for stepping estimates

Each input and output varies between two sets of data; track that
both are runners and their difference has a given price.
-/

namespace Desk

section
variable {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
variable {Z Z₀ : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  [Reps Z Z₀] [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀]

structure Pair (D : Desk I X) (p : ℝ) (f g : I → X → Y) : Prop where
  left : D.Runner f
  right : D.Runner g
  close : D.Close p f g

namespace Pair
variable {f f' g g' : I → X → Y}

theorem refl (u : D.Runner f) : D.Pair p f f := ⟨u,u,.refl⟩

theorem mono (h : D.Pair p f g) (e : q ≤ p) : D.Pair q f g :=
  ⟨h.left,h.right,h.close.mono e⟩

theorem sub (h : D.Pair p f f') (k : D.Pair p g g') :
    D.Pair p (f-g) (f'-g') :=
  ⟨h.left.sub k.left,h.right.sub k.right,h.close.sub k.close⟩

theorem add (h : D.Pair p f f') (k : D.Pair p g g') :
    D.Pair p (f+g) (f'+g') := by
  simpa using h.sub ((refl Runner.zero).sub k)

theorem runs (h : D.Pair p f 0) : D.Runs p f := h.left.runs h.close

theorem congr (h : D.Pair p f g) (u : D.Runner f') (v : D.Runner g')
    (e : D.Same f' f) (t : D.Same g' g) :
    D.Pair p f' g' :=
  ⟨u,v,(e.close _).trans (h.close.trans (t.symm.close _))⟩

theorem push (h : D.Pair p f g) {A : (I → X → Y) → I → X → Z}
    (b : Bounded D q A) : D.Pair (p+q) (A f) (A g) :=
  ⟨b.runner h.left, b.runner h.right, b.close h.left h.right h.close⟩

theorem pull (h : D.Pair p f g) {A : (I → X → Z) → I → X → Y}
    (i : Invertible D q A) {u v} (r : D.Runner u) (s : D.Runner v)
    (e : D.Same (A u) f) (t : D.Same (A v) g) :
    D.Pair (p+q) u v :=
  ⟨r,s,i.compare r s e t h.close⟩

end Pair

theorem Runs.to_pair {f : I → X → Y} (u : D.Runs p f) : D.Pair p f 0 :=
  ⟨u.runner,.zero,u.small⟩

theorem Runner.add {f g : I → X → Y} (u : D.Runner f) (v : D.Runner g) :
    D.Runner (f + g) := by
  simpa using u.sub (Runner.zero.sub v)

theorem Single.has (s : D.Single) (c : I → KC) :
    ∃ p, D.Has p (fun i _ => c i) := by
  obtain ⟨i,eq⟩ := s.eq
  obtain ⟨p,h⟩ := exists_price (c i)
  exact ⟨p,(Fringe.const h).congr fun _ hx =>
    Eq.symm (congrArg c (Set.mem_singleton_iff.mp (eq ▸ hx.1.1)))⟩

theorem Same.sub {f f' g g' : I → X → Y} (e : D.Same f f') (t : D.Same g g') :
    D.Same (f-g) (f'-g') :=
  fun i hi x hx w => congrArg₂ _ (e i hi x hx w) (t i hi x hx w)

theorem Same.add {f f' g g' : I → X → Y} (e : D.Same f f') (t : D.Same g g') :
    D.Same (f+g) (f'+g') :=
  fun i hi x hx w => congrArg₂ _ (e i hi x hx w) (t i hi x hx w)

end
end Desk

/-! ## The normalized solve

The wave-gauge reduction from Waves is set up as a system on
families. Solve by contraction in one unknown (the wave-gauge
solution). Given that field, compute b using the axle equation;
then set h; then solve for ξ using the rack equation. Finally solve
the wave equation to update the field. This update settles to a
fixed point because of the small factor on the wave RHS.
-/

namespace Ship

abbrev Tensor (I : Type) := I → X → M
abbrev Vector (I : Type) := I → X → Waves.V

variable (s : Ship I)

/-- One step, updating w to v. -/
structure Step (D : Desk I X) (f : Tensor I) (r : Vector I)
    (w : Tensor I) (b : Vector I) (h : Tensor I) (ξ : Vector I) (v : Tensor I) : Prop where
  gauge : D.Runner b
  axle : D.Same (s.nAxle b) (s.slice (sym w) - r)
  solution : D.Runner h
  shift : D.Same h (sym w - s.nL b)
  jump : D.Runner ξ
  rack : D.Same (s.nRack ξ) (s.nD (sym f) - s.nB h)
  update : D.Runner v
  wave : D.Same (s.nF v) (s.rev (sym f - s.jump ξ + s.nH b))

variable {s}
  {f f' w w' v v' h h' : Tensor I}
  {r r' b b' ξ ξ' : Vector I}

namespace Sailing
variable [CarrierTheory] (a : s.Sailing D)
include a

theorem zero : s.Step D 0 0 0 0 0 0 0 where
  gauge := .zero
  axle := by rw [sub_zero]; exact a.axle_zero.trans (a.slice_bound.comp a.sym_bound).at_zero.symm
  solution := .zero
  shift := by simpa using a.sym_bound.at_zero.symm.sub a.L_bound.at_zero.symm
  jump := .zero
  rack := a.rack_zero.trans (by
    simpa using (a.D_bound.comp a.sym_bound).at_zero.symm.sub a.B_bound.at_zero.symm)
  update := .zero
  wave := a.F_zero.trans <| a.rev_bound.at_zero.symm.trans <|
    a.rev_bound.same .zero
      (((a.sym_bound.runner .zero).sub (a.jump_bound.runner .zero)).add (a.H_bound.runner .zero))
      (by simpa using ((a.sym_bound.at_zero.sub a.jump_bound.at_zero).add a.H_bound.at_zero).symm)

/-- The update gains a positive power of the small parameter.
The intermediate fields may lose a bit. -/
theorem compare
    (e : s.Step D f r w b h ξ v) (e' : s.Step D f' r' w' b' h' ξ' v')
    (hf : D.Pair p f f') (hr : D.Pair p r r') (hw : D.Pair p w w') :
    D.Pair (p+0.03) v v' ∧ D.Pair (p-1) h h' ∧ D.Pair (p-1) ξ ξ' := by
  have sw := hw.push a.sym_bound
  have sf := hf.push a.sym_bound
  have db := ((sw.push a.slice_bound).sub (hr.mono (by linarith only))).pull
    a.axle_inverse e.gauge e'.gauge e.axle e'.axle
  have dh := ((sw.mono (by linarith only)).sub (db.push a.L_bound)).congr
    e.solution e'.solution e.shift e'.shift
  have dξ := (((sf.push a.D_bound).mono (by linarith only)).sub (dh.push a.B_bound)).pull
    a.rack_inverse e.jump e'.jump e.rack e'.rack
  have rhs := ((sf.mono (by linarith only)).sub (dξ.push a.jump_bound)).add
    ((db.push a.H_bound).mono (by linarith only))
  have dv := (rhs.push a.rev_bound).pull a.F_inverse e.update e'.update e.wave e'.wave
  exact ⟨dv.mono (by linarith only), dh.mono (by linarith only), dξ.mono (by linarith only)⟩

theorem estimate (e : s.Step D f r w b h ξ v)
    (hf : D.Runs p f) (hr : D.Runs p r) (hw : D.Runs p w) :
    D.Runs (p+0.03) v ∧ D.Runs (p-1) h ∧ D.Runs (p-1) ξ :=
  let ⟨x,y,z⟩ := a.compare e a.zero hf.to_pair hr.to_pair hw.to_pair
  ⟨x.runs,y.runs,z.runs⟩

theorem step (hf : D.Runner f) (hr : D.Runner r) (hw : D.Runner w) :
    ∃ v b h ξ, s.Step D f r w b h ξ v := by
  have sw := a.sym_bound.runner hw
  have sf := a.sym_bound.runner hf
  obtain ⟨b,ub,eb⟩ := a.axle_inverse.solve ((a.slice_bound.runner sw).sub hr).choose_spec
  have uh := sw.sub (a.L_bound.runner ub.runner)
  obtain ⟨ξ,uξ,eξ⟩ := a.rack_inverse.solve
    ((a.D_bound.runner sf).sub (a.B_bound.runner uh)).choose_spec
  have rhs := a.rev_bound.runner
    ((sf.sub (a.jump_bound.runner uξ.runner)).add (a.H_bound.runner ub.runner))
  obtain ⟨v,uv,ev⟩ := a.F_inverse.solve rhs.choose_spec
  exact ⟨v,b,_,ξ,ub.runner,eb,uh,.refl,uξ.runner,eξ,uv.runner,ev⟩

/-- Fixed point. -/
theorem cycle (hf : D.Runs p f) (hr : D.Runs p r) :
    ∃ w b h ξ, D.Runs p w ∧ s.Step D f r w b h ξ w := by
  obtain ⟨w,v,uw,uv,⟨b,h,ξ,e⟩,eq⟩ := Desk.fixed (D := D) (p := p)
    (fun w v => ∃ b h ξ, s.Step D f r w b h ξ v)
    (by norm_num : (0:ℝ) < 0.03)
    (fun _ uw =>
      let ⟨v,b,h,ξ,e⟩ := a.step hf.runner hr.runner uw.runner
      ⟨v,(a.estimate e hf hr uw).1.mono (by linarith only), b,h,ξ,e⟩)
    (by
      rintro _ _ _ _ _ u u' _ _ ⟨_,_,_,e⟩ ⟨_,_,_,e'⟩ _ c
      exact (a.compare e e' (.refl hf.runner) (.refl hr.runner) ⟨u.runner,u'.runner,c⟩).1.close)
  refine ⟨v,b,h,ξ,uv, {e with axle := e.axle.trans ?_, shift := e.shift.trans ?_}⟩
  · exact ((a.slice_bound.comp a.sym_bound).same uw.runner uv.runner eq).sub .refl
  · exact (a.sym_bound.same uw.runner uv.runner eq).sub .refl

theorem kernel_cycle (e : s.Step D 0 0 w b h ξ w) :
    D.Same h 0 ∧ D.Same ξ 0 := by
  have small (p : ℝ) : D.Runs p w := by
    refine e.update.runs (Desk.bootstrap e.update .zero (by norm_num : (0:ℝ) < 0.03) ?_)
    exact fun _ _ c _ le => (a.estimate e .zero .zero (e.update.runs c)).1.small.mono le
  have k (p : ℝ) : D.Runs p h ∧ D.Runs p ξ :=
    add_sub_cancel_right p 1 ▸ (a.estimate e .zero .zero (small (p+1))).2
  exact ⟨Desk.same fun p => (k p).1.small, Desk.same fun p => (k p).2.small⟩

/-- Use the covector wave uniqueness on a single fiber. -/
theorem kernel_P {i} (hi : i ∈ D.P.s) {c : Vector I} (hc : D.Runner c)
    (e : ∀ x ∈ D.sheet i, s.nP c i x = 0) :
    ∀ x ∈ D.sheet i, c i x = 0 := by
  let F := D.narrow (D.P.cut {i})
  have z : F.Same (s.nP c) 0 := by
    rintro j ⟨_,(rfl : j = i)⟩ x hx w
    exact e x ⟨hx,w⟩
  have eq : F.Same c 0 := by
    apply Desk.same
    intro p
    have u := (a.narrow Pad.cut_le).P_inverse.estimate
      (hc.narrow Pad.cut_le) z (.refl (p := p+0.006))
    exact (u.mono (by linarith only)).small
  exact fun x hx => eq i ⟨hi,rfl⟩ x hx.1 hx.2

theorem sound (e : s.Step D f r w b h ξ w)
    (hf : D.Runner f) {i} (hi : i ∈ D.Reg) (ne : (D.sheet i).Nonempty) :
    Phased (D.sheet i) (s.φ i) (s.aug i) (fun x => (f i x,r i x))
      (fun x => ((h + anti f) i x,ξ i x)) := by
  obtain ⟨k,l⟩ := (a.links hi ne).sound (r := r i)
    ⟨fun x hx => e.axle i hi.1 x hx.1 hx.2, fun x hx => e.shift i hi.1 x hx.1 hx.2,
      fun x hx => e.rack i hi.1 x hx.1 hx.2, fun x hx => e.wave i hi.1 x hx.1 hx.2⟩
    (hf.nice a.desk hi.1) (e.update.nice a.desk hi.1) (e.gauge.nice a.desk hi.1)
    (e.jump.nice a.desk hi.1) (e.solution.nice a.desk hi.1)
  exact l (a.kernel_P hi.1 (a.C_bound.runner (a.sym_bound.runner e.update)) k)

/-- Existence at the raw operator, verifying the equation at regular
parameters (even if the family continues through a degenerate mode). -/
theorem solve {y : I → X → M × Waves.V} (hy : D.Runs p y) :
    ∃ z, D.Runs (p - 10) z ∧
      ∀ i ∈ D.Reg, Phased D.M.s (s.φ i) (s.aug i) (y i) (z i) := by
  obtain ⟨w,b,h,ξ,u,e⟩ := a.cycle hy.fst hy.snd
  obtain ⟨_,uh,uξ⟩ := a.estimate e hy.fst hy.snd u
  have uz := (uh.add ((a.anti_bound.runs hy.fst).mono (by linarith only))).pair uξ
  refine ⟨_,uz.mono (by linarith only), fun i hi x hx => ?_⟩
  by_cases t : (i,x) ∈ D.W
  · exact a.sound e hy.fst.runner hi ⟨x,hx,t⟩ x ⟨hx,t⟩
  rw [hy.runner.vanish hi.1 hx t,smul_zero]
  exact a.aug_cooks.of_eventually_zero i (uz.runner.mod_out a.desk _ hi.1 hx t)
/-- Kernel at the raw equation at a single regular parameter:
find a wave-gauge representative (apply the covector wave
inverse to compute the necessary gauge change) and deduce a
normalized homogeneous cycle. -/
theorem kernel (single : D.Single) {y : I → X → M × Waves.V}
    (hy : D.Runner y) (eq : D.Same (fun i => s.aug i (modulate s.φ y i)) 0) :
    D.Same y 0 := by
  let h := fun i x => (y i x).1
  let ξ := fun i x => (y i x).2
  have uh : D.Runner h := hy.fst
  have uξ : D.Runner ξ := hy.snd
  obtain ⟨q,k⟩ := single.has (fun i => (s.m i)⁻¹ * (-s.r i))
  obtain ⟨b,u,t⟩ := a.P_inverse.solve ((a.C_bound.runner uh).choose_spec.smul k a.lined)
  let w := h + s.nL b
  have chain (i) (hi : i ∈ D.P.s) (ne : (D.sheet i).Nonempty) :
      Waves.Chain (D.sheet i) s.g (s.vector i) (s.m i) (s.r i) (s.theta i) (s.defect i)
        0 0 (w i) (b i) (ξ i) (h i) := by
    refine (a.links (single.reg hi) ne).homogeneous
      (fun x hx => eq i hi x hx.1 hx.2)
      (uh.nice a.desk hi) (uξ.nice a.desk hi) ?_ (u.runner.nice a.desk hi)
    intro x hx
    have nz : s.m i ≠ 0 := a.mode.live_ne i (single.reg hi) x hx.1 hx.2
    change s.m i • s.nP b i x = -s.r i • s.nC h i x
    rw [t i hi x hx.1 hx.2,smul_smul,← mul_assoc,mul_inv_cancel₀ nz,one_mul]
  have step : s.Step D 0 0 w b h ξ w := {
    gauge := u.runner
    solution := uh
    jump := uξ
    update := uh.add (a.L_bound.runner u.runner)
    axle i hi x hx v := (chain i hi ⟨x,hx,v⟩).axle x ⟨hx,v⟩
    shift i hi x hx v := (chain i hi ⟨x,hx,v⟩).shift x ⟨hx,v⟩
    rack i hi x hx v := (chain i hi ⟨x,hx,v⟩).rack x ⟨hx,v⟩
    wave i hi x hx v := (chain i hi ⟨x,hx,v⟩).wave x ⟨hx,v⟩
  }
  obtain ⟨z,z'⟩ := a.kernel_cycle step
  exact fun i hi x hx v => Prod.ext (z i hi x hx v) (z' i hi x hx v)

end Sailing
end Ship

/-! ## Raw estimates at a single fiber

To get the estimate without any input regularity, note that on
any *single regular fiber* the conjugated differential operator
preserves support and regularity (not necessarily price). In
particular the source is a runner whenever the solution is. This
lets us deduce estimates just from existence and the kernel.

Here we need no uniformity in the inverse frequency and in fact
recover the *actual*, not normalized, wave covector.
-/

section
variable {φ : I → X → K} {μ : I → K} {θ : I → X → KV 4}

theorem waveK_dot {f : X → K} {x} (h : HolAt f x) (v : X) :
    v ⬝ᵥ waveK f x = 2 * K.pi * difZ f x v := by
  rw [waveK,dotProduct_smul,smul_eq_mul]
  congr 1
  conv_rhs => rw [← expandKV v]
  simp only [dotProduct,h.difZ_dir_sum,h.difZ_dir_smul,smul_eq_mul]

/-- The field is a modulated runner on W. -/
def Strips (D : Desk I X) (φ : I → X → K) (f : I → X → KC) : Prop :=
  ∃ g, D.Runner g ∧ D.Same f (modulate φ g)

open Filter in
theorem Strips.diff {f : I → X → KC} (h : Strips D φ f)
    (d : D.Ready) (m : Mode D φ μ θ) (s : D.Single) {v} (hv : Price 0 v) :
    Strips D φ (fun i x => difZ (f i) x v) := by
  let k (i : I) (x : X) := KC.I * (KC.ofK (μ i))⁻¹ * KC.ofK (v ⬝ᵥ θ i x)
  obtain ⟨q,b⟩ := s.has (fun i => KC.I * (KC.ofK (μ i))⁻¹)
  have hk : D.Has (q + (0 + -0.005)) k :=
    b.mul ((Fringe.const hv).dot m.theta).ofK
  obtain ⟨g,⟨p,u⟩,e⟩ := h
  have z : D.Runs (p-D.M.cost) (fun i x => difZ (g i) x v) :=
    u.diff_right d.cozy d.lined hv
  refine ⟨_, (u.smul hk d.lined).runner.add z.runner, fun i hi x hx w => ?_⟩
  have a := (m.valid i (s.reg hi) x hx w).2
  have eq : f i =ᶠ[nhdsZ x] (fun y => KC.wave (φ i y) * g i y) :=
    (d.nhds hi hx).mono fun y hy => e i hi y hy.1 (hy.2.mpr w)
  have slope : k i x = KC.I * KC.ofK (2 * K.pi * difZ (φ i) x v) := by
    unfold k
    rw [m.covector i (s.reg hi) x hx w,dotProduct_smul,smul_eq_mul,KC.ofK_mul,waveK_dot a,
      ← mul_assoc,mul_assoc KC.I,inv_mul_cancel₀ (m.live_ne i (s.reg hi) x hx w),mul_one]
  change difZ (f i) x v = KC.wave (φ i x) * (k i x * g i x + difZ (g i) x v)
  rw [difZ_congr eq,(hol_wave_at a).difZ_mul (u.runner.holAt d hi hx),
    dif_wave_at a,slope,mul_add]
  simp only [mul_assoc]

variable {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
variable {Z Z₀ : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  [Reps Z Z₀] [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀]
variable [Module KC Y] [IsScalarTower K KC Y] [Bins Y] [Binned Y] [Racked Y]
variable [Module KC Z] [IsScalarTower K KC Z] [Bins Z] [Binned Z] [Racked Z]
variable {d : D.Ready} {A : I → (X → Y) → X → Z}

theorem strips (m : Mode D φ μ θ) (s : D.Single)
    {F : I → (X → Y) → X → KC} (h : Mixes d.oven p F)
    {y} (u : D.Runner y) :
    Strips D φ (fun i => F i (modulate φ y i)) := by
  induction h with
  | input j =>
      exact ⟨fun i x => bin j (y i x),⟨_,u.choose_spec.bin j⟩,
        fun _ _ _ _ _ => bin_smul ..⟩
  | zero =>
      exact ⟨0,.zero,fun _ _ _ _ _ => (smul_zero _).symm⟩
  | mono _ _ ih => exact ih
  | add _ _ ih ik =>
      obtain ⟨f,b,e⟩ := ih
      obtain ⟨g,c,t⟩ := ik
      exact ⟨_, b.add c, (e.add t).trans fun _ _ _ _ _ => (smul_add ..).symm⟩
  | @mul _ _ c _ hc _ ih =>
      obtain ⟨f,b,e⟩ := ih
      refine ⟨_, (b.choose_spec.smul (show D.Has _ c from hc) d.lined).runner, ?_⟩
      intro i hi x hx w
      exact (congrArg (c i x * ·) (e i hi x hx w)).trans (mul_left_comm ..)
  | diff _ hv ih => exact ih.diff d m s hv

/-- Family phased equation. -/
def Equation (D : Desk I X) (φ : I → X → K) (A : I → (X → Y) → X → Z)
    (f : I → X → Z) (y : I → X → Y) : Prop :=
  ∀ i ∈ D.P.s, Phased D.M.s (φ i) (A i) (f i) (y i)

namespace Equation
variable {f g : I → X → Z} {y z : I → X → Y}

theorem out (e : Equation D φ A f y) (h : Cooks d.oven p A)
    (u : D.Runner y) {i x} (hi : i ∈ D.P.s) (hx : x ∈ D.M.s) (w : (i,x) ∉ D.W) :
    f i x = 0 :=
  (smul_eq_zero.mp ((e i hi x hx).symm.trans
    (h.of_eventually_zero i (u.mod_out d φ hi hx w)))).resolve_left (KC.wave_ne_zero _)

theorem source (e : Equation D φ A f y)
    (h : Cooks d.oven p A) (m : Mode D φ μ θ) (s : D.Single)
    (u : D.Runner y)
    (c : D.On fun i x => Price q (f i x)) :
    D.Runs q f := by
  apply Racked.hem_iff.mpr
  intro j
  obtain ⟨g,k,t⟩ := strips m s (h j) u
  have v : D.Runner fun i x => bin j (f i x) := by
    refine ⟨_,k.choose_spec.congr ?_⟩
    rintro ⟨i,x⟩ ⟨hi,hx⟩
    change g i x = bin j (f i x)
    by_cases w : (i,x) ∈ D.W
    · apply (smul_right_inj (KC.wave_ne_zero (φ i x))).mp
      rw [smul_eq_mul,smul_eq_mul,← bin_smul,← e i hi x hx]
      exact (t i hi x hx w).symm
    · rw [k.vanish hi hx w, e.out h u hi hx w, bin_zero]
  exact v.runs fun i hi x hx w => by
    rw [Pi.zero_apply,Pi.zero_apply,sub_zero]
    exact Racked.price_iff.mp (c i hi x hx w) j

theorem sub (e : Equation D φ A f y) (t : Equation D φ A g z)
    (h : Cooks d.oven p A) (m : Mode D φ μ θ) (s : D.Single)
    (u : D.Runner y) (v : D.Runner z) :
    Equation D φ A (f-g) (y-z) := by
  intro i hi x hx
  rw [Pi.sub_apply f,Pi.sub_apply (f i)]
  by_cases w : (i,x) ∈ D.W
  · rw [smul_sub,← e i hi x hx,← t i hi x hx]
    simp only [Pi.sub_apply,smul_sub]
    have r := hol_wave_at (m.valid i (s.reg hi) x hx w).2
    exact h.map_sub (Oven.fringe_tame _ _ hi hx w) (r.smul' (u.holAt d hi hx))
      (r.smul' (v.holAt d hi hx))
  · rw [e.out h u hi hx w,t.out h v hi hx w,sub_self,smul_zero]
    exact h.of_eventually_zero i ((u.sub v).mod_out d φ hi hx w)

end Equation
end

/-! ## Exterior keys -/

variable [CarrierTheory]

namespace Ship
namespace Sailing
variable {s : Ship I} (a : s.Sailing D)
include a

theorem aug_returns : ReturnsRaw D (fun i => Phased D.M.s (s.φ i) (s.aug i)) where
  solve := a.solve
  compare one _ _ _ y y' u v e t c := by
    have eq := Equation.sub e t a.aug_cooks a.mode one u v
    have k := u.sub v
    obtain ⟨z,h,r⟩ := a.solve (eq.source a.aug_cooks a.mode one k c)
    have diff := eq.sub (fun i hi => r i (one.reg hi)) a.aug_cooks a.mode one k h.runner
    rw [sub_self] at diff
    have zero := a.kernel one (k.sub h.runner)
      (fun i hi x hx _ => (diff i hi x hx).trans (smul_zero _))
    intro i hi x hx w
    have e0 : y i x - y' i x - z i x = 0 := zero i hi x hx w
    rw [sub_eq_zero.mp e0]
    exact (h.slice hi).price hx

theorem aug_key : Key D (fun i => Phased D.M.s (s.φ i) (s.aug i)) :=
  Key.of_narrow a.aug_scales (fun _ k => (a.narrow k).aug_returns)

end Sailing

variable {E : Exterior} {φ : I → X → K} {μ : I → K} {θ T : I → X → KV 4}

theorem first_order (e : E.Ready) (l : D.Lined) (p : Patch D E)
    (m : Mode D φ μ θ) (t : Slice D θ T) :
    Key D (fun i => Phased D.M.s (φ i) (Waves.Rack E.physical (colorV (T i)))) ∧
    Key D (fun i => Phased D.M.s (φ i) (Waves.Axle E.physical (colorV (T i)))) :=
  let s : Ship I := ⟨E, φ, μ, θ, T, fun _ => 1,
    fun i x => μ i * 1 * (waveK (φ i) x ⬝ᵥ (E.inverse i x *ᵥ waveK (φ i) x))⟩
  have h : s.Ready D := ⟨e,l,p,t,m,fun _ _ _ _ _ => one_ne_zero,fun _ _ _ _ _ => rfl⟩
  ⟨h.rack_key,h.axle_key⟩

theorem exterior_keys (e : E.Ready) (l : D.Lined) : ExteriorKeys D E where
  rack p m t := (first_order e l p m t).1
  axle p m t := (first_order e l p m t).2
  full := e.full
  pure {φ μ θ Δ T t j} p m r c k :=
    let s : Ship I := ⟨E,φ,μ,θ,T,fun _ => 1,Δ⟩
    have h : s.Sailing D :=
      ⟨⟨e,l,e.full p,r,m.toMode,fun _ _ _ _ _ => one_ne_zero,m.square⟩,
        .inl ⟨t,j,p,c,k,fun _ => rfl,m.delta⟩⟩
    h.aug_key
  mixed {φ μ θ ρ Δ T} p m r :=
    let s : Ship I := ⟨E,φ,μ,θ,T,ρ,Δ⟩
    have h : s.Sailing D :=
      ⟨⟨e,l,p,r,m.toMode,m.valid_spacing,m.square⟩,
        .inr ⟨m.spacing,m.delta,m.inverse⟩⟩
    h.aug_key

end Ship

end

open ZoomCalc

private theorem price_smul [Zoom] {Y : Type}
    [AddCommGroup Y] [Module KC Y] [Prices Y] [Arcs Y]
    [Bins Y] [Binned Y] [Racked Y] :
    PriceSMul KC Y := by
  constructor
  intro p q a y ha hy
  exact Racked.price_iff.mpr fun i => by rw [bin_smul]; exact ha.mul (Racked.price_iff.mp hy i)

theorem theory [ArcTheory] [ElemTheory] [PorchTheory] [SpoolTheory] [GenericTheory]
    [IntegrationTheory] [Waves.GaugeTheory] [CarrierTheory] : Theory where
  optical := key_optical
  exterior := Ship.exterior_keys
  collar _ _ := by
    let := @price_smul
    exact collar_keys fun _ _ _ _ k h b => coarse k h b

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Mono.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono
