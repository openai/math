module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Calibrate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Measuring bends and rank during tuning

On an approximate Newton family of gliders, we want to tune two knobs
to meet bend requirements and a Wronskian rank test. We want good
control as the knobs vary, including high derivatives.

* The two measurements: `toneR` (Wronskian) and `tackR` (bend),
  the Newton models; `tone`, `tack` on actual gliders.
  In taking the Newton model for tone, spin enters as a primitive of
  the meridional area density.
* Nondegeneracy of these measurements on the Newton family:
  finite order of vanishing for tone, and (main annulus)
  transverse zero for tack.
* A tool for the area principle: `Shine.gathered` (integration).
* Control on zoom families satisfying the Badge approximation
  condition. `Badge.tack_shine`, `Badge.tone_ray`: our measurements
  have staged accuracy over their Newton models. For tone we
  additionally assume `Pulse`, the area principle in value.
* The Wronskian prefactors: `Ghost.chime_eq`, `Ghost.boost_eq`.

# Tuning on the knobs

Choose knobs so the bend reading is on target (close enough) and
the Wronskian signal not too small. To solve first for an exact bend
reading, take the inverse on the standard model then a shrinking
fixed point argument on K. Finally offset the knobs for the
Wronskian, using a Schwarz estimate.

# The bend offset and axial slope tests

After tuning and through further changes at high price we have
`Zones`: in particular, the bends at the crossings have been
tuned to the desired accuracy.

* By symmetry and a second-derivative estimate on the bend
  quantity, this accuracy largely persists for offsets a small
  constant times the square root of target bend.
* The axial slope on the upper-right arc has a good upper tube:
  off the right vertex, negative in the Newton limit; at the vertex,
  zero with small initial derivative (use bend) and a cubic turn of
  the good sign.

Thus, with appropriate mark windows, we have all the `Thrust` tests
for the glider geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Skiff

set_option autoImplicit false

@[expose] public section
noncomputable section

section

section
/-! ## The Newton models -/

open ZoomCalc Ultra ZoomCalc.Cart Sailor
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Filter Topology

/-- Angular average of the meridional pose determinant. -/
def average (r : Roll ℝ) (p : ℝ) : ℝ :=
  (∫ s in (0:ℝ)..(2*Real.pi), pose r p s) / (2*Real.pi)

/-- Standard model for the *normalized change* in spin angle. -/
def spin (h : Harbor) (r : Roll ℝ) (p : ℝ) : ℝ :=
  -(2/9) * ∫ x in h.p..p, average r x

def resonance (h : Harbor) (r : Roll ℝ) :=
  wrR r.Φ (fun p => r.mean p 0) (spin h r)

/-- Standard tuning test. -/
def toneR (c : Cruiser) (h : Harbor) (θ : KnobR) :=
  resonance h (star c h θ) (keel h θ)

variable {c : Cruiser} {h : Harbor} {θ : KnobR} {e : ℝ}

theorem smooth_keel (a : h.Safe) : ContDiffAt ℝ ∞ (keel h) 0 :=
  contDiffAt_const.mul a.runs.E_reg.self_of_nhds

theorem track (a : h.Safe) :
    Tendsto (fun θ => (θ,keel h θ)) (𝓝 0) (𝓝 (0,h.p)) :=
  tendsto_id.prodMk_nhds (smooth_keel a).continuousAt

theorem Sound.nominal_at (a : Sound c h) :
    ∀ᶠ θ in 𝓝 0, Nominal c h θ (h.f.E θ) :=
  (tendsto_id.prodMk_nhds a.safe.runs.E_reg.self_of_nhds.continuousAt).eventually a.nominal

theorem Nominal.area (a : Nominal c h θ e) :
    average (star c h θ) (swap h e) = -h.ε * h.f.areaD θ e := by
  unfold average Test.Family.areaD
  rw [← mul_div_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  unfold pose zs
  rw [a.pitch,a.z]
  simp only [detPairR, Pi.smul_apply, smul_eq_mul]
  ring

private theorem iter_scale (f : ℝ → ℝ) (d : ℝ) (x) (n : ℕ) :
    iteratedDeriv n (fun t => f (d*t)) x = d^n * iteratedDeriv n f (d*x) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ']
    rw [show deriv (fun t => f (d*t)) = (fun t => d * deriv f (d*t))
      from funext fun _ => deriv_comp_mul_left .., iteratedDeriv_const_mul_field, ih,
      ← mul_assoc, pow_succ']

/-- Local FTC for the area primitive. -/
def Spinning (c : Cruiser) (h : Harbor) :=
  ∀ᶠ x in 𝓝 ((0 : KnobR),h.p),
    HasDerivAt (fun p => ∫ t in h.p..p, average (star c h x.1) t)
      (average (star c h x.1) x.2) x.2

theorem Spinning.vel (b : Spinning c h) (a : Sound c h) :
    ∀ᶠ θ in 𝓝 0, deriv (spin h (star c h θ)) =ᶠ[𝓝 (keel h θ)]
      (fun p => (-(2/9) * -h.ε) * h.f.areaD θ (-h.ε * p)) := by
  have t : Tendsto (fun x : KnobR × ℝ => (x.1,-h.ε*x.2)) (𝓝 (0,h.p)) (𝓝 (0,h.f.E 0)) := by
    conv_rhs => rw [← swap_twice a.safe (h.f.E 0)]
    exact continuousAt_fst.prodMk_nhds (tendsto_const_nhds.mul continuousAt_snd)
  have e := ((t.eventually a.nominal).and b).eventually_nhds
  filter_upwards [(track a.safe).eventually e] with θ hθ
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hθ] with p hp
  dsimp only [id_eq] at hp
  have h₁ := hp.1.area
  rw [show swap h (-h.ε*p) = p from swap_twice a.safe p] at h₁
  rw [mul_assoc, ← h₁]
  exact (hp.2.const_mul _).deriv

/-- Wronskian scaling. -/
theorem tone_model (a : Sound c h) (b : Spinning c h) :
    toneR c h =ᶠ[𝓝 0] (fun θ => (-(2/9) * -h.ε) * h.f.wr h.V θ) := by
  filter_upwards [a.nominal_at, b.vel a] with θ n v
  let r := star c h θ
  let e := h.f.E θ
  let p := keel h θ
  let g p' := r.mean p' 0
  let f x := (h.f.path θ x).ℓ
  have vf : r.Φ =ᶠ[𝓝 p] (fun x => h.f.phi h.V θ (-h.ε*x)) :=
    n.nearby.mono fun _ t => t.Φ
  have vg : g =ᶠ[𝓝 p] (fun x => f (-h.ε*x)) :=
    n.nearby.mono fun _ t => t.mean.trans t.ℓ
  have ht : -h.ε * p = e := swap_twice a.safe _
  let C : Fin 3 → ℝ := ![1,1,-(2/9)]
  let R (i : Fin 3) := (-h.ε)^(i.val+1)
  let M := h.f.wrMat h.V θ e
  let N := Matrix.of fun i j => C j * M i j
  have eq : matR r.Φ g (spin h r) p = Matrix.of fun i j => R i * N i j := by
    ext i j
    fin_cases j
    · change iteratedDeriv (i.val+1) r.Φ p = R i * (1 * iteratedDeriv (i.val+1) (h.f.phi h.V θ) e)
      rw [vf.iteratedDeriv_eq,iter_scale,ht,one_mul]
    · change iteratedDeriv (i.val+1) g p = R i * (1 * iteratedDeriv (i.val+1) f e)
      rw [vg.iteratedDeriv_eq,iter_scale,ht,one_mul]
    · change iteratedDeriv (i.val+1) (spin h r) p = (-h.ε)^(i.val+1) *
        (-(2/9) * iteratedDeriv i.val (h.f.areaD θ) e)
      change deriv (spin h r) =ᶠ[𝓝 p] _ at v
      rw [iteratedDeriv_succ',v.iteratedDeriv_eq,iteratedDeriv_const_mul_field,
        iter_scale,ht,pow_succ]
      ring
  have rn : (∏ i, R i) = 1 := by
    rcases a.safe.sign with t|t <;> norm_num [Fin.prod_univ_three,R,t]
  have cn : (∏ j, C j) = -(2/9) := by simp [Fin.prod_univ_three,C]
  have nn : N.det = -(2/9) * M.det := by rw [← cn]; exact Matrix.det_mul_row ..
  change (matR r.Φ g (spin h r) p).det * deriv r.Φ p =
    _ * (M.det * deriv (h.f.phi h.V θ) e)
  rw [eq,Matrix.det_mul_column,rn,one_mul,nn,vf.deriv_eq,deriv_comp_mul_left,ht]
  rw [smul_eq_mul]
  ring

/-- A finite-order rank test. -/
def Audible (m : ℕ) (g : KnobR → ℝ) :=
  ∃ u : KnobR, iteratedDeriv m (fun t : ℝ => g (t • u)) 0 ≠ 0

theorem audible {m} (a : Sound c h) (b : Spinning c h)
    (ha : Audible m (h.f.wr h.V)) : Audible m (toneR c h) := by
  obtain ⟨u,hu⟩ := ha
  refine ⟨u,?_⟩
  have t : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).smul (tendsto_const_nhds (x := u))
  have e : (fun t : ℝ => toneR c h (t • u)) =ᶠ[𝓝 0]
      (fun t => (-(2/9) * -h.ε) * h.f.wr h.V (t • u)) :=
    t.eventually (tone_model a b)
  let f (t : ℝ) := h.f.wr h.V (t • u)
  rw [e.iteratedDeriv_eq,iteratedDeriv_const_mul_field _ f]
  exact mul_ne_zero (by rcases a.safe.sign with h'|h' <;> norm_num [h']) hu

/-! ## Bend measurement -/

open Entrance Test

def crossing : Fin 2 → ℝ := ![0,Real.pi]

/-- The two readings, at the equator crossings. -/
def tackR (c : Cruiser) (h : Harbor) (θ : KnobR) : KnobR :=
  fun i => bend (star c h θ) (keel h θ) (crossing i)

def factor (o : Orbit) (s : ℝ) : ℝ := -(o.ℓ^3) * mag (o.w s) * (2:ℝ)⁻¹

private theorem speed {o : Orbit} {v} (h : o.Solves v e) (s) :
    0 < dotProduct (o.w s) (o.w s) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (h.w_ne s)
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩

private theorem mag_ne {o : Orbit} {v} (h : o.Solves v e) (s) :
    mag (o.w s) ≠ 0 :=
  (Real.sqrt_pos.2 (speed h s)).ne'

private theorem bend_solves {o : Orbit} {v} (h : o.Solves v e) (s) :
    detPairR (deriv (deriv o.z) s) (deriv o.z s) = factor o s * o.B v s := by
  rw [second_z h,deriv_z h]
  simp [detPairR,factor,Orbit.B,dotProduct,Fin.sum_univ_two,Orbit.normal]
  field_simp [mag_ne h s]
  ring

def scales (h : Harbor) (θ : KnobR) : KnobR := fun i => factor (h.f.mid θ) (crossing i)

theorem tack_model (a : Sound c h) :
    tackR c h =ᶠ[𝓝 0] scales h * h.f.bends h.V := by
  filter_upwards [a.nominal_at] with θ n
  funext i
  change detPairR (deriv (deriv ((star c h θ).z (swap h (h.f.E θ)) 0)) (crossing i))
    (deriv ((star c h θ).z (swap h (h.f.E θ)) 0) (crossing i)) = _
  rw [n.z,bend_solves n.solves]
  fin_cases i <;> rfl

private theorem scales_ne (a : h.Safe) (i) : scales h 0 i ≠ 0 :=
  mul_ne_zero (mul_ne_zero
    (neg_ne_zero.mpr (pow_ne_zero _ (solves a).ell_pos.ne'))
    (mag_ne (solves a) _)) (by norm_num)

private theorem scales_diff (a : h.Safe) : DifferentiableAt ℝ (scales h) 0 := by
  apply differentiableAt_pi.mpr
  intro i
  have d := a.runs.runs.self_of_nhds
  have idE := contDiffAt_id.prodMk a.runs.E_reg.self_of_nhds
  let w θ := (h.f.mid θ).w (crossing i)
  have r := idE.prodMk (contDiffAt_const (c := crossing i))
  have f := (d.2.2 (crossing i)).2.1.comp 0 r
  have dw : DifferentiableAt ℝ w 0 := f.differentiableAt (by simp)
  have dl := (d.2.1.comp 0 idE).differentiableAt (by simp)
  have ds : DifferentiableAt ℝ (fun θ => dotProduct (w θ) (w θ)) 0 := by
    apply DifferentiableAt.fun_sum
    intro j _
    have t := differentiableAt_pi.mp dw j
    exact t.mul t
  have t := ((dl.pow 3).neg.mul (ds.sqrt (speed (solves a) _).ne'))
  exact t.mul (differentiableAt_const _)

def Locked (f : KnobR → KnobR) :=
  f 0 = 0 ∧ Function.Injective (fderiv ℝ f 0)

theorem Locked.diff {f : KnobR → KnobR} (h : Locked f) :
    DifferentiableAt ℝ f 0 := by
  by_contra n
  obtain ⟨x,y,hne⟩ := exists_pair_ne KnobR
  exact hne (h.2 (by rw [fderiv_zero_of_not_differentiableAt n]; rfl))

theorem tack_locked (a : Sound c h) (e : Locked (h.f.bends h.V)) :
    Locked (tackR c h) := by
  constructor
  · rw [(tack_model a).eq_of_nhds, Pi.mul_apply,e.1,mul_zero]
  · rw [(tack_model a).fderiv_eq, fderiv_mul (scales_diff a.safe) e.diff,e.1,zero_smul,add_zero]
    intro x y h
    apply e.2
    funext i
    exact mul_left_cancel₀ (scales_ne a.safe i) (congrFun h i)

end

section
/-! ## Integration -/

open ZoomCalc Ultra Sailor
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Filter Set Topology

/-! ## Real primitives -/

variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]

def cumulate (a : ℝ) (f : R × ℝ → ℝ) (x : R × ℝ) :=
  ∫ t in a..x.2, f (x.1,t)

structure Clear (a : ℝ) (f : R × ℝ → ℝ) (x : R × ℝ) : Prop where
  reg (t) : t ∈ uIcc a x.2 → ContDiffAt ℝ ∞ f (x.1,t)

namespace Clear
open SmoothBranching.Extensions
variable {a : ℝ} {f : R × ℝ → ℝ} {x : R × ℝ}

theorem smooth (h : Clear a f x) : ContDiffAt ℝ ∞ (cumulate a f) x := by
  apply contDiffAt_const.integral contDiffAt_id.snd
    (r₀ := fun y => f (y.1.1,y.2)) _ (by simp)
  exact fun t ht => (h.reg t ht).comp (x,t) (f := fun y => (y.1.1,y.2))
    (contDiffAt_id.fst.fst.prodMk contDiffAt_id.snd)

theorem ftc (h : Clear a f x) : ∀ᶠ z in 𝓝 x,
    HasDerivAt (fun t => cumulate a f (z.1,t)) (f z) z.2 := by
  let s := {y | ContDiffAt ℝ 1 f y}
  have m : {x.1} ×ˢ uIcc a x.2 ⊆ interior s := by
    rintro ⟨u,t⟩ ⟨(rfl : u = _),ht⟩
    have r : ContDiffAt ℝ 1 _ _ := (h.reg t ht).of_le (by simp)
    exact mem_interior_iff_mem_nhds.mpr (r.eventually (by simp))
  obtain ⟨U,V,o,p,i,j,k⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc isOpen_interior m
  obtain ⟨l,r,hc,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp (p.mem_nhds (j right_mem_uIcc))
  filter_upwards [continuousAt_fst (o.mem_nhds (i (mem_singleton _))),
    continuousAt_snd (isOpen_Ioo.mem_nhds hc)] with z hz hw
  have e (t) (ht : t ∈ V) : ContinuousAt (fun t => f (z.1,t)) t := by
    have d : ContDiffAt ℝ 1 f (z.1,t) := interior_subset (@k (z.1,t) ⟨hz,ht⟩)
    exact d.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have sub : uIcc a z.2 ⊆ V :=
    uIcc_subset_uIcc_union_uIcc.trans
      (union_subset j ((ordConnected_Ioo.uIcc_subset hc hw).trans hv))
  refine intervalIntegral.integral_hasDerivAt_right ?_
    (ContinuousAt.stronglyMeasurableAtFilter p e _ (hv hw)) (e _ (hv hw))
  exact ContinuousOn.intervalIntegrable (fun t ht => (e t (sub ht)).continuousWithinAt)

end Clear

/-! ## K primitive -/

variable [Zoom]
variable {A : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [RepsCart A R]

def gather (a : ℝ) (f : A × K → K) (x : A × K) :=
  integralZ (boxZ (K.real a) x.2) (fun t => f (x.1,t))

structure Reach (a : ℝ) (U : Set (A × K)) : Prop where
  mem {x : A × K} : x ∈ U → ∀ {t}, t ∈ uIcc (K.real a) x.2 → (x.1,t) ∈ U
  std {x : A × K} : x ∈ U → ∀ {z}, Shadows x.2 z →
    ∀ {t}, t ∈ uIcc a z → (x.1,K.real t) ∈ U

variable {a : ℝ} {U : Set (A × K)} {f : A × K → K} {f₀ : R × ℝ → ℝ}

theorem Glint.clear (h : Glint U f f₀) (r : Reach a U)
    {x y} (hx : x ∈ U) (s : Shadows x y) : Clear a f₀ y := by
  have : ShadowReps A R := RepsCart.shadowReps
  exact ⟨fun t ht => h.smooth (r.std hx s.snd ht) (s.fst.pair (.real _))⟩

variable {w : ℝ} {t : Dial}

omit [NormedAddCommGroup R] [NormedSpace ℝ R] [Module K A] [Cart A] [RepsCart A R] in
theorem slice_lifts (h : Adapted w U f) (r : Reach a U)
    {x} (hx : x ∈ U) :
    LiftsOn (fun z => f (x.1,z)) (uIcc (K.real a) x.2) :=
  h.lifts.comp (.pair (.const _) .id) fun _ => r.mem hx

theorem Glint.gathered [IntegrationTheory] [TransferTheory] [ArcTheory] [FilterTheory]
    (h : Glint U f f₀) (b : Berth (t.w 0) U) (r : Reach a U) :
    Glint U (gather a f) (cumulate a f₀) := by
  obtain ⟨g,p⟩ : ∃ g : A × K → K, Glint U g (cumulate a f₀) :=
    ⟨_, .lift fun _ hx _ s => (h.clear r hx s).smooth⟩
  have q := p.shine (d := 0+1) b
  have dg := q.ad 0 (Nat.zero_le _)
  have df := (h.cut t.nonneg b.bank b.limited).adapted
  have gc := q.last.start.congr₀ (g₀ := f₀) (fun _ hx _ s =>
    (h.clear r hx s).ftc.mono fun _ d => d.deriv)
  have der {x} (hx : x ∈ U) : HasDifZ (fun z => g (x.1,z)) x.2 1 (f x) := by
    have k : HolAt (fun z => g (x.1,z)) x.2 :=
      (dg.atZ hx).comp (f := fun z => (x.1,z)) ((HolAt.const _).pair .id)
    have eq : difZ (fun z => g (x.1,z)) x.2 1 = f x :=
      (gc.eq_shadowZ hx (b.limited _ hx)).trans (h.eq_shadowZ hx (b.limited _ hx)).symm
    exact eq ▸ k.hasDifZ 1
  have pair (u z) (hz : (u,z) ∈ U) : HasDifZ (fun t => g (u,t)) z 1 (f (u,z)) :=
    der hz
  refine p.congr fun x hx => ?_
  have hz := r.mem hx left_mem_uIcc
  have base : g (x.1,K.real a) = 0 :=
    (p.read hz (b.limited _ hz) ((Reads.rep _).pair (.real a))).eq .zero
      (.of_forall (by simp [cumulate]))
  calc
    g x = g x - g (x.1,K.real a) := by rw [base,sub_zero]
    _ = gather a f x :=
      (integralZ_eq_sub (slice_lifts dg r hx) (slice_lifts df r hx)
        (fun z hz => pair x.1 z (r.mem hx (Ioo_subset_Icc_self hz)))).symm

private theorem box_disc {a x y s : K} (hs : s ∈ unitZ.set) (h : y ∈ disc w x) :
    Cart.boxMap a y s ∈ disc w (Cart.boxMap a x s) := by
  rw [unitZ_set_k] at hs
  have p : Price 0 s := Price.one.of_le hs.1 hs.2
  change High w (a + (y-a)*s - (a + (x-a)*s))
  rw [add_sub_add_left_eq_sub,← sub_mul,sub_sub_sub_cancel_right]
  simpa only [add_zero] using (h : High w (y-x)).mul_price p

omit [NormedAddCommGroup R] [NormedSpace ℝ R] [Module K A] [Cart A] [RepsCart A R] in
theorem ad_gather [IntegrationTheory] (h : Adapted w U f)
    (b : Bank w U) (r : Reach a U) : Adapted w U (gather a f) where
  lifts := by
    unfold gather
    refine liftsOn_boxZ (.const _) LiftsOn.id.snd ?_
    refine h.lifts.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) ?_
    intro z hz
    exact r.mem hz.1 (by simpa only [boxZ_set_k] using hz.2)
  hol x hx := by
    intro g hg hd
    unfold gather
    refine arc_boxZ (.const _) hg.snd ?_ ?_
    · intro y hy
      rw [boxZ_set_k]
      exact slice_lifts h r (b x hx (hd hy))
    intro s hs
    have bm := Cart.mapsTo_boxMap (K.real a) x.2 hs
    rw [boxZ_set_k] at bm
    refine h.hol _ (r.mem hx bm) (hg.fst.pair ?_) ?_
    · exact (Arc.const _).add ((hg.snd.sub (.const _)).mul (.const _))
    · rw [disc_prod] at hd ⊢
      exact fun y hy => ⟨(hd hy).1, box_disc hs (hd hy).2⟩

theorem Shine.gathered [IntegrationTheory] [GenericTheory] [TransferTheory] [ArcTheory] [FilterTheory]
    {f : ℕ → A × K → K} {d : ℕ}
    (h : Shine t d U f f₀) (r : Reach a U) :
    Shine t d U (fun i => gather a (f i)) (cumulate a f₀) where
  berth := h.berth
  start := h.start.gathered h.berth r
  ad i hi := ad_gather (h.ad i hi) (h.berth.step i) r
  link i hi x hx := by
    have : ShadowReps A R := RepsCart.shadowReps
    obtain ⟨_,s⟩ := h.berth.limited _ hx
    unfold gather
    rw [← integralZ_sub, ← zero_add (t.cost d i)]
    apply price_integralZ_finite
    · rw [boxZ_mass_k]
      exact s.snd.price.sub (.real _)
    · rw [boxZ_set_k]
      exact (slice_lifts (h.ad _ hi) r hx).sub (slice_lifts (h.ad _ hi.le) r hx)
    · rw [boxZ_set_k]
      exact fun z hz => h.link i hi _ (r.mem hx hz)

end

section
/-! ## Zoom measurements -/

open ZoomCalc Ultra Sailor
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Set

variable [Zoom] {c : Cruiser} {h : Harbor} {t : Dial} {d : ℕ}
variable {r : ℕ → Knob → Roll K}

/-! ## Listening near the center -/

def soundings (h : Harbor) (t : Dial) :=
  knobs t ×ˢ {p : K | Shadows p h.p}

theorem sounding_berth : Berth (t.w 0) (soundings h t) :=
  knob_berth.prod ⟨fun _ hp _ hd => Shadows.on_disc hp (disc_anti t.nonneg hd),
    fun _ hp => Shadows.limited hp⟩

theorem sounding_sub (a : Sound c h) :
    soundings h t ⊆ spanK c h t :=
  fun _ hx => ⟨hx.1,a.onDeck hx.2⟩

theorem sounding_reach : Reach h.p (soundings h t) where
  mem hx _ hp := by
    refine ⟨hx.1,?_⟩
    have s := Shadows.real h.p
    rcases mem_uIcc.mp hp with ⟨l,u⟩|⟨l,u⟩
    · exact s.squeeze hx.2 l u
    · exact Shadows.squeeze hx.2 s l u
  std hx z sz x hx' := by
    rw [sz.uniq hx.2,uIcc_self] at hx'
    rw [show x = h.p from hx']
    exact ⟨hx.1,Shadows.real _⟩

/-- Moving pitch as read on K. -/
def prow (h : Harbor) := shadowZ Knob K (keel h)

def tack (h : Harbor) (r : Knob → Roll K) (θ : Knob) : Knob :=
  fun i => (r θ).bend (prow h θ) (K.real (crossing i))

theorem prow_glint [TransferTheory] (a : h.Safe) :
    Glint (knobs t) (prow h) (keel h) := by
  refine .lift fun _ hx θ s => ?_
  rw [s.uniq (knob_shadow hx)]
  exact smooth_keel a

theorem prow_shadow [TransferTheory] (a : h.Safe) {θ} (hx : θ ∈ knobs t) :
    Shadows (prow h θ) h.p :=
  (prow_glint a).shadow hx (knob_shadow hx)

theorem Badge.tack_shine [TransferTheory] [ArcTheory] [FilterTheory]
    (b : Badge c h t (d+2) r (star c h)) (a : Sound c h) :
    Shine t d (knobs t) (fun i => tack h (r i)) (tackR c h) := by
  refine .pi fun j => ?_
  have p := b.bend_shine.comp (knob_berth (t := t))
    (.pair (.pair .id (prow_glint a.safe)) (.const (.real (crossing j))))
    fun _ hx => ⟨⟨hx,a.onDeck (prow_shadow a.safe hx)⟩,Limited.real _⟩
  dsimp only at p
  exact p

/-! ## Area primitive -/

def wake (r : Roll K) (p : K) : K :=
  integralZ (boxZ 0 (2*K.pi)) (r.poseDet p) / (2*K.pi)

def whirl (h : Harbor) (r : Roll K) (p : K) :=
  -(2/9) * integralZ (boxZ (K.real h.p) p) (wake r)

theorem rim_reach : Reach 0 (rim c h t) where
  std hx _ _ _ _ := ⟨hx.1,Limited.real _⟩
  mem hx _ hp := by
    refine ⟨hx.1,?_⟩
    rcases mem_uIcc.mp hp with ⟨l,u⟩|⟨l,u⟩
    exact (Limited.real _).squeeze hx.2 l u
    exact Limited.squeeze hx.2 (.real _) l u

namespace Badge
variable [TransferTheory] [ArcTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]

theorem wake_shine (b : Badge c h t (d+1) r (star c h)) (a : Sound c h) :
    Shine t d (soundings h t)
      (fun i x => wake (r i x.1) x.2)
      (fun y => average (star c h y.1) y.2) := by
  let l := 2*Real.pi
  have n := sounding_berth (h := h) (t := t)
  have q := (b.pose_shine.gathered rim_reach).comp n
    (.pair .id (.const (.real l))) (fun _ hx => ⟨sounding_sub a hx,Limited.real _⟩)
  have p := q.mul ((Glint.const (.real l⁻¹)).shine n)
  have hl : K.real l = 2*K.pi := by
    simp only [l,map_mul,map_ofNat]; rfl
  simp only [cumulate,gather,map_inv₀,map_zero,hl] at p
  simp only [wake,average,div_eq_mul_inv]
  exact p

theorem spinning (b : Badge c h t (d+1) r (star c h)) (a : Sound c h) :
    Spinning c h := by
  have m : (0,K.real h.p) ∈ soundings h t := ⟨mem_disc_self,.real _⟩
  exact ((b.wake_shine a).start.clear sounding_reach m (.pair .zero (.real _))).ftc

theorem whirl_shine (b : Badge c h t (d+1) r (star c h)) (a : Sound c h) :
    Shine t d (soundings h t)
      (fun i x => whirl h (r i x.1) x.2)
      (fun y => spin h (star c h y.1) y.2) := by
  have k : Reads (-(2/9) : K) (-(2/9)) := by
    simpa only [map_neg,map_div₀,map_ofNat] using Reads.real (-(2/9))
  have p := ((Glint.const k).shine sounding_berth).mul
    ((b.wake_shine a).gathered sounding_reach)
  unfold cumulate gather at p
  exact p

end Badge

/-! ## Normalized spin -/

def yaw (h : Harbor) (L : K) (r : Roll K) (p : K) :=
  (r.Ω p - r.Ω (K.real h.p)) / L^2

/-- Wronskian test with spin angle rescaled by length squared. -/
def chime (h : Harbor) (L : K) (r : Roll K) :=
  Slope.wr r.Φ (fun p => r.mean p 0) (yaw h L r)

def tone (h : Harbor) (L : K) (r : Knob → Roll K) (θ : Knob) :=
  chime h L (r θ) (prow h θ)

structure Pulse (h : Harbor) (L : K) (t : Dial) (d : ℕ)
    (r : Knob → Roll K) : Prop where
  one : t.n = 1
  memo {θ} : θ ∈ knobs t → ∀ p, Shadows p h.p →
    Price (t.cost d 0) (yaw h L (r θ) p - whirl h (r θ) p)

section
variable [TransferTheory] [ArcTheory]

theorem Badge.cast (b : Badge c h t d r (star c h)) (a : Sound c h) (f) :
    Shine t d (soundings h t)
      (fun i x => (r i x.1).val f (vec3 x.2 0 0))
      (fun y => (star c h y.1).val f (vec3 y.2 0 0)) :=
  (b.span f).comp sounding_berth .id (sounding_sub a)

def motorSpin (h : Harbor) (L : K) : ℕ → Roll K → K → K
  | 0 => whirl h
  | _+1 => yaw h L

variable [FilterTheory] [GenericTheory] [IntegrationTheory] {L : K}

theorem Badge.motor_spin (b : Badge c h t (d+1) r (star c h)) (a : Sound c h)
    (p : Pulse h L t d (r 1)) :
    Shine t d (soundings h t)
      (fun i x => motorSpin h L i (r i x.1) x.2)
      (fun y => spin h (star c h y.1) y.2) := by
  have m := b.whirl_shine a
  refine ⟨m.berth,m.start,?_,?_⟩
  · have v := b.cast a .Ω
    have j := v.comp m.berth (.pair Glint.id.fst (.const (.real h.p)))
      (fun _ hx => ⟨hx.1,.real _⟩)
    rintro (_|i) hi
    · exact m.ad _ hi
    · simp only [motorSpin,yaw,div_eq_mul_inv]
      exact ((v.ad _ hi).sub (j.ad _ hi)).mul (.const _)
  · intro i hi x hx
    obtain rfl : i = 0 := by have := p.one; omega
    rw [← sub_add_sub_cancel _ (whirl h (r 1 x.1) x.2)]
    exact (p.memo hx.1 _ hx.2).add (m.link 0 hi x hx)

theorem Badge.tone_ray (b : Badge c h t (d+3+1) r (star c h)) (a : Sound c h)
    (p : Pulse h L t (d+3) (r 1)) :
    Ray (t.w 1) d (knobs t) (tone h L (r 1)) (toneR c h) := by
  have q := wr_shine (d := d) (U := soundings h t) (t := t)
    (f := fun i θ => (r i θ).Φ)
    (g := fun i θ p => (r i θ).mean p 0)
    (h := fun i θ => motorSpin h L i (r i θ))
    (f₀ := fun θ => (star c h θ).Φ)
    (g₀ := fun θ p => (star c h θ).mean p 0)
    (h₀ := fun θ => spin h (star c h θ))
    ((b.cast a .Φ).lower (Nat.le_succ _))
    ((b.cast a (.mean 0)).lower (Nat.le_succ _))
    (b.motor_spin a p)
  have k := q.comp knob_berth (.pair .id (prow_glint a.safe))
    (fun _ hx => ⟨hx,prow_shadow a.safe hx⟩)
  dsimp only at k
  have v := k.ray le_rfl
  rw [p.one] at v
  exact v

end

/-! ## Wronskian factors -/

open scoped Matrix

private theorem wr_rule {φ g w g' w' : K → K} {x a b : K}
    (hg : ∀ n v, iterZ (n+1) g' x v = a * iterZ (n+1) g x v)
    (hw : ∀ n v, iterZ (n+1) w' x v = b * iterZ (n+1) w x v) :
    Slope.wr φ g' w' x = a * b * Slope.wr φ g w x := by
  let m : Fin 3 → K := ![1,a,b]
  have e : Slope.mat φ g' w' x = Matrix.of fun i j => m j * Slope.mat φ g w x i j := by
    ext i j
    fin_cases j <;> simp [Slope.mat,m,hg,hw]
  have p : (∏ j, m j) = a * b := by simp [Fin.prod_univ_three,m]
  rw [Slope.wr,Slope.wr,e,Matrix.det_mul_row,p,mul_assoc]

variable [TransferTheory] [ArcTheory] {q : Roll K} {w : ℝ} {p : K}

theorem Ghost.pitch_ray (g : Ghost c h w q) (f) :
    Ray w 4 (pitches c h) (fun p => q.val f (vec3 p 0 0))
      (fun p => (center c h).val f (vec3 p 0 0)) := by
  obtain ⟨t,z,k,rfl,v⟩ := g
  exact ((v.badge.span f).comp (pitch_berth t.nonneg) (.pair (.const .zero) .id)
    (fun _ hx => ⟨mem_disc_self,hx⟩)).ray k

theorem Ghost.chime_eq (g : Ghost c h w q) (hp : p ∈ pitches c h) (L : K) :
    chime h L q p = (L^2)⁻¹ * signal q p := by
  have v : HolAt q.Ω p := (g.pitch_ray .Ω).ad.atZ hp
  unfold chime signal
  rw [← one_mul (L^2)⁻¹]
  refine wr_rule (fun _ _ => (one_mul _).symm) ?_
  intro n z
  let c := q.Ω (K.real h.p)
  have eq : yaw h L q = fun x => (L^2)⁻¹ • (q.Ω x - c) :=
    funext fun _ => div_eq_inv_mul ..
  rw [eq,(v.sub (.const c)).iterZ_const_smul,v.iterZ_sub (.const c),
    iterZ_const_succ,sub_zero,smul_eq_mul]

theorem Ghost.boost_eq (g : Ghost c h w q) (hp : p ∈ pitches c h) (ut : K) :
    Slope.wr q.Φ (fun x => ut * q.mean x 0) q.Ω p = ut * signal q p := by
  have v : HolAt (fun x => q.mean x 0) p := (g.pitch_ray (.mean 0)).ad.atZ hp
  unfold signal
  conv_rhs => rw [← mul_one ut]
  exact wr_rule (fun _ _ => v.iterZ_const_smul ut _ _) (fun _ _ => (one_mul _).symm)

end

end

section

open ZoomCalc Ultra ZoomCalc.Cart Sailor
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Filter Topology Set

/-! ## Invert a bend test on the knobs -/

private theorem Locked.inverse {f : KnobR → KnobR}
    (h : Locked f) (s : ContDiffAt ℝ ∞ f 0) :
    ∃ g : KnobR → KnobR, g 0 = 0 ∧ ContDiffAt ℝ ∞ g 0 ∧
      ∀ᶠ x in 𝓝 0, f (g x) = x := by
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ f 0).toLinearMap h.2).toContinuousLinearEquiv
  have d : HasFDerivAt f (e : KnobR →L[ℝ] KnobR) 0 :=
    h.diff.hasFDerivAt
  have n : (∞ : ℕ∞ω) ≠ 0 := by simp
  have v := s.localInverse_apply_image d n
  have r := s.to_localInverse d n
  have a := (s.hasStrictFDerivAt' d n).eventually_right_inverse
  rw [h.1] at v r a
  exact ⟨_,v,r,a⟩

section
variable [Zoom] {t : Dial} {d : ℕ} {w : ℝ}

theorem knob_disc : knobs t = disc (t.w 0) 0 := rfl

theorem zero_mem_knobs : 0 ∈ knobs t := mem_disc_self

variable [TransferTheory] [ArcTheory]

theorem lock {f : ℕ → Knob → Knob} {f₀ : KnobR → KnobR}
    (h : Shine t d (knobs t) f f₀) (k : Locked f₀) (n : 0 < t.n)
    (hw : t.w 1 < w) (p : w ≤ t.cost d 0) {y : Knob} (hy : Price w y) :
    ∃ x : Knob, Price w x ∧ f 1 x = y := by
  have pos := (t.width 1).trans_lt hw
  obtain ⟨g₀,i,s,a⟩ := k.inverse (h.start.smooth zero_mem_knobs .zero)
  let g := shadowZ Knob Knob g₀
  have z : Shadows (0 : Knob) (0 : KnobR) := .zero
  have hol : Hol g (disc 0 0) := z.hol_shadowZ_disc s
  have gz : g 0 = 0 :=
    (z.reads_shadowZ s .zero).eq .zero (.of_forall i)
  let F x := y - (f 1 x - f 0 x)
  have rise := t.increase (show 0 ≤ 1 from Nat.zero_le _)
  let D : Set Knob := disc (t.w 1) 0
  have sub : D ⊆ knobs t := disc_anti rise
  have H : Hol F D := (Hol.const y).sub (((h.ad 1 n).hol 0 zero_mem_knobs).sub
    (((h.ad 0 n.le).hol 0 zero_mem_knobs).mono sub))
  have v {x} (hx : x ∈ D) : Price w (F x - 0) := by
    rw [sub_zero]
    exact hy.sub ((h.link 0 n x (sub hx)).mono p)
  have m : MapsTo F D (disc 0 0) := fun _ hx => (v hx).high pos
  have vp : ∀ x ∈ D, Price w (g (F x) - 0) := by
    intro x hx
    have u := hol.price_sub_disc (fun _ he => (z.on_disc he).price_shadowZ s)
      (m hx) mem_disc_self (v hx)
    rwa [gz,sub_zero (0 + w),zero_add] at u
  have b := BasinZ.of_hol (hol.comp H m) vp hw
  obtain ⟨x,hx,e⟩ : ∃ x ∈ D, g (F x) = x := ⟨_,b.spec⟩
  have paid := vp x hx
  rw [e,sub_zero] at paid
  refine ⟨x,paid,?_⟩
  have sx := z.on_disc (m hx)
  have rx : Reads x (g₀ (rep (F x))) := by
    have j : Reads (g (F x)) (g₀ (rep (F x))) := sx.reads_shadowZ s (.rep _)
    rwa [e] at j
  have fx : f 0 x = F x :=
    (h.start.read (sub hx) (knob_berth.limited _ (sub hx)) rx).eq (.rep _)
      (sx.rep_tendsto.eventually a)
  unfold F at fx
  rw [sub_sub_eq_add_sub,eq_sub_iff_add_eq,add_comm y] at fx
  exact add_left_cancel fx

/-! ## Varying for the Wronskian test -/

variable [FilterTheory]
variable {m : ℕ} {f : Knob → K} {f₀ : KnobR → ℝ}

theorem knock {U : Set Knob} (h : Ray w m U f f₀) (a : Audible m f₀)
    {x} (hx : x ∈ U) (sx : Shadows x (0 : KnobR))
    {r p : ℝ} (hr : w ≤ r) (hp : m * r < p) :
    ∃ y ∈ disc r x, Low p (f y) := by
  obtain ⟨v,nv⟩ := a
  let u : Knob := fun j => K.real (v j)
  let l (s : K) := x + s • u
  let g s := f (l s)
  have dir : Glint univ (fun z : Knob × K => z.1 + z.2 • u)
      (fun z : KnobR × ℝ => z.1 + z.2 • v) :=
    Glint.id.fst.add (.pi fun j => Glint.id.snd.mul (.const (.real (v j))))
  have low : Low 0 (iterZ m g 0 (fun _ => 1)) := by
    obtain ⟨t,k,_,e,b⟩ := h
    have q := (Shine.slide (d := 0) m (b.lower (by simp))
      b.berth dir (.const .zero) (fun _ hz => by simpa using hz)).shadow t.n le_rfl hx sx
    simp only [e,zero_add] at q
    exact q.low nv
  have line : MapsTo l (disc r 0) (disc r x) := by
    intro s hs
    have pu : Price 0 u := fun j => Price.real _
    change High r (x + s • u - x)
    simpa only [add_sub_cancel_left,sub_zero,add_zero] using
      (hs : High r (s-0)).smul_price pu
  have hol : Hol g (disc r 0) :=
    (h.ad.hol x hx).comp ((Hol.const _).add (Hol.id.smul (.const u)))
      (fun _ hs => disc_anti hr (line hs))
  by_contra! bad
  have q : ∀ s ∈ disc r 0, Price p (g s) := fun _ hs =>
    (not_not.mp (bad _ (line hs))).price
  have hit := hol.price_iterZ_disc' q mem_disc_self m (v := fun _ => 1) (fun _ => Price.one)
  exact low (hit.high (by linarith only [hp]))

end

/-! ## The two dials

The accuracy we can prove on unnormalized quantities (and in
particular, for bending) in main is higher than for normalized
spin from the rotor argument. We therefore use two dials.
-/

open Stage

variable [Request] [Design] [Block]

def tuners : Set Knob := disc (s 283) 0

def listen : Dial :=
  ⟨1, fun _ => s 283, fun _ => s 284, Nat.cast_nonneg _,
   monotone_const, fun _ => by price []⟩

def bendDial : Dial :=
  ⟨1, fun _ => s 283, fun _ => s 288, Nat.cast_nonneg _,
   monotone_const, fun _ => by price []⟩

theorem bend_cost : bendDial.cost 2 0 ≤ s 289 := by
  change (s 288 : ℝ) + (2:ℕ) * (s 283 : ℝ) ≤ _
  price []

theorem listen_cost {m : ℕ} (hm : m ≤ s 280) :
    listen.cost (m+4) 0 ≤ s 285 := by
  change (s 284 : ℝ) + ↑(m+4) * (s 283 : ℝ) ≤ _
  price [hm]

theorem tuner {θ : Knob} (p : Price (s 288) θ) : θ ∈ tuners := by
  change High (s 283) (θ - 0)
  rw [sub_zero]
  exact p.high (by price [])

variable {c : Cruiser} {h : Harbor} {z : Knob → Roll K}

/-- Accuracy we use on the roll itself. -/
def grade (l : Lane) : ℝ := if l = .main then s 289 else s 285

/-- A family within the required accuracy and having the
spin increment estimate of the rotor argument. We use a single
step over a standard baseline. -/
structure Hearing (l : Lane) (c : Cruiser) (h : Harbor) (L : K)
    (r : ℕ → Knob → Roll K) : Prop where
  badge {t : Dial} {d} : t.n = 1 → (∀ i, t.w i = s 283) → t.cost d 0 ≤ grade l →
    Badge c h t d r (star c h)
  rotor {θ} : θ ∈ tuners → ∀ p, Shadows p h.p →
    Price (s 285) (yaw h L (r 1 θ) p - whirl h (r 1 θ) p)

/-- The readings at a successful setting. -/
structure Pick (l : Lane) (h : Harbor) (L : K) (z : Knob → Roll K) (θ : Knob) : Prop where
  price : Price (s 288) θ
  bends : l = .main → ∀ j, High (1.9*hVal) (tack h z θ j - mon (1.9*hVal))
  sound : Low (s 430) (tone h L z θ)

variable {l : Lane} {L : K}

section
variable {r : ℕ → Knob → Roll K}

variable [TransferTheory] [ArcTheory] [FilterTheory]

theorem Hearing.align (b : Hearing .main c h L r) (a : Sound c h)
    (k : Locked (h.f.bends h.V)) :
    ∃ θ : Knob, Price (s 288) θ ∧
      ∀ η ∈ disc (2*hVal) θ, ∀ j, High (1.9*hVal) (tack h (r 1) η j - mon (1.9*hVal)) := by
  let target : Knob := fun _ => mon (1.9*hVal)
  have paid : Price (s 288) target := fun _ => (Price.mon _).mono (by price [])
  have vg : grade .main = s 289 := ite_eq_left rfl
  have m : Badge c h bendDial (0+2) r _ := b.badge rfl (fun _ => rfl) (vg.symm ▸ bend_cost)
  have v := m.tack_shine a
  have vc : (s 288 : ℝ) ≤ bendDial.cost 0 0 := by simp [bendDial,Dial.cost]
  have w : (s 283 : ℝ) < s 288 := by price []
  obtain ⟨θ,p,e⟩ := lock v (tack_locked a k) (Nat.zero_lt_succ _) w vc paid
  refine ⟨θ,p,?_⟩
  intro η hη j
  have mθ : θ ∈ knobs bendDial := tuner p
  have step : 1 ≤ bendDial.n := le_rfl
  have widen : (s 283 : ℝ) ≤ 2*hVal := by price []
  have q := ((v.ad 1 step).hol θ mθ).price_sub_disc
    (fun _ hx => v.price 1 step (disc_subset mθ hx))
    (disc_anti widen hη) mem_disc_self (hη : High _ (η - θ)).price
  rw [e] at q
  exact (q j).high (show 1.9*hVal < 0+2*hVal-(s 283:ℝ) by price [])

variable [GenericTheory] [IntegrationTheory]

theorem Hearing.pick (b : Hearing l c h L r) (a : Sound c h)
    (k : l = .main → Locked (h.f.bends h.V)) {m}
    (n : Audible m (h.f.wr h.V)) (hm : m ≤ s 280) :
    ∃ θ, Pick l h L (r 1) θ := by
  obtain ⟨θ,p,e⟩ : ∃ θ : Knob, Price (s 288) θ ∧
      (l = .main → ∀ η ∈ disc (2*hVal) θ, ∀ j,
        High (1.9*hVal) (tack h (r 1) η j - mon (1.9*hVal))) := by
    by_cases d : l = .main
    · subst l
      obtain ⟨θ,p,e⟩ := b.align a (k rfl)
      exact ⟨θ,p,fun _ => e⟩
    · exact ⟨0,.zero,fun e => (d e).elim⟩
  have here : θ ∈ knobs listen := tuner p
  have v := listen_cost hm
  have g : (s 285 : ℝ) ≤ grade l := by
    unfold grade; split
    · price []
    · exact le_rfl
  have t : Badge c h listen (m+3+1) r _ := b.badge rfl (fun _ => rfl) (v.trans g)
  have pulse : Pulse h L listen (m+3) (r 1) :=
    ⟨rfl,fun hx p hp => (b.rotor hx p hp).mono ((listen.cost_mono (Nat.le_succ _) _).trans v)⟩
  have ray := t.tone_ray a pulse
  have w : (s 283 : ℝ) ≤ 2*hVal := by price []
  have cost : m * (2*hVal) < s 430 := by price [hm]
  obtain ⟨η,mη,low⟩ := knock ray (audible a (t.spinning a) n) here (knob_shadow here) w cost
  have py : Price (s 288) (η - θ) := (mη : High _ _).price.mono (by price [])
  exact ⟨η, by simpa using py.add p, fun d => e d _ mη, low⟩

theorem Calibrated.pick [Ridge] [Loop] {u : Route l} (a : Calibrated u)
    (b : Hearing l u.c u.h L r) (hm : Loop.order ≤ s 280) :
    ∃ θ, Pick l u.h L (r 1) θ := by
  by_cases d : l = .main
  · have m := a.opened.main d
    exact b.pick a.sound (fun _ => ⟨m.equator,m.transverse⟩) m.rank hm
  · refine b.pick a.sound (fun e => (d e).elim) ?_ (Nat.zero_le _)
    exact ⟨0,by simpa using (a.opened.disk d).rank⟩

end

/-! ## How to supply hearing from a joint sheet approximation -/

def feedGrade (l : Lane) : ℝ := if l = .main then s 290 else s 286

theorem feed_gap : 0 < grade l ∧
    grade l + 10^11 * (s 280 : ℝ) < feedGrade l ∧
    110 * (s 280 : ℝ) < feedGrade l := by
  unfold grade feedGrade
  split <;> price []

theorem tuner_knobs : tuners ⊆ Glide.knobs := disc_anti (by price [])

/-- Hypotheses for the joint approximation. -/
structure Harp (l : Lane) (c : Cruiser) (h : Harbor) (L : K)
    (z : Knob → Roll K) (S : Knob → Sheet K) : Prop where
  joint : Adapted (s 280) (Glide.knobs ×ˢ h.base) (Function.uncurry S)
  pair : ∀ θ ∈ Glide.knobs, Paired h (S θ)
  fee : ∀ θ ∈ Glide.knobs, ∀ x ∈ h.base, Price (feedGrade l) (S θ x - h.target ((θ,0),x))
  fed : ∀ θ ∈ tuners, ∃ μ : Hy (Sheet ℝ),
    Checked c h (s 280) (S θ) μ ∧ z θ = roll c μ
  spin : ∀ θ ∈ tuners, ∀ p, Shadows p h.p →
    Price (s 285) (yaw h L (z θ) p - whirl h (z θ) p)

def twang (c : Cruiser) (h : Harbor) (z : Knob → Roll K) : ℕ → Knob → Roll K
  | 0, θ => ideal c h (θ,0)
  | _+1, θ => z θ

theorem tune_berth : Berth (s 283) (tuners ×ˢ panel c h) :=
  (knob_berth (t := listen)).prod (panel_berth listen.nonneg)

section

variable {S : Knob → Sheet K}
variable [TransferTheory] [GenericTheory]

theorem first_glint (a : Sound c h) (f) :
    Glint (tuners ×ˢ panel c h)
      (fun x => (ideal c h (x.1,0)).val f x.2)
      (fun y => (star c h y.1).val f y.2) := by
  have q : Glint (tuners ×ˢ panel c h)
      (fun x => ((x.1,(0:K)),x.2)) (fun y => ((y.1,(0:ℝ)),y.2)) :=
    .pair (.pair Glint.id.fst (.const .zero)) Glint.id.snd
  have v := (baseline_glint a f).comp q
    (fun _ hx => ⟨cabin_entry (Nat.cast_nonneg _) hx.1,hx.2.1⟩)
  exact v

variable [ArcTheory] [FilterTheory] [ElemTheory]

theorem Harp.joint_roll (b : Harp l c h L z S) (a : Sound c h) (f) :
    Adapted (s 283) (tuners ×ˢ panel c h) (fun x => (z x.1).val f x.2) := by
  have : Nonempty (Hy (Sheet ℝ)) := ⟨fun _ => 0⟩
  choose! G hg e using b.fed
  have m := Skiff.joint a (d := s 275) (W := s 283) (Nat.cast_nonneg _)
    (by price []) b.joint b.pair b.fee feed_gap.2.2 (by price []) G hg f
  refine (m.restrict (fun _ hx => ⟨hx.1,hx.2.1⟩)).congr fun _ hx y hy => ?_
  rw [e y.1 (tune_berth.bank _ hx hy).1]

theorem Harp.hearing (b : Harp l c h L z S) (a : Sound c h) :
    Hearing l c h L (twang c h z) := by
  refine ⟨?_, fun hθ => b.spin _ hθ⟩
  intro t d n w g f
  have e : knobs t = tuners := by unfold knobs; rw [w]; rfl
  rw [e]
  have B : Berth (t.w 0) (tuners ×ˢ panel c h) := by rw [w]; exact tune_berth
  have k := first_glint a f
  refine ⟨B,k,?_,?_⟩
  · rintro (_|i) hi
    · exact (k.cut t.nonneg B.bank B.limited).adapted
    rw [w]
    exact b.joint_roll a f
  intro i hi x hx
  obtain rfl : i = 0 := by omega
  change Price (t.cost d 0) ((z x.1).val f x.2 - (ideal c h (x.1,0)).val f x.2)
  obtain ⟨_,q,e⟩ := b.fed _ hx.1
  rw [e]
  have v := feed_gap (l := l)
  exact (q.price a (cabin_entry (Nat.cast_nonneg _) hx.1) (b.fee _ (tuner_knobs hx.1))
    _ v.1 v.2.1 _ _ hx.2.1).mono g

end

/-! ## The successful zones

On an appropriate width around the selected pitch, track the
bends and (unscaled) signal. For the bare construction, the roll
width estimates are good enough to obtain the zones from point
measurements. For later perturbations with narrower widths,
inherit zones through the same comparison that leads to
`Ghost.extend`.
-/

variable {q : Roll K} {p₀ : K} {w : ℝ}

structure Zones (l : Lane) (h : Harbor) (q : Roll K) (p₀ : K) : Prop where
  amid : Shadows p₀ h.p
  bends : l = .main → ∀ p, Price (4*hVal) (p-p₀) → ∀ j,
    High (1.9*hVal) (q.bend p (K.real (crossing j)) - mon (1.9*hVal))
  signal : ∀ p, Price (s 460) (p-p₀) → Low (s 440) (Skiff.signal q p)

theorem Zones.deck (z : Zones l h q p₀) (a : Sound c h) {p : K} (v : High 0 (p-p₀)) :
    p ∈ pitches c h :=
  a.onDeck (z.amid.on_disc v)

theorem Zones.move (z : Zones l h q p₀) {p'} (v : Price (s 460) (p'-p₀)) :
    Zones l h q p' where
  amid := z.amid.on_disc (v.high (by price []))
  bends d p hp := z.bends d p (hp.sub_trans (v.mono (by price [])))
  signal p hp := z.signal p (hp.sub_trans v)

variable [TransferTheory] [ArcTheory] [FilterTheory]

theorem Zones.extend (z : Zones l h q p₀) (g : Ghost c h w q)
    (a : Sound c h) {q' : Roll K} {w'} (hw : w ≤ w')
    (ad : ∀ f, Adapted w' (panel c h) (q'.val f))
    (link : ∀ f x, x ∈ panel c h →
      Price (s 450 + 4 * w') (q'.val f x - q.val f x)) :
    Ghost c h w' q' ∧ Zones l h q' p₀ := by
  obtain ⟨g',e,b⟩ := g.extend hw (by price [] : (0 : ℝ) < s 450) ad link
  refine ⟨g',z.amid,?_,?_⟩
  · intro d p hp j
    have m := b _ (z.deck a (hp.high (by price []))) _ (.real (crossing j))
    exact (m.high (by price [])).sub_trans (z.bends d p hp j)
  · intro p hp
    have m := e _ (z.deck a (hp.high (by price [])))
    simpa only [add_sub_cancel] using (z.signal p hp).add (m.high (by price []))

omit [TransferTheory] [FilterTheory] in
theorem Ray.move {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart A R]
    {U : Set A} {f : A → K} {f₀ : R → ℝ} {d}
    (r : Ray w d U f f₀) {x} (hx : x ∈ U) {p t : ℝ} {y}
    (v : Price p (y - x)) (i : w < p) (j : t < p - w) :
    High t (f y - f x) := by
  have b : Bank w U :=
    let ⟨_,_,k,_,b⟩ := r
    (b.berth.step _).mono k
  have m := (r.ad.hol x hx).price_sub_disc
    (fun _ hz => (r.limited (b _ hx hz)).price) (v.high i) mem_disc_self v
  rw [zero_add] at m
  exact m.high j

theorem Pick.zones {θ} (p : Pick l h L z θ)
    (a : Sound c h) (g : Ghost c h (s 283) (z θ))
    (low : Low DVal L) : Zones l h (z θ) (prow h θ) := by
  have hp : θ ∈ knobs listen := tuner p.price
  have sh := prow_shadow a.safe hp
  have here : prow h θ ∈ pitches c h := a.onDeck sh
  refine ⟨sh,?_,?_⟩
  · intro d x hx j
    let k := K.real (crossing j)
    have m : Price (4*hVal) ((x,k) - (prow h θ,k)) := by
      rw [Prod.mk_sub_mk,sub_self]
      exact hx.pair .zero
    have t := g.bend_ray.move (x := (prow h θ,k)) ⟨here,Limited.real _⟩ m (by price [])
      (t := 1.9*hVal) (by price [])
    exact t.sub_trans (p.bends d j)
  · have head := (low.pow 2).mul p.sound
    unfold tone at head
    rw [g.chime_eq here, mul_inv_cancel_left₀ ((low.pow 2).ne_zero)] at head
    have m := head.mono (q := s 440) (by price [])
    intro x hx
    have t := g.signal_ray.move here hx (by price []) (t := s 440) (by price [])
    simpa only [add_sub_cancel] using m.add t

omit [FilterTheory] in
theorem Zones.rank (z : Zones l h q p₀) (g : Ghost c h w q)
    (a : Sound c h) {ut : K} (low : Low (s 420) ut)
    {p} (hp : Price (s 460) (p - p₀)) :
    mon (s 450) < |Slope.wr q.Φ (fun x => ut * q.mean x 0) q.Ω p| := by
  rw [g.boost_eq (z.deck a (hp.high (by price [])))]
  exact (le_abs_self _).trans_lt (((Price.mon _).high (by price [])).abs_lt
    (low.mul (z.signal p hp)))

end

open ZoomCalc Ultra Sailor
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Set

namespace Arch

variable [Zoom] {f g : K → K}

/-- A derivative on limited times. -/
structure Next (f g : K → K) : Prop where
  lifts : LiftsOn f {x | Limited x}
  has {x} : Limited x → HasDifZ f x 1 (g x)

theorem Next.mean [IntegrationTheory] (n : Next f g) {x y : K}
    (lx : Limited x) (ly : Limited y) :
    ∃ t ∈ uIcc x y, f y - f x = g t * (y - x) := by
  suffices aux : ∀ a b, Limited a → Limited b → a < b →
      ∃ t ∈ uIcc a b, f b - f a = g t * (b - a) by
    rcases lt_trichotomy x y with h|rfl|h
    · exact aux x y lx ly h
    · exact ⟨_,left_mem_uIcc, by simp⟩
    · obtain ⟨t,ht,e⟩ := aux y x ly lx h
      rw [uIcc_comm]
      exact ⟨t,ht,by rw [← neg_sub, e, ← mul_neg, neg_sub]⟩
  intro a b la lb h
  obtain ⟨t,ht,e⟩ := mean_valueZ h
    (n.lifts.mono fun _ ht => la.squeeze lb ht.1 ht.2)
    (fun _ ht => n.has (la.squeeze lb ht.1.le ht.2.le))
  exact ⟨t,mem_uIcc.mpr (.inl ⟨ht.1.le,ht.2.le⟩),e⟩

variable {a : K}

def Parity (f : K → K) (a k : K) :=
  ∀ x : K, Limited x → f (a+a-x) = k * f x

theorem Parity.zero (p : Parity f a (-1)) (l : Limited a) : f a = 0 := by
  have h := p a l
  rw [add_sub_cancel_right] at h
  linarith only [h]

theorem Parity.step {k} (p : Parity f a k) (l : Limited a) (n : Next f g) :
    Parity g a (-k) := by
  intro x hx
  have h := ((n.has hx).const_smul k).dir_smul (-1)
  rw [neg_one_smul,neg_one_smul,smul_eq_mul,← neg_mul] at h
  refine (n.has ((l.add l).sub hx)).uniq (h.congr_line ?_)
  filter_upwards [disc_mem_nhdsZ 0] with t ht
  have lt := (Shadows.zero.on_disc ht).limited
  simp only [smul_eq_mul,mul_neg,mul_one]
  rw [← p _ (hx.add lt.neg)]
  congr 1
  ring

theorem Next.half [IntegrationTheory] (n : Next f g) {x} (hx : Shadows x 0) (h : 0 ≤ x) :
    ∃ t, Shadows t 0 ∧ 0 ≤ t ∧ f x = f 0 + g t * x := by
  obtain ⟨t,ht,e⟩ := n.mean .zero hx.limited
  rw [uIcc_of_le h] at ht
  rw [sub_zero] at e
  exact ⟨t,Shadows.zero.squeeze hx ht.1 ht.2,ht.1,by rw [← e,add_sub_cancel]⟩

/-- Starting tangent, small curvature, negative fourth. -/
theorem fall [IntegrationTheory] {v w j k : K → K} {b : K}
    (n : Next v w) (m : Next w j) (l : Next j k)
    (e : Parity v 0 (-1))
    (neg : ∀ x, Shadows x 0 → k x < 0) (small : w 0 < b) (pos : 0 < b)
    {x} (sx : Shadows x 0) (hx : 0 ≤ x) : v x < b := by
  have p : Parity j 0 (-1) := by simpa using (e.step .zero n).step .zero m
  obtain ⟨u,su,hu,eu⟩ := n.half sx hx
  obtain ⟨t,st,ht,et⟩ := m.half su hu
  obtain ⟨q,sq,_,eq⟩ := l.half st ht
  rw [p.zero .zero,zero_add] at eq
  rw [eu,e.zero .zero,zero_add]
  have a : w u ≤ w 0 := by
    rw [et,eq]
    exact add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg q sq).le ht) hu)
  exact (mul_le_mul_of_nonneg_right (a.trans small.le) hx).trans_lt
    (mul_lt_of_lt_one_right pos (sx.lt .one zero_lt_one))

theorem squeezed {x y t : K} {r : ℝ} (sx : Shadows x r)
    (sy : Shadows y r) (h : t ∈ uIcc x y) :
    Shadows t r ∧ |t-x| ≤ |y-x| := by
  rcases mem_uIcc.mp h with ⟨l,u⟩|⟨l,u⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonneg (sub_nonneg.mpr (l.trans u))]
    exact ⟨sx.squeeze sy l u,sub_le_sub_right u _⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr u),abs_of_nonpos (sub_nonpos.mpr (l.trans u))]
    exact ⟨sy.squeeze sx l u,neg_le_neg (sub_le_sub_right l _)⟩

theorem drift [IntegrationTheory] {k} (n : Next f g) (m : Next g k) {r : ℝ}
    (e : Parity f a 1) (sa : Shadows a r) {c : K}
    (bound : ∀ t, Shadows t r → |k t| ≤ c) {x} (sx : Shadows x r) :
    |f x - f a| ≤ c * |x-a| * |x-a| := by
  obtain ⟨u,h,eu⟩ := n.mean sa.limited sx.limited
  obtain ⟨su,hu⟩ := squeezed sa sx h
  obtain ⟨t,j,et⟩ := m.mean sa.limited su.limited
  rw [(e.step sa.limited n).zero sa.limited,sub_zero] at et
  rw [eu,et,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (bound _ (squeezed sa su j).1) hu (abs_nonneg _)
      ((abs_nonneg _).trans (bound a sa))) (abs_nonneg _)

variable {c : Cruiser} {h : Harbor} {w : ℝ}
variable {p : K} {q : Roll K}

/-- Data for slope and bend tests at one pitch. -/
structure Wall (c : Cruiser) (h : Harbor) (w : ℝ) (q : Roll K) (p : K) : Prop where
  ghost : Ghost c h w q
  sh : Shadows p h.p
  here : p ∈ pitches c h
  rev : q.Reversible p 0
  loop : q.Loops p 0 (2*K.pi)

def knot (i : Fin 2) := K.real (crossing i)

theorem Wall.parity (b : Wall c h w q p) (i) :
    Parity (fun t => q.z p 0 t 0) (knot i) 1 ∧ Parity (fun t => q.z p 0 t 1) (knot i) (-1) := by
  have swap (t) :
      q.pos p 0 (knot i + knot i - t) = Roll.reflect (q.pos p 0 t) := by
    rw [← b.rev.pos]
    obtain rfl|rfl : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    · rw [show knot 0 = 0 from map_zero _]
      simp
    · rw [show knot 1 + knot 1 - t = -t + 2*K.pi by rw [show knot 1 = K.pi from rfl]; ring]
      funext j
      exact b.loop (.pos j) _
  constructor
  · intro t _
    rw [one_mul]
    exact congrFun (swap t) 2
  · intro t _
    rw [neg_one_mul]
    exact congrFun (swap t) 3

variable [ArcTheory]

theorem Wall.next (b : Wall c h w q p)
    {d} {g : K × K → K} {g₀ : ℝ × ℝ → ℝ}
    (v : Ray w d (circleDom c h) g g₀) :
    Next (fun t => g (p,t)) (fun t => difZ (fun s => g (p,s)) t 1) where
  lifts := v.ad.lifts.comp (.pair (.const _) .id) (fun _ ht => ⟨b.here,ht⟩)
  has ht := ((v.ad.atZ (x := (p,_)) ⟨b.here,ht⟩).comp
    ((HolAt.const p).pair .id)).hasDifZ _

theorem Wall.next_i (b : Wall c h w q p)
    {d} {g : K × K → Knob} {g₀ : ℝ × ℝ → KnobR}
    (v : Ray w d (circleDom c h) g g₀) (i) :
    Next (fun t => g (p,t) i) (fun t => difZ (fun s => g (p,s)) t 1 i) where
  lifts := (v.ad.lifts.comp (.pair (.const p) .id) (fun _ ht => ⟨b.here,ht⟩)).apply i
  has ht := (((v.ad.atZ (x := (p,_)) ⟨b.here,ht⟩).comp
    ((HolAt.const p).pair .id)).hasDifZ _).apply i

def wave (q : Roll K) (p : K) (t : K) :=
  difZ (q.zs p) t 1

variable [TransferTheory] [FilterTheory]

omit [FilterTheory] in
theorem Wall.odd (b : Wall c h w q p) (i) :
    Parity (fun t => q.zs p t 0) (knot i) (-1) :=
  (b.parity i).1.step (.real _) (b.next_i b.ghost.axis 0)

theorem Wall.even (b : Wall c h w q p) (i) :
    Parity (q.bend p) (knot i) 1 := by
  have l : Limited (knot i) := .real _
  have v₀ := b.odd i
  have v₁ : Parity (fun t => q.zs p t 1) (knot i) 1 := by
    rw [← neg_neg (1 : K)]
    exact (b.parity i).2.step l (b.next_i b.ghost.axis 1)
  have n j : Next (fun t => q.zs p t j) (fun t => wave q p t j) :=
    b.next_i b.ghost.axis.last j
  intro x hx
  have eq : q.bend p = fun t => detPair (wave q p t) (q.zs p t) := rfl
  rw [eq]
  unfold detPair
  simp only [v₀ x hx,v₁ x hx,v₀.step l (n 0) x hx,v₁.step l (n 1) x hx]
  ring

def cost (c : Cruiser) (h : Harbor) (i : Fin 2) : ℝ :=
  |deriv (deriv (bend (center c h) h.p)) (crossing i)| + 1

theorem Wall.bend_bound [IntegrationTheory] (b : Wall c h w q p) (i)
    {x} (sx : Shadows x (crossing i)) :
    |q.bend p x - q.bend p (knot i)| ≤ K.real (cost c h i) * |x-knot i| * |x-knot i| := by
  have m := b.ghost.bend_ray
  refine drift (b.next m) (b.next m.last) (b.even i) (.real _) ?_ sx
  intro t st
  have l : (p,t) ∈ circleDom c h := ⟨b.here,st.limited⟩
  have sk := m.last.last.shadow l (b.sh.pair st)
  exact (sk.abs.lt (.real _) (lt_add_one _)).le

omit [Zoom] [ArcTheory] [TransferTheory] [FilterTheory] in
theorem fourth (a : Sound c h) :
    iteratedDeriv 4 (fun t => (h.f.mid 0).z t 0) 0 =
      deriv (deriv (deriv (deriv ((center c h).z h.p 0)))) 0 0 := by
  rw [a.z]
  have r (t) := (a.safe.runs.runs.self_of_nhds.2.2 t).1
  have v : ContDiff ℝ ∞ (h.f.mid 0).z :=
    contDiff_iff_contDiffAt.mpr fun t => (r t).comp t (contDiffAt_const.prodMk contDiffAt_id)
  have eq (f : ℝ → KnobR) (s : ContDiff ℝ ∞ f) :
      deriv (fun t => f t 0) = fun t => deriv f t 0 := by
    funext t
    exact (hasDerivAt_pi.mp (s.differentiable (by simp) t).hasDerivAt 0).deriv
  have k {f : ℝ → KnobR} (s : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
    ContDiff.deriv' (by simpa)
  iterate 4 rw [iteratedDeriv_succ]
  rw [iteratedDeriv_zero,eq _ v,eq _ (k v),eq _ (k (k v)),eq _ (k (k (k v)))]

theorem Wall.unit (b : Wall c h w q p) (a : Sound c h) :
    Low 0 (q.zs p 0 1) := by
  have sh := b.ghost.axis.last.shadow (x := (p,0)) ⟨b.here,.zero⟩ (b.sh.pair .zero)
  refine (sh.apply 1).low ?_
  change deriv ((center c h).z h.p 0) 0 1 ≠ 0
  rw [a.z]
  have t := (norm_le_pi_norm _ 1).trans_lt (Entrance.angle_close a.safe 0)
  rw [Real.norm_eq_abs, Pi.sub_apply, show Test.tangent 0 1 = 1 from Real.cos_zero] at t
  exact ne_of_gt (by linarith only [(abs_lt.mp t).1])

theorem Wall.bow [IntegrationTheory] (b : Wall c h w q p) (a : Sound c h)
    {n} (m : h.f.Main h.V n) {d r : ℝ}
    (v : High d (q.bend p (knot 0) - mon d)) (i : r < d)
    (s : K) (h₀ : 0 ≤ s) (h₁ : s ≤ 0.2) :
    q.zs p s 0 < mon r := by
  have t : Shadows (0.2 : K) (0.2 : ℝ) := by
    norm_num
    exact Shadows.one.div (.ofNat _) (by norm_num)
  obtain ⟨x,sx⟩ := Limited.zero.squeeze t.limited h₀ h₁
  obtain hx|hx := (sx.nonneg h₀).lt_or_eq
  · have k := (b.ghost.axis.last.shadow (x := (p,s)) ⟨b.here,sx.limited⟩ (b.sh.pair sx)).apply 0
    refine (k.lt .zero ?_).trans (mon_pos r)
    change deriv ((center c h).z h.p 0) x 0 < 0
    rw [a.z,Entrance.deriv_z (Entrance.solves a.safe)]
    exact mul_neg_of_pos_of_neg (Entrance.solves a.safe).ell_pos (m.slope hx (sx.le t h₁))

  subst x
  have e := b.odd 0
  rw [show knot 0 = 0 from map_zero _] at v e
  have d₁ := b.ghost.axis.last
  refine fall (b.next_i d₁ 0) (b.next_i d₁.last 0) (b.next_i d₁.last.last 0)
    e ?_ ?_ (mon_pos _) sx h₀
  · intro x hx
    have k := d₁.last.last.last.shadow (x := (p,x)) ⟨b.here,hx.limited⟩ (b.sh.pair hx)
    exact (k.apply 0).lt .zero ((fourth a) ▸ m.fall)
  · have v' := v.price.add (Price.mon d)
    rw [sub_add_cancel] at v'
    change Price d (wave q p 0 0 * q.zs p 0 1 - wave q p 0 1 * q.zs p 0 0) at v'
    rw [e.zero .zero, mul_zero, sub_zero] at v'
    have f := v'.div (b.unit a)
    rw [sub_zero, mul_div_cancel_right₀ _ (b.unit a).ne_zero] at f
    exact (le_abs_self _).trans_lt (f.high i).abs_lt_mon

theorem Wall.offset [IntegrationTheory] (b : Wall c h w q p)
    (i : Fin 2) {d r δ : ℝ}
    (v : High d (q.bend p (knot i) - mon d))
    (hr : 0 < r) (ed : r+r = d)
    (tiny : cost c h i * (2*δ)^2 < 1/(2*10^7)) {x}
    (hx : |x-knot i| ≤ 2 * (K.real δ * mon r)) :
    |q.bend p x - mon d| < mon d / 10^7 := by
  rw [← mul_assoc] at hx
  have z := ((Shadows.ofNat 2).mul (.real δ)).price.mul (Price.mon r)
  rw [zero_add] at z
  have t := (z.of_abs_le (hx.trans (le_abs_self _))).high hr
  have g := b.bend_bound i ((Shadows.real _).on_disc t)
  have bound : |q.bend p x - q.bend p (knot i)| < mon d / (2*10^7) := calc
    _ ≤ K.real (cost c h i) * |x - knot i|^2 := by rw [sq, ← mul_assoc]; exact g
    _ ≤ K.real (cost c h i) * (2*K.real δ * mon r)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _)
        ((Shadows.real _).pos (by unfold cost; positivity)).le
    _ = K.real (cost c h i * (2*δ)^2) * mon d := by
      rw [← ed,mon_add,map_mul,map_pow,map_mul,map_ofNat]
      ring
    _ < K.real (1/(2*10^7)) * mon d := mul_lt_mul_of_pos_right
        ((Shadows.real _).lt (.real _) tiny) (mon_pos _)
    _ = _ := by rw [map_div₀,map_one,map_mul,map_pow,map_ofNat,map_ofNat]; ring
  have lo := (ExactPrice.mon d).low.div
    ((Shadows.ofNat 2).mul ((Shadows.ofNat 10).pow 7)).price (by norm_num)
  rw [sub_zero] at lo
  have j := v.abs_lt lo
  rw [abs_of_pos (div_pos (mon_pos _) (by norm_num))] at j
  refine (abs_sub_le _ (q.bend p (knot i)) _).trans_lt ((add_lt_add bound j).trans_eq ?_)
  ring

end Arch

open Arch Filter Topology Motor Stage

variable {l : Lane} {u : Route l}

structure Fits (u : Route l) (δ : ℝ) : Prop where
  pos : 0 < δ
  tiny : δ < 0.01
  fee (i) : cost u.c u.h i * (2*δ)^2 < 1/(2*10^7)

theorem exists_fits (u : Route l) : ∃ δ, Fits u δ := by
  have b : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i, cost u.c u.h i * (2*δ)^2 < 1/(2*10^7) := by
    refine eventually_all.mpr fun i => ?_
    apply (isOpen_lt (by fun_prop) continuous_const).mem_nhds
    simp
  obtain ⟨δ,p,q,r⟩ := ((eventually_mem_nhdsWithin).and
    (((eventually_lt_nhds (by norm_num : (0 : ℝ) < 0.01)).and b).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  exact ⟨δ,p,q,r⟩

/-- Mark window coefficient. -/
def Route.δ (u : Route l) := (exists_fits u).choose

theorem Route.fits (u : Route l) : Fits u u.δ := (exists_fits u).choose_spec

variable [Request] [Design] [Block]

theorem Route.interior {H : ℝ} (h : 2/u.δ < H) {x : K} (hx : Window u.δ x) :
    Engine.Interior (K.real H) (x / unitOff .base) := by
  have p := u.fits.pos
  have hp : 1 < H := ((lt_div_iff₀ p).mpr (by linarith only [u.fits.tiny])).trans h
  have t : 0 < unitOff .base := mon_pos _
  have s := Shadows.real H
  constructor
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left ((le_div_iff₀ t).mpr hx.1)
      (s.pos (zero_lt_one.trans hp)).le)
    exact Shadows.one.lt (s.mul ((Shadows.real _).div (.ofNat _) (by norm_num)))
      (by linarith only [(div_lt_iff₀ p).mp h])
  · exact ((div_le_iff₀ t).mpr hx.2).trans_lt ((Shadows.real _).lt s
      (by linarith only [hp,u.fits.tiny]))

/-- The mark windows, not restricting private. -/
def Marks (u : Route l) (m : Motor.Mark K) :=
  u.P.Main → Window u.δ m.Rmark ∧ Window u.δ m.Lmark

variable [Ridge] [Loop]

theorem Calibrated.sees (a : Calibrated u) {p : K} (sh : Shadows p u.h.p) :
    u.P.u.Room p 0 :=
  let right := (Shadows.ofNat 100).mul (.real u.W)
  ⟨(sh.sub (.real u.h.p)).abs.lt right
      (by rw [sub_self,abs_zero]; exact mul_pos (by norm_num) a.pos),
    Shadows.zero.abs.lt right (by rw [abs_zero]; exact mul_pos (by norm_num) a.pos)⟩

theorem Calibrated.thrust [Board.Theory] [ArcTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] (a : Calibrated u)
    {e : Engine} {k} {m : Motor.Mark K} {w H : ℝ}
    (base : e.mag = .base)
    (fuel : e.Fueled u.P 1 k)
    (ghost : Ghost u.c u.h w e.roll)
    (zones : Zones l u.h e.roll m.p₀)
    (low : Low (s 420) e.boost.ut)
    (marks : Marks u m)
    (fee : 2/u.δ < H) :
    e.Thrust u.P (K.real H) m := by
  have wall {p} (d : e.Near m.p₀ p) :
      Wall u.c u.h w e.roll p ∧ Price (4*hVal) (p-m.p₀) := by
    rw [Engine.Near,base] at d
    have v := (Price.mon hVal).pow 4
    norm_num at v
    have t := v.of_abs_le (d.trans (le_abs_self _))
    have sh := zones.amid.on_disc (t.high (by price []))
    have r := a.more (a.sees sh)
    refine ⟨⟨ghost,sh,a.sound.onDeck sh,fuel.rev r,fuel.loops r _ ?_⟩,t⟩
    rw [Turn,div_self (mul_ne_zero (by norm_num) K.pi_pos.ne')]
    exact IntK.one
  constructor
  · intro h
    rw [base]
    exact Route.interior fee (marks h).1
  · intro h
    rw [base]
    exact Route.interior fee (marks h).2
  · intro h p x d j
    obtain ⟨b,t⟩ := wall d
    obtain ⟨i,hx⟩ : ∃ i, |x-knot i| ≤ 2 * (K.real u.δ * unitOff .base) := by
      rcases j with j|j
      · use 0
        rw [show knot 0 = 0 from map_zero _, sub_zero]
        exact j.trans (mul_le_mul_of_nonneg_left (marks h).1.2 (by norm_num))
      · exact ⟨1, j.trans (mul_le_mul_of_nonneg_left (marks h).2.2 (by norm_num))⟩
    rw [base,Pattern.depth,ite_eq_left h]
    exact b.offset i (zones.bends h p t i) (r := 0.95*hVal) (by price [])
      (by ring) (u.fits.fee i) hx
  · intro h p d
    obtain ⟨b,t⟩ := wall d
    rw [base]
    exact b.bow a.sound (a.opened.main h) (zones.bends h p t 0)
      (r := hVal) (by price [])
  · intro p d
    rw [base] at d ⊢
    exact zones.rank ghost a.sound low ((Price.mon _).of_abs_le (d.trans (le_abs_self _)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Skiff
