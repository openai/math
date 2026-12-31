module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj.Canopy.Defect
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Scene
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj.Canopy

open scoped Names

open_stabilization_methods

/-!
# Launching from a Jordan lift

We construct a ramped force and arrange the desired projection
of its deck defect. The key is to separate off the gauge part
before ramping. We work with forces extended ("wrapped") from D.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter Topology SmoothBranching.Ultra SmoothBranching.Distr Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Branching.Ha SmoothBranching.Ha Play.Ray
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open scoped _root_.ContDiff _root_.Matrix

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "M" => V 4

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}
variable [Cal.SiteCore] (c : Canopy b)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Nice (f : Ground E) : Prop where
  profile : Profile ⊤ f
  fading : c.Fading f.uncurry

variable {c} {f g : Ground E}

def ink (a : ℝ → ℝ) (f : Ground E) : Ground E := fun t => a t • f t

lemma Nice.add (hf : c.Nice f) (hg : c.Nice g) : c.Nice (f + g) :=
  ⟨hf.profile.add hg.profile, hf.fading.add hg.fading⟩

lemma Nice.sub (hf : c.Nice f) (hg : c.Nice g) : c.Nice (f - g) :=
  ⟨hf.profile.sub hg.profile, hf.fading.sub hg.fading⟩

lemma Nice.ink (hf : c.Nice f) {a} (ha : ContDiff ℝ ∞ a) : c.Nice (ink a f) :=
  have hc : ContDiff ℝ ∞ (fun x : M => a (x 0)) := ha.comp (contDiff_apply ..)
  ⟨⟨hc.smul hf.profile.cd, fun t => (hf.profile.per t).const_smul _⟩,
    hf.fading.smul (.smooth hc)⟩

omit [Cal.SiteCore] in
def inkL (a : ℝ → ℝ) : Ground E →ₗ[ℝ] Ground E where
  toFun := ink a
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' r f := funext fun t => smul_comm (a t) r (f t)

variable [FiniteDimensional ℝ E] (c)

def shawl : (M → E) →ₗ[ℝ] Ground E where
  toFun f := Ground.curry (c.wrap f)
  map_add' f g := by rw [map_add]; rfl
  map_smul' a f := by rw [map_smul]; rfl

lemma uncurry_shawl (f) : (c.shawl f).uncurry = c.wrap (E := E) f := Ground.uncurry_curry _

variable [MoldStencilAPI]

lemma nice {f : M → E} (hf : c.Fading f) : c.Nice (c.shawl f) :=
  ⟨⟨by rw [c.uncurry_shawl]; exact hf.wrap_cd, c.stats.per _⟩, by
    rw [c.uncurry_shawl]; exact hf.wrap⟩

lemma shawl_echo {f g : M → E} (h : ∀ y ∈ c.D, f (y + tx b.P 0) = g y) (t) :
    c.shawl f (t + b.P) = c.shawl g t := by
  funext z
  simpa only [← tx_add, add_zero] using! wrap_echo h (tx t z)

end

/-! ## Gauge operator -/

def load (b : Scope e n) (a : Ground M) (x : M) :=
  (matrixN b x)⁻¹ *ᵥ (b.τ.scene.B b.τ.u a).uncurry x

def liftG (a : Ground M) := c.shawl (load b a)

include c in
lemma shape : Shape ⊤ b.τ.scene := by
  rw [c.shrink]
  exact c.hut.right.shape

include c in
lemma env_cd : ContDiff ℝ ∞ (b.τ.scene.env b.τ.u).uncurry :=
  (Shape.env (k := ⊤) (by simpa using c.shape) _ _).cd

include c in
lemma env_periodic : Function.Periodic (b.τ.scene.env b.τ.u) b.P := by
  rw [c.shrink]
  exact c.hut.right.periodic.shrink.env _ c.hall.periodic

include c in
private lemma push_cd (a : Ground M) : ContDiff ℝ ∞ (b.τ.scene.pushC a).uncurry :=
  Scene.pushC_cd a c.hut.right.smooth c.shape.span_pos c.hut.right.timed

private lemma push_fading (a : Ground M) : c.Fading (b.τ.scene.pushC a).uncurry := by
  intro x z hx
  by_cases hp : z ∈ b.punctured
  · have hd : 1 ≲ c.d x := by
      have hb := bound_near (hx.near.map (c.continuous_d.continuousAt.inv₀
        (c.d_pos.mpr hp).ne'))
      exact (Bound.of_ev_eq (hx.size.pos.mono fun h => (inv_mul_cancel₀ h.ne').symm)).trans
        (by simpa only [one_mul] using! hb.mul (Bound.refl (c.d x)))
    intro p
    refine (AllJetAt.of_near (c.push_cd a).contDiffAt hx.near).mono (Budget.of_bound _ ?_)
    simpa only [one_pow] using hd.pow p
  obtain ⟨_, _, ht⟩ := c.hut.right.timed
  have h : z ∈ b.τ.setup.sendersᶜ := fun hz => hp (c.locus (.inr hz)).2
  refine Rapid.zero.congr ?_
  have u := c.isOpen.inter ht.isClosed_senders.isOpen_compl
  filter_upwards [hx.mem, hx.near.mem (ht.isClosed_senders.isOpen_compl.mem_nhds h)] with i hi hj
  filter_upwards [u.eventually_mem ⟨hi,hj⟩] with y hy
  exact Scene.pushC_zero (mem_cube_of_rad ((le_of_lt (c.core hy.1)).trans (by norm_num)))
    (by rw [tx_sp]; exact hy.2)

variable {a a' : Ground M}

lemma load_fading (h : c.Nice a) : c.Fading (load b a) := by
  have hl : c.Fading (b.τ.scene.localB b.τ.u a).uncurry := by
    have he := ((Mild.smooth c.env_cd).prod c.mild_u).map Reduced.B
      (fun _ hz => Reduced.B_cd contDiffAt_id (c.good (c.kernel_cl hz)))
    have hj : c.Fading a.j1.uncurry := by rw [Ground.uncurry_j1]; exact h.fading.j1
    exact hj.apply he
  exact (hl.add ((c.push_fading a).apply (c.mild_u.map Reduced.sendRaise
    (fun _ hz => Reduced.sendRaise_cd contDiffAt_id (c.good (c.kernel_cl hz)))))).apply
    (c.mild_Ninv.map (@mvc SymIx SymIx _ _) fun _ _ => (@mvc SymIx SymIx _ _).contDiff.contDiffAt)

lemma lift_add (ha : c.Nice a) (ha' : c.Nice a') :
    c.liftG (a + a') = c.liftG a + c.liftG a' := by
  rw [liftG, liftG, liftG, ← map_add]
  refine congrArg _ (funext fun x => ?_)
  simp only [Pi.add_apply, load, Ground.uncurry]
  rw [Scene.B_add c.hut.right.smooth
      (ha.profile.cd.differentiable (by decide) _)
      (ha'.profile.cd.differentiable (by decide) _)
      (fun _ _ _ => ha.profile.cd.continuous.continuousAt)
      (fun _ _ _ => ha'.profile.cd.continuous.continuousAt), Matrix.mulVec_add]

lemma lift_smul (r : ℝ) (a) : c.liftG (r • a) = r • c.liftG a := by
  rw [liftG, liftG, ← map_smul]
  refine congrArg _ (funext fun x => ?_)
  simp only [load, Scene.B_smul, Ground.uncurry, Pi.smul_apply, Matrix.mulVec_smul]

lemma lift_zero : c.liftG 0 = 0 := by simpa using c.lift_smul 0 0

lemma lift_linear {f : ℂ → Ground M}
    (hf : IsLinearMap ℝ f) (hn : ∀ s, c.Nice (f s)) :
    IsLinearMap ℝ (fun s => c.liftG (f s)) :=
  ⟨fun s t => by rw [hf.map_add, c.lift_add (hn s) (hn t)],
    fun r s => by rw [hf.map_smul, c.lift_smul]⟩

variable [MoldStencilAPI]

lemma lift_nice (ha : c.Nice a) : c.Nice (c.liftG a) := c.nice (c.load_fading ha)

lemma lift_eq (ha : c.Nice a) {x} (hx : x ∈ closure c.D) :
    matrixN b x *ᵥ (c.liftG a).uncurry x = (b.τ.scene.B b.τ.u a).uncurry x := by
  have h := (Scene.B_cd (s := b.τ.scene) (k := 3)
    (c.hut.right.smooth.of_le le_top) c.shape.span_pos c.hut.right.timed
    (c.env_cd.contDiffAt.of_le (by decide)) c.cd.contDiffAt
    (c.good (c.kernel_cl hx)) (ha.profile.cd.contDiffAt.of_le (by decide))).continuousAt
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  refine tendsto_nhds_unique (l := 𝓝[c.D] x) (((c.mild_N.cont hx).matrix_mulVec
    (c.lift_nice ha).profile.cd.continuous.continuousAt).mono_left nhdsWithin_le_nhds)
    ((h.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [liftG, uncurry_shawl, c.wrap_eq _ hy, load, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (c.det_N (subset_closure hy))),
    Matrix.one_mulVec]

lemma lift_echo (h : ∀ t, a (t + b.P) = a' t) (t) :
    c.liftG a (t+b.P) = c.liftG a' t := by
  refine c.shawl_echo (fun y _ => ?_) t
  have he := Scene.B_shift (s := b.τ.scene) c.hut.right.periodic
    c.hall.periodic c.env_periodic a 1 (y 0)
  simp only [Int.cast_one, one_mul, h] at he
  simp only [load, Ground.uncurry, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero,
    c.periodic_N y, he]

def pad (_ : Canopy b) := b.τ.scene.setup.span + 1

omit [MoldStencilAPI] in
lemma pad_pos : 0 < c.pad := add_pos c.shape.span_pos one_pos

omit [Cal.SiteCore] [MoldStencilAPI] in
private lemma B_local {x} (h : a.uncurry =ᶠ[𝓝 x] a'.uncurry)
    (he : ∀ y ∈ b.τ.scene.setup.sensors,
      y 0 ∈ first b.τ.scene.setup.span (slabNo b.τ.scene.setup.span (x 0)) →
      a.uncurry y = a'.uncurry y) :
    (b.τ.scene.B b.τ.u a).uncurry x = (b.τ.scene.B b.τ.u a').uncurry x := by
  refine Scene.B_congr ?_ he
  change a.j1.uncurry x = a'.j1.uncurry x
  rw [Ground.uncurry_j1, Ground.uncurry_j1, WJ.j1_congr h]

lemma lift_local {t} (h : ∀ u, |u - t| < c.pad → a u = a' u) :
    c.liftG a t = c.liftG a' t := by
  have e (x : M) (hx : |x 0 - t| < c.pad) :
      a.uncurry x = a'.uncurry x := congrFun (h _ hx) _
  funext z
  change c.wrap (load b a) _ = c.wrap (load b a') (tx t z)
  refine c.stats.localize (fun x _ hx => ?_)
  rw [load, load]
  rw [tx_zero] at hx
  have hp := c.shape.span_pos
  refine congrArg _ (B_local ?_ ?_)
  · exact ((isOpen_lt (((continuous_apply _).sub continuous_const).abs) continuous_const
      ).eventually_mem (show |x 0 - t| < c.pad from hx.trans (by unfold pad; linarith))).mono e
  · intro y _ hy
    apply e
    rw [abs_lt] at hx
    rw [pad, abs_lt]
    constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2, hp, slabNo_le hp (x 0),
      lt_slabNo_add hp (x 0)]

lemma lift_past {T} (h : ∀ t, t ≤ T → a t = 0) : Past (T-c.pad) (c.liftG a) := by
  intro t ht
  have e : c.liftG a t = c.liftG 0 t :=
    c.lift_local fun _ hu => h _ (by linarith only [ht,(abs_lt.mp hu).2])
  rw [e, c.lift_zero]; rfl

lemma lift_future {T} (h : ∀ t, T ≤ t → a t = 0) : Future (T+c.pad) (c.liftG a) := by
  intro t ht
  have e : c.liftG a t = c.liftG 0 t :=
    c.lift_local fun _ hu => h _ (by linarith only [ht,(abs_lt.mp hu).1])
  rw [e, c.lift_zero]; rfl

/-! ## Decompose the Jordan force -/

def un {E : Type} [AddCommGroup E] [Module ℝ E] : Ground E →ₗ[ℝ] (M → E) where
  toFun := Ground.uncurry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Plan (z : ℂ) (y : Cx (Song e.θ)) where
  a : ℂ →ₗ[ℝ] Ground M
  f : ℂ →ₗ[ℝ] Ground G
  nice_a : ∀ s, c.Nice (a s)
  nice_f : ∀ s, c.Nice (f s)
  shift_a : ∀ s t, a s (t+b.P) = a (s*z) t
  shift_f : ∀ s t, f s (t+b.P) = f (s*z) t
  conservation : ∀ s x, x ∈ c.D → source b (f s).uncurry x = 0
  force : ∀ s, EqOn ((f s) + c.liftG (a s)).uncurry (y s).force.uncurry b.closedInside

variable {z : ℂ} {y : Cx (Song e.θ)}

section
variable [WardAPI] [BarrierAPI] [EAlg.GeometryAPI]

lemma conservation {u φ : Ground G}
    (ha : c.Nice a)
    (hu : ∀ x ∈ c.D, ContDiffAt ℝ 3 u.uncurry x)
    (hc : EqOn a.uncurry (b.τ.scene.dC b.τ.u u).uncurry c.D)
    (he : EqOn φ.uncurry (b.τ.scene.dF b.τ.u u).uncurry c.D)
    {x} (hx : x ∈ c.D) :
    source b (φ - c.liftG a).uncurry x = 0 := by
  have h : EqOn (stress b (φ - c.liftG a).uncurry) (dWeft .i b.τ.u u) c.D := by
    intro y hy
    change matrixN b y *ᵥ (φ.uncurry y - (c.liftG a).uncurry y) = _
    rw [he hy, Matrix.mulVec_sub, c.lift_eq ha (subset_closure hy),
      B_local (hc.eventuallyEq_of_mem (c.isOpen.mem_nhds hy))
        (fun _ hm _ => hc (c.heart (c.locus (.inl hm))))]
    exact sub_eq_iff_eq_add.mpr (c.ward (c.core hy) ((hu y hy).of_le (by decide)))
  have hg := c.phys_ev (c.core hx)
  have hv := c.vacuum (c.core hx)
  rw [WJ.j2_congr hg] at hv
  rw [source, Weak.D, WJ.j1_congr hg,
    WJ.j1_congr (h.eventuallyEq_of_mem (c.isOpen.mem_nhds hx))]
  have hb := dvg_fderiv_ein (gland_cd .i c.cd.contDiffAt)
    (dGland_cd .i c.cd.contDiffAt (hu x hx)) (gland_det .i (c.good (c.core hx))) 0
  rw [hv, Matrix.mulVec_zero, add_zero] at hb
  unfold dWeft
  exact hb

lemma plan [Tracks] {x : Cx (Song e.θ)}
    (l : Link b.τ c.mold z x y) : Nonempty (c.Plan z y) := by
  let a := c.shawl.comp (un.comp (l.linear.mk' _))
  let φ := c.shawl.comp (un.comp (Drive.force.comp (Song.drive.comp y)))
  have ha s : c.Nice (a s) := c.nice (.of_faded (l.constraint s))
  have hφ s : c.Nice (φ s) := c.nice (.of_faded (l.force s))
  have sa s t : a s (t+b.P) = a (s*z) t := by
    refine c.shawl_echo (f := (b.τ.scene.dC b.τ.u (y s).u).uncurry)
      (g := (b.τ.scene.dC b.τ.u (y (s*z)).u).uncurry) (fun w hw => ?_) _
    simp only [Ground.uncurry, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero]
    exact l.shift_constraint s _ (kern_ki (c.core hw))
  have sφ s t : φ s (t+b.P) = φ (s*z) t := by
    refine c.shawl_echo (f := (y s).force.uncurry) (g := (y (s*z)).force.uncurry)
      (fun w _ => ?_) _
    simp only [Ground.uncurry, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero]
    exact congrFun (l.shift_force s _) _
  refine ⟨⟨a, φ - (c.lift_linear a.isLinear ha).mk' _, ha,
    fun s => (hφ s).sub (c.lift_nice (ha s)), sa, fun s t =>
    congrArg₂ (· - ·) (sφ s t) (c.lift_echo (sa s) t), ?_, ?_⟩⟩
  · intro s w hw
    refine c.conservation (φ := φ s) (ha s)
      (fun _ hz => (l.smooth s hz).of_le (by decide)) ?_ ?_ hw
    · change EqOn (c.shawl (b.τ.scene.dC b.τ.u (y s).u).uncurry).uncurry _ _
      rw [uncurry_shawl]; exact c.wrap_eq _
    · change EqOn (c.shawl (y s).force.uncurry).uncurry _ _
      rw [uncurry_shawl]
      exact (c.wrap_eq _).trans fun _ hz => (l.eqn s _ (kern_ki (c.core hz))).symm
  · intro s
    change EqOn (c.shawl (y s).force.uncurry - c.liftG (a s) + c.liftG (a s)).uncurry _ _
    rw [sub_add_cancel, uncurry_shawl]
    exact eq_faded (l.force s)

end

/-! ## Apply the ramp -/

namespace Plan

variable {c} (p : c.Plan z y)

def g (T) (s) := ink (spanCut b.P T) (p.f s)
def stain (T) (s) := ink (spanCut b.P T) (p.a s)
def F (T) (s) := ink (rise T) (p.f s) + c.liftG (ink (rise T) (p.a s))

variable (T : ℝ)

section
omit [MoldStencilAPI]

lemma stain_nice (s) : c.Nice (p.stain T s) :=
  (p.nice_a s).ink (spanCut_cd ..)

lemma stain_low (s t) (ht : t ≤ T-1-b.P) : p.stain T s t = 0 := by
  rw [stain, ink, spanCut_low c.hut.pos ht, zero_smul]

lemma stain_high (s t) (ht : T ≤ t) : p.stain T s t = 0 := by
  rw [stain, ink, spanCut_high c.hut.pos ht, zero_smul]

lemma future (s) : Future T (p.g T s) := by
  intro t ht
  rw [g, ink, spanCut_high c.hut.pos ht, zero_smul]

lemma brief (s) : Brief (p.g T s) := by
  refine ⟨((p.nice_f s).ink (spanCut_cd ..)).profile,
    ⟨T-1-b.P, fun t ht => ?_⟩, T, p.future T s⟩
  rw [g, ink, spanCut_low c.hut.pos ht, zero_smul]

lemma linear : IsLinearMap ℝ (p.F T) :=
  let hl := c.lift_linear (((inkL (rise T)).comp p.a).isLinear)
    (fun s => (p.nice_a s).ink (rise_cd T))
  ((inkL (rise T)).comp p.f + hl.mk' _).isLinear

end

lemma ret (s) : RetForce (p.F T s) := by
  refine ⟨(((p.nice_f s).ink (rise_cd T)).add
    (c.lift_nice ((p.nice_a s).ink (rise_cd T)))).profile, T-1-c.pad, fun t ht => ?_⟩
  have h := c.lift_past (a := ink (rise T) (p.a s))
    (fun _ hu => by rw [ink, rise_low hu, zero_smul]) t ht
  rw [F, Pi.add_apply, h, ink, rise_low (by linarith only [ht,c.pad_pos]), zero_smul, add_zero]

lemma seam (s) (x) (hx : x ∈ b.closedInside) (ht : T + c.pad ≤ x 0) :
    (p.F T s).uncurry x = (y s).force.uncurry x := by
  have h : c.liftG (ink (rise T) (p.a s)) (x 0) = c.liftG (p.a s) (x 0) :=
    c.lift_local fun _ hu => by
      rw [ink, rise_high (by linarith only [ht,(abs_lt.mp hu).1]), one_smul]
  rw [F, ← p.force s hx, Ground.uncurry, Pi.add_apply, h, ink,
    rise_high (by linarith only [ht,c.pad_pos]), one_smul]
  rfl

lemma defect (s) :
    shiftForce b.P (p.F T s) - p.F T (s*z) =
      p.g T (s*z) + c.liftG (p.stain T (s*z)) := by
  have h (t) : c.liftG (ink (rise T) (p.a s)) (t+b.P) =
      c.liftG (p.stain T (s*z) + ink (rise T) (p.a (s*z))) t :=
    c.lift_echo (fun u => by
      simp only [ink, p.shift_a, stain, Pi.add_apply, spanCut, sub_smul, sub_add_cancel]) t
  funext t
  simp only [F, shiftForce, Pi.sub_apply, Pi.add_apply, h,
    c.lift_add (p.stain_nice T _) ((p.nice_a _).ink (rise_cd T))]
  simp only [g, ink, spanCut, p.shift_f, sub_smul]
  abel

variable [Tracks] [WardAPI] [SiegeAPI] (m : b.Macros)
    (hr : b.r < -b.η) (hl : b.Listen)
include m hr hl

lemma kill (s) : b.B (c.liftG (p.stain T s)) = 0 := by
  have h := p.stain_nice T s
  refine kills c.toStock m hr hl
    ⟨(c.lift_nice h).profile, ⟨_, c.lift_past (p.stain_low T s)⟩,
      _, c.lift_future (p.stain_high T s)⟩
    h.profile ⟨max T (-(T-1-b.P)), fun t ht => ?_⟩
    (fun _ hx => c.lift_eq h (c.covers hx))
  rcases le_abs.mp ht with he|he
  · exact p.stain_high T s t (le_of_max_le_left he)
  · exact p.stain_low T s t (neg_le_neg_iff.mp (le_of_max_le_right he))

include p in
lemma launch : Nonempty (c.Launch z y) := by
  refine ⟨{
    f := fun s => (p.f s).uncurry
    flow := fun s => ⟨(p.nice_f s).profile.cd, (p.nice_f s).fading, p.conservation s⟩
    linear := (un.comp p.f).isLinear
    shift := fun s x => by
      simp only [Ground.uncurry, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero, p.shift_f]
    T := -c.pad
    g := p.g (-c.pad)
    brief := p.brief _
    eqn := fun s x hx => by
      rw [Pi.smul_apply', cover, c.cap_eq (c.covers hx), mul_one]
      rfl
    F := p.F (-c.pad)
    F_linear := p.linear _
    ret := p.ret _
    seam := fun s x hx ht => p.seam _ s x hx (by simpa using ht)
    defect := fun s => ?_ }⟩
  rw [p.defect]
  constructor
  · intro t ht
    rw [Pi.add_apply, p.future _ _ t (by linarith only [ht,c.pad_pos]),
      c.lift_future (p.stain_high _ _) t (by simpa using ht), add_zero]
  · rw [map_add, p.kill _ m hr hl, add_zero]

end Plan

theorem ibpActual [Cal.SiteData] [Cusp.Engine] [Gear.Climate] [Tracks] [Stage]
    [StoryAPI] [LatchAPI] [PaletteAPI] [GeometryAPI] [HutAPI] [StateAPI]
    [RegularityAPI] [MoldAPI] [Transport] [Tent.API]
    [MacroAPI] [SupportAPI] [TesterAPI]
    [WardAPI] [BarrierAPI] [SiegeAPI] [EAlg.GeometryAPI] : IBPAPI where
  annihilate ok _ listen _ _ _ eigen _ rear echo _ vocal _ lift := by
    obtain ⟨c, rfl⟩ := canopy (stock ok) vocal
    obtain ⟨y, link⟩ := lift
    obtain ⟨p⟩ := c.plan link
    obtain ⟨l⟩ := p.launch ok.macros ok.slack listen
    exact annihilate ok ok.support ok.macros link l eigen (fun s => ⟨rear s, ok.testing⟩) echo

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.Adj.Canopy.ibpActual

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj.Canopy
