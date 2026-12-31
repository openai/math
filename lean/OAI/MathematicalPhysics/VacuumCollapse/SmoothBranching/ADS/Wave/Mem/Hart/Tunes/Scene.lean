module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static.Mesh
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point.Taylor

/-!
# Harmonic detuning: setup and thin-target estimates

We fix a longitude in a chamber. For far-field tests in an ordinary
(nonprimary) chamber we'll use the proximity of the potential to that
in an unmodulated one; for thin targets (including the extremely
thin satellite-scale ones) we'll use a different approximation,
a quadratic-plus-quartic model with precise **current** quadratic
coefficients.

Here we set up a reduction of the gap problem to the study of tame
tests satisfying an exact equation (at a slightly perturbed energy).
Then we develop the analysis for thin targets.

including ADS locators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Tunes

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Static.OTame ZoomCalc.KGrow KArith

section
open Pack ZoomCalc Point
open scoped ComplexConjugate

variable [Zoom]

/-- Dependencies for the detuning argument. -/
class Truss : Prop where
  stage : Point.Stage
  backing : Static.Backing
  transfer : TransferTheory
  filter : FilterTheory
  elem : ElemTheory
  fourier : FourierTheory
  static : Static.API

omit [Zoom] in
theorem truss [Stage] [Static.Backing] [TransferTheory] [FilterTheory]
    [ElemTheory] [FourierTheory] [Static.API] : Truss := by
  constructor <;> assumption

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Hart.Tunes.truss

namespace Truss
attribute [scoped instance] stage backing transfer filter elem fourier static
end Truss

open scoped Truss Static.Backing Point.Stage

abbrev Smooth (x : Orbital) := Point.Regular x

def eta : K := halo⁻¹

theorem eta_pos : 0 < eta := inv_pos.mpr halo_pos

theorem eta_mist : eta ≺ₖ[mist] 1 := by unfold eta; kgrow [halo_mist]

theorem eta_tiny : eta ≺ₖ 1 := by kgrow [eta_mist]

theorem eta_haze : eta ≐ₖ[haze] 1 := by unfold eta; kgrow [halo_mist, haze_halo]

/-- Setting of one test. -/
structure Scene where
  c : Parameters
  P : Bool
  crew : Crew
  ready : Flow.Ready c crew
  fits : c.Fits
  p : Pairing
  allowed : Allowed c P p
  ψ : K

namespace Scene

variable (S : Scene)

abbrev u := S.crew.branch S.P S.p
abbrev k := S.c.kit

-- Shorter notation. We always use actual widths for the tester,
-- not screen-normalized ones, and actual costs.

def W (i : Species) := S.p.width i S.ψ

def state (i : Species) := S.u i S.ψ

def cost (i : Species) := S.p.cost S.P S.u i S.ψ

def V (b : Bool) (s : K) := S.p.potential S.P S.u S.u b s S.ψ

def center := S.p.center S.P S.u S.ψ

/-- Width in broad screen units. -/
def d (s : K) := s / S.p.screen

/-- Frequency in broad units. -/
def ν (s : K) := ((S.d s) ^ 2)⁻¹

/-- Normalized energy in the quadratic regime. -/
def Λ (s e : K) := S.ν s * (e - S.center)

/-- Residual, compressed to the Galerkin space. -/
def defect (b : Bool) (s e : K) (x : Orbital) : Orbital :=
  kProj ceiling (S.V b s x - e • x)

/-- True eigenstate of the potential, at a test width on a ruling.
Includes the carrier states themselves. -/
structure Probe (b : Bool) (s e : K) (x : Orbital) : Prop where
  smooth : Smooth x
  norm : knorm2 x = 1
  eigen : S.V b s x = e • x

structure Thin (s : K) : Prop where
  pos : 0 < s
  tiny : s ≺ₖ S.p.screen

structure Broad (s : K) : Prop where
  pos : 0 < s
  size : s ≐ₖ S.p.screen

structure OuterWidth (s : K) : Prop where
  ord : S.P = false
  pos : 0 < s
  size : s ≐ₖ halo

def Wide (b : Bool) (s : K) : Prop := (b = true ∧ S.Broad s) ∨ S.OuterWidth s

theorem sound : S.p.Sound S.P := S.allowed.sound S.fits

theorem ok : BranchOK S.P S.p S.u := (S.ready.laws.regular S.allowed).branch

variable {b : Bool} {s e : K} {x y : Orbital} {i : Species}

theorem N : Species.narrow ∈ present S.P := present_of_active (narrow_active _)

theorem B : Species.broad ∈ present S.P := present_of_active (broad_active _)

theorem O (a : S.P = false) (o) : Species.outer o ∈ present S.P :=
  a.symm ▸ present_false _

theorem sat (a : S.P = false) : Species.sat ∈ present S.P := a.symm ▸ sat_present

theorem distant (a : S.P = false) : S.c.Distant S.p := by
  have := S.allowed
  rw [a] at this
  exact this

theorem good' (hi : i ∈ present S.P) (θ) : GoodShape i (S.u i θ) :=
  S.ready.good S.allowed hi θ

theorem good (hi : i ∈ present S.P) : GoodShape i (S.state i) := S.good' hi _

theorem shaped : ActiveShape S.P S.u where
  good hi := S.good' (present_of_active hi)
  lifts hi := S.ok.lifts _ (present_of_active hi)

theorem plain : S.k.Plain := S.fits.kit

theorem screen_pos : 0 < S.p.screen := S.sound.screen_pos

theorem screen_mist : S.p.screen ≐ₖ[mist] 1 := S.sound.screen

theorem screen_haze : S.p.screen ≐ₖ[haze] 1 := S.screen_mist.mono mist_le_haze

theorem screen_unit (a : S.P = false) : S.p.screen ≐ₖ 1 := by
  kgrow [S.sound.unit a, tol_tiny]

theorem W_pos (hi : i ∈ present S.P) : 0 < S.W i := S.sound.width_pos hi _

theorem d_pos (ps : 0 < s) : 0 < S.d s := div_pos ps S.screen_pos

theorem ν_pos (ps : 0 < s) : 0 < S.ν s := inv_pos.mpr (pow_pos (S.d_pos ps) _)

theorem narrow_d : S.d (S.W .narrow) ≐ₖ S.p.ratio := by
  unfold W d; kgrow [S.sound.width_narrow S.ψ, S.screen_pos]

theorem narrow : S.Thin (S.W .narrow) := .mk (S.W_pos S.N) (by
  unfold W; kgrow [S.sound.width_narrow S.ψ, S.sound.ratio_tiny, S.screen_pos])

theorem broad : S.Broad (S.W .broad) := ⟨S.W_pos S.B, S.sound.width_broad S.ψ⟩

theorem outer (a : S.P = false) (o) : S.OuterWidth (S.W (.outer o)) :=
  ⟨a, S.W_pos (S.O a o), S.sound.width_outer_abs o _ a⟩

theorem sat_tiny (a : S.P = false) : S.W .sat ≺ₖ[haze] 1 :=
  S.sound.width_sat a _

theorem sat_thin (a : S.P = false) : S.Thin (S.W .sat) :=
  ⟨S.W_pos (S.sat a), by kgrow [S.sat_tiny a, S.screen_haze]⟩

theorem width_unit (θ) : S.p.width .broad θ - S.p.screen ≺ₖ S.p.screen := by
  unfold Pairing.screen
  kgrow [S.sound.width_near (broad_active _) θ, tol_tiny, S.sound.width_pos S.B 0]

theorem width_outer (a : S.P = false) (o θ) :
    S.p.width (.outer o) θ - halo * S.k.α o ≺ₖ halo := by
  have h : S.p.width (.outer o) θ - halo * S.k.α o ≲ₖ tol * (halo * S.k.α o) :=
    (S.distant a).width_aim S.fits (outer_active _) _
  kgrow [h, S.plain.scale o, tol_tiny, halo_pos]

theorem m_outer (a : S.P = false) (o θ) :
    S.p.m (.outer o) θ - mu * S.k.b o ≺ₖ mu := by
  obtain ⟨z, hz, f⟩ := (S.distant a).close
  have e : z ≺ₖ 1 := by kgrow [hz, S.fits.margin]
  have h : |S.p.m (.outer o) θ - mu * S.k.weight z o| ≤ tol :=
    f _ (outer_active _) _
  rw [← sub_add_sub_cancel _ (mu * S.k.weight z o) _, ← mul_sub]
  kgrow [Kit.Plain.weight_tiny (k := S.k) e o, h, tol_mu]

section
variable {S}
theorem Thin.price (t : S.Thin s) : Price 0 s := by kgrow [t.tiny, S.screen_haze]
theorem Thin.d (t : S.Thin s) : S.d s ≺ₖ 1 := by unfold Scene.d; kgrow [t.tiny]
theorem Broad.d (t : S.Broad s) : S.d s ≐ₖ 1 := by unfold Scene.d; kgrow [t.size, S.screen_pos]
theorem Wide.pos (t : S.Wide b s) : 0 < s := t.elim (·.2.pos) (·.pos)
theorem Wide.haze (t : S.Wide b s) : s ≐ₖ[haze] 1 := by
  rcases t with ⟨_, t⟩ | t
  · kgrow [t.size, S.screen_haze]
  · kgrow [t.size, halo_mist, haze_halo]
theorem Wide.price (t : S.Wide b s) : Price 0 s := by kgrow [t.haze]
theorem Broad.wide (t : S.Broad s) : S.Wide true s := .inl ⟨rfl, t⟩
theorem OuterWidth.wide (t : S.OuterWidth s) (b) : S.Wide b s := .inr t
end

/-! ## Passing to unmodulated scene -/

structure Straight (q : Pairing) : Prop where
  allowed : Allowed S.c S.P q
  uniform : q.Uniform S.P
  prim : S.P = true → q = S.p
  dist : S.P = false →
    Flow.Perturb S.crew S.p q ∧
    ∃ f z, S.k.Tuned f ∧ z ≺ₖ 1 ∧ q = S.k.uniform f z

theorem exists_straight : ∃ q, S.Straight q := by
  cases e : S.P with
  | true =>
    exact ⟨S.p, S.allowed, S.sound.unmod e, fun _ => rfl, fun a => by simp [e] at a⟩
  | false =>
    obtain ⟨f, z, hf, hz, pt⟩ := S.ready.perturb (S.distant e)
    refine ⟨_, ?_, ?_, fun a => by simp [e] at a, fun _ =>
      ⟨pt, f, z, hf, by kgrow [hz, S.fits.margin], rfl⟩⟩
    · rw [e]
      exact Parameters.Distant.uniform hf hz
    · rw [e]
      exact Pairing.Uniform.kit ..

def flat : Scene :=
  { S with
    p := S.exists_straight.choose
    allowed := S.exists_straight.choose_spec.allowed
    ψ := 0 }

theorem straight : S.Straight S.flat.p := S.exists_straight.choose_spec

theorem unmod : Unmod S.flat.P S.flat.p S.flat.u :=
  S.flat.ready.unmod S.flat.allowed S.straight.uniform

theorem flat_screen_diff :
    S.flat.p.screen - S.p.screen ≺ₖ S.p.screen := by
  cases e : S.P with
  | true =>
    rw [S.straight.prim e, sub_self]
    kgrow [S.screen_pos]
  | false =>
    rw [← sub_sub_sub_cancel_right _ _ (1 : K)]
    kgrow [S.sound.unit e, S.flat.sound.unit e, tol_tiny]

theorem flat_screen : S.flat.p.screen ≐ₖ S.p.screen := by kgrow [S.flat_screen_diff]

theorem flat_ratio :
    S.flat.p.ratio - S.p.ratio ≺ₖ S.p.ratio := by
  cases e : S.P with
  | true =>
    rw [S.straight.prim e, sub_self]
    kgrow [S.sound.ratio_pos]
  | false =>
    rw [← sub_sub_sub_cancel_right _ _ slip]
    kgrow [S.sound.ratio_unit e, S.flat.sound.ratio_unit e, tol_tiny, slip_pos]

theorem Broad.flat {S : Scene} (h : S.Broad s) : S.flat.Broad s :=
  ⟨h.pos, h.size.trans S.flat_screen.symm⟩

theorem OuterWidth.flat {S : Scene} (h : S.OuterWidth s) : S.flat.OuterWidth s :=
  ⟨h.ord, h.pos, h.size⟩

theorem Wide.flat {S : Scene} (h : S.Wide b s) : S.flat.Wide b s := by
  rcases h with ⟨rfl, h⟩ | h
  · exact h.flat.wide
  · exact h.flat.wide b

variable [Truss]

theorem smooth' (hi : i ∈ present S.P) (θ) : Smooth (S.u i θ) :=
  ⟨(S.good' hi θ).soft, (S.good' hi θ).sob_bound⟩

theorem covered : Covered S.P 0 S.u := fun _ hi =>
  ⟨(S.shaped.lifts hi).mono (Set.subset_univ _), fun θ _ => (S.shaped.good hi θ).band⟩

theorem carrier (hi : i ∈ present S.P) :
    S.Probe i.side (S.W i) (S.cost i) (S.state i) where
  smooth := S.smooth' hi _
  norm := (Static.ip_unit (S.good hi).soft).mp (S.good hi).unit
  eigen := (S.ok.station i hi _).2

theorem mesh : Static.Mesh S.P S.p S.u := Static.API.mesh S.sound S.shaped

theorem stage : Static.Stage S.P S.p S.u 12 := Static.stage_of_shapes S.sound S.shaped le_rfl

theorem pool : Static.Pool S.flat.P S.flat.p S.flat.u 12 :=
  ⟨S.flat.stage, S.straight.uniform, S.unmod.const⟩

theorem V_soft (b) (ps : 0 < s) (ax : SoftZ x) : SoftZ (S.V b s x) :=
  S.sound.soft_potential S.covered S.covered ax ps.ne' b _

theorem adj (b) (ps : 0 < s) (ax : SoftZ x) (ay : SoftZ y) :
    kip2 y (S.V b s x) = kip2 (S.V b s y) x :=
  S.sound.adj_potential S.covered S.covered ax ay ps.ne' _ _

theorem gal_defect (b) (ps : 0 < s) (e) (ax : SoftZ x) :
    Gal ceiling (S.defect b s e x) :=
  .kProj _ (Static.soft_sub (S.V_soft _ ps ax) (Static.soft_real ax _))

theorem perturb (t : S.Wide b s) (ax : SoftZ x) (j) :
    sob j (S.V b s x - S.flat.V b s x) ≲ₖ[haze] tol * sob j x := by
  change sob j (S.p.potential S.P (S.crew.branch S.P S.p) (S.crew.branch S.P S.p) b s S.ψ x -
    S.flat.p.potential S.P (S.crew.branch S.P S.flat.p) (S.crew.branch S.P S.flat.p)
      b s 0 x) ≲ₖ[haze] _
  cases e : S.P with
  | true =>
    rw [← e, ← S.straight.prim e]
    change sob j (S.flat.p.potential S.flat.P S.flat.u S.flat.u b s S.ψ x -
      S.flat.p.potential S.flat.P S.flat.u S.flat.u b s 0 x) ≲ₖ[haze] _
    rw [S.pool.potential_const b s S.ψ, sub_self, sob_null]
    exact .zero
  | false => exact (S.straight.dist e).1.potential b _ t.pos t.haze ax _

/-! ## Extracting a probe if a quantitative test fails -/

/-- Elliptic estimate at a target, in a small neighborhood in energy.
`g` specifies the loss from width. -/
structure Window (b : Bool) (s e g : K) : Prop where
  pos : 0 < s
  price : Price 0 s
  gain : 0 < g
  ellipse : ∀ {e' : K}, g * (e' - e) ≲ₖ 1 →
    ∀ {x}, Gal ceiling x → ∀ j,
    sob j x ≲ₖ knorm2 x + g * sob j (S.defect b s e' x)

theorem wing_thin (t : S.Thin s) (h : S.Λ s e ≲ₖ 1) : S.Window false s e (S.ν s) where
  pos := t.pos
  price := t.price
  gain := S.ν_pos t.pos
  ellipse := by
    intro e' a x hx j
    have f : S.Λ s e' ≲ₖ 1 := by
      rw [show S.Λ s e' = S.Λ s e + S.ν s * (e' - e) by unfold Λ; karith]
      exact h.add a
    have id : S.p.smallTarget S.P S.u s S.ψ x - S.Λ s e' • x =
        S.ν s • (S.V false s x - e' • x) := by
      rw [Λ, mul_smul, sub_smul]
      change S.ν s • (S.V false s x - S.center • x) - _ = _
      rw [← smul_sub, sub_sub_sub_cancel_right]
    have := S.mesh.small S.ψ t.pos t.tiny j f hx
    rw [id, proj_smul, sob_smulK, abs_of_pos (S.ν_pos t.pos)] at this
    exact this

theorem wing_wide (t : S.Wide b s) (h : e - K.log s ≲ₖ 1) : S.Window b s e 1 where
  pos := t.pos
  price := t.price
  gain := zero_lt_one
  ellipse := by
    intro e' a x hx j
    rw [one_mul] at a ⊢
    have f : e' - K.log s ≲ₖ 1 := sub_add_sub_cancel e' e _ ▸ a.add h
    have mesh := S.flat.mesh.far (b := b) S.flat.ψ S.unmod.uniform (fun _ => S.unmod.const) t.pos
      (t.flat.imp (fun q => ⟨q.1, q.2.size⟩) (fun q => ⟨q.ord, q.size⟩)) j f hx
    have k : S.flat.p.farTarget S.flat.P S.flat.u b s S.flat.ψ x - (e'-K.log s) • x =
        S.V b s x - e' • x - (S.V b s x - S.flat.V b s x) := by
      change S.flat.V b s x - _ - _ = _
      rw [sub_smul, sub_sub_sub_cancel_right, sub_sub_sub_cancel_left]
    rw [k, proj_sub, ← defect] at mesh
    have sx := (S.gal_defect b t.pos e' hx.soft).soft
    have sv := Static.soft_sub (S.V_soft b t.pos hx.soft) (S.flat.V_soft b t.pos hx.soft)
    otame [mesh, S.perturb t hx.soft j, tol_haze]

/-- Good projected gaps in one test. (For convenience we restrict to
the unit sphere.) -/
def Pass (b : Bool) (s e fee : K) : Prop :=
  ∀ j x, Gal ceiling x → knorm2 x = 1 →
    sob j x ≤ halo ^ 12 * fee * sob j (S.defect b s e x)

theorem probe_of_defect {g e'} (w : S.Window b s e g)
    (close : g * (e'-e) ≲ₖ 1) (gx : Gal ceiling x) (n : knorm2 x = 1)
    (d : S.defect b s e' x = 0) : S.Probe b s e' x := by
  have smooth : Smooth x := ⟨gx.soft, fun j => by
    simpa only [d, n, sob_null, mul_zero, add_zero] using w.ellipse close gx j⟩
  refine ⟨smooth, n, ?_⟩
  have h : Gal ceiling (S.V b s x) :=
    gal_ceiling (le_refl 0) (by norm_num) <|
      S.sound.band_potential le_rfl le_rfl S.covered S.covered smooth.band w.pos.ne'
        (by simpa only [sub_self] using w.price) _ _
  rwa [defect, proj_sub, proj_smul, gx.proj, h.proj, sub_eq_zero] at d

theorem extract {g fee} (w : S.Window b s e g)
    (pf : 0 < fee) (hg : g ≲ₖ halo * fee)
    (fail : ¬ S.Pass b s e fee) :
    ∃ e' x, S.Probe b s e' x ∧ (e' - e) * fee ≺ₖ eta ^ 10 := by
  unfold Pass at fail
  push Not at fail
  obtain ⟨j, v, gv, n, small⟩ := fail
  have hv := w.ellipse (e' := e) (by simp [KBound.zero]) gv j
  rw [n] at hv

  obtain ⟨x, gx, nx, e', eigen, l⟩ :=
    S.mesh.extract b S.ψ e w.pos w.price gv n
  change |e'-e| ≤ knorm2 (S.defect b s e v) at l
  have cost : (e'-e) * fee ≺ₖ eta ^ 10 := by
    unfold eta
    have a := norm_sob (S.gal_defect b w.pos e gv.soft).soft j
    otame [l, a, hv, small, pf, hg, halo_pos, halo_mist]
  refine ⟨e', x, S.probe_of_defect w
    (by unfold eta at cost; otame [hg, cost, halo_mist]) gx nx ?_, cost⟩
  rw [defect, proj_sub, proj_smul, gx.proj, V, eigen, sub_self]

end Scene

/-! ## Comparing nearby widths

We need a Lipschitz estimate for the cost when two tests are close
in width and not close to orthogonal. Use matrix elements; this
works both for large and small ratios.
-/

variable [Truss]

namespace Strike

/-- Matrix element before averaging. -/
def form (s t θ : K) (v w x y : Orbital) : KC := kip2 y (logTrap s t θ v w x)

variable {s t : K} {v w x y : Orbital} (av : Smooth v) (aw : Smooth w)
    (ax : Smooth x) (ay : Smooth y)

include av aw ax ay

theorem dif (ps : 0 < s) (pt : 0 < t) (c : Price 0 (s/t)) (θ) :
    HasDifZ (fun z => form z t θ v w x y) s 1
      (s⁻¹ • kip2 y (logTrapβ [.s] s t θ v w x)) := by
  let g z := s + z * s
  have h z : g z / s - 1 = z := by dsimp [g]; field_simp; karith
  have k : g 0 = s := by simp [g]
  let f z := logTrapβ [] (g z) t θ v w x
  have a : Arc f := by
    refine arc_logTrapβ (.const _) (.const _) (.const _)
      ((Arc.const s).add (Arc.id.mul (.const s))) (.const _) (.const _)
      (fun _ _ => av.band) (fun _ _ => aw.band) (fun _ _ => ax.band)
      le_rfl le_rfl ?_ ?_ ?_ ?_ _
    · simpa
    · intro z m
      change High (2*0) (g z/g 0-1)
      rw [k, h, mul_zero]
      exact m
    · intro z _
      rw [div_self pt.ne', sub_self]
      exact .zero
    · intro _ _
      rw [sub_self]
      exact .zero

  have b z (m : z ∈ delta) : SoftZ (f z) := by
    refine soft_logTrapβ av.soft aw.soft ax.soft ?_ pt.ne' _ _
    dsimp [g]; kgrow [show High 0 z from m, ps]
  have d : HasDifZ f 0 1 (logTrapβ [.s] s t θ v w x) := by
    apply (hasDifZ_logTrapβ av.soft aw.soft ax.soft ps.ne' pt.ne' [] θ .s).congr_line
    exact Filter.Eventually.of_forall fun z => by simp [f, g, TrapD.field]
  have l := hasDifZ_kip2_right_arc ay.soft a b zero_mem_delta 1
  rw [funext fun i => (d.apply i).difZ] at l
  have r : HasDifZ (fun z => form z t θ v w x y) s s _ :=
    l.congr_line (Filter.Eventually.of_forall fun z => by simp [f, g, form])
  simpa [ps.ne'] using r.dir_smul s⁻¹

theorem error (ps : 0 < s) (pt : 0 < t) {d : List TrapD} (hd : .angle ∉ d) (θ) :
    (qError d s t θ v w x y).abs ≲ₖ qFee (t/s) := by
  apply (abs_qError_smooth av.soft aw.soft ax.soft ay.soft
    ps.ne' pt.ne' hd 1 1 le_rfl θ).trans
  otame [av.sob (1+2*d.length), aw.sob (1+2*d.length), ax.sob 2, ay.norm]

theorem slope (ps : 0 < s) (pt : 0 < t) (θ) :
    (kip2 y (logTrapβ [.s] s t θ v w x)).abs ≲ₖ 1 := by
  rcases le_total s t with l|l
  · rw [kip2_logTrapβ_swap av.soft aw.soft ax.soft ps.ne' pt.ne' ay.soft]
    change (kip2 w (logTrapβ [.t] t s θ x y v)).abs ≲ₖ 1
    have h := error ax ay av aw pt ps (d := [.t]) (by simp) θ
    simp [qError] at h
    otame [h, l, ps, qFee_sqrt (s/t)]
  · have h := error av aw ax ay ps pt (d := [.s]) (by simp) θ
    simp [qError] at h
    rw [← sub_add_cancel (kip2 y _) (kip2 w v * kip2 y x)]
    otame [h, l, pt, qFee_sqrt (t/s), av.soft, aw.soft, ax.soft, ay.soft,
      av.norm, aw.norm, ax.norm, ay.norm]

end Strike

theorem lip_complex {f d : K → KC} {a b R : K} (ab : a < b)
    (l : LiftsOn f (Set.Icc a b))
    (h : ∀ x ∈ Set.Ioo a b, HasDifZ f x 1 (d x) ∧ (d x).abs ≲ₖ R) :
    (f b - f a).abs ≲ₖ (b-a)*R := by
  obtain ⟨x, hx, ex⟩ := mean_valueZ (f' := fun t => (d t).re) ab l.re
    fun t m => (h t m).1.linear KC.reₗ
  obtain ⟨y, hy, ey⟩ := mean_valueZ (f' := fun t => (d t).im) ab l.im
    fun t m => (h t m).1.linear KC.imₗ
  have k := KC.sq_abs (f b - f a)
  simp only [KC.normSq_apply, KC.sub_re, KC.sub_im] at k
  otame [k, ex, ey, (h x hx).2, (h y hy).2]

namespace Strike

variable {s s' t : K} {v w x y : Orbital} (av : Smooth v) (aw : Smooth w)
    (ax : Smooth x) (ay : Smooth y)

include av aw ax ay

private theorem lip_lt (ps : 0 < s) (pt : 0 < t) (c : Price 0 (s/t))
    (k : s' ≐ₖ s) (lt : s < s') (θ) :
    (form s' t θ v w x y - form s t θ v w x y).abs ≲ₖ (s'-s) * s⁻¹ := by
  have p z (h : z ∈ Set.Icc s s') : 0 < z := ps.trans_le h.1
  have r z (h : z ∈ Set.Icc s s') : Price 0 (z/t) := by kgrow [c, k, h.1, h.2, ps]
  refine lip_complex (d := fun z => z⁻¹ • kip2 y (logTrapβ [.s] z t θ v w x))
    (f := fun z => form z t θ v w x y) lt ?_ ?_
  · exact (ClearOn.const ay.band).ip (.trap0 le_rfl (.const av.band) (.const aw.band)
      (.const ax.band) .id (.const _) (.const _) (fun z h => (p z h).ne') (fun _ _ => pt.ne') r)
  · intro z h
    have m := Set.Ioo_subset_Icc_self h
    exact ⟨dif av aw ax ay (p z m) pt (r z m) θ,
      by otame [slope av aw ax ay (p z m) pt θ, ps, m.1]⟩

theorem lip (ps : 0 < s) (pt : 0 < t) (c : Price 0 (s/t))
    (ps' : 0 < s') (k : s' ≐ₖ s) (θ) :
    (form s' t θ v w x y - form s t θ v w x y).abs ≲ₖ (s'-s) / s := by
  rcases lt_trichotomy s s' with lt|rfl|lt
  · rw [div_eq_mul_inv]
    exact lip_lt av aw ax ay ps pt c k lt θ
  · simp [KBound.zero]
  · rw [← neg_sub (form s ..)]
    have h := lip_lt av aw ax ay ps' pt (by kgrow [c, k]) k.symm lt θ
    rw [← neg_sub s s']
    otame [h, k]

end Strike

/-! ## Averages -/

section

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Weighted circle average. -/
def avg (f : K → A) : A := ∫ᶻ t, (1-K.cos t) • f t ∂circleZ

omit [Truss] in
theorem avg_map (f : K → A) (L : A →ₗ[K] B) : avg (fun t => L (f t)) = L (avg f) := by
  simp only [avg, map_integralZ, map_smul]

omit [Truss] in
theorem avg_add (f g : K → A) : avg (fun t => f t + g t) = avg f + avg g := by
  simp only [avg, smul_add, integralZ_add]

omit [Truss] in
theorem avg_sub (f g : K → A) : avg (fun t => f t - g t) = avg f - avg g := by
  simp only [avg, smul_sub, integralZ_sub]

omit [Truss] in
theorem avg_sum {ι : Type} (s : Finset ι) (f : ι → K → A) :
    avg (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, avg (f i) := by
  simp only [avg, Finset.smul_sum, integralZ_sum]

omit [Truss] in
theorem avg_smul (c : K) (f : K → A) : avg (fun t => c • f t) = c • avg f :=
  avg_map f (c • (LinearMap.id : A →ₗ[K] A))

end

omit [Truss] in
theorem avg_mul (c : K) (f : K → K) : avg (fun t => c * f t) = c * avg f :=
  avg_smul c f

theorem avg_some {f : K → K} (h : Lifts f) : ∃ t, avg f ≲ₖ f t := by
  have l : Lifts (fun t => (1-K.cos t) • f t) :=
    .smul (.sub (.const _) (LiftsOn.id.cos)) h
  obtain ⟨t, b⟩ := Flare.somewhere (l.mono (Set.subset_univ _))
  refine ⟨t, b.trans ?_⟩
  rw [smul_eq_mul]
  otame []

theorem avg_someC {f : K → KC} (h : Lifts f) : ∃ t, (avg f).abs ≲ₖ (f t).abs := by
  obtain ⟨x, hx⟩ := avg_some h.re
  obtain ⟨y, hy⟩ := avg_some h.im
  have hx' : (avg f).re ≲ₖ (f x).re :=
    (show avg (fun x => (f x).re) = (avg f).re from avg_map f KC.reₗ) ▸ hx
  have hy' : (avg f).im ≲ₖ (f y).im :=
    (show avg (fun x => (f x).im) = (avg f).im from avg_map f KC.imₗ) ▸ hy
  have k := KC.sq_abs (avg f)
  rw [KC.normSq_apply] at k
  rcases le_total (f x).abs (f y).abs with e|e
  · exact ⟨y, by otame [hx', hy', k, e]⟩
  · exact ⟨x, by otame [hx', hy', k, e]⟩

omit [Truss] in
theorem sum_abs {ι : Type} {s : Finset ι} {f : ι → KC} {R : K} (h : ∀ i ∈ s, (f i).abs ≲ₖ R) :
    (∑ i ∈ s, f i).abs ≲ₖ R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [KBound.zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    kgrow [h i (by simp), ih (fun j m => h j (by simp [m]))]

omit [Truss] in
theorem sum_abs_little {ι : Type} {s : Finset ι} {f : ι → KC} {R : K}
    (h : ∀ i ∈ s, (f i).abs ≺ₖ₀ R) :
    (∑ i ∈ s, f i).abs ≺ₖ₀ R := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, KC.abs_zero]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    kgrow [h i (by simp), ih (fun j m => h j (by simp [m]))]

namespace Scene

variable (S : Scene)

-- Source data in an angular integrand.

abbrev opp := Static.opp S.P
def mass (i : Species) (t : K) := S.p.m i (S.ψ-t)
def source (i : Species) (t : K) := S.u i (S.ψ-t)
def radius (i : Species) (t : K) := S.p.width i (S.ψ-t)
def angle (i : Species) (t : K) := -i.σ * t / 2

def line (s : K) (x y : Orbital) (i : Species) (t : K) :=
  Strike.form s (S.radius i t) (angle i t) (S.source i t) (S.source i t) x y

variable {i : Species} {b : Bool} {s e : K} {x y : Orbital}

section
omit [Truss]

theorem mass_lim (hi : i ∈ active S.P) (t) : S.mass i t ≲ₖ 1 :=
  S.sound.m_bound hi _

theorem mass_lifts (hi : i ∈ active S.P) : Lifts (S.mass i) :=
  (S.sound.mass hi).lifts.comp (.sub (.const _) .id) (Set.mapsTo_univ ..)

theorem radius_pos (hi : i ∈ active S.P) (t) : 0 < S.radius i t :=
  S.sound.width_pos (present_of_active hi) _

theorem radius_exact (hi : i ∈ active S.P) (t) : ExactPrice 0 (S.radius i t) :=
  S.sound.width_exact hi _

theorem radius_lifts (hi : i ∈ active S.P) : Lifts (S.radius i) :=
  (S.sound.width_lifts (present_of_active hi)).comp (.sub (.const _) .id) (Set.mapsTo_univ ..)

theorem angle_lifts (i) : Lifts (angle i) :=
  LiftsOn.div (.mul (.const _) .id) (.const _) (fun _ _ => two_ne_zero)

theorem angle_thin (hi : i ∈ S.opp false) (t) : angle i t = t/2 := by
  simp [angle, Species.σ, Static.opp_side hi]

theorem source_good (hi : i ∈ active S.P) (t) : GoodShape i (S.source i t) :=
  S.shaped.good hi _

end

theorem source_smooth (hi : i ∈ active S.P) (t) : Smooth (S.source i t) :=
  S.smooth' (present_of_active hi) _

theorem source_clear (hi : i ∈ active S.P) : Clear 0 (S.source i) :=
  (S.covered i hi).comp (.sub (.const _) .id) (Set.mapsTo_univ ..)

theorem line_lifts (hi : i ∈ active S.P) (ps : 0 < s) (c : Price 0 s)
    (ax : Band 0 x) (ay : Band 0 y) : Lifts (S.line s x y i) :=
  (ClearOn.const ay).ip (.trap0 le_rfl (S.source_clear hi) (S.source_clear hi)
    (.const ax) (.const _) (S.radius_lifts hi) (angle_lifts i) (fun _ _ => ps.ne')
    (fun _ _ => (S.radius_pos hi _).ne') (fun t _ => by kgrow [c, S.radius_exact hi t]))

theorem kip_V (b) (ps : 0 < s) (ax : SoftZ x) (ay : SoftZ y) :
    kip2 y (S.V b s x) =
      avg (fun t => ∑ i ∈ S.opp b, S.mass i t • S.line s x y i t) := by
  rw [avg_sum, V, Pairing.potential, kip2_sum_right]
  refine Finset.sum_congr rfl fun i h => ?_
  have g := S.covered i (Static.opp_active h)
  rw [S.sound.kip_fromOne (Static.opp_active h) g g ax ay.lifts ps.ne', avg]
  exact integralZ_congr fun t _ => by rw [Pairing.ray, kip2_real_right, mul_smul]; rfl

theorem compare_width {s' e'} (px : S.Probe b s e x) (py : S.Probe b s' e' y)
    (ps : 0 < s) (c : Price 0 s) (ps' : 0 < s') (k : s' ≐ₖ s)
    (overlap : 1 ≲ₖ (kip2 y x).abs) :
    e' - e ≲ₖ (s'-s)/s := by
  suffices h : ((e'-e) • kip2 y x).abs ≲ₖ (s'-s)/s by kgrow [h, overlap]
  have l z (p : 0 < z) (q : Price 0 z) :
      Lifts (fun t => ∑ i ∈ S.opp b, S.mass i t • S.line z x y i t) :=
    .sum fun i m => let hi := Static.opp_active m
                    (S.mass_lifts hi).smul (S.line_lifts hi p q px.smooth.band py.smooth.band)
  have ax := px.smooth.soft
  have ay := py.smooth.soft
  rw [sub_smul, ← kip2_real_left, ← kip2_real_right, ← px.eigen, ← py.eigen,
      ← S.adj b ps' ax ay, S.kip_V b ps' ax ay, S.kip_V b ps ax ay, ← avg_sub]
  obtain ⟨t, h⟩ := avg_someC ((l s' ps' (by kgrow [k, c])).sub (l s ps c))
  apply h.trans
  rw [← Finset.sum_sub_distrib]
  apply sum_abs
  intro i m
  rw [← smul_sub]
  have hi := Static.opp_active m
  have ai := S.source_smooth hi t
  have j : (S.line s' x y i t - S.line s x y i t).abs ≲ₖ (s'-s)/s :=
    Strike.lip ai ai px.smooth py.smooth ps (S.radius_pos hi t)
      (by kgrow [c, S.radius_exact hi t]) ps' k _
  kgrow [S.mass_lim hi t, j]

/-! ## Thin targets: expansion to fourth order -/

open Point.Flare
open Point.Lyre (voice sing)

def baseAt (i : Species) (t : K) :=
  (qPot 1 (S.radius i t) (angle i t) (S.source i t) (S.source i t) 0).re

def slipRay (i : Species) (t : K) := S.p.screen / S.radius i t

/-- Current quadratic coefficient profile. -/
def color (t : K) (k : Fin 2) :=
  ∑ i ∈ S.opp false, S.mass i t * (S.slipRay i t)^2 * bar (t/2) (S.source i t) k

def rayTone (t : K) : Dyad := fun k => S.color t k • Lyre.chord (t/2)

def tone : Dyad := avg S.rayTone

/-- Remainder after centering and subtracting the current quadratic.
Not yet renormalized by `ν`. -/
def after (s : K) (x y : Orbital) (t : K) :=
  (∑ i ∈ S.opp false, S.mass i t • S.line s x y i t) -
  (∑ i ∈ S.opp false, S.mass i t * S.baseAt i t) • kip2 y x -
  (S.d s)^2 • kip2 y (sing (S.rayTone t) x)

theorem lifts_line {α R : Type} [Reps α R] {θ : α → K} {v w : α → Orbital} {p : ℝ} {U : Set α}
    (a : ClearOn p v U) (b : ClearOn p w U) (l : LiftsOn θ U) (hp : 0 ≤ p) (n y) :
    LiftsOn (fun t => Flare.line n (θ t) (v t) (w t) y) U := by
  have V := liftsOn_qPot a.lifts b.lifts a.band b.band
    (.const 1) (.const 1) l (fun _ _ => one_ne_zero)
  refine LiftsOn.smul (.const _) (.iterZ_family (r := p) (f := fun t => starPot (θ t) (v t) (w t))
    (a := fun _ => 0) (v := fun _ _ => y) ?_ ?_ (.const _) (.const _))
  · exact V.mono (fun t h => ⟨h.1, trivial⟩)
  · intro t h
    exact (field_qPot (a.band t h) (b.band t h) hp one_ne_zero
      (by rw [sub_self, div_one]; exact .one) _).hol 0

theorem lifts_baseAt (hi : i ∈ active S.P) : Lifts (S.baseAt i) := by
  have v := S.source_clear hi
  have h := liftsOn_qPot v.lifts v.lifts v.band v.band
    (.const 1) (S.radius_lifts hi) (angle_lifts i) (fun _ _ => (S.radius_pos hi _).ne')
  exact (h.comp (LiftsOn.id.pair (.const 0)) (fun _ _ => ⟨trivial, trivial⟩)).re

omit [Truss] in
theorem lifts_half : Lifts (fun t : K => t/2) :=
  .div .id (.const _) (fun _ _ => two_ne_zero)

theorem lifts_color : Lifts S.color := by
  apply LiftsOn.pi
  intro k
  refine LiftsOn.sum fun i m => ?_
  have hi := Static.opp_active m
  exact .mul ((S.mass_lifts hi).mul
      ((LiftsOn.div (.const _) (S.radius_lifts hi) (fun _ _ => (S.radius_pos hi _).ne')).pow 2))
    (lifts_line (S.source_clear hi) (S.source_clear hi) lifts_half le_rfl _ _).re

omit [Truss] in
theorem lifts_chord : Lifts (fun t => Lyre.chord (t/2)) := by
  apply LiftsOn.pi
  intro j
  have c := lifts_half.cos
  have s := lifts_half.sin
  fin_cases j
  · exact c.pow _
  · exact s.neg.mul c
  · exact s.pow _

theorem lifts_rayTone : Lifts S.rayTone :=
  .pi fun k => (S.lifts_color.apply k).smul lifts_chord

def struck (x y : Orbital) : Dyad →ₗ[K] KC where
  toFun k := kip2 y (voice x k)
  map_add' := by intros; rw [map_add, kip2_add_right]
  map_smul' := by intros; rw [map_smul, kip2_real_right]; rfl

theorem lifts_after (ps : 0 < s) (c : Price 0 s) (ax : Band 0 x) (ay : Band 0 y) :
    Lifts (S.after s x y) := by
  unfold after
  refine LiftsOn.sub (.sub (.sum ?_) (.smul (.sum ?_) (.const _)))
    (.smul (.const _) (S.lifts_rayTone.linear (struck x y)))
  · exact fun i m => (S.mass_lifts (Static.opp_active m)).smul
      (S.line_lifts (Static.opp_active m) ps c ax ay)
  · exact fun i m => (S.mass_lifts (Static.opp_active m)).mul
      (S.lifts_baseAt (Static.opp_active m))

omit [Truss] in
theorem center_eq :
    S.center = avg (fun t => ∑ i ∈ S.opp false, S.mass i t * S.baseAt i t) := by
  rw [center, Pairing.center, avg_sum]
  exact Finset.sum_congr rfl fun i _ => integralZ_congr fun _ _ => mul_assoc ..

omit [Truss] in
theorem avg_by (f : K → K) (z : KC) :
    avg (fun x => f x • z) = avg f • z :=
  avg_map f ((LinearMap.id : K →ₗ[K] K).smulRight z)

theorem Probe.after_eq {S : Scene} (px : S.Probe false s e x) (ps : 0 < s) (ay : SoftZ y) :
    avg (S.after s x y) =
      (S.d s)^2 • (S.Λ s e • kip2 y x - kip2 y (sing S.tone x)) := by
  have k : avg (fun t => kip2 y (sing (S.rayTone t) x)) = kip2 y (sing S.tone x) :=
    avg_map S.rayTone (struck x y)
  unfold after
  rw [avg_sub, avg_sub, ← S.kip_V _ ps px.smooth.soft ay, px.eigen, kip2_real_right,
      avg_by, ← S.center_eq, avg_smul, k, smul_sub, smul_smul, Λ, ν,
      mul_inv_cancel_left₀ (pow_ne_zero 2 (S.d_pos ps).ne'), sub_smul]

omit [Truss] in
theorem rayTone_eq (t) :
    S.rayTone t =
      ∑ i ∈ S.opp false,
        (S.mass i t * (S.slipRay i t)^2) • dyad (t/2) (S.source i t) := by
  funext k
  simp only [rayTone, color, Finset.sum_apply, Pi.smul_apply, dyad, Finset.sum_smul, mul_smul]

omit [Truss] in
theorem rayTone_struck (x y t) :
    kip2 y (sing (S.rayTone t) x) =
      ∑ i ∈ S.opp false, (S.mass i t * (S.slipRay i t)^2) •
        kip2 y (sing (dyad (t/2) (S.source i t)) x) := by
  change struck x y _ = _
  simp only [S.rayTone_eq, map_sum, map_smul]
  rfl

omit [Truss] in
theorem d_slip (s i t) : S.d s * S.slipRay i t = s / S.radius i t := by
  rw [d, slipRay, ← mul_div_assoc, div_mul_cancel₀ _ S.screen_pos.ne']

def tail (s : K) (x : Orbital) (i : Species) (t : K) :=
  residue s (S.radius i t) (t/2) (S.source i t) x

theorem after_tail (ps : 0 < s) (ax : SoftZ x) (y t) :
    S.after s x y t =
      ∑ i ∈ S.opp false, S.mass i t • kip2 y (S.tail s x i t) := by
  rw [after, S.rayTone_struck, Finset.sum_smul, Finset.smul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have a := (S.source_good (Static.opp_active hi) t).soft
  have p := (S.radius_pos (Static.opp_active hi) t).ne'
  rw [tail, residue, qCenterβ_nil a a ax ps.ne' p, Static.centered_act a ax ps.ne' p,
    kip2_sub_right, kip2_sub_right, kip2_real_right, kip2_real_right, line, Strike.form, baseAt,
    S.angle_thin hi, smul_sub, smul_sub]
  rw [← S.d_slip, mul_pow, mul_smul, mul_smul, mul_smul,
    smul_comm ((S.d s)^2) (S.mass i t)]

theorem soft_tail (ps : 0 < s) (ax : SoftZ x) (hi : i ∈ active S.P) (t) :
    SoftZ (S.tail s x i t) := by
  have a := (S.source_good hi t).soft
  have p := (S.radius_pos hi t).ne'
  rw [tail, residue, qCenterβ_nil a a ax ps.ne' p, Static.centered_act a ax ps.ne' p]
  exact Static.soft_sub
    (Static.soft_sub (soft_logTrapβ a a ax ps.ne' p [] _) (Static.soft_real ax _))
    (Static.soft_real (Lyre.soft_sing ax _) _)

section
omit [Truss]

theorem slip_near (t) : S.slipRay .broad t - 1 ≺ₖ 1 := by
  have h : S.radius .broad t - S.p.screen ≺ₖ S.p.screen := S.width_unit _
  rw [slipRay, div_sub_one (S.radius_pos (broad_active _) t).ne', ← neg_sub (S.radius .broad t)]
  kgrow [h]

theorem slip_outer (a : S.P = false) (o t) : S.slipRay (.outer o) t ≐ₖ eta := by
  unfold slipRay radius eta
  kgrow [S.screen_unit a, S.sound.width_outer_abs o (S.ψ-t) a]

theorem slip_lim (hi : i ∈ S.opp false) (t) : S.slipRay i t ≲ₖ 1 := by
  rcases Static.opp_cases hi with rfl|⟨a, o, rfl⟩
  · change S.slipRay .broad _ ≲ₖ 1
    kgrow [S.slip_near t]
  · exact (S.slip_outer a _ _).1.trans eta_tiny.bound

theorem Thin.ratio {S : Scene} (h : S.Thin s) (hi : i ∈ S.opp false) (t) :
    s / S.radius i t ≺ₖ 1 := by
  rw [← S.d_slip]
  kgrow [h.d, S.slip_lim hi t]

theorem source_reflect (hi : i ∈ active S.P) (t) :
    S.source i t ∘ reflect = S.source i t :=
  funext fun y => ((S.source_good hi t).centered y).1

theorem source_twin (hi : i ∈ active S.P) (t) :
    QTwin (S.source i t) (S.source i t) :=
  let h := Static.center_match (S.source_good hi t).centered
  h.twin h

end

theorem tail_bound (h : S.Thin s) (ax : Smooth x) (hi : i ∈ S.opp false) (t) :
    knorm2 (S.tail s x i t) ≲ₖ S.d s ^ 4 := by
  have m := Static.opp_active hi
  apply (residue_bound ax (S.source_smooth m t) (S.source_twin m t)
    (S.source_reflect m t) h.pos.ne' (S.radius_pos m t).ne'
    (by simpa only [abs_one] using (h.ratio hi t).lt.le) _).trans
  rw [← S.d_slip]
  otame [S.slip_lim hi t]

theorem after_bound (h : S.Thin s) (ax : Smooth x) (ay : Band 0 y) :
    (avg (S.after s x y)).abs ≲ₖ S.d s ^ 4 * knorm2 y := by
  obtain ⟨t, ht⟩ := avg_someC (S.lifts_after h.pos h.price ax.band ay)
  apply ht.trans
  rw [S.after_tail h.pos ax.soft]
  refine sum_abs fun i hi => ?_
  have m := Static.opp_active hi
  otame [S.soft_tail h.pos ax.soft m t, ay.softZ, S.mass_lim m t, S.tail_bound h ax hi t]

theorem sing_band (k : Dyad) (ax : Smooth x) : Band 0 (sing k x) := by
  have h (i) : Band 0 (Lyre.axis (k i) i x) :=
    let a := ax.yPos i
    let b := ax.pMom i
    PhaseBand.add
      (((a.yPos i).band.const_smul (k i 0)).add
        (((a.pMom i).add (b.yPos i)).band.const_smul (k i 1)))
      ((b.pMom i).band.const_smul (k i 2))
  exact (h 0).add (h 1)

theorem Probe.residual {S : Scene} (px : S.Probe false s e x) (h : S.Thin s) :
    knorm2 (sing S.tone x - S.Λ s e • x) ≲ₖ S.d s ^ 2 := by
  let y := sing S.tone x - S.Λ s e • x
  have ay : Band 0 y :=
    (sing_band _ px.smooth).sub (px.smooth.band.const_smul (S.Λ s e))
  have b := S.after_bound h px.smooth ay
  rw [px.after_eq h.pos ay.softZ, ← kip2_real_right, ← neg_sub (kip2 y (sing _ _)),
    ← kip2_sub_right, show sing S.tone x - _ = y from rfl,
    ay.softZ.integrableZ.kip2_self] at b
  change knorm2 y ≲ₖ S.d s ^ 2
  kgrow [b, S.d_pos h.pos]

end Scene

/-- Limited and infinitesimally close. -/
structure Like (x y : K) : Prop where
  diff : x - y ≺ₖ 1
  bound : y ≲ₖ 1

namespace Like
omit [Truss]
variable {x y z u v : K}

theorem refl (a : x ≲ₖ 1) : Like x x := ⟨by rw [sub_self]; kgrow [], a⟩

theorem left (h : Like x y) : x ≲ₖ 1 := by kgrow [h.diff, h.bound]

theorem symm (h : Like x y) : Like y x := ⟨by rw [← neg_sub x]; kgrow [h.diff], h.left⟩

theorem trans (h : Like x y) (k : Like y z) : Like x z :=
  ⟨sub_add_sub_cancel x y z ▸ h.diff.add k.diff, k.bound⟩

theorem add (h : Like x y) (k : Like u v) : Like (x+u) (y+v) :=
  ⟨by rw [add_sub_add_comm]; exact h.diff.add k.diff, h.bound.add k.bound⟩

theorem sub (h : Like x y) (k : Like u v) : Like (x-u) (y-v) :=
  ⟨by rw [sub_sub_sub_comm]; exact h.diff.sub k.diff, h.bound.sub k.bound⟩

theorem mul (h : Like x y) (k : Like u v) : Like (x*u) (y*v) := by
  refine ⟨?_, by kgrow [h.bound, k.bound]⟩
  rw [← sub_add_sub_cancel _ (y*u) _, ← sub_mul, ← mul_sub]
  kgrow [h.diff, h.bound, k.diff, k.left]

theorem pow (h : Like x y) (n : ℕ) : Like (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact refl .rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem one (h : x - 1 ≺ₖ 1) : Like x 1 := ⟨h, .rfl⟩

theorem zero (h : x ≺ₖ 1) : Like x 0 := ⟨by rwa [sub_zero], .zero⟩

theorem inv (h : Like x y) (hy : 1 ≲ₖ y) : Like x⁻¹ y⁻¹ := by
  have py : y ≠ 0 := by kgrow [hy]
  have px : x ≠ 0 := by kgrow [hy, h.diff]
  refine ⟨?_, by kgrow [hy]⟩
  rw [inv_sub_inv px py]
  kgrow [h.diff, h.symm.diff, hy]

theorem div (h : Like x y) (k : Like u v) (hv : 1 ≲ₖ v) : Like (x/u) (y/v) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (k.inv hv)

end Like

theorem avg_like {f g : K → K} (l : Lifts f) (m : Lifts g) (h : ∀ t, Like (f t) (g t)) :
    Like (avg f) (avg g) := by
  obtain ⟨x, hx⟩ := avg_some (l.sub m)
  obtain ⟨y, hy⟩ := avg_some m
  exact ⟨avg_sub f g ▸ hx.trans_strict (h x).diff, hy.trans (h y).bound⟩

namespace Scene

open Point.Flare
open Point.Lyre (sing)
variable (S : Scene) {s e : K} {x : Orbital}

section
omit [Truss]

theorem hasBroad : Species.broad ∈ S.opp false :=
  Finset.mem_filter.mpr ⟨broad_active _, by decide⟩

theorem mass_broad (t) : Like (S.mass .broad t) 1 :=
  .one ((S.sound.mass_main true _).trans_strict mu_tiny)

/-- Broad contribution alone, in a bounded profile. -/
theorem opp_mean {f : Species → K} {t z}
    (h : ∀ i ∈ S.opp false, f i ≲ₖ 1) (g : Like (f .broad) z) :
    Like (∑ i ∈ S.opp false, S.mass i t * f i) z := by
  rw [← Finset.add_sum_erase _ _ S.hasBroad]
  have b := (S.mass_broad t).mul g
  rw [one_mul] at b
  refine (add_zero z) ▸ ?_
  apply b.add
  apply Like.zero
  refine (KLittle.sum ?_).strict one_ne_zero
  intro i m
  obtain ⟨ne, hi⟩ := Finset.mem_erase.mp m
  have l : S.mass i t ≺ₖ 1 := by
    rcases Static.opp_cases hi with rfl|⟨a, o, rfl⟩
    · exact (ne rfl).elim
    · exact (S.sound.mass_outer _ _ a).1.trans_strict mu_tiny
  kgrow [l, h i hi]

end

def Moment (x : Orbital) (F : K) : Prop :=
  ∀ θ, PulseCost x θ - PreludeQ.ratio θ ^ 2 * F ≺ₖ 1

theorem after_quart (h : S.Thin s) (ax : Smooth x) {F : K}
    (l : F ≲ₖ 1) (m : Moment x F) (t) :
    Like ((S.after s x x t).re / S.d s ^ 4) (-F * ash t) := by
  have p := S.d_pos h.pos
  rw [S.after_tail h.pos ax.soft, KC.re_sum, Finset.sum_div]
  simp only [KC.smul_re, mul_div_assoc]
  refine S.opp_mean ?_ ?_
  · intro i hi
    otame [S.soft_tail h.pos ax.soft (Static.opp_active hi) t, ax.soft, ax.norm,
      S.tail_bound h ax hi t, p]
  · have g : -F * ash t ≲ₖ 1 := by otame [l, ash_lim t]
    have r := ((Like.one (S.slip_near t)).pow 4).mul (.refl g)
    rw [one_pow, one_mul] at r
    refine Like.trans ⟨?_, r.left⟩ r
    let z := (s / S.radius .broad t)^4 * (ash t * F)
    have hi := broad_active S.P
    have q : (kip2 x (S.tail s x .broad t) + z).abs ≺ₖ (s / S.radius .broad t)^4 :=
      residue_quart ax (S.source_smooth hi t) (S.source_twin hi t) (S.source_reflect hi t)
        h.pos.ne' (S.radius_pos hi t).ne' (h.ratio S.hasBroad t)
        ((S.source_good hi t).approx _) (m _)
    rw [div_sub' (pow_pos p _).ne']
    have e : S.d s ^ 4 * ((S.slipRay .broad t)^4 * (-F * ash t)) = -z := by
      rw [← mul_assoc, ← mul_pow, S.d_slip]; dsimp [z]; karith
    rw [e, sub_neg_eq_add,
      show (kip2 x _).re + z = (kip2 x (S.tail s x .broad t) + z).re by
        rw [KC.add_re, KC.ofK_re]]
    otame [q, p, S.d_slip s .broad t, S.slip_near t]

theorem Probe.unit {S : Scene} {b} (px : S.Probe b s e x) : kip2 x x = 1 :=
  (Static.ip_unit px.smooth.soft).mpr px.norm

theorem Probe.quart {S : Scene} (px : S.Probe false s e x) (h : S.Thin s)
    {F : K} (l : F ≲ₖ 1) (m : Moment x F) :
    S.Λ s e - (kip2 x (sing S.tone x)).re + coal * S.d s ^ 2 * F ≺ₖ S.d s ^ 2 := by
  have p := S.d_pos h.pos
  have b := avg_like
    ((S.lifts_after h.pos h.price px.smooth.band px.smooth.band).re.div
      (.const (S.d s ^ 4)) (fun _ _ => (pow_pos p _).ne'))
    ((LiftsOn.const (-F)).mul ash_lifts)
    (S.after_quart h px.smooth l m)
  have q : avg (fun t => (S.after s x x t).re / S.d s ^ 4) =
      (avg (S.after s x x)).re / S.d s ^ 4 := by
    simp only [div_eq_inv_mul]
    exact avg_map _ ((S.d s ^ 4)⁻¹ • KC.reₗ)
  rw [q, px.after_eq h.pos px.smooth.soft, px.unit, KC.smul_re, KC.sub_re, KC.smul_re,
    KC.one_re, mul_one, avg_mul, show avg ash = coal from rfl] at b
  suffices j : (S.Λ s e - (kip2 x (sing S.tone x)).re + coal * S.d s ^ 2 * F) / S.d s ^ 2 ≺ₖ 1 by
    otame [j, p]
  convert b.diff using 1
  field_simp
  karith

end Scene

section
omit [Truss]

theorem log_diff_bound {a b : K} (pa : 0 < a) (pb : 0 < b) (k : a ≐ₖ b) :
    K.log a - K.log b ≲ₖ (a-b)/b := by
  have h {a b : K} (x : 0 < a) (y : 0 < b) : K.log a - K.log b ≤ (a-b)/b := by
    have g := K.add_one_le_exp (.log (a/b))
    rw [K.exp_log (div_pos x y), K.log_div x.ne' y.ne'] at g
    rw [sub_div, div_self y.ne']
    karith [g]
  rcases le_total 0 (K.log a - K.log b) with l|l
  · exact .of_le l (h pa pb)
  · have l' : 0 ≤ K.log b - K.log a := by karith [l]
    have g := KBound.of_le (b := Ultra.Budget.base) l' (h pb pa)
    rw [← neg_sub (K.log a), ← neg_sub a] at g
    kgrow [g, k, pa, pb]

theorem log_lim {a : K} (pa : 0 < a) (k : a ≐ₖ 1) : K.log a ≲ₖ 1 := by
  have h := log_diff_bound pa zero_lt_one k
  rw [K.log_one, sub_zero] at h
  kgrow [h, k]

end

namespace Scene

variable (S : Scene)

theorem center_lim (a : S.P = false) : S.center ≲ₖ 1 := by
  have l : Lifts (fun t => ∑ i ∈ S.opp false, S.mass i t * S.baseAt i t) :=
    .sum fun i hi => (S.mass_lifts (Static.opp_active hi)).mul
      (S.lifts_baseAt (Static.opp_active hi))
  obtain ⟨t, h⟩ := avg_some l
  rw [S.center_eq]
  refine h.trans (.sum fun i hi => ?_)
  have m := Static.opp_active hi
  have q := S.source_smooth m t
  have p := S.radius_pos m t
  rw [baseAt, qPot_zero q.soft q.soft one_ne_zero p.ne', qAt, ite_eq_left rfl,
    (S.source_good m t).unit, KC.add_re, KC.smul_re, KC.one_re, mul_one, mul_add]
  refine .add ?_ ?_
  · otame [S.mass_lim m t, abs_qTest q.soft q.soft (angle i t), q.sob 2, q.norm]
  rcases Static.opp_cases hi with rfl|⟨_, o, rfl⟩
  · have e : S.radius .broad t ≐ₖ 1 :=
      (S.sound.width_broad _).trans (S.screen_unit a)
    change S.mass .broad t * K.log (S.radius .broad t) ≲ₖ 1
    change 0 < S.radius .broad t at p
    otame [log_lim p e, S.mass_broad t |>.left]
  · have e : S.radius (.outer (!false, o)) t ≐ₖ halo := S.sound.width_outer_abs _ _ a
    have g : S.mass (.outer (!false, o)) t ≐ₖ mu := S.sound.mass_outer _ _ a
    have j := Static.log_bound p (by otame [e, halo_mist]) e.1.up
    otame [g, j, Static.mu_mist]

end Scene
end

/-!
# Thin-target estimates

Continuing the harmonic test tools for thin targets (reflecting proof,
ADS hmem):

* Control anisotropy of the current quadratic in the ordinary
  chambers; ensure a two-sided estimate for this splitting by imposing
  a condition on the outer weights.
* Estimate resonance shifts, through quartic order. We use the
  sector-independent strict fourth moment bounds on a limiting
  quadratic level, while testing isolation for the **current**
  quadratic. This will allow extremely small widths (satellite);
  in particular we don't need high-order expansions of the actual
  states in the outer scale or very precise relations between modulated
  and unmodulated data.
-/

open Pack ZoomCalc Point
open scoped ComplexConjugate

variable [Zoom]

open scoped Truss Static.Backing Point.Stage

/-- Anisotropy scale. -/
def anis := mu / halo ^ 2

/-- Anisotropy weight factor for each ruling. -/
def anisWeight (k : Kit) (b : Bool) := k.b (b, true) / (k.α (b, true))^2

namespace Scene

/-- Signed splitting of oscillator frequencies. -/
def split (S : Scene) := Lyre.note (S.tone 0) - Lyre.note (S.tone 1)

structure SplitOK (S : Scene) : Prop where
  upper : S.split ≲ₖ anis
  lower : S.P = false → anis ≲ₖ S.split

end Scene

/-- The splitting property of the selected parameters. -/
def Parted (k : Kit) := ∀ S : Scene, S.k = k → S.SplitOK

theorem anis_pos : 0 < anis := div_pos mu_pos (pow_pos halo_pos _)
theorem anis_mist : anis ≺ₖ[mist] 1 := by unfold anis; kgrow [halo_mist, Static.mu_mist]
theorem anis_haze : anis ≐ₖ[haze] 1 := by unfold anis; kgrow [rates]

theorem weight_pos {k : Kit} (h : k.Plain) (b) : 0 < anisWeight k b :=
  div_pos (h.weight_pos _) (pow_pos (h.scale_pos _) _)

theorem weight_lim {k : Kit} (h : k.Plain) (b) : anisWeight k b ≐ₖ 1 := by
  unfold anisWeight
  kgrow [h.weight (b, true), h.scale (b, true)]

variable [Truss]
open Point.Flare
open Point.Lyre (note sing determinant chord)

theorem line_lim {v w} (a : SoftZ v) (b : SoftZ w) (θ i) :
    (Flare.line 2 θ v w (yAxis i)).abs ≲ₖ sob 4 v * sob 4 w := by
  have h := line_bound a b (n := 2) (by decide) θ (yAxis i)
  rw [Static.axis_norm, show max 2 4 = 4 from rfl] at h
  otame [h]

theorem bar_lim {v} (a : Smooth v) (θ i) : bar θ v i ≲ₖ 1 := by
  unfold bar; otame [line_lim a.soft a.soft θ i, a.sob 4]

theorem bar_diff {v w} (a : SoftZ v) (b : SoftZ w)
    (v' : sob 4 v ≲ₖ 1) (w' : sob 4 w ≲ₖ 1) (θ i) :
    bar θ v i - bar θ w i ≲ₖ sob 4 (v - w) := by
  rw [bar, bar, ← KC.sub_re, ← Pi.sub_apply, line_diff a b, Pi.add_apply]
  have c := Static.soft_sub a b
  otame [line_lim a c θ i, line_lim c b θ i, v', w']

namespace Scene
variable (S : Scene)

theorem bar_near {i} (hi : i ∈ active S.P) (t θ j) :
    Like (bar θ (S.source i t) j) (bar θ i.template j) :=
  have a := S.source_good hi t
  have b : Smooth i.template := ⟨i.template_soft, i.template_sob⟩
  ⟨(bar_diff a.soft b.soft (a.sob_bound 4) (b.sob 4) θ j).trans_strict (a.approx 4),
    bar_lim b _ _⟩

theorem color_near (t j) : Like (S.color t j) (bar (t/2) ground j) := by
  unfold color
  simp only [mul_assoc]
  apply S.opp_mean
  · intro i hi
    otame [S.slip_lim hi t, bar_lim (S.source_smooth (Static.opp_active hi) t) (t/2) j]
  · have g := ((Like.one (S.slip_near t)).pow 2).mul (S.bar_near (broad_active _) t (t/2) j)
    rw [one_pow, one_mul] at g
    exact g

omit [Truss] in
theorem avg_entry (f : K → Dyad) (i j) : avg f i j = avg (fun t => f t i j) :=
  (avg_map f ((LinearMap.proj j : Tri →ₗ[K] K).comp (LinearMap.proj i : Dyad →ₗ[K] Tri))).symm

omit [Truss] in
theorem tone_eq (i j) : S.tone i j = avg (fun t => S.color t i * chord (t/2) j) :=
  avg_entry S.rayTone i j

theorem lifts_bar {v} (a : Smooth v) (i) : Lifts (fun t => bar (t/2) v i) :=
  (lifts_line (.const a.band) (.const a.band) lifts_half le_rfl _ _).re

omit [Truss] in
theorem chord_lim (θ j) : chord θ j ≲ₖ 1 := by
  fin_cases j <;> simp [Lyre.chord] <;> kgrow []

theorem tune_like (i j) : Like (S.tone i j) (PreludeQ.tune i j) := by
  have e : PreludeQ.tune = avg (fun t => dyad (t/2) ground) := by
    unfold dyad; simp only [bar_g]
    exact PreludeQ.tune_avg
  rw [S.tone_eq, e, avg_entry]
  have c := lifts_chord.apply j
  exact avg_like ((S.lifts_color.apply i).mul c)
    ((lifts_bar ground_tuned.regular i).mul c)
    (fun t => (S.color_near t i).mul (.refl (chord_lim _ _)))

open Point.PreludeQ (high low)

theorem det_like (i) : Like (determinant (S.tone i)) ((high * PreludeQ.σ)^2) := by
  rw [← PreludeQ.det_tune i]
  exact ((S.tune_like i 0).mul (S.tune_like i 2)).sub ((S.tune_like i 1).pow 2)

theorem clear : Lyre.ClearTone S.tone := by
  intro i
  constructor
  · have g : S.tone i 2 - high ≺ₖ 1 := (S.tune_like i 2).diff
    kgrow [g, PreludeQ.high_lim, PreludeQ.high_pos]
  · have p := pow_pos (mul_pos PreludeQ.high_pos PreludeQ.σ_pos) 2
    kgrow [(S.det_like i).diff, p, PreludeQ.high_lim, PreludeQ.σ_lim]

theorem note_like (i) : Like (note (S.tone i)) (high * PreludeQ.σ) := by
  refine ⟨?_, by otame [PreludeQ.high_lim, PreludeQ.σ_lim]⟩
  have k := (S.det_like i).diff
  rw [show determinant (S.tone i) = _ from (S.clear i).sq.symm, sq_sub_sq] at k
  have l : high * PreludeQ.σ ≤ note (S.tone i) + high * PreludeQ.σ :=
    le_add_of_nonneg_left (S.clear i).pos.le
  otame [k, l, mul_pos PreludeQ.high_pos PreludeQ.σ_pos, PreludeQ.high_lim, PreludeQ.σ_lim]

def γ := Lyre.gamma S.tone

theorem gamma_like : Like S.γ (Lyre.gamma PreludeQ.tune) := by
  rw [PreludeQ.gamma_tune, two_mul]
  exact (S.note_like 0).add (S.note_like 1)

theorem gamma_lim : S.γ ≐ₖ 1 := by otame [S.gamma_like.diff, PreludeQ.gamma_lim]

end Scene

omit [Truss] in
theorem ne_circle : circleZ.set.Nonempty := by
  rw [circleZ_set]
  exact Set.nonempty_Icc.mpr (mul_nonneg (by norm_num) K.pi_pos.le)

theorem avg_const (c : K) : avg (fun _ => c) = c := by
  simp only [avg, smul_eq_mul, integralZ_mul_const, Bend.Crew.mass_one, one_mul]

theorem avg_mono {f g : K → K} (a : LiftsOn f circleZ.set) (b : LiftsOn g circleZ.set)
    (h : ∀ x ∈ circleZ.set, f x ≤ g x) : avg f ≤ avg g :=
  have c : LiftsOn Static.wtX circleZ.set := .sub (.const _) (LiftsOn.id.cos)
  integralZ_mono (c.mul a).integrableZ (c.mul b).integrableZ fun x m =>
    mul_le_mul_of_nonneg_left (h x m) (Static.wtX_nonneg x)

theorem avg_pos {f : K → K} {R : K} (l : LiftsOn f circleZ.set)
    (p : ∀ x ∈ circleZ.set, 0 < f x ∧ f x ≐ₖ R) :
    0 < avg f ∧ avg f ≐ₖ R := by
  obtain ⟨x, m, a⟩ := circleZ.compact_set.exists_isMinOn ne_circle l
  obtain ⟨y, n, b⟩ := circleZ.compact_set.exists_isMaxOn ne_circle l
  have k : f x ≤ avg f := by
    rw [← avg_const (f x)]
    exact avg_mono (.const _) l (fun _ e => a e)
  have j : avg f ≤ f y := by
    rw [← avg_const (f y)]
    exact avg_mono l (.const _) (fun _ e => b e)
  exact ⟨(p x m).1.trans_le k, by kgrow [p x m, p y n, k, j]⟩

namespace Scene

variable (S : Scene)

/-- Coefficient in the determinant difference. -/
def glow (t : K) :=
  S.tone 0 0 * chord (t/2) 2 +
  S.tone 1 2 * chord (t/2) 0 -
  (S.tone 0 1 + S.tone 1 1) * chord (t/2) 1

theorem glow_pos (t) : 0 < S.glow t ∧ S.glow t ≐ₖ 1 := by
  let θ := t/2
  have c j := Like.refl (chord_lim θ j)
  open Point.PreludeQ in
  have l : Like (S.glow t) (low * K.sin θ ^ 2 + high * K.cos θ ^ 2) := by
    have g := (((S.tune_like 0 0).mul (c 2)).add ((S.tune_like 1 2).mul (c 0))).sub
      (((S.tune_like 0 1).add (S.tune_like 1 1)).mul (c 1))
    simpa [tune] using! g
  open Point.PreludeQ in
  have p : low ≤ low * K.sin θ ^ 2 + high * K.cos θ ^ 2 := by
    have a : low ≤ high := by unfold low high; karith
    calc
      low = low * K.sin θ ^ 2 + low * K.cos θ ^ 2 := by
        rw [← mul_add, K.sin_sq_add_cos_sq, mul_one]
      _ ≤ _ := by gcongr
  refine Bend.strict_positive (PreludeQ.low_pos.trans_le p) ?_ l.diff
  kgrow [p, l.bound, PreludeQ.low_pos, PreludeQ.rate_eq, PreludeQ.σ_lim, PreludeQ.high_lim]

def diff (t : K) := S.color t 0 - S.color t 1

omit [Truss] in
theorem diff_tone (j) : S.tone 0 j - S.tone 1 j =
    avg (fun t => S.diff t * chord (t/2) j) := by
  simp only [diff, sub_mul, avg_sub, S.tone_eq]

theorem split_eq : S.γ * S.split = avg (fun t => S.diff t * S.glow t) := by
  rw [γ, Lyre.gamma, split, ← sq_sub_sq, (S.clear 0).sq, (S.clear 1).sq]
  calc
    _ = S.tone 0 0 * (S.tone 0 2 - S.tone 1 2) + S.tone 1 2 * (S.tone 0 0 - S.tone 1 0) -
      (S.tone 0 1 + S.tone 1 1) * (S.tone 0 1 - S.tone 1 1) := by karith
    _ = _ := by
      rw [S.diff_tone, S.diff_tone, S.diff_tone, ← avg_mul, ← avg_mul, ← avg_mul,
        ← avg_add, ← avg_sub]
      exact congrArg avg (funext fun t => by unfold glow; karith)

theorem split_ord
    (h : ∀ t ∈ circleZ.set, 0 < S.diff t ∧ S.diff t ≐ₖ anis) : S.SplitOK := by
  have l : Lifts (fun t => S.diff t * S.glow t) :=
    .mul ((S.lifts_color.apply _).sub (S.lifts_color.apply _))
      (.sub (.add (.mul (.const _) (lifts_chord.apply _)) (.mul (.const _) (lifts_chord.apply _)))
        (.mul (.const _) (lifts_chord.apply _)))
  have j := avg_pos (R := anis) (l.mono (Set.subset_univ _)) fun t m =>
    ⟨mul_pos (h t m).1 (S.glow_pos t).1, by otame [(h t m).2, (S.glow_pos t).2]⟩
  rw [← S.split_eq] at j
  have b : S.split ≐ₖ anis := by otame [j.2, S.gamma_lim]
  exact ⟨b.1, fun _ => b.2⟩

theorem bar_swap {v} (h : SoftZ v) (θ) :
    bar θ v 1 = bar θ (v ∘ swap) 0 := by
  unfold bar
  rw [← orth_line h orth_swap, show swap (yAxis 0) = yAxis 1 by
    funext i; fin_cases i <;> simp [swap, yAxis]]
  intro t y
  funext i
  fin_cases i <;> simp [swap]

def tint (i : Species) (t : K) :=
  S.mass i t * (S.slipRay i t)^2 *
    (bar (t/2) (S.source i t) 0 - bar (t/2) (S.source i t) 1)

omit [Truss] in
theorem diff_sum (t) : S.diff t = ∑ i ∈ S.opp false, S.tint i t := by
  simp only [diff, color, tint, mul_sub, Finset.sum_sub_distrib]

theorem split_primary (a : S.P = true) : S.SplitOK := by
  have g : Unmod true S.p S.u :=
    a ▸ S.ready.unmod S.allowed (S.sound.unmod a)
  have d := Static.API.doublet g
  have z : ∀ t, S.diff t = 0 := by
    intro t
    have r : S.source .broad t ∘ swap = S.source .broad t := by
      rw [source, d.const .broad (present_of_active (broad_active _))]
      exact funext fun y => d.linked.broad.radial (orth_swap y y)
    rw [S.diff_sum, opp, a, Static.sum_opp_true]
    change S.tint .broad _ = 0
    rw [tint, bar_swap (S.source_good (broad_active _) t).soft, r, sub_self, mul_zero]
  have b := S.split_eq
  simp only [z, zero_mul, avg_const] at b
  exact ⟨by otame [b, S.gamma_lim], fun e => by simp [a] at e⟩

omit [Truss] in
theorem outer_slip_like (a : S.P = false) (o t) :
    Like (S.slipRay (.outer o) t / eta) (1 / S.k.α o) := by
  have l : Like (S.radius (.outer o) t / halo) (S.k.α o) := by
    refine ⟨?_, (S.plain.scale o).1⟩
    rw [div_sub' halo_pos.ne', radius]
    kgrow [S.width_outer a o (S.ψ-t)]
  have k := Like.one ((S.sound.unit a).trans_strict tol_tiny)
  rw [slipRay, eta, div_inv_eq_mul, mul_comm, ← mul_div_assoc, mul_comm halo,
    ← div_div_eq_mul_div]
  exact k.div l (S.plain.scale o).2

omit [Truss] in
theorem outer_factor (a : S.P = false) (o t) :
    Like (S.mass (.outer o) t * (S.slipRay (.outer o) t)^2 / anis)
      (S.k.b o / (S.k.α o)^2) := by
  have l : Like (S.mass (.outer o) t / mu) (S.k.b o) := by
    refine ⟨?_, (S.plain.weight o).1⟩
    rw [div_sub' mu_pos.ne', mass]
    kgrow [S.m_outer a o (S.ψ-t)]
  have k := l.mul ((S.outer_slip_like a o t).pow 2)
  rw [div_pow, div_pow, one_pow, mul_one_div, div_mul_div_comm, eta, inv_pow, ← div_eq_mul_inv] at k
  exact k

theorem outer_tint (a : S.P = false) (o t) :
    Like (S.tint (.outer o) t / anis)
      (S.k.b o / (S.k.α o)^2 *
        (bar (t/2) (seed o.2) 0 - bar (t/2) (seed o.2) 1)) := by
  have h := S.bar_near (a.symm ▸ outer_active o) t (t/2)
  rw [tint, mul_div_right_comm]
  exact (S.outer_factor a o t).mul ((h 0).sub (h 1))

def glint (t : K) := bar (t/2) cart 0 - bar (t/2) cart 1

/-- Splitting profile from the outer species. -/
theorem direct (a : S.P = false) (t) :
    Like ((S.diff t - S.tint .broad t) / anis)
      (anisWeight S.k true * glint t) := by
  rw [S.diff_sum, opp, a, Static.sum_opp_false]
  change Like ((S.tint .broad t + (S.tint (.outer (true, false)) t +
    S.tint (.outer (true, true)) t) - _) / _) _
  rw [add_sub_cancel_left, add_div]
  have h := S.outer_tint a (true, false) t
  rw [show seed _ = ground from rfl, bar_g, bar_g, sub_self, mul_zero] at h
  have j := h.add (S.outer_tint a (true, true) t)
  rw [zero_add] at j
  exact j

def glimmer (t : K) :=
  bar (t/2) (S.flat.u .broad 0) 0 - bar (t/2) (S.flat.u .broad 0) 1

end Scene

omit [Truss] in
theorem compact_interval (l r : K) : CompactZ (Set.Icc l r) :=
  let ⟨_, h, g⟩ := rep_Icc l r
  ⟨_, fun {_} => h _, fun {a} ha => (g a ha).imp fun _ H => H.symm⟩

theorem compact_max {α R : Type} [Reps α R] {s : Set α} {f : α → K}
    (c : CompactZ s) (l : LiftsOn f s) (h : ∀ x ∈ s, f x ≲ₖ 1) :
    ∃ M, 0 < M ∧ M ≲ₖ 1 ∧ ∀ x ∈ s, |f x| ≤ M := by
  by_cases n : s.Nonempty
  · obtain ⟨x, m, b⟩ := c.exists_isMaxOn n l.abs
    exact ⟨|f x| + 1, by positivity, by otame [h x m],
      fun _ e => le_trans (b e) (le_add_of_nonneg_right zero_le_one)⟩
  · exact ⟨1, zero_lt_one, .rfl, fun x m => (n ⟨x, m⟩).elim⟩

/-- A uniform bound for change in the bar (half the diagonal
potential Hessian). -/
theorem bar_constant {U : K} (h : U ≲ₖ 1) :
    ∃ M, 0 < M ∧ M ≲ₖ 1 ∧ ∀ t ∈ circleZ.set, ∀ τ ∈ Set.Icc (anis^2) 1,
      ∀ v w, Gal ceiling v → Gal ceiling w → sob 4 v ≤ U → sob 4 w ≤ U →
      |bar (t/2) v 0 - bar (t/2) (v - τ • w) 0| ≤ M * τ := by
  let ball := {v : MapZ Y KC | Gal ceiling v.val ∧ sob 4 v.val ≤ U}
  let I := Set.Icc (anis^2) 1
  let D := circleZ.set ×ˢ I ×ˢ ball ×ˢ ball
  have C : CompactZ D := circleZ.compact_set.prod ((compact_interval ..).prod
    ((compact_gal ..).prod (compact_gal ..)))
  have pos τ (m : τ ∈ I) := (pow_pos anis_pos 2).trans_le m.1
  let f (x : K × K × MapZ Y KC × MapZ Y KC) :=
    (bar (x.1/2) x.2.2.1 0 - bar (x.1/2) (x.2.2.1.val - x.2.1 • x.2.2.2.val) 0) / x.2.1
  have l : LiftsOn f D := by
    have v : ClearOn 10 (fun x => x.2.2.1.val) D :=
      ⟨MapZ.unbundle LiftsOn.id.snd.snd.fst, fun _ m => band_ceiling m.2.2.1.1⟩
    have w : ClearOn 10 (fun x => x.2.2.2.val) D :=
      ⟨MapZ.unbundle LiftsOn.id.snd.snd.snd, fun _ m => band_ceiling m.2.2.2.1⟩
    have z := v.sub (w.smul LiftsOn.id.snd.fst)
    have θ : LiftsOn (fun x => x.1/2) D :=
      .div LiftsOn.id.fst (.const _) (fun _ _ => two_ne_zero)
    exact ((Scene.lifts_line v v θ (by norm_num) _ _).re.sub
      (Scene.lifts_line z z θ (by norm_num) _ _).re).div
        LiftsOn.id.snd.fst (fun _ m => (pos _ m.2.1).ne')
  have g : ∀ x ∈ D, f x ≲ₖ 1 := by
    rintro ⟨t, τ, v, w⟩ ⟨_, m, ⟨av, bv⟩, ⟨aw, bw⟩⟩
    change τ ∈ I at m
    change Gal ceiling v.val at av
    change sob 4 v.val ≤ U at bv
    change Gal ceiling w.val at aw
    change sob 4 w.val ≤ U at bw
    have b : sob 4 (v.val - τ • w.val) ≲ₖ 1 := by otame [pos τ m, m.2, bv, bw, h]
    have d := bar_diff av.soft (av.sub (aw.smulK τ)).soft (by otame [bv, h]) b (t/2) 0
    rw [sub_sub_cancel] at d
    dsimp [f]
    otame [d, bw, h, pos τ m]
  obtain ⟨M, p, u, b⟩ := compact_max C l g
  refine ⟨M, p, u, ?_⟩
  intro t m τ n v w av aw bv bw
  have k := b (t, τ, ⟨v, av.soft.lifts⟩, ⟨w, aw.soft.lifts⟩) ⟨m, n, ⟨av, bv⟩, ⟨aw, bw⟩⟩
  dsimp [f] at k
  rwa [abs_div, abs_of_pos (pos τ n), div_le_iff₀ (pos τ n)] at k

/-- The unmodulated broad contribution inherits a uniform bound by
the opposite-ruling Cartesian scale, from the stationary asymmetry
estimate. -/
theorem glimmer_constant :
    ∃ M, 0 < M ∧ M ≲ₖ 1 ∧ ∀ S : Scene, S.P = false → ∀ t ∈ circleZ.set,
    |S.glimmer t / anis| ≤ M * anisWeight S.k false := by
  obtain ⟨C, g⟩ := Static.API.anis_bound
  let U := sob 4 Species.broad.template + 1 + |K.real C|
  have b : U ≲ₖ 1 := by unfold U; kgrow [Species.broad.template_sob 4]
  obtain ⟨M, p, m, h⟩ := bar_constant b
  refine ⟨M, p, m, fun S a t n => ?_⟩
  let τ := anis * anisWeight S.k false
  have pos : 0 < τ := mul_pos anis_pos (weight_pos S.plain _)
  have e : τ ≐ₖ anis := by unfold τ; otame [weight_lim S.plain false]
  have r : τ ∈ Set.Icc (anis^2) 1 := by
    constructor
    · kgrow [e, pos, anis_mist]
    · kgrow [e, anis_mist]
  have upper : sob 8 (Static.anis S.flat.u) ≤ K.real C * τ := by
    obtain ⟨f, z, hf, hz, q⟩ := (S.straight.dist a).2
    have k : Unmod S.P S.flat.p S.flat.u := S.unmod
    rw [a, q] at k
    rw [show K.real C * τ = K.real C * anis * anisWeight S.k false from
      (mul_assoc ..).symm]
    exact g S.plain hf hz k
  let v := S.flat.u .broad 0
  have gv : GoodShape .broad v := S.flat.good' S.flat.B 0
  have vu : sob 4 v ≤ U := by
    have l := sob_add_le (u := v - Species.broad.template)
      (gv.soft.sub Species.broad.template_soft) Species.broad.template_soft 4
    rw [sub_add_cancel] at l
    have j := (gv.approx 4).lt
    rw [abs_one] at j
    unfold U
    karith [l, (abs_lt.mp j).2, abs_nonneg (K.real C)]
  have d : Gal ceiling (Static.anis S.flat.u) :=
    gv.gal.sub (gal_oPull gv.gal orth_swap)
  have wu : sob 4 (τ⁻¹ • Static.anis S.flat.u) ≤ U := by
    rw [sob_smulK, abs_of_pos (inv_pos.mpr pos), mul_comm, ← div_eq_mul_inv, div_le_iff₀ pos]
    refine (sob_mono d.soft (by decide : 4 ≤ 8)).trans (upper.trans ?_)
    apply mul_le_mul_of_nonneg_right _ pos.le
    unfold U
    karith [sob_nonneg 4 Species.broad.template, le_abs_self (K.real C)]
  have h' := h t n τ r v _ gv.gal (d.smulK τ⁻¹) vu wu
  have y : v - Static.anis S.flat.u = v ∘ swap := sub_sub_cancel v _
  rw [smul_smul, mul_inv_cancel₀ pos.ne', one_smul, y, ← Scene.bar_swap gv.soft] at h'
  rw [abs_div, abs_of_pos anis_pos, div_le_iff₀ anis_pos, mul_assoc,
    mul_comm (anisWeight ..)]
  exact h'

namespace Scene

variable (S : Scene)

theorem indirect (a : S.P = false) (t) (k : S.glimmer t / anis ≲ₖ 1) :
    Like (S.tint .broad t / anis) (S.glimmer t / anis) := by
  let v := S.source .broad t
  let w := S.flat.u .broad 0
  have h : SchwartzCap haze tol (v-w) := by
    change SchwartzCap haze tol (S.crew.branch S.P S.p _ _ -
      S.crew.branch S.P S.flat.p .broad 0)
    rw [a]
    exact (S.straight.dist a).1.shape (broad_active _) _
  have d i : bar (t/2) v i - bar (t/2) w i ≺ₖ anis := by
    have g : Smooth v := S.source_smooth (broad_active _) t
    have b : Smooth w := S.flat.smooth' S.flat.B 0
    refine (bar_diff g.soft b.soft (g.sob _) (b.sob _) _ _).trans_strict ?_
    otame [(schwartzCap_iff_sob.mp h).2 4, tol_haze, anis_haze]
  have q : Like ((bar (t/2) v 0 - bar (t/2) v 1)/anis)
      ((bar (t/2) w 0 - bar (t/2) w 1)/anis) := by
    refine ⟨?_, k⟩
    rw [← sub_div, sub_sub_sub_comm]
    otame [d 0, d 1]
  have b := ((S.mass_broad t).mul ((Like.one (S.slip_near t)).pow 2)).mul q
  rw [one_pow, mul_one, one_mul] at b
  rw [tint, mul_div_assoc]
  exact b

end Scene

theorem parting :
    ∃ C, 0 < C ∧ C ≲ₖ 1 ∧ ∀ k : Kit,
      C * anisWeight k false ≤ anisWeight k true → Parted k := by
  obtain ⟨M, p, m, h⟩ := glimmer_constant
  have l : Lifts Scene.glint :=
    (Scene.lifts_bar cart_tuned.regular 0).sub (Scene.lifts_bar cart_tuned.regular 1)
  obtain ⟨t₀, _, lo⟩ := circleZ.compact_set.exists_isMinOn ne_circle (l.mono (Set.subset_univ _))
  have g t : 0 < Scene.glint t ∧ Scene.glint t ≐ₖ 1 :=
    ⟨(cart_bar _).1, (bar_lim cart_tuned.regular (t/2) 0).sub
      (bar_lim cart_tuned.regular (t/2) 1), (cart_bar _).2⟩
  refine ⟨2 * M / Scene.glint t₀, div_pos (by positivity) (g _).1,
    by otame [m, (g t₀).2], ?_⟩
  rintro _ lt S rfl
  cases a : S.P with
  | true => exact S.split_primary a
  | false =>
    apply S.split_ord
    intro t n
    have q := h S a t n
    have b := S.indirect a t (by kgrow [q, m, weight_lim S.plain false])
    have j := (S.direct a t).add b
    rw [← add_div, sub_add_cancel] at j
    let D := anisWeight S.k true * Scene.glint t
    let A := D + S.glimmer t / anis
    have p₁ := weight_pos S.plain true
    have low : D/2 ≤ A := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (g t₀).1] at lt
      unfold A D
      karith [lt, (abs_le.mp q).1, mul_le_mul_of_nonneg_left (lo n) p₁.le]
    have p₂ : 0 < D := mul_pos p₁ (g t).1
    have d : D ≐ₖ 1 := by unfold D; otame [(g t).2, weight_lim S.plain true]
    have r : A ≐ₖ 1 := ⟨j.bound, by otame [low, p₂, d]⟩
    obtain ⟨u, w⟩ := Bend.strict_positive ((half_pos p₂).trans_le low) r
      (show S.diff t / anis - A ≺ₖ 1 from j.diff)
    exact ⟨(div_pos_iff_of_pos_right anis_pos).mp u, by otame [w, anis_pos]⟩

/-! ## Shift estimate -/

omit [Truss] in
theorem int_lb {x : K} (h : IntK x) (n : x ≠ 0) : 1 ≲ₖ x := by
  have k : 1 ≤ |x| := by
    rcases n.lt_or_gt with l|l
    · rw [abs_of_neg l]
      karith [h.add_one_le .zero l]
    · rw [abs_of_pos l]
      simpa using IntK.zero.add_one_le h l
  kgrow [k]

namespace Scene
variable (S : Scene)

theorem split_tiny : S.split ≺ₖ 1 := by
  unfold split
  rw [← sub_sub_sub_cancel_right _ _ (PreludeQ.high * PreludeQ.σ)]
  exact (S.note_like 0).diff.sub (S.note_like 1).diff

/-- Level distances have a dichotomy when the splitting has one,
relative to a scale of interest (or, for the first level, always). -/
theorem distances {p τ} (i : IntK p) (l : p ≲ₖ 1)
    (t : τ ≺ₖ 1) (g : p = 1 ∨ S.split ≺ₖ τ ∨ τ ≺ₖ S.split)
    (m : Y) (h : ModeIndex m) :
    Lyre.cost S.tone m - p * S.γ ≺ₖ₀ τ ∨ τ ≺ₖ₀ Lyre.cost S.tone m - p * S.γ := by
  rw [show Lyre.cost S.tone m - p * S.γ =
    (m 0 + m 1 + 1 - p) * S.γ + (m 0 - m 1) * S.split by
      unfold Lyre.cost γ Lyre.gamma split; karith]
  have k : m 0 - m 1 ≲ₖ m 0 + m 1 + 1 := by otame [h.nonneg 0, h.nonneg 1]
  by_cases e : m 0 + m 1 + 1 = p
  · rw [e] at k ⊢
    rw [sub_self, zero_mul, zero_add]
    by_cases a : m 0 - m 1 = 0
    · left; rw [a, zero_mul]; exact .zero
    have b := int_lb ((h.int 0).sub (h.int 1)) a
    rcases g with rfl|g|g
    · exact (a (by karith [e, h.nonneg 0, h.nonneg 1])).elim
    · left; otame [g, k, l]
    · right; otame [g, b]
  · right
    have j := int_lb ((((h.int 0).add (h.int 1)).add .one).sub i) (sub_ne_zero.mpr e)
    otame [j, l, k, t, S.split_tiny, S.gamma_lim]

open Point.PreludeQ (tune)
variable {S} {s e p τ : K} {x : Orbital}

theorem tune_change (S : Scene) (a : Smooth x) :
    knorm2 (sing S.tone x - sing tune x) ≺ₖ 1 := by
  rw [← Lyre.sing_sub, ← sob_zero (Lyre.soft_sing a.soft _)]
  exact (Lyre.sing_bound a (fun i j => (S.tune_like i j).diff.little) 0).strict one_ne_zero

namespace Probe
variable (px : S.Probe false s e x) (h : S.Thin s)
include px h

theorem close :
    knorm2 (sing tune x - S.Λ s e • x) ≺ₖ 1 := by
  have a := px.smooth.soft
  have b := Lyre.soft_sing a tune
  have c := Lyre.soft_sing a S.tone
  rw [← sub_sub_sub_cancel_left _ _ (sing S.tone x)]
  otame [px.residual h, S.tune_change px.smooth, h.d]

theorem fixed (l : p ≲ₖ 1) (k : S.Λ s e - p * S.γ ≺ₖ 1) :
    knorm2 (sing tune x - (p * Lyre.gamma tune) • x) ≺ₖ 1 := by
  have a := px.smooth.soft
  have b := Lyre.soft_sing a tune
  rw [← sub_add_sub_cancel _ (S.Λ s e • x) _, ← sub_smul,
    ← sub_add_sub_cancel (S.Λ s e) (p*S.γ) (p*_), ← mul_sub]
  otame [px.close h, k, S.gamma_like.diff, l, px.norm]

/-- Thin probe frequency shift test. If `p ≥ 2`, note the strict
upper bound on the moment relative to `2 p²`. -/
theorem shift
    (i : IntK p) (l : p ≲ₖ 1) (k : S.Λ s e - p * S.γ ≲ₖ τ)
    (t : τ ≺ₖ 1) (cost : S.d s ^ 2 ≲ₖ τ)
    (g : p = 1 ∨ S.split ≺ₖ τ ∨ τ ≺ₖ S.split) :
    ∃ F, Lyre.Bounds p F ∧
      S.Λ s e - p * S.γ + coal * S.d s ^ 2 * F ≺ₖ τ := by
  obtain ⟨F, b, m⟩ := PreludeQ.fourth px.smooth px.norm i l
    (px.fixed h l (k.trans_strict t))
  have a := px.smooth.soft
  have c := Lyre.soft_sing a S.tone
  have r : knorm2 (sing S.tone x - (p * S.γ) • x) ≲ₖ τ := by
    rw [← sub_add_sub_cancel _ (S.Λ s e • x) _, ← sub_smul]
    otame [px.residual h, cost, k, px.norm]
  have w : τ ≠ 0 := by otame [S.d_pos h.pos, cost]
  have j := S.clear.shift a px.norm w (S.distances i l t g) r
  refine ⟨F, b, ?_⟩
  rw [← sub_add_sub_cancel (S.Λ s e) (kip2 x (sing S.tone x)).re _, add_right_comm]
  otame [px.quart h b.limited m, cost, j]

theorem overlap (k : S.Λ s e - S.γ ≺ₖ 1) :
    1 ≲ₖ (kip2 squeezed x).abs := by
  have a := px.smooth.soft
  have c := Lyre.soft_sing a tune
  have l := PreludeQ.gap_Q a
  rw [px.norm, one_pow, mul_one, PreludeQ.gap_eq, PreludeQ.Q_eq a] at l
  have d := px.fixed h (p := 1) .rfl (by rwa [one_mul])
  rw [one_mul] at d
  have t : (kip2 x (sing tune x - Lyre.gamma tune • x)).re ≺ₖ 1 := by otame [px.norm, d]
  rw [kip2_sub_right, kip2_real_right, px.unit, KC.sub_re, KC.smul_re, KC.one_re, mul_one] at t
  rw [two_mul, ← le_sub_iff_add_le, add_sub_right_comm] at l
  otame [t, l, PreludeQ.gamma_pos, PreludeQ.gamma_lim]

theorem overlap_lead (v : 1 ≲ₖ (kip2 squeezed x).abs) :
    S.Λ s e - S.γ ≺ₖ 1 := by
  rw [← sub_sub_sub_cancel_right _ _ (Lyre.gamma tune)]
  refine KStrict.sub ?_ S.gamma_like.diff
  have a := px.smooth.soft
  have b := PreludeQ.squeezed_regular.soft
  have c := Lyre.soft_sing a tune
  have l : (kip2 squeezed (sing tune x - S.Λ s e • x)).abs ≺ₖ 1 := by
    otame [PreludeQ.norm, px.close h]
  rw [kip2_sub_right, ← Lyre.adj_sing b a, ← PreludeQ.Q_eq b, PreludeQ.eigen,
      kip2_real_left, kip2_real_right, ← sub_smul] at l
  rw [← neg_sub]
  kgrow [v, l]

theorem first (k : S.Λ s e - S.γ ≺ₖ 1) :
    S.Λ s e - S.γ + coal * S.d s ^ 2 * 2 ≺ₖ S.d s ^ 2 := by
  let τ := S.d s ^ 2 + |S.Λ s e - S.γ|
  have b : S.d s ^ 2 ≲ₖ τ := by unfold τ; otame []
  have t : τ ≺ₖ 1 := by unfold τ; otame [k, h.d]
  have g : S.Λ s e - 1 * S.γ ≲ₖ τ := by rw [one_mul]; unfold τ; otame []
  obtain ⟨F, j, a⟩ := px.shift h IntK.one .rfl g t b (.inl rfl)
  have f : F = 2 := by karith [j.lo, j.hi]
  unfold τ at a
  rw [f, one_mul] at a
  otame [coal_lim, a]

theorem high (i : IntK p) (l : p ≲ₖ 1) (p2 : 2 ≤ p)
    (g : S.split ≺ₖ S.d s ^ 2 ∨ S.d s ^ 2 ≺ₖ S.split)
    (k : S.Λ s e - p * S.γ + coal * S.d s ^ 2 * (2 * p^2) ≺ₖ S.d s ^ 2) :
    False := by
  obtain ⟨F, b, a⟩ := px.shift h i l (by otame [k, coal_lim, l])
    (by otame [h.d]) .rfl (.inr g)
  have c := k.sub a
  rw [add_sub_add_left_eq_sub, ← mul_sub] at c
  have lt : 1 ≤ 2 * p^2 - F := by karith [p2, b.hi, sq_nonneg (p-2)]
  otame [coal_lim, c, lt]

theorem mismatch (i : IntK p) (l : p ≲ₖ 1)
    (t : τ ≺ₖ 1) (g : S.split ≺ₖ τ) (r : S.d s ^ 2 ≺ₖ τ)
    (k : S.Λ s e - p * S.γ ≐ₖ τ) :
    False := by
  obtain ⟨F, b, a⟩ := px.shift h i l k.1 t r.bound (.inr (.inl g))
  otame [a, b.limited, coal_lim, r, k]

end Probe

variable (S) {i : Species}

theorem carry_overlap (hi : i ∈ present S.P) (ax : Smooth x)
    (l : 1 ≲ₖ (kip2 i.template x).abs) :
    1 ≲ₖ (kip2 (S.state i) x).abs := by
  have b := S.good hi
  have v : (kip2 (S.state i - i.template) x).abs ≺ₖ 1 := by
    otame [b.close, b.soft, i.template_soft, ax.soft, ax.norm]
  rw [kip2_sub_left] at v
  rw [← sub_sub_cancel (kip2 (S.state i) x) (kip2 i.template x)] at l
  kgrow [l, v]

structure Slim (i : Species) : Prop where
  mem : i ∈ present S.P
  side : i.side = false
  template : i.template = squeezed
  thin : S.Thin (S.W i)

omit [Truss] in
theorem slim : S.Slim .narrow := ⟨S.N, rfl, rfl, S.narrow⟩

omit [Truss] in
theorem slim_sat (a : S.P = false) : S.Slim .sat :=
  ⟨S.sat a, rfl, rfl, S.sat_thin a⟩

namespace Slim

variable {S} (h : S.Slim i)
include h

theorem probe : S.Probe false (S.W i) (S.cost i) (S.state i) := by
  rw [← h.side]
  exact S.carrier h.mem

theorem overlap (t : S.Thin s) (px : S.Probe false s e x)
    (k : S.Λ s e - S.γ ≺ₖ 1) :
    1 ≲ₖ (kip2 (S.state i) x).abs :=
  S.carry_overlap h.mem px.smooth (by rw [h.template]; exact px.overlap t k)

theorem lead : S.Λ (S.W i) (S.cost i) - S.γ ≺ₖ 1 := by
  apply h.probe.overlap_lead h.thin
  rw [← kip2_conj_symm, KC.abs_conj]
  apply S.carry_overlap h.mem PreludeQ.squeezed_regular
  rw [h.template, PreludeQ.unit, KC.abs_one]

theorem lim : S.Λ (S.W i) (S.cost i) ≲ₖ 1 := by otame [h.lead, S.gamma_lim]

theorem cost_lim (a : S.P = false) : S.cost i ≲ₖ 1 := by
  have l := h.lim
  unfold Λ ν at l
  otame [l, h.thin.d, S.d_pos h.thin.pos, S.center_lim a]

theorem shift :
    S.Λ (S.W i) (S.cost i) - S.γ + coal * S.d (S.W i)^2 * 2 ≺ₖ S.d (S.W i)^2 :=
  h.probe.first h.thin h.lead

theorem drift : S.Λ (S.W i) (S.cost i) - S.γ ≐ₖ S.d (S.W i)^2 := by
  otame [h.shift, coal_lim]

end Slim

end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Tunes
