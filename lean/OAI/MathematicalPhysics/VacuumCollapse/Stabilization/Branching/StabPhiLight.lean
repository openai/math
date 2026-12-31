module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PhiQuotient
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.StabPhiCross
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring.WiringAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.DampAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWaveUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Estimates near study points

Box estimates and secant lemma for the operator of Ha, including
feedback, wave residual and detuning. We work near reference scenes
and fields on a specified chamber and estimate through clipped versions.
Uniformity to the switch at reciprocal frequency zero is important.

* `Light.beam`, `Light.ray`: clipped operator and linearization, on
  basic scenes. `Light.Equipped`: hypotheses on the setup.
* `box_beam`: high regularity box estimate (we work in dimension two
  for the box). Also a version with settings varying and measuring
  on a listening time interval (`beam_tri`).
* `taylor`: uniform quadratic error on straight paths.
* `secant`: secant identification through convergence of settings.
  Compare the secant with one on a fixed line at fixed settings,
  using a rectangular box estimate: the vertical step measures
  the scale of the secant, the horizontal step can be taken
  infinitesimal since we have convergence to the fixed point
  and direction. No assumption on their ratio. Measure on a
  bounded time interval, to allow just local convergence of
  the field direction.
* `makeQuotientAPI` for the shrinking chamber in Hc: secant of
  the original operator on the chamber, using agreement with the
  clipped operator.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped SmoothBranching.FilterAll

section
namespace Stab
open scoped Extensions.Matrix
open SmoothBranching

open Filter Branching.Ultra SmoothBranching.Ultra SmoothBranching.Ultra.Cross Set Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground
open scoped ENat ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix
set_option synthInstance.maxSize 2048

local notation "Field" => Ground (Ten ℝ)

namespace Light

local notation "Xi" => Slots ℝ

def stage (r : ℝ) (w : Setup) (x : Xi) : Scene := ⟨w, .basic r, x⟩

/-- Clipped residual (wave plus detuning), for a basic scene
(`r = -1` for shrinking, `r = 1` for expanding). -/
def beam (γ : ℕ) (d : He.Damp) (r : ℝ) (w : Setup) (k : ℝ) (x : Xi) (u : Field) : Field :=
  (clip γ).eval (stage r w x) u + d.op k u

def ray (γ : ℕ) (d : He.Damp) (r : ℝ) (w : Setup) (k : ℝ) (x : Xi) (u : Field)
    (η : Xi) (v : Field) : Field :=
  (clip γ).devalξ (stage r w x) u v η + d.op k v

lemma beam_path [ClipAPI] (γ : ℕ) (d : He.Damp) (k : ℝ)
    {r : ℝ} {w : Setup} {x : Xi} {u v : Field} (hs : Shape 1 (stage r w x))
    (hu : u.Class 2 univ) (hv : v.Class 2 univ)
    (η : Xi) (t : ℝ) (y : V 3) :
    HasDerivAt (fun a : ℝ => beam γ d r w k (x + a • η) (u + a • v) t y)
      (ray γ d r w k x u η v t y) 0 := by
  have h₁ := hu.of_le (show 1 ≤ _ by decide)
  have h₂ := hv.of_le (show 1 ≤ _ by decide)
  have ho : (clip γ).ListenOK (stage r w x) u ((stage r w x).region univ) :=
    ⟨fun _ _ => h₁.at trivial, fun _ _ => ((ClipAPI.C_cd γ).of_le (by simp)).contDiffAt⟩
  have eq (a : ℝ) : d.op k (u + a • v) = d.op k u + a • d.op k v := by
    rw [d.op_eq, d.op_eq, d.op_eq, ← map_smul, ← map_add]
    congr 1
    refine Prod.ext rfl ?_
    funext q
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
    rw [h₁.dt_add (h₂.smul a) (mem_univ q)]
    simp only [Pi.add_apply, h₂.dt_smul a (mem_univ q), Pi.smul_apply]
  have hd : HasDerivAt (fun a : ℝ => d.op k (u + a • v) t y) (d.op k v t y) 0 := by
    simp only [eq]
    simpa only [one_smul] using!
      ((hasDerivAt_id' (0 : ℝ)).smul_const (d.op k v t y)).const_add (d.op k u t y)
  exact (ho.evalξ hs .univ (fun _ _ => h₂.at trivial) η (mem_univ t)
    (hu _ trivial y) (hv _ trivial y) ((ClipAPI.regular γ).smooth _)).add hd

/-! ## Hypotheses on a setup -/

def Equipped (n : ℕ) (r : ℝ) (w : Setup) : Prop :=
  (∀ x : Xi, Shape n (stage r w x)) ∧ (Setup.iso n).mem w.wires

variable {m n : ℕ} {P r : ℝ} {w : Setup}

lemma equipped_i (h : w.RightI n P) : Equipped n (-1) w :=
  let s := h.shape
  let ⟨p,hp,t⟩ := s.timed
  ⟨fun _ => ⟨⟨s.smooth.setup, s.smooth.paint⟩, ⟨p,hp,t.setup,t.recv,t.send⟩, s.span_pos⟩, h.iso⟩

lemma equipped_e (h : w.RightE n P) : Equipped n 1 w := ⟨h.shape, h.iso⟩

lemma Equipped.of_le (h : Equipped n r w) (hm : m ≤ n) : Equipped m r w :=
  let ⟨_,hw⟩ := h.2
  ⟨fun x => (h.1 x).of_le (by exact_mod_cast hm), _, Setup.iso_of_le hw hm⟩

private lemma mem_bound {E : Type*} {p : Gauge E} {x : E} (hx : p.mem x) : x ≲g[p] 1 :=
  let ⟨r,h⟩ := hx
  ⟨r, Ev.of_forall h, Budget.bound_base.mpr (.const _)⟩

/-! ## Estimates -/

variable {d : He.Damp}

section

variable {b : Hy Box} {T : Hy (Set ℝ)} {u : HC Field}

private lemma smooth_tri [RegAPI] [Micro.MoserAPI]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hb : Ev (b.dim ≤ 2)) {z : HC (Ground E)}
    (hz : z ≲g[(Iso (n+5) T).box b] 1) (hp : Ev (b.At (z.Per T))) :
    (fun t x => f (z t x)) ≲g[(Tri (n+4) n T).box b] 1 := by
  have safe : Wiring.SafeValues b {z | z 0 ∈ T} z :=
    fun _ ha _ hx => Budget.bound_base.mp (gbound_ofNorm_iff.mp
      ((Wiring.box_value hz hx).vertex ha))
  obtain ⟨K,hK,h⟩ := safe.compact
  apply GBound.box_tri_of_ws
  intro i hi
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  apply GBound.box_ws_comp _ (by linarith only [hi']) hb hK
  · exact h.mono fun h _ hj t ht x => by simpa using h hj (tx t x) ht
  · exact fun _ _ => (hf.of_le (by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt
  · exact (hz.box_iso_tri (k := n+4) hp).box_tri_ws (by simp) (by omega)

private lemma damp_tri [RegAPI] [He.DampAPI]
    (hd : d.Good P) (hP : 0 < P) (hb : Ev (b.dim ≤ 2))
    {k : HC ℝ} (hk : k⁻¹ ≲g[Gauge.ofNorm.box b] 1)
    (hw : Ev (∃ x y : ℝ, b.At (k = x ∨ k = y)))
    (hu : u ≲g[(Iso (n+7) T).box b] 1) (hc : Ev (b.At (u.Class 1 T)))
    (hp : Ev (b.At (u.Per T))) (ht : Ev (Span T)) :
    d.op k u ≲g[(Tri (n+4) n T).box b] 1 := by
  simp only [d.op_eq]
  have a := hu.box_iso_tri (k := n+6) hp
  have e := a.box_tri_dt (j := n+5) hc ht
  apply GBound.box_tri_of_ws
  intro i hi
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  have est := hd.est hP (E := Ten ℝ) (d.real (I := SymIx))
  exact est.g_ws_two (by linarith only [hi']) hb hw hk
    (a.box_tri_ws (by push_cast; linarith only) (by omega))
    (e.box_tri_ws (by push_cast; linarith only) (by omega))

private lemma eval_tri [RegAPI] [Micro.MoserAPI] [Wiring.API] [ClipAPI] (γ : ℕ)
    {s : HC Scene} (mix : Wiring.Mix .base b (n+5) w s)
    (hb : Ev (b.dim ≤ 2)) (ht : Ev (Wiring.Time w.span T))
    (hu : u ≲g[(Iso (n+7) T).box b] 1) (hc : Ev (b.At (u.Class 2 T)))
    (hp : Ev (b.At (u.Per T))) :
    (clip γ).eval s u ≲g[(Tri (n+4) n T).box b] 1 := by
  have len := ht.mono fun h => h.len
  have touch := Wiring.touch_of_iso (hu.box_iso_of_le (by omega))
    (hc.mono fun h _ hi => (h hi).of_le (by decide)) len
  have cr : Wiring.CReady (clip γ) b T s {z | z 0 ∈ T} u :=
    .of_smooth (ClipAPI.C_cd γ) .full mix.envBase_safe touch.j1.safeValues
  refine smooth_tri (z := (clip γ).state s u) (ClipAPI.resid_cd γ) hb
    ((mix.env cr touch ht).box_iso_prod (hu.box_iso_j2 (k := n+5) hc len)) ?_
  exact filter_all _i => fun _ hi t ht x z => Prod.ext
    ((((¡(mix.shape)) hi).env _ _).per t x z)
    (((¡hp) hi).j2 ((¡hc) hi) ¡len t ht x z)

end

section

variable [RegAPI] [Micro.MoserAPI] [Wiring.API] [ClipAPI] [He.DampAPI]
variable {b : Hy Box} {u : HC Field}

private lemma beam_tri (γ : ℕ)
    (hd : d.Good P) (hP : 0 < P) (hb : Ev (b.dim = 2))
    {T : Set ℝ} (ht : Wiring.Time w.span T)
    {z : HC Setup} (he : Ev (b.At (Equipped (n+6) r z)))
    (he' : Ev (b.At (w.Keys z)))
    (hz : z.wires ≲g[(Setup.iso (n+6)).box b] 1)
    {k : HC ℝ} (hk : k⁻¹ ≲g[Gauge.ofNorm.box b] 1)
    (hw : Ev (∃ x y : ℝ, b.At (k = x ∨ k = y)))
    {x : HC Xi} (hx : x ≲g[slotsGauge.box b] 1)
    (hu : u ≲g[(Iso (n+7) T).box b] 1) (hc : Ev (b.At (u.Class 2 T)))
    (hp : Ev (b.At (u.Per T))) :
    beam γ d r z k x u ≲g[(Tri (n+4) n T).box b] 1 := by
  have mix : Wiring.Mix .base b (n+5) w (stage r z x) :=
    ⟨(Std.const 2).congr (hb.mono Eq.symm), he',
      he.mono fun h _ hi => ((h hi).1 x).of_le (by exact_mod_cast (show n+5+1 ≤ _ from le_rfl)),
      Budget.bound_base.mpr (.const _), Wiring.score_basic hz hx r⟩
  exact (Tri_evValid.box b).add
    (eval_tri γ mix (hb.mono le_of_eq) (.of_forall ht) hu hc hp)
    (damp_tri hd hP (hb.mono le_of_eq) hk hw hu
      (hc.mono fun h _ hi => (h hi).of_le (by decide)) hp (.of_forall ht.len))

lemma Equipped.box_beam (he : Equipped (n+6) r w) (γ : ℕ)
    (hd : d.Good P) (hP : 0 < P) (hb : Ev (b.dim = 2))
    {k : Hy ℝ} (hk : k⁻¹ ≲ 1)
    {x : HC Xi} (hx : x ≲g[slotsGauge.box b] 1)
    (hu : u ≲g[(Iso (n+7) univ).box b] 1) (hp : Ev (b.At (u.Per univ))) :
    beam γ d r w k x u ≲g[(Iso n univ).box b] 1 ∧
      Ev (b.At ((beam γ d r w k x u).Per univ)) := by
  have hk' : k⁻¹ ≲g[Gauge.ofNorm] 1 := by
    rw [gbound_ofNorm_iff, Budget.bound_base]
    exact hk.abs
  have hc : Ev (b.At (u.Class 2 univ)) := by
    filter_upwards [(hu.box_iso_of_le (show 2+1 ≤ _ by omega)).mem]
      with i h
    exact fun _ hi => Iso_class (Gauge.box_vertex h.choose_spec hi) isOpen_univ
  have h := beam_tri γ hd hP hb (w := w) .univ
    (z := w) (.of_forall fun _ => he) (.of_forall fun _ => .refl _)
    ((mem_bound he.2).const_box Wiring.iso_ev b)
    (hk'.const_box (.of_forall Gauge.ofNorm_valid) b)
    (.of_forall ⟨k,k,fun _ _ => .inl rfl⟩) hx hu hc hp
  refine ⟨(h.box_tri_of_le (by linarith only) le_rfl).box_tri_iso,
    h.mem.mono fun ⟨_,hx⟩ _ hi => Tri_per (Gauge.box_vertex hx hi)⟩

end

end Light

end Stab
end

section
namespace Ultra
open SmoothBranching SmoothBranching.Ultra

open SmoothBranching.Ultra.Cross Filter

/-! Transporting secant comparisons. -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {p : Gauge E} {a v : E} {x y : Hy E} {δ : Hy ℝ}

lemma Cross.line_shrink (hp : p.Valid) (hd : Step δ)
    (ha : p.mem a) (hv : p.mem v)
    (h : x - a ≺₀g[p] 1)
    (h' : δ⁻¹ • (y - x) - v ≺₀g[p] 1) :
    ∀ᶠ t : Hy ℝ in shrink .base, quad a x (a + δ • v) y ≲g[p.box (two t δ)] 1 := by
  let q : HC E := quad a x (a + δ • v) y
  have hp' : EvValid p := Ev.of_forall hp
  have hv' : Ev (δ⁻¹ • (c01 q - c00 q) = v) :=
    hd.ne.mono fun h => by
      change δ⁻¹ • (a + δ • v - a) = v
      rw [add_sub_cancel_left, inv_smul_smul₀ h]
  have := hp'.two_shrink (x := q) Step.one hd (Stab.Light.mem_bound ha) h
    ((Stab.Light.mem_bound hv).congr (hv'.mono Eq.symm))
    (h'.congr (hv'.mono fun h => by rw [twist,h]; rfl))
  simpa only [mul_one] using this

lemma Cross.flat_shrink {q : HC E} (hp : p.Valid) (hd : Step δ)
    (ha : p.mem a) (h : x - a ≺₀g[p] 1)
    (aa : Ev (a = c00 q)) (xa : Ev (x = c10 q))
    (ab : Ev (a = c01 q)) (xb : Ev (x = c11 q)) :
    ∀ᶠ t : Hy ℝ in shrink .base, q ≲g[p.box (two t δ)] 1 := by
  have hp' : EvValid p := Ev.of_forall hp
  filter_upwards [line_shrink (y := x) hp hd ha hp.zero_mem h
    (hp'.zero.congr (.of_forall (by intro; simp)))] with t ht
  exact ht.of_quad aa xa (by simpa only [smul_zero, add_zero]) xb

/-- Straight path as a diagonal square, for Taylor estimates. -/
lemma EvValid.double_line {p : Hy (Gauge E)} (hp : EvValid p) (hd : Step δ)
    (hx : x ≲g[p] 1) (hy : y ≲g[p] 1) :
    x + quad 0 δ δ (δ+δ) • y ≲g[p.box (two δ δ)] 1 :=
  (hp.double_step hd hx hy).of_quad
    (.of_forall (by intro; change x = x + (0:ℝ) • y; simp))
    (.of_forall rfl) (.of_forall rfl) (.of_forall rfl)

end Ultra
end

section
namespace Stab.Light
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching

open Filter Branching.Ultra SmoothBranching.Ultra SmoothBranching.Ultra.Cross Branching.Ultra.Cross Set Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground
open scoped SmoothBranching.FastInstances

local notation "Field" => Ground (Ten ℝ)
local notation "Xi" => Slots ℝ

/-! ## Secant estimate -/

private lemma slab {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ∃ a b : ℝ, a < b ∧ t ∈ Icc a b ∧ Wiring.Time s (Icc a b) := by
  let i := ⌊t/s⌋
  have ht : i*s ≤ t := (le_div_iff₀ hs).mp (Int.floor_le _)
  have hb := lt_add_one t
  exact ⟨_,_,ht.trans_lt hb, ⟨ht,hb.le⟩, .Icc (ht.trans_lt hb), .Icc hs i _⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound.light_iso_eval
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : HC (Ground E)} {b : Hy Box} {T : Hy (Set ℝ)} {t : Hy ℝ} {n : ℕ}
    {R : Hy ℝ → Hy ℝ → Prop} {r : Hy ℝ}
    (hu : GBound R ((Iso n T).box b) u r) (ht : Ev (t ∈ T)) (x : Hy (V 3)) :
    GBound R (Gauge.ofNorm.box b) (u t x) r :=
  hu.map (ht.mono fun h _ h' => Gauge.box_map h'
    ({toFun := fun z => z t x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl} : Ground E →ₗ[ℝ] E)
    (fun _ hz => Iso_eval hz h x))

lemma per_line {u v : Field} (hu : u.Per univ) (hv : v.Per univ) (a : ℝ) :
    (u + a • v).Per univ :=
  fun t ht x l => congrArg₂ (fun x y : Ten ℝ => x + a • y) (hu t ht x l) (hv t ht x l)

private lemma class_near {u : Field} {v : Hy Field} (hu : u.Class 2 univ)
    (hv : v - u ≺₀g[Iso 7 univ] 1) : Ev (v.Class 2 univ) :=
  hv.mem.mono fun ⟨_,h⟩ => by
    simpa only [sub_add_cancel] using
      (Iso_class (Iso_of_le h (show 2+1 ≤ _ by decide)) isOpen_univ).add hu

variable {P r : ℝ} {w : Setup} {d : He.Damp}

section

variable [RegAPI] [Micro.MoserAPI] [Wiring.API] [ClipAPI] [He.DampAPI]

lemma Equipped.secant (he : Equipped 6 r w) (γ : ℕ)
    (hd : d.Good P) (hP : 0 < P)
    {k : ℝ} {x η : Xi} {u v : Field}
    (hx : slotsGauge.mem x) (hη : slotsGauge.mem η)
    (hu : (Iso 7 univ).mem u) (hv : (Iso 7 univ).mem v)
    (pu : u.Per univ) (pv : v.Per univ)
    {W : Hy Setup} {K δ : Hy ℝ} {x₁ x₂ : Hy Xi} {u₁ u₂ : Hy Field}
    (hδ : Step δ) (ht : δ ≺₀ 1)
    (ew : Ev (Equipped 6 r W))
    (hw : Setup.Approx 6 w W)
    (hk : K⁻¹ - k⁻¹ ≺₀ 1)
    (hx₁ : x₁ - x ≺₀g[slotsGauge] 1)
    (sx : δ⁻¹ • (x₂ - x₁) - η ≺₀g[slotsGauge] 1)
    (hp : Ev (u₁.Per univ ∧ u₂.Per univ))
    (h₁ : u₁ - u ≺₀g[Iso 7 univ] 1) (h₂ : u₂ - u ≺₀g[Iso 7 univ] 1)
    (su : ∀ a b : ℝ, a < b → δ⁻¹ • (u₂ - u₁) - v ≺₀g[Iso 7 (Icc a b)] 1)
    (t : ℝ) (y : V 3) :
    ‖δ⁻¹ • (beam γ d r W K x₂ u₂ t y - beam γ d r W K x₁ u₁ t y) -
      ray γ d r w k x u η v t y‖ ≺₀ 1 := by
  let ww : HC Setup := quad w W w W
  let kk : HC ℝ := quad k K k K
  let xx : HC Xi := quad x x₁ (x + δ • η) x₂
  let uu : HC Field := quad u u₁ (u + δ • v) u₂
  have cu := Iso_class (Iso_of_le hu.choose_spec (show 2+1 ≤ _ by decide)) isOpen_univ
  have cv := Iso_class (Iso_of_le hv.choose_spec (show 2+1 ≤ _ by decide)) isOpen_univ
  refine Cross.secant (y := beam γ d r ww kk xx uu t y)
    (beam_path γ d k ((he.1 x).of_le (by decide)) cu cv η t y)
    hδ ht (.of_forall (by intro; simp only [zero_smul, add_zero]; rfl)) (.of_forall rfl) ?_
  obtain ⟨a,b,hab,ht',time⟩ := slab (he.1 x).span_pos t
  let sub := subset_univ (Icc a b)
  have us := line_shrink Iso_valid hδ
    ⟨_,Iso_mono hu.choose_spec sub⟩ ⟨_,Iso_mono hv.choose_spec sub⟩
    (h₁.iso_mono (.of_forall (fun _ => trivial))) (su _ _ hab)
  have xs := line_shrink slotsGauge_valid hδ hx hη hx₁ sx
  have ws := flat_shrink (q := ww.wires) Setup.iso_valid hδ he.2 hw.wires
    (.of_forall rfl) (.of_forall rfl) (.of_forall rfl) (.of_forall rfl)
  have hk' : K⁻¹ - k⁻¹ ≺₀g[Gauge.ofNorm] 1 := by
    rw [gbound_ofNorm_iff, Budget.little_base]
    exact fun _ h => (hk h).mono fun hx => by rwa [abs_norm]
  have ks := flat_shrink (q := kk⁻¹) Gauge.ofNorm_valid hδ ⟨_,le_rfl⟩ hk'
    (.of_forall rfl) (.of_forall rfl) (.of_forall rfl) (.of_forall rfl)
  filter_upwards [us,xs,ws,ks] with step us xs ws ks
  let B : Hy Box := two step δ
  have hc : Ev (B.At (uu.Class 2 (Icc a b))) :=
    filter_all _i => Cross.all (cu.mono sub) ((¡(class_near cu h₁)).mono sub)
      ((cu.add (cv.smul δ)).mono sub) ((¡(class_near cu h₂)).mono sub)
  have hp' : Ev (B.At (uu.Per univ)) :=
    hp.mono fun ⟨p,q⟩ => Cross.all pu p (per_line pu pv δ) q
  have hb := beam_tri (n := 0) γ hd hP (b := B) (.of_forall rfl) time
    (z := ww) (ev_all (.of_forall he) ew (.of_forall he) ew)
    (ev_all (.of_forall (.refl _)) hw.keys (.of_forall (.refl _)) hw.keys) ws ks
    (.of_forall ⟨k,K,Cross.all (.inl rfl) (.inr rfl) (.inl rfl) (.inr rfl)⟩)
    xs us hc (hp'.mono fun h _ hi _ _ => h hi _ trivial)
  exact (hb.box_tri_of_le (by norm_num) le_rfl).box_tri_iso.light_iso_eval
    (.of_forall ht') y

lemma Equipped.taylor (he : Equipped 6 r w) (γ : ℕ) (hd : d.Good P) (hP : 0 < P)
    {k : Hy ℝ} (hk : k⁻¹ ≲ 1)
    {x η : Hy Xi} {u v : Hy Field}
    (hx : x ≲g[slotsGauge] 1) (hη : η ≲g[slotsGauge] 1)
    (hu : u ≲g[Iso 7 univ] 1) (hv : v ≲g[Iso 7 univ] 1)
    (hp : Ev (u.Per univ ∧ v.Per univ))
    {δ : Hy ℝ} (hδ : Step δ) (t : Hy ℝ) (y : Hy (V 3)) :
    ‖beam γ d r w k (x + δ • η) (u + δ • v) t y - beam γ d r w k x u t y -
      δ • ray γ d r w k x u η v t y‖ ≲ δ^2 := by
  have path : Ev (HasDerivAt (fun a : ℝ => beam γ d r w k (x + a • η) (u + a • v) t y)
      (ray γ d r w k x u η v t y) 0) :=
    filter_all _i => beam_path γ d k ((he.1 x).of_le (by decide))
      (Iso_class (Iso_of_le (¡(hu.mem)).choose_spec (by decide)) isOpen_univ)
      (Iso_class (Iso_of_le (¡(hv.mem)).choose_spec (by decide)) isOpen_univ)
      η t y
  refine (Budget.bound_base.mp (taylor_box (r := 1) path hδ ?_)).congr
    (.of_forall (by intro; simp only [zero_smul, add_zero])) (.of_forall (mul_one _))
  intro s hs
  have hs' : Step s := filter_all _i => ⟨(¡hs).1, (¡hs).2.trans (¡hδ).2⟩
  exact (Equipped.box_beam (n := 0) he γ hd hP (b := two s s) (.of_forall rfl) hk
    (Wiring.slots_ev.double_line hs' hx hη) (Iso_evValid.double_line hs' hu hv)
    (hp.mono fun p _ _ => per_line p.1 p.2 _)).1.light_iso_eval (.of_forall trivial) y

end

/-! ## Clip comparisons -/

def Fed (K : Set (V 3)) (w : Setup) : Prop := ∀ z ∈ w.sensors, sp z ∈ K

lemma fed_i {n} (h : w.RightI n P) : Fed ki w :=
  fun _ hz => le_trans (show _ ≤ (0.120 : ℝ) from
    (show _ < _ from h.supp (.inl hz)).le) (by norm_num)

lemma fed_e {n} (h : w.RightE n P) {c : ℝ} (hc : 0.184 ≤ c) : Fed (ke c) w :=
  fun _ hz =>
    let h := h.supp (.inl hz)
    ⟨le_trans (by norm_num) h.1.le, h.2.le.trans hc⟩

section

variable [ClipAPI] {K : Set (V 3)} {γ : ℕ} {u : Field}

lemma ready_near {v : Hy Field}
    (hc : IsCompact K) (hu : Continuous u.uncurry)
    (hp : Function.Periodic u P) (hP : 0 < P)
    (h : Ready γ K u) {n : Hy ℕ}
    (hv : v - u ≺₀g[Iso n univ] 1) : Ev (Ready γ K v) := by
  obtain ⟨ε,hε,hr⟩ := ClipAPI.ready_open hc hu hP hp h
  obtain ⟨r,hv,h⟩ := hv
  filter_upwards [hv, Budget.little_base.mp h (half_pos hε)] with i hv h
  rw [abs_one, mul_one] at h
  exact hr v (fun t x _ =>
    (Iso_eval hv (mem_univ t) x).trans_lt
      (((le_abs_self r).trans h).trans_lt (half_lt_self hε)))

variable {k : ℝ} {x : Xi} {t : ℝ} {y : V 3}

lemma Fed.beam (f : Fed K w) (h : Ready γ K u) (hy : y ∈ K) :
    beam γ d r w k x u t y = (stage r w x).F u t y + d.op k u t y :=
  congrArg (· + d.op k u t y)
    ((ClipAPI.match_ready (s := stage r w x) h f).eval (h t y hy))

lemma Fed.ray (f : Fed K w) (h : Ready γ K u) (hy : y ∈ K) {η : Xi} {v : Field} :
    ray γ d r w k x u η v t y =
      (stage r w x).dFξ u v η t y + d.op k v t y :=
  congrArg (· + d.op k v t y)
    ((ClipAPI.match_ready (s := stage r w x) h f).deval (h t y hy))

end

/-! ## Quotient API -/

lemma makeQuotientAPI [RegAPI] [Micro.MoserAPI] [Wiring.API] [ClipAPI] [He.DampAPI]
    [Cusp.Engine] : QuotientAPI where
  secant_F {θ τ σ σ' v δ} live studio shrink settings damp freq same per hp hd pv hv
      near near' sec t {y} hy := by
    have prof : Profile 7 τ.u :=
      ⟨contDiff_iff_contDiffAt.mpr fun _ =>
        (live.smooth.of_le (show 7 ≤ θ.S/100000/10 by upar at live.valid.tower)).at trivial,
        fun _ => live.per _ trivial⟩
    have hc : IsCompact ki := isCompact_rad_le _
    obtain ⟨γ,hγ⟩ := (ClipAPI.eventually_ready hc prof.cd.continuous live.pos live.period
      live.studio.good).exists
    have h₁ := ready_near hc prof.cd.continuous live.period live.pos hγ near
    have h₂ := ready_near hc prof.cd.continuous live.period live.pos hγ near'
    have he : Equipped 6 (-1) τ.setup := equipped_i (live.studio.setup.of_le (by decide))
    have h := he.secant γ live.studio.damp live.pos
      slotsGauge_valid.zero_mem slotsGauge_valid.zero_mem (prof.iso live.period live.pos)
      ⟨_,Iso_of_le hv.choose_spec (by decide)⟩ live.per pv
      (.of_tiny hp (hd.strict (.of_forall one_ne_zero))) hd
      (studio.mono fun hs => equipped_i (hs.setup.of_le (by decide)))
      (settings.of_le (by decide)) freq (x₁ := 0) (x₂ := 0)
      (by simp only [sub_zero]; exact Wiring.slots_ev.zero)
      (by simp only [sub_zero, smul_zero]; exact Wiring.slots_ev.zero)
      per (near.iso_of_le (by decide)) (near'.iso_of_le (by decide))
      (fun a b h => (sec a b h).iso_of_le (by decide)) t y
    intro C hC
    filter_upwards [h hC, h₁,h₂,studio,shrink,damp,same] with i h h₁ h₂ st shr dm eq
    rw [(fed_i live.studio.setup).ray hγ hy,
      (fed_i st.setup).beam h₁ hy,(fed_i st.setup).beam h₂ hy] at h
    rw [Take.F, Take.F, eq.1, eq.2.1, eq.2.2, shr, dm, Take.dF, live.shrink]
    exact h

end Stab.Light
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Light.makeQuotientAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
