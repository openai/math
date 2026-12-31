module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Mechanics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Time
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# The Euler identity

First variation of the Hamiltonian action gives the Einstein density,
modulo a spatial divergence and the canonical time boundary term. This is
pointwise; in particular our method doesn't require a cutoff or any
positivity property of the spatial metric.

Our verification uses the Palatini trick. The ΓΓ expression can be obtained
from a first-order Lagrangian with independent Γ; Γ variation vanishes
algebraically at the canonical choice. In densitized variables the rest of
the variation is immediate. The other term from the spacetime splitting is
a null Lagrangian.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Calculator TensorRing.Gen
open Filter Topology
open Cal (SmoothNear)
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {E F : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def axis (i : I4) : X4 := Pi.single i 1

def jet (f : X4 → E) (x : X4) : Jet E :=
  (f x, fun i => fderiv ℝ f x (axis i))

/-- Variation in a pure derivative slot. -/
def kick (i : I4) (v : E) : Jet E :=
  (0, fun j => (if i = j then (1:ℝ) else 0) • v)

@[bill_rule]
theorem track_kick (i) (x v : E) : Track (kick i) x v (kick i x) (kick i v) := by
  unfold kick
  bill_track
  simp only [zero_smul, zero_add]

variable {x : X4} {f v : X4 → E}

@[bill_rule]
theorem smooth_jet (h : SmoothNear f x) : SmoothNear (jet f) x := by
  unfold jet; bill_track

theorem jet_comp {g : E → F} (hg : SmoothNear g (f x)) (hf : SmoothNear f x) :
    jet (fun y => g (f y)) x = prolong g (jet f x) :=
  Prod.ext rfl (funext fun _ => ((hf.track _).thenApply (hg.track _)).slope)

theorem prolong_kick {g : E → F} {j} (hg : SmoothNear g j.1) (i) (u : E) :
    fderiv ℝ (prolong g) j (kick i u) = kick i (fderiv ℝ g j.1 u) := by
  change step (prolong g) _ _ = _
  unfold prolong kick
  bill_diff
  simp only [map_zero, zero_apply, zero_add, map_smul]

theorem prolong_jet {g : E → F} (hg : SmoothNear g (f x))
    (hf : SmoothNear f x) (hv : SmoothNear v x) :
    fderiv ℝ (prolong g) (jet f x) (jet v x) =
    jet (fun y => fderiv ℝ g (f y) (v y)) x := by
  change step (prolong g) _ _ =
    (_, fun i => step (fun y => fderiv ℝ g (f y) (v y)) x (axis i))
  unfold prolong jet
  bill_diff
  simp only [hess_symm hg (v x)]

/-- Bookkeeping for a local Euler expression. The first-order operator
`A` here is linear in its test jet; the definition doesn't need this. -/
structure EL (A : X4 → Jet E → ℝ) (w : X4 → E) (x : X4) (c : ℝ) : Prop where
  smooth (i) : SmoothNear (fun y => A y (kick i (w y))) x
  equation : A x (jet w x) = c + ∑ i, step (fun y => A y (kick i (w y))) x (axis i)

variable {A B : X4 → Jet E → ℝ} {c d : ℝ}

theorem el_iff (p : I4 → X4 → ℝ)
    (h : ∀ i, (fun y => A y (kick i (v y))) =ᶠ[𝓝 x] p i) :
    EL A v x c ↔ (∀ i, SmoothNear (p i) x) ∧
      A x (jet v x) = c + ∑ i, step (p i) x (axis i) := by
  have e (i) := step_congr (v := axis i) (h i)
  constructor
  · intro k
    exact ⟨fun i => (k.smooth i).congr (h i), by simpa only [e] using k.equation⟩
  · rintro ⟨s,q⟩
    exact ⟨fun i => (s i).congr (h i).symm, by simp only [e]; exact q⟩

theorem EL.add (a : EL A v x c) (b : EL B v x d) :
    EL (fun y j => A y j + B y j) v x (c+d) := by
  have sa := a.smooth
  have sb := b.smooth
  constructor
  · intro; bill_track
  rw [a.equation, b.equation]
  bill_diff
  tensor_ring

theorem EL.pull {Q : X4 → Jet F → ℝ} {g : E → F} (hg : SmoothNear g (f x))
    (hf : SmoothNear f x) (hv : SmoothNear v x)
    (h : EL Q (fun y => fderiv ℝ g (f y) (v y)) x c) :
    EL (fun y j => Q y (fderiv ℝ (prolong g) (jet f y) j)) v x c := by
  rw [el_iff (fun i y => Q y (kick i (fderiv ℝ g (f y) (v y))))]
  · rw [prolong_jet hg hf hv]
    exact ⟨h.smooth,h.equation⟩
  · intro i
    filter_upwards [hf.continuousAt.eventually hg.eventually] with y hy
    rw [prolong_kick (j := jet f y) hy]
    rfl

theorem el_zero_order
    (h : ∀ i, (fun y => A y (kick i (v y))) =ᶠ[𝓝 x] (fun _ => 0)) :
    EL A v x (A x (jet v x)) := by
  rw [el_iff _ h]
  constructor
  · intro; bill_track
  bill_diff
  simp

@[bill_rule]
theorem track_minor {f g : E → I4 → X4} {x v a b da db}
    (hf : Track f x v a da) (hg : Track g x v b db) :
    Track (fun t => minor (f t) (g t)) x v (minor a b)
      (minor da b + minor db a) := by
  unfold minor
  bill_track
  tensor_ring

private theorem el_minor {b u : X4 → X4} (hb : SmoothNear b x) (hu : SmoothNear u x) :
    EL (fun y v => minor v.2 (jet b y).2) u x 0 := by
  constructor
  · intro; bill_track
  unfold minor kick jet
  bill_diff
  bill_entries
  tensor_ring! [fun v w i => congrFun (hess_symm hb v w) i]

theorem EL.congr (h : EL A v x c) (e : ∀ᶠ y in 𝓝 x, ∀ j, B y j = A y j) :
    EL B v x c := by
  rw [el_iff _ (fun i => show (fun y => B y (kick i (v y))) =ᶠ[𝓝 x]
    (fun y => A y (kick i (v y))) from e.mono fun _ k => k _)]
  exact ⟨h.smooth,(e.self_of_nhds _).trans h.equation⟩

theorem el_jac {f u : X4 → State} (hf : SmoothNear f x) (h : Proper (f x))
    (hu : SmoothNear u x) :
    EL (fun y v => step jac (jet f y) v) u x 0 := by
  have X := smooth_nullX (f x)
  have Y := smooth_nullY h
  have a := EL.pull Y hf hu (el_minor (X.comp hf) (by bill_track))
  have b := EL.pull X hf hu (el_minor (Y.comp hf) (by bill_track))
  have e := a.add b
  rw [add_zero] at e
  apply e.congr
  filter_upwards [hf.eventually, hf.continuousAt.eventually h.near] with y sy hy j
  unfold jac
  bill_diff
  · rw [jet_comp (smooth_nullX _) sy, jet_comp (smooth_nullY hy) sy]
  · exact hy

@[bill_rule]
theorem smooth_jac {j : ADM} (h : Proper j.1) : SmoothNear jac j := by
  unfold jac
  bill_track; exact h

/-! ## Palatini trick -/

structure MetricJet (j : Jet M4) : Prop where
  sym : j.1.IsSymm
  diff (i) : (j.2 i).IsSymm
  ne : j.1.det ≠ 0

def dens (g : M4) : M4 := vol g • g⁻¹

theorem dens_d {g : M4} (h : g.det ≠ 0) (v : M4) :
    fderiv ℝ dens g v =
      (vol g * (g⁻¹ * v).trace / 2) • g⁻¹ + vol g • (-(g⁻¹ * v * g⁻¹)) := by
  change step dens g v = _
  unfold dens
  bill_diff <;> first | rfl | exact h

@[bill_rule]
theorem smooth_dens {g : M4} (h : g.det ≠ 0) : SmoothNear dens g := by
  unfold dens; bill_track <;> exact h

def surfaceTerm (Γ : Conn I4) (q : Jet M4) : ℝ :=
  ∑ i, surface (q.2 i) Γ i

def pal (Γ : Conn I4) (q : Jet M4) : ℝ :=
  quad q.1 Γ Γ + surfaceTerm Γ q

def gravity (Λ : ℝ) (j : Jet M4) : ℝ :=
  pal (connection j) (prolong dens j) + 2 * Λ * vol j.1

private theorem stationary {j} (h : MetricJet j) (T : Conn I4) :
    quad (dens j.1) T (connection j) + quad (dens j.1) (connection j) T +
      surfaceTerm T (prolong dens j) = 0 := by
  simp only [surfaceTerm, prolong, dens_d h.ne]
  bill_entries [surface, quad, connection, EE.christ, half, dens]
  tensor_ring! [h.sym.inv.apply, fun i => (h.diff i).apply]

theorem gravity_value (Λ : ℝ) {j} (h : MetricJet j) :
    gravity Λ j = vol j.1 * (2*Λ - spacetime j) := by
  have e := stationary h (connection j)
  rw [gravity, pal, eq_neg_of_add_eq_zero_right e]
  bill_entries [prolong, quad, dens, spacetime]
  tensor_ring!

@[bill_rule]
theorem track_surfaceTerm {f : E → Conn I4} {g : E → Jet M4} {x v Γ A q m}
    (hf : Track f x v Γ A) (hg : Track g x v q m) :
    Track (fun y => surfaceTerm (f y) (g y)) x v (surfaceTerm Γ q)
      (surfaceTerm Γ m + surfaceTerm A q) := by
  unfold surfaceTerm
  bill_track
  simp only [Pi.add_apply, Finset.sum_add_distrib]

@[bill_rule]
theorem smooth_connection {j : Jet M4} (h : j.1.det ≠ 0) : SmoothNear connection j := by
  unfold connection; bill_track; exact h

@[bill_rule]
theorem smooth_gravity (Λ : ℝ) {j : Jet M4} (h : j.1.det ≠ 0) :
    SmoothNear (gravity Λ) j := by
  unfold gravity pal; bill_track <;> exact h

private theorem gravity_d (Λ : ℝ) {j} (h : MetricJet j) (v) :
    step (gravity Λ) j v =
      pal (connection j) (fderiv ℝ (prolong dens) j v) +
        2 * Λ * fderiv ℝ vol j.1 v.1 := by
  unfold gravity pal
  rw [(track_vol h.ne _).slope]
  bill_diff
  · rw [eq_neg_of_add_eq_zero_right (stationary h (fderiv ℝ connection j v))]
    rw [show (prolong dens j).1 = dens j.1 from rfl]
    tensor_ring!
  all_goals exact h.ne

structure RegularG (g : X4 → M4) (x : X4) : Prop where
  smooth : SmoothNear g x
  sym : ∀ᶠ y in 𝓝 x, (g y).IsSymm
  ne : (g x).det ≠ 0

variable {g : X4 → M4}

theorem RegularG.near (h : RegularG g x) : ∀ᶠ y in 𝓝 x, RegularG g y := by
  filter_upwards [h.smooth.eventually, eventually_eventually_nhds.mpr h.sym,
    h.smooth.continuousAt.eventually (det_ne_near h.ne)] with y a b c
  exact ⟨a,b,c⟩

theorem RegularG.jet (h : RegularG g x) : MetricJet (jet g x) :=
  ⟨h.sym.self_of_nhds, fun _ => step_symm h.smooth h.sym _, h.ne⟩

theorem dm_eq (h : SmoothNear g x) (i) :
    EE.Spot.dm g x i = fderiv ℝ g x (axis i) := by
  ext
  exact ((Cal.niceM_real.mpr h).fderiv_D ..).symm

private theorem track_dm (h : SmoothNear g x) (i) :
    Track (fun y => (jet g y).2) x (axis i)
      (EE.Spot.dm g x) (EE.Spot.ddm g x i) := by
  apply Track.pi
  intro k
  change Track (fun y => fderiv ℝ g y (axis k)) _ _ _ _
  rw [dm_eq h]
  have s : SmoothNear (fun y => fderiv ℝ g y (axis k)) x := by bill_track
  have e : (fun y => EE.Spot.dm g y k) =ᶠ[𝓝 x] (fun y => fderiv ℝ g y (axis k)) :=
    h.eventually.mono fun _ sy => dm_eq sy k
  rw [EE.Spot.ddm, dm_eq (s.congr e.symm), e.fderiv_eq]
  exact s.track _

private theorem track_connection (h : RegularG g x) (i) :
    Track (fun y => connection (jet g y)) x (axis i)
      (EE.Spot.christ g x) (EE.Spot.dChrist g x i) := by
  have u : Track g x (axis i) (g x) (EE.Spot.dm g x i) := by
    rw [dm_eq h.smooth]; exact h.smooth.track _
  exact track_christ (u.thenApply (track_inv h.ne _)) (track_dm h.smooth i)

private theorem pal_kick (Γ : Conn I4) (i) (q) :
    pal Γ (kick i q) = surface q Γ i := by
  bill_entries [pal, quad, surfaceTerm, surface, kick]
  tensor_ring!

private theorem el_pal (hg : RegularG g x) {q : X4 → M4} (hq : SmoothNear q x) :
    EL (fun y => pal (connection (jet g y))) q x
      (-EE.pair (q x) (EE.Spot.ricci g x)) := by
  have s := hg.smooth
  rw [el_iff (fun i y => surface (q y) (connection (jet g y)) i)
    (fun i => Eventually.of_forall fun _ => pal_kick _ _ _)]
  constructor
  · intro; bill_track; exact hg.ne
  have t := track_connection hg
  bill_diff [t]
  rw [(t 0).val]
  bill_entries [pal, quad, surfaceTerm, surface, jet, EE.pair, EE.Spot.christ, EE.Spot.dChrist,
    EE.Spot.ricci, EE.ricci, EE.contract, EE.riemannUp, EE.curl, EE.wedge]
  tensor_ring!

/-- Euler tensor density. EE includes a factor of two. -/
def ein (Λ : ℝ) (g : X4 → M4) (x : X4) : M4 :=
  (2 : ℝ)⁻¹ • EE.Spot.density Λ (EE.Spot.vol g) g x

private theorem ein_pair (Λ : ℝ) (h : RegularG g x) (v : M4) :
    EE.pair (ein Λ g x) v =
      -EE.pair (fderiv ℝ dens (g x) v) (EE.Spot.ricci g x) +
      2 * Λ * fderiv ℝ vol (g x) v := by
  rw [dens_d h.ne, (track_vol h.ne _).slope]
  rw [ein, EE.Spot.density, show EE.Spot.vol g x = vol (g x) from rfl]
  bill_entries [EE.density, EE.raise, EE.einstein, EE.scalar, EE.pair, half, EE.Spot.ricci]
  tensor_ring! [h.sym.self_of_nhds.inv.apply, mul_inv h.ne, inv_mul h.ne]

theorem el_gravity (Λ : ℝ) (h : RegularG g x) {k : X4 → M4} (hk : SmoothNear k x) :
    EL (fun y v => step (gravity Λ) (jet g y) v) k x
      (EE.pair (ein Λ g x) (k x)) := by
  have s := h.smooth
  have a := EL.pull (smooth_dens h.ne) s hk (el_pal h (by bill_track; exact h.ne))
  have b : EL (fun y j => 2 * Λ * fderiv ℝ vol (g y) j.1) k x
      (2 * Λ * fderiv ℝ vol (g x) (k x)) :=
    el_zero_order (fun _ => Eventually.of_forall fun _ => by simp [kick])
  rw [ein_pair Λ h]
  exact (a.add b).congr (h.near.mono fun _ hy => gravity_d Λ hy.jet)

/-! ## Return to the Hamiltonian -/

private def rhs (Λ : ℝ) (j v : ADM) : ℝ :=
  fderiv ℝ (gravity Λ) (prolong metric j) (fderiv ℝ (prolong metric) j v) +
    fderiv ℝ jac j v

theorem Sound.gjet {j} (h : Sound j) : MetricJet (prolong metric j) :=
  ⟨metric_symm h.sym, fun i => metric_symm_d h.sym (h.diff i), h.metric_ne⟩

private theorem variation (Λ : ℝ) {j v} (h : Sound j) (k : Sym v) (q : M3) :
    rhs Λ j v =
      fderiv ℝ (ham Λ) (canon j) (setup v q) -
        (EE.pair q (j.2 0).1 + EE.pair (momentum j) (v.2 0).1) := by
  have e := step_congr (v := (1 : ℝ))
    (f := fun t => gravity Λ (prolong metric (path j v t)) +
      jac (path j v t) + error (path j v t) (path (momentum j) q t))
    (g := fun t => ham Λ (setup (path j v t) (path (momentum j) q t)) -
      EE.pair (path (momentum j) q t) ((path j v t).2 0).1)
    ((h.along k).mono fun _ ht => by dsimp only; rw [split Λ ht, gravity_value Λ ht.gjet]; rfl)
  refine Eq.trans ?_ (e.trans ?_)
  all_goals bill_diff
  · rw [add_zero]; rfl
  · exact h.metric_ne
  · exact h.toProper
  · exact h.toProper
  · rfl
  · exact h.ne

structure RegularB (b : X4 → State) (x : X4) : Prop where
  smooth : SmoothNear b x
  good : ∀ᶠ y in 𝓝 x, Good (b y)

structure Probe (v : X4 → State) (x : X4) : Prop where
  smooth : SmoothNear v x
  sym : ∀ᶠ y in 𝓝 x, (v y).1.IsSymm

variable {b u : X4 → State}

theorem RegularB.probe (h : RegularB b x) : Probe b x :=
  ⟨h.smooth,h.good.mono fun _ hy => hy.sym⟩

theorem RegularB.near (h : RegularB b x) : ∀ᶠ y in 𝓝 x, RegularB b y :=
  (h.smooth.eventually.and (eventually_eventually_nhds.mpr h.good)).mono fun _ k => ⟨k.1,k.2⟩

theorem Probe.jet (h : Probe u x) : Sym (jet u x) := by
  refine ⟨h.sym.self_of_nhds, fun i => ?_⟩
  have t := (h.smooth.track (axis i)).fst
  exact t.slope ▸ step_symm t.smooth h.sym (axis i)

theorem RegularB.jet (h : RegularB b x) : Sound (jet b x) :=
  ⟨h.good.self_of_nhds, h.probe.jet.diff⟩

theorem RegularB.metric (h : RegularB b x) : RegularG (fun y => metric (b y)) x :=
  ⟨(smooth_metric _).comp h.smooth,
    h.good.mono fun _ hy => metric_symm hy.sym, h.jet.metric_ne⟩

def omega (u v : Net) : ℝ :=
  EE.pair (mom u) (seat v).1 - EE.pair (mom v) (seat u).1

def delta (i : I3) (v : State) : Net :=
  setup (kick i.succ v) 0

def canonB (b : X4 → State) (x : X4) := canon (jet b x)

def tick (f : X4 → E) (x : X4) := fderiv ℝ f x (axis 0)

private theorem el_rhs (Λ : ℝ) (hb : RegularB b x) (hu : Probe u x) :
    EL (fun y => rhs Λ (jet b y)) u x
      (EE.pair (ein Λ (fun y => metric (b y)) x) (fderiv ℝ metric (b x) (u x))) := by
  have sb := hb.smooth
  have su := hu.smooth
  have h := EL.pull (smooth_metric _) sb su (el_gravity Λ hb.metric (by bill_track))
  have k := h.add (el_jac sb hb.jet.toProper su)
  rw [add_zero] at k
  exact k.congr (sb.eventually.mono fun y sy j => by rw [jet_comp (smooth_metric _) sy]; rfl)

theorem sym_kick {v : State} (h : v.1.IsSymm) (i) : Sym (kick i v) :=
  ⟨Matrix.isSymm_zero, fun _ => h.smul _⟩

private theorem rhs_time (Λ : ℝ) {j} (h : Sound j) {v : State} (k : v.1.IsSymm) :
    rhs Λ j (kick 0 v) = -EE.pair (momentum j) v.1 := by
  rw [variation Λ h (sym_kick k 0) 0]
  have e : setup (kick 0 v) 0 = 0 := by
    simp [kick, setup, Ne.symm (Fin.succ_ne_zero _)]
    exact ⟨rfl,rfl⟩
  rw [e]; simp [EE.pair, kick]

private theorem rhs_space (Λ : ℝ) {j} (h : Sound j) {v : State} (k : v.1.IsSymm) (i : I3) :
    rhs Λ j (kick i.succ v) = fderiv ℝ (ham Λ) (canon j) (delta i v) := by
  rw [variation Λ h (sym_kick k _) 0, delta]
  simp [EE.pair, kick]

theorem smooth_canonB (h : RegularB b x) : SmoothNear (canonB b) x :=
  (smooth_canon h.jet.toProper).comp (smooth_jet h.smooth)

theorem seat_tick (h : RegularB b x) : seat (tick (canonB b) x) = (jet b x).2 0 :=
  (((smooth_canonB h).track _).thenApply (track_seat ..)).slope.symm

/-- First Euler identity. -/
theorem euler (Λ : ℝ) (hb : RegularB b x) (hu : Probe u x) (q : M3) :
    omega (tick (canonB b) x) (setup (jet u x) q) +
      fderiv ℝ (ham Λ) (canonB b x) (setup (jet u x) q) =
    EE.pair (ein Λ (fun y => metric (b y)) x) (fderiv ℝ metric (b x) (u x)) +
      ∑ i : I3, fderiv ℝ (fun y => fderiv ℝ (ham Λ) (canonB b y) (delta i (u y))) x (axis i.succ) := by
  have T : (fun y => rhs Λ (jet b y) (kick 0 (u y))) =ᶠ[𝓝 x]
      (fun y => -EE.pair (mom (canonB b y)) (u y).1) :=
    (hb.near.and hu.sym).mono fun _ h => rhs_time Λ h.1.jet h.2
  have S (i : I3) : (fun y => rhs Λ (jet b y) (kick i.succ (u y))) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (ham Λ) (canonB b y) (delta i (u y))) :=
    (hb.near.and hu.sym).mono fun _ h => rhs_space Λ h.1.jet h.2 _
  have t : step (fun y => rhs Λ (jet b y) (kick 0 (u y))) x (axis 0) =
      -(EE.pair (mom (tick (canonB b) x)) (u x).1 +
        EE.pair (mom (canonB b x)) ((jet u x).2 0).1) := by
    rw [step_congr T]
    have s := smooth_canonB hb
    have u' := hu.smooth
    bill_diff
    rfl
  have h := (el_rhs Λ hb hu).equation
  rw [sum4, t, variation Λ hb.jet hu.jet q] at h
  simp only [step_congr (S _)] at h
  have alg (p a b r c d : ℝ) (h : p - (a+b) = r + (-(c+b) + d)) :
      c - a + p = r + d := by
    rw [sub_eq_iff_eq_add.mp h]; tensor_ring
  rw [omega,seat_tick hb]
  exact alg _ _ _ _ _ _ h

/-! ## Second variation -/

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem track_partial {H : E × F → G} {t : E} {x : F} {f k : F → G}
    (h : SmoothNear H (t,x)) {v : E}
    (a : ∀ᶠ y in 𝓝 x, Track (fun s => H (s,y)) t v (f y) (k y)) (w : F) :
    Track (fun s => fderiv ℝ (fun y => H (s,y)) x w) t v
      (fderiv ℝ f x w) (fderiv ℝ k x w) := by
  have hs {s y} (hs : SmoothNear H (s,y)) :
      step (fun y => H (s,y)) y w = fderiv ℝ H (s,y) (0,w) := by bill_diff; rfl
  have ht {y} (hy : SmoothNear H (t,y)) :
      step (fun s => H (s,y)) t v = fderiv ℝ H (t,y) (v,0) := by bill_diff; rfl
  have er : (fun y => H (t,y)) =ᶠ[𝓝 x] f := a.mono fun _ e => e.val
  have et : (fun y => fderiv ℝ H (t,y) (v,0)) =ᶠ[𝓝 x] k := by
    have tend : Tendsto (fun y => (t,y)) (𝓝 x) (𝓝 (t,x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (a.and (tend.eventually h.eventually)).mono fun _ e =>
      (ht e.2).symm.trans e.1.slope
  have d : step k x w = fderiv ℝ (fderiv ℝ H) (t,x) (v,0) (0,w) := by
    rw [← step_congr et]
    bill_diff
    rw [map_zero, add_zero]
    exact hess_symm h _ _
  have tend : Tendsto (fun s => (s,x)) (𝓝 t) (𝓝 (t,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine Track.congr (f := fun s => fderiv ℝ H (s,x) (0,w)) ?_
    ((tend.eventually h.eventually).mono fun _ k => (hs k).symm)
  bill_track
  · exact (hs h).symm.trans (step_congr er)
  · rw [map_zero, add_zero]
    exact d.symm

def lin (Λ : ℝ) (g k : X4 → M4) (x : X4) : M4 :=
  (2 : ℝ)⁻¹ • EE.Spot.linDensity Λ (EE.Spot.vol g) g k x

private theorem track_ein (Λ : ℝ) {G : ℝ → X4 → M4} {t : ℝ}
    (h : Cal.niceJointM G t x) (k : RegularG (G t) x) :
    Track (fun s => ein Λ (G s) x) t 1 (ein Λ (G t) x)
      (lin Λ (G t) (fun y => Cal.dotM (fun s => G s y) t) x) := by
  have hm : EE.IsMetric (G t x) := ⟨k.sym.self_of_nhds, k.ne.isUnit⟩
  have v := EE.Spot.niceJoint_vol h k.ne
  have d := (EE.Spot.niceJoint_density (.const Λ) h k.ne v).time
  have e := EE.Spot.dot_density h k.ne v.time (EE.Spot.dot_vol h hm) Λ
  rw [Cal.dotM_real d] at e
  have a := (Cal.niceAtM_real.mp d).track 1
  unfold ein lin
  bill_track
  rw [zero_smul, zero_add, ← e]
  rfl

def changeG (b u : X4 → State) (x : X4) : M4 :=
  fderiv ℝ metric (b x) (u x)

def tangent (b u : X4 → State) (x : X4) : Net :=
  fderiv ℝ canon (jet b x) (jet u x)

private def vary (b u : X4 → State) (t : ℝ) (x : X4) : State := path (b x) (u x) t

private theorem vary_zero (b u : X4 → State) : vary b u 0 = b :=
  funext fun _ => path_zero _ _

private theorem track_ein_vary (Λ : ℝ) (hb : RegularB b x) (hu : Probe u x) :
    Track (fun t => ein Λ (fun y => metric (vary b u t y)) x) 0 1
      (ein Λ (fun y => metric (b y)) x)
      (lin Λ (fun y => metric (b y)) (changeG b u) x) := by
  have d : (fun y => Cal.dotM (fun t => metric (vary b u t y)) 0) = changeG b u := by
    funext y
    have a := (track_path (b y) (u y)).thenApply ((smooth_metric _).track _)
    unfold vary
    rw [Cal.dotM_real (Cal.niceAtM_real.mpr a.smooth)]
    exact a.slope
  have sb := hb.smooth
  have su := hu.smooth
  have e : Cal.niceJointM (fun t y => metric (vary b u t y)) 0 x := by
    rw [Cal.niceJointM_real]
    unfold Function.uncurry vary path
    bill_track
  have h := track_ein Λ e (by rw [vary_zero]; exact hb.metric)
  rw [d, vary_zero] at h
  exact h

private theorem vary_regular (hb : RegularB b x) (hu : Probe u x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), RegularB (vary b u t) x := by
  filter_upwards [hb.jet.toGood.along hu.jet.base] with t ht
  have sb := hb.smooth
  have su := hu.smooth
  have s : SmoothNear (vary b u t) x := by
    unfold vary path; bill_track
  refine ⟨s, ?_⟩
  filter_upwards [hb.good, hu.sym, s.continuousAt.eventually ht.near] with y h k hy
  exact ⟨hy, sym_path h.sym k _⟩

private theorem jet_vary (hb : SmoothNear b x) (hu : SmoothNear u x) (t) :
    jet (vary b u t) x = path (jet b x) (jet u x) t := by
  refine Prod.ext rfl (funext fun i => ?_)
  change step (vary b u t) x (axis i) = _
  unfold vary path
  bill_diff
  rw [zero_smul, zero_add]
  rfl

private theorem track_canon_vary (hb : RegularB b x) (hu : SmoothNear u x) :
    Track (fun t => canonB (vary b u t) x) 0 1 (canonB b x) (tangent b u x) := by
  simp only [canonB, jet_vary hb.smooth hu]
  exact (track_path ..).thenApply ((smooth_canon hb.jet.toProper).track _)

private theorem joint_vary (hb : RegularB b x) (hu : SmoothNear u x) :
    SmoothNear (fun p : ℝ × X4 => canonB (vary b u p.1) p.2) (0,x) := by
  have h : SmoothNear (fun p : ℝ × X4 => canon (path (jet b p.2) (jet u p.2) p.1)) (0,x) := by
    have sb := hb.smooth
    unfold path; bill_track
    simpa using hb.jet.toProper
  refine h.congr ?_
  have t : Tendsto Prod.snd (𝓝 ((0:ℝ),x)) (𝓝 x) := continuousAt_snd
  filter_upwards [t.eventually (hb.smooth.eventually.and hu.eventually)] with p hp
  rw [canonB, jet_vary hp.1 hp.2]

theorem track_omega_left {f : E → Net} {x v a c}
    (hf : Track f x v a c) (b : Net) :
    Track (fun y => omega (f y) b) x v (omega a b) (omega c b) := by
  unfold omega
  bill_track
  simp [EE.pair]

@[bill_rule]
theorem track_delta (i) (x v) : Track (delta i) x v (delta i x) (delta i v) := by
  unfold delta; bill_track

/-- Hessian in the metric, momentum, and smearing slots (and spatial
derivative slots). -/
def form (Λ : ℝ) (w : Net) : Net →L[ℝ] Net →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (ham Λ)) w

def second (b : State) : State →L[ℝ] State →L[ℝ] M4 :=
  fderiv ℝ (fderiv ℝ metric) b

theorem form_symm (Λ : ℝ) {w : Net} (h : w.1.1.det ≠ 0) (u v) :
    form Λ w u v = form Λ w v u :=
  hess_symm (smooth_ham Λ h) u v

theorem second_symm (b u v) : second b u v = second b v u :=
  hess_symm (smooth_metric b) u v

private theorem track_dham (Λ : ℝ) (hb : RegularB b x) (hu : SmoothNear u x) (p : Net) :
    Track (fun t => fderiv ℝ (ham Λ) (canonB (vary b u t) x) p) 0 1
      (fderiv ℝ (ham Λ) (canonB b x) p) (form Λ (canonB b x) (tangent b u x) p) := by
  have t := track_canon_vary hb hu
  bill_track
  · exact hb.jet.ne
  · rw [map_zero, add_zero]
    rfl

private theorem track_div (Λ : ℝ) (hb : RegularB b x) (hu : SmoothNear u x)
    {v : X4 → State} (hv : SmoothNear v x) (i : I3) :
    Track (fun t => fderiv ℝ
      (fun y => fderiv ℝ (ham Λ) (canonB (vary b u t) y) (delta i (v y))) x (axis i.succ)) 0 1
      (fderiv ℝ (fun y => fderiv ℝ (ham Λ) (canonB b y) (delta i (v y))) x (axis i.succ))
      (fderiv ℝ (fun y => form Λ (canonB b y) (tangent b u y) (delta i (v y))) x (axis i.succ)) := by
  refine track_partial (H := fun p =>
    fderiv ℝ (ham Λ) (canonB (vary b u p.1) p.2) (delta i (v p.2))) ?_ ?_ _
  · have j := joint_vary hb hu
    bill_track
    dsimp only
    rw [vary_zero]; exact hb.jet.ne
  · exact (hb.near.and hu.eventually).mono fun y e => track_dham Λ e.1 e.2 (delta i (v y))

/-- Second Euler identity. First slot: state variation and induced momentum.
Second slot: probe, independent momentum. -/
theorem second_euler (Λ : ℝ) (hb : RegularB b x)
    (hu : Probe u x) {v : X4 → State} (hv : Probe v x) (q : M3) :
    omega (tick (tangent b u) x) (setup (jet v x) q) +
      form Λ (canonB b x) (tangent b u x) (setup (jet v x) q) =
    EE.pair (lin Λ (fun y => metric (b y)) (changeG b u) x) (changeG b v x) +
      EE.pair (ein Λ (fun y => metric (b y)) x) (second (b x) (u x) (v x)) +
      ∑ i : I3, fderiv ℝ
        (fun y => form Λ (canonB b y) (tangent b u y) (delta i (v y))) x (axis i.succ) := by
  have a : Track (fun t => tick (canonB (vary b u t)) x) 0 1
      (tick (canonB b) x) (tick (tangent b u) x) :=
    track_partial (joint_vary hb hu.smooth)
      ((hb.near.and hu.smooth.eventually).mono fun _ e => track_canon_vary e.1 e.2) _
  have b₁ := track_ein_vary Λ hb hu
  have b₂ : Track (fun t => vary b u t x) 0 1 (b x) (u x) := track_path ..
  have d := track_dham Λ hb hu.smooth
  have c := track_div Λ hb hu.smooth hv.smooth
  have e := step_congr (v := (1:ℝ)) ((vary_regular hb hu).mono fun _ h => euler Λ h hv q)
  refine Eq.trans ?_ (e.trans ?_)
  · bill_diff [track_omega_left]
    rfl
  · bill_diff
    rw [map_zero, add_zero]
    rfl

theorem jet_add {f v : X4 → E} (h : SmoothNear f x) (k : SmoothNear v x) :
    jet (fun y => f y + v y) x = jet f x + jet v x := by
  refine Prod.ext rfl (funext fun i => ?_)
  exact ((h.track _).add (k.track _)).slope

@[bill_rule]
theorem smooth_form (Λ : ℝ) {w : Net} (h : w.1.1.det ≠ 0) : SmoothNear (form Λ) w :=
  (smooth_ham Λ h).fderiv_right.fderiv_right

theorem smooth_tangent (hb : RegularB b x) (hu : SmoothNear u x) :
    SmoothNear (tangent b u) x := by
  have sb := hb.smooth
  unfold tangent
  bill_track
  exact hb.jet.toProper

theorem tangent_eq (hb : RegularB b x) (u : X4 → State) :
    tangent b u x = setup (jet u x) (fderiv ℝ momentum (jet b x) (jet u x)) :=
  (track_setup Track.id ((smooth_momentum hb.jet.toProper).track (jet u x))).slope

/-! ## Gauge variation -/

def drag (X : Jet X4) (j : Jet M4) :=
  EE.lieCov X.1 X.2 j.1 j.2

def advect (X : Jet X4) (j : Jet M4) :=
  EE.lieDen X.1 X.2 j.1 j.2

def projectG (j : ADM) (X : Jet X4) : State :=
  fderiv ℝ readADM (metric j.1) (drag X (prolong metric j))

def gaugeB (b : X4 → State) (X : X4 → X4) (x : X4) :=
  projectG (jet b x) (jet X x)

theorem drag_symm {j} (h : MetricJet j) (X) : (drag X j).IsSymm := by
  refine Matrix.IsSymm.ext fun i k => ?_
  bill_entries [drag, EE.lieCov]
  tensor_ring [h.sym.apply, fun a => (h.diff a).apply]

theorem projectG_recovers {j} (h : Sound j) (X) :
    fderiv ℝ metric j.1 (projectG j X) = drag X (prolong metric j) := by
  have e := h.chart.recover_d (metric_symm h.sym) (drag_symm h.gjet X)
  rw [h.recover] at e
  exact e

theorem projectG_space {j} (h : Sound j) (X) :
    (projectG j X).1 = space (drag X (prolong metric j)) :=
  space_read_d h.chart _

@[bill_rule]
theorem track_drag {f : E → Jet X4} {g : E → Jet M4} {x v a b c d}
    (h : Track f x v a b) (k : Track g x v c d) :
    Track (fun y => drag (f y) (g y)) x v (drag a c) (drag b c + drag a d) := by
  unfold drag EE.lieCov
  bill_track
  ext
  bill_entries
  tensor_ring!

theorem smooth_projectG {f : E → ADM} {g : E → Jet X4} {x}
    (h : SmoothNear f x) (k : SmoothNear g x) (p : Proper (f x).1) :
    SmoothNear (fun y => projectG (f y) (g y)) x := by
  unfold projectG
  bill_track
  exact p.chart

variable {X : X4 → X4}

structure Gauge (b : X4 → State) (X : X4 → X4) (u : X4 → State) (x : X4) :
    Prop extends Probe u x where
  vector : SmoothNear X x
  recovers : ∀ᶠ y in 𝓝 x, changeG b u y = drag (jet X y) (prolong metric (jet b y))

theorem gaugeB_spec (hb : RegularB b x) (hX : SmoothNear X x) : Gauge b X (gaugeB b X) x :=
  { smooth := smooth_projectG (smooth_jet hb.smooth) (smooth_jet hX) hb.jet.toProper
    sym := by
      filter_upwards [hb.near] with y hy
      rw [gaugeB, projectG_space hy.jet]
      exact Matrix.IsSymm.ext fun _ _ => (drag_symm hy.jet.gjet _).apply _ _
    vector := hX
    recovers := hb.near.mono fun _ hy => projectG_recovers hy.jet _ }

/-- Infinitesimal lapse and shift for the vector. -/
def smears (b : State) (X : X4) : Smear :=
  (b.2.1 * X 0, fun i => X i.succ + b.2.2 i * X 0)

/-- And conversely, the vector generating a smearing. -/
def vector (b : State) (ξ : Smear) : X4 :=
  tx (ξ.1 / b.2.1) (fun i => ξ.2 i - b.2.2 i * (ξ.1 / b.2.1))

theorem smears_vector {b} (h : Proper b) (ξ) : smears b (vector b ξ) = ξ := by
  simp [smears, vector, mul_div_cancel₀ _ h.pos.ne']

def boost (b : X4 → State) (X : X4 → X4) (y : X4) : State :=
  (0, smears (b y) (X y))

def boostSlot (b : X4 → State) (X : X4 → X4) (y : X4) : Net :=
  setup (jet (boost b X) y) 0

theorem smooth_boost (hb : SmoothNear b x) (hX : SmoothNear X x) :
    SmoothNear (boost b X) x := by
  unfold boost smears
  bill_track

private theorem smooth_boostSlot (hb : SmoothNear b x) (hX : SmoothNear X x) :
    SmoothNear (boostSlot b X) x := by
  have s := smooth_boost hb hX
  unfold boostSlot; bill_track

private theorem boost_metric {j} (h : Sound j) (X : X4) :
    fderiv ℝ metric j.1 (0, smears j.1 X) = drag (kick 0 X) (prolong metric j) := by
  rw [metric_d]
  ext i k
  cases i using Fin.cases <;> cases k using Fin.cases <;>
    bill_entries [smears, drag, kick, prolong, EE.lieCov, metric, sum4,
      Ne.symm (Fin.succ_ne_zero _), ↓reduceIte] <;>
    tensor_ring! [h.sym.apply]

private theorem boost_zero (hb : SmoothNear b x) (hX : SmoothNear X x) (i) :
    ((jet (boost b X) x).2 i).1 = 0 :=
  (((smooth_boost hb hX).track (axis i)).fst.slope.symm.trans Track.const.slope)

private theorem boost_grad (hb : SmoothNear b x) (hX : SmoothNear X x) (a : I4) (i : I3) :
    ((jet (boost b X) x).2 a).2.2 i =
      (jet X x).2 a i.succ + (((jet b x).2 a).2.2 i * X x 0 + (b x).2.2 i * (jet X x).2 a 0) := by
  change (step (boost b X) _ _).2.2 i = _
  unfold boost smears
  bill_diff
  rfl

private theorem space_lie {j} (h : Sound j) (X : Jet X4) (w : ADM)
    (s : w.1.2 = smears j.1 X.1)
    (d : ∀ a i, (w.2 a).2.2 i =
      X.2 a i.succ + ((j.2 a).2.2 i * X.1 0 + j.1.2.2 i * X.2 a 0)) :
    space (drag X (prolong metric j)) =
    (2*w.1.2.1) • extrinsic j + lie ((setup j 0).1, (setup w 0).2) := by
  ext i k
  bill_entries [space, drag, EE.lieCov, prolong, metric_d, metric, sum4,
    setup, lie, s, smears, d, extrinsic_eq h.toProper 0]
  tensor_ring! [h.sym.apply]

private theorem boost_canon_aux {j : ADM} (h : Proper j.1) (w : ADM) (v : State)
    (h0 : w.1.1 = 0) (h1 : ∀ i, (w.2 i).1 = 0)
    (hv : v.1 = (2*w.1.2.1) • extrinsic j + lie ((setup j 0).1, (setup w 0).2)) :
    fderiv ℝ canon j (w + kick 0 v) = setup w 0 := by
  let p := path j (w + kick 0 v)
  have a (t : ℝ) : (p t).1.1 = j.1.1 := by simp [p, path, kick, h0]
  have c (t : ℝ) (hp : Proper (p t).1) : extrinsic (p t) = extrinsic j := by
    rw [extrinsic, inv_smul_eq_iff₀ (mul_ne_zero two_ne_zero hp.pos.ne')]
    ext
    bill_entries [p, path, kick, hv, Ne.symm (Fin.succ_ne_zero _), ↓reduceIte,
      extrinsic_eq h 0, h0, h1, lie, setup]
    tensor_ring!
  have k : ∀ᶠ t in 𝓝 (0:ℝ), momentum (p t) = momentum j :=
    (along_path (continuousAt_fst.eventually h.near) (w+kick 0 v)).mono fun t ht => by
      rw [momentum, momentum, c t ht, a]
  have s := (smooth_canon h).track (w + kick 0 v)
  have t : Track (fun t => momentum (p t)) 0 1 (momentum j) 0 :=
    Track.const.congr (EventuallyEq.symm k)
  refine ((track_path ..).thenApply s).slope.symm.trans
    ((track_setup (track_path ..) t).slope.trans ?_)
  simp [setup, kick, Ne.symm (Fin.succ_ne_zero _)]

theorem Gauge.spatial (hg : Gauge b X u x) (hb : RegularB b x) :
    (u x).1 = (2*(boost b X x).2.1) • extrinsic (jet b x) +
      lie ((setup (jet b x) 0).1, (setup (jet (boost b X) x) 0).2) := by
  have e : space (changeG b u x) = (u x).1 := by
    ext; simp only [space, changeG, metric_d, Matrix.of_apply, blocks_xx]
  rw [← e, hg.recovers.self_of_nhds]
  exact space_lie hb.jet _ _ rfl (boost_grad hb.smooth hg.vector)

private theorem boost_canon (hg : Gauge b X u x) (hb : RegularB b x) :
    fderiv ℝ canon (jet b x) (jet (boost b X) x + kick 0 (u x)) =
      boostSlot b X x :=
  boost_canon_aux hb.jet.toProper _ _ rfl (boost_zero hb.smooth hg.vector) (hg.spatial hb)

theorem Gauge.near (hg : Gauge b X u x) : ∀ᶠ y in 𝓝 x, Gauge b X u y := by
  filter_upwards [hg.smooth.eventually, eventually_eventually_nhds.mpr hg.sym,
    hg.vector.eventually, eventually_eventually_nhds.mpr hg.recovers] with y a s k e
  exact ⟨⟨a,s⟩,k,e⟩

private def ramp (r : X4) (f : X4 → E) (x : X4) := (x 0 - r 0) • f x

private theorem smooth_ramp (r) (hf : SmoothNear f x) :
    SmoothNear (ramp r f) x := by unfold ramp; bill_track

private theorem jet_ramp (r) (hf : SmoothNear f x) :
    jet (ramp r f) x = (x 0 - r 0) • jet f x + kick 0 (f x) := by
  refine Prod.ext (add_zero _).symm (funext fun i => ?_)
  change step (ramp r f) x (axis i) = (x 0 - r 0) • (jet f x).2 i + (if 0=i then (1:ℝ) else 0) • f x
  unfold ramp
  bill_diff
  simp only [axis, Pi.single_apply, sub_zero]
  exact add_comm _ _

private def amplify (r : X4) (b : X4 → State) (X : X4 → X4) (u : X4 → State)
    (y : X4) : State :=
  ramp r u y + boost b X y

private theorem gauge_amplify (r) (hg : Gauge b X u x) (hb : RegularB b x) :
    Gauge b (ramp r X) (amplify r b X u) x := by
  have s := smooth_ramp r hg.smooth
  have t := smooth_boost hb.smooth hg.vector
  refine ⟨⟨?_,?_⟩, smooth_ramp r hg.vector, ?_⟩
  · unfold amplify; bill_track
  · filter_upwards [hg.sym] with y h
    exact (h.smul _).add Matrix.isSymm_zero
  filter_upwards [hg.near,hb.near] with y g h
  have e := g.recovers.self_of_nhds
  have k : changeG b (boost b X) y =
      drag (kick 0 (X y)) (prolong metric (jet b y)) :=
    boost_metric h.jet (X y)
  rw [jet_ramp _ g.vector]
  unfold changeG at *
  rw [amplify, ramp, map_add, map_smul, e, k]
  ext
  bill_entries [drag, EE.lieCov]
  tensor_ring!

private theorem tangent_amplify (r) (hg : Gauge b X u x) (hb : RegularB b x) :
    tangent b (amplify r b X u) x =
      (x 0 - r 0) • tangent b u x + boostSlot b X x := by
  unfold tangent amplify
  rw [jet_add (smooth_ramp r hg.smooth) (smooth_boost hb.smooth hg.vector),
    jet_ramp _ hg.smooth, add_assoc, add_comm (kick ..), map_add, map_smul, boost_canon hg hb]

private theorem omega_amplify (hg : Gauge b X u x) (hb : RegularB b x) (w : Net) :
    omega (tick (tangent b (amplify x b X u)) x) w = omega (tangent b u x) w := by
  have e : (fun y => omega (tangent b (amplify x b X u) y) w) =ᶠ[𝓝 x]
      (fun y => (y 0 - x 0) * omega (tangent b u y) w) := by
    filter_upwards [hg.near,hb.near] with y g h
    rw [tangent_amplify _ g h]
    bill_entries [omega, seat, mom, boostSlot, setup, jet, boost, EE.pair]
    tensor_ring!
  rw [tick, ← (track_omega_left ((smooth_tangent hb (gauge_amplify x hg hb).smooth).track _) w).slope]
  refine (step_congr e).trans ?_
  have s := smooth_tangent hb hg.smooth
  bill_diff [track_omega_left]
  simp [axis]

private theorem flux_amplify (Λ : ℝ) (hg : Gauge b X u x) (hb : RegularB b x)
    {w : X4 → Net} (hw : SmoothNear w x) (i : I3) :
    fderiv ℝ (fun y => form Λ (canonB b y) (tangent b (amplify x b X u) y) (w y)) x (axis i.succ) =
    fderiv ℝ (fun y => form Λ (canonB b y) (boostSlot b X y) (w y)) x (axis i.succ) := by
  let f := fun y => form Λ (canonB b y) (tangent b u y) (w y)
  let g := fun y => form Λ (canonB b y) (boostSlot b X y) (w y)
  have s := smooth_canonB hb
  have t := smooth_tangent hb hg.smooth
  have l := smooth_boostSlot hb.smooth hg.vector
  have hf : SmoothNear f x := by unfold f; bill_track; exact hb.jet.ne
  have hG : SmoothNear g x := by unfold g; bill_track; exact hb.jet.ne
  refine (step_congr (g := fun y => (y 0 - x 0)*f y + g y) ?_).trans ?_
  · filter_upwards [hg.near,hb.near] with y a c
    rw [tangent_amplify _ a c, map_add, map_smul, add_apply,
      smul_apply]; rfl
  · bill_diff
    simp only [axis, Pi.single_apply, Ne.symm (Fin.succ_ne_zero _), ↓reduceIte,
      sub_self, zero_mul, zero_add]; rfl

theorem RegularG.spot (h : RegularG g x) : EE.Spot.IsMetricAt g x :=
  ⟨Cal.niceM_real.mpr h.smooth,h.sym,h.ne⟩

theorem dm_jet (h : SmoothNear g x) : EE.Spot.dm g x = (jet g x).2 :=
  funext (dm_eq h)

theorem dv_jet (h : SmoothNear X x) : EE.Spot.dv X x = (jet X x).2 :=
  funext fun _ => funext fun _ => ((Cal.niceV_real.mpr h).fderiv_D ..).symm

theorem lieCov_eq (h : SmoothNear X x) (k : SmoothNear g x) :
    EE.Spot.lieCov X g x = drag (jet X x) (jet g x) := by
  rw [EE.Spot.lieCov, dm_jet k, dv_jet h]; rfl

theorem lieDen_eq (h : SmoothNear X x) (k : SmoothNear g x) :
    EE.Spot.lieDen X g x = advect (jet X x) (jet g x) := by
  rw [EE.Spot.lieDen, dm_jet k, dv_jet h]; rfl

theorem ein_congr (Λ : ℝ) {g' : X4 → M4} (h : SmoothNear g x) (e : g =ᶠ[𝓝 x] g') :
    ein Λ g x = ein Λ g' x := by
  have s := Cal.niceM_real.mpr h
  unfold ein EE.Spot.density EE.Spot.vol
  rw [e.self_of_nhds, EE.Spot.dm_congr s e, EE.Spot.ddm_congr s e]

theorem lin_congr (Λ : ℝ) {g' k k' : X4 → M4} (h : SmoothNear g x) (l : SmoothNear k x)
    (e : g =ᶠ[𝓝 x] g') (a : k =ᶠ[𝓝 x] k') :
    lin Λ g k x = lin Λ g' k' x := by
  have s := Cal.niceM_real.mpr h
  have t := Cal.niceM_real.mpr l
  unfold lin EE.Spot.linDensity EE.Spot.vol
  rw [e.self_of_nhds, a.self_of_nhds, EE.Spot.dm_congr s e, EE.Spot.ddm_congr s e,
    EE.Spot.dm_congr t a, EE.Spot.ddm_congr t a]

theorem smooth_ein (Λ : ℝ) (h : RegularG g x) : SmoothNear (ein Λ g) x := by
  have s := Cal.niceM_real.mp (h.spot.nice_density Λ h.spot.nice_vol)
  unfold ein; bill_track

theorem jet_const_smul (r : ℝ) (h : SmoothNear f x) :
    jet (fun y => r • f y) x = r • jet f x := by
  refine Prod.ext rfl (funext fun i => ?_)
  change step (fun y => r • f y) _ _ = _
  bill_diff
  rw [zero_smul, zero_add]
  rfl

private theorem advect_smul (X : Jet X4) (r : ℝ) (j : Jet M4) :
    advect X (r • j) = r • advect X j := by
  ext
  bill_entries [advect, EE.lieDen]
  tensor_ring!

theorem smooth_changeG (h : SmoothNear b x) (k : SmoothNear u x) :
    SmoothNear (changeG b u) x := by unfold changeG; bill_track

variable [EE.Theory]

theorem lin_gauge (Λ : ℝ) (hg : Gauge b X u x) (hb : RegularB b x) :
    lin Λ (fun y => metric (b y)) (changeG b u) x =
      advect (jet X x) (jet (ein Λ (fun y => metric (b y))) x) := by
  have e : changeG b u =ᶠ[𝓝 x] EE.Spot.lieCov X (fun y => metric (b y)) := by
    filter_upwards [hg.near, hb.near] with y h k
    rw [h.recovers.self_of_nhds, lieCov_eq h.vector k.metric.smooth,
      jet_comp (smooth_metric _) k.smooth]
  have g := hb.metric.spot
  have s := Cal.niceM_real.mp (g.nice_density Λ g.nice_vol)
  rw [lin_congr Λ hb.metric.smooth (smooth_changeG hb.smooth hg.smooth)
    EventuallyEq.rfl e, lin, g.linDensity_lie Λ g.isVolumeAt
    (Cal.niceV_real.mpr hg.vector), lieDen_eq hg.vector s]
  unfold ein
  rw [jet_const_smul _ s, advect_smul]

/-- Density variation from a lapse-shift multiplier (coefficient of the
time derivative in the Lie action). -/
def push0 (X : X4) (A : M4) : M4 :=
  advect (kick 0 X) (A,0)

omit [EE.Theory] in
private theorem push_ramp (h : SmoothNear X x) (j : Jet M4) :
    advect (jet (ramp x X) x) j = push0 (X x) j.1 := by
  rw [jet_ramp x h, sub_self, zero_smul, zero_add]
  ext
  bill_entries [push0, advect, EE.lieDen, kick]

/-- Gauge identity with explicit off-shell error (and spatial divergence).

Here the `tangent` slot is the geometric variation (as opposed to the
Hamiltonian gauge generator for off-shell backgrounds). We obtained its
pairing identity by introducing a linear-in-time multiplier.
-/
theorem ward (Λ : ℝ) (hg : Gauge b X u x) (hb : RegularB b x)
    {v : X4 → State} (hv : Probe v x) (q : M3) :
    omega (tangent b u x) (setup (jet v x) q) +
      form Λ (canonB b x) (boostSlot b X x) (setup (jet v x) q) =
    EE.pair (push0 (X x) (ein Λ (fun y => metric (b y)) x)) (changeG b v x) +
      EE.pair (ein Λ (fun y => metric (b y)) x) (second (b x) (boost b X x) (v x)) +
      ∑ i : I3, fderiv ℝ
        (fun y => form Λ (canonB b y) (boostSlot b X y) (delta i (v y))) x (axis i.succ) := by
  have a := gauge_amplify x hg hb
  have h := second_euler Λ hb a.toProbe hv q
  have s := hv.smooth
  have flux (i) := flux_amplify Λ hg hb (w := fun y => delta i (v y)) (by bill_track) i
  simp only [flux] at h
  have e : amplify x b X u x = boost b X x := by
    rw [amplify, ramp, sub_self, zero_smul, zero_add]
  rw [lin_gauge Λ a hb, push_ramp hg.vector, omega_amplify hg hb, e,
    tangent_amplify x hg hb, sub_self, zero_smul, zero_add] at h
  exact h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill
