module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Cruise
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Boardwalk
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck

/-!
# WKB model system

For the linear solves in the WKB continuation through the deck,
we put the coefficients into a configuration `Rig` together with
conditions `Rigged`, `Improves`. This isolates the form and gain
computations from the solver construction and estimates.

Two coefficients are already fixed by the screen: transport occurs
along rays, and on amplitude transport we use the potential for the
base WKB phase jet. The model configuration supplies:

* the wave operator for the slow channel (also takes dial input);
* a coupling for phase transport to the slow channel.

The `system` thus has deleted-wave part (slow output plus angular
derivative of amplitude transport) and eikonal part (phase transport
with coupling).
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Filter Branching.Micro SmoothBranching.Micro

variable {d : Deck} {q b n j : ℕ} {a a' : Hy ℝ} {flag : Prop}

/-! ## Signals

Alongside weighted jet bounds we often need (optional) shift-invariance.
Here is a little calculus with this structure; we use everywhere-linear
extensions when an operation requires smoothness.
-/

section
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Q R : Hy (X → ℝ)}

structure Signal (flag : Prop) (A : Set X) (w : X) (n : ℕ)
    (Q : Hy (X → ℝ)) (f : Hy (X → E)) : Prop where
  cost : Quote A n Q f
  echo : flag → Ev (Shifts A w f)

abbrev Voice (flag : Prop) (A : Set X) (w : X) (n : ℕ) (a : Hy ℝ) :=
  Signal (X := X) (E := E) flag A w n (fun _ => a)

namespace Signal
open scoped SmoothBranching.FilterAll

variable {A : Set X} {w : X} {f g : Hy (X → E)}

theorem jb (h : Voice flag A w n a f) : JB A n a f := h.cost

theorem enlarge (h : Signal flag A w n Q f) (le : ∀ x : Hy X, Ev (x ∈ A) → Q x ≲ R x) :
    Signal flag A w n R f :=
  ⟨h.cost.enlarge le, h.echo⟩

theorem mono (h : Voice flag A w n a f) (ha : a ≲ a') :
    Voice flag A w n a' f := ⟨h.jb.mono ha, h.echo⟩

theorem lower (h : Signal flag A w n Q f) (le : j ≤ n) :
    Signal flag A w j Q f := ⟨h.cost.lower le, h.echo⟩

theorem restrict (h : Signal flag A w n Q f) {B} (hb : B ⊆ A) :
    Signal flag B w n Q f :=
  ⟨h.cost.restrict hb, fun p => (h.echo p).mono fun h x hx => h x (hb hx)⟩

theorem add (h : Signal flag A w n Q f) (hg : Signal flag A w n Q g) :
    Signal flag A w n Q (f + g) :=
  ⟨h.cost.add hg.cost, fun p => filter_all _i => (¡(h.echo p)).add ¡(hg.echo p)⟩

theorem sub (h : Signal flag A w n Q f) (hg : Signal flag A w n Q g) :
    Signal flag A w n Q (f - g) :=
  ⟨h.cost.sub hg.cost, fun p => filter_all _i => (¡(h.echo p)).sub ¡(hg.echo p)⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem map (h : Signal flag A w n Q f) (L : E →L[ℝ] F) :
    Signal flag A w n Q (L ∘ f) :=
  ⟨fun _ hx => (h.cost _ hx).map L, fun p => (h.echo p).mono fun h => h.comp L⟩

theorem smul (h : Signal flag A w n Q f) (r : ℝ) :
    Signal flag A w n Q (r • f) :=
  h.map (r • ContinuousLinearMap.id ℝ E)

theorem clm {g : Hy (X → E →L[ℝ] F)}
    (hg : Signal flag A w n Q g) (h : Signal flag A w n R f) :
    Signal flag A w n (fun x => Q x * R x) (fun x => g x (f x)) :=
  ⟨fun _ hx => (hg.cost _ hx).clm_apply (h.cost _ hx) (.const _),
    fun p => filter_all _i => fun x hx =>
      congrArg₂ (fun (l : E →L[ℝ] F) v => l v) ((¡(hg.echo p)) x hx) ((¡(h.echo p)) x hx)⟩

theorem cut {ψ : X → ℝ} {B} (hc : Cut A B ψ) (hp : Function.Periodic ψ w)
    (h : Signal flag A w n Q f) :
    Signal flag B w n Q (ψ • f) :=
  ⟨hc.quote h.cost, fun p => (h.echo p).mono fun h => hc.shifts hp h⟩

end Signal

/-- Linearized differentiation (totalized on all functions). -/
def Dlin : (X → E) →ₗ[ℝ] (X → X →L[ℝ] E) :=
  .pi fun x => total (DifferentiableAt ℝ · x) (fun f => fderiv ℝ f x)

theorem Dlin_eq {f : X → E} {x} (h : DifferentiableAt ℝ f x) :
    Dlin f x = fderiv ℝ f x := by
  change total (DifferentiableAt ℝ · x) (fun f => fderiv ℝ f x) f = _
  refine total_eq ?_ ?_ h
  · intro _ _ hf hg
    exact ⟨hf.add hg, fderiv_add hf hg⟩
  · intro r _ hf
    exact ⟨hf.const_smul r, fderiv_const_smul hf r⟩

theorem Dlin_congr {f g : X → E} {x} (h : f =ᶠ[𝓝 x] g) : Dlin f x = Dlin g x := by
  have h0 : f - g =ᶠ[𝓝 x] 0 := h.mono fun _ he => sub_eq_zero.mpr he
  have e : Dlin (f-g) x = 0 := by
    rw [Dlin_eq (differentiableAt_const _ |>.congr_of_eventuallyEq h0), h0.fderiv_eq]
    simp
  rw [map_sub, Pi.sub_apply, sub_eq_zero] at e
  exact e

theorem Signal.dlin {A : Set X} {w} {f : Hy (X → E)} (h : Signal flag A w (n+1) Q f)
    (ho : IsOpen A) :
    Signal flag A w n Q (Dlin f) := by
  have cd : Ev (∀ x ∈ A, DifferentiableAt ℝ f x) :=
    h.cost.cd.mono fun h _ hx => (h _ hx).differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)
  refine ⟨h.cost.fderiv.eqOn ho (cd.mono fun h _ hx => (Dlin_eq (h _ hx)).symm), fun p => ?_⟩
  filter_upwards [cd, h.echo p] with _ hc he x hx
  have hx' := hc x hx
  have eq : (fun y => f (y+w)) =ᶠ[𝓝 x] f := (ho.eventually_mem hx).mono he
  rw [Dlin_eq ((differentiableAt_comp_add_right w).mp (hx'.congr_of_eventuallyEq eq)),
    Dlin_eq hx', ← fderiv_comp_add_right, eq.fderiv_eq]

end

/-! ## Model system and gain hypotheses -/

structure Rig where
  wave : Dial × TenField →ₗ[ℝ] TenField
  tilt : Screen → Sp → Ten ℝ →L[ℝ] ℝ

/-- Phase transport term for the model eikonal. -/
def drift (d : Deck) (S : Screen) : Scalar →ₗ[ℝ] Scalar where
  toFun f x := (2 : ℝ) • Dlin f x (S.ray d x)
  map_add' _ _ := by funext; simp only [map_add, Pi.add_apply,
    add_apply, smul_add]
  map_smul' r _ := by funext; simp only [map_smul, Pi.smul_apply, RingHom.id_apply,
    smul_apply, smul_comm _ r]

/-- Amplitude transport. -/
def breeze (d : Deck) (S : Screen) : Carrier →ₗ[ℝ] Carrier where
  toFun f z := (-2 : ℝ) • (Dlin f z (S.ray d z.1, 0) + S.potential d z.1 (f z))
  map_add' _ _ := by
    funext z
    simp only [map_add, Pi.add_apply, add_apply]
    rw [add_add_add_comm, smul_add]
  map_smul' _ _ := by
    funext z
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_apply]
    rw [← smul_add, smul_comm]

namespace Rig

def rise (r : Rig) (S : Screen) : TenField →ₗ[ℝ] Scalar where
  toFun f z := r.tilt S z (f z)
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' a f := funext fun z => map_smul (r.tilt S z) a (f z)

def hit (r : Rig) : TenField →ₗ[ℝ] TenField := r.wave.comp (.inr ..)
end Rig

/-- Angle derivative. -/
def twirl : Carrier →ₗ[ℝ] Carrier where
  toFun f z := Dlin f z (0, 1)
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

def inlet (x : Sp) : Carrier →ₗ[ℝ] (ℝ → Ten ℝ) where
  toFun f t := f (x, t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem twirl_deriv {f : Carrier} {x t} (hf : DifferentiableAt ℝ f (x, t)) :
    HasDerivAt (inlet x f) (twirl f (x, t)) t := by
  have h : HasFDerivAt f (Dlin f (x, t)) ((fun u => (x, u)) t) := by
    rw [Dlin_eq hf]; exact hf.hasFDerivAt
  exact h.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

def system (d : Deck) (S : Screen) (r : Rig) : Cargo →ₗ[ℝ] Defect where
  toFun x :=
    (fun z => r.wave (x.1, x.2.g) z.1 + twirl (d.breeze S x.2.amp) z,
      d.drift S x.2.φ + (r.rise S) x.2.g)
  map_add' x y := by
    dsimp only [Prod.fst_add, Prod.snd_add, Rep.g, Rep.φ, Rep.amp]
    rw [← Prod.mk_add_mk, map_add, map_add, map_add, map_add, map_add]
    exact Prod.ext (funext fun _ => add_add_add_comm ..) (add_add_add_comm ..)
  map_smul' s x := by
    dsimp only [Prod.smul_fst, Prod.smul_snd, Rep.g, Rep.φ, Rep.amp, RingHom.id_apply]
    rw [← Prod.smul_mk, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add]
    exact Prod.ext (funext fun _ => (smul_add s _ _).symm) rfl

/-- Inputs for model solving. -/
structure Rigged (d : Deck) (ω : Scale) (S : Hy Screen) (r : Rig) (q b : ℕ) : Prop where
  crew : d.Crew ω S q b
  potential {k : ℕ} {flag : Prop} (room : k + 30 ≤ q) :
    Signal flag d.active d.jump k S.w (S.potential d)
  ray {k : ℕ} {flag : Prop} (room : k + 30 ≤ q) :
    Signal flag d.active d.jump k S.w (S.ray d)
  tilt {k : ℕ} {flag : Prop} (room : k + 30 ≤ q) :
    Signal flag d.active d.jump k S.pw' (r.tilt S)
  wave {f η} (h : ∀ x ∈ d.active, ContDiffAt ℝ 2 f x) :
    EqOn (r.wave (η, f)) (d.dF d.ξ d.u (Ground.curry f) η).uncurry d.active
  wave_voice {flag : Prop} {A : Set Sp} {k : ℕ} {a : Hy ℝ} {f : Hy TenField}
    (ha : d.Boxed A) (room : k + 30 ≤ q) (hf : Voice flag A d.jump (k+2) a f)
    {η : Hy Dial} (cost : η ≲g[slotsGauge] a) (valid : flag → Ev (d.setup.Valid d.P η)) :
    Voice flag A d.jump k a (r.wave (η, f))
  hit_row {f g} (h : EqOn f g d.row) : EqOn (r.hit f) (r.hit g) d.row

/-- Gain input: the discrepancy between the model applied to an
increment and the change in actual WKB bill. -/
def surcharge (d : Deck) (S : Screen) (r : Rig) (K : ℝ) (x y : Cargo) : Defect :=
  d.system S r y - (d.bill K (x+y) - d.bill K x)

def Improves (d : Deck) (ω : Scale) (S : Hy Screen) (r : Rig) (q : ℕ) :=
  ∀ {x y : Hy Cargo} {j : ℕ} {A : Set Sp} {flag : Prop} {μ : Hy ℝ},
    d.Boxed A → j + loss ≤ q → μ ≲ β ω →
    d.Packed S flag A (j+loss) (β ω) (x - d.calm S) →
    d.Packed S flag A (j+loss) μ y →
    Purse S A j (χ ω * μ) (β ω * μ) (d.surcharge S r ω.K x y)

/-- Environment at an evaluated representative. -/
abbrev air (d : Deck) (K : ℝ) (x : Cargo) :=
  (d.env x.1 (Ground.curry (x.2.eval K))).uncurry

theorem bill_del (d : Deck) (K : ℝ) (x : Cargo) (z) :
    (d.bill K x).1 z = Reduced.qform.del 1 K⁻¹ (d.air K x z.1)
      (WJ.j2 x.2.g z.1) (jCov x.2.φ z.1) (jFast x.2.amp z) :=
  rfl

theorem bill_eik (d : Deck) (K : ℝ) (x : Cargo) (z) :
    (d.bill K x).2 z = symb (Reduced.qform.a (d.air K x z, x.2.g z)) (jCov x.2.φ z).1 :=
  rfl

theorem Firm.constant_air [CableAPI] (hd : d.Firm q b) {z} (hz : z ∈ d.collar) (K) (x : Cargo) :
    d.air K x z = (d.env d.ξ d.u).uncurry z := by
  have hm : sp z ∈ cube := mem_cube.mpr (Walk.narrow hd.radius hz.1.1).le
  exact (hd.cable.env_collar _ _ hm (.inr hz.2)).trans
    (hd.cable.env_collar _ _ hm (.inr hz.2)).symm

theorem Firm.local_air [CableAPI] (hd : d.Firm q b) {z} (hz : z ∈ d.collar) (K) (x y : Cargo) :
    d.air K x z = d.air K y z :=
  (hd.constant_air hz K x).trans (hd.constant_air hz K y).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
