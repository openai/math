module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabWorkshopBoxAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# The reset inverse

For pure para periodic evolution. The reset operator has been modified by
a smoothing term on each period, using the state at the seam. The
monodromy then has a high-pass applied at each seam, working on the
whole state space and preserving vanishing in the inner chamber. One is thus
positioned to apply renewal estimates on powers.

Here are consequences of such bounds when they are exponentially decaying.
In particular we can solve the reset equation, and obtain estimates and
regularity upgrades. Since the modification is smoothing, one gets estimates
for the original equation too, given control of the solution at low regularity.

Positive time vs all time: our inverse lives on the whole time line, working
throughout on **bounded** data. One can also specify, for instance, that the
data be periodic.

* `Drum.Response`: global solution of the reset equation (defined in Drum).
* `Drum.Stops`, `Fades`: a negative-growth-rate estimate for the powers.
* `Drum.Price`: price for estimates within one period (regardless of decay).
* `Drum.Ensemble`: box-compatible drum settings.
* `ResponseAPI`: price, estimates, inverse.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

namespace Drum

/-- Set of times consisting of one or more consecutive periods.
We take either all-time or finite endpoints. -/
def Block (D : Drum) (T : Set ℝ) : Prop :=
  T = univ ∨ ∃ i j : ℤ, i < j ∧ T = Icc (i * D.period) (j * D.period)

section

variable (D : Drum) (l : Machine I) (c : Shop)

/-- The reset equation on the slab [0,period]. -/
structure Episode (s : ℝ) (f u : Ground (I → ℝ)) : Prop where
  wave : (Wave s D.slab).mem u
  fits : c.FitsOn D.slab u
  smooth : u.Class 2 D.slab
  eqn : ∀ t ∈ D.slab, EqOn (D.reset l c u t) (f t) c.out

def Fades (t s : ℝ) : Prop :=
  ∃ α < 0, ∃ C, D.Decay l c t s α C

/-- Some decay from level r, enough for uniqueness. -/
def Stops (r : ℝ) : Prop :=
  ∃ q, D.Fades l c r q

/-- A purported linear solver at level r.
It will give solutions when solutions exist there; then it gives any solution
if uniqueness is known at this level. -/
irreducible_def respond (r : ℝ) : Ground (I → ℝ) →ₗ[ℝ] Ground (I → ℝ) :=
  chooseLin (D.Response l c r)

/-- Uniform estimates, one phase space level s. -/
structure Price (s C : ℝ) : Prop where
  pos : 0 < C
  cycle {x A} : c.state s 0 x A → c.state s 0 (l.cycle c 0 D.period x) (C * A)
  low {x A} : c.state 20 0 x A →
    c.state s 0 (D.low c (E := I → ℝ) x) (C * A)
  step {x A} : c.state s 0 x A → c.state s 0 (D.step l c x) (C * A)
  portrait {T u A} : D.Block T → Wave 20 T u A →
    c.erase.force s T (D.portrait l c u) (C * A)
  B {x A} : Phase.gauge 20 x A → c.erase.force s D.slab (D.B l c x) (C * A)
  gap {f u A} : D.Episode l c 20 f u → c.erase.force s D.slab f A →
    c.state s 0 (u.pair D.period - D.step l c (u.pair 0)) (C * A)
  wave {f u A A'} : D.Episode l c 20 f u → c.erase.force s D.slab f A →
    Phase.gauge s (u.pair 0) A' → Wave s D.slab u (C * (A + A'))

end

/-- Box of drum settings. -/
structure Ensemble (b : Budget) (Q : Hy Box) (D : Hy Drum) (l : HC (Machine I))
    (c : Hy Shop) : Prop where
  mild (S : Hy (Finset ℕ)) : Ev (S ⊆ Q.axes) → Mild b D (vertex S l) c
  sync : Machine.Sync b Q l c univ

end Drum

open Drum in
class ResponseAPI : Prop where
  /-- Identification on one slab. Includes right endpoint. -/
  portrait_slab {I : Type} [Fintype I] {D : Drum} {l : Machine I} {c : Shop}
      (h : D.Open l c) {u : Ground (I → ℝ)} (hu : (Wave 20 D.slab).mem u) :
    EqOn (D.portrait l c u) (D.B l c (u.pair 0)) D.slab

  portrait_safe {I : Type} [Fintype I] {D : Drum} {l : Machine I} {c : Shop}
      (h : D.Open l c) {T : Set ℝ} {u : Ground (I → ℝ)} (ht : D.Block T)
      (hu : (Wave 20 T).mem u) (hf : c.FitsOn T u) :
    ∀ t ∈ T, c.Safe t (D.portrait l c u t)

  B_safe {I : Type} [Fintype I] {D : Drum} {l : Machine I} {c : Shop}
      (h : D.Open l c) {x : Phase (I → ℝ)} (hx : (c.state 20 0).mem x) :
    ∀ t ∈ D.slab, c.Safe t (D.B l c x t)

  advance_portrait {I : Type} [Fintype I] {D : Drum} (l : Machine I) (c : Shop)
      (hp : 0 < D.period) {u : Ground (I → ℝ)} (hu : u.Class 1 univ) (i : ℤ) :
    advance (i * D.period) (D.portrait l c u) =
      D.portrait l c (advance (i * D.period) u)

  endpoint {I : Type} [Fintype I] {D : Drum} {l : Machine I} {c : Shop}
      (h : D.Open l c) {f u : Ground (I → ℝ)} (hu : D.Episode l c 20 f u) :
    u.pair D.period = D.step l c (u.pair 0) +
      Ground.trace D.period (l.solve c 0 D.period (0, f))

  price_exists {I : Type} [Fintype I] {D : Drum} {l : Machine I} {c : Shop}
      (h : D.Open l c) {s : ℝ} (hs : 20 ≤ s) :
    ∃ C, D.Price l c s C

  exists_response {I : Type} [Fintype I] {D : Drum} {l : Machine I} {c : Shop}
      (h : D.Open l c) {s t : ℝ} (hs : 20 ≤ s) (ht : s ≤ t)
      (hd : D.Fades l c t s)
      {f : Ground (I → ℝ)} (hf : (c.force t univ).mem f) :
    ∃ u, D.Response l c s f u

  /-- Estimate, also upgrading to level s. -/
  wave {I : Type} [Fintype I] {D : Drum} {l : Machine I} {c : Shop}
      (h : D.Open l c) {r s t α C C' K : ℝ}
      (hr : 20 ≤ r) (hs : 20 ≤ s) (ht : s ≤ t)
      (h₀ : D.Stops l c r)
      (hd : D.Decay l c t s α K) (hα : α < 0)
      (hC : D.Price l c s C) (hC' : D.Price l c t C')
      {f u : Ground (I → ℝ)} {A : ℝ}
      (hu : D.Response l c r f u)
      (hf : c.erase.force t univ f A) :
    Wave s univ u ((C * (1 + K * C' / (1 - Real.exp (α * D.period)))) * A)

  unique {I : Type} [Fintype I] {D : Drum} {l : Machine I} {c : Shop}
      (h : D.Open l c) {r : ℝ} (hr : 20 ≤ r) (h₀ : D.Stops l c r)
      {f u v : Ground (I → ℝ)}
      (hu : D.Response l c r f u) (hv : D.Response l c r f v) :
    u = v

  price {I : Type} [Fintype I] {b : Budget} {D : Hy Drum} {l : Hy (Machine I)} {c : Hy Shop}
      (h : Mild b D l c) {s : ℝ} (hs : 20 ≤ s) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (D.Price l c s C)

  B_box {I : Type} [Fintype I] {b : Budget} {Q : Hy Box} {D : Hy Drum}
      {l : HC (Machine I)} {c : Hy Shop} (h : Ensemble b Q D l c)
      {j n : ℕ} (hn : Ev (Q.dim ≤ n))
      (hl : l.lc ≲g[b, (WS 20 j D.slab).box Q] 1)
      {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {A : Hy ℝ} {x : HC (Phase (I → ℝ))}
      (hx : GBound R ((Phase.gauge 20).box Q) x A)
      (s : ℝ) :
    GBound R ((c.erase.force s D.slab).box Q) (D.B l c x) A ∧
    GBound R ((WS s j D.slab).box Q) (D.B l c x) A

  portrait_box {I : Type} [Fintype I] {b : Budget} {Q : Hy Box} {D : Hy Drum}
      {l : HC (Machine I)} {c : Hy Shop} (h : Ensemble b Q D l c)
      {j n : ℕ} (hn : Ev (Q.dim ≤ n))
      (hl : l.lc ≲g[b, (WS 20 j D.slab).box Q] 1)
      {T : Hy (Set ℝ)} (ht : Ev (D.Block T))
      {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {A : Hy ℝ} {u : HC (Ground (I → ℝ))}
      (hu : GBound R ((Wave 20 T).box Q) u A)
      (s : ℝ) :
    GBound R ((c.erase.force s T).box Q) (D.portrait l c u) A ∧
    GBound R ((WS s j T).box Q) (D.portrait l c u) A

  /-- Top difference satisfies an equation on the initial vertex. -/
  rim {I : Type} [Fintype I] {b : Budget} {Q : Hy Box} {D : Hy Drum}
      {l : HC (Machine I)} {c : Hy Shop} (h : Ensemble b Q D l c)
      {n : ℕ} (hn : Ev (Q.dim ≤ n)) {t : ℝ} (ht : 20 ≤ t)
      {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {A : Hy ℝ} {f u : HC (Ground (I → ℝ))}
      (hu : Ev (Q.At (D.Response l c 20 f u)))
      (hw : Rim R Q (Wave (t + 1) univ) u A)
      (hf : GBound R (c.erase.force t univ) (Q.coeff Q.axes f) A) :
    ∃ g : Hy (Ground (I → ℝ)), GBound R (c.erase.force t univ) g A ∧
      Ev (D.Response (vertex ∅ l) c 20 g (Q.coeff Q.axes u))

namespace Drum

variable {r r' s t : ℝ}

section

variable {D : Drum} {l : Machine I} {c : Shop} {C C' : ℝ}
  {u v f g : Ground (I → ℝ)}

theorem block_univ : D.Block univ := Or.inl rfl

theorem block_slab : D.Block D.slab :=
  Or.inr ⟨0, 1, by decide, by simp [slab]⟩

theorem block_nat {n : ℕ} (hn : 0 < n) : D.Block (Icc 0 (n * D.period)) :=
  Or.inr ⟨0, n, by exact_mod_cast hn, by simp⟩

theorem Fades.weaken {t' s' : ℝ} (h : D.Fades l c t s) (ht : t ≤ t') (hs : s' ≤ s) :
    D.Fades l c t' s' := by
  obtain ⟨α, hα, K, h⟩ := h
  exact ⟨α, hα, K, h.weaken ht hs⟩

theorem Fades.stops (h : D.Fades l c t s) : D.Stops l c t := ⟨_, h⟩

theorem Stops.weaken (h : D.Stops l c r) (hr : r ≤ r') :
    D.Stops l c r' := h.imp fun _ h => h.weaken hr le_rfl

theorem Price.mono (h : D.Price l c s C) (hC : C ≤ C') : D.Price l c s C' where
  pos := h.pos.trans_le hC
  cycle hx := Shop.state_valid.mono (h.cycle hx)
    (mul_le_mul_of_nonneg_right hC (Shop.state_valid.nonneg hx))
  step hx := Shop.state_valid.mono (h.step hx)
    (mul_le_mul_of_nonneg_right hC (Shop.state_valid.nonneg hx))
  low hx := Shop.state_valid.mono (h.low hx)
    (mul_le_mul_of_nonneg_right hC (Shop.state_valid.nonneg hx))
  portrait ht hu := Shop.force_valid.mono (h.portrait ht hu)
    (mul_le_mul_of_nonneg_right hC hu.nonneg)
  B hx := Shop.force_valid.mono (h.B hx)
    (mul_le_mul_of_nonneg_right hC (Phase.gauge_valid.nonneg hx))
  gap hu hf := Shop.state_valid.mono (h.gap hu hf)
    (mul_le_mul_of_nonneg_right hC (Shop.force_valid.nonneg hf))
  wave hu hf hx := Wave_valid.mono (h.wave hu hf hx)
    (mul_le_mul_of_nonneg_right hC
      (add_nonneg (Shop.force_valid.nonneg hf) (Phase.gauge_valid.nonneg hx)))

theorem Episode.of_le (hu : D.Episode l c r f u) (hr : r' ≤ r) :
    D.Episode l c r' f u :=
  { hu with wave := Wave_mem_of_le hu.wave hr }

theorem response_iff :
    D.Response l c r f u ↔ l.Sol c r univ (f + D.portrait l c u) u := by
  constructor
  · intro hu
    refine ⟨hu.wave, hu.fits, hu.smooth, fun t _ _ hx => sub_eq_iff_eq_add.mp ?_⟩
    exact hu.eqn t hx
  · intro hu
    refine ⟨hu.wave, hu.fits, hu.smooth, fun t _ hx => ?_⟩
    exact sub_eq_iff_eq_add.mpr (hu.eqn t trivial hx)

theorem episode_iff :
    D.Episode l c r f u ↔ l.Sol c r D.slab (f + D.portrait l c u) u := by
  constructor
  · intro hu
    refine ⟨hu.wave, hu.fits, hu.smooth, fun t ht _ hx => sub_eq_iff_eq_add.mp ?_⟩
    exact hu.eqn t ht hx
  · intro hu
    refine ⟨hu.wave, hu.fits, hu.smooth, fun t ht _ hx => ?_⟩
    exact sub_eq_iff_eq_add.mpr (hu.eqn t ht hx)

namespace Response

theorem sol (hu : D.Response l c r f u) : l.Sol c r univ (f + D.portrait l c u) u :=
  response_iff.mp hu

theorem of_sol (hu : l.Sol c r univ f u) (D : Drum) :
    D.Response l c r (f - D.portrait l c u) u := by
  rwa [response_iff, sub_add_cancel]

theorem of_le (hu : D.Response l c r f u) (hr : r' ≤ r) : D.Response l c r' f u :=
  { hu with wave := Wave_mem_of_le hu.wave hr }

theorem erase (hu : D.Response l c r f u) : D.Response l c.erase r f u :=
  ⟨hu.wave, hu.fits.erase, hu.smooth, hu.eqn⟩

theorem episode (hu : D.Response l c r f u) : D.Episode l c r f u :=
  episode_iff.mpr (hu.sol.mono (subset_univ _))

theorem congr_force (hu : D.Response l c r f u) (he : ∀ t, EqOn (f t) (g t) c.out) :
    D.Response l c r g u :=
  { hu with eqn := fun t => (hu.eqn t).trans (he t) }

theorem zero : D.Response l c r 0 0 := by
  rw [response_iff, map_zero, add_zero]
  exact Machine.Sol.zero

theorem add (hu : D.Response l c r f u) (hv : D.Response l c r g v) :
    D.Response l c r (f + g) (u + v) := by
  rw [response_iff, map_add, add_add_add_comm]
  exact hu.sol.add hv.sol

theorem sub (hu : D.Response l c r f u) (hv : D.Response l c r g v) :
    D.Response l c r (f - g) (u - v) := by
  rw [response_iff, map_sub, sub_add_sub_comm]
  exact hu.sol.sub hv.sol

theorem smul (hu : D.Response l c r f u) (a : ℝ) :
    D.Response l c r (a • f) (a • u) := by
  rw [response_iff, map_smul, ← smul_add]
  exact hu.sol.smul a

theorem respond (hu : D.Response l c r f u) :
    D.Response l c r f (D.respond l c r f) := by
  rw [respond_def]
  exact chooseLin_spec (R := D.Response l c r) zero
    (fun _ _ _ _ h h' => h.add h') (fun a _ _ h => h.smul a) f u hu

end Response

/-! ## Ordinary theory -/

variable [ResponseAPI]

namespace Open

variable (h : D.Open l c)
include h

theorem price (hs : 20 ≤ s) : ∃ C, D.Price l c s C :=
  ResponseAPI.price_exists h hs

theorem portrait_forceErase {T : Set ℝ} (s : ℝ) (ht : D.Block T)
    (hu : (Wave 20 T).mem u) :
    (c.erase.force s T).mem (D.portrait l c u) := by
  obtain ⟨_, hp⟩ := h.price (le_max_left 20 s)
  obtain ⟨_, hu⟩ := hu
  exact ⟨_, Shop.force_of_le (hp.portrait ht hu) (le_max_right ..)⟩

theorem portrait_force {T : Set ℝ} (s : ℝ) (ht : D.Block T)
    (hu : (Wave 20 T).mem u) (hf : c.FitsOn T u) :
    (c.force s T).mem (D.portrait l c u) := by
  obtain ⟨_, hp⟩ := h.portrait_forceErase s ht hu
  exact ⟨_, ResponseAPI.portrait_safe h ht hu hf, hp.cont, hp.ws⟩

theorem B_force (s : ℝ) {x : Phase (I → ℝ)} (hx : (c.state 20 0).mem x) :
    (c.force s D.slab).mem (D.B l c x) := by
  obtain ⟨_, hp⟩ := h.price (le_max_left 20 s)
  obtain ⟨_, hx'⟩ := (Shop.state_mem.mp hx).2
  have hy := Shop.force_of_le (hp.B hx') (le_max_right ..)
  exact ⟨_, ResponseAPI.B_safe h hx, hy.cont, hy.ws⟩

theorem exists_response (hs : 20 ≤ s) (ht : s ≤ t)
    (hd : D.Fades l c t s) (hf : (c.force t univ).mem f) :
    ∃ u, D.Response l c s f u :=
  ResponseAPI.exists_response h hs ht hd hf

theorem respond (hs : 20 ≤ s) (ht : s ≤ t)
    (hd : D.Fades l c t s) (hf : (c.force t univ).mem f) :
    D.Response l c s f (D.respond l c s f) := by
  obtain ⟨_, hu⟩ := h.exists_response hs ht hd hf
  exact hu.respond

theorem unique (hr : 20 ≤ r) (h₀ : D.Stops l c r)
    (hu : D.Response l c r f u) (hv : D.Response l c r f v) :
    u = v :=
  ResponseAPI.unique h hr h₀ hu hv

theorem respond_eq (hr : 20 ≤ r) (h₀ : D.Stops l c r) (hu : D.Response l c r f u) :
    D.respond l c r f = u :=
  h.unique hr h₀ hu.respond hu

theorem upgrade (hr : 20 ≤ r) (hs : 20 ≤ s) (ht : s ≤ t)
    (h₀ : D.Stops l c r) (hd : D.Fades l c t s)
    (hu : D.Response l c r f u) (hf : (c.erase.force t univ).mem f) :
    D.Response l c s f u := by
  obtain ⟨_, hC⟩ := h.price hs
  obtain ⟨_, hC'⟩ := h.price (hs.trans ht)
  obtain ⟨_, hα, _, hd⟩ := hd
  obtain ⟨_, hf⟩ := hf
  exact { hu with wave := ⟨_, ResponseAPI.wave h hr hs ht h₀ hd hα hC hC' hu hf⟩ }

/-- Regularity restoration for the original machine. -/
theorem restore (hr : 20 ≤ r) (hs : 20 ≤ s) (ht : s ≤ t)
    (h₀ : D.Stops l c r) (hd : D.Fades l c t s)
    (hu : l.Sol c r univ f u) (hf : (c.erase.force t univ).mem f) :
    l.Sol c s univ f u := by
  have hp := h.portrait_forceErase t block_univ (hu.of_le hr).wave
  have hw := h.upgrade hr hs ht h₀ hd (Response.of_sol hu D) (Shop.force_valid.sub_mem hf hp)
  exact { hu with wave := hw.wave }

variable [RunAPI]

theorem advance_many (hu : D.Response l c r f u) (i : ℤ) :
    D.Response l c r (advance (i * D.period) f) (advance (i * D.period) u) := by
  rw [response_iff, ← ResponseAPI.advance_portrait l c h.positive hu.sol.class_one i]
  exact hu.sol.advance_period h.ready (h.period.int_mul i) (h.period_shop.int_mul i)
    (mapsTo_univ ..) h.ready.window_univ

theorem advance_period (hu : D.Response l c r f u) :
    D.Response l c r (advance D.period f) (advance D.period u) := by
  simpa using h.advance_many hu 1

theorem periodic (hr : 20 ≤ r) (h₀ : D.Stops l c r)
    (hu : D.Response l c r f u) (hf : Function.Periodic f D.period) :
    Function.Periodic u D.period := by
  have hv := h.advance_period hu
  rw [show advance D.period f = f from funext hf] at hv
  exact congrFun (h.unique hr h₀ hv hu)

/-- In particular for complexified response. -/
theorem twist (hr : 20 ≤ r) (h₀ : D.Stops l c r)
    {U F : ℂ → Ground (I → ℝ)}
    (hu : ∀ w, D.Response l c r (F w) (U w)) {z : ℂ}
    (hf : ∀ w t, F w (t + D.period) = F (w * z) t) :
    ∀ w t, U w (t + D.period) = U (w * z) t := by
  intro w
  have hv := h.advance_period (hu w)
  rw [show advance D.period (F w) = F (w * z) from funext (hf w)] at hv
  exact congrFun (h.unique hr h₀ hv (hu _))

end Open

end

/-! ## Budget estimates -/

variable {b : Budget} {D : Hy Drum} {c : Hy Shop} {R : Hy ℝ → Hy ℝ → Prop}
  {A : Hy ℝ} {T : Hy (Set ℝ)} {Q : Hy Box}

section

variable {l : Hy (Machine I)}

theorem Chill.fades (h : Chill b D l c t s) : Ev (D.Fades l c t s) := by
  obtain ⟨α, hα, _, _, h⟩ := h
  filter_upwards [h] with _ h using ⟨α, hα, _, h⟩

theorem Chill.stops (h : Chill b D l c t s) : Ev (D.Stops l c t) :=
  h.fades.mono fun h => h.stops

theorem Mild.ensemble (h : Mild b D l c) (Q : Hy Box) : Ensemble b Q D l c :=
  ⟨fun _ _ => h, h.gentle.sync Q⟩

variable [ResponseAPI] {f u : Hy (Ground (I → ℝ))}

namespace Mild

theorem price (h : Mild b D l c) (hs : 20 ≤ s) : ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (D.Price l c s C) :=
  ResponseAPI.price h hs

theorem price_base (h : Mild .base D l c) (hs : 20 ≤ s) : ∃ C : ℝ, Ev (D.Price l c s C) := by
  obtain ⟨_, hc, he⟩ := h.price hs
  obtain ⟨C, hc⟩ := bound_one_iff.mp (Budget.bound_base.mp hc)
  refine ⟨C, ?_⟩
  filter_upwards [hc, he] with _ hc he using he.mono ((le_abs_self _).trans hc)

theorem respond (h : Mild b D l c) (hs : 20 ≤ s) (ht : s ≤ t)
    (hd : Chill b D l c t s) (hf : Ev ((c.force t univ).mem f)) :
    Ev (D.Response l c s f (D.respond l c s f)) := by
  filter_upwards [h.operates, hd.fades, hf] with _ h hd hf
  exact h.respond hs ht hd hf

variable [GRel R b]

theorem portrait (h : Mild b D l c) (ht : Ev (D.Block T))
    (hu : GBound R (Wave 20 T) u A) (s : ℝ) :
    GBound R (c.erase.force s T) (D.portrait l c u) A := by
  obtain ⟨C, hc, hC⟩ := h.price (le_max_left 20 s)
  obtain ⟨B, hu, hb⟩ := hu
  refine ⟨C * B, ?_, by simpa only [one_mul] using GRel.mul_right hc hb⟩
  filter_upwards [ht, hC, hu] with _ ht hC hu
  exact Shop.force_of_le (hC.portrait ht hu) (le_max_right ..)

theorem wave (h : Mild b D l c)
    (hr : 20 ≤ r) (hs : 20 ≤ s) (ht : s ≤ t)
    (h₀ : Ev (D.Stops l c r)) (hd : Chill b D l c t s)
    (hu : Ev (D.Response l c r f u)) (hf : GBound R (c.erase.force t univ) f A) :
    GBound R (Wave s univ) u A := by
  obtain ⟨α, hα, K, hk, hd⟩ := hd
  obtain ⟨C, hc, hC⟩ := h.price hs
  obtain ⟨C', hc', hC'⟩ := h.price (hs.trans ht)
  obtain ⟨P, hP⟩ := h.period
  obtain ⟨B, hf, hb⟩ := hf
  have he : (C * (1 + K * C' / (1 - Real.exp (α * P)))) ≲[b] 1 := by
    have he' : K * C' / (1 - Real.exp (α * P)) ≲[b] 1 := by
      simpa only [div_eq_mul_inv, mul_one] using
        (hk.mul hc').mul (b.of_bound (.const (1 - Real.exp (α * P))⁻¹))
    simpa only [mul_one] using hc.mul ((b.of_bound (.const 1)).add he')
  refine ⟨(C * (1 + K * C' / (1 - Real.exp (α * P)))) * B, ?_,
    by simpa only [one_mul] using GRel.mul_right he hb⟩
  filter_upwards [h.operates, hP, h₀, hd, hC, hC', hu, hf] with _ h hP h₀ hd hC hC' hu hf
  rw [← hP]
  exact ResponseAPI.wave h hr hs ht h₀ hd hα hC hC' hu hf

theorem restore (h : Mild b D l c)
    (hr : 20 ≤ r) (hs : 20 ≤ s) (ht : s ≤ t)
    (h₀ : Ev (D.Stops l c r)) (hd : Chill b D l c t s)
    (hu : Ev (l.Sol c r univ f u)) (hw : GBound R (Wave 20 univ) u A)
    (hf : GBound R (c.erase.force t univ) f A) :
    GBound R (Wave s univ) u A := by
  apply h.wave (f := f - D.portrait l c u) hr hs ht h₀ hd
  · filter_upwards [hu] with _ hu using Response.of_sol hu D
  · exact EvValid.sub (.of_forall Shop.force_valid) hf (h.portrait (.of_forall block_univ) hw t)

theorem portrait_ws (h : Mild b D l c) {j : ℕ}
    (hl : l.lc ≲g[b, WS 20 j D.slab] 1) (ht : Ev (D.Block T))
    (hu : GBound R (Wave 20 T) u A) (s : ℝ) :
    GBound R (WS s j T) (D.portrait l c u) A := by
  let Q : Box := default
  exact GBound.of_const_box (ResponseAPI.portrait_box (h.ensemble Q) (.of_forall le_rfl)
    (hl.const_box (.of_forall WS_valid) Q) ht (hu.const_box (.of_forall Wave_valid) Q) s).2

theorem B_ws (h : Mild b D l c) {j : ℕ} {x : Hy (Phase (I → ℝ))}
    (hl : l.lc ≲g[b, WS 20 j D.slab] 1) (hx : GBound R (Phase.gauge 20) x A) (s : ℝ) :
    GBound R (WS s j D.slab) (D.B l c x) A := by
  let Q : Box := default
  exact GBound.of_const_box (ResponseAPI.B_box (h.ensemble Q) (.of_forall le_rfl)
    (hl.const_box (.of_forall WS_valid) Q) (hx.const_box (.of_forall Phase.gauge_valid) Q) s).2

end Mild

omit [ResponseAPI] in
private theorem wave_coeff_mem {Q : Box} {u : Cu (Ground (I → ℝ))}
    (h : Q.At ((Wave r univ).mem u)) :
    (Wave r univ).mem (Q.coeff Q.axes u) :=
  Q.coeff_closed _ Wave_valid.zero_mem (fun hx hy => Wave_valid.add_mem hx hy)
    (fun a _ hx => Wave_valid.smul_mem a hx) h

end

/-! ## Mixed differences -/

variable {l : HC (Machine I)} {f u : HC (Ground (I → ℝ))} {n : ℕ}

theorem Mild.restore_rim [ResponseAPI] [BoxAPI] [GRel R b]
    (h : Mild b D (vertex ∅ l) c) (hn : Ev (Q.dim ≤ n))
    (hr : 20 ≤ r) (hs : 20 ≤ s) (ht : s ≤ t)
    (h₀ : Ev (D.Stops (vertex ∅ l) c r)) (hd : Chill b D (vertex ∅ l) c t s)
    (hy : Machine.SyncAt b Q l c (t - 1) univ) (hrd : Machine.Fleet Q l c univ)
    (hu : Ev (Q.At (l.Sol c r univ f u)))
    (hw : Rim R Q (Wave (t + 1) univ) u A)
    (hw₀ : GBound R (Wave 20 univ) (Q.coeff Q.axes u) A)
    (hf : GBound R (c.erase.force t univ) (Q.coeff Q.axes f) A) :
    GBound R ((Wave s univ).box Q) u A := by
  obtain ⟨g, hg, he⟩ := BoxAPI.rim hy hrd (hs.trans ht) (.of_forall .univ) hn
    (by filter_upwards [hu] with _ h _ hv using (h hv).of_le hr) hw hf
  have hst : s ≤ t + 1 := ht.trans (le_add_of_nonneg_right zero_le_one)
  have hw' : Rim R Q (Wave s univ) u A := hw.map (.of_forall fun _ _ h => Wave_of_le h hst)
  apply hw'.finish (.of_forall Wave_valid)
  refine h.restore hr hs ht h₀ hd ?_ hw₀ hg
  filter_upwards [hu, he] with _ hu he
  exact { he with wave := wave_coeff_mem (fun _ hv => (hu hv).wave) }

namespace Ensemble

theorem mono (h : Ensemble b Q D l c) {b' : Budget} (hb : b ≤ b') :
    Ensemble b' Q D l c :=
  ⟨fun S hS => (h.mild S hS).mono hb, h.sync.mono hb⟩

theorem erase (h : Ensemble b Q D l c) : Ensemble b Q D l c.erase :=
  ⟨fun S hS => (h.mild S hS).erase, h.sync.erase⟩

theorem pull (h : Ensemble b Q D l c) {Q' : Hy Box} {F : Hy Face}
    (hf : Ev (F.Fits Q' Q)) : Ensemble b Q' D (F.pull l) c :=
  ⟨fun S _ => h.mild (F.map S) (by filter_upwards [hf] with _ hf using hf.map _), h.sync.pull hf⟩

theorem operates (h : Ensemble b Q D l c) : Ev (Q.At (D.Open l c)) :=
  ev_at.mpr fun S hS => (h.mild S hS).operates

theorem fleet (h : Ensemble b Q D l c) : Machine.Fleet Q l c univ where
  ready := by filter_upwards [h.operates] with _ h _ hv using (h hv).ready
  window := by filter_upwards [h.operates] with _ h _ hv using (h hv).ready.window_univ

theorem planned (h : Ensemble b Q D l c) :
    Machine.Planned b Q l c Machine.threshold 0 D.period :=
  fun S hS => (h.mild S hS).plan

theorem lc (h : Ensemble b Q D l c) :
    l.lc ≲g[b, (WS 20 0 D.slab).box Q] 1 :=
  (h.sync.restrict (T' := D.slab) (Ev.of_forall (fun _ => trivial))).lc

private theorem safe_force {c : Shop} {Q : Box} {T : Set ℝ} {f : Cu (Ground (I → ℝ))}
    {A : ℝ} (hf : (c.erase.force s T).box Q f A)
    (hs : Q.At (∀ t ∈ T, c.Safe t (f t))) :
    (c.force s T).box Q f A := by
  intro F hF
  refine ⟨fun t ht => ?_, (hf F hF).cont, (hf F hF).ws⟩
  exact Q.coeff_closed (fun u : Ground (I → ℝ) => c.Safe t (u t)) Shop.safe_zero
    (fun hx hy => hx.add hy) (fun a _ hx => hx.smul a)
    (fun _ _ => hF.pull hs t ht)

variable [ResponseAPI] [GRel R b]

theorem portrait (h : Ensemble b Q D l c)
    (hn : Ev (Q.dim ≤ n)) (ht : Ev (D.Block T)) (hu : GBound R ((Wave 20 T).box Q) u A)
    (s : ℝ) :
    GBound R ((c.erase.force s T).box Q) (D.portrait l c u) A :=
  (ResponseAPI.portrait_box h hn h.lc ht hu s).1

theorem portrait_force (h : Ensemble b Q D l c)
    (hn : Ev (Q.dim ≤ n)) (ht : Ev (D.Block T)) (hu : GBound R ((Wave 20 T).box Q) u A)
    (hf : Ev (Q.At (c.FitsOn T u))) (s : ℝ) :
    GBound R ((c.force s T).box Q) (D.portrait l c u) A :=
  (h.portrait hn ht hu s).map (by
    filter_upwards [h.operates, ht, hu.mem, hf] with _ h ht hu hf _ hp
    obtain ⟨_, hu⟩ := hu
    exact safe_force hp (fun _ hv =>
      ResponseAPI.portrait_safe (h hv) ht ⟨_, Gauge.box_vertex hu hv⟩ (hf hv)))

theorem B_force (h : Ensemble b Q D l c)
    (hn : Ev (Q.dim ≤ n)) {x : HC (Phase (I → ℝ))}
    (hx : GBound R ((c.state 20 0).box Q) x A) (s : ℝ) :
    GBound R ((c.force s D.slab).box Q) (D.B l c x) A := by
  have hx' : GBound R ((Phase.gauge 20).box Q) x A :=
    hx.map (.of_forall fun _ h F hF => (h F hF).2)
  apply (ResponseAPI.B_box h hn h.lc hx' s).1.map
  filter_upwards [h.operates, hx.mem] with _ h hx _ hb
  obtain ⟨_, hx⟩ := hx
  exact safe_force hb (fun _ hv => ResponseAPI.B_safe (h hv) ⟨_, Gauge.box_vertex hx hv⟩)

theorem wave_rim (h : Ensemble b Q D l c)
    (hn : Ev (Q.dim ≤ n))
    (hr : 20 ≤ r) (hs : 20 ≤ s) (ht : s ≤ t)
    (h₀ : Ev (D.Stops (vertex ∅ l) c r)) (hd : Chill b D (vertex ∅ l) c t s)
    (hu : Ev (Q.At (D.Response l c r f u)))
    (hw : Rim R Q (Wave (t + 1) univ) u A)
    (hf : GBound R (c.erase.force t univ) (Q.coeff Q.axes f) A) :
    GBound R ((Wave s univ).box Q) u A := by
  obtain ⟨g, hg, he⟩ := ResponseAPI.rim h hn (hs.trans ht)
    (by filter_upwards [hu] with _ h _ hv using (h hv).of_le hr) hw hf
  have hst : s ≤ t + 1 := ht.trans (le_add_of_nonneg_right zero_le_one)
  have hw' : Rim R Q (Wave s univ) u A := hw.map (.of_forall fun _ _ h => Wave_of_le h hst)
  apply hw'.finish (.of_forall Wave_valid)
  refine (h.mild ∅ (.of_forall (by simp))).wave hr hs ht h₀ hd ?_ hg
  filter_upwards [hu, he] with _ hu he
  exact { he with wave := wave_coeff_mem (fun _ hv => (hu hv).wave) }

/-- Full box estimate.
Here `d` is a derivative loss available per renewal estimate; thus
`d+1` the allotted loss per difference axis. -/
theorem wave (h : Ensemble b Q D l c)
    (hn : Ev (Q.dim ≤ n))
    (hr : 20 ≤ r) (hs : 20 ≤ s) {d : ℝ} (hd : 0 ≤ d) (ht : s + n * (d + 1) + d ≤ t)
    (h₀ : Ev (Q.At (D.Stops l c r)))
    (hc : ∀ S : Hy (Finset ℕ), Ev (S ⊆ Q.axes) → ∀ i : ℕ, i ≤ n →
      Chill b D (vertex S l) c (s + i * (d + 1) + d) (s + i * (d + 1)))
    (hu : Ev (Q.At (D.Response l c r f u)))
    (hf : GBound R ((c.erase.force t univ).box Q) f A) :
    GBound R ((Wave s univ).box Q) u A := by
  induction n using Nat.strong_induction_on generalizing s Q l u f with
  | h n ih =>
    have hst : s + d ≤ t :=
      (add_le_add_left (le_add_of_nonneg_right (by positivity)) _).trans ht
    have hQ : Ev (∅ ⊆ Q.axes) := .of_forall (by simp)
    refine h.wave_rim hn hr hs (le_add_of_nonneg_right hd)
      (ev_at.mp h₀ ∅ hQ) (by simpa using hc ∅ hQ 0 (Nat.zero_le _)) hu ?_
      ((hf.coeff .subset_fin_rfl).map (.of_forall fun _ h => Shop.force_of_le h hst))
    apply Rim.of_faces
    intro F hh hlt
    have hdim : Ev ((F.box Q).dim < n) := by
      filter_upwards [hlt, hn] with _ hlt hn using (Finset.card_lt_card hlt).trans_le hn
    have hn' : 1 ≤ n := by obtain ⟨_, hd⟩ := hdim.exists; exact (Nat.zero_le _).trans_lt hd
    have hh' : Ev (F.Fits (F.box Q) Q) := hh.mono (fun h => h.fits)
    rw [add_assoc]
    refine ih (n - 1) (Nat.sub_lt hn' (by decide)) (h.pull hh')
      (hdim.mono fun hd => Nat.le_sub_one_of_lt hd)
      (hs.trans (le_add_of_nonneg_right (by positivity))) ?_ ?_ ?_ ?_
      (hf.box_restrict (.of_forall Shop.force_valid) hh)
    · rwa [Nat.cast_sub hn', Nat.cast_one, sub_mul, one_mul, add_assoc s, add_sub_cancel]
    · filter_upwards [h₀, hh] with _ h₀ hh _ _ using hh.pull h₀
    · intro S _ i hi
      have he : s + (d + 1) + i * (d + 1) = s + ((1 + i : ℕ) : ℝ) * (d + 1) := by
        rw [Nat.cast_add, Nat.cast_one, one_add_mul, add_assoc s]
      rw [he]
      exact hc (F.map S) (by filter_upwards [hh] with _ hh using hh.map _) (1 + i) (by omega)
    · filter_upwards [hu, hh] with _ hu hh _ _ using hh.pull hu

end Ensemble
end Drum

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
