module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots.Station
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots.Test
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.CrossBounds
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.DualBrick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVMcRepairCyclic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# The slot recurrence

Given four probes and a shift, we compute slots by successive
bordered solves. These are actual field coefficients, not just
amplitudes from geometric optics. The corresponding actor slot
is the emitted obstruction.

First we check the nonlinear slot sources from `Slots.Basic`:
dependence on proper nonempty subsets, support under a condition
on single waves, and rhythm. Given appropriate incident probes,
we then get genuine slot equations and bounds with parameter.
-/

set_option autoImplicit false

public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open Stabilization.Branching

open Set SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Rig SmoothBranching.Rig.Zoom SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)
local notation "I" => Fin 4
local notation "σ" => Finset I

namespace Src

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {x : E} {v w : σ → E} {S : σ}

private theorem mix_eq (h : ∀ A, A.Nonempty → A ⊂ S → v A = w A) :
    mixSrc f x v S = mixSrc f x w S := by
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun p hp => ?_
  replace hp := Cc.mem_parts.mp hp
  exact congrArg _ (funext fun i => h _ (hp.nonempty _) (hp.ssubset (Finset.mem_Icc.mp hn).1 _))

private theorem mix_zero (h : S.card ≤ 1) : mixSrc f x v S = 0 :=
  Finset.sum_eq_zero fun n hn => False.elim <| by
    have := Finset.mem_Icc.mp hn
    omega

end

section
variable {S : σ} {D : Doctrine} {s : Scene} {u : U} {w v : σ → U}

private theorem ceq (h : ∀ A, A.Nonempty → A ⊂ S → w A = v A) :
    cSrc D s u w S = cSrc D s u v S := by
  funext t x
  refine mix_eq fun A a b => ?_
  rw [h _ a b]

theorem src_congr (h : ∀ A, A.Nonempty → A ⊂ S → w A = v A) :
    src D s u w S = src D s u v S := by
  suffices e : wSrc D s u w S = wSrc D s u v S by
    rw [src, src, e, ceq h]
  funext t x
  refine mix_eq fun A a b => ?_
  simp only [state, env, h A a b, ceq (S := A) (fun K k l => h _ k (l.trans b))]

private theorem injection_zero {g : Ground (Vec ℝ)} {t : ℝ} {x : V 3}
    (h : actC s g t x = 0) : actW D s u g t x = 0 := by
  rw [actW, h]
  exact map_zero _

theorem src_zero (h : S.card ≤ 1) : src D s u w S = 0 := by
  have hc : cSrc D s u w S = 0 := funext fun _ => funext fun _ => mix_zero h
  have hw : wSrc D s u w S = 0 := funext fun _ => funext fun _ => mix_zero h
  have a : actC s 0 = 0 := s.csend_zero
  rw [src, hc, hw, zero_add]
  exact funext fun _ => funext fun _ => injection_zero (by rw [a]; rfl)

end

section
variable {w v : I → U} {S : σ}

theorem one_singleton (i : I) : one w {i} = w i := by simp [one]

theorem one_zero (h : S.card ≠ 1) : one w S = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right (fun e => h (by rw [e, Finset.card_singleton]))

theorem one_congr (h : ∀ i ∈ S, w i = v i) : one w S = one v S := by
  by_cases e : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp e
    rw [one_singleton, one_singleton, h _ (by simp)]
  · rw [one_zero e, one_zero e]

theorem incoming_eq (γ : ℕ) (h : Cell) :
    incoming γ h w S = (clip γ).deval h.scene h.u (one w S) := by
  unfold incoming
  by_cases e : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp e
    rw [one_singleton, one_singleton]
  · rw [one_zero e, one_zero e, Doctrine.deval_zero]

end

/-! ## Safety of the sources -/

private theorem mix_vanish {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} {v : σ → E} {S : σ}
    (h : ∀ A B, A ⊂ S → B ⊂ S → A ≠ B → v A = 0 ∨ v B = 0) :
    mixSrc f x v S = 0 := by
  refine Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun p hp => ?_
  have hn := (Finset.mem_Icc.mp hn).1
  have g := Cc.mem_parts.mp hp
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have ne : p i ≠ p j := by
    obtain ⟨a, ha⟩ := g.nonempty i
    intro e
    have h := (g.existsUnique (g.subset _ ha)).unique ha (e ▸ ha : a ∈ p j)
    exact Nat.zero_ne_one (congrArg Fin.val h)
  rcases h _ _ (g.ssubset hn i) (g.ssubset hn j) ne with h|h
  · exact ContinuousMultilinearMap.map_coord_zero _ i h
  · exact ContinuousMultilinearMap.map_coord_zero _ j h

@[expose] def Apart (c : Shop) (w : I → U) : Prop :=
  ∀ (i j : I), i ≠ j → ∀ t x, x ∈ c.inner t → (w i).j2 t x = 0 ∨ (w j).j2 t x = 0

@[expose] def Clears (c : Shop) (u : U) : Prop :=
  ∀ t, c.Safe t (u t)

section
variable {γ k : ℕ} {P : ℝ} {r : Cell} (g : Firm γ P r k) {u u' : U}
include g

theorem src_clears {S : σ} {w : I → U} {v : σ → U}
    (ha : Apart r.shop w)
    (hs : ∀ A, A ⊂ S → Clears r.shop (v A - one w A)) :
    Clears r.shop (src (clip γ) r.scene u v S) := by
  intro t x hx
  have h := g.off hx
  refine add_eq_zero_iff_eq_neg.mpr ?_
  rw [injection_zero (h _), neg_zero]
  refine mix_vanish fun A B a b ne => ?_
  have ej (A : σ) (a : A ⊂ S) :
      state (clip γ) r.scene u v A t x = (0, (one w A).j2 t x) :=
    Prod.ext (add_eq_zero_iff_eq_neg.mpr ((h _).trans (neg_eq_zero.mpr (h _)).symm))
      (g.torus.j2_eq g.hub.equipped.good (hs A a) hx)
  rw [ej A a, ej B b]
  have z (A : σ) (e : A.card ≠ 1) : (one w A).j2 t x = 0 := by
    rw [one_zero e]
    exact g.torus.j2_zero g.hub.equipped.good (fun _ _ _ => rfl) hx
  by_cases ea : A.card ≠ 1; exact .inl (Prod.ext rfl (z _ ea))
  by_cases eb : B.card ≠ 1; exact .inr (Prod.ext rfl (z _ eb))
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (not_ne_iff.mp ea)
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (not_ne_iff.mp eb)
  rw [one_singleton, one_singleton]
  exact (ha i j (fun e => ne (by rw [e])) t x hx).imp (Prod.ext rfl) (Prod.ext rfl)

theorem same_env {t : ℝ} {x : V 3} (hx : x ∈ r.shop.inner t) :
    (clip γ).env r.scene u t x = (clip γ).env r.scene u' t x :=
  congrArg (r.scene.envBase t x + ·) ((g.off hx _).trans (g.off hx _).symm)

theorem same_state (hs : Clears r.shop (u - u')) {t : ℝ} {x : V 3} (hx : x ∈ r.shop.inner t) :
    (clip γ).state r.scene u t x = (clip γ).state r.scene u' t x :=
  Prod.ext (same_env g hx) (g.torus.j2_eq g.hub.equipped.good hs hx)

theorem same_wave (hs : Clears r.shop (u - u')) (v : U) :
    Clears r.shop ((clip γ).deval r.scene u' v - (clip γ).deval r.scene u v) := by
  intro t x hx
  apply sub_eq_zero.mpr
  simp only [Doctrine.deval, Doctrine.devalξ, Doctrine.denvξ, g.off hx _, same_state g hs hx]

end
end Src

/-! ## Rhythm of sources -/

open Src

section

variable [Zoom] [Early]
  {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Hy ℝ}

omit [Zoom.Early] in
private theorem rhythm_sum {ι : Type} {s : Finset ι} {u : Hy (ι → ℝ → Ground E)}
    (h : ∀ i ∈ s, Rhythm P (u i)) :
    Rhythm P (fun x t y => ∑ i ∈ s, u i x t y) :=
  (Rhythm.sum s h).congr (.of_forall fun _ => by ext; simp)

theorem Score.mix [CompleteSpace F]
    {f : Hy (E → F)} {u : Hy (ℝ → Ground E)}
    (h : Score P f u)
    {v : Hy (σ → ℝ → Ground E)} {S : σ}
    (hv : ∀ A, A ⊂ S → Rhythm P (v A)) :
    Rhythm P (fun x t y => mixSrc f (u (b * x) t y) (fun A => v A x t y) S) := by
  refine rhythm_sum fun n hn => rhythm_sum fun p hp => ?_
  have g := (Cc.mem_parts.mp hp).ssubset (Finset.mem_Icc.mp hn).1
  have := h.finite
  exact (((h.iter n).rhythm.multi (w := fun i => v (p i)) (fun i => hv _ (g i))).clm
    ((n.factorial : ℝ)⁻¹ • ContinuousLinearMap.id ℝ F))

omit [Zoom.Early] in
theorem Rhythm.freeze {u : Hy (ℝ → Ground E)} (hu : Rhythm P u) :
    Rhythm P (fun _ => u 0) := by
  obtain ⟨A, a, h⟩ := hu
  exact .const a fun k => (h k 0).map (.of_forall fun _ h => Gauge.cube_apply h bar_zero)

end

variable {d : ℕ}

section

variable [Zoom] [Early] [Trim.API] [ClipAPI] [Taylor.API]
  {c : Hy (Deck d)} (s : Station c)

include s

theorem Station.src_rhythm {v : Hy (ℝ → σ → U)} {S : σ}
    (hv : ∀ A, A ⊂ S → Rhythm c.P (fun x => v x A)) :
    Rhythm c.P (fun x => src c.D c.scene (c.field (b * x)) (v x) S) := by
  have g (A : σ) (h : A ⊆ S) : Rhythm c.P
      (fun x => actC c.scene (cSrc c.D c.scene (c.field (b * x)) (v x) A)) :=
    s.csend.rhythm (s.cscore.mix (fun _ k =>
      Rhythm.zero.pair (hv _ (lt_of_lt_of_le k h)).j1))
  refine Rhythm.add (s.wscore.mix ?_)
    (s.wscore.rhythm ((g S le_rfl).pair .zero))
  exact fun A a => ((s.denv (hv A a)).add (g A a.1)).pair (hv A a).j2

end

/-! ## Tracks

The recurrence. Empty slot is also computed, rather than patched:
it has zero source (and is not our background).
-/

namespace Deck

section
variable (D : Doctrine) (s : Scene) (u₀ u : U)
  (L : Module.End ℝ (U × V d)) (w : I → U)

private def load (v : σ → U) (S : σ) : U :=
  D.deval s u₀ (one w S) - D.deval s u (one w S) - src D s u v S

private def record (S : σ) : U :=
  S.strongInductionOn (p := fun _ => U) fun S r =>
    one w S + (L (load D s u₀ u w (fun A => if h : A ⊂ S then r A h else 0) S, 0)).1

private theorem recorded (S : σ) :
    record D s u₀ u L w S =
      one w S + (L (load D s u₀ u w (record D s u₀ u L w) S, 0)).1 := by
  rw [record, Finset.strongInductionOn_eq]
  have e : src D s u (fun A => if _ : A ⊂ S then record D s u₀ u L w A else 0) S =
      src D s u (record D s u₀ u L w) S := src_congr fun _ _ h => dite_eq_left h
  unfold load
  rw [← e]
  rfl

end

variable (c : Deck d) (y : ℝ) (w : I → U)

def track : σ → U := record c.D c.scene c.h.u (c.field y) (c.solve y) w

@[expose] def drive (S : σ) : U :=
  c.D.deval c.scene c.h.u (one w S) - c.wave y (one w S) -
    src c.D c.scene (c.field y) (c.track y w) S

@[expose] def voice (S : σ) : V d :=
  (c.solve y (c.drive y w S, 0)).2

theorem recurrence (S : σ) :
    c.track y w S = one w S + (c.solve y (c.drive y w S, 0)).1 :=
  recorded ..

theorem track_base (v : V d) : { c with v }.track 0 w = c.track 0 w := by
  simp only [track, solve, cell_zero, field_zero]

theorem base_singleton (i : I) : c.track 0 w {i} = w i := by
  rw [recurrence, drive, wave, field_zero, src_zero (by simp), sub_self, sub_self,
    show (0, 0) = (0 : U × V d) from rfl, map_zero, Prod.fst_zero, add_zero, one_singleton]

theorem coherent {w v : I → U} {S : σ} (h : ∀ i ∈ S, w i = v i) :
    c.track y w S = c.track y v S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [recurrence, recurrence c y v, drive, drive, one_congr h,
      src_congr (fun A _ a => ih A a (fun i iA => h i (a.1 iA)))]

end Deck

/-! ## Playing the tracks -/

structure Exact (c : Deck d) (y : ℝ) (w : I → U) (S : σ) : Prop where
  safe : Clears c.h.shop (c.track y w S - one w S)
  read : c.t.read c.P (c.track y w S - one w S) = 0
  eqn : c.wave y (c.track y w S) + src c.D c.scene (c.field y) (c.track y w) S =
    incoming c.γ c.h w S + c.t.emit (c.voice y w S)

section
variable [Zoom]

structure Lead (c : Hy (Deck d)) (w : Hy (I → U)) : Prop where
  apart : Ev (Apart c.h.shop w)
  line (i : I) : Rhythm c.P (fun _ => w i)

structure Segment (c : Hy (Deck d)) (w : Hy (I → U)) (S : σ) : Prop where
  track : Rhythm c.P (fun x => c.track (b * x) w S)
  voice : Tempo (fun x => c.voice (b * x) w S)
  played {x : Hy ℝ} : Ev (x ∈ bar) → Ev (Exact c (b * x) w S)

theorem Lead.riff {c : Hy (Deck d)} {w : Hy (I → U)} (l : Lead c w) (S : σ) :
    Rhythm c.P (fun _ => one w S) := by
  by_cases e : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp e
    simp only [one_singleton]
    exact l.line i
  · simp only [one_zero e]
    exact .zero

end

section
variable {c : Deck d} {y : ℝ} {w : I → U} {S : σ}

private abbrev Duty (c : Deck d) (y : ℝ) (w : I → U) (S : σ) :=
  c.t.Holds c.γ c.P (c.cell y) 100 (c.drive y w S) 0
    (c.track y w S - one w S) (c.voice y w S)

theorem Deck.wave_add [Taylor.API]
    (g : c.backed y 600000) {u v : U}
    (hu : (Cyclic c.P 100).mem u) (hv : (Cyclic c.P 100).mem v) :
    c.wave y (u + v) = c.wave y u + c.wave y v := by
  have aux {u : U} (h : (Cyclic c.P 100).mem u) : u.Class 2 univ :=
    Iso_class (Iso_of_le h.choose_spec.2 (by decide)) isOpen_univ
  exact funext fun _ => ((Taylor.API.wave _).atBase g.firm.based).d_add (aux hu) (aux hv) trivial

private theorem by_duty [Taylor.API]
    (g : c.backed y 600000) (h : Duty c y w S) (l : (Cyclic c.P 100).mem (one w S)) :
    Exact c y w S := by
  refine ⟨h.tube.safe, h.read, ?_⟩
  have e : c.wave y (c.track y w S - one w S) = _ := h.eqn
  have a := c.wave_add g h.tube.cyclic l
  rw [sub_add_cancel, e, Deck.drive] at a
  rw [a, incoming_eq]
  abel

end

theorem ev_each {ι : Sort*} [Finite ι] {p : Hy (ι → Prop)} (h : ∀ i, Ev (p i)) :
    Ev (∀ i, p i) :=
  Filter.eventually_all.mpr h

theorem to_tube {a : Shop} {P : ℝ} {k : ℕ} {u : U} (cy : (Cyclic P k).mem u)
    (s : Clears a u) : a.Tube P k u :=
  let ⟨p, q, r⟩ := cyclic_mem.mp cy
  ⟨p, s, q, r⟩

section
variable [Zoom] [Early] [Trim.API] [ClipAPI]
  [Taylor.API] [RegAPI] [Micro.TorBoxAPI]
  {c : Hy (Deck d)} {w : Hy (I → U)}

theorem perform (s : Station c) (l : Lead c w) (S : σ) : Segment c w S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have a := l.riff S
    have src := s.src_rhythm (fun A k => (ih A k).track)
    have base := (s.wave a).freeze
    simp only [mul_zero, Deck.wave, Deck.field_zero] at base
    have f : Rhythm c.P (fun x => c.drive (b * x) w S) :=
      (base.sub (s.wave a)).sub src
    have duty (x : Hy ℝ) (hx : Ev (x ∈ bar)) : Ev (Duty c (b * x) w S) := by
      have smaller : Ev (∀ A, A ⊂ S → Clears c.h.shop (c.track (b * x) w A - one w A)) :=
        ev_each fun A => ev_each fun k => ((ih A k).played hx).mono fun g => g.safe
      have t (k : ℕ) : Ev (c.h.shop.Tube c.P k (c.drive (b * x) w S)) := by
        filter_upwards [smaller, f.mem k hx, l.apart, s.field_change 0, s.base _ le_rfl]
          with _ smaller cy apart fc g
        have v := src_clears g.1.firm (u := c.field (b * x)) apart smaller
        have n := same_wave g.1.firm ((fc (b * x)).1.safe) (one w S)
        exact to_tube cy fun t => (n t).sub (v t)
      filter_upwards [s.holds hx t 100 0] with _ h
      rw [Duty, Deck.recurrence, add_sub_cancel_left]
      exact h
    have all : Ev (∀ x ∈ bar, Duty c (b * x) w S) := ev_forall.mpr fun x => ev_imp.mpr (duty x)
    obtain ⟨p, q⟩ := s.carry f all
    refine ⟨(p.add a).congr (.of_forall fun _ => sub_add_cancel ..), q, fun hx => ?_⟩
    exact filter_all _ => by_duty ¡(s.backed 600000 (by unfold HubLevel; decide) hx)
      ¡(duty _ hx) ¡(a.mem _ hx)

end

/-!
# Soundness of exact slots

The exact slots at each shifted point have the `Sound` property,
allowing the crossing-optics calculation. For stability we use the
bordered estimate. For tests we use the adjoint of the bordered
problem, since our actual solutions have zero reading.
-/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Hy ℝ} {u : Hy (Ground E)} {B : Budget} {A : Hy ℝ}

theorem of_cycle (h : Cycle B A P u) (k : ℕ) : u ≲g[B, Cyclic P k] A :=
  (h.iso k).map (filter_all _ => fun _ i => ⟨⟨¡h.space, ¡h.time⟩, i⟩)

theorem cycle [CompleteSpace E] (h : ∀ k : ℕ, u ≲g[B, Cyclic P k] A) :
    Cycle B A P u :=
  Cycle.of_iso ((h 0).mem.mono fun m => (cyclic_mem.mp m).2.1)
    ((h 0).mem.mono fun m => (cyclic_mem.mp m).1)
    (fun k => (h k).map (.of_forall fun _ h => h.2))

end

private theorem max_volume (v : Hy (V d)) :
    Ev (‖v‖ = 0) ∨ ∃ i : Fin d, Ev (‖v‖ ≤ |v i|) := by
  by_contra! h
  have p : Ev (∀ i, |v i| < ‖v‖) :=
    ev_each fun i => (ev_not.mpr (h.2 i)).mono fun h => lt_of_not_ge h
  apply h.1
  filter_upwards [p] with _ h
  by_contra n
  exact lt_irrefl _ ((pi_norm_lt_iff (lt_of_le_of_ne (norm_nonneg _) (Ne.symm n))).mpr h)

theorem coords_bound {B : Budget} {v : Hy (V d)} {A : Hy ℝ}
    (h : ∀ i : Fin d, v i ≲[B] A) : ‖v‖ ≲[B] A := by
  rcases max_volume v with g|⟨i, g⟩
  · ugrow [g]
  · ugrow [h i, g]

theorem coords_small {B : Budget} {v : Hy (V d)}
    (h : ∀ i : Fin d, v i ≺₀[B] 1) : ‖v‖ ≺[B] 1 := by
  rcases max_volume v with g|⟨i, g⟩
  · ugrow [g]
  · ugrow [h i, g]

/-! ## Stability -/

namespace Station

variable [Zoom] [Early] {c : Hy (Deck d)} (s : Station c)
include s

theorem row (i : Fin d) : Mild c.P (c.t.row i) :=
  cycle fun k => std_mem_bound (s.sP.map fun P => Cyclic P k)
    (s.std.map fun c => c.t.row i) ((s.wire k).mono fun g => (g.row i).cyclic)

variable [Trim.API]

private theorem weak_read {u : Hy U} (hu : Ev ((Cyclic c.P 100).mem u))
    (weak : ∀ l : Hy U, Mild c.P l → brickPair 0 c.P u l ≺₀[poly] 1) :
    ‖-(c.t.read c.P u)‖ ≺[poly] 1 := by
  simp only [norm_neg]
  refine coords_small fun i => ?_
  have e : Ev (c.t.read c.P u i = brickPair 0 c.P u (c.t.row i)) := by
    filter_upwards [hu, s.wire 600000, s.one] with _ h g p
    rw [(g.wires (by decide) p).read (cyclic_continuous h (by decide)), brickPair_comm]
  ugrow [weak _ (s.row i), e]

theorem emit_level {a : Hy (V d)} (k : ℕ) :
    c.t.emit a ≲g[subp, Cyclic c.P k] ‖a‖ := by
  have h : a ≲g[subp, Gauge.ofNorm] ‖a‖ := ⟨_, .of_forall le_rfl, .rfl⟩
  exact ((s.emit k).apply_right h).trans (by ugrow [])

theorem emit_tiny {a : Hy (V d)} (h : ‖a‖ ≺₀[poly] 1) :
    Tiny c.P (c.t.emit a) :=
  ⟨‖a‖, by ugrow [h], cycle fun k => (s.emit_level k).mono subp_poly⟩

variable [RegAPI] [Taylor.API]
  {x : Hy ℝ}

private theorem stable_tiny (hx : Ev (x ∈ bar))
    {f w : Hy U} {v a : Hy (V d)}
    (h : Ev (c.t.Holds c.γ c.P (c.cell (b * x)) 100 f v w a))
    (hf : Tiny c.P f) (hv : ‖v‖ ≺[poly] 1) :
    Tiny c.P w ∧ ‖a‖ ≺₀[poly] 1 := by
  obtain ⟨A, p, g⟩ := hf
  have target : ‖v‖ + |A| ≺[poly] 1 := by ugrow [p, hv]
  have v : ‖v‖ ≲[poly] ‖v‖ + |A| := by ugrow []
  have u := fun k => s.stable hx h v k ((of_cycle g _).trans (by ugrow []))
  exact ⟨⟨_, target, cycle fun k => (u k).1⟩, by ugrow [target, (u 0).2]⟩

end Station

namespace Exact

variable {c : Deck d} {y : ℝ} {w : I → U} {S : σ} (e : Exact c y w S)
include e

private theorem compare [Taylor.API] (g : c.backed y 600000) {v : U}
    (rt : (Cyclic c.P 100).mem (c.track y w S))
    (rv : (Cyclic c.P 100).mem v)
    (hs : Clears c.h.shop (v - one w S)) :
    c.t.Holds c.γ c.P (c.cell y) 100
      (-(c.wave y v + src c.D c.scene (c.field y) (c.track y w) S - incoming c.γ c.h w S))
      (-(c.t.read c.P (v - one w S))) (c.track y w S - v) (c.voice y w S) := by
  have hv := cyclic_valid.sub_mem rt rv
  have eq := sub_sub_sub_cancel_right (c.track y w S) v (one w S)
  refine ⟨to_tube hv (?_), ?_, ?_⟩
  · rw [← eq]; exact fun t => (e.safe t).sub (hs t)
  · change c.wave y _ = _
    have h := c.wave_add g hv rv
    rw [sub_add_cancel] at h
    rw [eq_sub_of_add_eq h.symm, eq_sub_of_add_eq e.eqn]
    abel
  · rw [← eq, map_sub, e.read, zero_sub]

/-! ## Actor tests -/

theorem higher (hs : 2 ≤ S.card) :
    c.wave y (c.track y w S) + src c.D c.scene (c.field y) (c.track y w) S =
      c.t.emit (c.voice y w S) := by rw [e.eqn, incoming, one_zero (by omega), zero_add]

end Exact

@[expose] def Deck.chime (c : Deck d) (y : ℝ) (i : Fin d) : U :=
  c.Z y (Pi.single i 1)

section

private theorem form {P : ℝ} {u v : U}
    (hu : (Cyclic P 1).mem u) (hv : (Cyclic P 1).mem v) :
    brickForm 0 P u v = brickPair 0 P u v :=
  brickForm_eq ((cyclic_class hu Nat.zero_lt_one).mono (subset_univ _))
    ((cyclic_class hv Nat.zero_lt_one).mono (subset_univ _))

private theorem testing [Trim.API]
    {c : Deck d} {y : ℝ} (g : c.backed y 600000)
    {w f : U} {a : V d}
    (hw : c.h.shop.Tube c.P 100 w)
    (hr : c.t.read c.P w = 0)
    (cy : (Cyclic c.P 1).mem (c.wave y w))
    (e : c.wave y w + f = c.t.emit a)
    (i : Fin d) :
    a i = brickPair 0 c.P f (c.chime y i) := by
  have emit := (g.wired.wires (by decide) g.firm.hub.one).emit a
  have cf : (Cyclic c.P 1).mem f := by
    rw [eq_sub_of_add_eq' e]
    exact cyclic_valid.sub_mem (emit.of_le (by decide)).cyclic cy
  let v : V d := Pi.single i 1
  have test : brickPair 0 c.P (c.chime y i) (c.wave y w) = 0 := by
    have h := g.tests.test hw v
    rw [hr, map_zero, dotProduct_zero] at h
    exact h
  have cz : (Cyclic c.P 1).mem (c.chime y i) :=
    ((g.tests.tube v).of_le (by decide)).cyclic
  have col (j) : brickForm 0 c.P (c.chime y i) (c.t.col j) = v j :=
    (form cz ((g.wired.col j).of_le (by decide)).cyclic).trans (g.tests.col v j)
  rw [brickPair_comm, ← form cz cf, eq_sub_of_add_eq' e, map_sub, form cz cy, test, sub_zero]
  have eq : c.t.emit a = ∑ j, a j • c.t.col j := by simp [Trim.emit, LinearMap.sum_apply]
  rw [eq, map_sum]
  simp_rw [map_smul, col]
  simp [v, Pi.single_apply]

end

section

variable [Zoom] [Early] [Trim.API] [ClipAPI]
  [Taylor.API] [RegAPI] [Micro.TorBoxAPI]

theorem acoustic {c : Hy (Deck d)} {w : Hy (I → U)} {x : Hy ℝ}
    (s : Station c) (l : Lead c w) (hx : Ev (x ∈ bar)) :
    Sound c.γ c.P c.h (c.cell (b * x)) w (c.chime (b * x))
      (c.track (b * x) w) (c.voice (b * x) w) := by
  have played := fun S => (perform s l S).played hx
  have r := fun S => (perform s l S).track
  have g := s.backed 600000 (by unfold HubLevel; decide) hx
  refine ⟨fun S => cycle (fun k => (r S).bound k hx),
    fun S => (played S).mono fun e => e.safe, ?_, ?_, ?_⟩
  · intro S _ _ fast safe weak err
    have mem := (of_cycle fast 100).mem
    refine s.stable_tiny hx ?_ err.neg (s.weak_read
      (filter_all _ => cyclic_valid.sub_mem ¡mem ¡((l.riff S).mem 100 hx)) weak)
    exact filter_all _ => (¡(played S)).compare ¡g ¡((r S).mem 100 hx) ¡mem ¡safe
  · intro S hs
    filter_upwards [g, played S, (r S).mem 100 hx, (s.wave (r S)).mem 1 hx] with _ g e cy w
    have a := e.safe
    have b := e.read
    rw [one_zero (by omega), sub_zero] at a b
    exact testing g (to_tube cy a) b w (e.higher hs)
  · intro S hs h
    exact (s.emit_tiny h).congr ((played S).mono fun e => (e.higher hs).symm)

end

/-! ## Background for sound waves -/

section

variable [Zoom] [Early] {x : Hy ℝ}

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Hy ℝ} {u : Hy (ℝ → Ground E)}

theorem Roll.mild [CompleteSpace E] (h : Roll P u) (hx : Ev (x ∈ bar)) :
    Mild P (u (b * x)) :=
  cycle fun k => h.at_bar k hx

private theorem Score.mild [CompleteSpace F] {f : Hy (E → F)}
    (h : Score P f u) (hx : Ev (x ∈ bar)) :
    Mild P (fun t y => fderiv ℝ f (u (b * x) t y)) ∧
      ∀ n : ℕ, Mild P (fun t y => iteratedFDeriv ℝ n f (u (b * x) t y)) :=
  ⟨h.first.mild hx, fun n => (h.iter n).mild hx⟩

end

namespace Station

variable [Trim.API] {c : Hy (Deck d)} (s : Station c)
include s

theorem firm (k : ℕ) (hk : HubLevel k) (hx : Ev (x ∈ bar)) :
    Ev (Firm c.γ c.P (c.cell (b * x)) k) :=
  (s.backed k hk hx).mono fun g => g.firm

variable [ClipAPI] [Taylor.API]

theorem point (hx : Ev (x ∈ bar)) : Point c.γ c.P (c.cell (b * x)) := by
  have i := s.cscore.mild hx
  have j := s.wscore.mild hx
  exact ⟨s.sP, s.std.map Deck.scene, fun k hk => s.firm k hk hx, s.lc.mild hx,
    i.1, j.1, i.2, j.2⟩

theorem base_point : Point c.γ c.P c.h := by
  simpa only [mul_zero, Deck.cell_zero] using s.point (x := 0) (.of_forall bar_zero)

end Station
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots
