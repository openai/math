module

import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopPlans
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeDaisy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PhiApi
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PhiResidue
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Tools for period fitting

Here are conveniences for proving and using `PhiAPI` and `LiftAPI`.
Besides conversions for wave, force and mixed norms
(e.g. `GBound.fit_box_ws`), we have:
* building stacks between neighbors;
* uniqueness and shifts of fits;
* switching between forms of the chamber;
* some single-field specializations of cube bounds;
* arithmetic: `turf_pay v` uses `upar` with a proof of turf validity,
  after expanding the principal levels used for period fitting.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching

open Branching.Ultra SmoothBranching.Ultra Set Branching.Ground SmoothBranching.Ground Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances FastGround SmoothBranching.Weyl.Fast
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

sb_fix_matrix

local notation "Field" => Ground (Ten ℝ)

namespace Stab.Phi
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching.Stab

variable {θ : Turf}

scoped macro "turf_pay " valid:term:max : tactic =>
  `(tactic|
    (try dsimp only [Turf.xt, Turf.xlo, Turf.xhi, Turf.cash, Turf.pct, Turf.sound,
      Turf.pitch, Turf.crown, mins, roof, reach, boost])
    <;> upar at (Turf.Valid.tower $valid))

/-! ## Building Stack on a link -/

theorem normOK {E : Hy (Type*)} [∀ [UIdx], SeminormedAddCommGroup E]
    [∀ [UIdx], NormedSpace ℝ E] :
    EvValid (Gauge.ofNorm (E := E)) :=
  Ev.of_forall Gauge.ofNorm_valid

theorem wiresOK {k : Hy ℕ} : EvValid (Ha.Setup.iso k) :=
  Ev.of_forall (Gauge.pi_valid (fun _ => Iso_valid))

theorem inkOK {k : Hy ℕ} {R : Hy ℝ} : EvValid (Page.ink k R) :=
  Ev.of_forall (Page.ink_valid ..)

theorem raise_check {p : Props} {τ : Take θ} {a b : ℝ}
    (h : CheckB p τ a) (e : a ≤ b) : CheckB p τ b :=
  ⟨h.nonneg.trans e, h.len, h.ready, fun j hj => (h.decay j hj).mono e, h.tropical.mono e⟩

section

variable [Cusp.Engine] {p : Props} {τ : Take θ} {σ : Hy (Take θ)}

theorem Neighbor.self (h : τ.Basic) : Neighbor τ τ where
  basic := .of_forall h
  fixed := .of_forall ⟨rfl, rfl, rfl⟩
  keys := .of_forall (.refl _)
  wires := wiresOK.zero.congr (.of_forall (sub_self _).symm)
  low := WS_evValid.zero.congr (.of_forall (sub_self _).symm)
  slots := (normOK.cube _ _).zero.congr (.of_forall (sub_self _).symm)
  rates := by simp only [sub_self, norm_zero]; exact .zero

theorem Neighbor.rate_gap (h : Neighbor τ σ) :
    σ.rates - τ.rates ≺₀g[Gauge.ofNorm] 1 :=
  gbound_ofNorm_iff.mpr (Budget.little_base.mpr h.rates)

theorem Neighbor.congr {σ' : Hy (Take θ)} (h : Neighbor τ σ) (e : Ev (σ = σ')) :
    Neighbor τ σ' where
  basic := filter_all _i => (¡e) ▸ ¡(h.basic)
  fixed := filter_all _i => (¡e) ▸ ¡(h.fixed)
  keys := filter_all _i => (¡e) ▸ ¡(h.keys)
  wires := h.wires.congr (filter_all _i => congrArg (fun z => z.setup.wires - τ.setup.wires) ¡e)
  low := h.low.congr (filter_all _i => congrArg (fun z => z.u - τ.u) ¡e)
  slots := h.slots.congr (filter_all _i => congrArg (fun z => z.slots - τ.slots) ¡e)
  rates := Budget.little_base.mp <| gbound_ofNorm_iff.mp <|
    h.rate_gap.congr (filter_all _i => congrArg (fun z => z.rates - τ.rates) ¡e)

theorem Neighbor.bud {B : Hy Box} {s : Hy (Finset ℕ)}
    (h : Neighbor τ σ) (hτ : τ.Basic) (b : Bud .base B) (e : Ev (s ⊆ B.axes)) :
    Neighbor τ (vertex s (daisy τ σ)) := by
  rcases b.split e with g|g
  · exact (Neighbor.self hτ).congr
      (filter_all _i => congrArg (fun t => vertex t (daisy τ σ)) (¡g).symm)
  · exact h.congr (filter_all _i => congrArg (fun t => vertex t (daisy τ σ)) (¡g).symm)

theorem Admits.stack [StackAPI] (h : Admits p τ) :
    Stack .base (Box.unit ∅) p τ :=
  StackAPI.stack h.trial h.basic

theorem Admits.wide [StackAPI] {C R : ℝ}
    (h : Admits p τ) (n : Neighbor τ σ) (c : Ev (CheckB p σ C))
    (freq : σ.k⁻¹ - τ.k⁻¹ ≺₀ 1)
    (hR : 0 < R) (base : τ.tape ≲g[Page.ink (θ.S ^ 4) R] 1)
    (tape : σ.tape - τ.tape ≺₀g[Page.ink (θ.S ^ 4) R] 1) :
    Filter.Eventually (fun B => Stack .base B p (daisy τ σ)) (buds .base) := by
  have fq : σ.k⁻¹ - τ.k⁻¹ ≺₀g[Gauge.ofNorm] 1 :=
    gbound_ofNorm_iff.mpr (GRel.abs (Budget.little_base.mpr freq))
  obtain ⟨a, ha⟩ := h.check
  have st := h.stack
  let z : HC (Take θ) := daisy τ σ
  have h₁ := normOK.vine (x := z.k⁻¹) st.freq.of_const_box fq
  have h₂ := wiresOK.vine (x := z.setup.wires) st.wires.of_const_box n.wires
  have h₃ := WS_evValid.vine (x := z.u) st.low.of_const_box n.low
  have h₄ := (normOK.cube ..).vine (x := z.slots) st.seat.band.of_const_box n.slots
  have h₅ := normOK.vine (x := z.rates) st.seat.rates.of_const_box n.rate_gap
  have h₆ := inkOK.vine (x := z.tape) base tape
  filter_upwards [eventually_bud _, h₁, h₂, h₃, h₄, h₅, h₆] with B b f w l s r t
  refine StackAPI.build h.trial h.basic ?_ hR (fun _ => n.bud h.basic b)
    (C := max a C) ?_ ?_ f w l s r t
  · filter_upwards [b.axes] with _ e
    unfold Box.dim
    rw [e, Finset.card_singleton]; turf_pay st.valid
  · exact (ev_at_singleton b.axes).mpr
      ⟨.of_forall (raise_check ha (le_max_left ..)), c.mono fun g => raise_check g (le_max_right ..)⟩
  · exact b.axes.mono fun e => ⟨τ.k, σ.k, (Box.at_singleton e).mpr ⟨.inl rfl, .inr rfl⟩⟩

end

theorem Admits.valid [Cusp.Engine] {p : Props} {τ : Take θ}
    (h : Admits p τ) : θ.Valid :=
  h.basic.valid

theorem Admits.correct [Cusp.Engine] [TaylorAPI] {p : Props} {τ : Take θ}
    (h : Admits p τ) : Correct p τ :=
  TaylorAPI.correct h.trial

theorem Stack.admits [Cusp.Engine] {b : Budget} {B : Hy Box}
    {p : Hy Props} {τ : HC (Take θ)} (h : Stack b B p τ) :
    Ev (B.At (Admits p τ)) :=
  ev_at.mpr fun s hs =>
    let ⟨_, _, hc⟩ := (h.report s hs).check
    filter_all _i => ⟨¡(ev_at.mp h.basic s hs), ⟨_, ¡hc⟩, ¡((h.low.vertex hs).mem)⟩

end Stab.Phi

/-! ## Unboxed bounds and gauges -/

namespace Ultra.GBound
open SmoothBranching.Ultra.GBound

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} {r : Hy ℝ} {B : Hy Box}

theorem fit_mem {E : Type*} {g : Gauge E} {x : E} (h : GBound R g x r) :
    g.mem x :=
  ev_const.mp h.mem

theorem fit_box_mem {E : Hy (Type*)} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
    {p : Family (Gauge E)} {x : Family (Cu E)}
    (h : GBound R (p.box B) x r) :
    Ev (B.At (p.mem x)) :=
  ev_at.mpr fun _ e => (h.vertex e).mem

variable [RegAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {u : Hy (Ground E)} {v : HC (Ground E)} {k j : ℕ} {s : ℝ} {T : Hy (Set ℝ)}
  [rel : GRel R b]

include rel

theorem fit_iso (h : GBound R (WS s j T) u r)
    (e : k + 2 ≤ s ∧ k ≤ j) : GBound R (Iso k T) u r :=
  (h.ws_of_le e.1 e.2).ws_tri.tri_iso

theorem fit_box_iso (h : GBound R ((WS s j T).box B) v r)
    (e : k + 2 ≤ s ∧ k ≤ j) : GBound R ((Iso k T).box B) v r :=
  (h.box_ws_of_le e.1 e.2).box_ws_tri.box_tri_iso

theorem fit_ws (h : GBound R (Iso k T) u r) (hp : Ev (u.Per T))
    (e : s ≤ ↑(k - 1 : ℕ) - j ∧ j < k) : GBound R (WS s j T) u r :=
  ((h.iso_of_le (Nat.sub_add_cancel (by omega : 1 ≤ k)).le).iso_tri hp).tri_ws e.1 (by omega)

theorem fit_box_ws (h : GBound R ((Iso k T).box B) v r) (hp : Ev (B.At (v.Per T)))
    (e : s ≤ ↑(k - 1 : ℕ) - j ∧ j < k) : GBound R ((WS s j T).box B) v r :=
  ((h.box_iso_of_le (Nat.sub_add_cancel (by omega : 1 ≤ k)).le).box_iso_tri hp).box_tri_ws
    e.1 (by omega)

end Ultra.GBound

namespace Stab.Phi
open SmoothBranching.Stab

section

variable [RegAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {u : Ground E} {k j : ℕ} {s : ℝ} {T : Set ℝ}

theorem ws_class (h : (WS s j univ).mem u)
    (e : k + 3 ≤ s ∧ k < j) : u.Class k univ := by
  obtain ⟨_, h⟩ := h
  obtain ⟨v, hv, c⟩ := Tri_class_rep (WS_tri h) e.1 e.2 .univ
  have : v = u := funext (fun _ => hv (mem_univ _))
  exact this ▸ c

theorem ws_iso (h : (WS s j T).mem u)
    (e : k + 2 ≤ s ∧ k ≤ j) : (Iso k T).mem u :=
  ((WS_valid.bound_const h).fit_iso e).fit_mem

theorem iso_ws (h : (Iso k T).mem u) (hp : u.Per T)
    (e : s ≤ ↑(k - 1 : ℕ) - j ∧ j < k) : (WS s j T).mem u :=
  ((Iso_valid.bound_const h).fit_ws (.of_forall hp) e).fit_mem

end

variable {θ : Turf}

theorem admissible [Cusp.Engine] [RegAPI] {p : Props} {τ : Take θ} {f : Field}
    (chk : Check p τ) (h : τ.Playing f) : Admits p τ :=
  ⟨h.toBasic, chk, iso_ws h.sound h.per (by turf_pay h.valid)⟩

theorem low_class [RegAPI] {u : Field} (v : θ.Valid) (h : (Low θ θ.xlo univ).mem u) :
    u.Class 2 univ :=
  ws_class h (by turf_pay v)

/-! ## Spatial chamber -/

section

open Branching.Micro SmoothBranching.Micro

theorem out_of_ki {E : Type*} {f g : V 3 → E}
    (e : EqOn f g Ha.ki) (hf : TPer f) (hg : TPer g) : EqOn f g Ha.shopI.out :=
  (Ha.copies_eqOn hf hg e).mono
    (Ha.closure_ballI ▸ subset_closure)

theorem ki_of_out {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : V 3 → E} (e : EqOn f g Ha.shopI.out)
    (hf : Continuous f) (hg : Continuous g) : EqOn f g Ha.ki :=
  (e.closure hf hg).mono
    (Ha.closure_ballI.symm ▸ Ha.subset_copies _)

end

section

variable {u v : Field}

theorem Canon.add_class (h : Canon u) (g : Canon v) (hu : u.Class 1 univ)
    (hv : v.Class 1 univ) : Canon (u + v) := by
  refine ⟨fun _ ht => (h.1 _ ht).add (g.1 _ ht), fun _ ht => ?_⟩
  rw [hu.dt_add hv ht]
  exact ⟨(h.2 _ ht).1.add (g.2 _ ht).1, (h.2 _ ht).2.add (g.2 _ ht).2⟩

theorem Canon.sub_class (h : Canon u) (g : Canon v) (hu : u.Class 1 univ)
    (hv : v.Class 1 univ) : Canon (u - v) := by
  refine ⟨fun _ ht => (h.1 _ ht).sub (g.1 _ ht), fun _ ht => ?_⟩
  rw [hu.dt_sub hv ht]
  exact ⟨(h.2 _ ht).1.sub (g.2 _ ht).1, (h.2 _ ht).2.sub (g.2 _ ht).2⟩

theorem Canon.smul_class (h : Canon u) (hu : u.Class 1 univ) (r : ℝ) :
    Canon (r • u) := by
  refine ⟨fun _ ht => (h.1 _ ht).const_smul r, fun _ ht => ?_⟩
  rw [hu.dt_smul r ht]
  exact ⟨(h.2 _ ht).1.smul r, (h.2 _ ht).2.smul r⟩

end

/-! ## Wave and force -/

theorem waveOK {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Hy ℝ} {T : Hy (Set ℝ)} :
    EvValid (Wave (E := E) s T) :=
  Ev.of_forall Wave_valid

theorem forceOK {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Hy ℝ} {T : Hy (Set ℝ)} :
    EvValid (Ha.shopI.force (E := E) s T) :=
  Ev.of_forall Ha.Shop.force_valid

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s m r : ℝ} {j : ℕ} {T : Set ℝ} {u : Ground E}

theorem ws_wave [RegAPI] (h : WS s j T u r) (hc : u.Class 1 T) (hT : Span T)
    (e : m ≤ s ∧ 1 ≤ j) : Wave m T u r :=
  Wave_iff.mpr ⟨hc, WS_of_le h e.1 (Nat.zero_le _),
    WS_dt (WS_of_le h ((sub_le_self m zero_le_one).trans e.1) e.2) hc hT⟩

omit [FiniteDimensional ℝ E]

theorem class_cont {k : ℕ} (h : u.Class k T) : ContinuousOn u T :=
  continuousOn_pi.mpr fun x _ ht => (h.time ht x).continuousAt.continuousWithinAt

theorem ws_force (h : WS s j T u r) (hc : ContinuousOn u T)
    (e : m - 1 ≤ s) : Ha.shopI.force m T u r :=
  ⟨fun _ _ _ hx => False.elim hx, hc, WS_of_le h e (Nat.zero_le _)⟩

end

end Stab.Phi

namespace Ultra.GBound
open SmoothBranching.Ultra.GBound

open Stab.Phi

variable {R : Hy ℝ → Hy ℝ → Prop} {r : Hy ℝ} {B : Hy Box}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s m : ℝ} {j : ℕ} {T : Hy (Set ℝ)} {v : HC (Ground E)}

theorem fit_force_le (h : GBound R ((Ha.shopI.force s T).box B) v r)
    (e : m ≤ s) :
    GBound R ((Ha.shopI.force m T).box B) v r :=
  h.map (.of_forall (fun _ hv _ g => Ha.Shop.force_of_le (hv _ g) e))

theorem fit_wave_le (h : GBound R ((Wave s T).box B) v r)
    (e : m ≤ s) :
    GBound R ((Wave m T).box B) v r :=
  h.map (.of_forall (fun _ hv _ g => Wave_of_le (hv _ g) e))

theorem fit_box_wave [RegAPI] [FiniteDimensional ℝ E]
    (h : GBound R ((WS s j T).box B) v r)
    (hc : Ev (B.At (v.Class 1 T))) (hT : Ev (Span T))
    (e : m ≤ s ∧ 1 ≤ j) :
    GBound R ((Wave m T).box B) v r :=
  h.map (filter_all _i => fun _ hv _ g =>
    ws_wave (hv _ g) (g.class_coeff ¡hc) ¡hT e)

theorem fit_box_force (h : GBound R ((WS s j T).box B) v r)
    (hc : Ev (B.At (ContinuousOn v T)))
    (e : m - 1 ≤ s) :
    GBound R ((Ha.shopI.force m T).box B) v r :=
  h.map (filter_all _i => fun _ hv _ g =>
    ws_force (hv _ g) (g.coeff_mem (fun z : Ground E => ContinuousOn z T) ContinuousOn.sub
      (fun h r => h.const_smul r) ¡hc) e)

end Ultra.GBound

namespace Stab.Phi
open SmoothBranching.Stab

/-! ## Properties of source fittings -/

variable {θ : Turf} {τ : Take θ} {p : Props} {k : ℕ}

theorem Level.low_spatial (h : Level θ k) (v : θ.Valid) :
    θ.xlo ≤ k + (θ.cash : ℝ) / 4 := by
  rcases h with rfl|rfl <;> turf_pay v

theorem Level.mins_lower (h : Level θ k) (v : θ.Valid) :
    20 ≤ mins θ k := by
  rcases h with rfl|rfl <;> turf_pay v

theorem Level.mins_le (h : Level θ k) (v : θ.Valid) :
    mins θ k ≤ θ.crown := by
  rcases h with rfl|rfl <;> turf_pay v

theorem Level.good_class [RegAPI] (l : Level θ k) (v : θ.Valid) {f : Field}
    (h : (Good θ k univ).mem f) : f.Class 2 univ :=
  ws_class h (by rcases l with rfl|rfl <;> turf_pay v)

theorem plus_low (v : θ.Valid) (l : Level θ k) {u : Field} {T : Set ℝ}
    (h : (Plus θ k T).mem u) : (Low θ θ.xlo T).mem u :=
  h.imp fun _ g => WS_of_le g (l.low_spatial v) (Nat.le_succ _)

namespace Landed

variable {f g S T u v : Field}

theorem low (h : Landed p τ k f S u) (hv : θ.Valid) (l : Level θ k) :
    (Low θ θ.xlo univ).mem u :=
  plus_low hv l h.plus

theorem smooth_one (h : Landed p τ k f S u) : u.Class 1 univ :=
  h.smooth.of_le (by decide)

theorem add (h : Landed p τ k f S u) (i : Landed p τ k g T v) :
    Landed p τ k (f + g) (S + T) (u + v) where
  smooth := h.smooth.add i.smooth
  canon := h.canon.add_class i.canon h.smooth_one i.smooth_one
  wave := Wave_valid.add_mem h.wave i.wave
  plus := WS_valid.add_mem h.plus i.plus
  crown := by
    rw [add_sub_add_comm]
    exact Wave_valid.add_mem h.crown i.crown
  fit t := by
    rw [map_add]
    exact fun _ hx => congrArg₂ (· + ·) (h.fit t hx) (i.fit t hx)

theorem sub (h : Landed p τ k f S u) (i : Landed p τ k g T v) :
    Landed p τ k (f - g) (S - T) (u - v) where
  smooth := h.smooth.sub i.smooth
  canon := h.canon.sub_class i.canon h.smooth_one i.smooth_one
  wave := Wave_valid.sub_mem h.wave i.wave
  plus := WS_valid.sub_mem h.plus i.plus
  crown := by
    rw [sub_sub_sub_comm]
    exact Wave_valid.sub_mem h.crown i.crown
  fit t := by
    rw [map_sub]
    exact fun _ hx => congrArg₂ (· - ·) (h.fit t hx) (i.fit t hx)

theorem smul (h : Landed p τ k f S u) (r : ℝ) :
    Landed p τ k (r • f) (r • S) (r • u) where
  smooth := h.smooth.smul r
  canon := h.canon.smul_class h.smooth_one r
  wave := Wave_valid.smul_mem r h.wave
  plus := WS_valid.smul_mem r h.plus
  crown := by
    rw [← smul_sub]
    exact Wave_valid.smul_mem r h.crown
  fit t := by
    rw [map_smul]
    exact fun _ hx => congrArg (r • ·) (h.fit t hx)

end Landed

/-- The homogeneous uniqueness statement. -/
def Quiet (p : Props) (τ : Take θ) : Prop :=
  ∀ ⦃w : Field⦄, Canon w → (Low θ θ.xlo univ).mem w →
    (Wave ((θ.S : ℝ) + 50) univ).mem w →
    (∀ t, EqOn (τ.push p w t) 0 Ha.ki) → w = 0

theorem Admits.quiet [Cusp.Engine] [LiftAPI] (h : Admits p τ) : Quiet p τ :=
  fun {_} => LiftAPI.unique h

theorem Quiet.landed (q : Quiet p τ) {f S u v : Field} (hv : θ.Valid)
    (l : Level θ k) (h : Landed p τ k f S u) (g : Landed p τ k f S v) :
    u = v := by
  have d := h.sub g
  rw [sub_self, sub_self] at d
  refine sub_eq_zero.mp (q d.canon (d.low hv l) ?_ d.fit)
  have c := d.crown
  rw [sub_zero] at c
  exact Wave_mem_of_le c (by turf_pay hv)

theorem Landed.unique [Cusp.Engine] [LiftAPI] {f S u v : Field}
    (h : Landed p τ k f S u) (g : Landed p τ k f S v)
    (a : Admits p τ) (l : Level θ k) :
    u = v :=
  a.quiet.landed a.valid l h g

theorem Landed.shift_fit [Cusp.Engine] [TaylorAPI] {f S u : Field}
    (h : Landed p τ k f S u) (a : Admits p τ) (l : Level θ k) :
    Landed p τ k (fun t => f (t + τ.P)) (fun t => S (t + τ.P))
      (fun t => u (t + τ.P)) where
  smooth := h.smooth.advance (mapsTo_univ ..)
  canon := ⟨fun _ _ => h.canon.1 _ (mem_univ _),
    h.canon.2.advance (r := τ.P) (mapsTo_univ ..)⟩
  wave := h.wave.imp fun _ g => Wave_advance g (mapsTo_univ ..)
  plus := h.plus.imp fun _ g => WS_advance g (mapsTo_univ ..)
  crown := h.crown.imp fun _ g => Wave_advance (r := τ.P) g (mapsTo_univ ..)
  fit t := by
    rw [a.correct.push_shift (h.low a.valid l)]
    exact h.fit _

theorem periodic_cusp [Cusp.Engine] [Cusp.EmitAPI] (h : τ.Basic) :
    Function.Periodic τ.cusp τ.P := by
  intro t
  obtain ⟨_, a, b⟩ := h.tape
  simpa only [Int.cast_one, one_mul, h.periodic.shift_eq, Take.cusp] using
    (Cusp.EmitAPI.shift h.valid h.pos (Cusp.fed_const a b) 1 (t := t)
      (h.reg.view (mem_univ _))).symm

theorem Charge.none {P : ℝ} : Charge θ P 0 where
  periodic := fun _ => rfl
  per := fun _ _ _ _ => rfl
  boost := Iso_valid.zero_mem

theorem Charged.none {b : Budget} {B : Hy Box} {σ : HC (Take θ)} :
    Charged b B σ 0 where
  good := .of_forall (fun _ => Charge.none)
  size := (Iso_evValid.box B).zero

theorem Charge.fixed {f : Field} (h : Charge θ τ.P f) :
    Charged .base (Box.unit ∅) τ f where
  good := .of_forall (fun _ => h)
  size := (Iso_valid.bound_const h.boost).const_box Iso_evValid _

end Stab.Phi

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
