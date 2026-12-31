module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopSync
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopDelayAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Box estimates for machines

* `Rim` means: box estimate except the top coefficient.
* `Machine.SyncAt` for operators bounded on boxes at some spatial level:
  either synchronized pure para or synchronized actual.
  This concerns their **lower** part (`Machine.rest`), i.e. with
  the ∂t² removed. The hypotheses use very little time regularity.
  One should combine with basic vertexwise readiness conditions.
* `Machine.Turns` also supplies coefficient bounds in time.
* `BoxAPI`: IVP parameter estimates on boxes. Price:
  one extra level per axis for the inputs.
  We state also the single-axis step: if all proper faces are controlled
  one level higher, we need the top input mixed bound through just
  the target level.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Ha
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.Micro SmoothBranching.Micro SmoothBranching.Ultra
open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

/-- Box bound on the proper faces, but not necessarily the full face. -/
def Rim {E : Type*} [AddCommGroup E] [Module ℝ E]
    (R : Hy ℝ → Hy ℝ → Prop) (B : Hy Box)
    (p : Hy (Gauge E)) (x : HC E) (A : Hy ℝ) : Prop :=
  ∀ f : Hy Face, Ev (f.In B.axes) → Ev (f.axes ⊂ B.axes) →
    GBound R p (B.coeff f.axes (f.pull x)) A

namespace Machine

abbrev SyncAt (b : Budget) (B : Hy Box) (l : HC (Machine I))
    (c : Hy Shop) (q : ℝ) (T : Hy (Set ℝ)) : Prop :=
  Sync b B l c T ∨ SyncActual b B l c q T

/-- Lower part (when evaluated on classical fields). -/
def rest (l : Machine I) (u : Ground (I → ℝ)) : Ground (I → ℝ) :=
  l.op u - u.dt.dt

def Turns (b : Budget) (B : Hy Box) (l : HC (Machine I))
    (c : Hy Shop) (q : ℝ) (j : ℕ) (T : Hy (Set ℝ)) : Prop :=
  (Sync b B l c T ∧ l.lc ≲g[b, (WS 8 j T).box B] 1) ∨
  (SyncActual b B l c q T ∧ l.lc ≲g[b, (WS q j T).box B] 1 ∧
    ∀ i : Hy ℕ, Ev (B.At (i < l.delay.count)) →
      l.delay.sender i ≲g[b, (WS q j T).box B] 1)

/-- Baseline readiness with alignment. -/
structure Fleet (B : Hy Box) (l : HC (Machine I)) (c : Hy Shop)
    (T : Hy (Set ℝ)) : Prop where
  ready : Ev (B.At (l.Ready c threshold T))
  window : Ev (B.At (l.Window T))

end Machine

open Machine in
class BoxAPI : Prop where
  /-- Delay operator, boxed. -/
  delay {I : Type} [Fintype I] {b : Budget} {B : Hy Box}
      {d : HC (Delay I)} {c : Hy Shop} {T : Hy (Set ℝ)} {q : ℝ} {j n : ℕ}
      (hd : Delay.Sync b B d q T)
      (hs : ∀ i : Hy ℕ, Ev (B.At (i < d.count)) →
        d.sender i ≲g[b, (WS q j T).box B] 1)
      (hr : Ev (B.At (d.Runs c T)))
      (ht : Ev (Span T)) (hn : Ev (B.dim ≤ n))
      {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {A : Hy ℝ} {u : HC (Ground (I → ℝ))}
      (hu : GBound R ((Wave 1 T).box B) u A) :
    GBound R ((WS q j T).box B) (d.actL u) A

  rest {I : Type} [Fintype I] {b : Budget} {B : Hy Box}
      {l : HC (Machine I)} {c : Hy Shop} {T : Hy (Set ℝ)} {q : ℝ} {j n : ℕ}
      (ht : Turns b B l c q j T) (hr : Fleet B l c T)
      (hq : 12 ≤ q) (hs : Ev (Span T)) (hn : Ev (B.dim ≤ n))
      {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {A : Hy ℝ} {u : HC (Ground (I → ℝ))}
      (hu : Ev (B.At (u.Class 2 T)))
      (hw : GBound R ((WS (q + 2) j T).box B) u A)
      (hv : GBound R ((WS (q + 1) j T).box B) u.dt A) :
    GBound R ((WS q j T).box B) (l.rest u) A

  rest_cont {I : Type} [Fintype I] {l : Machine I} {c : Shop} {T : Set ℝ}
      {r : ℝ} (h : l.Ready c r T) (hw : l.Window T) (hs : Span T)
      {u : Ground (I → ℝ)} (hu : u.Class 2 T) (hv : (Wave 20 T).mem u) :
    ContinuousOn (l.rest u) T

  boot {I : Type} [Fintype I] {b : Budget} {B : Hy Box}
      {l : HC (Machine I)} {c : Hy Shop} {T : Hy (Set ℝ)} {s : ℝ} {j n : ℕ}
      (ht : ∀ i ≤ j, Turns b B l c (s - i - 2) i T) (hr : Fleet B l c T)
      (hs : j + 20 ≤ s) (hT : Ev (Span T)) (hn : Ev (B.dim ≤ n))
      {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {A : Hy ℝ} {f u : HC (Ground (I → ℝ))}
      (hu : Ev (B.At (l.Sol c 20 T f u)))
      (hw : GBound R ((Wave s T).box B) u A)
      (hf : GBound R ((Tri (s - 2) j T).box B) f A) :
    GBound R ((Tri s (j + 2) T).box B) u A

  /-- Freeze at the initial corner and treat the mixed commutator
  terms as forcing. -/
  rim {I : Type} [Fintype I] {b : Budget} {B : Hy Box}
      {l : HC (Machine I)} {c : Hy Shop} {T : Hy (Set ℝ)} {s : ℝ} {n : ℕ}
      (h : SyncAt b B l c (s - 1) T) (hr : Fleet B l c T)
      (hs : 20 ≤ s) (ht : Ev (Span T)) (hn : Ev (B.dim ≤ n))
      {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {A : Hy ℝ} {f u : HC (Ground (I → ℝ))}
      (hu : Ev (B.At (l.Sol c 20 T f u)))
      (hw : Rim R B (Wave (s + 1) T) u A)
      (hf : GBound R (c.erase.force s T) (B.coeff B.axes f) A) :
    ∃ g : Hy (Ground (I → ℝ)), GBound R (c.erase.force s T) g A ∧
      Ev ((vertex ∅ l).Sol c 20 T g (B.coeff B.axes u))

/-! ## Rim rules -/

variable {b : Budget} {R : Hy ℝ → Hy ℝ → Prop} {B : Hy Box} {A : Hy ℝ} {n : ℕ}

namespace Rim

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {p q : Hy (Gauge E)} {x : HC E}

theorem of_box (h : GBound R (p.box B) x A) : Rim R B p x A :=
  fun _ hf _ => h.face_coeff hf

theorem of_faces
    (h : ∀ f : Hy Face, Ev (f.In B.axes) → Ev (f.axes ⊂ B.axes) →
      GBound R (p.box (f.box B)) (f.pull x) A) :
    Rim R B p x A :=
  fun f hf hl => (h f hf hl).coeff (s := f.axes) .subset_fin_rfl

theorem map (h : Rim R B p x A)
    (hm : Ev (∀ (e : E) (C : ℝ), p e C → q e C)) :
    Rim R B q x A :=
  fun f hf hl => (h f hf hl).map (by filter_upwards [hm] with _ hm using hm _)

theorem of_dim_zero (hz : Ev (B.dim = 0)) : Rim R B p x A := by
  intro f _ hl
  obtain ⟨_, hz, hl⟩ := (hz.and hl).exists
  exact ((Nat.not_lt_zero _) ((Finset.card_lt_card hl).trans_eq hz)).elim

private theorem full_pull {f : Face} {B : Box} (hf : f.In B.axes)
    (he : f.axes = B.axes) (x : Cu E) :
    B.coeff B.axes x = B.coeff f.axes (f.pull x) := by
  have ha : f.anchor = ∅ := by
    ext i
    exact ⟨fun hi => (Finset.disjoint_left.mp hf.disjoint (he.symm ▸ hf.anchor hi) hi).elim,
      by simp⟩
  rw [← he]
  apply B.coeff_congr
  intro _ hs
  rw [f.pull_eq x hs, ha, cshift_empty]

theorem finish [GRel R b] (h : Rim R B p x A) (hp : EvValid p)
    (ht : GBound R p (B.coeff B.axes x) A) :
    GBound R (p.box B) x A := by
  apply hp.box_iff.mpr
  intro f hf
  by_cases he : Ev (f.axes = B.axes)
  · exact ht.congr (by filter_upwards [hf, he] with _ hf he using full_pull hf he x)
  · exact h f hf (by
      filter_upwards [hf, ev_not.mpr he] with _ hf he
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hf.axes, he⟩)

end Rim

/-! ## IVP on boxes -/

namespace Machine

variable {B' : Hy Box} {F : Hy Face} {l : HC (Machine I)} {c : Hy Shop}
  {T T' : Hy (Set ℝ)} {q q' r s : ℝ} {a z : Hy ℝ}

theorem SyncAt.weaken (h : SyncAt b B l c q T)
    (hq : q' ≤ q) (ht : Ev (T' ⊆ T)) : SyncAt b B l c q' T' :=
  h.imp (fun h => h.restrict ht) (fun h => h.weaken hq ht)

theorem SyncAt.of_le (h : SyncAt b B l c q T)
    (hq : q' ≤ q) : SyncAt b B l c q' T :=
  h.weaken hq (Ev.of_forall id)

theorem SyncAt.erase (h : SyncAt b B l c q T) : SyncAt b B l c.erase q T :=
  h.imp Sync.erase SyncActual.erase

theorem SyncAt.pull (h : SyncAt b B l c q T)
    (hf : Ev (F.Fits B' B)) : SyncAt b B' (F.pull l) c q T :=
  h.imp (fun h => h.pull hf) (fun h => h.pull hf)

theorem Planned.fleet (h : Planned b B l c r a z) : Fleet B l c (Icc a z) where
  ready := by filter_upwards [h.ready] with _ h _ hv using (h hv).of_le le_rfl (h hv).reg
  window := by filter_upwards [h.aligned] with _ h _ hv using Delay.window_Icc (h hv)

variable [BoxAPI] [GRel R b] {f u : HC (Ground (I → ℝ))}

theorem SyncAt.ivp_rim
    (h : SyncAt b B l c (s - 1) (Icc a z))
    (hr : Fleet B l c (Icc a z)) (hs : 20 ≤ s) (hn : Ev (B.dim ≤ n))
    (haz : Ev (a < z)) (hl : z - a ≲[b] 1)
    (hp : Bid b (vertex ∅ l) c s a z)
    (hu : Ev (B.At (l.Sol c 20 (Icc a z) f u)))
    (hw : Rim R B (Wave (s + 1) (Icc a z)) u A)
    (hx : GBound R (Phase.gauge s) (B.coeff B.axes (u.pair a)) A)
    (hf : GBound R (c.erase.force s (Icc a z)) (B.coeff B.axes f) A) :
    GBound R ((Wave s (Icc a z)).box B) u A := by
  obtain ⟨g, hg, he⟩ := BoxAPI.rim h hr hs (haz.mono (fun h => Span.Icc h)) hn hu hw hf
  have hw' : Rim R B (Wave s (Icc a z)) u A :=
    hw.map (Ev.of_forall fun _ _ h => Wave_of_le h (le_add_of_nonneg_right zero_le_one))
  apply hw'.finish (Ev.of_forall Wave_valid)
  apply hp.erase.force hl hs (by filter_upwards [he] with _ he using he.erase) _ hg
  apply hx.congr
  filter_upwards [haz, hu, he] with _ haz hu he
  have ha := left_mem_Icc.mpr haz.le
  rw [← he.class_one.trace_eq ha]
  conv_rhs => rw [Box.coeff, map_smul, map_cdif, ← Box.coeff]
  exact B.coeff_congr fun _ hv => ((hu hv).class_one.trace_eq ha).symm

/-- IVP box estimate up to dimension n, losing n derivatives. -/
theorem Planned.ivp {t : ℝ}
    (h : Planned b B l c r a z)
    (hy : SyncAt b B l c (t - 1) (Icc a z))
    (hr : Ev (B.At (l.Reaches r t)))
    (hs : 20 ≤ s) (ht : s + n ≤ t) (hn : Ev (B.dim ≤ n))
    (hu : Ev (B.At (l.Sol c 20 (Icc a z) f u)))
    (hx : GBound R ((Phase.gauge t).box B) (u.pair a) A)
    (hf : GBound R ((c.erase.force t (Icc a z)).box B) f A) :
    GBound R ((Wave s (Icc a z)).box B) u A := by
  induction n using Nat.strong_induction_on generalizing s B l u f with
  | h n ih =>
    have hst : s ≤ t := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans ht
    have hp := h.empty
    refine (hy.of_le (sub_le_sub_right hst 1)).ivp_rim h.fleet hs hn hp.order hp.span
      (hp.bid s ((by norm_num : (1:ℝ) ≤ 20).trans hs) ?_) hu ?_ ?_ ?_
    · filter_upwards [hr] with _ hr using (hr.vertex (Finset.empty_subset _)).of_le hst
    · apply Rim.of_faces
      intro F hh hlt
      have hdim : Ev ((F.box B).dim < n) := by
        filter_upwards [hlt, hn] with _ hlt hn using (Finset.card_lt_card hlt).trans_le hn
      have hn' : 1 ≤ n := by obtain ⟨_, hd⟩ := hdim.exists; exact (Nat.zero_le _).trans_lt hd
      have hh' : Ev (F.Fits (F.box B) B) := hh.mono (fun h => h.fits)
      refine ih (n - 1) (Nat.sub_lt hn' (by decide)) (f := F.pull f)
        (h.pull hh') (hy.pull hh') ?_ (hs.trans (le_add_of_nonneg_right zero_le_one)) ?_ ?_ ?_
        (hx.box_restrict (Ev.of_forall Phase.gauge_valid) hh)
        (hf.box_restrict (Ev.of_forall Shop.force_valid) hh)
      · filter_upwards [hr, hh] with _ hr hh _ _ using hh.pull hr
      · rwa [Nat.cast_sub hn', Nat.cast_one, add_assoc, add_sub_cancel]
      · exact hdim.mono fun hd => Nat.le_sub_one_of_lt hd
      · filter_upwards [hu, hh] with _ hu hh _ _ using hh.pull hu
    · exact (hx.coeff .subset_fin_rfl).map (Ev.of_forall (fun _ h => Phase.gauge_of_le h hst))
    · exact (hf.coeff .subset_fin_rfl).map (Ev.of_forall (fun _ h => Shop.force_of_le h hst))

theorem Planned.solve [RunAPI] {t : ℝ} {x : HC (Phase (I → ℝ))}
    (h : Planned b B l c r a z)
    (hy : SyncAt b B l c (t - 1) (Icc a z))
    (hr : Ev (B.At (l.Reaches r t)))
    (hs : 20 ≤ s) (ht : s + n ≤ t) (hn : Ev (B.dim ≤ n))
    (hx : GBound R ((c.state t a).box B) x A)
    (hf : GBound R ((c.force t (Icc a z)).box B) f A) :
    GBound R ((Wave s (Icc a z)).box B) (l.solve c a z (x, f)) A := by
  have hv : Ev (B.At (l.Sol c 20 (Icc a z) f (l.solve c a z (x, f)) ∧
      (l.solve c a z (x, f)).pair a = x)) := by
    have h20 := hs.trans ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans ht)
    apply ev_at.mpr
    intro S hS
    have hp := h S hS
    filter_upwards [hp.ready, hp.order, hp.aligned, (hx.vertex hS).mem, (hf.vertex hS).mem]
      with _ hw hz ha hx hf
    exact hw.solve hz ha (Shop.state_mem_of_le hx h20) (Shop.force_mem_of_le hf h20)
  refine h.ivp hy hr hs ht hn
    (by filter_upwards [hv] with _ hv _ hv' using (hv hv').1) ?_ (hf.map ?_)
  · have hx' : GBound R ((Phase.gauge t).box B) x A :=
      hx.map (Ev.of_forall fun _ hu F hF => (hu F hF).2)
    exact hx'.box_congr (by filter_upwards [hv] with _ hv _ hv' using (hv hv').2.symm)
  · exact Ev.of_forall fun _ hu F hF => Shop.force_erase (hu F hF)

end Machine
end Ha
end

/-! ## Some conversions for Wave boxes -/

open SmoothBranching

open Set Branching.Ground SmoothBranching.Ground Branching.Micro SmoothBranching.Micro SmoothBranching.Ultra

namespace Ultra.Box
open SmoothBranching.Ultra.Box

variable (b : Box) {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem map_coeff_linear (s : Finset ℕ) (L : E →ₗ[ℝ] F) (x : Cu E) :
    L (b.coeff s x) = b.coeff s (L x) := by
  rw [coeff, map_smul, map_cdif]; rfl

theorem coeff_submodule {s : Finset ℕ} (M : Submodule ℝ E) {x : Cu E}
    (h : OnCube s (x ∈ M)) : b.coeff s x ∈ M :=
  M.smul_mem _ (M.sum_mem fun _ ht => zsmul_mem (h.vertex (Finset.mem_powerset.mp ht)) _)

theorem coeff_closed {s : Finset ℕ} {x : Cu E}
    (P : E → Prop) (hz : P 0)
    (ha : ∀ {x y}, P x → P y → P (x + y)) (hm : ∀ (a : ℝ) {x}, P x → P (a • x))
    (h : OnCube s (P x)) : P (b.coeff s x) :=
  b.coeff_submodule { carrier := {x | P x}, zero_mem' := hz, add_mem' := ha, smul_mem' := hm }
    h

end Ultra.Box

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Ground

variable {T : Set ℝ} {t : ℝ} {u : Cu (Ground E)} {b : Box} {S : Finset ℕ}

theorem coeff_class_wp {k : ℕ} (h : OnCube S (u.Class k T)) :
    (b.coeff S u).Class k T :=
  b.coeff_closed (fun v : Ground E => v.Class k T) Class.zero
    (fun hx hy => hx.add hy) (fun a _ hx => hx.smul a) h

theorem coeff_pair (h : OnCube S (u.Class 1 T)) (ht : t ∈ T) :
    b.coeff S (u.pair t) = (b.coeff S u).pair t := by
  rw [← (coeff_class_wp h).trace_eq ht, b.map_coeff_linear]
  exact b.coeff_congr fun _ hx => ((h hx).trace_eq ht).symm

private theorem coeff_dt_wp (h : OnCube S (u.Class 1 T)) :
    EqOn (b.coeff S u.dt) (b.coeff S u).dt T := by
  intro t ht
  let π : Phase E →ₗ[ℝ] V 3 → E := LinearMap.snd _ _ _
  let L : Ground E →ₗ[ℝ] V 3 → E := LinearMap.proj t
  change L (b.coeff S u.dt) = π ((b.coeff S u).pair t)
  rw [← coeff_pair h ht, b.map_coeff_linear, b.map_coeff_linear]
  rfl

variable {s A : ℝ}

theorem box_wave_class (h : (Wave s T).box b u A) : b.At (u.Class 1 T) :=
  fun _ hx => (Gauge.box_vertex h hx).smooth

theorem box_wave_pair (h : (Wave s T).box b u A) (ht : t ∈ T) :
    (Phase.gauge s).box b (u.pair t) A := by
  intro f hf
  have hc : OnCube f.axes ((f.pull u).Class 1 T) := fun _ _ => hf.pull (box_wave_class h)
  change Phase.gauge s (b.coeff f.axes ((f.pull u).pair t)) A
  rw [coeff_pair hc ht]
  exact (h f hf).pair t ht

theorem box_wave_iff :
    (Wave s T).box b u A ↔ b.At (u.Class 1 T) ∧
      (WS s 0 T).box b u A ∧ (WS (s - 1) 0 T).box b u.dt A := by
  constructor
  · intro h
    refine ⟨box_wave_class h, fun f hf => (Wave_iff.mp (h f hf)).2.1, fun f hf => ?_⟩
    have hc : OnCube f.axes ((f.pull u).Class 1 T) := fun _ _ => hf.pull (box_wave_class h)
    exact WS_congr (Wave_iff.mp (h f hf)).2.2 (coeff_dt_wp hc).symm
  · rintro ⟨hc, hu, hv⟩ f hf
    have hc : OnCube f.axes ((f.pull u).Class 1 T) := fun _ _ => hf.pull hc
    exact Wave_iff.mpr ⟨coeff_class_wp hc, hu f hf, WS_congr (hv f hf) (coeff_dt_wp hc)⟩

end Ground

namespace Ultra.GBound
open SmoothBranching.Ultra.GBound

variable {R : Hy ℝ → Hy ℝ → Prop}
  {B : Hy Box} {s : Hy ℝ} {T : Hy (Set ℝ)} {u : HC (Ground E)} {A : Hy ℝ}

theorem box_wave_pair (h : GBound R ((Wave s T).box B) u A)
    {t : Hy ℝ} (ht : Ev (t ∈ T)) :
    GBound R ((Phase.gauge s).box B) (u.pair t) A :=
  h.map (by filter_upwards [ht] with _ ht _ h using Ground.box_wave_pair h ht)

theorem box_wave_ws (h : GBound R ((Wave s T).box B) u A) :
    GBound R ((WS s 0 T).box B) u A :=
  h.map (Ev.of_forall (fun _ h => (box_wave_iff.mp h).2.1))

theorem box_wave_dt (h : GBound R ((Wave s T).box B) u A) :
    GBound R ((WS (s - 1) 0 T).box B) u.dt A :=
  h.map (Ev.of_forall (fun _ h => (box_wave_iff.mp h).2.2))

theorem box_wave {b : Budget} [GRel R b]
    (hu : GBound R ((WS s 0 T).box B) u A)
    (hv : GBound R ((WS (s - 1) 0 T).box B) u.dt A)
    (hc : Ev (B.At (u.Class 1 T))) :
    GBound R ((Wave s T).box B) u A := by
  obtain ⟨C, hu, hC⟩ := hu
  obtain ⟨D, hv, hD⟩ := hv
  refine ⟨C+D, ?_, GRel.add hC hD⟩
  filter_upwards [hc, hu, hv] with _ hc hu hv
  have hC := (WS_valid.box B).nonneg hu
  have hD := (WS_valid.box B).nonneg hv
  exact box_wave_iff.mpr ⟨hc, (WS_valid.box B).mono hu (le_add_of_nonneg_right hD),
    (WS_valid.box B).mono hv (le_add_of_nonneg_left hC)⟩

theorem box_wave_of_le (h : GBound R ((Wave s T).box B) u A)
    {s' : Hy ℝ} (hs : Ev (s' ≤ s)) :
    GBound R ((Wave s' T).box B) u A :=
  h.map (by filter_upwards [hs] with _ hs _ h f hf using Wave_of_le (h f hf) hs)

theorem box_wave_mono (h : GBound R ((Wave s T).box B) u A)
    {T' : Hy (Set ℝ)} (ht : Ev (T' ⊆ T)) :
    GBound R ((Wave s T').box B) u A :=
  h.map (by filter_upwards [ht] with _ ht _ h f hf using Wave_mono (h f hf) ht)

end Ultra.GBound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
