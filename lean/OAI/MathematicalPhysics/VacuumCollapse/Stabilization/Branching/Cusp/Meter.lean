module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWaveDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp

open scoped Names

open_stabilization_methods

/-!
# Cusp engine estimates: API

Use `Hy` bounds with ordinary parameters and fixed period, cutoff,
support bounds, tape growth index, slab and regularity. See Hc4–6 and V.F2–3.

* `FieldBoxAPI`: estimates in mixed temporal and cube norms for slot
  transport.
* `SolveBoxAPI`: linear evolution, periodic solution near a reference,
  raw nonlinear solution by correction of approximate trajectories.
* `PlaybackAPI`: bounds for play, in particular with high spatial
  regularity.
* `SecantAPI`: convergence of quotients to the tangent quantities.
* `ParaAPI`: cancellation gain in the paradifferential residual.

It suffices that reads (at the tip) stay in a compact set of good reads,
even if field norms grow with the budget. In nonlinear evolution, also
ask for proximity to a reference; no such hypothesis for linear evolution.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame Set Filter SmoothBranching.Ultra
open SmoothBranching.Ground (Span Iso Rg WS)
open SmoothBranching.Gauge (ofNorm)
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Fast

variable {θ : Turf}

/-! ## Compactness criteria -/

/-- The finite jet reads stay in a fixed compact of good configurations.
Use a compact on a slightly longer jet than needed by the slots. -/
def Focused (B : Hy Box) (T : Set ℝ) (i : HC (Input θ)) : Prop :=
  ∃ K : Set (Lens θ (focus θ)), IsCompact K ∧ (∀ a ∈ K, a.Fine) ∧
    Ev (B.At (∀ t ∈ T, i.lens (focus θ) t ∈ K))

/-- The distinguishing compactness condition for cusp-play estimates.
Includes the footprint requirement at a fixed cutoff scale. -/
def Sleeve (B : Hy Box) (T : Set ℝ) (cut : ℝ) (i : HC (Input θ)) : Prop :=
  ∃ K : Set (Lens θ (focus θ)), IsCompact K ∧ (∀ a ∈ K, a.view.Well cut) ∧
    Ev (B.At (∀ t ∈ T, i.lens (focus θ) t ∈ K))

/-- Just the value reads. -/
def Visor (B : Hy Box) (T : Set ℝ) (cut : ℝ) (i : HC (Input θ)) : Prop :=
  ∃ K : Set (View θ), IsCompact K ∧ (∀ w ∈ K, w.Well cut) ∧
    Ev (B.At (∀ t ∈ T, i.view t ∈ K))

/-- Lenses close at every time in the slab. -/
def Like (T : Set ℝ) (i j : Hy (Input θ)) : Prop :=
  ∀ t : Hy ℝ, Ev (t ∈ T) → ‖i.lens (focus θ) t - j.lens (focus θ) t‖ ≺₀ 1

/-- Close ignoring the wave slots. -/
def LikeFrame (T : Set ℝ) (i j : Hy (Input θ)) : Prop :=
  Like T (i.setWave 0) (j.setWave 0)

section
variable {B : Hy Box} {T : Set ℝ} {cut : ℝ} {i : HC (Input θ)}

lemma Sleeve.focused (h : Sleeve B T cut i) : Focused B T i := by
  obtain ⟨K, hk, ha, hi⟩ := h
  exact ⟨K, hk, fun _ hx => (ha _ hx).toFine, hi⟩

lemma Sleeve.visor (h : Sleeve B T cut i) : Visor B T cut i := by
  obtain ⟨K, hk, ha, hi⟩ := h
  refine ⟨Lens.view '' K, hk.image Lens.viewL.continuous, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact ha _ hx
  · filter_upwards [hi] with _ h
    exact fun _ hv t ht => ⟨_, h hv _ ht, Input.view_lens _⟩

private lemma fine_of {i : Input θ} (h : ∀ t ∈ T, (i.view t).Fine)
    (ht : T.Nonempty) : i.Fine T := by
  obtain ⟨_, ht⟩ := ht
  exact ⟨(h _ ht).bright, fun _ hu => (h _ hu).ok, fun _ hu => (h _ hu).good⟩

lemma Focused.fine (h : Focused B T i) (ht : T.Nonempty) : Ev (B.At (i.Fine T)) := by
  obtain ⟨_, _, ha, hi⟩ := h
  filter_upwards [hi] with _ h
  intro _ hv
  exact fine_of (fun t ht => by simpa [Lens.Fine] using ha _ (h hv t ht)) ht

lemma Visor.well (h : Visor B T cut i) (ht : T.Nonempty) :
    Ev (B.At (i.Well cut T)) := by
  obtain ⟨_, _, ha, hi⟩ := h
  filter_upwards [hi] with _ h
  intro _ hv
  have w t (ht : t ∈ T) := ha _ (h hv t ht)
  exact ⟨fine_of (fun t h => (w t h).toFine) ht, (w _ ht.some_mem).pos,
    fun t h => (w t h).small⟩

lemma Sleeve.mono (h : Sleeve B T cut i) {T' : Set ℝ} (ht : T' ⊆ T) :
    Sleeve B T' cut i := by
  obtain ⟨K, hk, ha, hi⟩ := h
  refine ⟨K, hk, ha, ?_⟩
  filter_upwards [hi] with _ h
  exact fun _ hv _ hu => h hv _ (ht hu)

end

lemma Sleeve.of_like {B : Hy Box} {T : Set ℝ} {cut : ℝ} {i j : HC (Input θ)}
    (h : Sleeve B T cut i)
    (hm : ∀ v : Hy (Finset ℕ), Ev (v ⊆ B.axes) → Like T (vertex v j) (vertex v i)) :
    Sleeve B T cut j := by
  obtain ⟨K, hk, ha, hi⟩ := h
  have ho : IsOpen {a : Lens θ (focus θ) | a.view.Well cut} :=
    isOpen_iff_mem_nhds.mpr fun _ hx => Lens.viewL.continuous.continuousAt (View.Well.eventually hx)
  obtain ⟨r, hr, hs⟩ := hk.exists_cthickening_subset_open ho (fun _ hx => ha _ hx)
  refine ⟨_, hk.cthickening, fun _ hx => hs hx, ?_⟩
  simp only [Box.At, onCube_iff, vertex]
  refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  filter_upwards [hi, hv, ht, hm v hv t ht hr] with _ hi hv ht he
  exact Metric.mem_cthickening_of_dist_le _ _ _ _ (hi.vertex hv t ht) (by simpa [dist_eq_norm, vertex] using he)

lemma Input.Base.continuous_lens {i : Input θ} {T : Set ℝ} (h : i.Base T)
    (hq : i.QClass 0 T) :
    ContinuousOn (i.lens (focus θ)) T := by
  have hf : 0 + focus θ ≤ buffer θ := by unfold focus buffer; omega
  intro _ ht
  exact (Input.cd_lens ((h.reg.of_le hf).tip ht) (hq _ ht)).continuousAt.continuousWithinAt

lemma Input.Reg.sleeve {i : Input θ} {cut} {T : Set ℝ} (h : i.Reg cut T)
    (hq : i.QClass 0 T) (hT : IsCompact T) (B : Hy Box) :
    Sleeve B T cut i := by
  refine ⟨_, hT.image_of_continuousOn (h.baseReg.continuous_lens hq), ?_,
    .of_forall (fun _ _ ht => ⟨_, ht, rfl⟩)⟩
  rintro _ ⟨t, ht, rfl⟩
  simpa using h.toWell.view ht

lemma Input.Periodic.lens {i : Input θ} {P : ℝ} (h : i.Periodic P)
    (n : ℕ) : Function.Periodic (i.lens n) P := by
  intro t
  rw [← Input.lens_shift, h.shift_eq]

lemma Sleeve.periodic {B : Hy Box} {cut P : ℝ} {i : HC (Input θ)} (hp : 0 < P)
    (h : Sleeve B (Icc 0 P) cut i)
    (hi : Ev (B.At (i.Periodic P))) :
    Sleeve B univ cut i := by
  obtain ⟨K, hk, ha, hh⟩ := h
  refine ⟨K, hk, ha, ?_⟩
  filter_upwards [hh, hi] with _ hh hi
  intro _ hv t _
  have he := ((hi hv).lens (focus θ)).image_Icc hp 0
  rw [zero_add] at he
  have hm := he.superset (mem_range_self (f := i.lens (focus θ)) t)
  obtain ⟨s, hs, he⟩ := hm
  rw [← he]
  exact hh hv s hs

lemma Input.Reg.sleeve_univ {i : Input θ} {cut P} (h : i.Reg cut univ)
    (hq : i.QClass 0 univ) (hp : 0 < P) (hi : i.Periodic P) (B : Hy Box) :
    Sleeve B univ cut i :=
  .periodic hp ((h.mono (subset_univ _)).sleeve (hq.mono (subset_univ _)) isCompact_Icc B)
    (.of_forall (fun _ => hi))

/-! ## Input estimates -/

/-- Box bounds on the external fields and rates. -/
structure Load (b : Budget) (B : Hy Box) (T : Set ℝ) (m : ℕ)
    (i : HC (Input θ)) (c : Hy ℝ) : Prop where
  r : i.r ≲g[b, ofNorm.box B] c
  s : i.s ≲g[b, (Iso m T).box B] c
  u : i.u ≲g[b, (Iso m T).box B] c

/-- Box bounds including the slots. -/
structure Sized (b : Budget) (B : Hy Box) (T : Set ℝ) (m k : ℕ)
    (i : HC (Input θ)) (c : Hy ℝ) : Prop extends Load b B T m i c where
  q : i.q ≲g[b, (ofNorm.cube k T).box B] c

/-- Negligible to the indicated orders. -/
structure HushAt (T : Set ℝ) (m k : ℕ) (i : Hy (Input θ)) : Prop where
  r : ‖i.r‖ ≺₀ 1
  s : i.s ≺₀g[Iso m T] 1
  u : i.u ≺₀g[Iso m T] 1
  q : i.q ≺₀g[ofNorm.cube k T] 1

abbrev Hush (T : Set ℝ) : Hy (Input θ) → Prop :=
  HushAt T (buffer θ) 2

section
variable {b : Budget} {B : Hy Box} {T T' : Set ℝ} {i : HC (Input θ)}
  {m k m' k' : ℕ} {c : Hy ℝ}

lemma Load.of_le (h : Load b B T m i c) (hm : m' ≤ m) :
    Load b B T m' i c :=
  ⟨h.r, h.s.map (.of_forall (fun _ h f hf => Ground.Iso_of_le (h f hf) hm)),
    h.u.map (.of_forall (fun _ h f hf => Ground.Iso_of_le (h f hf) hm))⟩

lemma Load.mono (h : Load b B T m i c) (ht : T' ⊆ T) :
    Load b B T' m i c :=
  ⟨h.r, h.s.map (.of_forall (fun _ h f hf => Ground.Iso_mono (h f hf) ht)),
    h.u.map (.of_forall (fun _ h f hf => Ground.Iso_mono (h f hf) ht))⟩

lemma Sized.of_le (h : Sized b B T m k i c) (hm : m' ≤ m) (hk : k' ≤ k) :
    Sized b B T m' k' i c :=
  ⟨h.toLoad.of_le hm, h.q.map (.of_forall (fun _ h f hf => Gauge.cube_of_le (h f hf) hk))⟩

lemma Sized.mono (h : Sized b B T m k i c) (ht : T' ⊆ T) :
    Sized b B T' m k i c :=
  ⟨h.toLoad.mono ht, h.q.map (.of_forall (fun _ h f hf => Gauge.cube_mono (h f hf) ht))⟩

end

/-! ## Slot field estimates -/

class FieldBoxAPI [Engine] : Prop where
  lens {θ : Turf} (hθ : θ.Valid) {b : Budget} {B : Hy Box}
      (hd : Ev (B.dim ≤ θ.B)) {T : Set ℝ} (hT : Span T)
      {k : ℕ} {i : HC (Input θ)}
      (hi : Ev (B.At (i.Class (buffer θ) T)))
      (hb : Sized b B T (k + buffer θ) k i 1) :
    i.lens (focus θ) ≲g[b, (ofNorm.cube k T).box B] 1
  field {θ : Turf} (hθ : θ.Valid) {b : Budget} {B : Hy Box}
      (hd : Ev (B.dim ≤ θ.B)) {T : Set ℝ} (hT : Span T)
      {k : ℕ} {i : HC (Input θ)} (hf : Focused B T i)
      (hi : Ev (B.At (i.Class (buffer θ) T)))
      (hb : Sized b B T (k + buffer θ) k i 1) :
    i.field ≲g[b, (ofNorm.cube k T).box B] 1
  boot {θ : Turf} (hθ : θ.Valid) {b : Budget} {B : Hy Box}
      (hd : Ev (B.dim ≤ θ.B)) {T : Set ℝ} (hT : Span T)
      {k : ℕ} {i : HC (Input θ)} (hf : Focused B T i)
      (hi : Ev (B.At (i.Class (buffer θ) T)))
      (hb : Sized b B T (k + buffer θ) 0 i 1)
      (hq : Ev (B.At (∀ t ∈ T, DifferentiableAt ℝ i.q t)))
      (he : i.err ≲g[b, (ofNorm.cube k T).box B] 1) :
    i.q ≲g[b, (ofNorm.cube (k + 1) T).box B] 1
  dlens {θ : Turf} (hθ : θ.Valid) {b : Budget} {B : Hy Box}
      (hd : Ev (B.dim ≤ θ.B)) {T : Set ℝ} (hT : Span T)
      {k : ℕ} {i v : HC (Input θ)}
      (hi : Ev (B.At (i.Class (buffer θ) T)))
      (hb : Sized b B T (k + buffer θ) k i 1)
      (hv : Ev (B.At (v.Class (buffer θ) T)))
      {c : Hy ℝ} (hc : Sized b B T (k + buffer θ) k v c) :
    i.dlens v (focus θ) ≲g[b, (ofNorm.cube k T).box B] c
  dfield {θ : Turf} (hθ : θ.Valid) {b : Budget} {B : Hy Box}
      (hd : Ev (B.dim ≤ θ.B)) {T : Set ℝ} (hT : Span T)
      {k : ℕ} {i v : HC (Input θ)} (hf : Focused B T i)
      (hi : Ev (B.At (i.Class (buffer θ) T)))
      (hb : Sized b B T (k + buffer θ) k i 1)
      (hv : Ev (B.At (v.Class (buffer θ) T)))
      {c : Hy ℝ} (hc : Sized b B T (k + buffer θ) k v c) :
    i.dfield v ≲g[b, (ofNorm.cube k T).box B] c
  dboot {θ : Turf} (hθ : θ.Valid) {b : Budget} {B : Hy Box}
      (hd : Ev (B.dim ≤ θ.B)) {T : Set ℝ} (hT : Span T)
      {k : ℕ} {i v : HC (Input θ)} (hf : Focused B T i)
      (hi : Ev (B.At (i.Class (buffer θ) T)))
      (hb : Sized b B T (k + buffer θ) k i 1)
      (hv : Ev (B.At (v.Class (buffer θ) T)))
      {c : Hy ℝ} (hc : Sized b B T (k + buffer θ) 0 v c)
      (hvq : Ev (B.At (∀ t ∈ T, DifferentiableAt ℝ v.q t)))
      (he : i.derr v ≲g[b, (ofNorm.cube k T).box B] c) :
    v.q ≲g[b, (ofNorm.cube (k + 1) T).box B] c

/-! ## Solved slot estimates -/

/-- Nonlinear correction objectives without box estimates. -/
structure Corrects [Engine] (T : Set ℝ) (s : ℝ) (i : Input θ)
    (q : ℝ → Slots θ) : Prop where
  motion : (i.setQ q).Motion T
  init : q s = i.q s

class SolveBoxAPI [Engine] : Prop where
  linear {θ : Turf} (hθ : θ.Valid) {b : Budget} {B : Hy Box}
      (hd : Ev (B.dim ≤ θ.B)) {T : Set ℝ} (hT : Span T) (ht : IsCompact T)
      {k : ℕ} {i v : HC (Input θ)} (hf : Focused B T i)
      (hi : Ev (B.At (i.Class (buffer θ) T)))
      (hb : Sized b B T (k + buffer θ) k i 1)
      (hq : Ev (B.At (ContinuousOn i.q T)))
      (hv : Ev (B.At (v.Class (buffer θ) T)))
      {c : Hy ℝ} (hc : Load b B T (k + buffer θ) v c)
      (hl : Ev (B.At (i.DLaw v T)))
      {s : Hy ℝ} (hs : Ev (s ∈ T))
      (hw : v.q s ≲g[b, ofNorm.box B] c) :
    v.q ≲g[b, (ofNorm.cube (k + 1) T).box B] c
  /-- Continuity at the periodic reference. -/
  cast_like {θ : Turf} (hθ : θ.Valid) {i : Input θ} {P}
      (hi : i.Prepared P) (hl : i.Law univ)
      {j : Hy (Input θ)} (hj : Ev (j.Prepared P))
      (hm : LikeFrame (Icc 0 P) j i) :
    Like univ (j.cast P) i
  cast_tiny {θ : Turf} (hθ : θ.Valid) {i : Input θ} {P}
      (hi : i.Prepared P) (hl : i.Law univ)
      {j j' : Hy (Input θ)} (hj : Ev (j.Prepared P)) (hj' : Ev (j'.Prepared P))
      (hm : LikeFrame (Icc 0 P) j i) (hm' : LikeFrame (Icc 0 P) j' i)
      {b : Budget}
      (ht : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 P) →
        ‖(j.setWave 0).lens (focus θ) t - (j'.setWave 0).lens (focus θ) t‖ ≺₀[b] 1) :
    ∀ t : Hy ℝ, ‖(j.cast P).lens (focus θ) t - (j'.cast P).lens (focus θ) t‖ ≺₀[b] 1
  /-- Cube estimates for casting near a reference. Frame slots
  themselves also obey their law, so knowing them at order zero suffices. -/
  cast {θ : Turf} (hθ : θ.Valid) {b : Budget} {B : Hy Box}
      (hd : Ev (B.dim ≤ θ.B))
      {i : Input θ} {P} (hi : i.Prepared P) (hl : i.Law univ)
      {k : ℕ} {j : HC (Input θ)} (hj : Ev (B.At (j.Prepared P)))
      (hm : ∀ v : Hy (Finset ℕ), Ev (v ⊆ B.axes) →
        LikeFrame (Icc 0 P) (vertex v j) i)
      (hb : Load b B univ (k + buffer θ) j 1)
      (hf : j.frame ≲g[b, (ofNorm.cube 0 univ).box B] 1) :
    (j.cast P).q ≲g[b, (ofNorm.cube (k + 1) univ).box B] 1
  /-- Correct a trial cube, close to a fixed solution on the slab,
  to an exact solution. The error bound involving c is only vertexwise. -/
  correct {θ : Turf} (hθ : θ.Valid) {B : Hy Box} (hd : Ev (B.dim ≤ θ.B))
      {T : Set ℝ} (hT : Span T) (ht : IsCompact T)
      {i : Input θ} (hi : i.Motion T)
      {k : ℕ} {j : HC (Input θ)}
      (hj : Ev (B.At (j.Class (buffer θ) T ∧ j.QClass 2 T)))
      (hm : ∀ v : Hy (Finset ℕ), Ev (v ⊆ B.axes) →
        Hush T (vertex v j - i))
      {s : ℝ} (hs : s ∈ T)
      (hb : Load Budget.base B T (k + buffer θ) j 1)
      (hw : j.q s ≲g[ofNorm.box B] 1)
      {c : Hy ℝ} (hc : c ≺₀ 1)
      (he : ∀ v : Hy (Finset ℕ), Ev (v ⊆ B.axes) →
        (vertex v j).err ≲g[ofNorm.cube 1 T] c) :
    ∃ q : HC (ℝ → Slots θ), Ev (B.At (Corrects T s j q)) ∧
      q ≲g[(ofNorm.cube (k + 1) T).box B] 1 ∧
      ∀ v : Hy (Finset ℕ), Ev (v ⊆ B.axes) →
        vertex v q - (vertex v j).q ≲g[ofNorm.cube 2 T] c

/-! ## Playback estimates -/

/-- Either no growth or working on a bounded interval. -/
def Window (η : ℝ) (T : Set ℝ) : Prop :=
  η = 0 ∨ Bornology.IsBounded T

lemma Window.zero (T : Set ℝ) : Window 0 T := .inl rfl

lemma Window.compact (η : ℝ) {T : Set ℝ} (ht : IsCompact T) : Window η T :=
  .inr ht.isBounded

/-- Input bounds for playing, without reference to the settings. -/
structure PlaysBound (b : Budget) (B : Hy Box) (T : Set ℝ) (m k : ℕ)
    (i : HC (Input θ)) (c : Hy ℝ) : Prop where
  r : i.r ≲g[b, ofNorm.box B] c
  u : i.u ≲g[b, (Iso m T).box B] c
  q : i.q ≲g[b, (ofNorm.cube k T).box B] c

lemma Sized.playsBound {b B T m k} {i : HC (Input θ)} {c : Hy ℝ} (h : Sized b B T m k i c) :
    PlaysBound b B T m k i c := ⟨h.r, h.u, h.q⟩

/-- Spend regularity jointly on cube axes, spatial derivatives, and time.
Regardless of number of spatial derivatives on the output, only need to
demand extra spacetime regularity on the input field to pay for cube axes
(moving tip) and time. -/
class PlaybackAPI [Engine] : Prop where
  play {θ : Turf} (hθ : θ.Valid) {b : Budget} {B : Hy Box} {T : Set ℝ} (hT : Span T)
      {P cut η R : ℝ} (hP : 0 < P) (hR : 0 < R)
      (hw : Window η T)
      {l k d : ℕ} (hd : Ev (B.dim ≤ d)) (hk : Reach θ (l + k + d) η)
      {i : HC (Input θ)} (hi : Visor B T cut i)
      (hb : PlaysBound b B T (k + d) k i 1)
      {p : HC (ℤ → Page)} {c : Hy ℝ} (hp : p ≲g[b, (Cusp.tape θ P η R).box B] c) :
    i.play cut P p ≲g[b, (Rg l k T).box B] c ∧
    i.play cut P p ≲g[b, (Iso k T).box B] c
  dplay {θ : Turf} (hθ : θ.Valid) {b : Budget} {B : Hy Box} {T : Set ℝ} (hT : Span T)
      {P cut η R : ℝ} (hP : 0 < P) (hR : 0 < R)
      (hw : Window η T)
      {l k d : ℕ} (hd : Ev (B.dim ≤ d)) (hk : Reach θ (l + k + d + 1) η)
      {i v : HC (Input θ)} (hi : Visor B T cut i)
      (hu : Ev (B.At (i.u.Class 1 T)))
      (hb : PlaysBound b B T (k + d + 1) k i 1)
      {c : Hy ℝ} (hv : PlaysBound b B T (k + d) k v c)
      {p dp : HC (ℤ → Page)}
      (hp : p ≲g[b, (Cusp.tape θ P η R).box B] 1)
      (hdp : dp ≲g[b, (Cusp.tape θ P η R).box B] c) :
    i.dplay v cut P p dp ≲g[b, (Rg l k T).box B] c ∧
    i.dplay v cut P p dp ≲g[b, (Iso k T).box B] c

/-! ## Convergence to the tangent -/

/-- Basic representative condition for secants. -/
structure Raw (T : Set ℝ) (i : Input θ) : Prop where
  reg : i.Class (buffer θ) T
  qclass : i.QClass 2 T

/-- Converging endpoints, converging normalized secants. -/
structure Chord (T : Set ℝ) (i v : Input θ) (x y : Hy (Input θ))
    (d : Hy ℝ) : Prop where
  raw : Raw T i
  vraw : Raw T v
  xraw : Ev (Raw T x)
  yraw : Ev (Raw T y)
  hush_x : Hush T (x-i)
  hush_y : Hush T (y-i)
  pos : Ev (0 < d)
  hush : Hush T (d⁻¹ • (y-x) - v)

/-- Compatible secants in tape data. -/
structure TapeChord (θ : Turf) (P η R : ℝ) (p dp : ℤ → Page) (x y : Hy (ℤ → Page))
    (d : Hy ℝ) : Prop where
  p_mem : (Cusp.tape θ P η R).mem p
  dp_mem : (Cusp.tape θ P η R).mem dp
  hx : x-p ≺₀g[Cusp.tape θ P η R] 1
  hy : y-p ≺₀g[Cusp.tape θ P η R] 1
  hush : d⁻¹ • (y-x) - dp ≺₀g[Cusp.tape θ P η R] 1

class SecantAPI [Engine] : Prop where
  like {θ : Turf} (hθ : θ.Valid) {T : Set ℝ} (hT : Span T) (hTc : IsCompact T)
      {i : Input θ} (hi : Raw T i) {x : Hy (Input θ)} (hx : Ev (Raw T x))
      (hh : Hush T (x - i)) :
    Like T x i
  field {θ : Turf} (hθ : θ.Valid) {T : Set ℝ} (hT : Span T)
      {i v : Input θ} (hf : i.Fine T)
      {x y : Hy (Input θ)} {d : Hy ℝ} (hc : Chord T i v x y d)
      {t} (ht : t ∈ T) :
    ‖d⁻¹ • (y.field t - x.field t) - i.dfield v t‖ ≺₀ 1
  dlaw {θ : Turf} (hθ : θ.Valid) {T : Set ℝ} (hT : Span T)
      {i v : Input θ} (hf : i.Fine T)
      {x y : Hy (Input θ)} {d : Hy ℝ} (hc : Chord T i v x y d)
      (hx : Ev (x.Law T)) (hy : Ev (y.Law T)) :
    i.DLaw v T
  play {θ : Turf} (hθ : θ.Valid) {T : Set ℝ} (hT : Span T)
      {P cut η R : ℝ} (hP : 0 < P) (hR : 0 < R) (he : η ≤ 0.001)
      {i v : Input θ} (hw : i.Well cut T)
      {x y : Hy (Input θ)} {d : Hy ℝ} (hc : Chord T i v x y d)
      {p dp} {px py : Hy (ℤ → Page)} (hp : TapeChord θ P η R p dp px py d)
      {t} (ht : t ∈ T) (z : V 3) :
    ‖d⁻¹ • (y.play cut P py t z - x.play cut P px t z) -
        i.dplay v cut P p dp t z‖ ≺₀ 1 ∧
    ‖d⁻¹ • ((y.play cut P py).dt t z - (x.play cut P px).dt t z) -
        (i.dplay v cut P p dp).dt t z‖ ≺₀ 1

/-! ## Paradifferential cancellation

In spatial regularity a gain beyond the nominal cusp profile index.
Only two time derivatives enter the output.

Allow wave coefficients agreeing with the actual ones as spatial germs
at tips; in particular this allows exterior modifications. Time-time
coefficient kept constant globally.
-/

open Branching.Micro SmoothBranching.Micro Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ
open scoped Topology Matrix Matrix.Norms.Elementwise
sb_fix_matrix

abbrev Coeff := Ground (LC SymIx ℝ)

namespace Input
open SmoothBranching.Cusp.Input

structure Match (i : Input θ) (T : Set ℝ) (l : Coeff) : Prop where
  tt (t) : t ∈ T → ∀ x, (l t x).a 0 0 = -1
  germ (t) : t ∈ T → l t =ᶠ[𝓝 (sp (i.tip t))] fun x => i.lc (tx t x)

structure DMatch (i v : Input θ) (T : Set ℝ) (l : Coeff) : Prop where
  tt (t) : t ∈ T → ∀ x, (l t x).a 0 0 = 0
  germ (t) : t ∈ T → l t =ᶠ[𝓝 (sp (i.tip t))] fun x => i.dlc v (tx t x)

end Input

structure Stenciled (b : Budget) (c : Hy (ParaCfg 3)) : Prop where
  stencil : ∃ st : Stencil 3, Ev (c.stencil = st)
  scale : c.scale ≲[b] 1

/-- Tape growth allowance on the high cancellation estimate. -/
structure ParaReach (θ : Turf) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  small : η ≤ 10 ^ 5 * θ.B / θ.S

/-- Smoothing threshold, integer for convenience. -/
def reward (θ : Turf) := θ.S + 10 ^ 6 * θ.B

variable [Engine]

structure Scene (b : Budget) (B : Hy Box) (T : Set ℝ) (cut : ℝ)
    (i : HC (Input θ)) (l : HC Coeff) : Prop where
  sleeve : Sleeve B T cut i
  motion : Ev (B.At (i.Motion T))
  sized : Sized b B T (buffer θ) 0 i 1
  matched : Ev (B.At (i.Match T l))
  bound : l ≲g[b, (WS (buffer θ) 0 T).box B] 1

structure DScene (b : Budget) (B : Hy Box) (T : Set ℝ)
    (i v : HC (Input θ)) (l : HC Coeff) (c : Hy ℝ) : Prop where
  motion : Ev (B.At (i.DMotion v T))
  sized : Sized b B T (buffer θ) 0 v c
  matched : Ev (B.At (i.DMatch v T l))
  bound : l ≲g[b, (WS (buffer θ) 0 T).box B] c

class ParaAPI [Engine] : Prop where
  play {θ : Turf} (hθ : θ.Valid) {b : Budget} {B : Hy Box}
      (hd : Ev (B.dim ≤ θ.B)) {T : Set ℝ} (hT : Span T)
      {e f : Hy (ParaCfg 3)} (he : Stenciled b e) (hf : Stenciled b f)
      {P cut η R : ℝ} (hP : 0 < P) (hR : 0 < R)
      (hw : Window η T) (hm : ParaReach θ η)
      {i : HC (Input θ)} {l : HC Coeff}
      (hs : Scene b B T cut i l)
      {p : HC (ℤ → Page)} {c : Hy ℝ} (hp : p ≲g[b, (Cusp.tape θ P η R).box B] c) :
    (WaveChoice.para e f).op l (i.play cut P p) ≲g[b, (WS (reward θ) 0 T).box B] c
  dplay {θ : Turf} (hθ : θ.Valid) {b : Budget} {B : Hy Box}
      (hd : Ev (B.dim ≤ θ.B)) {T : Set ℝ} (hT : Span T)
      {e f : Hy (ParaCfg 3)} (he : Stenciled b e) (hf : Stenciled b f)
      {P cut η R : ℝ} (hP : 0 < P) (hR : 0 < R)
      (hw : Window η T) (hm : ParaReach θ η)
      {i v : HC (Input θ)} {l m : HC Coeff} {c : Hy ℝ}
      (hs : Scene b B T cut i l)
      (hv : DScene b B T i v m c)
      {p dp : HC (ℤ → Page)}
      (hp : p ≲g[b, (Cusp.tape θ P η R).box B] 1)
      (hdp : dp ≲g[b, (Cusp.tape θ P η R).box B] c) :
    (WaveChoice.para e f).op m (i.play cut P p) +
        (WaveChoice.para e f).op l (i.dplay v cut P p dp)
      ≲g[b, (WS (reward θ) 0 T).box B] c

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp
