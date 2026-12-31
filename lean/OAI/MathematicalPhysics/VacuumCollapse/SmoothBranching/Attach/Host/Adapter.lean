module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.HostAdapter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host.Joint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Supplement
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI

/-!
# Cutting the band

Join the shelf and unfold through a full exterior deck. We verify
the shape of the trimmed pocket before use of the optical gauge.
Then we cut along a low far gate, and recognize the whole region
up to this gate as an admissible host band.

This is in the reference construction for the stability steps
of Am1.1 and the analogous work with a stop in the crease case.
The given quiet-host region includes a full exterior band: the levels
between zero and a small positive constant of the optical function
in the quiet part. We also have an optional chamber (layer)
through its own boundary. See `Joint` on assembling this geometry.

Our `Graft` designates a provisional late side label, matching
the optical band near Scri and (in the crease) allowing the level
surfaces to be noncharacteristic in parts of spacetime. Think of
the label of a point as an outward barrier value: if already
high enough, it cannot decrease along causal paths.
Even before any metric perturbation there are several steps
taking us from this input to a reference middle with a final level
surface to use. We're not trying to implement a particular trimming
rule from the manuscript: rather, we take the assembled, marked
geometry as our starting point, and ensure directly the compatibility
properties for the later crease tests (resp., closed-case optical
construction) by giving a precise description of the interface
through these trimming steps.

* Cut the **pocket** with this label on the compact host, then
  unfold. Use low values throughout the static wedge we add back in.
  Seam values in that region were necessarily low so the labels
  (clamped from below) already match germs. `Belt`. Verify the
  shape through this gluing. The bottom too is unfolded: it
  realizes the designated initial data, with temporal height
  coordinate (see e.g. `bottom_outer` for the static end).
* Use the double-null gauge near Scri (`Optics`). The label
  agrees with the far label at high pocket values near Scri;
  it's also important that cutting to the pocket does not cost
  coverage of the strip where we want it. Verify compatibility
  when **either** label is high enough. By compactness this
  works at any small enough gate (and at the noncompact end
  values are low).
* Choose this gate so as to admit perturbation solutions in
  the strip as well (`Far`). `Cut`. Band is then the part
  before reaching the gate; verify its properties.
* Apply `Boot` for the last label tilt and the temporal
  product marking (respecting side and gate).

See `Adapter` for the resulting public record. In particular
we can see the overlap between the new and old cuts: e.g.
`CutReport.bottom_zero` and `CutReport.image`. For the crease
case this lets us later replay the chamber finite signal and
barrier arguments precisely on the region retained in the
reference marking.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host.Adapter

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open Cartan Quiet _root_.Set _root_.Filter Boot Optics
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise

variable {k : ℕ} {v : Kite} {G : Graft} {d : Chart} {T : ℝ} {l : V 4 → ℝ}
  {p : V 4} {y : V 3}

local notation "A" => k + 50
local notation "C" => k + 20
local notation "N" => k + 10
local notation "D" => bin v G d T l

structure Belt (k : ℕ) (v : Kite) (G : Graft) (l : V 4 → ℝ) : Prop where
  kite : v.Ok (k + 50)
  graft : G.Ok v (k + 50)
  core {p : V 4} : p ∈ v.core → ∀ᶠ q in 𝓝 p, l q = max G.low (G.l q)
  shelf {p : V 4} : p ∈ wedge v.m v.R → ∀ᶠ q in 𝓝 p, l q = G.low

lemma seam (he : p 0 = 0) : p = tx 0 (sp p) := by rw [← he, tx_sp]

lemma time (v0 : v.Ok A) (hp : p ∈ v.K) : 0 ≤ p 0 :=
  ((v0.future.local_iff hp).self_of_nhds.mp hp).1

lemma exists_belt [Static.API] (v0 : v.Ok A) (g0 : G.Ok v A) :
    ∃ l, Belt k v G l := by
  refine (joint_closed (f := fun q => max G.low (G.l q)) (g := fun _ => G.low)
    v0.toStart.compact_core.isClosed (closed_wedge v0.future.mass v0.future.radius) ?_).imp
    fun _ hl => ⟨v0, g0, fun hp => hl.1 _ hp, fun hp => hl.2 _ hp⟩
  rintro q ⟨hq, hw⟩
  have h : q ∈ v.K := hq.resolve_right fun hu =>
    v0.fine.small.not_ge (hw.1.trans hu.1.1)
  have he := seam (hw.2.1.antisymm (time v0 h))
  have hl : G.l q < G.low := by
    rw [he] at h ⊢
    exact g0.shelf h hw.1
  exact ((g0.cont hq).self_of_nhds.eventually (ge_mem_nhds hl)).mono fun _ =>
    max_eq_left

lemma w_mem (hp : p ∈ belt v G) : p ∈ v.W :=
  hp.imp And.left id

namespace Belt

variable (s : Belt k v G l)
include s

lemma low : G.low < G.lo := s.graft.order.2.1
lemma lo : G.lo < G.hi := s.graft.order.2.2.1.trans s.graft.order.2.2.2.2.1
lemma start : -(v.a / 2) < G.low := s.graft.order.1
lemma stop : G.hi < v.a / 2 := s.graft.order.2.2.2.2.2

lemma iff : p ∈ belt v G ↔ p ∈ v.W ∧ l p ≤ G.hi := by
  have hl := (s.low.trans s.lo).le
  constructor
  · intro hp
    refine ⟨w_mem hp, ?_⟩
    rcases hp with h | h
    · exact (s.core h.1).self_of_nhds.trans_le (max_le hl h.2)
    exact (s.shelf h).self_of_nhds.trans_le hl
  rintro ⟨h|h, he⟩
  · rw [(s.core h).self_of_nhds] at he
    exact .inl ⟨h, (le_max_right ..).trans he⟩
  exact .inr h

lemma cont (hp : p ∈ belt v G) : ∀ᶠ q in 𝓝 p, ContinuousAt l q := by
  rcases hp with hp|hp
  · filter_upwards [s.graft.cont hp.1, (s.core hp.1).eventually_nhds] with q hq e
    exact ContinuousAt.congr (continuousAt_const.max hq) (EventuallyEq.symm e)
  filter_upwards [(s.shelf hp).eventually_nhds] with q e
  exact continuousAt_const.congr (EventuallyEq.symm e)

lemma high (hp : p ∈ belt v G) (hl : G.low < l p) :
    p ∈ G.pocket v ∧ l =ᶠ[𝓝 p] G.l := by
  have h := hp.resolve_right fun h => hl.ne (s.shelf h).self_of_nhds.symm
  refine ⟨h, ?_⟩
  filter_upwards [s.core h.1, (s.cont hp).self_of_nhds.eventually (lt_mem_nhds hl)] with q he hq
  have h' := (lt_max_iff.mp (hq.trans_eq he)).resolve_left (lt_irrefl _)
  exact he.trans (max_eq_right h'.le)

lemma rp : 0 < v.R := zero_lt_one.trans s.kite.large

lemma outer (hr : v.R ≤ rad y) : Static.Outer v.m y :=
  ⟨s.kite.future.mass, s.kite.future.radius.trans_le hr⟩

/-! ## Pocket shape through the chamber -/

lemma on_U (hp : p ∈ v.core) (ht : p 0 ≤ 0) (hr : rad (sp p) ≤ v.L.D) :
    p ∈ v.L.U := by
  refine hp.elim (fun hk => ?_) id
  have he := seam (ht.antisymm (time s.kite hk))
  rw [he] at hk ⊢
  exact ⟨s.kite.fine.seam_slab hr, (s.kite.meets _ hr hk).1⟩

lemma core_lower (hp : p ∈ v.core) : v.L.b (sp p) ≤ p 0 :=
  hp.elim (fun hk => (s.kite.fine.nonpos _).trans (time s.kite hk))
    (fun hu => hu.1.2.1)

lemma pos_ev (hp : p ∈ v.W) (ho : 0 < v.c.Ω p) : ∀ᶠ q in 𝓝 p, 0 < v.c.Ω q :=
  (s.kite.vacuum hp).self_of_nhds.cd_Ω.continuousAt.eventually (lt_mem_nhds ho)

lemma pocket_extend (hp : p ∈ G.pocket v) (ho : 0 < v.c.Ω p) :
    ∀ᶠ q in 𝓝 p, v.L.b (sp q) ≤ q 0 → q ∈ v.core := by
  have near : ∀ᶠ q in 𝓝 p, q ∈ v.core ↔ v.L.b (sp q) ≤ q 0 ∧ True := by
    refine s.kite.fine.union_local s.kite.future.compact.isClosed (fun _ => True)
      ?_ (s.on_U hp.1) (fun hk => ?_) (fun hu => ?_)
    · intro ht
      exact hp.1.elim id fun hu => (s.graft.off_layer hp hu).2 (hu.1.2.2.antisymm ht)
    · have hv := s.kite.future.toFutureShape.high hk s.kite.width.1.le
        (s.graft.off_quiet hp hk)
      filter_upwards [s.kite.future.local_iff hk, hv, s.pos_ev (.inl hp.1) ho] with q e hq ho'
      rw [e, and_iff_right ho'.le, and_iff_left hq.le, and_true]
    exact (s.kite.fine.positive hu.1 (s.graft.off_layer hp hu).1).mono
      fun _ hq => iff_of_true hq.le trivial
  exact near.mono fun _ e hq => e.mpr ⟨hq, trivial⟩

variable [Static.API]

lemma belt_core (hp : p ∈ belt v G) (ht : v.L.b (sp p) ≤ p 0) :
    p ∈ G.pocket v := by
  rcases hp with hp|hp
  · exact hp
  obtain ⟨hr, h0, -, hb⟩ := hp
  rw [(s.kite.fine.outside (s.kite.fine.small.le.trans hr)).self_of_nhds.1] at ht
  have hy := ((s.outer hr).outerFacts.B_nonneg v.R).mp (ht.trans hb)
  rw [seam (h0.antisymm ht)]
  have hk := s.kite.future.bottom.mpr ⟨hy, s.kite.width.1.le.trans
    (s.kite.future.outer_α hr).le⟩
  exact ⟨.inl hk, ((s.graft.shelf hk hr).trans s.low).le.trans s.lo.le⟩

lemma core_near (hp : p ∈ belt v G) (ho : 0 < v.c.Ω p) :
    ∀ᶠ q in 𝓝 p, v.L.b (sp q) ≤ q 0 → q ∈ v.core := by
  rcases le_or_gt (v.L.b (sp p)) (p 0) with h|h
  · exact s.pocket_extend (s.belt_core hp h) ho
  exact (ContinuousAt.eventually_lt (continuous_apply _).continuousAt
    (s.kite.fine.cd.continuous.comp continuous_sp).continuousAt h).mono
    fun _ hq hx => (hq.not_ge hx).elim

lemma lower (hp : p ∈ belt v G) : v.b (sp p) ≤ p 0 := by
  unfold Kite.b
  rcases hp with hp|hp
  · have h := s.core_lower hp.1
    split
    · rename_i hr
      rw [(s.kite.fine.outside (s.kite.fine.small.le.trans hr)).self_of_nhds.1] at h
      exact (sub_nonpos.mpr ((s.outer hr).outerFacts.B_le_F _)).trans h
    exact h
  rw [ite_eq_left hp.1]
  exact hp.2.2.1

lemma belt_outer (hp : p ∈ belt v G) (ht : p 0 ≤ 0) (hr : v.R ≤ rad (sp p)) :
    p ∈ wedge v.m v.R := by
  rcases hp with hp|hp
  · have hk := hp.1.resolve_right fun hu => s.kite.fine.small.not_ge (hr.trans hu.1.1)
    have he := seam (ht.antisymm (time s.kite hk))
    rw [he] at hk
    have hl := s.lower (.inl hp)
    rw [Kite.b, ite_eq_left hr] at hl
    exact ⟨hr, ht, hl, ht.trans (((s.outer hr).outerFacts.B_nonneg v.R).mpr
      (s.kite.future.bottom.mp hk).1)⟩
  exact hp

lemma shelf_near [EdgeAPI] (hp : p ∈ belt v G) (ho : 0 < v.c.Ω p) :
    ∀ᶠ q in 𝓝 p, q 0 ≤ 0 → v.R ≤ rad (sp q) → q 0 ≤ Static.B v.m v.R (sp q) := by
  let S := {q : V 4 | q 0 ≤ 0 ∧ v.R ≤ rad (sp q)}
  have hc : IsClosed S :=
    (isClosed_le (continuous_apply _) continuous_const).inter
      (isClosed_le continuous_const (continuous_rad.comp continuous_sp))
  by_cases h : p ∈ S
  · have hw := s.belt_outer hp h.1 h.2
    rw [(s.kite.shelf.edge hw).self_of_nhds.2,
      EdgeAPI.Ω_pos_iff _ s.rp, Static.bend, tx_zero, sub_pos] at ho
    exact ((continuous_apply _).continuousAt.eventually_lt
      (((s.outer hw.1).outerFacts.B_cd _).continuousAt.comp continuous_sp.continuousAt)
      ho).mono fun _ hq _ _ => hq.le
  filter_upwards [hc.isOpen_compl.mem_nhds h] with _ hn h₁ h₂ using (hn ⟨h₁, h₂⟩).elim

lemma shape [EdgeAPI] (hp : p ∈ belt v G) (ho : 0 < v.c.Ω p) :
    ∀ᶠ q in 𝓝 p, q ∈ belt v G ↔ v.b (sp q) ≤ q 0 ∧ l q ≤ G.hi := by
  filter_upwards [s.core_near hp ho, s.shelf_near hp ho] with q hc hw
  constructor
  · exact fun h => ⟨s.lower h, (s.iff.mp h).2⟩
  · rintro ⟨hb, hl⟩
    refine s.iff.mpr ⟨?_, hl⟩
    rcases le_or_gt (v.L.b (sp q)) (q 0) with h|h
    · exact .inl (hc h)
    unfold Kite.b at hb
    split at hb
    · rename_i hr
      have ht := h.le.trans (s.kite.fine.nonpos _)
      exact .inr ⟨hr, ht, hb, hw ht hr⟩
    exact (h.not_ge hb).elim

lemma compact (r : ℝ) : IsCompact {p | p ∈ belt v G ∧ rad (sp p) ≤ r} := by
  have hw := closed_wedge s.kite.future.mass s.kite.future.radius
  have hc := s.graft.compact s.kite.toStart
  let bound := Middle.compact_tx (isCompact_Icc (a := -3) (b := 0)) (isCompact_rad_le r)
  refine (hc.union bound).of_isClosed_subset
    ((hc.isClosed.union hw).inter (isClosed_le (continuous_rad.comp continuous_sp)
      continuous_const)) ?_
  rintro q ⟨h|h, hr⟩
  · exact .inl h
  have e := (s.outer h.1).outerFacts
  refine .inr ⟨⟨le_trans ?_ h.2.2.1, h.2.1⟩, hr⟩
  linarith only [e.F_upper, e.B_lower s.rp.le]

end Belt

/-! ## Bottom -/

def foot (v : Kite) (y : V 3) := tx (v.b y) y

def β (v : Kite) (p : V 4) := p 0 - v.b (sp p)

def slide (v : Kite) (p : V 4) := tx (p 0 + v.b (sp p)) (sp p)

def flat (v : Kite) := Coord.pullback (slide v) v.c.physical

structure Bottom (v : Kite) (y : V 3) : Prop where
  pos : 0 < v.c.Ω (foot v y)
  temp : (Cone.ofSlice (v.c.physical (foot v y))).temporal (grad (β v) (foot v y))
  data : Coord.sliceData (flat v) 0 y = v.e y

lemma foot_sp (v y) : sp (foot v y) = y := sp_tx ..

lemma slide_zero (v y) : slide v (tx 0 y) = foot v y := by simp [slide, foot]

lemma foot_eq (h : β v p = 0) : p = foot v (sp p) := by
  rw [foot, ← sub_eq_zero.mp h, tx_sp]

lemma foot_inner (h : rad y < v.R) : foot v y = v.L.base y := by
  rw [foot, Kite.b, ite_eq_right h.not_ge, Layer.base]

lemma b_inner (h : rad y < v.R) : v.b =ᶠ[𝓝 y] v.L.b := by
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds h)] with _ h
  rw [Kite.b, ite_eq_right h.not_ge]

lemma b_outer (hv : v.Ok k) (hr : v.R ≤ rad y) :
    v.b =ᶠ[𝓝 y] fun x => Static.B v.m v.R x - Static.F v.m x := by
  have hp := zero_lt_one.trans hv.large
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds (hp.trans_le hr)),
    hv.fine.outside (hv.fine.small.le.trans hr)] with x hx h
  unfold Kite.b
  split
  · rfl
  · rename_i hn
    rw [h.1, Static.B_eq_F hx ((le_of_not_ge hn).trans (by linarith only [hp])), sub_self]

lemma to_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma cd_b [Static.API] (hv : v.Ok k) : ContDiff ℝ k v.b := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases lt_or_ge (rad x) v.R with h|h
  · exact hv.fine.cd.contDiffAt.congr_of_eventuallyEq (b_inner h)
  have e := Static.API.outerFacts ⟨hv.future.mass, hv.future.radius.trans_le h⟩
  exact (((e.B_cd _).sub e.F_smooth.cd).of_le (to_infty k))
    |>.congr_of_eventuallyEq (b_outer hv h)

lemma cd_slide [Static.API] (hv : v.Ok k) : ContDiff ℝ k (slide v) :=
  ((contDiff_apply ..).add ((cd_b hv).comp contDiff_sp)).tx contDiff_sp

lemma flat_eq [Static.API] (hv : v.Ok k) {g : V 4 → Mat 4 4}
    (h : v.c.physical =ᶠ[𝓝 (foot v y)] g) :
    flat v =ᶠ[𝓝 (tx 0 y)] Coord.pullback (slide v) g := by
  rw [← slide_zero] at h
  filter_upwards [(cd_slide hv).continuous.continuousAt.eventually h] with q e
  rw [flat, Coord.pullback, Coord.pullback, e]

lemma grad_zero (p : V 4) : grad (fun q => q 0) p = Pi.single 0 1 := by
  ext i
  rw [grad, pd, (hasFDerivAt_apply (𝕜 := ℝ) 0 p).fderiv]
  simp [Pi.single_apply, eq_comm]

namespace Belt
variable (s : Belt k v G l)
include s

lemma sliced (hp : p ∈ belt v G) (ho : 0 < v.c.Ω p) :
    Sliced (v.c.physical p) :=
  (s.kite.vacuum (w_mem hp)).self_of_nhds.toRegular.physical_sliced ho.ne'

omit s in
lemma inner_pocket (hr : rad y < v.R) (hy : foot v y ∈ belt v G) :
    foot v y ∈ G.pocket v :=
  hy.resolve_right fun hw => hr.not_ge (foot_sp v y ▸ hw.1)

lemma bottom_inner [Static.API] [SecondAPI] (hr : rad y < v.R)
    (hy : foot v y ∈ belt v G) : Bottom v y := by
  have hp := inner_pocket hr hy
  have he := foot_inner hr
  by_cases hu : foot v y ∈ v.L.U
  · have h := s.kite.chamber hu
    have eq : v.c.physical =ᶠ[𝓝 (foot v y)] v.L.g := by
      filter_upwards [h] with q hq
      simp [Cap.physical, hq.2, hq.1]
    rw [he] at hu
    refine ⟨zero_lt_one.trans_eq h.self_of_nhds.2.symm, ?_, ?_⟩
    · have b : β v =ᶠ[𝓝 (foot v y)] v.L.floorTime := by
        have hb := b_inner hr
        rw [← foot_sp v y] at hb
        filter_upwards [continuous_sp.continuousAt.eventually hb] with q hq
        rw [β, Layer.floorTime, hq]
      rw [eq.eq_of_nhds, SmoothBranching.grad_congr b, he]
      exact s.kite.fine.temporal hu
    · rw [(s.kite.fine.data hu).self_of_nhds, Layer.slice]
      apply Coord.sliceData_congr
      refine (flat_eq s.kite eq).trans (Coord.pullback_congr ?_ _)
      have t : Tendsto sp (𝓝 (tx 0 y)) (𝓝 y) := by
        simpa using continuous_sp.tendsto (tx 0 y)
      filter_upwards [t.eventually (b_inner hr)] with q hq
      rw [slide, hq]
  have hk := hp.1.resolve_right hu
  have ht : foot v y 0 ≤ 0 := by rw [he]; exact s.kite.fine.nonpos y
  have hnr : v.L.D < rad y := lt_of_not_ge fun h =>
    hu (s.on_U hp.1 ht (by rwa [foot_sp]))
  have hout := s.kite.fine.outside hnr.le
  have hb := (b_inner hr).trans (g := v.L.b) (show v.L.b =ᶠ[𝓝 y] fun _ => 0 from
    hout.mono fun _ h => h.1)
  have ht' : foot v y = tx 0 y := by rw [foot, hb.eq_of_nhds]
  have e := (s.kite.future.inner (ht' ▸ hk) hr.le).self_of_nhds
  have ho : 0 < v.c.Ω (foot v y) := by rw [ht', e.1]; exact zero_lt_one
  rw [← foot_sp v y] at hb
  have hx := (continuous_sp.tendsto _).eventually hb
  refine ⟨ho, ?_, ?_⟩
  · have b : β v =ᶠ[𝓝 (foot v y)] fun q => q 0 :=
      hx.mono fun _ h => by rw [β, h, sub_zero]
    rw [SmoothBranching.grad_congr b, grad_zero]
    exact (s.sliced hy ho).temporal
  · have b : slide v =ᶠ[𝓝 (tx 0 y)] id := by
      rw [← ht']
      exact hx.mono fun _ h => by rw [slide, h, add_zero, tx_sp, id]
    rw [hout.self_of_nhds.2.1, ← e.2]
    apply Coord.sliceData_congr
    simpa only [Coord.pullback_id, flat] using Coord.pullback_congr b v.c.physical

variable [Static.API]

omit s [Static.API] in
lemma flat_temp {v : Kite} (hb : Differentiable ℝ v.b)
    (hs : Sliced (v.c.physical (foot v y))) (hs' : Sliced (flat v (tx 0 y)))
    (hn : v.c.physical (foot v y) 0 0 = 0) :
    (Cone.ofSlice (v.c.physical (foot v y))).temporal (grad (β v) (foot v y)) := by
  let i (p : V 4) := tx (β v p) (sp p)
  have db : Differentiable ℝ (β v) :=
    (differentiable_apply _).sub (hb.comp differentiable_sp)
  have di : Differentiable ℝ i := db.tx differentiable_sp
  have ds : Differentiable ℝ (slide v) :=
    ((differentiable_apply _).add (hb.comp differentiable_sp)).tx differentiable_sp
  have ker : SpacelikeKer (v.c.physical (foot v y)) (grad (β v) (foot v y)) := by
    intro w hw hw0
    let w' := fderiv ℝ i (foot v y) w
    have chain := fderiv_comp (foot v y) (ds _) (di _)
    have iden : slide v ∘ i = id := by ext p; simp [i, slide, β]
    have e : i (foot v y) = tx 0 y := by simp [i, foot, β]
    rw [iden, fderiv_id, e] at chain
    have ee : jacmat (slide v) (tx 0 y) *ᵥ w' = w := by
      rw [jacmat_mulVec]
      exact DFunLike.congr_fun chain.symm w
    have z : w' 0 = 0 :=
      calc
        _ = fderiv ℝ (β v) (foot v y) w :=
          DFunLike.congr_fun (fderiv_apply (di _) 0).symm w
        _ = 0 := by rw [fderiv_apply_eq_sum_pd]; exact (dotProduct_comm w _).trans hw
    have nz : w' ≠ 0 := fun h => hw0 (by rwa [h, Matrix.mulVec_zero, eq_comm] at ee)
    have pos := hs'.bil_pos z nz
    rwa [flat, Coord.bil_pullback, slide_zero, ee] at pos
  refine (hs.good.temporal_or_neg (hs.toLorentz.spacelikeKer_iff.mp ker)).resolve_right
    (fun h => ?_)
  have he : (grad (β v) (foot v y)) 0 = 1 := by
    apply (hasDerivAt_tx_left (db (tx (v.b y) y))).unique
    simp only [β, tx_zero, sp_tx]
    exact (hasDerivAt_id' _).sub_const _
  have hh := h (Pi.single 0 1) (hs.causal_iff.mpr (by simp [bil_single, hn])) (by simp)
  norm_num [he] at hh

lemma foot_wedge (hr : v.R ≤ rad y) : foot v y ∈ wedge v.m v.R := by
  have h := (s.outer hr).outerFacts
  rw [foot, Kite.b, ite_eq_left hr, wedge, mem_ofPred, sp_tx, tx_zero]
  exact ⟨hr, sub_nonpos.mpr (h.B_le_F v.R), le_rfl,
    sub_le_self _ ((by norm_num : (0 : ℝ) ≤ 19/10).trans h.F_lower.le)⟩

omit s [Static.API] in
lemma bend_bottom (hr : v.R ≤ rad y) :
    Static.bend v.m v.R (foot v y) = Static.bottom v.m y := by
  rw [foot, Kite.b, ite_eq_left hr, Static.bend, sp_tx, tx_zero, sub_sub_cancel]
  rfl

variable [EdgeAPI]

omit [Static.API] in
lemma shelf_phys (hw : p ∈ wedge v.m v.R) :
    v.c.physical =ᶠ[𝓝 p]
      Coord.pullback (Static.bend v.m v.R) (Far.phys (Static.h v.m)) := by
  rw [← EdgeAPI.physical _ s.rp]
  exact Cap.physical_congr ((s.kite.shelf.edge hw).mono fun _ => And.left)
    ((s.kite.shelf.edge hw).mono fun _ => And.right)

lemma null_outer (hr : v.R ≤ rad y) : v.c.physical (foot v y) 0 0 = 0 := by
  have hx : Static.Outer v.m (sp (foot v y)) := by rw [foot_sp]; exact s.outer hr
  have he : jacmat (Static.bend v.m v.R) (foot v y) *ᵥ Pi.single 0 1 =
      -Pi.single 0 1 := by
    rw [jacmat_mulVec]
    refine (hasDerivAt_tx_left
      ((Static.API.bend_cd v.R hx).differentiableAt (by simp))).unique ?_
    simp only [Static.bend, sp_tx, tx_zero]
    have h := ((hasDerivAt_const (v.b y) (Static.B v.m v.R y)).sub (hasDerivAt_id' _)).tx
      (hasDerivAt_const _ y)
    simpa [tx_single_zero, Pi.single_neg] using h
  rw [← bil_single (v.c.physical (foot v y)), (s.shelf_phys (s.foot_wedge hr)).eq_of_nhds,
    Coord.bil_pullback, he, bend_bottom hr]
  have hn := (s.outer hr).outerFacts.bottom_zone.zoneFacts.dn.null_Y
  simp [bil_neg_neg, bil_single, Far.phys, hn]

omit s [Static.API] [EdgeAPI] in
lemma nzA (k : ℕ) : ((k + 50 : ℕ) : ℕ∞ω) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by omega)

/-- Sliding the bottom to horizontal is the same static chart
with a later shelf bend. -/
lemma flat_outer (hr : v.R ≤ rad y) :
    flat v =ᶠ[𝓝 (tx 0 y)] (edge v.m (rad y)).physical := by
  have rp := s.rp.trans_le hr
  have t : Tendsto sp (𝓝 (tx 0 y)) (𝓝 y) := by
    simpa using continuous_sp.tendsto (tx 0 y)
  have h : Static.bend v.m v.R ∘ slide v =ᶠ[𝓝 (tx 0 y)] Static.bend v.m (rad y) := by
    have hd := continuous_rad.continuousAt.tendsto.comp t
    filter_upwards [t.eventually (b_outer s.kite hr), hd.eventually (lt_mem_nhds rp),
      hd.eventually (ge_mem_nhds (show rad y < 2 * rad y by linarith only [rp]))] with q e hq hq'
    rw [Function.comp_apply, Static.bend, slide, sp_tx, tx_zero, Static.bend]
    rw [show Static.B v.m (rad y) (sp q) = _ from Static.B_eq_F hq hq', e]
    ring_nf
  rw [EdgeAPI.physical _ rp]
  refine (flat_eq s.kite (s.shelf_phys (s.foot_wedge hr))).trans
    (EventuallyEq.trans ?_ (Coord.pullback_congr h _))
  have he := continuous_rad.continuousAt.eventually
    (lt_mem_nhds (s.kite.future.radius.trans_le hr))
  filter_upwards [t.eventually he] with q hq
  have out : Static.Outer v.m (sp (slide v q)) := by
    rw [slide, sp_tx]; exact ⟨s.kite.future.mass, hq⟩
  exact (Coord.pullback_comp ((Static.API.bend_cd _ out).differentiableAt (by simp))
    ((cd_slide s.kite).differentiable (nzA k) q) _).symm

lemma bottom_outer [SecondAPI] (hr : v.R ≤ rad y) : Bottom v y := by
  have ho : 0 < v.c.Ω (foot v y) := by
    rw [(s.kite.shelf.edge (s.foot_wedge hr)).self_of_nhds.2, EdgeAPI.Ω_pos_iff _ s.rp,
      bend_bottom hr]
    exact lt_trans (by norm_num) (s.outer hr).outerFacts.F_lower
  have r := s.kite.future.radius.trans_le hr
  have rp := s.rp.trans_le hr
  have h := EdgeAPI.inner r (s.outer hr) (by linarith only [rp])
  refine ⟨ho, flat_temp ((cd_b s.kite).differentiable (nzA k))
    (s.sliced (.inr (s.foot_wedge hr)) ho) ?_ (s.null_outer hr), ?_⟩
  · rw [(s.flat_outer hr).eq_of_nhds]
    refine (EdgeAPI.vacuum_bottom r (s.outer hr) (by linarith only [rp])).self_of_nhds
      |>.toRegular.physical_sliced ?_
    rw [h.1.self_of_nhds]; exact one_ne_zero
  · rw [(s.kite.fine.outside (s.kite.fine.small.le.trans hr)).self_of_nhds.2.1,
      s.kite.tail y hr]
    exact (Coord.sliceData_congr (s.flat_outer hr)).trans h.2

lemma bottom [SecondAPI] (hy : foot v y ∈ belt v G) : Bottom v y :=
  (lt_or_ge (rad y) v.R).elim (fun hr => s.bottom_inner hr hy) s.bottom_outer

/-! ## Keeping bottoms above the gate -/

lemma apart [SecondAPI] (o : d.Ok v C) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ y, foot v y ∈ belt v G → T < d.Y (foot v y) := by
  let S := {p | p ∈ belt v G ∧ rad (sp p) ≤ v.R} ∩ {p | β v p = 0}
  have cb : Continuous (β v) :=
    (continuous_apply _).sub ((cd_b s.kite).continuous.comp continuous_sp)
  have hc : IsCompact S := (s.compact v.R).inter_right (isClosed_eq cb continuous_const)
  have pos (p) (hp : p ∈ S) : 0 < d.Y p := by
    have h := hp.1.1
    refine (o.sign (w_mem h)).1.mpr ?_
    rw [foot_eq hp.2] at h ⊢
    exact (s.bottom h).pos
  have cy : ContinuousOn d.Y S := fun _ hp =>
    (o.cd_Y (w_mem hp.1.1)).continuousAt.continuousWithinAt
  obtain ⟨a, ha, h⟩ := hc.exists_forall_le' cy pos
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [gt_mem_nhds ha, gt_mem_nhds zero_lt_one] with T hT hT' y hy
  rcases le_total (rad y) v.R with hr|hr
  · exact hT.trans_le (h _ ⟨⟨hy, by rwa [foot_sp]⟩, by simp [β, foot]⟩)
  · rw [(o.shelf (s.foot_wedge hr)).self_of_nhds, foot_sp]
    rw [foot, tx_zero, Kite.b, ite_eq_left hr, sub_sub_cancel]
    exact hT'.trans (lt_trans (by norm_num) (s.outer hr).outerFacts.F_lower)

end Belt

/-! ## Gate selection -/

def Linked (v : Kite) (G : Graft) (p : V 4) : Prop :=
  (G.low ≤ G.l p ∨ G.low ≤ v.a / 2 - v.h p) →
    (G.l p ≤ G.hi ∨ v.a / 2 - v.h p ≤ G.hi) →
    ∀ᶠ q in 𝓝 p, G.l q = v.a / 2 - v.h q

structure Cut (k : ℕ) (v : Kite) (G : Graft) (l : V 4 → ℝ) (d : Chart) (T : ℝ) : Prop where
  b : Belt k v G l
  o : d.Ok v (k + 20)
  pos : 0 < T
  small : T < d.G₀
  apart {y : V 3} : foot v y ∈ Adapter.belt v G → T < d.Y (foot v y)
  link {p : V 4} : p ∈ v.K → d.Y p = T → Linked v G p

public lemma ref_down {j k H R S} (r : Far.Ref k H R S) (hj : j ≤ k) :
    Far.Ref j H R S :=
  { r with
    cd := fun x hx hy ht => (r.cd x hx hy ht).of_le (by exact_mod_cast hj)
    bounds := r.bounds.imp fun _ hr => ⟨hr.1, fun b z hy ht hz =>
      let h := hr.2 b z hy ht hz
      { h with jet := (jnorm_mono hj).trans h.jet }⟩ }

lemma choose_cut [Static.API] [EdgeAPI] [SecondAPI]
    (s : Belt k v G l) (o : d.Ok v C) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), Cut k v G l d T := by
  have link : ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ p ∈ v.K, d.Y p = T → Linked v G p := by
    refine eventually_nhdsWithin_of_eventually_nhds (tube s.kite.future.compact
      (q := fun T p => d.Y p = T → Linked v G p) ?_)
    intro p hp
    have hw : p ∈ v.W := .inl (.inl hp)
    rcases (o.nonneg hw).eq_or_lt with he|he
    · exact (tendsto_snd.eventually
        (s.graft.scri hp ((o.sign hw).zero.mp he.symm))).mono fun _ h _ => h
    · exact (tendsto_fst.eventually_lt ((o.cd_Y hw).continuousAt.tendsto.comp tendsto_snd)
        he).mono fun _ h e => (h.ne' e).elim
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds o.small.1), s.apart o,
    link] with T p h a b
  exact ⟨s, o, p, h, a _, b _⟩

namespace Cut
variable (s : Cut k v G l d T)
include s

lemma bound : T < 1 := s.small.trans s.o.small.2

lemma collar (hp : p ∈ v.W) (e : d.Y p = T) : p ∈ d.collar v :=
  ⟨hp, e.le.trans s.small.le⟩

lemma collar_gate (hp : p ∈ (D).gate) : p ∈ d.collar v :=
  s.collar (w_mem hp.1.1) hp.2

lemma Ω_pos (hp : p ∈ (D).K) : 0 < v.c.Ω p :=
  (s.o.sign (w_mem hp.1)).1.mp (s.pos.trans_le hp.2)

lemma link_far (hp : p ∈ v.W) (e : d.Y p = T)
    (lower : G.lo ≤ l p ∨ G.lo ≤ Far.t (d.Δ p))
    (upper : l p ≤ G.hi ∨ Far.t (d.Δ p) ≤ G.hi) :
    p ∈ v.K ∧ v.h p ≤ v.a ∧ l p = Far.t (d.Δ p) ∧
    (∀ᶠ q in 𝓝 p, G.l q = v.a / 2 - v.h q) := by
  have hc := s.collar hp e
  rcases hp with (hp|hp)|hp
  · rw [(s.b.core (.inl hp)).self_of_nhds] at lower upper ⊢
    let b := v.a / 2 - v.h p
    have cmp : Far.t (d.Δ p) = b ∨ (Far.t (d.Δ p) < G.low ∧ b < G.low) := by
      rcases le_or_gt (v.h p) v.a with hh|hh
      · exact .inl (s.o.label hc hp hh).self_of_nhds
      · exact .inr ⟨(s.o.low hc hp hh).self_of_nhds.trans s.b.start, lt_trans
          (by unfold b; linarith only [hh]) s.b.start⟩
    have lo := s.b.low
    have lh := lo.trans s.b.lo
    have hl : G.low ≤ G.l p ∨ G.low ≤ b := by
      rcases lower with h|h
      · exact .inl (lo.le.trans ((le_max_iff.mp h).resolve_left lo.not_ge))
      · exact .inr (lo.le.trans (h.trans_eq (cmp.resolve_right fun i => i.1.not_ge
          (lo.le.trans h))))
    have hu : G.l p ≤ G.hi ∨ b ≤ G.hi :=
      upper.imp ((le_max_right ..).trans ·) fun h => cmp.elim
        (fun e => e.ge.trans h) fun i => i.2.le.trans lh.le
    have e' := s.link hp e hl hu
    have eq : G.l p = b := e'.self_of_nhds
    have hb := or_self_iff.mp (eq ▸ hl : G.low ≤ b ∨ G.low ≤ b)
    refine ⟨hp, ?_, ?_, e'⟩
    · unfold b at hb
      linarith only [hb, s.b.start]
    · rw [eq, max_eq_right hb]
      exact (cmp.resolve_right fun i => i.2.not_ge hb).symm
  · exact (s.bound.ne (e.symm.trans (s.o.chamber hp).self_of_nhds)).elim
  · have hb := ((s.o.static hc hp).self_of_nhds.2.trans s.b.start).trans s.b.low
    have hl := (s.b.shelf hp).self_of_nhds.trans_lt s.b.low
    exact (lower.elim hl.not_ge hb.not_ge).elim

lemma match_gate (hp : p ∈ v.W) (e : d.Y p = T)
    (h : l p ≤ G.hi ∨ Far.t (d.Δ p) ≤ G.hi) :
    (D).matchLabel (l p) (Far.t (d.Δ p)) := by
  by_cases lo : G.lo ≤ l p ∨ G.lo ≤ Far.t (d.Δ p)
  · exact .inl (s.link_far hp e lo h).2.2.1
  push Not at lo
  exact .inr lo

lemma label (hp : p ∈ (D).gate) : (D).matchLabel (l p) (Far.t (d.Δ p)) :=
  s.match_gate (w_mem hp.1.1) hp.2 (.inl (s.b.iff.mp hp.1.1).2)

lemma image : d.Δ '' (D).gate = {q | q 0 = T ∧ sp q ≠ 0 ∧ Far.t q ≤ G.hi} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hc := s.collar_gate hp
    exact ⟨(s.o.height hc).self_of_nhds.trans hp.2, (s.o.maps hc).1,
      ((s.label hp).le_iff s.b.lo.le).mp (s.b.iff.mp hp.1.1).2⟩
  · rintro ⟨e, ne, hl⟩
    have h : q ∈ d.strip v := ⟨ne, e.symm ▸ (show T ∈ Icc 0 d.G₀ from
      ⟨s.pos.le, s.small.le⟩), hl.trans s.b.stop.le⟩
    have hc := s.o.maps_symm h
    have i := d.Δ.right_inv (s.o.target h)
    have e' := (s.o.height hc).self_of_nhds.symm.trans
      ((congrFun i 0).trans e)
    rw [← i] at hl
    have hP := ((s.match_gate hc.1 e' (.inr hl)).le_iff s.b.lo.le).mpr hl
    exact ⟨_, ⟨⟨s.b.iff.mpr ⟨hc.1, hP⟩, e'.ge⟩, e'⟩, i⟩

lemma dn {z} (hz : z ∈ Middle.outside G.hi) :
    ∀ᶠ q in 𝓝 (tx T z), Far.DN (d.href q) q := by
  have h : sp (tx T z) ≠ 0 := by rw [sp_tx]; exact hz.1
  have lt : Far.t (tx T z) < v.a / 2 := by
    rw [Middle.t_eq_L, sp_tx]
    exact hz.2.trans s.b.stop
  filter_upwards [Far.isOpen_domain.mem_nhds h, (continuous_apply 0).continuousAt.eventually
    (Ico_mem_nhds s.pos s.small), (Far.contDiffAt_t (k := 0) h).continuousAt.eventually
    (gt_mem_nhds lt)] with q hq h₁ h₂
  exact s.o.ref_far.dn _ hq h₁ h₂

lemma scale_pos (hp : p ∈ (D).K) : 0 < (v.c.Ω p)⁻¹ ^ 2 := by
  have := s.Ω_pos hp
  positivity

lemma cone (hp : p ∈ (D).K) :
    (D).cone p = (Cone.ofSlice (v.c.g p)).scale ((v.c.Ω p)⁻¹ ^ 2) :=
  Cone.ofSlice_smul (s.scale_pos hp) _

omit s in
lemma grad_neg (f : V 4 → ℝ) (p) : grad (-f) p = -grad f p := by
  ext; simp [grad, pd, fderiv_neg]

omit s in
lemma to_optical {c : Cap} {f : V 4 → ℝ} (hs : Sliced (c.g p)) (ho : 0 < c.Ω p)
    (hf : Outflow c f p) (e : grad l p = -grad f p) :
    Bichar.Optical c.physical l p := by
  rw [Bichar.Optical, e, Cap.physical, mat_inv_real_smul, smul_bil,
    bil_neg_neg, ← hs.toLorentz.bil_raise]
  refine ⟨mul_eq_zero_of_right _ hf.2, ?_⟩
  rw [Matrix.smul_mulVec, Matrix.mulVec_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
    mul_neg, neg_lt_zero]
  exact mul_pos (by positivity) hf.1

lemma optical (hp : p ∈ (D).K) (hl : G.lo ≤ l p)
    (h : G.closed = true ∨ p ∈ (D).gate) :
    ∀ᶠ q in 𝓝 p, Bichar.Optical v.c.physical l q := by
  obtain ⟨hx, he⟩ := s.b.high hp.1 (s.b.low.trans_le hl)
  have hw := w_mem hp.1
  have ho := s.b.pos_ev hw (s.Ω_pos hp)
  have hs := (s.b.kite.vacuum hw).self_of_nhds.sliced
  rcases h with h|h
  · have H := (s.b.graft.optical h).2 p hx (hl.trans_eq he.eq_of_nhds)
    filter_upwards [hs, ho, H, he.eventuallyEq_nhds] with q hq pos Hq eq
    apply to_optical hq pos Hq
    rw [SmoothBranching.grad_congr eq, grad_neg, neg_neg]
  · obtain ⟨hk, hha, -, e⟩ := s.link_far hw h.2 (.inl hl) (.inl (s.b.iff.mp hp.1).2)
    have e' : l =ᶠ[𝓝 p] fun q => v.a/2 - v.h q := he.trans e
    filter_upwards [hs, ho, s.b.kite.future.optical hk hha, e'.eventuallyEq_nhds]
      with q hq pos Hq eq
    apply to_optical hq pos Hq.2
    rw [SmoothBranching.grad_congr eq]
    ext; simp [grad, pd, fderiv_const_sub]

lemma top (hp : p ∈ (D).gate) : ((D).cone p).temporal (-grad d.Y p) := by
  rw [s.cone hp.1, Cone.scale_temporal _ (s.scale_pos hp.1), ← grad_neg]
  exact s.o.temporal (s.collar_gate hp) (s.pos.trans_le hp.1.2)

omit s in
lemma ac : C ≤ A := by omega
omit s in
lemma nc : N ≤ C := by omega
omit s in
lemma reg : (N : ℕ∞ω) ≤ A := Nat.cast_le.mpr (nc.trans ac)
omit s in
lemma reg' : (N : ℕ∞ω) ≤ C := Nat.cast_le.mpr nc

lemma vac (hp : p ∈ (D).K) : ∀ᶠ q in 𝓝 p, Middle.VacAt N v.c.physical q := by
  have hw := w_mem hp.1
  filter_upwards [s.b.kite.vacuum hw, s.b.pos_ev hw (s.Ω_pos hp)] with q hq ho
  exact ⟨(hq.toRegular.physical_isMetricAt ho.ne').contDiffAt.of_le reg,
    hq.toRegular.physical_sliced ho.ne', hq.ricci.self_of_nhds ho.ne'⟩

lemma cd (hp : p ∈ (D).K) (hl : G.low < l p) : ContDiffAt ℝ N l p := by
  obtain ⟨hx, he⟩ := s.b.high hp.1 hl
  exact ((s.b.graft.cd hx (hl.le.trans he.eq_of_nhds.le)).of_le reg)
    |>.congr_of_eventuallyEq he

lemma gateAt (hp : p ∈ (D).gate) : (D).GateAt N p :=
  let hc := s.collar_gate hp
  ⟨s.o.source hc, (s.o.cd hc).of_le reg', s.o.det hc,
    s.o.physical hc (s.pos.trans_le hp.1.2), EventuallyEq.symm (s.o.height hc), s.label hp⟩

variable [Static.API]

lemma inner (hl : G.low < l (foot v y)) : rad y < v.R :=
  lt_of_not_ge fun hr => hl.ne (s.b.shelf (s.b.foot_wedge hr)).self_of_nhds.symm

lemma stop (hp : p ∈ (D).K) (hl : G.lo ≤ l p) (c : G.closed = false)
    (hb : β v p = 0) : ∀ᶠ x in 𝓝 (sp p), v.b x = v.b (sp p) := by
  have h := s.b.low.trans_le hl
  have hr := s.inner ((foot_eq hb).symm ▸ h : G.low < l (foot v (sp p)))
  obtain ⟨hx, he⟩ := s.b.high hp.1 h
  have e := (foot_eq hb).trans (foot_inner hr)
  have H := s.b.graft.stop (y := sp p) c
  rw [← e] at H
  filter_upwards [(H hx (hl.trans_eq he.eq_of_nhds)).1, b_inner hr] with x hq eq
  exact eq.trans (hq.trans (b_inner hr).eq_of_nhds.symm)

lemma collarAt (hp : p ∈ (D).K) (hl : G.lo ≤ l p) : (D).CollarAt N p := by
  have h := s.b.low.trans_le hl
  obtain ⟨hx, he⟩ := s.b.high hp.1 h
  obtain ⟨m, c⟩ := s.b.graft.speed hx (hl.trans_eq he.eq_of_nhds)
  obtain ⟨p₁,p₂,p₃⟩ := s.b.graft.mask hx (hl.trans_eq he.eq_of_nhds)
  have e : grad (D).l p = grad G.l p := SmoothBranching.grad_congr he
  refine ⟨s.cd hp h, ?_, ?_, ⟨p₁.of_le reg, p₂⟩, ?_, s.optical hp hl, s.stop hp hl⟩
  · rw [e, s.cone hp]
    exact (Cone.scale_mono _ (s.scale_pos hp)).mpr m
  · rw [e]; exact c
  · rw [e, s.cone hp, Cone.scale_temporal _ (s.scale_pos hp)]
    exact p₃

lemma compact (r) : IsCompact {p | p ∈ (D).K ∧ rad (sp p) ≤ r} := by
  have c := s.b.compact r
  have hd : ContinuousOn d.Y {p | p ∈ belt v G ∧ rad (sp p) ≤ r} :=
    fun _ hp => (s.o.cd_Y (w_mem hp.1)).continuousAt.continuousWithinAt
  convert c.of_isClosed_subset (hd.preimage_isClosed_of_isClosed c.isClosed
    (isClosed_Ici (a := T))) inter_subset_left using 1
  ext p
  exact and_right_comm

variable {z : V 3}

lemma base :
    v.post z ∈ (D).K ↔ v.mark z ∈ G.pocket v ∨ v.R ≤ rad (v.x z) := by
  have h : v.post z ∈ (D).K ↔ v.post z ∈ belt v G :=
    ⟨And.left, fun h => ⟨h, (s.apart h).le⟩⟩
  rw [h]
  rcases lt_or_ge (rad (v.x z)) v.R with hr|hr
  · rw [or_iff_left hr.not_ge, ← Kite.post_inner hr]
    exact ⟨Belt.inner_pocket hr, Or.inl⟩
  · exact iff_of_true (.inr (s.b.foot_wedge hr)) (.inr hr)

lemma zero : v.post 0 ∉ (D).K := by
  rw [s.base, s.b.kite.mark.zero, rad_zero]
  exact not_or.mpr ⟨s.b.graft.zero, s.b.rp.not_ge⟩

lemma radial (hp : v.post z ∈ (D).K) (hl : G.low < l (v.post z)) :
    fderiv ℝ (l ∘ v.post) z z < 0 := by
  have hr := s.inner hl
  obtain ⟨hx, he⟩ := s.b.high hp.1 hl
  have ct : Continuous v.post :=
    ((cd_b s.b.kite).continuous.comp v.x.continuous).tx v.x.continuous
  have e : l ∘ v.post =ᶠ[𝓝 z] G.l ∘ v.mark := by
    have cx := (continuous_rad.comp v.x.continuous).tendsto z
    filter_upwards [(ct.tendsto z).eventually he, cx.eventually (gt_mem_nhds hr)]
      with y eq h
    exact eq.trans (congrArg G.l (Kite.post_inner h))
  rw [e.fderiv_eq]
  exact s.b.graft.radial ((Kite.post_inner hr).symm ▸ hx)
    (hl.le.trans e.eq_of_nhds.le)

lemma reaches : ∃ r, ∀ z, r < rad z → v.x z = z ∧ v.post z ∈ (D).K := by
  obtain ⟨r, h⟩ := s.b.kite.mark.tail
  refine ⟨max r v.R, fun z hz => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hz.le
  exact ⟨h z h₁, s.base.mpr (.inr (by rwa [h z h₁]))⟩

variable [EdgeAPI]

omit [Static.API] in
lemma tail : ∃ r, ∀ p ∈ (D).K, r < rad (sp p) → (D).TailAt p := by
  obtain ⟨r, h⟩ := (s.b.graft.compact s.b.kite.toStart).bddAbove_image
    (continuous_rad.comp continuous_sp).continuousOn
  refine ⟨r, fun p hp hr => ?_⟩
  have hw := hp.1.resolve_left fun hx => hr.not_ge (h ⟨_, hx, rfl⟩)
  refine ⟨(s.b.shelf hw).self_of_nhds.le, b_outer s.b.kite hw.1, s.o.shelf hw,
    s.b.shelf_phys hw, fun hg => ?_⟩
  change sp (d.Δ p) = _
  rw [(s.o.static (s.collar_gate hg) hw).self_of_nhds.1, Static.bend, sp_tx]

lemma local_iff (hp : p ∈ (D).K) :
    ∀ᶠ q in 𝓝 p, q ∈ (D).K ↔ 0 ≤ (D).β q ∧ T ≤ d.Y q ∧ l q ≤ G.hi := by
  filter_upwards [s.b.shape hp.1 (s.Ω_pos hp)] with q h
  change (_ ∧ _) ↔ 0 ≤ _ - _ ∧ _
  rw [h, and_right_comm, and_assoc, sub_nonneg]
  rfl

lemma apart_gate (hp : p ∈ (D).gate) : 0 < (D).β p := by
  refine ((s.local_iff hp.1).self_of_nhds.mp hp.1).1.lt_of_ne' fun e => ?_
  have h := hp.1.1
  rw [foot_eq e] at h
  exact (s.apart h).ne' ((congrArg d.Y (foot_eq e)).symm.trans hp.2)

variable [SecondAPI]

lemma band : (D).Ok N where
  low_lo := s.b.low
  lo_last := s.b.graft.order.2.2.1
  positive := s.b.graft.order.2.2.2.1
  gap := s.b.graft.order.2.2.2.2.1
  neg := s.b.graft.neg
  mass := s.b.kite.future.mass
  shelf := s.b.rp
  pos := s.pos
  bound := s.bound.le
  compact := s.compact
  local_iff := s.local_iff
  vac := s.vac
  cont hp := s.b.cont hp.1
  cd_y hp := (s.o.cd_Y (w_mem hp.1)).of_le reg'
  cd_b := (cd_b s.b.kite).of_le reg
  base hp hb := by
    have h := hp.1
    rw [foot_eq hb] at h ⊢
    exact (s.b.bottom h).temp
  top := s.top
  apart := s.apart_gate
  collar := s.collarAt
  cd_x := s.b.kite.mark.cd
  cd_inv := s.b.kite.mark.cd_inv
  zero := s.zero
  radial hp hl := ⟨s.cd hp hl, s.radial hp hl⟩
  bridge := s.gateAt
  image := s.image
  dn := s.dn
  reaches := s.reaches
  tail := s.tail

omit [Static.API] [EdgeAPI] [SecondAPI] in
lemma room {ε w} (r : (D).Result k ε w) : w.B.hi ≤ v.a / 2 :=
  r.hi.le.trans ((add_div_two_lt_right.mpr s.b.graft.order.2.2.2.2.1).trans s.b.stop).le

lemma report [Boot.API] (hk : 10 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∃ w, CutReport v G k d T l ε w := by
  obtain ⟨w, r⟩ := Boot.API.run hk s.band he
  refine ⟨w, s.b.kite, s.b.graft, s.o, s.small, s.band,
    fun hp => (s.b.core hp.1).self_of_nhds, fun hp => (s.b.shelf hp).self_of_nhds,
    fun hz => s.b.foot_wedge hz, s.base, r, ?_, s.room r⟩
  intro z hz
  have hh : w.B.A z ≤ w.B.hi := le_of_lt hz
  have h : (D).slice (v.x z) = v.e (v.x z) :=
    (s.b.bottom (r.bottom.mp hh).1.1).data
  rw [r.data hh]
  exact congrArg (fun a =>
    (pull a.1 (jacmat v.x z), pull a.2 (jacmat v.x z))) h

end Cut

public theorem makeCutAPI [Static.API] [EdgeAPI] [SecondAPI] [Optics.API] [Boot.API] : CutAPI where
  run {k} hk {v} hv {G} hg {ε} he := by
    obtain ⟨d, o⟩ := Optics.API.make (k := k + 20) (by omega) (hv.of_le (by omega))
    obtain ⟨l, s⟩ := exists_belt hv hg
    exact ⟨d, o, (choose_cut s o).mono fun _ c => ⟨l, c.report hk he⟩⟩

public theorem makeAPI [CutAPI] [Far.FarAPI] [Far.WinAPI] : API where
  run {k v} hv {G} hg {ε} he := by
    obtain ⟨d, o, ok⟩ := CutAPI.run (k := k + 5000) (by omega) (hv.of_le (by omega))
      (hg.of_le (by omega)) he
    have far := Far.FarAPI.small (k := k + 1000) (by omega) o.small.1
      (ref_down o.ref_far (by omega))
    obtain ⟨T, win, allows, l, w, r⟩ := (Far.WinAPI.tiny.and (far.and ok)).exists
    refine ⟨d, T, l, w, r, r.boot.ok, r.boot.static, ?_, r.data, ?_⟩
    · refine ⟨_, r.room, ?_⟩
      rw [r.boot.far, r.boot.gate]
      exact allows
    · refine @Middle.Model.Chosen.mk (_) ?_ ?_ ?_
      · change w.B.G < _
        rw [r.boot.gate]
        exact r.small.trans o.small.2
      · change Far.Model.Upgrade w.B.G
        rw [r.boot.gate]
        exact win
      · refine ⟨d.G₀, ?_⟩
        change w.B.G < _ ∧ Far.Ref _ w.B.h _ w.B.hi
        rw [r.boot.far, r.boot.gate]
        exact ⟨r.small, Middle.Model.trimRef (ref_down o.ref_far (by omega)) r.room⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Host.Adapter.makeCutAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Host.Adapter.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host.Adapter
