module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Bend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorReset
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Supplement
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Finishing kites and prepending layers

The chamber extension glues to the quiet-leg cap already at the level
of vacuum germs; likewise for the static shelf wedge. To prepend a layer
fully we also reset the clock and identify the new cap shape.

This is the prepending step of Ak4, after placement of both
chambers (see `Attach.Cuts.API`). We also get geometry for
the margins step of Am1.1. Public contract `CapAPI`:

* past prepend (`past`): leg for the disk with the outer area
  still bent (everything compact);
* closed-case future prepend (`future`): leg for the fold, still
  bent, up through the horizon (then separately widened to a band
  by the quiet machinery);
* `finish`: preparation for actual unfolding. Here the future
  quiet leg has a band. In the closed case the chamber is already
  incorporated, so we can work with the empty layer; in the
  crease case we still have a chamber to prepend, possibly with
  excess that we'll need to cut off later.

**Germs.** Here we start with cylinder vacuum throughout
the required part of the closed slab between a cut and the corresponding
seam. The outer seam cap matches it through its closed interface on
the seam. And the static end matches the cap. All this is not
just agreement of values or even of jets: it is exact as vacuum
germs. This simplifies what we need from persistence here: we can
just join the caps, as functions, and use the local criteria
characterizing their geometry, rather than e.g. solving
initial value problems across the entire seams. Even the
divided Weyl field pastes consistently by density.
See `Same.deq`, `cap_joint`.

**Single chart.** Already at this stage we have the conically
bounded/intermediate chambers in exactly one chart per side.
So for instance the prepending does not require us to match
cornered subregions by some abstract uniqueness theorem.
We do need a clock reset to stay compatible with the later
compact persistence arguments for quiet caps.

**Reset.** To change markings rotate the clock, replacing the
time coordinate by a positive interpolation between height
above the cut and translated time. In the transition the
height is temporal, by compactness, so the new time
is also temporal. This preserves slicing even with open margins.
A vertical monotonicity argument gives a global diffeomorphism
of chart spaces (to high finite order). See `Joined.reset`.
At the cone vertex of the past cap we even have an exact
affine marking; easy to retain the local cone test.
Throughout, coordinates are just V4/chart coordinates;
joining here need not accomplish a final product marking yet.

**Face tracking.** In the closed case we must still keep the
separating sheet across the reset. We use `BendAPI` (other branch
of the proof) to identify its joint optical function through
the horizon and track its transversality data there. This is a
compact piece of the optical propagation argument. Shape near
the joint region reduces to the one-sided tests at each face.
See `carry_future`; `Layer.Fine.union_local` does the joining
even with layer depth vanishing. Later, after the reset, we can
use quiet extension across this boundary to get a band.

See also `Centers` for the application of past prepending even
to *actual* smooth center launches: there we also apply stability.
`Unfold` begins after finish (including reset if applicable) and concerns
only the future.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open Cartan Quiet _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise

/-! ## Cap germ gluing -/

variable {k : ℕ} {m R : ℝ} {L : Layer} {c c' : Cap} {K : Set (V 4)}
  {d e : Data} {p : V 4}

structure Same (c c' : Cap) (p : V 4) : Prop where
  g : c.g =ᶠ[𝓝 p] c'.g
  Ω : c.Ω =ᶠ[𝓝 p] c'.Ω

lemma finite_order {k : ℕ} : (k : ℕ∞ω) ≠ ∞ :=
  WithTop.coe_injective.ne (ENat.natCast_ne_top k)

lemma Same.deq (h : Same c c' p) (h₁ : c.Vacuum k p) (h₂ : c'.Vacuum k p) :
    c.d =ᶠ[𝓝 p] c'.d := by
  have hi : ∀ᶠ q in 𝓝 p, c.Ω q ≠ 0 → c.d q = c'.d q := by
    filter_upwards [h₁.divided, h₂.divided, h.Ω,
      (Cap.physical_congr h.g h.Ω).eventuallyEq_nhds] with q a b eq ec hne
    rw [a hne, eq, b (eq ▸ hne), defect_congr ec]
  filter_upwards [eventually_eventually_nhds.mpr hi, h₁.dense,
    h₁.cd_d.eventually finite_order, h₂.cd_d.eventually finite_order] with q e hd a b
  exact tendsto_nhds_unique_of_frequently_eq a.continuousAt b.continuousAt
    (((mem_closure_iff_frequently.mp hd).and_eventually e).mono fun _ h => h.2 h.1)

/-- On two closed sets, agreement of metric and defining-slot germs
suffices to glue even the divided fields. -/
lemma cap_joint {J : Set (V 4)} (hK : IsClosed K) (hJ : IsClosed J)
    (vK : ∀ p ∈ K, c.Vacuum k p)
    (vJ : ∀ p ∈ J, c'.Vacuum k p)
    (e : ∀ p ∈ K ∩ J, Same c c' p) :
    ∃ b : Cap, (∀ p ∈ K ∪ J, b.Vacuum k p) ∧ (∀ p ∈ K, Same b c p) ∧
      (∀ p ∈ J, Same b c' p) := by
  obtain ⟨g, gK, gJ⟩ := joint_closed hK hJ (fun p hp => (e p hp).g)
  obtain ⟨Ω, oK, oJ⟩ := joint_closed hK hJ (fun p hp => (e p hp).Ω)
  obtain ⟨D, dK, dJ⟩ := joint_closed hK hJ
    (fun p hp => (e p hp).deq (vK p hp.1) (vJ p hp.2))
  refine ⟨⟨g, Ω, D⟩, ?_, fun p h => ⟨gK p h, oK p h⟩, fun p h => ⟨gJ p h, oJ p h⟩⟩
  rintro p (h|h)
  · exact (vK p h).congr (gK p h) (oK p h) (dK p h)
  · exact (vJ p h).congr (gJ p h) (oJ p h) (dJ p h)

lemma tx0 {x : V 3} : ContinuousAt (tx 0) x :=
  continuousAt_const.tx continuousAt_id

namespace Same

lemma trans {c''} (h : Same c c' p) (i : Same c' c'' p) :
    Same c c'' p := ⟨h.g.trans i.g, h.Ω.trans i.Ω⟩

lemma ev (h : Same c c' p) : ∀ᶠ q in 𝓝 p, Same c c' q :=
  (h.g.eventuallyEq_nhds.and h.Ω.eventuallyEq_nhds).mono fun _ h => ⟨h.1, h.2⟩

variable {f f' : V 4 → ℝ}

lemma grad (h : Same c c' p) (e : f =ᶠ[𝓝 p] f') :
    Coord.gradUp c.g f p = Coord.gradUp c'.g f' p := by
  rw [Quiet.grad_congr _ e, Coord.gradUp, Coord.gradUp, h.g.eq_of_nhds]

lemma out (h : Same c c' p) (e : f =ᶠ[𝓝 p] f') (o : Outflow c' f' p) :
    Outflow c f p := by
  rw [Outflow, h.grad e, h.g.eq_of_nhds]; exact o

lemma slice [SecondAPI] {x} (h : Same c c' (tx 0 x)) :
    Coord.sliceData c.physical 0 x = Coord.sliceData c'.physical 0 x :=
  Coord.sliceData_congr (Cap.physical_congr h.g h.Ω)

end Same

section
variable [SecondAPI] (e₁ : ∀ p ∈ K, Same c c' p)
  (v₁ : ∀ p ∈ K, c.Vacuum k p)
include e₁ v₁

lemma same_leg (leg : Leg k m R d c' K) : Leg k m R d c K := { leg with
  vacuum := fun hp => (v₁ _ hp).eventually finite_order
  inner := by
    intro x hx hr
    filter_upwards [tx0.eventually (e₁ _ hx).ev, leg.inner hx hr] with _ e h
    rwa [e.Ω.eq_of_nhds, e.slice]
  outer := by
    intro x hx hr
    filter_upwards [tx0.eventually (e₁ _ hx).ev, leg.outer hx hr] with _ e h
    rwa [e.Ω.eq_of_nhds, e.slice] }

lemma same_future {α a h} (leg : Future k m R d α a c' K h) :
    Future k m R d α a c K h := { leg with
  toLeg := same_leg e₁ v₁ leg.toLeg
  local_iff := by
    intro p hp
    filter_upwards [(e₁ _ hp).Ω, leg.local_iff hp] with _ e h; rwa [e]
  scri := by
    intro p hp ho
    have e := e₁ _ hp
    exact e.out e.Ω (leg.scri hp (e.Ω.eq_of_nhds.symm.trans ho))
  optical := by
    intro p hp hh
    filter_upwards [(e₁ _ hp).ev, leg.optical hp hh] with _ e h using ⟨h.1, e.out .rfl h.2⟩
  transverse := by
    intro p hp hh
    have e := e₁ _ hp
    rw [e.grad e.Ω, e.grad (f := h) .rfl, e.Ω.eq_of_nhds, e.g.eq_of_nhds]
    exact leg.transverse hp hh }

lemma same_past {v} (leg : Past k m R d c' K v) : Past k m R d c K v := by
  have ev := e₁ _ leg.vertex
  have eh := Coord.hessian_congr ev.g ev.Ω
  exact { leg with
    toLeg := same_leg e₁ v₁ leg.toLeg
    local_iff := by
      intro p hp hv
      filter_upwards [(e₁ _ hp).Ω, leg.local_iff hp hv] with _ e h; rwa [e]
    scri := by
      intro p hp hv ho
      have e := e₁ _ hp
      exact e.out e.Ω (leg.scri hp hv (e.Ω.eq_of_nhds.symm.trans ho))
    Ω_zero := ev.Ω.eq_of_nhds.trans leg.Ω_zero
    crit := ev.Ω.fderiv_eq.trans leg.crit
    hess := by rw [eh, ev.g.eq_of_nhds]; exact leg.hess
    cone_iff := by
      filter_upwards [ev.ev, leg.cone_iff] with _ e h
      rwa [e.grad e.Ω, e.Ω.eq_of_nhds] }
end

lemma past_time {r : ℕ∞ω} {v} (leg : Past r m R d c K v) (hp : p ∈ K) : 0 ≤ p 0 := by
  rcases eq_or_ne p v with rfl|hne
  · exact leg.time_pos.le
  · exact ((leg.local_iff hp hne).self_of_nhds.mp hp).1

lemma future_time {r : ℕ∞ω} {α a h} (leg : Future r m R d α a c K h) (hp : p ∈ K) :
    0 ≤ p 0 := ((leg.local_iff hp).self_of_nhds.mp hp).1

lemma future_outer {r : ℕ∞ω} {α a h x} (leg : Future r m R d α a c K h)
    (hl : R ≤ rad x) (hr : rad x ≤ 10 * R) : tx 0 x ∈ K :=
  leg.bottom.mpr ⟨hr, leg.nonneg.trans (leg.outer_α hl).le⟩

lemma same_align (es : ∀ p ∈ K, Same c c' p)
    (outer : ∀ x, R ≤ rad x → rad x ≤ 10 * R → tx 0 x ∈ K)
    (al : Aligned m R c') : Aligned m R c := by
  intro x hx hr
  have e := es _ (outer x hx hr)
  filter_upwards [e.g, e.Ω, al hx hr] with _ g o h
  rwa [g, o]

def localCap (L : Layer) : Cap :=
  ⟨L.g, fun _ => 1, Coord.riemann L.g⟩

lemma local_phys : (localCap L).physical = L.g := by
  funext z; simp [localCap, Cap.physical]

lemma local_vac (hf : L.Fine (k+2) R d e) (hp : p ∈ L.U) :
    (localCap L).Vacuum k p := by
  have v := hf.vacuum hp
  have z := v.self_of_nhds
  have hm : Coord.IsMetricAt (k+2) L.g p :=
    ⟨by exact_mod_cast z.1, v.mono fun _ h => h.2.1.isSymm, z.2.1.det_ne⟩
  refine
    { cd_g := hm.1.of_le le_self_add
      cd_Ω := contDiffAt_const
      cd_d := hm.riemann_contDiffAt le_rfl
      sliced := v.mono fun _ h => h.2.1
      dense := Eventually.of_forall fun _ => subset_closure one_ne_zero
      divided := Eventually.of_forall fun q _ => ?_
      ricci := by rw [local_phys]; exact v.mono fun _ h _ => h.2.2 }
  rw [local_phys]
  change _ = (1 : ℝ) • _
  rw [one_smul]
  unfold defect
  simp [localCap]

/-- Agreement after patching the chamber. -/
def Shared (L : Layer) (c : Cap) : Prop :=
  ∀ p ∈ L.U, Same c (localCap L) p

lemma tx_seam (h : p 0 = 0) : p = tx 0 (sp p) := by rw [← h, tx_sp]

lemma join_local (hf : L.Fine (k+2) R d e) (leg : Leg k m R d c K)
    (hc : IsCompact K) (ht : ∀ p ∈ K, 0 ≤ p 0) (seam : L.Meets c K) :
    ∃ b : Cap, (∀ p ∈ K ∪ L.U, b.Vacuum k p) ∧ (∀ p ∈ K, Same b c p) ∧ Shared L b := by
  refine cap_joint hc.isClosed hf.compact.isClosed
    (fun _ hp => (leg.vacuum hp).self_of_nhds) (fun _ => local_vac hf) ?_
  rintro p ⟨hp, hu⟩
  have e := tx_seam (le_antisymm hu.1.2.2 (ht _ hp))
  rw [e] at hp ⊢
  have h := (seam _ hu.1.1 hp).2
  exact ⟨h.mono fun _ h => h.1, h.mono fun _ h => h.2⟩

/-! ## Shelf and kites -/

lemma to_infty {k : ℕ} : (k : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

section
variable [Static.API] [EdgeAPI]

lemma shelf_vac (hm : 0 ≤ m) (hR : 20000 * m < R) (hp : p ∈ wedge m R) :
    (edge m R).Vacuum k p := by
  have hr : 0 < R := lt_of_le_of_lt (by positivity) hR
  have hx : Static.Outer m (sp p) := ⟨hm, hR.trans_le hp.1⟩
  have b : 0 ≤ Static.bend m R p 0 := sub_nonneg.mpr hp.2.2.2
  have bf : Static.bend m R p 0 ≤ Static.F m (sp p) := sub_le_comm.mp hp.2.2.1
  have hz : Static.Zone m (Static.bend m R p) :=
    ⟨(Static.sp_bend ..).symm ▸ hx, (by norm_num : (-1:ℝ) / 4 < 0).trans_le b,
      (bf.trans_lt hx.outerFacts.F_upper).trans (by norm_num)⟩
  exact (EdgeAPI.vacuum hr hz
    (Static.API.sliced_bend hz hr b hp.2.1)).self_of_nhds.of_le to_infty

lemma finish [SecondAPI] {v : Kite} (hv : v.Start (k+2)) :
    ∃ c', Kite.Ok { v with c := c' } k ∧
      ∀ p ∈ v.K, ∀ᶠ q in 𝓝 p, c'.g q = v.c.g q ∧ c'.Ω q = v.c.Ω q := by
  have f := hv.future.of_le (l := (k : ℕ∞ω)) (by exact_mod_cast le_self_add (a := k))
  obtain ⟨a, va, ea, u⟩ :=
    join_local hv.fine f.toLeg f.compact (fun _ => future_time f) hv.meets
  have ag : ∀ p ∈ v.core ∩ wedge v.m v.R, Same a (edge v.m v.R) p := by
    rintro p ⟨hp|hp, w⟩
    · refine (ea p hp).trans ?_
      have e := tx_seam (le_antisymm w.2.1 (future_time f hp))
      rw [e] at hp ⊢
      have h := hv.aligned w.1 (f.bottom.mp hp).1
      exact ⟨h.mono fun _ h => h.1, h.mono fun _ h => h.2⟩
    · exact False.elim (hv.fine.small.not_ge (w.1.trans hp.1.1))
  obtain ⟨b, vb, eb, s⟩ := cap_joint hv.compact_core.isClosed
    (closed_wedge f.mass f.radius) va (fun _ => shelf_vac f.mass f.radius) ag
  have i p (h : p ∈ v.K) : Same b v.c p := (eb p (Or.inl h)).trans (ea p h)
  exact ⟨b, { hv with
    fine := hv.fine.of_le le_self_add
    meets := by
      intro x hx h
      obtain ⟨hl, ev⟩ := hv.meets x hx h
      refine ⟨hl, ?_⟩
      change ∀ᶠ p in _, b.g p = v.L.g p ∧ b.Ω p = 1
      filter_upwards [(i _ h).g, (i _ h).Ω, ev] with _ g o H; rwa [g, o]
    future := same_future i (fun _ h => vb _ (.inl (.inl h))) f
    aligned := same_align i (fun _ => future_outer f) hv.aligned
    shelf := ⟨fun h => (vb _ (.inr h)).eventually finite_order,
      fun h => (s _ h).g.and (s _ h).Ω⟩
    chamber := fun h =>
      let j := (eb _ (Or.inr h)).trans (u _ h)
      j.g.and j.Ω
    vacuum := fun h => (vb _ h).eventually finite_order },
    fun p h => (i p h).g.and (i p h).Ω⟩

end

/-! ## Vertical reset -/

variable {r : ℕ∞ω}

lemma floor_cd (h : ContDiff ℝ r L.b) : ContDiff ℝ r L.floorTime :=
  (contDiff_apply ..).sub (h.comp contDiff_sp)

lemma temporal_ev {T : V 4 → ℝ} (h : ContDiff ℝ 1 T) (v : c.Vacuum r p)
    (hp : (Cone.ofSlice (c.g p)).temporal (grad T p)) :
    ∀ᶠ q in 𝓝 p, (Cone.ofSlice (c.g q)).temporal (grad T q) :=
  Reset.eventually_temp
    (v.cd_g.continuousAt.tendsto.cone_ofSlice v.sliced.self_of_nhds
      (v.sliced.mono fun _ h => h.isSymm)) le_rfl h hp

/-! ### Clock for prepend

Assume the chamber already glued. In both prepends (past, closed future)
the seam coverage agrees exactly as far as the edge of the chamber.
-/

structure Joined (k : ℕ) (m R : ℝ) (L : Layer) (d e : Data)
    (c : Cap) (K : Set (V 4)) : Prop where
  hk : 2 ≤ k
  fine : L.Fine (k+1) R d e
  leg : Leg k m R d c K
  aligned : Aligned m R c
  compact : IsCompact K
  shared : Shared L c
  vac : ∀ p ∈ K ∪ L.U, c.Vacuum k p
  time {p : V 4} : p ∈ K → 0 ≤ p 0
  seam {y} : tx 0 y ∈ K ↔ rad y ≤ 10 * R ∧ 0 ≤ L.χ (tx 0 y)

variable {t : V 4 ≃ₜ V 4}

structure Change (k : ℕ) (c : Cap) (S : Set (V 4)) (t : V 4 ≃ₜ V 4) : Prop where
  hk : 2 ≤ k
  cd : ContDiff ℝ (k+1) t
  cd_inv : ContDiff ℝ (k+1) t.symm
  temporal : ∀ p ∈ S, (Cone.ofSlice (c.g p)).temporal (jacmat t p 0)
  vac : ∀ p ∈ S, c.Vacuum k p

structure Clock (k : ℕ) (L : Layer) (c : Cap) (S : Set (V 4))
    (t : V 4 ≃ₜ V 4) : Prop extends Change k c S t where
  sp_eq (p : V 4) : sp (t p) = sp p
  mono (y) : StrictMono fun s => t (tx s y) 0
  floor (y) : ∀ᶠ q in 𝓝 (L.base y), t q 0 = L.floorTime q

def VerticalAt (t : V 4 ≃ₜ V 4) (v : V 4) : Prop :=
  ∀ᶠ q in 𝓝 v, jacmat t q 0 = Pi.single 0 1

lemma jac_row (hp : DifferentiableAt ℝ t p) :
    jacmat t p 0 = grad (fun q => t q 0) p := by
  funext i; rw [jacmat_apply, grad, pd_apply hp]

lemma floor_base (L : Layer) (y) : L.floorTime (L.base y) = 0 := by
  simp [Layer.floorTime]

lemma outside_base (hf : L.Fine k R d e) {y} (hy : L.D ≤ rad y) :
    L.base y = tx 0 y := by
  rw [Layer.base, (hf.outside hy).self_of_nhds.1]

namespace Joined

variable (j : Joined k m R L d e c K)
include j

lemma core : IsCompact (K ∪ L.U) := j.compact.union j.fine.compact

lemma small : L.D ≤ 10 * R := j.fine.small.le.trans (by linarith only [j.leg.radius_pos])

lemma onK (hp : p ∈ K ∪ L.U) (h : 0 ≤ p 0) : p ∈ K := by
  rcases hp with h|u
  · exact h
  have e := tx_seam (le_antisymm u.1.2.2 h)
  rw [e, j.seam, ← e]
  exact ⟨u.1.1.trans j.small, u.2⟩

lemma onU (hp : p ∈ K ∪ L.U) (h : p 0 ≤ 0) (hr : rad (sp p) ≤ L.D) : p ∈ L.U := by
  rcases hp with a|b
  · have e := tx_seam (le_antisymm h (j.time a))
    rw [e] at a ⊢
    exact ⟨j.fine.seam_slab hr, (j.seam.mp a).2⟩
  · exact b

lemma baseU {y} (hy : L.base y ∈ K ∪ L.U) (hr : rad y ≤ L.D) :
    L.base y ∈ L.U :=
  j.onU hy (j.fine.nonpos _) (by rwa [Layer.sp_base])

lemma floor_nonneg (hp : p ∈ K ∪ L.U) : 0 ≤ L.floorTime p := by
  apply sub_nonneg.mpr
  rcases hp with a|b
  · exact (j.fine.nonpos _).trans (j.time a)
  · exact b.1.2.1

lemma floor_iff {y} :
    L.base y ∈ K ∪ L.U ↔ rad y ≤ 10 * R ∧ 0 ≤ L.χ (L.base y) := by
  rcases le_total (rad y) L.D with h|h
  · exact ⟨fun hy => ⟨h.trans j.small, (j.baseU hy h).2⟩,
      fun hy => Or.inr ⟨j.fine.base_slab h, hy.2⟩⟩
  · rw [outside_base j.fine h, ← j.seam]
    exact ⟨fun hy => j.onK hy le_rfl, Or.inl⟩

lemma base_temp (hp : p ∈ K ∪ L.U) (hl : L.floorTime p ≤ 0) :
    (Cone.ofSlice (c.g p)).temporal (grad L.floorTime p) := by
  rcases le_total (rad (sp p)) L.D with h|h
  · have e : L.base (sp p) = p := by
      rw [Layer.base, ← sub_eq_zero.mp (hl.antisymm (j.floor_nonneg hp)), tx_sp]
    rw [← e] at hp ⊢
    have u := j.baseU hp h
    rw [(j.shared _ u).g.eq_of_nhds]
    exact j.fine.temporal u
  · have hi : L.floorTime =ᶠ[𝓝 p] fun q => q 0 :=
      (continuous_sp.continuousAt.eventually (j.fine.outside h)).mono fun q h => by
        rw [Layer.floorTime, h.1, sub_zero]
    have ee : grad L.floorTime p = grad (fun q => q 0) p := funext fun _ => hi.pd_eq
    rw [ee, Reset.grad_time]
    exact (j.vac p hp).sliced.self_of_nhds.temporal

lemma lower : ∃ B, ∀ y, -B ≤ L.b y := by
  obtain ⟨s, hs⟩ := (isCompact_rad_le L.D).bddBelow_image j.fine.cd.continuous.continuousOn
  refine ⟨-min s 0, fun y => ?_⟩
  rw [neg_neg]
  rcases le_total (rad y) L.D with h | h
  · exact (min_le_left ..).trans (hs ⟨y, h, rfl⟩)
  · rw [(j.fine.outside h).self_of_nhds.1]; exact min_le_right ..

lemma reset {v : V 4} (hv : 0 < v 0) :
    ∃ t, Clock k L c (K ∪ L.U) t ∧ VerticalAt t v := by
  obtain ⟨B, hB⟩ := j.lower
  have hb : ContDiff ℝ (k+1) L.b := by exact_mod_cast j.fine.cd
  have o : (1:ℕ∞ω) ≤ k+1 := le_add_self
  have cd := floor_cd hb
  have hv' : 0 < L.floorTime v := sub_pos.mpr ((j.fine.nonpos _).trans_lt hv)
  obtain ⟨a, ha, temp⟩ := widen_compact j.core cd.continuous.continuousOn (fun p hp hl =>
    temporal_ev (cd.of_le o) (j.vac p hp) (j.base_temp hp hl))
  obtain ⟨b, hb, hlo⟩ := exists_between (lt_min ha hv')
  obtain ⟨hba, hv⟩ := lt_min_iff.mp hlo
  obtain ⟨t, h, high⟩ := Reset.reset_graph (c := fun p => Cone.ofSlice (c.g p))
    (K := K ∪ L.U) o (by exact_mod_cast to_infty (k := k+1))
    cd (fun _ => rfl) hB hb (fun p hp hl => temp p hp (hl.trans hba.le))
    (fun p hp => (j.vac p hp).sliced.self_of_nhds.temporal)
  have dt := h.cd.differentiable (zero_lt_one.trans_le o).ne'
  refine ⟨t, ⟨⟨j.hk, h.cd, h.inv, fun p hp => by rw [jac_row (dt p)]; exact h.temp hp,
    j.vac⟩, h.sp_eq, h.strict, fun y => h.low (floor_base L y).le⟩, ?_⟩
  filter_upwards [(high v hv).eventuallyEq_nhds] with p hp
  rw [jac_row (dt p), ← Reset.grad_affine B p]
  exact funext fun _ => hp.pd_eq

end Joined

/-! ## Carrying the cap by a clock change -/

def carry (c : Cap) (t : V 4 ≃ₜ V 4) : Cap where
  g := Coord.pullback t.symm c.g
  Ω := c.Ω ∘ t.symm
  d := (c.pull t.symm (fun _ => 1)).d

lemma carry_eq : carry c t = c.pull t.symm (fun _ => 1) := by
  simp [carry, Cap.pull, Function.comp_def]

variable {S : Set (V 4)}

namespace Change
variable (h : Change k c S t)
include h

lemma two : 2 ≤ (k : ℕ∞ω) := by exact_mod_cast h.hk
lemma nz : (k : ℕ∞ω) ≠ 0 := (zero_lt_two.trans_le h.two).ne'

lemma cdK : ContDiff ℝ k t := h.cd.of_le le_self_add
lemma ciK : ContDiff ℝ k t.symm := h.cd_inv.of_le le_self_add
lemma df : Differentiable ℝ t := h.cdK.differentiable h.nz
lemma di : Differentiable ℝ t.symm := h.ciK.differentiable h.nz

lemma jac (p) : jacmat t (t.symm p) * jacmat t.symm p = 1 := by
  rw [← jacmat_comp (h.df _) (h.di _),
    show t ∘ t.symm = id from funext t.apply_symm_apply, jacmat_id]

lemma jac' (p) : jacmat t.symm p * jacmat t (t.symm p) = 1 := mul_eq_one_comm.mp (h.jac p)

lemma det (p) : (jacmat t.symm p).det ≠ 0 := by
  have e := congrArg Matrix.det (h.jac p)
  rw [Matrix.det_mul, Matrix.det_one] at e
  exact right_ne_zero_of_mul (e.symm ▸ one_ne_zero)

lemma sliced (hp : t.symm p ∈ S) : Sliced ((carry c t).g p) := by
  have s := (h.vac _ hp).sliced.self_of_nhds
  have tp : (Cone.ofSlice (c.g (t.symm p))).temporal
      ((jacmat t (t.symm p))ᵀ *ᵥ Pi.single 0 1) := by
    rw [Matrix.mulVec_single_one]
    exact h.temporal _ hp
  have pt := (Cone.pull_temporal _ (h.det p)).mpr tp
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h.jac, Matrix.transpose_one,
    Matrix.one_mulVec] at pt
  exact (s.good.pull (h.det p)).sliced pt

lemma vacuum [CurvatureAPI] (hp : t.symm p ∈ S) : (carry c t).Vacuum k p := by
  have s := h.sliced hp
  rw [carry_eq] at s ⊢
  exact (h.vac _ hp).pull h.two h.cd_inv.contDiffAt (h.det p)
    contDiffAt_const one_ne_zero s

variable {f g : V 4 → ℝ}

lemma grad (df : DifferentiableAt ℝ f (t.symm p)) :
    Coord.gradUp (carry c t).g (f ∘ t.symm) p =
      jacmat t (t.symm p) *ᵥ Coord.gradUp c.g f (t.symm p) := by
  have e : (fun i => pd i (f ∘ t.symm) p) =
      (jacmat t.symm p)ᵀ *ᵥ fun j => pd j f (t.symm p) := by
    funext i
    rw [pd_comp df (h.di p), fderiv_apply_eq_sum_pd]
    rfl
  rw [Coord.gradUp, e, Coord.gradUp]
  change (pull _ _)⁻¹ *ᵥ _ = _
  rw [inv_pull, Matrix.inv_eq_left_inv (h.jac p), Matrix.mulVec_mulVec,
    mul_assoc, ← Matrix.transpose_mul, h.jac', Matrix.transpose_one, mul_one,
    Matrix.mulVec_mulVec]

lemma bil_grad (df : DifferentiableAt ℝ f (t.symm p))
    (dg : DifferentiableAt ℝ g (t.symm p)) :
    bil ((carry c t).g p) (Coord.gradUp (carry c t).g (f ∘ t.symm) p)
      (Coord.gradUp (carry c t).g (g ∘ t.symm) p) =
      bil (c.g (t.symm p)) (Coord.gradUp c.g f (t.symm p))
        (Coord.gradUp c.g g (t.symm p)) := by
  rw [h.grad df, h.grad dg]
  change bil (pull _ _) _ _ = _
  rw [bil_pull, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h.jac',
    Matrix.one_mulVec, Matrix.one_mulVec]

lemma out_aux (df : DifferentiableAt ℝ f (t.symm p))
    (s : Sliced (c.g (t.symm p)))
    (tp : (Cone.ofSlice (c.g (t.symm p))).temporal (jacmat t (t.symm p) 0))
    (out : Outflow c f (t.symm p)) :
    Outflow (carry c t) (f ∘ t.symm) p := by
  rw [Outflow, h.bil_grad df df, h.grad df]
  exact ⟨tp _ (s.causal_iff.mpr ⟨out.2.le, out.1.le⟩)
    (fun e => out.1.ne' (congrFun e 0)), out.2⟩

lemma dΩ (hp : p ∈ S) : DifferentiableAt ℝ c.Ω p :=
  (h.vac _ hp).cd_Ω.differentiableAt h.nz

lemma scri (hp : t.symm p ∈ S) (out : Outflow c c.Ω (t.symm p)) :
    Outflow (carry c t) (carry c t).Ω p :=
  h.out_aux (h.dΩ hp) (h.vac _ hp).sliced.self_of_nhds (h.temporal _ hp) out

lemma optical (hp : t.symm p ∈ S)
    (out : ∀ᶠ q in 𝓝 (t.symm p), ContDiffAt ℝ k f q ∧ Outflow c f q) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k (f ∘ t.symm) q ∧ Outflow (carry c t) (f ∘ t.symm) q := by
  have cd : ContDiff ℝ 1 (fun q => t q 0) :=
    contDiff_pi.mp (h.cd.of_le le_add_self) _
  have tp := h.temporal _ hp
  rw [jac_row (h.df _)] at tp
  filter_upwards [t.symm.continuous.continuousAt.eventually
    (out.and ((h.vac _ hp).sliced.and (temporal_ev cd (h.vac _ hp) tp)))] with q hq
  refine ⟨hq.1.1.comp _ h.ciK.contDiffAt,
    h.out_aux (hq.1.1.differentiableAt h.nz) hq.2.1 ?_ hq.1.2⟩
  rw [jac_row (h.df _)]
  exact hq.2.2

end Change

/-! ## The new leg and alignment -/

def slide (L : Layer) (p : V 4) := tx (p 0 + L.b (sp p)) (sp p)

namespace Clock
variable (h : Clock k L c S t)
include h

lemma base_t (y) : t (L.base y) = tx 0 y := by
  rw [← tx_sp (t _), h.sp_eq, (h.floor y).self_of_nhds, floor_base, Layer.sp_base]

lemma base_inv (y) : t.symm (tx 0 y) = L.base y := by
  rw [← h.base_t, t.symm_apply_apply]

lemma near_base (y) : Tendsto t.symm (𝓝 (tx 0 y)) (𝓝 (L.base y)) := by
  rw [← h.base_inv]; exact t.symm.continuous.continuousAt

lemma t_pos (p) : 0 < t p 0 ↔ L.b (sp p) < p 0 := by
  have he : t (tx (L.b (sp p)) (sp p)) 0 = 0 := congrFun (h.base_t _) 0
  simpa only [he, tx_sp] using ((h.mono (sp p)).lt_iff_lt (a := L.b (sp p)) (b := p 0))

lemma t_nonneg (p) : 0 ≤ t p 0 ↔ L.b (sp p) ≤ p 0 := by
  have he : t (tx (L.b (sp p)) (sp p)) 0 = 0 := congrFun (h.base_t _) 0
  simpa only [he, tx_sp] using ((h.mono (sp p)).le_iff_le (a := L.b (sp p)) (b := p 0))

lemma slide_eq (y) : ⇑t.symm =ᶠ[𝓝 (tx 0 y)] slide L := by
  filter_upwards [(h.near_base y).eventually (h.floor y)] with p hp
  have e : sp p = sp (t.symm p) := by rw [← h.sp_eq (t.symm p), t.apply_symm_apply]
  rw [t.apply_symm_apply, Layer.floorTime] at hp
  rw [slide, hp, e, sub_add_cancel, tx_sp]

end Clock

namespace Joined

variable (j : Joined k m R L d e c K) (h : Clock k L c (K ∪ L.U) t)
include j h

lemma outside {y} (hr : L.D ≤ rad y) : Same (carry c t) c (tx 0 y) := by
  have et : ⇑t.symm =ᶠ[𝓝 (tx 0 y)] id := by
    have hs : Tendsto sp (𝓝 (tx 0 y)) (𝓝 y) :=
      sp_tx 0 y ▸ continuous_sp.continuousAt
    refine (h.slide_eq y).trans ?_
    filter_upwards [hs.eventually (j.fine.outside hr)] with p hp
    rw [slide, hp.1, add_zero, tx_sp, id]
  exact ⟨(Coord.pullback_congr et _).trans (EventuallyEq.of_eq (Coord.pullback_id _)),
    et.fun_comp c.Ω⟩

lemma carry_aligned : Aligned m R (carry c t) := by
  intro y hl hr
  have o := j.outside h (j.fine.small.le.trans hl)
  filter_upwards [o.g, o.Ω, j.aligned hl hr] with _ g w H
  rwa [g, w]

lemma inside [SecondAPI] {y} (hy : L.base y ∈ L.U) :
    ∀ᶠ x in 𝓝 y, (carry c t).Ω (tx 0 x) = 1 ∧ Coord.sliceData (carry c t).physical 0 x = e x := by
  have g := j.shared _ hy
  have n := h.near_base y
  have eo : (carry c t).Ω =ᶠ[𝓝 (tx 0 y)] fun _ => 1 := n.eventually g.Ω
  have ep : (carry c t).physical =ᶠ[𝓝 (tx 0 y)] Coord.pullback (slide L) L.g := by
    refine EventuallyEq.trans ?_ (Coord.pullback_congr (h.slide_eq y) _)
    filter_upwards [eo, n.eventually g.g] with q eq eg
    rw [Cap.physical, eq, inv_one, one_pow, one_smul]
    change pull (c.g (t.symm q)) _ = _
    rw [eg]; rfl
  filter_upwards [tx0.eventually eo, tx0.eventually ep.eventuallyEq_nhds, j.fine.data hy]
    with _ o p b
  exact ⟨o, (Coord.sliceData_congr p).trans b.symm⟩

lemma bottom {y} : tx 0 y ∈ t.symm ⁻¹' (K ∪ L.U) ↔
    rad y ≤ 10 * R ∧ 0 ≤ L.χ (L.base y) := by
  rw [mem_preimage, h.base_inv, j.floor_iff]

lemma outside_K {y} (hy : tx 0 y ∈ t.symm ⁻¹' (K ∪ L.U)) (hr : L.D ≤ rad y) :
    tx 0 y ∈ K := by
  rwa [j.bottom h, outside_base j.fine hr, ← j.seam] at hy

lemma carry_leg [SecondAPI] [CurvatureAPI] :
    Leg k m R e (carry c t) (t.symm ⁻¹' (K ∪ L.U)) where
  vacuum hp := (h.toChange.vacuum hp).eventually finite_order
  mass := j.leg.mass
  radius := j.leg.radius
  inner := by
    intro y hy hr
    rcases le_total (rad y) L.D with hl|hl
    · rw [mem_preimage, h.base_inv] at hy
      exact j.inside h (j.baseU hy hl)
    · filter_upwards [tx0.eventually (j.outside h hl).ev,
        j.leg.inner (j.outside_K h hy hl) hr, j.fine.outside hl] with _ o g b
      rwa [o.Ω.eq_of_nhds, o.slice, b.2.1]
  outer := by
    intro y hy hr
    have hl := j.fine.small.le.trans hr
    filter_upwards [tx0.eventually (j.outside h hl).ev,
      j.leg.outer (j.outside_K h hy hl) hr] with _ o g
    rwa [o.Ω.eq_of_nhds, o.slice]

end Joined

/-! ## Spacetime region -/

/-- Putting local descriptions together across the seam. `Q` is the
common side condition (including the conformal-factor test). -/
public lemma Layer.Fine.union_local (hf : L.Fine k R d e)
    (hc : IsClosed K) (Q : V 4 → Prop)
    (pK : 0 ≤ p 0 → p ∈ K)
    (pU : p 0 ≤ 0 → rad (sp p) ≤ L.D → p ∈ L.U)
    (hi : p ∈ K → ∀ᶠ q in 𝓝 p, q ∈ K ↔ 0 ≤ q 0 ∧ Q q)
    (lo : p ∈ L.U → ∀ᶠ q in 𝓝 p, 0 ≤ L.χ q ↔ Q q) :
    ∀ᶠ q in 𝓝 p, q ∈ K ∪ L.U ↔ L.b (sp q) ≤ q 0 ∧ Q q := by
  have hi' : ∀ᶠ q in 𝓝 p, q ∈ K ↔ 0 ≤ q 0 ∧ Q q := by
    by_cases h : p ∈ K
    · exact hi h
    filter_upwards [hc.isOpen_compl.mem_nhds h, (continuous_apply 0).continuousAt.eventually
      (gt_mem_nhds (not_le.mp (mt pK h)))] with q a b
    exact iff_of_false a fun h => b.not_ge h.1
  have cs : IsClosed {q : V 4 | q 0 ≤ 0 ∧ rad (sp q) ≤ L.D} :=
    (isClosed_le (continuous_apply _) continuous_const).inter
      (isClosed_le (continuous_rad.comp continuous_sp) continuous_const)
  have lo' : ∀ᶠ q in 𝓝 p, q ∈ L.slab → (0 ≤ L.χ q ↔ Q q) := by
    by_cases h : p ∈ L.U
    · exact (lo h).mono fun _ e _ => e
    filter_upwards [cs.isOpen_compl.mem_nhds (show _ from fun a => h (pU a.1 a.2))]
      with q a b using False.elim (a ⟨b.2.2, b.1⟩)
  filter_upwards [hi', lo'] with q a b
  constructor
  · rintro (h|h)
    · exact ⟨(hf.nonpos _).trans (a.mp h).1, (a.mp h).2⟩
    · exact ⟨h.1.2.1, (b h.1).mp h.2⟩
  · rintro ⟨l, h⟩
    rcases le_or_gt 0 (q 0) with r|r
    · exact Or.inl (a.mpr ⟨r, h⟩)
    · have d : rad (sp q) ≤ L.D := by
        by_contra! h
        rw [(hf.outside h.le).self_of_nhds.1] at l
        exact r.not_ge l
      have s : q ∈ L.slab := ⟨d, l, r.le⟩
      exact Or.inr ⟨s, (b s).mpr h⟩

namespace Joined
variable (j : Joined k m R L d e c K) (h : Clock k L c (K ∪ L.U) t)
include j

lemma on_scri (hp : p ∈ K ∪ L.U) (ho : c.Ω p = 0) : p ∈ K :=
  hp.resolve_right fun u => one_ne_zero ((j.shared _ u).Ω.eq_of_nhds.symm.trans ho)

include h

lemma union_local (hp : t.symm p ∈ K ∪ L.U) (Q : V 4 → Prop)
    (hi : t.symm p ∈ K → ∀ᶠ q in 𝓝 (t.symm p), q ∈ K ↔ 0 ≤ q 0 ∧ Q q)
    (lo : t.symm p ∈ L.U → ∀ᶠ q in 𝓝 (t.symm p), 0 ≤ L.χ q ↔ Q q) :
    ∀ᶠ q in 𝓝 p, t.symm q ∈ K ∪ L.U ↔ 0 ≤ q 0 ∧ Q (t.symm q) := by
  filter_upwards [t.symm.continuous.continuousAt.eventually
    (j.fine.union_local j.compact.isClosed Q (j.onK hp) (j.onU hp) hi lo)] with q e
  rw [e, ← h.t_nonneg, t.apply_symm_apply]

end Joined

/-! ## Past prepend -/

section

variable {v : V 4}

lemma Change.vertex_grad (h : Change k c S t) (hv : v ∈ S) (ev : VerticalAt t v) :
    ∀ᶠ p in 𝓝 (t v),
      0 ≤ Coord.gradUp (carry c t).g (carry c t).Ω p 0 ↔ 0 ≤ Coord.gradUp c.g c.Ω (t.symm p) 0 := by
  have ct : Tendsto t.symm (𝓝 (t v)) (𝓝 v) := by
    simpa using (t.symm.continuous.continuousAt (x := t v)).tendsto
  filter_upwards [ct.eventually ev,
    ct.eventually ((h.vac _ hv).cd_Ω.eventually finite_order)] with p eq cd
  change 0 ≤ Coord.gradUp (carry c t).g (c.Ω ∘ _) p 0 ↔ _
  rw [h.grad (cd.differentiableAt h.nz)]
  change 0 ≤ jacmat _ _ 0 ⬝ᵥ _ ↔ _
  rw [eq, single_dotProduct, one_mul]

lemma Change.vertex_hessian [CurvatureAPI] (h : Change k c S t) (hv : v ∈ S)
    {b : ℝ} (eq : Coord.hessian c.g c.Ω v = b • c.g v) :
    Coord.hessian (carry c t).g (carry c t).Ω (t v) = b • (carry c t).g (t v) := by
  have vc := h.vac _ (show t.symm (t v) ∈ S by rwa [t.symm_apply_apply])
  change Coord.hessian (Coord.pullback _ _) (c.Ω ∘ t.symm) _ = b • pull (c.g (t.symm (t v))) _
  rw [Coord.IsMetricAt.hessian_pullback (vc.isMetricAt.of_le (one_le_two.trans h.two))
    (h.ciK.contDiffAt.of_le h.two) (h.det _) (vc.cd_Ω.of_le h.two),
    t.symm_apply_apply, eq, smul_pull]

variable [CurvatureAPI] [SecondAPI]

lemma carry_past (j : Joined k m R L d e c K) (full : ∀ p, 0 < L.χ p)
    (ps : PastShape c K v) (h : Clock k L c (K ∪ L.U) t) (ev : VerticalAt t v) :
    Past k m R e (carry c t) (t.symm ⁻¹' (K ∪ L.U)) (t v) where
  toLeg := j.carry_leg h
  bottom := by intro; simp only [j.bottom h, (full _).le, and_true]
  compact := t.symm.isCompact_preimage.mpr j.core
  local_iff := by
    intro p hp hv
    have ne : t.symm p ≠ v := fun e => hv (by rw [← e, t.apply_symm_apply])
    refine j.union_local h hp (fun q => 0 ≤ c.Ω q)
      (fun h => ps.local_iff h ne) (fun hu => ?_)
    filter_upwards [(j.shared _ hu).Ω] with q eq
    exact iff_of_true (full _).le (by rw [eq]; exact zero_le_one)
  scri := by
    intro p hp hv ho
    exact h.toChange.scri hp (ps.scri (j.on_scri hp ho)
      (fun e => hv (by rw [← e, t.apply_symm_apply])) ho)
  vertex := by
    rw [mem_preimage, t.symm_apply_apply]; exact Or.inl ps.vertex
  time_pos := (h.t_pos _).mpr ((j.fine.nonpos _).trans_lt ps.time_pos)
  Ω_zero := by
    change c.Ω _ = 0
    rw [t.symm_apply_apply, ps.Ω_zero]
  crit := by
    have d : DifferentiableAt ℝ c.Ω (t.symm (t v)) := by
      rw [t.symm_apply_apply]; exact h.toChange.dΩ (Or.inl ps.vertex)
    change fderiv ℝ (c.Ω ∘ t.symm) _ = _
    rw [fderiv_comp _ d (h.toChange.di _), t.symm_apply_apply, ps.crit,
      ContinuousLinearMap.zero_comp]
  hess := by
    obtain ⟨b, hb, eq⟩ := ps.hess
    exact ⟨b, hb, h.toChange.vertex_hessian (Or.inl ps.vertex) eq⟩
  cone_iff := by
    have ct : Tendsto t.symm (𝓝 (t v)) (𝓝 v) := by
      simpa using (t.symm.continuous.continuousAt (x := t v)).tendsto
    filter_upwards [ct.eventually ps.cone_iff,
      ct.eventually ((continuous_apply 0).continuousAt.eventually (le_mem_nhds ps.time_pos)),
      h.toChange.vertex_grad (Or.inl ps.vertex) ev] with p eq pos eg
    have iff : t.symm p ∈ K ∪ L.U ↔ t.symm p ∈ K :=
      ⟨fun h => j.onK h pos, Or.inl⟩
    rw [mem_preimage, iff, eq, eg]; rfl

lemma prepend_past (hk : 10 ≤ k)
    (layer : L.Fine (k + 10) R d e) (full : ∀ p, 0 < L.χ p)
    (quiet : Past (k + 10 : ℕ) m R d c K v) (edge : Aligned m R c)
    (seam : L.Meets c K) :
    ∃ c' K' v', Past k m R e c' K' v' ∧ Aligned m R c' := by
  have ps := quiet.of_le (l := k) (by exact_mod_cast le_self_add)
  obtain ⟨b, vb, eb, s⟩ := join_local (layer.of_le (by omega)) ps.toLeg ps.compact
    (fun _ => past_time ps) seam
  have pb := same_past eb (fun _ h => vb _ (Or.inl h)) ps
  have j : Joined k m R L d e b K :=
    { hk := by omega
      fine := layer.of_le (by omega)
      leg := pb.toLeg
      aligned := same_align eb (fun _ _ => ps.bottom.mpr) edge
      compact := pb.compact
      shared := s
      vac := vb
      time := past_time pb
      seam := by intro; simp only [ps.bottom, (full _).le, and_true] }
  obtain ⟨t, h, ev⟩ := j.reset ps.time_pos
  exact ⟨_, _, _, carry_past j full pb.toPastShape h ev, j.carry_aligned h⟩

end

/-! ## Prepend through a horizon -/

section
variable {α : V 3 → ℝ} {f J : V 4 → ℝ}

lemma joint_optical (j : Joined k m R L d e c K)
    (ps : FutureShape k c K f 0) (b : Bend k L K f J)
    (hp : p ∈ K ∪ L.U) (hj : J p ≤ 0) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k J q ∧ Outflow c J q := by
  rcases hp with hp|hp
  · have hf := (b.signK hp).self_of_nhds.nonpos.mp hj
    have he := b.zeroK hp (hf.antisymm ((ps.local_iff hp).self_of_nhds.mp hp).2.2)
    filter_upwards [ps.optical hp hf, he.eventuallyEq_nhds] with q h e
    exact ⟨h.1.congr_of_eventuallyEq e, (Same.out ⟨.rfl, .rfl⟩ e h.2)⟩
  · have hc := (b.signL hp).self_of_nhds.nonpos.mp hj
    filter_upwards [b.optical hp (hc.antisymm hp.2), (j.shared _ hp).ev] with q h s
    exact ⟨h.1, s.out .rfl h.2⟩

lemma joint_outside (j : Joined k m R L d e c K)
    (ps : FutureShape k c K f 0) (b : Bend k L K f J)
    (hp : p ∈ K ∪ L.U) (hj : 0 < J p) :
    ∀ᶠ q in 𝓝 p, 0 < J q := by
  rcases hp with hp|hp
  · have hf := (b.signK hp).self_of_nhds.1.mp hj
    filter_upwards [b.signK hp, ps.outside hp hf] with _ e h using e.1.mpr h
  · have hc := (b.signL hp).self_of_nhds.1.mp hj
    filter_upwards [b.signL hp, j.fine.positive hp.1 hc] with _ e h using e.1.mpr h

lemma joint_transverse (ps : FutureShape k c K f 0) (b : Bend k L K f J)
    (hp : p ∈ K) (hj : J p ≤ 0) (ho : c.Ω p = 0) :
    0 < p 0 ∧ bil (c.g p) (Coord.gradUp c.g c.Ω p) (Coord.gradUp c.g J p) < 0 := by
  have hf := (b.signK hp).self_of_nhds.nonpos.mp hj
  have he := b.zeroK hp (hf.antisymm ((ps.local_iff hp).self_of_nhds.mp hp).2.2)
  rw [Quiet.grad_congr _ he]; exact ps.transverse hp hf ho

variable [CurvatureAPI] [SecondAPI]

lemma carry_future (j : Joined k m R L d e c K)
    (ps : FutureShape k c K f 0) (b : Bend k L K f J)
    (h : Clock k L c (K ∪ L.U) t) :
    Future k m R e (J ∘ L.base) 0 (carry c t) (t.symm ⁻¹' (K ∪ L.U)) (J ∘ t.symm) where
  toLeg := j.carry_leg h
  compact := t.symm.isCompact_preimage.mpr j.core
  nonneg := le_rfl
  bottom := by intro; rw [j.bottom h, (b.reset.sign _).nonneg]
  band _ _ := Eventually.of_forall fun _ => congrArg J (h.base_inv _)
  off_band _ hα := by rwa [Function.comp_apply, h.base_inv]
  outer_α hr := (b.reset.sign _).1.mpr
    (j.fine.outside (j.fine.small.le.trans hr)).self_of_nhds.2.2
  local_iff := by
    intro p hp
    refine j.union_local h hp (fun q => 0 ≤ c.Ω q ∧ 0 ≤ J q) ?_ ?_
    · intro a; filter_upwards [ps.local_iff a, b.signK a] with _ e s
      rwa [s.nonneg]
    · intro a; filter_upwards [(j.shared _ a).Ω, b.signL a] with _ o s
      change _ = 1 at o
      rw [o, and_iff_right zero_le_one, s.nonneg]
  outside hp hj :=
    t.symm.continuous.continuousAt.eventually (joint_outside j ps b hp hj)
  optical hp hj := h.toChange.optical hp (joint_optical j ps b hp hj)
  scri hp ho := h.toChange.scri hp (ps.scri (j.on_scri hp ho) ho)
  transverse := by
    intro p hp hj ho
    obtain ⟨a, n⟩ := joint_transverse ps b (j.on_scri hp ho) hj ho
    constructor
    · have := (h.t_pos _).mpr ((j.fine.nonpos _).trans_lt a)
      rwa [t.apply_symm_apply] at this
    · have dj := (joint_optical j ps b hp hj).self_of_nhds.1.differentiableAt h.toChange.nz
      exact (h.toChange.bil_grad (h.toChange.dΩ hp) dj).trans_lt n

lemma prepend_future [BendAPI] (hk : 10 ≤ k)
    (layer : L.Fine (k + 100) R d e) (side : L.Horizon (k + 100) α)
    (quiet : Future (k + 100 : ℕ) m R d α 0 c K f) (edge : Aligned m R c)
    (seam : L.Meets c K) :
    ∃ c' K' h' β, Future k m R e β 0 c' K' h' ∧ Aligned m R c' ∧ L.ResetMark β := by
  have hk' : 2 ≤ k := by omega
  have lo : k + 10 ≤ k + 100 := by omega
  obtain ⟨J, b⟩ := BendAPI.joint hk' (layer.of_le lo) (side.of_le lo)
    (quiet.of_le (by exact_mod_cast lo)) seam
  have ps := quiet.of_le (l := k) (by exact_mod_cast le_self_add)
  obtain ⟨a, va, ea, s⟩ := join_local (layer.of_le (by omega)) ps.toLeg ps.compact
    (fun _ => future_time ps) seam
  have pa := same_future ea (fun _ h => va _ (Or.inl h)) ps
  have j : Joined k m R L d e a K :=
    { hk := hk'
      fine := layer.of_le (by omega)
      leg := pa.toLeg
      aligned := same_align ea (fun _ => future_outer ps) edge
      compact := pa.compact
      shared := s
      vac := va
      time := future_time pa
      seam := by intro; rw [pa.bottom, (side.sign _).nonneg] }
  obtain ⟨t, h, _⟩ := j.reset (v := fun _ => 1) zero_lt_one
  exact ⟨_, _, _, _, carry_future j pa.toFutureShape b h, j.carry_aligned h, b.reset⟩

end

public theorem makeCapAPI [CurvatureAPI] [SecondAPI] [Static.API] [EdgeAPI] [BendAPI] :
    CapAPI where
  past hk := prepend_past hk
  future hk := prepend_future hk
  finish_joint _ := finish

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Host.makeCapAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host
