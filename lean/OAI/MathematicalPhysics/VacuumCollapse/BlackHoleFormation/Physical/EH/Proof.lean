module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.HorizonInterior
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.OpticsDelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalEHAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.SkyAPI
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EH.Cuts

/-!
# Proof of the remaining horizon conclusions

Here we finish the generator and trapping claims, and assemble the
provider for `EH.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open SmoothBranching

set_option autoImplicit false

/-!
## Future affine completeness by redshift

A criterion in a single late chart. The nonpositive acceleration
condition need only be tested on the level hypersurface carrying
the generator.
-/

section
namespace Physical.EH

open Set Filter SmoothBranching.Lor

/-- Null tangents to the level set have nonnegative time component
of the Christoffel correction. -/
def Redshift (k : Lor (flat 4)) (W : Set (V 4)) (F : V 4 → ℝ) : Prop :=
  ∀ z ∈ W, F z = 0 → DifferentiableAt ℝ F z ∧
    ∀ v, bil (k.mat z) v v = 0 → fderiv ℝ F z v = 0 →
      0 ≤ Coord.christApply k.mat z v v 0

variable {k : Lor (flat 4)} {W : Set (V 4)} {F : V 4 → ℝ}
variable [GeoAPI]

private lemma Redshift.bound (hr : Redshift k W F)
    {p : ℝ → Tangent (flat 4)} {a b : ℝ}
    (hab : a ≤ b) (hgeo : k.GeoOn p (Icc a b))
    (hp : ∀ t ∈ Icc a b, (p t).base ∈ W ∧ F (p t).base = 0 ∧ k.normSq (p t) = 0) :
    (p b).base 0 - (p a).base 0 ≤ (p a).vec 0 * (b - a) := by
  let I := Icc a b
  let z (t : ℝ) : V 4 := (p t).base
  let v (t : ℝ) := (p t).vec 0
  let u (t : ℝ) := z t 0
  let π : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let C t := Coord.christApply k.mat (p t).base (p t).vec (p t).vec 0
  have h := (geoOn_flat_iff k).mp hgeo
  have du (t) (ht : t ∈ I) : HasDerivWithinAt u (v t) I t :=
    π.hasFDerivAt.comp_hasDerivWithinAt t (h _ ht).1
  have dv (t) (ht : t ∈ I) : HasDerivWithinAt v (-C t) I t :=
    π.hasFDerivAt.comp_hasDerivWithinAt t (h _ ht).2
  have ha : a ∈ I := left_mem_Icc.mpr hab
  have hu : DifferentiableOn ℝ u I := fun t ht => (du t ht).differentiableWithinAt
  have cv : Convex ℝ I := convex_Icc a b
  have hv : AntitoneOn v I := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -C t) cv
      (fun t ht => (dv t ht).continuousWithinAt)
      (fun t ht => (dv t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    obtain ⟨hw, hf, hn⟩ := hp _ (interior_subset ht)
    obtain ⟨hd, hh⟩ := hr _ hw hf
    refine neg_nonpos.mpr (hh _ hn ?_)
    have nh := mem_interior_iff_mem_nhds.mp ht
    have dz : HasDerivAt z (p t).vec t :=
      (h _ (interior_subset ht)).1.hasDerivAt nh
    exact (hd.hasFDerivAt.comp_hasDerivAt _ dz).unique
      ((hasDerivAt_const _ 0).congr_of_eventuallyEq
        (mem_of_superset nh fun _ h => (hp _ h).2.1))
  refine cv.image_sub_le_mul_sub_of_deriv_le hu.continuousOn (hu.mono interior_subset)
    ?_ a ha b (right_mem_Icc.mpr hab) hab
  intro t ht
  have hti := interior_subset ht
  exact ((du t hti).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv.trans_le
    (hv ha hti hti.1)

variable {M : Mfd 4} {g : Lor M} {U X : Set M}
variable {c : M → V 4}

/-- A causal ray escaping to plus-infinity along the zero level set
can be parametrized affinely with infinite length if it's achronal.
The criterion is localized to a tail in the chart domain X. -/
lemma Redshift.complete [NormalAPI] (hr : Redshift k W F)
    (hg : g.Regular 2 U) (hx : g.Regular 2 X) (hk : k.Regular 2 W)
    (hc : g.LocalIso k 1 X W c)
    {q : ℝ → M} (hq : g.CausalOn q (Ici 0)) (hm : MapsTo q (Ici 0) U)
    (hn : ∀ t ∈ Ici 0, ¬g.Chron U (q 0) (q t))
    (he : ∀ᶠ t in atTop, q t ∈ X ∧ F (c (q t)) = 0)
    (hl : Tendsto (fun t => c (q t) 0) atTop atTop) :
    ∃ p : Tangent M, p.base = q 0 ∧ g.IsCausal p ∧ p.vec ≠ 0 ∧ g.normSq p = 0 ∧
      ∀ b : ℝ, 0 ≤ b → g.Lives U p b ∧ g.pos U p b ∈ q '' Ici 0 := by
  have ne : ∃ t ∈ Ici 0, q 0 ≠ q t := by
    obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop 0).and
      (hl.eventually (eventually_gt_atTop (c (q 0) 0)))).exists
    exact ⟨t, ht, fun e => ht'.ne (congrArg (fun x => c x 0) e)⟩
  obtain ⟨p, s, e, pne, pc, pn, s0, cs, mono, hs⟩ :=
    hg.null_param ordConnected_Ici isLeast_Ici hq hm hn ne
  refine ⟨p, e, pc, pne, pn, fun b hb => ?_⟩
  obtain ⟨t, ht⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and he)
  have ht0 := (ht t le_rfl).1
  let r (y : ℝ) := tangentMap M (flat 4) c (g.flow U p y)
  let v := (r (s t)).vec 0
  obtain ⟨T, hT, hlarge⟩ := ((eventually_ge_atTop t).and
    (hl.eventually (eventually_gt_atTop (|v| * b + c (q t) 0)))).exists
  have hT0 := ht0.trans hT
  suffices big : b ≤ s T by
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc hT0 (cs.mono Icc_subset_Ici_self)
      ⟨s0.trans_le hb, big⟩
    exact ⟨(hs z hz.1).1, z, hz.1, (hs z hz.1).2.symm⟩
  by_contra! small
  have I {y} (hy : y ∈ Icc (s t) (s T)) :
      g.Lives U p y ∧ g.pos U p y ∈ X ∧ F (c (g.pos U p y)) = 0 := by
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc hT
      (cs.mono (fun _ h => ht0.trans h.1)) hy
    obtain ⟨hz0, hz'⟩ := ht z hz.1
    exact ⟨(hs z hz0).1, (hs z hz0).2.symm ▸ hz'⟩
  have gOn : k.GeoOn r (Icc (s t) (s T)) :=
    hc.geoOn hx hk ((hg.geoOn_flow p).mono fun _ h => (I h).1)
      (fun _ h => (I h).2.1)
  have ha := mono ht0 hT0 hT
  have hb' := s0.symm.trans_le (mono self_mem_Ici ht0 ht0)
  apply hlarge.not_ge
  rw [← (hs _ ht0).2, ← (hs _ hT0).2, ← sub_le_iff_le_add]
  refine (hr.bound ha gOn ?_).trans (mul_le_mul (le_abs_self _)
    ((sub_le_self _ hb').trans small.le) (sub_nonneg.mpr ha) (abs_nonneg _))
  intro y hy
  obtain ⟨hl, hx, hf⟩ := I hy
  exact ⟨hc.mapsTo hx, hf, (hc.bil hx _ _).trans ((hl.normSq_flow hg).trans pn)⟩

end Physical.EH
end

/-! ## Redshift on the graph -/

section
namespace Physical.EH
open Set Filter Topology Kerr SmoothBranching.Lor

namespace Work
variable {S : Scene} {D : Deck S} {p : Place S.N} {d : Backdrop} {b C B H L : ℝ} {f : News}
variable (h : Work D p d b C B H L f)

include h
variable [Deck.API]

lemma redshift : Redshift (k D) bulk d.h.gap := by
  intro z hz hg
  have ha := (pow_pos h.ok.R_pos 2).ne'
  have hb := (inv_pos.mpr (pow_pos hz.2.1 2)).ne'
  refine ⟨(h.gap_cd hz).differentiableAt (by decide), ?_⟩
  intro v hn ht
  by_cases hv : v = 0
  · rw [hv, Coord.christApply_zero_left]; exact le_rfl
  have h0 : v 0 ≠ 0 := fun e => ((h.sliced hz).bil_pos e hv).ne hn.symm
  rw [h.mat hz, physical, smul_bil, smul_bil] at hn
  have hn' := (mul_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left ha)).resolve_left hb
  let w := (v 0)⁻¹ • v
  have hh : 0 ≤ Coord.christApply (physical d.g) z w w 0 := by
    refine le_trans (by norm_num : (0:ℝ) ≤ 0.1)
      (h.height.redshift (ahead hz.1.le) hg (inv_mul_cancel₀ h0) ?_ ?_)
    · rw [bil_smul_left, bil_smul_right, hn', mul_zero, mul_zero]
    · rw [map_smul, ht, smul_zero]
  have vw : v = v 0 • w := (smul_inv_smul₀ h0 v).symm
  rw [Coord.christApply_congr (h.agrees hz), Coord.christApply_smul ha,
    vw, Coord.christApply_smul_left, Coord.christApply_smul_right, smul_smul, ← sq]
  exact mul_nonneg (sq_nonneg _) hh

end Work

/-! ## Complete generators through every horizon point -/

namespace Long
variable {S : Scene} {D : Deck S} {p : Place S.N} {d : Backdrop} {b C B H L : ℝ} {f : News}
variable (h : Long D p d b C B H L f)

variable [PathTheory] [PushAPI] [Deck.API] [Deck.SkyAPI]
variable [LimitAPI] [GeoAPI] [NormalAPI] [KAPI]
include h

lemma affine {q} (hq : Ruling D p q) :
    ∃ v : Tangent S.N, v.base = q 0 ∧ S.g.IsCausal v ∧ v.vec ≠ 0 ∧ S.g.normSq v = 0 ∧
      ∀ t : ℝ, 0 ≤ t → S.g.Lives S.R v t ∧ S.g.pos S.R v t ∈ q '' Ici 0 := by
  have esc := h.escapes hq
  have late := esc.eventually (eventually_gt_atTop 0)
  refine h.redshift.complete (h.state.regularR.of_le (by decide))
    (h.zone_regular.of_le (by decide)) (h.regular.of_le (by decide))
    (h.iso_zone.of_le (by decide)).toLocalIso ?_ (fun _ ht => (hq.hor ht).2) ?_ ?_ ?_
  · rw [← h.ok.same.causalOn]; exact hq.ray.causalOn
  · intro t ht
    rw [← h.ok.same.chron]
    exact fun he => h.sight.signal.not_chron (hq.hor self_mem_Ici) (hq.hor ht)
      (he.mono inter_subset_left)
  · exact (late.and (eventually_ge_atTop 0)).mono fun _ ht => h.on_graph (hq.hor ht.2) ht.1
  · exact esc.congr' (late.mono fun _ ht => tick_late (late_of_pos ht))

lemma area_horizon : Area.Horizon p.g univ ((D.sky p).horizon univ) := by
  have s := h.sight.signal
  have hw := s.horizonW h.sight.compact
  refine ⟨hw.subset, hw.achronal, ?_, hw.compact⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := s.image_hor.symm ▸ hx
  obtain ⟨q, hq, rfl⟩ := h.base.ruling hy
  obtain ⟨v, e, hc, hn, hl, hm⟩ := h.affine hq
  have hv : v.base ∈ S.R := e.symm ▸ hy.2
  have i : S.g.LocalIso p.g 1 S.R univ p.e :=
    (h.state.iso.of_le (by decide)).toLocalIso
  refine ⟨tangentMap S.N p.M p.e v, congrArg p.e e, (i.causal_iff hv).mpr hc, ?_,
    (i.bil hv _ _).trans hl, ?_⟩
  · have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (i.det _ hv))
    exact fun h => hn (Matrix.mulVec_injective_of_isUnit unit
      (h.trans (Matrix.mulVec_zero _).symm))
  · intro t ht
    have hg : S.g.Regular 2 S.R := h.state.regularR.of_le (by decide)
    obtain ⟨hl, u, hu, e⟩ := hm t ht
    refine ⟨i.lives hg s.spacetime hl, ?_⟩
    rw [← i.map_pos hg s.spacetime hl, ← e]
    exact (s.map_horizon (hq.hor hu).2).mpr (hq.hor hu)

end Long

/-! ## Trapped spheres in the strictly late phase -/

section

variable [SurfaceAPI]

lemma trap_map {M N : Mfd 4} {g : Lor M} {g' : Lor N} {U : Set M} {W : Set N}
    {e : M → N} (i : g.IsoEmb g' 1 U W e) (hg : g'.Regular 1 W)
    {a : sph 2 → M} (h : TrappedSphere g U a) :
    TrappedSphere g' W (e ∘ a) := by
  have fst (p) := SurfaceAPI.first_comp i.toLocalIso ((h.cd p).of_le (by decide)) (h.mem p)
  refine
    { cd := fun p => (i.cdAt (h.mem p)).comp p (h.cd p)
      mem := fun p => i.mapsTo (h.mem p)
      injective := fun p q he => h.injective (i.injOn (h.mem p) (h.mem q) he)
      spacelike := fun p => (fst p).symm ▸ h.spacelike p
      trap := ?_ }
  intro p k hc hn hl ho
  have hp := h.mem p
  have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (i.det _ hp))
  obtain ⟨ν, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr unit k
  rw [fst, SurfaceAPI.second_comp i.toLocalIso hg (h.cd p) hp]
  refine h.trap p ν ((i.causal_iff hp).mp hc) (by rintro rfl; exact hn (Matrix.mulVec_zero _))
    ((i.bil hp _ _).symm.trans hl) ?_
  intro v
  rw [← i.bil hp, Matrix.mulVec_mulVec,
    ← jac_comp p ((i.cdAt hp).of_le (by decide)) ((h.cd p).of_le (by decide))]
  exact ho v

lemma trap [InteriorAPI] [Deck.API] [PathTheory] :
    ∀ᶠ d in Backdrop.spinning, ∀ {S : Scene} {D : Deck S} {p : Place S.N}
      {b C B H L : ℝ} {f : News},
      Long D p d b C B H L f → C < b → ∃ i, TrappedSphere p.g univ i ∧ range i ⊆ p.e '' S.R := by
  apply Eventually.mono (InteriorAPI.trap.filter_mono Backdrop.spinning_le)
  intro d trap S D p b C B H L f h hb
  obtain ⟨T, hT⟩ := h.survives hb
  obtain ⟨t, ht, ht'⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop T)).exists
  have bulk (n) : trapSphere t n ∈ bulk := by
    refine ⟨ht, ?_⟩
    rw [x_trapSphere]
    constructor <;> norm_num [trapX, wallX]
  have patch (n) : trapSphere t n ∈ patch D :=
    ⟨bulk n, (h.ok.R_symm (bulk_half (bulk n))).mpr
      ⟨hT _ (bulk_half (bulk n)).1 ht', (bulk n).2.1⟩⟩
  exact ⟨_, trap_map (h.iso_patch.of_le (by decide))
    (h.sight.signal.spacetime.of_le (by decide))
    (trap (ahead ht.le) (pow_pos h.ok.R_pos 2) patch
      (fun n => h.agrees (bulk n)) (fun n _ => h.future (bulk n))),
    by rintro _ ⟨n, rfl⟩; exact ⟨_, (patch n).2, rfl⟩⟩

end

/-! ## Horizon provider -/

public theorem provider [PathTheory] [PushAPI] [Deck.API] [Deck.SkyAPI]
    [LimitAPI] [GeoAPI] [NormalAPI] [KAPI] [SurfaceAPI]
    [ArrivalsAPI] [HorizonAPI] [Backdrop.DelayAPI] [InteriorAPI] : API where
  consequences := by
    obtain ⟨H, L, h⟩ := eventual
    refine ⟨_, h.and trap, ?_⟩
    intro S D p d b B C f hd m ph ok st em pr si
    have w : Work D p d b C B H L f := ⟨hd.1, m, ph, ok, st, em, pr, si⟩
    have l (hb : C ≤ b) : Long D p d b C B H L f := ⟨w, hb⟩
    exact
      { account := w.account
        incomplete := w.incomplete
        black := fun hb => (l hb).black
        late := fun hb => ⟨_, _, ⟨_, (l hb).good⟩, (l hb).area_horizon, (l hb).late⟩
        trapped := fun hb => hd.2 (l hb.le) hb }

end Physical.EH
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.EH.provider
end Assembly.Main

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
