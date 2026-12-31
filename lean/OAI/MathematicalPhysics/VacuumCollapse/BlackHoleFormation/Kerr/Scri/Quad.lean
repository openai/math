module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.KerrScriQuadAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Cylinder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet

/-!
# Secant control of projected jets
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open Filter SmoothBranching.Ultra
open scoped Topology

variable {p : PCoord} {z : V 4} {θ : Quad} {d : Hy (Four → Backdrop)} {d₀ : Backdrop}

private def area (p : PCoord) := OK 100 p ∧ Margin (projects 100 p)

private lemma area_open (hp : area p) : ∀ᶠ q in 𝓝 p, area q :=
  (show ∀ᶠ q in 𝓝 p, OK 100 q from (isOpen_OK _).mem_nhds hp.1).and (hp.2.project hp.1)

private abbrev P (b : Backdrop) := gw b.cyl.g ∘ projects 100

private lemma near_bound {x : Hy ℝ} {a : ℝ} (hx : Near (𝓝 a) x) : x ≲ 1 := by
  obtain ⟨C, hC, h⟩ := hx.bounded
  exact ⟨C, hC, h.mono fun h => by rw [abs_one, mul_one]; exact h.le⟩

private lemma power_bound {a b : Hy Backdrop} {q : Hy PCoord} {η : Hy ℝ}
    (ha : Ev (Output a)) (hb : Ev (Output b))
    (hc : Ev (OutClose 6 a.g b.g η)) (hp : area p) (hq : Near (𝓝 p) q) :
    jnorm 6 (P a - P b) q ≲ η := by
  have hk := near_bound (hq.snd.fst.map_nhds (powerCost_cont 6 100 hp.1.1))
  refine .trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_)
    ((hk.mul (.refl η)).trans (.of_ev_eq (.of_forall (one_mul η))))
  filter_upwards [ha, hb, hc, hq.ev (area_open hp)] with i ha hb hc h
  exact ((ha.compare hb hc h.2).estimate h.1).bound

private structure Fourfold (θ : Quad) (d : Hy (Four → Backdrop)) (d₀ : Backdrop) : Prop where
  ref : Output d₀
  out (a) : Ev (Output (d a))
  tame : θ.Tame (OutClose 6) (fun a => (d a).g)
  calm : θ.Calm Cylinder (fun a => (d a).g)
  close (a) : ∃ η : Hy ℝ, η ≺ 1 ∧ Ev (OutClose 6 (d a).g d₀.g η)

variable (h : Fourfold θ d d₀)
include h

private lemma Fourfold.base (hp : area p) (a : Four) {q : Hy PCoord} (hq : Near (𝓝 p) q) :
    NearJet 6 (P (d a)) (P d₀) q p := by
  obtain ⟨_, hs, hc⟩ := h.close a
  refine .of_jnorm_sub hq ?_ ((h.ref.co hp.2).power _ hp.1 rfl)
    (near_zero_iff.mpr ((power_bound (h.out a) (.of_forall h.ref) hc hp hq).trans_strict hs))
  filter_upwards [h.out a, hq.ev (area_open hp)] with i ha h
  exact (ha.co h.2).power _ h.1 rfl

private lemma Fourfold.bounds (hp : area p) :
    θ.FieldBounds 6 (fun a => P (d a)) p where
  base a _ hq := ⟨(h.base hp a hq).cd, near_bound (h.base hp a hq).jnorm⟩
  rate i _ hq := by
    obtain ⟨_, hs, hc⟩ := h.tame (i, true) (i, false)
    exact (power_bound (h.out _) (h.out _) hc hp hq).trans (hs.same rfl)

private lemma Fourfold.defect (hp : area p) :
    θ.HasDefectAt 5 (fun a => P (d a)) (P d₀) (θ.deltaFn (fun a => P (d a))) p :=
  Quad.FieldBounds.ascoli_of_near (h.bounds hp) ((area_open hp).mono
    fun _ hy a => (h.base hy a (.const _)).near)

omit h

private lemma Margin.lt_two (hz : Margin z) : x z < 2 := hz.small.trans one_lt_two

private lemma Margin.section_eq (hz : Margin z) :
    projects 100 (raises 100 z) = z :=
  projects_raises power_cyl.pos hz.lo hz.lt_two

private lemma Margin.area (hz : Margin z) : area (raises 100 z) :=
  ⟨ok_raises power_cyl.pos hz.lo hz.lt_two, by rwa [hz.section_eq]⟩

private lemma Margin.inside (hz : Margin z) (hx : 0 < x z) :
    ∀ᶠ w in 𝓝 z, Margin w ∧ 0 < x w := by
  filter_upwards [hz.eventually, (continuous_x.tendsto z).eventually (lt_mem_nhds hx)] with w hw h
  exact ⟨hw h.le, h⟩

include h

private lemma Fourfold.inside (hz : Margin z) (hx : 0 < x z) :
    θ.Smooth (fun a => gw (d a).cyl.g z) := by
  -- In the interior differentiate the smooth secant family of metric components.
  have hs := ((h.defect hz.area).pre (contDiffAt_raises _ hx hz.lt_two)).clm
    (ContinuousLinearMap.fst ℝ _ _)
  have hs := hs.congr (g := fun a => (d a).cyl.g) (fun a w hw =>
    (hw.ev (hz.inside hx)).mono fun hw => congrArg (d a).cyl.g hw.1.section_eq)
  have hs := hs.smoothAt ((hz.inside hx).mono fun w hw =>
    (h.calm w (hw.1.interior hw.2)).congr (fun a => .of_forall (Backdrop.cyl_g_eq _ hw.2).symm))
  exact hs.smooth.prod (hs.fderiv_right (show 4+1 ≤ 5 by decide)).smooth

private lemma Fourfold.boundary (hz : Margin z) :
    θ.Smooth (fun a => gw (d a).cyl.g z) := by
  -- The defect vanishes up to the boundary by continuity.
  have hd := h.defect hz.area
  rw [← hz.section_eq]
  apply hd.smooth_iff.mpr
  have := neBot_inside hz.lo
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hd.cd_defect.continuousAt.tendsto.comp (continuousAt_raises _ hz.lt_two)).mono_left
      (nhdsWithin_le_nhds (s := {w | 0 < x w})))
    tendsto_const_nhds (eventually_nhdsWithin_iff.mpr ?_)
  filter_upwards [hz.eventually] with w hw hx
  have hm := hw (le_of_lt hx)
  change θ.delta (fun a => gw (d a).cyl.g (projects 100 (raises 100 w))) = 0
  rw [hm.section_eq]
  exact (h.inside hm hx).zero

private lemma Fourfold.smooth (hp : area p) :
    θ.SmoothAt 5 (fun a => P (d a)) (P d₀) p :=
  (h.defect hp).smoothAt ((area_open hp).mono fun _ hq => h.boundary hq.2)

omit h

public theorem quadAPI : Backdrop.ScriQuadAPI where
  regime := by
    refine ⟨{b | Output b}, ev_output, ?_⟩
    intro θ d d₀ h₀ hd ht hm hc p hp hx
    have h : Fourfold θ d d₀ :=
      ⟨h₀, fun a => hd.mono fun h => h a, ht, hm, hc⟩
    exact h.smooth ⟨hp, margin_stage hx⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri
