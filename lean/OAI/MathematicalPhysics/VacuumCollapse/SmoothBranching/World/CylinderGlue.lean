module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.CylinderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.SignAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.StripBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldCrossing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManForward
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManNull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Joining the cylinders

See Am2. We join two portions of a horizon. Lower, in the expansion
chamber, and upper, a level of an optical strip. The cylinder itself
ends on a cut; it is embedded because the two coordinate descriptions
are embeddings, and going sufficiently far down the chamber the surface
leaves any given compact.

The more delicate part is regularity: we are initially given pieces
of different regularities, and do not even assume that the tangent
planes match at the join. We propagate regularity along the rulings:
wherever it is high in the chamber, stays high along a ruling in the
physical region (assuming corresponding high metric regularity).
We use short-segment null rigidity in exponential coordinates and the
inverse function theorem; see `propagate_cd`.

This applies both in the asymptotically flat problem and with a reflecting
wall (`ShapeA`). We also prove higher regularity through an endpoint at
a wall if given further properties there; see `Through`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Matrix ContDiff

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-! ## Propagation of regularity -/

section Propagation

variable {m : ℕ} {X : Mfd m} {N : Mfd 4} {k : ℕ∞ω}

/-- Right inverse, continuous and already C¹ on one side. The one-sided
derivative suffices to check the determinant. -/
lemma improve_inv {R ψ : X → X} {x : X} {s : Set X}
    (hk : 1 ≤ k) (reg : Reg X k)
    (hs : UniqueJacWithinAt X s x) (hc : ContinuousAt R x)
    (hd : CdWithinAt X X 1 R s x)
    (hψ : CdAt X X k ψ (R x)) (hi : ψ ∘ R =ᶠ[𝓝 x] id) :
    CdAt X X k R x := by
  have ht := (hψ.hasJacAt hk).comp_hasJacWithinAt x (hd.hasJacWithinAt le_rfl)
  have he := ht.unique hs (hasJacAt_id.congr_of_eventuallyEq hi).hasJacWithinAt
  exact hψ.cdAt_of_comp_left hk (Matrix.det_ne_zero_of_right_inverse he) hc
    ((reg x).congr_of_eventuallyEq hi)

/-- Given a smooth model `F` in an alternative longitudinal parameter
`r`, recover smoothness in the original parameter (read by `T`). -/
lemma improve_clock {p : ℝ × X} {e F : ℝ × X → N} {T : N → ℝ}
    {r : X × N → ℝ} {s : Set (ℝ × X)}
    (hk : 1 ≤ k) (reg : Reg X k)
    (hs : UniqueJacWithinAt (line ×ᵐ X) s p)
    (hc : ContinuousAt e p) (hd : CdWithinAt (line ×ᵐ X) N 1 e s p)
    (hT : CdAt N line k T (e p)) (clock : T ∘ e =ᶠ[𝓝 p] Prod.fst)
    (hr : CdAt (X ×ᵐ N) line 1 r (p.2, e p))
    (hF : CdAt (line ×ᵐ X) N k F (r (p.2, e p), p.2))
    (he : ∀ᶠ q in 𝓝 p, F (r (q.2, e q), q.2) = e q) :
    CdAt (line ×ᵐ X) N k e p := by
  let R (q : ℝ × X) := (r (q.2, e q), q.2)
  let ψ (q : ℝ × X) := (T (F q), q.2)
  have hcomp : F ∘ R =ᶠ[𝓝 p] e := he
  have hψ : CdAt (line ×ᵐ X) (line ×ᵐ X) k ψ (R p) := by
    have ht : CdAt N line k T (F (R p)) := by rw [show F (R p) = e p from he.self_of_nhds]; exact hT
    exact (hF.andThen ht).prodMk (cdAt_snd (reg _))
  have hcR : ContinuousAt R p :=
    (hr.continuousAt.tendsto.comp (continuousAt_snd.prodMk_nhds hc)).prodMk_nhds continuousAt_snd
  have hdR : CdWithinAt (line ×ᵐ X) (line ×ᵐ X) 1 R s p := by
    have hsnd : CdWithinAt (line ×ᵐ X) X 1 Prod.snd s p :=
      (cdAt_snd (X.reg_one _)).cdWithinAt
    exact ((hsnd.prodMk hd).andThen hr).prodMk hsnd
  have hi : ψ ∘ R =ᶠ[𝓝 p] id := by
    filter_upwards [he, clock] with q hq ht
    exact Prod.ext ((congrArg T hq).trans ht) rfl
  have hR := improve_inv hk (reg_line.prod reg) hs hcR hdR hψ hi
  exact (hR.andThen hF).congr_of_eventuallyEq hcomp.symm

variable [Lor.GeoAPI] {g : Lor N}

/-- Local step. `a,b` are positions at two earlier times viewed as
functions of label alone. The three positions are lined up in log
coordinates centred at `a`. -/
lemma local_step {p : ℝ × X} {e : ℝ × X → N} {T : N → ℝ}
    {a b : X → N} {s : Set (ℝ × X)} {U : Set N}
    (hk : 1 ≤ k) (hk' : k ≤ ∞) (reg : Reg X k)
    (hs : UniqueJacWithinAt (line ×ᵐ X) s p)
    (hc : ContinuousAt e p) (hd : CdWithinAt (line ×ᵐ X) N 1 e s p)
    (hT : CdAt N line k T (e p)) (clock : T ∘ e =ᶠ[𝓝 p] Prod.fst)
    (hg : g.Regular (k + 1) U) (hn : g.Normal U)
    (ha : CdAt X N k a p.2) (hb : CdAt X N k b p.2) (hne : a p.2 ≠ b p.2)
    (lineup : ∀ᶠ q in 𝓝 p, a q.2 ∈ U ∧ b q.2 ∈ U ∧ e q ∈ U ∧
      ∃ c : ℝ, g.log U (a q.2) (e q) = c • g.log U (a q.2) (b q.2)) :
    CdAt (line ×ᵐ X) N k e p := by
  obtain ⟨hap, hbp, hep, -⟩ := lineup.self_of_nhds
  let v (x : X) := g.log U (a x) (b x)
  let w (z : X × N) := g.log U (a z.1) z.2
  have hv : CdAt X (N.TM hg.reg₂) k v p.2 :=
    (ha.prodMk hb).andThen (hn.cdAt_log_of_regular hg hk hk' hap hbp)
  have hid : CdAt (X ×ᵐ N) (X ×ᵐ N) 1 id (p.2, e p) := Mfd.reg_one _ _
  have hw : CdAt (X ×ᵐ N) (N.TM hg.reg₂) 1 w (p.2, e p) :=
    ((hid.fst.andThen (ha.of_le hk)).prodMk hid.snd).andThen (hn.cdAt_log hap hep)
  -- Recover the affine parameter by one component in a fixed frame.
  let L := Tangent.coord N (N.chart (a p.2))
  have hv0 : L (v p.2) ≠ 0 := by
    have hh : L (v p.2) = (v p.2).vec := Tangent.coord_self (v p.2)
    rw [hh]
    intro he
    have he' : g.log U (a p.2) (b p.2) = ⟨a p.2, 0⟩ := Tangent.ext rfl he
    have he'' := hn.exp_log hap hbp
    rw [he', hn.toRegular.exp_zero hap] at he''
    exact hne he''
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  let r (z : X × N) := L (w z) i / L (v z.1) i
  have hvL : CdAt X line 1 (fun x => L (v x) i) p.2 :=
    cdAt_pi.mp ((hv.of_le hk).tangentCoord (N.mem _)) i
  have hr : CdAt (X ×ᵐ N) line 1 r (p.2, e p) :=
    (cdAt_pi.mp (hw.tangentCoord (N.mem _)) i).div (hid.fst.andThen hvL) hi
  have near : ∀ᶠ q in 𝓝 p, r (q.2, e q) • v q.2 = w (q.2, e q) := by
    have hne : ∀ᶠ x in 𝓝 p.2, L (v x) i ≠ 0 := hvL.continuousAt.eventually_ne hi
    filter_upwards [lineup, continuousAt_snd.eventually hne] with q hq hn
    obtain ⟨c, hc⟩ := hq.2.2.2
    change w (q.2, e q) = c • v q.2 at hc
    suffices r (q.2, e q) = c by rw [this, hc]
    change (Tangent.coord N _ (w (q.2, e q))) i / _ = _
    rw [hc, Tangent.coord_smul]
    exact mul_div_cancel_right₀ c hn
  -- Model the positions by the exponential.
  let F (z : ℝ × X) := g.exp U (z.1 • v z.2)
  have hl : g.Lives U (r (p.2, e p) • v p.2) 1 := by
    rw [near.self_of_nhds]
    exact hn.lives_log hap hep
  have hF : CdAt (line ×ᵐ X) N k F (r (p.2, e p), p.2) := by
    have hi := (reg_line.prod reg) (r (p.2, e p), p.2)
    exact (hi.fst.tangentSMul (hi.snd.andThen hv)).andThen (hl.cdAt_exp hg hk hk')
  apply improve_clock hk reg hs hc hd hT clock hr hF
  filter_upwards [lineup, near] with q hq hq'
  exact (congrArg _ hq').trans (hn.exp_log hq.1 hq.2.2.1)

omit [Lor.GeoAPI] in
lemma propagate {P : ℝ → Prop} (neg : ∀ t, t < 0 → P t)
    (step : ∀ t ∈ Ico 0 1, (∀ s, s < t → P s) → ∀ᶠ s in 𝓝 t, 0 ≤ s → P s) :
    ∀ t, t < 1 → P t := by
  intro t ht
  by_contra h
  let S := {s | ¬ P s}
  have hn : S.Nonempty := ⟨t, h⟩
  have hzero (s) (hs : s ∈ S) : 0 ≤ s := le_of_not_gt (fun hs' => hs (neg s hs'))
  have bd : BddBelow S := ⟨0, fun s hs => hzero s hs⟩
  have near := step (sInf S) ⟨le_csInf hn hzero, (csInf_le bd h).trans_lt ht⟩
    (fun s hs => by_contra fun hs' => hs.not_ge (csInf_le bd hs'))
  obtain ⟨s, hs, hs'⟩ := mem_closure_iff_nhds.mp (csInf_mem_closure hn bd) _ near
  exact hs' (hs (hzero s hs'))

/-- Propagate regularity along the rulings by short-segment null rigidity.

Local version: a normal neighborhood for the geometry, a clock, and
a patch where the rulings are causal and achronal in this neighborhood.
We improve C¹ regularity at points `q` near `p` if we already have the
higher regularity along the portion of the ruling before `p`'s time (so
we can continue even a short way beyond). One-sided C¹ suffices. -/
theorem propagate_cd [Lor.NormalAPI] {p : ℝ × X} {e : ℝ × X → N} {T : N → ℝ}
    {U : Set N} {V : Set (ℝ × X)}
    (hk : 1 ≤ k) (hk' : k ≤ ∞) (reg : Reg X k)
    (hg : g.Regular (k + 1) U) (hn : g.Normal U)
    (clock : T ∘ e =ᶠ[𝓝 p] Prod.fst)
    (patch : V ∈ 𝓝 p)
    (curve : ∀ a b x, a ≤ b → (∀ t ∈ Icc a b, (t, x) ∈ V) →
      g.Causal U (e (a, x)) (e (b, x)) ∧ ¬g.Chron U (e (a, x)) (e (b, x))) :
    ∀ᶠ q in 𝓝 p, (∀ t < p.1, CdAt (line ×ᵐ X) N k e (t, q.2)) →
      0 ≤ q.1 → ContinuousAt e q →
      CdWithinAt (line ×ᵐ X) N 1 e (Ici 0 ×ˢ univ) q →
      CdAt N line k T (e q) → CdAt (line ×ᵐ X) N k e q := by
  obtain ⟨I, hpI, A, hpA, hIA⟩ := mem_nhds_prod_iff.mp (inter_mem patch clock)
  obtain ⟨l, r, ⟨hl, hr⟩, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hpI
  -- Two earlier regular positions in this interval.
  obtain ⟨a, hla, ha⟩ := exists_between hl
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have ne {x} (hx : x ∈ A) : e (a, x) ≠ e (b, x) := by
    have h₁ : T (e (a, x)) = a := (hIA ⟨hI ⟨hla, ha.trans hr⟩, hx⟩).2
    have h₂ : T (e (b, x)) = b := (hIA ⟨hI ⟨hla.trans hab, hb.trans hr⟩, hx⟩).2
    exact fun h => hab.ne (h₁.symm.trans ((congrArg _ h).trans h₂))
  have near := prod_mem_nhds (Ioo_mem_nhds hb hr) hpA
  filter_upwards [eventually_eventually_nhds.mpr near, eventually_eventually_nhds.mpr clock]
    with q hq ht ih hpos hc hd hT
  have prior (t) (h : t < p.1) : CdAt X N k (fun x => e (t, x)) q.2 := by
    have hi : CdAt X (line ×ᵐ X) k (fun x => (t, x)) q.2 := cdAt_const.prodMk (reg _)
    exact hi.andThen (ih t h)
  have uniq : UniqueJacWithinAt (line ×ᵐ X) (Ici 0 ×ˢ univ) q :=
    (uniqueJacWithinAt_line_iff.mpr (uniqueDiffOn_Ici 0 _ hpos)).prod
      (uniqueJacWithinAt_of_mem_nhds univ_mem)
  apply local_step hk hk' reg uniq hc hd hT ht hg hn
    (prior a ha) (prior b hb) (ne hq.self_of_nhds.2)
  filter_upwards [hq] with y hy
  obtain ⟨⟨hy, hyr⟩, hx⟩ := hy
  have mem (t) (h : t ∈ Icc a y.1) : (t, y.2) ∈ V :=
    (@hIA (t, y.2) ⟨hI ⟨hla.trans_le h.1, h.2.trans_lt hyr⟩, hx⟩).1
  have hab' := (curve a b y.2 hab.le fun _ h => mem _ ⟨h.1, h.2.trans hy.le⟩).1
  have hby := (curve b y.1 y.2 hy.le fun _ h => mem _ ⟨hab.le.trans h.1, h.2⟩).1
  obtain ⟨c, -, h⟩ := hn.log_collinear hab' hby
    (curve _ _ _ (hab.trans hy).le mem).2 (ne hx)
  exact ⟨hab'.left_mem, hby.left_mem, hby.right_mem, c, Tangent.ext rfl h⟩

end Propagation

/-! ## Gluing -/

namespace Workspace.ShapeA

variable {w : Workspace} {r : ℕ} {gi ge rp : V 4 → Mat 4 4}
  {G : Graph.Horizon} {F : Sky w.N} {s : Strip w.N}
variable (H : w.ShapeA r gi ge rp G F s)
variable {p q : ℝ × sph 2}

/-! ### Joining and image -/

def fromSphere (p : ℝ × sph 2) : ℝ × V 3 := (p.1, p.2.val)

def lower (w : Workspace) (G : Graph.Horizon) :=
  w.ec.symm ∘ G.cyl ∘ fromSphere

def upper (w : Workspace) (s : Strip w.N) (p : ℝ × sph 2) : w.N := s.F (0, p)

local notation "M" => (w.preA G s ∩ w.P)
local notation "C" => w.cylinder G s
local notation "low" => lower w G
local notation "upp" => upper w s

include H

lemma low_mem (hp : p.1 ≤ 0) :
    G.cyl (fromSphere p) ∈ w.ann ∧ low p ∈ w.P :=
  H.e_full (H.basic.cyl_mem hp (sph.rad_incl _)) (H.basic.gap_cyl hp (sph.rad_incl _)).le

lemma low_ec (hp : p.1 ≤ 0) :
    w.ec (low p) = G.cyl (fromSphere p) :=
  H.ebox.right_inv (H.low_mem hp).1

lemma low_E (hp : p.1 ≤ 0) : low p ∈ w.E :=
  H.ebox.mapsTo_symm (H.low_mem hp).1

lemma low_gap (hp : p.1 ≤ 0) : G.gap (w.ec (low p)) = 0 := by
  rw [H.low_ec hp]
  exact H.basic.gap_cyl hp (sph.rad_incl _)

lemma low_t (hp : p.1 ≤ 0) : w.t (low p) = p.1 := by
  rw [t, H.low_ec hp]
  rfl

lemma low_mark (hp : p.1 ≤ 0) : G.mark (w.ec (low p)) = p.2.val := by
  rw [H.low_ec hp]
  exact H.basic.mark_cyl hp (sph.rad_incl _)

lemma low_inv {x : w.N} (hx : x ∈ w.E) (hg : G.gap (w.ec x) = 0)
    (ht : w.t x = p.1) (hm : G.mark (w.ec x) = p.2.val) : low p = x := by
  have hc := H.basic.cyl_mark (H.ann_sub (H.ebox.mapsTo hx)).1 hg
  rw [show w.ec x 0 = _ from ht, hm] at hc
  exact (congrArg _ hc).trans (H.ebox.left_inv hx)

lemma upp_Upper (hp : p.1 ∈ Icc 0 1) : upp p ∈ w.Upper :=
  H.strip.F_mem (H.strip.central hp)

lemma upp_zero (hp : p.1 ∈ Icc 0 1) : s.u (upp p) = 0 :=
  H.strip.u_F (H.strip.central hp)

lemma seam (h0 : p.1 = 0) : low p = upp p := by
  have hp : p.1 ∈ Icc 0 1 := ⟨h0.ge, h0.trans_le zero_le_one⟩
  have hl : upp p ∈ w.E := (H.strip.bottom _ (H.strip.central hp)).mpr h0
  have hu := H.upp_Upper hp
  have ht := (H.upper_iff hl).mp hu
  refine H.low_inv hl ((H.strip.u_zero ⟨hl, hu⟩).mp (H.upp_zero hp)) (ht.trans h0.symm) ?_
  have he : angle (sp (w.ec (upp p))) = p.2.val :=
    H.strip.label _ (H.strip.central hp) h0
  rw [Graph.Horizon.mark, show w.ec (upp p) 0 = 0 from ht, he]
  exact H.basic.label_zero self_mem_Iic (sph.rad_incl _)

omit H in
lemma to_upper (hp : 0 ≤ p.1) : (C).e p = upp p :=
  w.cylinder_e_upper G s hp

lemma to_lower (hp : p.1 ≤ 0) : (C).e p = low p := by
  rcases hp.eq_or_lt with h0 | hn
  · rw [H.seam h0, to_upper h0.ge]
  · exact w.cylinder_e_neg G s hn

lemma phys (hp : p.1 ≤ 1) : (C).e p ∈ w.P ↔ p.1 < 1 := by
  rcases le_total p.1 0 with hn | hn
  · rw [H.to_lower hn]
    exact iff_of_true (H.low_mem hn).2 (hn.trans_lt zero_lt_one)
  rw [to_upper hn]
  exact H.strip.phys _ (H.strip.central ⟨hn, hp⟩)

lemma mem_D (hp : p.1 ≤ 1) : (C).e p ∈ w.D := by
  rcases le_total p.1 0 with hn | hn
  · exact H.PD ((H.phys hp).mpr (hn.trans_lt zero_lt_one))
  rw [to_upper hn]
  exact H.strip.mem_D_F (H.strip.central ⟨hn, hp⟩)

lemma mem_hz (hp : p.1 ≤ 1) : (C).e p ∈ w.hzA G s := by
  rcases le_total p.1 0 with hn | hn
  · rw [H.to_lower hn]
    exact .inl ⟨H.low_E hn, H.low_gap hn⟩
  rw [to_upper hn]
  exact .inr ⟨H.upp_Upper ⟨hn, hp⟩, H.upp_zero ⟨hn, hp⟩⟩

lemma complete : (C).complete = w.hzA G s := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact H.mem_hz hp
  rintro x (⟨hx, hg⟩|⟨hx, hu⟩)
  · have ht := (H.ann_sub (H.ebox.mapsTo hx)).1
    let p : ℝ × sph 2 :=
      (w.t x, ⟨G.mark (w.ec x), rad_eq_one.mp (H.basic.rad_mark ht)⟩)
    exact ⟨p, ht.trans zero_le_one,
      (H.to_lower ht).trans (H.low_inv hx hg rfl rfl)⟩
  · have hu' : |s.u x| < s.ε := by rw [hu, abs_zero]; exact H.strip.pos
    have ht := (H.strip.coord_mem hx hu').2
    refine ⟨(s.T x, s.L x), ht.2, (to_upper ht.1).trans ?_⟩
    change s.F (0, _, _) = _
    rw [← hu]
    exact H.strip.F_coord hx hu'

lemma image : (C).image = w.P ∩ w.hzA G s := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp : p.1 < 1, rfl⟩
    exact ⟨(H.phys hp.le).mpr hp, H.mem_hz hp.le⟩
  rw [← H.complete]
  rintro _ ⟨hx, p, hp, rfl⟩
  exact ⟨p, (H.phys hp).mp hx, rfl⟩

lemma good_cyl : (C).good ⊆ w.P ∩ w.hzA G s := by
  rw [← H.image]
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp.1, rfl⟩

lemma in_E (hp : p.1 ≤ 1) : (C).e p ∈ w.E ↔ p.1 ≤ 0 := by
  rcases le_total p.1 0 with hn | hn
  · rw [H.to_lower hn]
    exact iff_of_true (H.low_E hn) hn
  rw [to_upper hn]
  exact (H.strip.bottom _ (H.strip.central ⟨hn, hp⟩)).trans ⟨Eq.le, fun h => le_antisymm h hn⟩

lemma inj (hp : p.1 ≤ 1) (hq : q.1 ≤ 1) (he : (C).e p = (C).e q) : p = q := by
  have hi : p.1 ≤ 0 ↔ q.1 ≤ 0 := by rw [← H.in_E hp, ← H.in_E hq, he]
  by_cases hn : p.1 ≤ 0
  · have hn' := hi.mp hn
    rw [H.to_lower hn, H.to_lower hn'] at he
    apply Prod.ext
    · rw [← H.low_t hn, ← H.low_t hn', he]
    apply Subtype.ext
    rw [← H.low_mark hn, ← H.low_mark hn', he]
  have hp' := (not_le.mp hn).le
  have hq' := (not_le.mp (hi.not.mp hn)).le
  rw [to_upper hp', to_upper hq'] at he
  exact congrArg Prod.snd (H.strip.injOn
    (H.strip.central ⟨hp', hp⟩) (H.strip.central ⟨hq', hq⟩) he)

lemma ne_label (hp : p.2 ≠ (C).star) : p.2.val ≠ G.star := by
  rw [← w.cylinder_star G s H.basic.rad_star]
  exact fun he => hp (Subtype.ext he)

/-- Smoothness of the metric germ at all the regular-label points. -/
lemma smooth_good [SignAPI] : ∀ x ∈ (C).good, w.Smooth x := by
  rintro _ ⟨p, ⟨hp, hne⟩, rfl⟩
  rcases le_total p.1 0 with hn | hn
  · rw [H.to_lower hn]
    exact H.smooth (H.low_E hn) (H.low_gap hn).le
      (fun _ => (H.low_mark hn).trans_ne (H.ne_label hne))
  have hm := (H.phys hp.le).mpr hp
  rw [to_upper hn] at hm ⊢
  have he : s.L (upp p) = p.2 := H.strip.L_F (H.strip.central ⟨hn, hp.le⟩)
  have hu := H.upp_Upper ⟨hn, hp.le⟩
  exact H.sign.smooth_upper ⟨.inr ⟨hu, H.upp_zero ⟨hn, hp.le⟩⟩, hm⟩ hu
    (by rw [he]; exact H.ne_label hne)

/-! ### Regularity on each side and embedding -/

local notation "L" => line ×ᵐ sph 2

omit H in
lemma finite_le (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast, WithTop.coe_le_coe]
  exact le_top

lemma order : 1 ≤ (r : ℕ∞ω) := by
  exact_mod_cast (le_trans (by decide : 1 ≤ (2:ℕ)) H.hr)

omit H in
lemma regL {k : ℕ∞ω} : Reg (line ×ᵐ sph 2) k := reg_line.prod (sph.reg 2 k)

lemma low_cd_of {k : ℕ∞ω} (hk : k ≤ ∞) (hp : p.1 ≤ 0)
    (hc : ContDiffAt ℝ k G.cyl (fromSphere p)) : CdAt L w.N k low p := by
  have hi := regL (k := k) p
  have hs : CdAt L (line ×ᵐ flat 3) k fromSphere p :=
    hi.fst.prodMk (hi.snd.andThen (sph.cd_incl k).cdAt)
  have hg : CdAt (line ×ᵐ flat 3) (flat 4) k G.cyl (fromSphere p) :=
    (cdAt_iff_contDiffAt (line ×ᵐ flat 3) (flat 4)).mpr hc
  have he := H.ebox.chart.symm_cdAt (H.ebox.target (H.low_mem hp).1)
  exact (hs.andThen hg).andThen (he.of_le hk)

lemma low_cd (hp : p.1 ≤ 0) : CdAt L w.N r low p :=
  H.low_cd_of (finite_le r) hp ((H.basic.cd_cyl hp (sph.rad_incl _)).of_le (le_self_add ..))

omit H in
lemma low_near (hp : p.1 < 0) : (C).e =ᶠ[𝓝 p] low :=
  (continuousAt_fst.eventually (gt_mem_nhds hp)).mono
    fun _ => w.cylinder_e_neg G s

lemma cd_neg (hp : p.1 < 0) : CdAt L w.N r (C).e p :=
  (H.low_cd hp.le).congr_of_eventuallyEq (low_near hp)

lemma smooth_neg (hp : p.1 < 0) (hne : p.2 ≠ (C).star) : CdAt L w.N ∞ (C).e p := by
  have hc := H.graph.cd_cyl H.basic hp.le (sph.rad_incl _) (H.ne_label hne)
  exact (H.low_cd_of le_rfl hp.le hc).congr_of_eventuallyEq (low_near hp)

lemma upp_cd (hp : p.1 ∈ Icc 0 1) : CdAt L w.N 1 upp p := by
  have hc : CdAt L Strip.model 1 (fun q => (0, q)) p := cdAt_const.prodMk (regL p)
  exact hc.andThen (H.strip.cd _ (H.strip.central hp))

abbrev rightSide := (Ici (0 : ℝ) ×ˢ (univ : Set (sph 2)))

lemma cd_right (hp : p.1 ∈ Icc 0 1) : CdWithinAt L w.N 1 (C).e rightSide p :=
  (H.upp_cd hp).cdWithinAt.congr_of_eventuallyEq
    (mem_of_superset self_mem_nhdsWithin fun _ h => to_upper h.1) (to_upper hp.1)

omit H in
lemma right_mem (hp : 0 < p.1) : rightSide ∈ 𝓝 p :=
  prod_mem_nhds (Ici_mem_nhds hp) univ_mem

lemma cont (hp : p.1 ≤ 1) : ContinuousAt (C).e p := by
  rcases lt_trichotomy p.1 0 with hn | he | hp'
  · exact (H.cd_neg hn).continuousAt
  · have hL : ContinuousWithinAt (C).e {p | p.1 ≤ 0} p :=
      (H.low_cd he.le).continuousAt.continuousWithinAt.congr
        (fun _ h => H.to_lower h) (H.to_lower he.le)
    refine (hL.union (H.cd_right ⟨he.ge, hp⟩).continuousWithinAt).continuousAt ?_
    exact Eventually.of_forall fun q => (le_total q.1 0).imp_right fun h => ⟨h, trivial⟩
  · exact ((H.cd_right ⟨hp'.le, hp⟩).cdAt (right_mem hp')).continuousAt

/-- Going indefinitely far down the chamber leaves any compact.
In fact we have a closed embedding in the ambient space. -/
lemma embedding : IsClosedEmbedding (Cylinder.domain.domRestrict (C).e) := by
  have hc : Continuous (Cylinder.domain.domRestrict (C).e) :=
    continuousOn_iff_continuous_domRestrict.mp fun _ hp => (H.cont hp).continuousWithinAt
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap hc
  · exact fun p q he => Subtype.ext (H.inj p.2 q.2 he)
  apply IsProperMap.isClosedMap
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, fun K hK => ?_⟩
  have ht : ContinuousOn w.t w.E := (continuous_apply 0).comp_continuousOn H.ebox.continuousOn
  obtain ⟨a, ha⟩ := (hK.inter_right H.ebox.closed).bddBelow_image (ht.mono inter_subset_right)
  have hd : IsClosed Cylinder.domain := isClosed_le continuous_fst continuous_const
  have hi : IsCompact (Icc (min 0 a) 1 ×ˢ (univ : Set (sph 2))) :=
    isCompact_Icc.prod isCompact_univ
  refine (hd.isClosedEmbedding_subtypeVal.isCompact_preimage hi).of_isClosed_subset
    (hK.isClosed.preimage hc) ?_
  rintro ⟨p, hp⟩ (hy : (C).e p ∈ K)
  refine ⟨⟨?_, hp⟩, trivial⟩
  rcases le_total 0 p.1 with hn | hn
  · exact (min_le_left ..).trans hn
  rw [H.to_lower hn] at hy
  have ha' : a ≤ w.t (low p) := ha (mem_image_of_mem w.t ⟨hy, H.low_E hn⟩)
  exact (min_le_right ..).trans (ha'.trans_eq (H.low_t hn))

lemma closed_complete : IsClosed (C).complete := by
  rw [Cylinder.complete, ← range_domRestrict]
  exact H.embedding.isClosed_range

lemma closure_eq : w.D ∩ closure (C).image = (C).complete := by
  apply Subset.antisymm
  · have hi : (C).image ⊆ (C).complete :=
      image_mono fun p hp => (show p.1 ≤ 1 from le_of_lt hp)
    exact inter_subset_right.trans (closure_minimal hi H.closed_complete)
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨H.mem_D hp, mem_closure_iff_nhds.mpr fun U hU => ?_⟩
  have hm : p ∈ closure (Iio 1 ×ˢ univ) := by
    rw [closure_prod_eq, closure_Iio, closure_univ]
    exact ⟨hp, trivial⟩
  obtain ⟨q, hq, hq'⟩ :=
    mem_closure_iff_nhds.mp hm _ ((H.cont hp).preimage_mem_nhds hU)
  exact ⟨_, hq, q, hq'.1, rfl⟩

lemma clock (hp : p.1 ∈ Ico 0 1) :
    CdAt w.N line ∞ s.T ((C).e p) ∧ s.T ∘ (C).e =ᶠ[𝓝 p] Prod.fst := by
  constructor
  · rw [to_upper hp.1]
    exact H.strip.smooth_T p.1 hp p.2
  have hL : ∀ᶠ q in 𝓝 p, q.1 < 0 → s.T ((C).e q) = q.1 := by
    rcases hp.1.eq_or_lt with he | hn
    · have hw : s.T =ᶠ[𝓝 ((C).e p)] w.t := by
        rw [to_upper hp.1]
        change _ =ᶠ[𝓝 (s.F (0, p.1, p.2))] _
        rw [← he]
        exact H.strip.clock p.2
      filter_upwards [(H.cont hp.2.le).eventually hw] with q hq hn
      exact hq.trans (by rw [H.to_lower hn.le]; exact H.low_t hn.le)
    · exact (continuousAt_fst.eventually (lt_mem_nhds hn)).mono
        fun _ (h : 0 < _) h' => (h.not_ge h'.le).elim
  filter_upwards [hL, continuousAt_fst.eventually (gt_mem_nhds hp.2)] with q hl hq
  change s.T ((C).e q) = q.1
  rcases lt_or_ge q.1 0 with hn | hn
  · exact hl hn
  rw [to_upper hn]
  exact H.strip.T_F (H.strip.central ⟨hn, le_of_lt hq⟩)

/-! ### Causality -/

lemma low_causal (θ : sph 2) {t : ℝ} (ht : t ≤ 0) :
    w.h.causal (low (t, θ)) (vel w.N (fun t => low (t, θ)) t) := by
  rw [← H.same.causal]
  let c (s : ℝ) := G.cyl (s, θ.val)
  have hθ := sph.rad_incl θ
  have hv : HasVelAt (flat 4) c (deriv c t) t :=
    hasVelAt_flat_iff.mpr (H.basic.diff_cyl (by simp) ht hθ).hasDerivAt
  have hy : c t ∈ w.ann := (H.low_mem (p := (t, θ)) ht).1
  have he : IsChart w.N 1 w.ec := H.ebox.chart.of_le (by simp)
  have hz := H.ebox.target hy
  change w.g.causal (w.ec.symm (c t)) (vel w.N (w.ec.symm ∘ c) t)
  rw [(hv.andThen ((he.symm_cdAt hz).hasJacAt le_rfl)).vel]
  apply (Cone.pull_causal _ (he.det_jac_symm_ne hz)).mp
  change ((w.g.inChart w.ec).cone (c t)).causal _
  rw [H.e_match hy]
  exact H.null.causal ht hθ

omit H in
lemma section_cd (θ : sph 2) (t : ℝ) :
    CdAt line L 1 (fun t => (t, θ)) t :=
  (reg_line t).prodMk cdAt_const

section Causality

variable [Lor.PathTheory]

lemma causalOn (θ : sph 2) : w.h.CausalOn (fun t => (C).e (t, θ)) (Iic 1) := by
  apply Lor.CausalOn.join (t := 0)
  · have hl : w.h.CausalOn (fun t => low (t, θ)) (Iic 1 ∩ Iic 0) :=
      Lor.CausalOn.of_vel
        (fun t ht => (section_cd θ t).andThen ((H.low_cd (p := (t, θ)) ht.2).of_le H.order))
        (fun _ ht => H.low_causal θ ht.2)
    exact hl.congr (fun _ ht => H.to_lower ht.2)
  · have hz : |(0 : ℝ)| < s.ε := by rw [abs_zero]; exact H.strip.pos
    have hs : Iic 1 ∩ Ici 0 ⊆ Icc (0 : ℝ) 1 := fun _ ht => ⟨ht.2, ht.1⟩
    exact ((H.strip.causalOn hz θ).mono hs).congr (fun _ ht => to_upper ht.2)

lemma causal {U : Set w.N} (θ : sph 2) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1)
    (hU : ∀ t ∈ Icc a b, (C).e (t, θ) ∈ U) :
    w.h.Causal U ((C).e (a, θ)) ((C).e (b, θ)) :=
  ((H.causalOn θ).mono (fun _ ht => ht.2.trans hb)).causal hab hU

lemma causal_D (θ : sph 2) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    w.h.Causal w.D ((C).e (a, θ)) ((C).e (b, θ)) :=
  H.causal θ hab hb fun _ ht => H.mem_D (ht.2.trans hb)

lemma ancestor : ∀ x ∈ w.P ∩ w.hzA G s, ∀ᶠ t in atBot,
    ∃ z ∈ annulus, G.gap (tx t z) = 0 ∧ w.g.Causal w.P (w.ec.symm (tx t z)) x := by
  rw [← H.image]
  rintro _ ⟨p, hp : p.1 < 1, rfl⟩
  filter_upwards [eventually_le_atBot p.1, eventually_le_atBot (0 : ℝ)] with t ht ht0
  let y := G.cyl (fromSphere (t, p.2))
  have hy : y ∈ w.ann := (H.low_mem (p := (t, p.2)) ht0).1
  refine ⟨sp y, (H.ann_sub hy).2, ?_⟩
  have he : tx t (sp y) = y := tx_sp y
  rw [he, H.same.causal_rel]
  refine ⟨H.basic.gap_cyl ht0 (sph.rad_incl _), ?_⟩
  have hc : w.h.Causal w.P ((C).e (t, p.2)) ((C).e p) :=
    H.causal p.2 ht hp.le fun _ hs =>
      (H.phys (hs.2.trans hp.le)).mpr (hs.2.trans_lt hp)
  rwa [H.to_lower ht0] at hc

end Causality

/-! ### Upgrading regularity -/

section Achronicity

variable [SignAPI]

lemma open_M : IsOpen M := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hp := H.regular.isOpen.mem_nhds hx.2
  have hW : w.W ∈ 𝓝 x := mem_of_superset hp (H.PD.trans H.DW)
  refine inter_mem ?_ hp
  rw [← nhdsWithin_eq_nhds.mpr hW]
  exact H.sign.pre.nhds_W hx.1

lemma past : w.g.PastSet w.P M := by
  rw [H.same.pastSet]
  intro x y hxy hy
  exact ⟨H.sign.pre.pastSet (hxy.mono (H.PD.trans H.DW)) hy.1, hxy.left_mem⟩

lemma frontier_eq : w.P ∩ frontier M = w.P ∩ w.hzA G s := by
  rw [H.open_M.frontier_eq, H.sign.hz_eq]
  ext x
  simp only [mem_inter_iff, Set.mem_sdiff]
  refine and_congr_right fun hx => and_congr ?_ (by simp [hx])
  exact ⟨fun h => closure_mono inter_subset_left h, fun h =>
    H.regular.isOpen.closure_inter ⟨h, hx⟩⟩

lemma sub_frontier : w.P ∩ w.hzA G s ⊆ frontier M := by
  rw [← H.frontier_eq]
  exact inter_subset_right

lemma point (hp : p.1 < 1) : (C).e p ∈ w.P ∩ frontier M :=
  let h := (H.phys hp.le).mpr hp
  ⟨h, H.sub_frontier ⟨h, H.mem_hz hp.le⟩⟩

lemma achronal [Lor.PathTheory] {x y : w.N}
    (hx : x ∈ frontier M) (hy : y ∈ frontier M) : ¬ w.g.Chron w.P x y := by
  intro ht
  have hg := H.regular.toGoodOn
  obtain ⟨_, hz, hz'⟩ := mem_closure_iff_nhds.mp hy.1 _ (ht.eventually_right hg H.regular.isOpen)
  apply hx.2
  rw [H.open_M.interior_eq]
  exact H.past (hz.causal hg) hz'

section Upgrade

variable [Lor.PathTheory] [Lor.NormalAPI] [Lor.GeoAPI]

lemma upgrade {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    (neg : ∀ t < 0, CdAt L w.N k (C).e (t, p.2))
    (reg : ∀ t ∈ Ico 0 1, ∃ U, (C).e (t, p.2) ∈ U ∧ w.g.Regular (k + 1) U)
    (hp : p.1 < 1) : CdAt L w.N k (C).e p := by
  refine propagate neg ?_ p.1 hp
  intro t ht ih
  obtain ⟨_, hu, hg⟩ := reg t ht
  obtain ⟨U, hn, hv, hsub⟩ :=
    H.regular.exists_normal (H.point ht.2).1 (hg.isOpen.mem_nhds hu)
  have hU := hg.mono hn.isOpen (hsub.trans inter_subset_right)
  let V := {q | (C).e q ∈ U ∧ q.1 < 1}
  have patch : V ∈ 𝓝 (t, p.2) :=
    inter_mem ((H.cont ht.2.le).preimage_mem_nhds (hn.isOpen.mem_nhds hv))
      (continuousAt_fst.eventually (gt_mem_nhds ht.2))
  have step := propagate_cd hk hk' (sph.reg _ _) hU hn (H.clock ht).2 patch (by
    intro a b θ hab hm
    have hb := (hm b ⟨hab, le_rfl⟩).2
    rw [H.same.causal_rel]
    exact ⟨H.causal θ hab hb.le (fun _ h => (hm _ h).1), fun h =>
      H.achronal (H.point (hab.trans_lt hb)).2 (H.point hb).2
        (h.mono (hsub.trans inter_subset_left))⟩)
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually step,
    gt_mem_nhds ht.2] with u h (hu : u < 1) hu0
  exact h ih hu0 (H.cont hu.le) (H.cd_right ⟨hu0, hu.le⟩) ((H.clock ⟨hu0, hu⟩).1.of_le hk')

lemma regular_e (hp : p.1 < 1) : CdAt L w.N r (C).e p :=
  H.upgrade H.order (finite_le _) (fun _ ht => H.cd_neg ht)
    (fun _ ht => ⟨_, (H.point ht.2).1, H.regular_high⟩) hp

lemma smooth_e (hp : p.1 < 1) (hne : p.2 ≠ (C).star) : CdAt L w.N ∞ (C).e p := by
  refine H.upgrade (by simp) le_rfl (fun _ ht => H.smooth_neg ht hne) ?_ hp
  intro t ht
  have hg : w.Smooth ((C).e (t, p.2)) := H.smooth_good _ ⟨(t, p.2), ⟨ht.2, hne⟩, rfl⟩
  simpa [Smooth] using hg

lemma cd_e (hp : p.1 ≤ 1) : CdAt L w.N 1 (C).e p := by
  rcases hp.lt_or_eq with hn | he
  · exact (H.regular_e hn).of_le H.order
  have ht := zero_lt_one.trans_eq he.symm
  exact (H.cd_right ⟨ht.le, hp⟩).cdAt (right_mem ht)

/-! #### Last propagation step through a wall -/

structure EndPatch {w : Workspace} (G : Graph.Horizon) (s : Strip w.N)
    (U : Set w.N) (q : ℝ × sph 2) : Prop where
  pos : 0 < q.1
  mem : upper w s q ∈ U
  causal : w.h.causal (upper w s q) (s.vel (0, q))
  cont : ContinuousAt s.F (0, q)
  left : s.coord ∘ s.F =ᶠ[𝓝 (0, q)] id
  cd : CdAt L w.N 1 (w.cylinder G s).e q

/-- Use the compactified metric (rather than the physical one).
The optical function, a weak time test through the cut, gives us
achronality, and the clock still works. -/
lemma through_step {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    (ht : w.Through r F.Ω s) (θ : sph 2)
    (hr : ∃ U, s.F (0, 1, θ) ∈ U ∧ w.h.Regular (k + 1) U) :
    ∀ᶠ q in 𝓝 (1, θ), (∀ t < 1, CdAt L w.N k (C).e (t, q.2)) →
      CdAt w.N line k s.T (upp q) → CdAt L w.N k (C).e q := by
  obtain ⟨_, hx, hg⟩ := hr
  have h2 : 2 ≤ k + 1 := by simpa only [one_add_one_eq_two] using add_le_add_left hk (1 : ℕ∞ω)
  obtain ⟨U, hn, hu, hsub⟩ := (hg.of_le h2).exists_normal hx (ht.test θ)
  have hU := hg.mono hn.isOpen (hsub.trans inter_subset_left)
  have htest : ∀ x ∈ U, w.h.WTimeAt s.u x := fun _ hx => (hsub hx).2
  let V := {q | EndPatch G s U q}
  have patch : V ∈ 𝓝 (1, θ) := by
    have hθ : (0, 1, θ) ∈ s.dom := H.strip.central ⟨zero_le_one, le_rfl⟩
    have hq : Tendsto (fun q => (0, q)) (𝓝 (1, θ)) (𝓝 ((0 : ℝ), (1 : ℝ), θ)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hc := H.strip.cd _ hθ
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds zero_lt_one),
      (hc.continuousAt.tendsto.comp hq).eventually (hn.isOpen.mem_nhds hu),
      hq.eventually (ht.causal θ),
      hq.eventually (hc.eventually (Mfd.reg_one _) (Mfd.reg_one _) (by simp)),
      hq.eventually (eventually_eventually_nhds.mpr (H.strip.left _ hθ)),
      (H.cd_e (p := (1, θ)) le_rfl).eventually regL (Mfd.reg_one _) (by simp)]
      with q hp hm h₁ h₂ h₃ h₄
    exact ⟨hp, hm, h₁, h₂.continuousAt, h₃, h₄⟩
  have clock : s.T ∘ (C).e =ᶠ[𝓝 (1, θ)] Prod.fst := by
    filter_upwards [patch] with q hq
    change s.T ((C).e q) = _
    rw [to_upper hq.pos.le]
    exact congrArg (·.2.1) hq.left.self_of_nhds
  have step := propagate_cd hk hk' (sph.reg _ _) hU hn clock patch (by
    intro a b x hab hv
    constructor
    · apply Lor.CausalOn.causal _ hab
      · intro t ht'
        change (C).e (t, x) ∈ U
        rw [to_upper (hv t ht').pos.le]
        exact (hv t ht').mem
      refine Lor.CausalOn.of_vel
        (fun t hy => (section_cd x t).andThen (hv t hy).cd) ?_
      intro t hy
      have ht' : 0 < t := (hv t hy).pos
      have he : (fun r => (C).e (r, x)) =ᶠ[𝓝 t] fun r => upp (r, x) := by
        filter_upwards [Ici_mem_nhds ht'] with r hr
        exact to_upper hr
      rw [vel_congr he, to_upper (hv t hy).pos.le]
      exact (hv t hy).causal
    -- Otherwise we could perturb the start to larger optical label.
    · have ha := hv a ⟨le_rfl, hab⟩
      have hb := hv b ⟨hab, le_rfl⟩
      rw [to_upper ha.pos.le, to_upper hb.pos.le]
      intro h
      have left := ha.cont.eventually (h.eventually_left hU.toGoodOn hn.isOpen)
      have hz : s.u (upp (b, x)) = 0 := congrArg Prod.fst hb.left.self_of_nhds
      have pos : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
      obtain ⟨u, hu, hux, he⟩ := (pos.and
        (((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
          (left.and ha.left)).filter_mono nhdsWithin_le_nhds)).exists
      have hy := (hux.causal hU.toGoodOn).test_le htest
      have he' : s.u (s.F (u, a, x)) = u := congrArg Prod.fst he
      exact hu.not_ge ((he'.symm.trans_le hy).trans_eq hz))
  filter_upwards [step, patch] with q hq hm ih hT
  have hc := hm.cd
  exact hq ih hm.pos.le hc.continuousAt hc.cdWithinAt (by rw [to_upper hm.pos.le]; exact hT)

end Upgrade

end Achronicity

/-! ### Tangent maps -/

def tangent (p : ℝ × sph 2) : V 3 :=
  vel L (fun t => (t, p.2)) p.1

omit H in
lemma tangent_ne (p : ℝ × sph 2) : tangent p ≠ 0 := by
  have hs := (section_cd p.2 p.1).hasVelAt le_rfl
  have hv := hs.andThen ((cdAt_fst (reg_line (k := 1) _)).hasJacAt le_rfl)
  have hv' : HasVelAt line id 1 p.1 := hasVelAt_line_iff.mpr (hasDerivAt_id _)
  have he : jac L line Prod.fst p *ᵥ tangent p = 1 := hv.unique hv'
  intro h
  rw [h, Matrix.mulVec_zero] at he
  exact zero_ne_one he

omit H in
lemma injective {f : ℝ × sph 2 → w.N} {g : w.N → ℝ × sph 2}
    (hf : CdAt L w.N 1 f p) (hg : CdAt w.N L 1 g (f p))
    (he : g ∘ f =ᶠ[𝓝 p] id) :
    Function.Injective (jac L w.N f p).mulVec := by
  have hj := hf.jac_andThen hg
  rw [jac_congr he, jac_id] at hj
  intro v v' hv
  have hv' := congrArg (jac w.N L g (f p)).mulVec hv
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hj, Matrix.one_mulVec,
    Matrix.one_mulVec] at hv'

lemma immersion_neg (hp : p.1 < 0) : Function.Injective (jac L w.N (C).e p).mulVec := by
  let g (x : w.N) : ℝ × sph 2 := (w.t x, sph.toSph (G.mark (w.ec x)))
  apply injective (g := g) ((H.cd_neg hp).of_le H.order)
  · rw [H.to_lower hp.le]
    have he := H.ebox.source (H.low_E hp.le)
    have hc : CdAt w.N (flat 4) 1 w.ec (low p) := (H.ebox.chart.cdAt he).of_le (by simp)
    have ht := (H.ann_sub (H.ebox.mapsTo (H.low_E hp.le))).1
    have hn := H.basic.reg.sp_ne ht (H.low_gap hp.le)
    have hm : CdAt (flat 4) (flat 3) 1 G.mark (w.ec (low p)) :=
      cdAt_flat_iff.mpr ((H.basic.cd_mark ht hn).of_le (H.order.trans (le_self_add ..)))
    have hne : G.mark (w.ec (low p)) ≠ 0 := by
      rw [H.low_mark hp.le]
      exact sph.incl_ne_zero _
    exact (cdAt_pi.mp hc 0).prodMk ((hc.andThen hm).andThen (sph.cdAt_toSph hne))
  filter_upwards [continuousAt_fst.eventually (Iic_mem_nhds hp)] with q hq
  change g ((C).e q) = q
  rw [H.to_lower hq]
  exact Prod.ext (H.low_t hq) ((congrArg _ (H.low_mark hq)).trans (sph.toSph_incl _))

lemma upp_left (hp : p.1 ∈ Icc 0 1) :
    ∀ᶠ q in 𝓝 p, s.coord (upp q) = (0, q) :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (H.strip.left _ (H.strip.central hp))

lemma upp_injective (hp : p.1 ∈ Icc 0 1) :
    Function.Injective (jac L w.N upp p).mulVec := by
  have hc : CdAt w.N Strip.model 1 s.coord (upp p) :=
    H.strip.cd_coord _ (H.strip.central hp)
  exact injective (H.upp_cd hp) hc.snd ((H.upp_left hp).mono fun _ h => congrArg Prod.snd h)

lemma upp_orthogonal (hp : p.1 ∈ Icc 0 1) (v : V 3) :
    bil (w.h.mat (upp p)) (s.vel (0, p)) (jac L w.N upp p *ᵥ v) = 0 := by
  have he : s.u ∘ upp =ᶠ[𝓝 p] fun _ => 0 :=
    (H.upp_left hp).mono fun _ h => congrArg Prod.fst h
  have hj := (H.upp_cd hp).jac_andThen (H.strip.cd_u (H.strip.central hp))
  obtain ⟨c, hc, ho⟩ := H.strip.optical _ (H.strip.central hp)
  have hz := (ho (jac L w.N upp p *ᵥ v)).symm
  change -c * _ = (jac w.N line s.u (upp p) *ᵥ _) 0 at hz
  rw [jac_congr he, hasJacAt_const.jac] at hj
  rw [Matrix.mulVec_mulVec, ← hj, Matrix.zero_mulVec] at hz
  exact (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr hc.ne')

variable [SignAPI]
variable [Lor.PathTheory] [Lor.NormalAPI] [Lor.GeoAPI]

/-- Longitudinal velocity as an image under the tangent map. -/
lemma vel_eq (hp : p.1 ≤ 1) :
    (C).vel p.1 p.2 = jac L w.N (C).e p *ᵥ tangent p :=
  (section_cd p.2 p.1).vel_andThen (H.cd_e hp)

/-- Tangent map agrees with the one from the right, even at the seam. -/
lemma jac_upper (hp : p.1 ∈ Icc 0 1) : jac L w.N (C).e p = jac L w.N upp p := by
  have hs : UniqueJacWithinAt L rightSide p :=
    (uniqueJacWithinAt_line_iff.mpr (uniqueDiffOn_Ici 0 p.1 hp.1)).prod
      (uniqueJacWithinAt_of_mem_nhds univ_mem)
  apply ((H.cd_e hp.2).hasJacAt le_rfl).hasJacWithinAt.unique hs
  exact ((H.upp_cd hp).hasJacAt le_rfl).hasJacWithinAt.congr_of_eventuallyEq
    (mem_of_superset self_mem_nhdsWithin fun _ h => to_upper h.1) (to_upper hp.1)

lemma vel_upper (hp : p.1 ∈ Icc 0 1) : (C).vel p.1 p.2 = s.vel (0, p) := by
  rw [H.vel_eq hp.2, H.jac_upper hp]
  exact ((section_cd p.2 p.1).vel_andThen (H.upp_cd hp)).symm

lemma immersion (hp : p.1 ≤ 1) :
    Function.Injective (jac L w.N (C).e p).mulVec := by
  rcases lt_or_ge p.1 0 with hn | hn
  · exact H.immersion_neg hn
  rw [H.jac_upper ⟨hn, hp⟩]
  exact H.upp_injective ⟨hn, hp⟩

lemma tangent_causal (hp : p.1 ≤ 1) : w.h.causal ((C).e p) ((C).vel p.1 p.2) := by
  rcases lt_or_ge p.1 0 with hn | hn
  · have he : (fun t => (C).e (t, p.2)) =ᶠ[𝓝 p.1] fun t => low (t, p.2) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (low_near hn)
    rw [Cylinder.vel, vel_congr he, H.to_lower hn.le]
    exact H.low_causal _ hn.le
  rw [H.vel_upper ⟨hn, hp⟩, to_upper hn]
  exact H.strip.causal _ (H.strip.central ⟨hn, hp⟩)

lemma causal_g (hp : p.1 ≤ 1) :
    w.g.causal ((C).e p) (jac L w.N (C).e p *ᵥ tangent p) := by
  rw [H.same.causal, ← H.vel_eq hp]
  exact H.tangent_causal hp

lemma ending {cut : Set w.N} (hc : range (fun θ => s.F (0, 1, θ)) = cut) :
    (C).NullEnd F.Ω w.D cut where
  end_eq := by
    have he : (fun θ => (C).e (1, θ)) = (fun θ => s.F (0, 1, θ)) :=
      funext (fun _ => to_upper zero_le_one)
    rw [he, hc]
  closure_eq := H.closure_eq
  transverse θ := by
    have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    have hv : (C).vel 1 θ = s.vel (0, 1, θ) := H.vel_upper (p := (1, θ)) ht
    rw [hv, to_upper (p := (1, θ)) ht.1]
    exact H.strip.transverse _ (H.strip.central ht) rfl

/-- The discarded part of the frontier within the cylinder is at most a
curve and thus null in dimension 3. -/
lemma almost : w.N.Null 3 ((w.P ∩ w.hzA G s) \ (C).good) := by
  let f (t : ℝ) := (C).e (t, (C).star)
  have hf : CdOn line w.N 1 f (Iic 1) :=
    fun t ht => ((section_cd (C).star t).andThen (H.cd_e ht)).cdWithinAt
  have hn : line.Null 3 (Iic 1) := Mfd.Null.of_lt (by decide)
  rw [← H.image]
  apply (hn.image hf (by simp)).mono
  rintro _ ⟨⟨⟨t, θ⟩, ht : t < 1, rfl⟩, h⟩
  have : θ = (C).star := by_contra fun hne => h ⟨(t, θ), ⟨ht, hne⟩, rfl⟩
  subst θ
  exact ⟨t, ht.le, rfl⟩

variable [Crease.PanelAPI]

theorem isNull : (C).IsNull w.h r where
  embedding := H.embedding.isEmbedding
  cd _ hp := H.cd_e hp
  regular _ hp := H.regular_e hp
  smooth _ hp := H.smooth_e hp
  immersion _ hp := H.immersion hp
  causal _ hp := H.tangent_causal hp
  orthogonal p hp v := by
    rcases lt_or_ge p.1 0 with hn | hn
    · have hp' := hn.trans zero_lt_one
      have hm : ∀ᶠ q in 𝓝 p, (C).e q ∈ w.P ∩ frontier M :=
        (continuousAt_fst.eventually (gt_mem_nhds hp')).mono fun _ => H.point
      have hv := Crease.PanelAPI.orthogonal H.regular H.open_M H.past (H.cd_e hp) hm
        (H.causal_g hp) v
      rw [H.conformal _ (H.point hp').1, smul_bil, H.vel_eq hp, hv, mul_zero]
    · rw [H.jac_upper ⟨hn, hp⟩, H.vel_upper ⟨hn, hp⟩, to_upper hn]
      exact H.upp_orthogonal ⟨hn, hp⟩ v

theorem panels : w.g.Panels M (C).good := by
  let Q := {x ∈ w.P | w.Smooth x}
  have sub : Q ⊆ w.P := fun _ hx => hx.1
  have op : IsOpen Q := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨U, hu, hg⟩ := hx.2
    filter_upwards [H.regular.isOpen.mem_nhds hx.1, hg.isOpen.mem_nhds hu] with y hy hy'
    exact ⟨hy, U, hy', hg⟩
  have reg : w.g.Regular ∞ Q := by
    refine ⟨H.regular.toGoodOn.mono sub, op, H.regular.reg₂, ?_, ?_⟩
    · intro x hx
      obtain ⟨_, hu, hg⟩ := hx.2
      exact ((hg.reg x hu).cdAt (hg.isOpen.mem_nhds hu)).cdWithinAt
    · intro x hx
      obtain ⟨_, hu, hg⟩ := hx.2
      exact hg.smooth x hu
  have past : w.g.PastSet Q M := fun _ _ hxy => H.past (hxy.mono sub)
  apply Crease.PanelAPI.panels_of_patches reg H.open_M past
  · intro x hx
    exact ⟨⟨(H.good_cyl hx).1, H.smooth_good x hx⟩, H.sub_frontier (H.good_cyl hx)⟩
  · rintro _ ⟨p, ⟨hp, hne⟩, rfl⟩
    refine ⟨L, (C).e, p, H.smooth_e hp hne, rfl, ?_, H.immersion hp.le,
      _, tangent_ne p, H.causal_g hp.le⟩
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hp),
      continuousAt_snd.eventually (eventually_ne_nhds hne)] with q hq hq'
    exact ⟨q, ⟨hq, hq'⟩, rfl⟩

theorem shapeFacts : w.ShapeCylinderFacts r G F s where
  null := H.isNull
  end_strip := H.ending rfl
  complete := H.complete
  image := H.image
  good := H.good_cyl
  frontier_eq := H.frontier_eq
  smooth := H.smooth_good
  panels := H.panels
  almost := H.almost
  ancestor := H.ancestor
  end_regular ht θ hr :=
    (H.through_step H.order (finite_le _) ht θ hr).self_of_nhds
      (fun _ hx => H.regular_e hx) (ht.regular_T θ)
  end_smooth ht θ hθ hr hΩ := by
    have step := H.through_step (by simp) le_rfl ht θ (by simpa using hr)
    have hc := (H.upp_cd (p := (1, θ)) ⟨zero_le_one, le_rfl⟩).continuousAt
    filter_upwards [step, hc.eventually (ht.smooth_T θ hΩ),
      continuousAt_snd.eventually_ne hθ] with q hq hT hne
    exact hq (fun _ hx => H.smooth_e hx hne) hT

end Workspace.ShapeA

/-! ## Completing the cylinder at null infinity -/

namespace Workspace.SolvedA

variable {w : Workspace} {r : ℕ} {d : Data} {gi ge rp : V 4 → Mat 4 4}
  {G : Graph.Horizon} {F : Sky w.N} {s : Strip w.N}
variable (H : w.SolvedA r d gi ge rp G F s)
include H

lemma ideal : w.D \ w.P ⊆ w.Upper := by
  rintro x ⟨hd, hp⟩
  rcases H.cover (H.DW hd) with h|h|h|h
  · exact (hp (H.past_subset h)).elim
  · exact (hp (H.i_subset h)).elim
  · exact (hp (H.e_phys ⟨h, hd⟩)).elim
  exact h

lemma cut_eq :
    range (fun θ => s.F (0, 1, θ)) = range (fun θ => F.e (0, θ)) := by
  have hz : |(0 : ℝ)| < s.ε := by rw [abs_zero]; exact H.strip.pos
  apply Subset.antisymm
  · rintro _ ⟨θ, rfl⟩
    exact H.strip.F_end H.sky.toFrame hz θ
  rintro _ ⟨θ, rfl⟩
  exact ⟨_, H.strip.F_scri H.sky.toFrame H.ideal (q := (0, θ)) hz⟩

variable [SignAPI] [Lor.PathTheory]

lemma closed_sky
    (cut : range (fun θ => (w.cylinder G s).e (1, θ)) = range (fun θ => F.e (0, θ))) :
    F.Closed w.g w.h (w.preA G s ∩ w.P) (w.preA G s) w.P w.D where
  ok := H.sky
  reg := H.regular
  eq := rfl
  sub := H.sign.pre.subset
  nhds _ hx := eventually_nhdsWithin_iff.mp (H.sign.pre.nhds_D H.toGood hx)
  past := H.sign.pre.pastSet_D H.toGood
  pos := H.strip.pos.trans H.strip.top
  face u hu θ := by
    have h := H.ideal (H.sky.e_mem (show (u, θ) ∈ F.dom from hu))
    rw [H.sign.pre_upper h, H.strip.label_scri _ hu]
    simp [H.strip.pos, H.strip.pos.not_gt]
  reach θ := by
    obtain ⟨φ, he⟩ := cut.symm.subset (mem_range_self θ)
    rw [← he]
    refine ⟨_, ?_, H.shape.causal_D φ zero_le_one le_rfl⟩
    have hx := H.shape.point (p := (0, φ)) zero_lt_one
    rw [H.shape.open_M.frontier_eq] at hx
    exact ⟨hx.1, hx.2.2⟩
  escape x hx := by
    rw [H.shape.frontier_eq, ← H.shape.image] at hx
    obtain ⟨p, hp : p.1 < 1, rfl⟩ := hx
    obtain ⟨θ, he⟩ := cut.subset (mem_range_self p.2)
    change F.e (0, θ) = _ at he
    exact ⟨θ, he.symm ▸ H.shape.causal_D p.2 hp.le le_rfl⟩

theorem cylFacts [Lor.NormalAPI] [Lor.GeoAPI] [Crease.PanelAPI] :
    w.CylinderFacts r G F s :=
  let ending := H.shape.ending H.cut_eq
  ⟨H.shape.shapeFacts, ending, H.closed_sky ending.end_eq⟩

end Workspace.SolvedA

public theorem makeCylinderAPI [SignAPI] [Lor.PathTheory] [Lor.NormalAPI]
    [Lor.GeoAPI] [Crease.PanelAPI] : CylinderAPI where
  cyl H := H.cylFacts
  cyl_shape H := H.shapeFacts

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.World.makeCylinderAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
