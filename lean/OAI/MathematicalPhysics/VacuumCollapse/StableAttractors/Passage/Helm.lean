module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPassageFrost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Escape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonPersistence
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonHorizontal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Fast steering

Along the inner leg of rays. At early times, more precisely at phases with
full spatial projection of the fast-contact Lagrangian (`Helm`), one may
lift *any* spatial velocity into the fast distribution, preserving frequency
(`hoist`).

This drives our steering arcs (`RudderArc`, file `Escape`): we lift velocities
perpendicular to the momentum so as to stay in contact. (We also use an
auxiliary pitched variant, not in contact.) Here we establish:

* Local calculus: the lift as solution of a nonsingular linear system.
* Stability under ray comparisons with correction (`Sight`).
* That sufficiently early times really do have this full projection
  (`LongView.remote`).
* Consequences for rudder arcs (unit momentum throughout; solves a
  specific regular ODE).

Stability deserves an explanation. We have to transport **into** spacetimes
where the physical derivatives can be out of control, but their effect on
certain ray variations is controlled through a correction of the momentum
variable. `turn` is what you *see* of a phase variation, once corrected
(thus at unit momenta). Any fast variation whose corrected image converges,
converges in this sense to a fast variation, by `fast_limit` (Sixth).
For this we need good comparisons back along the entire ray history (`Safe`),
compared on standard intervals. Furthermore, near a reference phase where
one can hoist, the corrected image must converge as soon as its spatial part
does: rescale the image to be bounded and use that the spatial part fixes
the entire limit by uniqueness of lifts (`turn_limit`). In particular
a purely vertical fast variation must have vanishing image (or we could
rescale this to have norm 1). So is radial, and we get full projection
in the actual spacetime too (`Sight.helm`). Thus we can hoist in the
actual spacetime, knowing we'll have convergence through the correction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set

open scoped Price
open Cyl
open Ray Filter Topology

/-- Differential of frequency. -/
lemma freq_der {z : Phase 3} (hn : z.2 ≠ 0) (v : Phase 3) :
    fderiv ℝ freq z v = (freq z)⁻¹ * (z.2 ⬝ᵥ v.2) := by
  change fderiv ℝ (len ∘ Prod.snd) z v = _
  rw [fderiv_comp z (differentiableAt_len hn) differentiableAt_snd,
    ContinuousLinearMap.comp_apply, fderiv_len_ang hn, ang, smul_dotProduct, fderiv_snd]
  rfl

/-- An inner phase with full spatial projection. -/
structure Helm (g : GField) (h : Horizon) (a : ℝ) (z : Phase 3) : Prop where
  attr : IsAttractor 0 .inner g h
  ball : z.1 ∈ ball 1
  ne : z.2 ≠ 0
  proj : Projects 2 (fastPlane .inner g h a z)

/-- Linear system for the lift, via derivative of spatial projection,
label and frequency. -/
def pilot (g : GField) (h : Horizon) (a : ℝ) (z : Phase 3) : Phase 3 :=
  (z.1, freq z • label .inner g h a z)

/-- Lift velocity x without a change of frequency. -/
def hoist (g : GField) (h : Horizon) (a : ℝ) (z : Phase 3) (x : X 3) : Phase 3 :=
  (fderiv ℝ (pilot g h a) z).inverse (x, 0)

/-- The ODE for a rudder arc: lift prescribed velocity. -/
def drive (g : GField) (h : Horizon) (a : ℝ) (x : X 3) (pitch : ℝ) (z : Phase 3) :=
  hoist g h a z (rudder x pitch z)

lemma rudder_dir (z : Phase 3) (x : X 3) (pitch : ℝ) :
    rudder x pitch (dir z) = rudder x pitch z := by
  unfold rudder
  rw [show (dir z).2 = ang z.2 from rfl, ang_ang]

lemma rudder_dot {z : Phase 3} (hn : z.2 ≠ 0) (x : X 3) (pitch : ℝ) :
    ang z.2 ⬝ᵥ rudder x pitch z = -pitch := by
  rw [rudder, dotProduct_sub, dotProduct_smul, dot_of_mem_shell (ang_mem hn), smul_eq_mul,
    mul_one, sub_add_cancel_left]

lemma rudder_fixed {z : Phase 3} {x : X 3} (hx : z.2 ⬝ᵥ x = 0) : rudder x 0 z = x := by
  rw [rudder, ang, smul_dotProduct, hx, smul_zero, add_zero, zero_smul, sub_zero]

namespace Helm
open scoped Est
variable {g : GField} {h : Horizon} {a : ℝ} {z v : Phase 3}
  (p : Helm g h a z)
include p

lemma freqPos : 0 < freq z := freq_pos.mpr p.ne

lemma lag : IsLag z (fastPlane .inner g h a z) :=
  p.attr.isLag_fast a p.ball p.ne

lemma nonfocal : Nonfocal z (fastPlane .inner g h a z) :=
  (p.lag.nonfocal_iff p.ne).mpr p.proj

lemma zero (hv : v ∈ fast .inner g h a z) (hx : v.1 = 0) (ht : z.2 ⬝ᵥ v.2 = 0) :
    v = 0 := by
  have hc : taut z v = 0 := by rw [taut, hx, dotProduct_zero]
  obtain ⟨r, he⟩ := p.nonfocal v ⟨hv, hc⟩ hx
  rw [he, dotProduct_smul, smul_eq_mul] at ht
  have hne : z.2 ⬝ᵥ z.2 ≠ 0 := by
    rw [← len_sq_dot]; exact pow_ne_zero _ p.freqPos.ne'
  rw [(mul_eq_zero.mp ht).resolve_right hne, zero_smul] at he
  exact Prod.ext hx he

lemma pilot_spec {x : X 3}
    (he : fderiv ℝ (pilot g h a) z v = (x, 0)) :
    v.1 = x ∧ v ∈ fast .inner g h a z ∧ z.2 ⬝ᵥ v.2 = 0 := by
  let l := label .inner g h a
  have df := ((freq_reg p.ne).differentiableAt (by decide)).hasFDerivAt
  have dl := ((p.attr.label_fixed_reg a p.ball p.ne).differentiableAt (by decide)).hasFDerivAt
  have fp := (hasFDerivAt_fst.prodMk (df.smul dl)).fderiv
  replace he := (DFunLike.congr_fun fp v).symm.trans he
  refine ⟨congr_arg Prod.fst he, ?_⟩
  have hy : freq z • fderiv ℝ l z v + fderiv ℝ freq z v • l z = 0 :=
    congr_arg Prod.snd he
  have ht : l z ⬝ᵥ fderiv ℝ l z v = 0 := p.attr.label_tangent a p.ball p.ne v
  have hu : l z ⬝ᵥ l z = 1 := dot_of_mem_shell (p.attr.label_mem a p.ball p.ne)
  have hk := congr_arg (l z ⬝ᵥ ·) hy
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, ht, hu, smul_zero,
    smul_eq_mul, mul_one, zero_add, dotProduct_zero] at hk
  rw [hk, zero_smul, add_zero] at hy
  rw [freq_der p.ne] at hk
  exact ⟨(smul_eq_zero.mp hy).resolve_left p.freqPos.ne',
    (mul_eq_zero.mp hk).resolve_left (inv_ne_zero p.freqPos.ne')⟩

lemma invertible : (fderiv ℝ (pilot g h a) z).IsInvertible := by
  let F := fderiv ℝ (pilot g h a) z
  have hk : F.toLinearMap.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    obtain ⟨hx, hv, ht⟩ := p.pilot_spec (x := 0) hw
    exact p.zero hv hx ht
  exact ⟨.ofBijective F hk (LinearMap.ker_eq_bot_iff_range_eq_top.mp hk), rfl⟩

lemma hoist_spec (x : X 3) :
    (hoist g h a z x).1 = x ∧ hoist g h a z x ∈ fast .inner g h a z ∧
      z.2 ⬝ᵥ (hoist g h a z x).2 = 0 :=
  p.pilot_spec (p.invertible.self_apply_inverse _)

lemma hoist_reg (x : X 3) :
    CAt 1 (fun q => hoist g h a q.1 q.2) (z, x) := by
  have hl := p.attr.label_fixed_reg a p.ball p.ne
  have hf := freq_reg p.ne
  have hP : CAt 2 (pilot g h a) z := by unfold pilot; est
  have hi : CAt 1 ContinuousLinearMap.inverse (fderiv ℝ (pilot g h a) z) := by
    obtain ⟨e, he⟩ := p.invertible
    rw [← he]
    exact contDiffAt_map_inverse e
  unfold hoist
  est

lemma unique {w : Phase 3}
    (hv : v ∈ fast .inner g h a z) (hw : w ∈ fast .inner g h a z)
    (hx : v.1 = w.1) (ht : z.2 ⬝ᵥ v.2 = 0) (ht' : z.2 ⬝ᵥ w.2 = 0) : v = w := by
  refine sub_eq_zero.mp (p.zero (Submodule.sub_mem _ hv hw) (sub_eq_zero.mpr hx) ?_)
  rw [Prod.snd_sub, dotProduct_sub, ht, ht', sub_self]

lemma drive_reg (x : X 3) (pitch : ℝ) : CAt 1 (drive g h a x pitch) z := by
  have hn : CAt 1 ang z.2 := contDiffAt_ang p.ne
  have hc : CAt 1 (fun y => (y, rudder x pitch y)) z := by unfold rudder; est
  exact (p.hoist_reg _).comp z hc

end Helm

/-- Normalize a fast-contact vector. -/
lemma fastPlane_dir {g : GField} {h : Horizon} {a : ℝ} {z v : Phase 3}
    (ha : IsAttractor 0 .inner g h) (hx : z.1 ∈ ball 1) (hn : z.2 ≠ 0)
    (hv : v ∈ fastPlane .inner g h a z) :
    fderiv ℝ dir z v ∈ fastPlane .inner g h a (dir z) := by
  refine ⟨(ha.fast_dir a hx hn v).mpr hv.1, ?_⟩
  change ang z.2 ⬝ᵥ (fderiv ℝ dir z v).1 = 0
  rw [fderiv_dir_fst hn v, ang, smul_dotProduct, show z.2 ⬝ᵥ v.1 = 0 from hv.2, smul_zero]

lemma projects_of_image {k : ℕ} {L L' : Plane} (hp : Projects k L)
    (h : ∀ v ∈ L, ∃ w ∈ L', w.1 = v.1) : Projects k L' := by
  obtain ⟨v, hv, hi⟩ := hp
  choose w hw he using fun i => h _ (hv i)
  exact ⟨w, hw, (funext he).symm ▸ hi⟩

lemma Helm.to_dir {g : GField} {h : Horizon} {a : ℝ} {z : Phase 3}
    (p : Helm g h a z) : Helm g h a (dir z) :=
  ⟨p.attr, p.ball, dir_ne p.ne, projects_of_image p.proj fun v hv =>
    ⟨_, fastPlane_dir p.attr p.ball p.ne hv, fderiv_dir_fst p.ne v⟩⟩

lemma Helm.d_fast {g : GField} {h : Horizon} {u : ℝ} {z v : Phase 3} (p : Helm g h u z)
    (hv : v ∈ fast .inner g h u z) :
    fderiv ℝ dir z v = hoist g h u (dir z) v.1 := by
  obtain ⟨hx, m, e⟩ := p.to_dir.hoist_spec v.1
  exact p.to_dir.unique ((p.attr.fast_dir u p.ball p.ne v).mpr hv) m
    ((fderiv_dir_fst p.ne v).trans hx.symm) (fderiv_dir_tangent p.ne v) e

/-! ## With correction -/

/-- Variation of direction *as seen through the correction*. -/
def turn (c : Corr) (u : ℝ) (z v : Phase 3) :=
  fderiv ℝ (Corr.act c) (u, z) (0, v)

lemma turn_smul (c : Corr) (u : ℝ) (z : Phase 3) (r : ℝ) (v : Phase 3) :
    turn c u z (r • v) = r • turn c u z v := by
  have e : r • ((0 : ℝ), v) = (0, r • v) := Prod.ext (smul_zero _) rfl
  rw [turn, turn, ← map_smul, e]

/-- Standing assumptions for remote control of fast space. -/
structure LongView (g : ℋ GField) (h : ℋ Horizon) (c : ℋ Corr) : Prop where
  attr : Ev (IsAttractor 0 .inner g h)
  freezes : Freezes 0 .inner g c
  repeats : Ev (∃ L > (0 : ℝ), Corr.Periodic c L)

/-- A nonfocal phase in the reference, with its past in the comparison region. -/
structure Safe (D : Set (ℝ × Phase 3)) (g : GField) (h : Horizon)
    (u : ℝ) (z : Phase 3) : Prop extends Helm g h u z where
  history (t : ℝ) : t ≤ u → (t, dflow g u t (dir z)) ∈ D

/-- Comparing to a nonfocal phase in the reference. -/
structure Sight (D : Set (ℝ × Phase 3))
    (g₀ : GField) (h₀ : Horizon) (g : ℋ GField) (h : ℋ Horizon) (c : ℋ Corr) (B : ℋ ℝ)
    (u₀ : ℝ) (z₀ : Phase 3) (u : ℋ ℝ) (z : ℋ (Phase 3)) : Prop where
  view : LongView g h c
  weak : WeakCmp g c B g₀ D
  ref : Safe D g₀ h₀ u₀ z₀
  time : Cv (u - B) u₀
  phase : Cv (dir z) (dir z₀)
  ball : Ev (z.1 ∈ ball 1)
  ne : Ev (z.2 ≠ 0)

lemma LongView.regular {g : ℋ GField} {h : ℋ Horizon} {c : ℋ Corr}
    (l : LongView g h c) : Ev (Corr.Regular 1 c) :=
  l.freezes.regular.mono fun hc => hc.of_le (by decide)

namespace Sight
variable {D : Set (ℝ × Phase 3)}
  {g₀ : GField} {h₀ : Horizon} {g : ℋ GField} {h : ℋ Horizon} {c : ℋ Corr} {B : ℋ ℝ}
  {u₀ : ℝ} {z₀ : Phase 3} {u : ℋ ℝ} {z : ℋ (Phase 3)}
  (p : Sight D g₀ h₀ g h c B u₀ z₀ u z)
include p

lemma act : Cv (Corr.act c (u, z)) (dir z₀) :=
  p.weak.cv_act p.time p.phase p.ball p.ne

lemma turn_limit {v : ℋ (Phase 3)} {x : X 3} (hv : Ev (v ∈ fast .inner g h u z))
    (hx : Cv v.1 x) :
    Cv (turn c u z v) (hoist g₀ h₀ u₀ (dir z₀) x) := by
  apply cv_projective
  intro r b w hr hw
  have hc : Cv (turn c u z (r • v)) w :=
    hw.congr_ev (.all (turn_smul ..).symm)
  have hx' : w.1 = b • x := by
    apply hc.fstC.eqC (hr.smulC hx)
    evt [p.view.regular, p.ball, p.ne] with ha hb hn
    exact ha.diff_fst _ hb hn _ _
  have ht : (dir z₀).2 ⬝ᵥ w.2 = 0 := by
    apply (p.act.sndC.dotC hc.sndC).eq_constC
    evt [p.view.regular, p.ball, p.ne] with ha hb hn
    exact ha.diff_tangent _ hb hn _ _
  have hf := p.view.freezes.fast_limit p.weak p.ref.attr p.time p.phase
    (fun t h => p.ref.history t (by rw [Side.sign] at h; price only [h]))
    hc p.view.attr p.view.repeats p.ball p.ne
    (hv.mono fun h => Submodule.smul_mem _ _ h)
  obtain ⟨he, hl, hd⟩ := p.ref.to_dir.hoist_spec x
  refine p.ref.to_dir.unique hf (Submodule.smul_mem _ _ hl) ?_ ht ?_
  · rw [hx', Prod.smul_fst, he]
  · rw [Prod.smul_snd, dotProduct_smul, hd, smul_zero]

private lemma vertical :
    Ev (∀ v ∈ fast .inner g h u z, v.1 = 0 → turn c u z v = 0) := by
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro v hv hx
  by_contra hn
  obtain ⟨w, hw, hwc⟩ := exists_cv_norm (Ev.not_iff.mpr hn)
  let r : ℋ ℝ := ‖turn c u z v‖⁻¹
  have hf : Ev (r • v ∈ fast .inner g h u z) :=
    hv.mono fun hv => Submodule.smul_mem _ _ hv
  have hx' : Cv (r • v).1 0 := by
    apply (Cv.constC 0).congr_ev
    evt [hx] with hx
    rw [Prod.smul_fst, hx, smul_zero]
  have he := hwc.eqC (p.turn_limit hf hx') (.all (turn_smul ..).symm)
  exact hw (he.trans (ContinuousLinearMap.map_zero _))

lemma helm : Ev (Helm g h u z) := by
  evt [p.view.attr, p.ball, p.ne, p.vertical,
    p.view.freezes.differential_kernel] with ha hb hn hv hd
  refine ⟨ha, hb, hn, ((ha.isLag_fast u hb hn).nonfocal_iff hn).mp ?_⟩
  intro v hf hx
  have he := (hd u z hb hn v).mp (hv v hf.1 hx)
  exact ⟨_, congrArg Prod.snd (radial_of_fderiv_dir_eq_zero hn he)⟩

lemma turn_drive {x : ℋ (X 3)} {x₀ : X 3} {k : ℋ ℝ} {k₀ : ℝ}
    (hx : Cv x x₀) (hk : Cv k k₀) :
    Cv (turn c u z (drive g h u x k z)) (drive g₀ h₀ u₀ x₀ k₀ (dir z₀)) := by
  unfold drive
  rw [rudder_dir]
  apply p.turn_limit (p.helm.mono fun h => (h.hoist_spec _).2.1)
  have hd := p.phase.sndC
  apply (hx.subC (((hd.dotC hx).addC hk).smulC hd)).congr_ev
  exact p.helm.mono fun h => (h.hoist_spec _).1.symm

lemma lift {v₀ : Phase 3} (hv : v₀ ∈ fastPlane .inner g₀ h₀ u₀ z₀) :
    ∃ v : ℋ (Phase 3), Ev (v ∈ fastPlane .inner g h u z) ∧
      Cv (turn c u z v) (fderiv ℝ dir z₀ v₀) := by
  rw [p.ref.d_fast hv.1, ← rudder_fixed hv.2, ← rudder_dir]
  refine ⟨_, ?_, p.turn_drive cv_const cv_const⟩
  evt [p.helm] with h
  obtain ⟨e, m, -⟩ := h.hoist_spec (rudder v₀.1 0 z)
  refine ⟨m, ?_⟩
  have hp := rudder_dot h.ne v₀.1 0
  rw [← e, ang, smul_dotProduct, neg_zero] at hp
  exact (smul_eq_zero.mp hp).resolve_left (inv_ne_zero h.freqPos.ne')

end Sight

lemma phase_compact {z : ℋ (Phase 3)}
    (hb : Ev (z.1 ∈ ball 1)) (hn : Ev (z.2 ≠ 0)) :
    ∃ z₀ : Phase 3, z₀.1 ∈ ball 1 ∧ freq z₀ = 1 ∧ Cv (dir z) z₀ := by
  have hm : Ev (dir z ∈ ball 1 ×ˢ shell 3) := by
    evt [hb, hn] with hb hn
    exact ⟨hb, freq_dir hn⟩
  obtain ⟨z₀, hz, hc⟩ := exists_cv_mem ((ball_compact _).prod (isCompact_shell _)) hm
  exact ⟨z₀, hz.1, hz.2, hc⟩

/-- All launches with long future history are nonfocal.
Also, the gap from the horizon is infinitesimal there. -/
lemma LongView.remote {g : ℋ GField} {h : ℋ Horizon} {c : ℋ Corr}
    (l : LongView g h c)
    {u t : ℋ ℝ} {z : ℋ (Phase 3)}
    (hs : Ev (Segment g u t z (tube 1))) (hl : Follows (u - t) atBot) :
    Ev (Helm g h u z) ∧ Cv (gap h (event u z)) 0 := by
  obtain ⟨B, ⟨u₀, hu⟩, g₀, h₀, a, m⟩ := l.freezes.freeze u
  have hb : Ev (z.1 ∈ ball 1) := hs.mono fun h => h.start
  have hn := hs.mono fun h => h.flows.ne_start
  obtain ⟨z₀, hb₀, hf, hz⟩ := phase_compact hb hn
  have hh : IsHorizon 2 .inner g₀ univ h₀ := a.horizon.of_le (by decide)
  have he : (u₀, z₀) ∈ horSet .inner h₀ := by
    refine m.enter hh a.attracts (hs.mono fun h => h.dsymm) ?_ hu ?_
    · intro R
      evt [hl.ev (eventually_le_atBot (-R))] with h
      rw [Side.sign]
      price only [h]
    · exact hz.congr_ev (hs.mono fun h => h.flows.dflow_symm.symm)
  have hn₀ := ne_of_freq_eq hf
  constructor
  · have s : Safe (horSet .inner h₀) g₀ h₀ u₀ z₀ := by
      constructor
      · exact ⟨a, hb₀, hn₀, a.nonfocal_fast hn₀ (by rwa [dir_of_freq hf])⟩
      · rw [dir_of_freq hf]
        exact fun _ _ => hh.dflow_mem (a.good.of_le (by decide)) he _
    exact Sight.helm ⟨l, m, s, hu, by rwa [dir_of_freq hf], hb, hn⟩
  have hx : z₀.1 ≠ 0 := by
    obtain ⟨θ, hθ, he⟩ := he
    rw [show z₀ = horLift .inner h₀ u₀ θ from he]
    exact hh.pos_ne (mem_univ _) (ne_zero_of_mem_shell hθ)
  have hv : Cv z.1 z₀.1 := hz.fstC
  have hc := m.cv_lift hh a.attracts
    (l.attr.mono fun h => h.good.of_le (by decide))
    (l.attr.mono fun h => h.horizon.of_le (by decide)) hu hv hx
  rw [hh.lift_eq (mem_univ _) he] at hc
  have hd := hv.lenC.subC hc.fstC.lenC
  rw [sub_self] at hd
  apply hd.congr_ev
  evt [hv.neC hx, l.attr] with hn ha
  exact congr_arg _ (ha.horizon.len_pos_eq (mem_univ _) hn)

/-- Standing comparison assumptions for Passage. -/
structure Glaze (g₀ : Pair) (h₀ : Side → Horizon) (g : ℋ Pair) (h : ℋ (Side → Horizon))
    (c : ℋ (Side → Corr)) (B : ℋ ℝ) (D : Set (ℝ × Phase 3)) : Prop where
  base : World g₀ h₀
  worlds : Ev (World g h)
  freezes (s : Side) : Freezes 0 s (g s) (c s)
  repeats : Ev (∃ L > (0 : ℝ), Corr.Periodic (c .inner) L)
  inner : WeakCmp (g .inner) (c .inner) B (g₀ .inner) D
  outer : WeakCmp (g .outer) (c .outer) (-B) (g₀ .outer) univ

namespace Glaze
variable {g₀ : Pair} {h₀ : Side → Horizon} {g : ℋ Pair} {h : ℋ (Side → Horizon)}
  {c : ℋ (Side → Corr)} {B : ℋ ℝ} {D : Set (ℝ × Phase 3)}
  (f : Glaze g₀ h₀ g h c B D)
include f

lemma frost : Frost g₀ h₀ g h B := by
  refine ⟨f.base, f.worlds, ?_⟩
  rintro (_ | _)
  · exact f.inner.toRayCmp
  · exact f.outer.toRayCmp

lemma view : LongView (g .inner) (h .inner) (c .inner) :=
  ⟨f.worlds.mono fun w => w.attractor _, f.freezes _, f.repeats⟩

lemma reg (s : Side) : Ev (Corr.Regular 1 (c s)) :=
  (f.freezes s).regular.mono fun h => h.of_le (by decide)

end Glaze

lemma glaze_zero {g₀ : Pair} {h₀ : Side → Horizon} {g : ℋ Pair} {h : ℋ (Side → Horizon)}
    (w₀ : World g₀ h₀) (w : Ev (World g h))
    (m : ∀ s : Side, MetCmp 2 (g s) 0 (g₀ s))
    (p : ∃ M : ℝ, Ev (∃ L ∈ Ioc 0 M, ∀ s : Side, Periodic (g s) L)) :
    Glaze g₀ h₀ g h (fun _ => Corr.id) 0 univ := by
  have e s := MetCmp.weak (m s) (w.mono fun w => w.side2 s) (w₀.side2 s)
  refine ⟨w₀, w, ?_, .all ⟨1, zero_lt_one, Corr.periodic_id _⟩, e _, ?_⟩
  · intro s
    refine MetCmp.freezes (m s) (w.mono fun w => w.side s) ?_ (w₀.attractor s)
    obtain ⟨M, hM⟩ := p
    exact ⟨M, hM.mono fun ⟨_, h, hp⟩ => ⟨_, h, hp s⟩⟩
  · simpa only [neg_zero] using e .outer

namespace World
variable {g : Pair} {h : Side → Horizon} (w : World g h)
include w

lemma metric (s : Side) : MetCmp 2 (g s) 0 (g s) := by
  intro t t₀ x x₀ ht hx hb
  simp only [sub_zero] at ht
  have hb₀ : x₀ ∈ ball 1 := hx.mem_closed (ball_compact _).isClosed hb
  exact CvJet.fixed ((w.side2 s).good (X.cons t₀ x₀) hb₀).smooth (ht.consC hx)

lemma fixed : Glaze g h g h (fun _ => Corr.id) 0 univ := by
  apply glaze_zero w (.all w) w.metric
  obtain ⟨L, hL, p⟩ := w.period
  exact ⟨L, .all ⟨L, ⟨hL, le_rfl⟩, fun s => (p s).1⟩⟩

end World

/-! ## Rudder arcs -/

lemma constant_interval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    {f : ℝ → E} (h : ∀ t ∈ Icc a b, HasDerivAt f 0 t)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : f x = f y := by
  simpa [sub_eq_zero] using (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0)
    (fun t ht => (h t ht).hasDerivWithinAt) (fun _ _ => norm_zero.le) hy hx

abbrev line : Set ℝ := Icc 0 1

lemma left_line : 0 ∈ line := left_mem_Icc.mpr zero_le_one

lemma right_line : 1 ∈ line := right_mem_Icc.mpr zero_le_one

namespace RudderArc

variable {g : Pair} {h : Side → Horizon} {pole : ℝ → Phase 3} {u : ℝ} {x : X 3} {k : ℝ}
  {f : ℝ → Phase 3} {r : ℝ}
  (p : RudderArc g h pole u x k f)
include p

lemma lt (hr : r ∈ line) : len (f r).1 < 1 :=
  (p.inside r hr).1.trans (by norm_num)

lemma ball (hr : r ∈ line) : (f r).1 ∈ ball 1 := (p.lt hr).le

lemma ne (hr : r ∈ line) : (f r).2 ≠ 0 := (p.inside r hr).2.1

lemma helm (w : World g h) (hr : r ∈ line) :
    Helm (g .inner) (h .inner) u (f r) :=
  ⟨w.attractor _, p.ball hr, p.ne hr, (p.inside r hr).2.2⟩

lemma der (hr : r ∈ line) : HasDerivAt f (deriv f r) r := (p.moves r hr).1

lemma mem (hr : r ∈ line) :
    deriv f r ∈ fast .inner (g .inner) (h .inner) u (f r) :=
  (p.moves r hr).2.1

lemma velocity (hr : r ∈ line) :
    (deriv f r).1 = rudder x k (f r) :=
  (p.moves r hr).2.2.2

lemma cont : ContinuousOn f line :=
  fun _ hr => (p.der hr).continuousAt.continuousWithinAt

lemma fixed_label (w : World g h) (hr : r ∈ line) :
    pastLabel g h u (f r) = pastLabel g h u (f 0) := by
  refine constant_interval (f := pastLabel g h u ∘ f) ?_ hr left_line
  intro t ht
  have hd := ((w.attractor .inner).label_fixed_reg u (p.ball ht) (p.ne ht)).differentiableAt
    (by decide)
  have he : fderiv ℝ (pastLabel g h u) (f t) (deriv f t) = 0 := p.mem ht
  rw [← he]
  exact hd.hasFDerivAt.comp_hasDerivAt _ (p.der ht)

lemma der_eq (w : World g h) (hr : r ∈ line) :
    deriv f r = drive (g .inner) (h .inner) u x k (f r) := by
  obtain ⟨he, hv, ht⟩ := (p.helm w hr).hoist_spec (rudder x k (f r))
  exact (p.helm w hr).unique (p.mem hr) hv ((p.velocity hr).trans he.symm)
    (p.moves r hr).2.2.1 ht

lemma der_cont (w : World g h) : ContinuousOn (deriv f) line := by
  refine ContinuousOn.congr (f := fun r => drive (g .inner) (h .inner) u x k (f r)) ?_
    (fun _ hr => p.der_eq w hr)
  exact fun _ hr =>
    (((p.helm w hr).drive_reg x k).continuousAt.comp (p.der hr).continuousAt).continuousWithinAt

lemma unit (hr : r ∈ line) : freq (f r) = 1 := by
  have e : freq (f r) = freq (f 0) := by
    refine constant_interval (f := freq ∘ f) ?_ hr left_line
    intro t ht
    have d := ((freq_reg (p.ne ht)).diff (by simp)).hasFDerivAt.comp_hasDerivAt _ (p.der ht)
    rwa [freq_der (p.ne ht), (p.moves t ht).2.2.1, mul_zero] at d
  rw [e]
  convert freq_dir (p.ne left_line) using 2
  rw [p.start, dir_dir]

lemma taut_eq (hr : r ∈ line) : taut (f r) (deriv f r) = -k := by
  rw [taut, p.velocity hr]
  simpa only [ang, show len (f r).2 = 1 from p.unit hr, inv_one, one_smul] using
    rudder_dot (p.ne hr) x k

omit p in
lemma tangent (p : RudderArc g h pole u x 0 f) (hr : r ∈ line) :
    deriv f r ∈ fastI g h u (f r) :=
  ⟨p.mem hr, (p.taut_eq hr).trans neg_zero⟩

end RudderArc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
