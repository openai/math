module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonStretch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Normal attraction and full first-derivative growth

Internal to the proofs in `Horizon.Attractor`, `Horizontal`, `Persistence`.

These are the normal and tangent estimates of V B3.1, and their consequences
for growth all over a cylinder with global attraction. We use the symplectic
structure of the full flow as in V. Our organization with `stretch` keeps
the radial momentum line, making the duality particularly clean. We also
give a maximum-principle implementation of the triangular growth bounds.

Write `M = stretch` for the full derivative, in frames rescaled to unit
frequency (`Horizon.Stretch`). Then M is exactly conformally symplectic with
multiplier `factor⁻¹`. On a generator it preserves the Lagrangian tangent to
the conic lift of the horizon; the quotient of this tangent by the radial line
evolves according to the angular generator flow. Let μ > 0 be a strict
growth rate on the latter (both directions).

* Core argument (`Base.crossing`): to bound `‖M v‖ ≤ C exp(μ*T) ‖v‖`,
  try an unlimited C and argue as at a first crossing
  (see `dur_induct`). The end vector normalized to unit norm
  has a limit; it must decay like `exp(-μ*T)` going backwards.
* On conic tangents no such decay is possible. Indeed this would rule out
  a nonzero angular component (known angular growth), and the remaining
  radial direction is neutral. Thus get the `exp(μ*T)` bound here, both
  ways (`Base.tangent_growth`). By duality (`omega_dual_bound`) the normal
  component grows at most like `exp(μ*T) / factor` (`Base.normal_stretch`).
* Under global attraction and bunching, M itself grows at most like
  `exp(μ*T)` forward over all segments (`stretch_forward`). Indeed an
  endpoint limit as above lives on a generator (`enter`). Its normal
  component would be zero by the normal bound and frequency gain;
  we already ruled out a decaying conic tangent.
  By duality, M grows like `exp(μ*T) / factor` backward.
* Translating to the direction and log frequency variables gives
  `first_growth`. We also derive the nonlinear contraction to the lift
  (`Retraction.decay`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open scoped Accelerate FastAdditive

namespace Hor

open Ray Set Filter Topology
open Real (exp)

variable {s : Side} {g : GField} {h : Horizon} {k : ℕ}

/-- Base hypotheses for periodic horizon geometry. -/
structure Base (s : Side) (g : GField) (h : Horizon) : Prop where
  good : GoodSide 2 s g
  hor : IsHorizon 2 s g univ h
  period : ∃ L > (0 : ℝ), Periodic g L ∧ Periodic h L

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.IsAttractor.hbase (ha : IsAttractor k s g h) : Base s g h :=
  ⟨ha.good.of_le (by decide), ha.horizon.of_le (by decide), ha.period⟩

/-! ## Tangent and normal geometry -/

/-- Angular projection on position. -/
def az (z : Phase 3) := ang z.1

/-- Its derivative. -/
def turn (z : Phase 3) : Phase 3 →L[ℝ] X 3 :=
  (fderiv ℝ ang z.1).comp (ContinuousLinearMap.fst ℝ _ _)

/-- On the generator graph: project onto its tangent (in the cut),
preserving the angular component of the spatial variation. -/
def project (s : Side) (h : Horizon) (a : ℝ) (z : Phase 3) : Phase 3 →L[ℝ] Phase 3 :=
  (fderiv ℝ (horLift s h a) (az z)).comp (turn z)

/-- The complementary normal component. First normalize momentum,
since the radial direction there is immaterial. Thus the kernel is
tangent to the *cone* over the horizon lift. -/
def nu (s : Side) (h : Horizon) (a : ℝ) (z : Phase 3) : Phase 3 →L[ℝ] Phase 3 :=
  fderiv ℝ dir z - project s h a z

lemma az_diff {z : Phase 3} (hx : z.1 ≠ 0) : HasFDerivAt az (turn z) z :=
  (differentiableAt_ang hx).hasFDerivAt.comp z hasFDerivAt_fst

/-- A direction point on the generator lift (in the periodic setting). -/
structure Point (s : Side) (g : GField) (h : Horizon) (a : ℝ) (z : Phase 3) : Prop
    extends Base s g h where
  mem : (a, z) ∈ horSet s h

section

variable {a : ℝ} {z : Phase 3} {θ : X 3}

namespace Base

variable (H : Base s g h)
include H

lemma point (a : ℝ) (hn : θ ≠ 0) : Point s g h a (horLift s h a θ) :=
  ⟨H, H.hor.lift_mem a hn⟩

lemma lift_reg (a : ℝ) (hn : θ ≠ 0) : CAt 1 (horLift s h a) θ :=
  (H.hor.reg_lift (by decide) (mem_univ a) hn).right

lemma az_lift (a : ℝ) (hn : θ ≠ 0) : az (horLift s h a θ) = ang θ :=
  H.hor.ang_lift (mem_univ a) hn

end Base

namespace Point
variable (p : Point s g h a z)
include p

lemma ne : z.1 ≠ 0 := by
  obtain ⟨θ, ht, rfl⟩ : ∃ θ ∈ shell 3, z = horLift s h a θ := p.mem
  exact p.hor.pos_ne (mem_univ _) (ne_zero_of_mem_shell ht)

lemma az_mem : az z ∈ shell 3 := ang_mem p.ne

lemma az_ne : az z ≠ 0 := ne_zero_of_mem_shell p.az_mem

lemma lift_x : horLift s h a z.1 = z := p.hor.lift_eq (mem_univ _) p.mem

lemma lift : horLift s h a (az z) = z := by rw [az, p.hor.lift_ang, p.lift_x]

lemma unit : freq z = 1 := by
  have hf := p.hor.freq_lift (by decide) (mem_univ a) p.az_ne
  rwa [p.lift] at hf

lemma snd_ne : z.2 ≠ 0 := ne_of_freq_eq p.unit

lemma seg (b : ℝ) : Segment g a b z (tube 1) := by
  rw [← p.lift]
  exact p.hor.segment_lift p.good a b p.az_ne

lemma move (b : ℝ) : Point s g h b (dflow g a b z) :=
  ⟨p.toBase, p.hor.dflow_mem p.good p.mem b⟩

lemma hor_flow (b : ℝ) : horFlow s g h a b (az z) = az (dflow g a b z) := by
  rw [horFlow, p.lift, az]

end Point

namespace Base
variable (H : Base s g h)
include H

lemma dir_tangent (a : ℝ) (hn : θ ≠ 0) (u : X 3) :
    fderiv ℝ dir (horLift s h a θ) (fderiv ℝ (horLift s h a) θ u) =
      fderiv ℝ (horLift s h a) θ u := by
  have he : (fun y => dir (horLift s h a y)) =ᶠ[𝓝 θ] horLift s h a :=
    (eventually_ne_nhds hn).mono fun _ hy => dir_of_freq (H.point a hy).unit
  rw [← fderiv_chain (diff_dir (H.point a hn).snd_ne) (H.lift_reg a hn).diff1, he.fderiv_eq]

lemma project_tangent (a : ℝ) (hn : θ ≠ 0) (u : X 3) :
    project s h a (horLift s h a θ) (fderiv ℝ (horLift s h a) θ u) =
      fderiv ℝ (horLift s h a) θ u := by
  have ht : turn (horLift s h a θ) (fderiv ℝ (horLift s h a) θ u) = fderiv ℝ ang θ u :=
    H.hor.diff_ang_lift le_rfl (mem_univ _) hn u
  rw [project, ContinuousLinearMap.comp_apply, ht, H.az_lift a hn,
    ← fderiv_chain (H.lift_reg a (ne_zero_of_mem_shell (ang_mem hn))).diff1
      (differentiableAt_ang hn),
    show (fun y => horLift s h a (ang y)) = horLift s h a from funext (H.hor.lift_ang _)]

lemma nu_tangent (a : ℝ) (hn : θ ≠ 0) (u : X 3) :
    nu s h a (horLift s h a θ) (fderiv ℝ (horLift s h a) θ u) = 0 := by
  rw [nu, sub_apply, H.dir_tangent a hn, H.project_tangent a hn, sub_self]

end Base

namespace Point
variable (p : Point s g h a z)
include p

lemma nu_dir (v : Phase 3) : nu s h a z (fderiv ℝ dir z v) = nu s h a z v := by
  have he := fderiv_dir_dir p.snd_ne v
  rw [dir_of_freq p.unit] at he
  rw [nu, sub_apply, he, sub_apply, fderiv_dir_ang p.snd_ne]
  rfl

lemma nu_project (v : Phase 3) : nu s h a z (project s h a z v) = 0 := by
  have h := p.toBase.nu_tangent a p.az_ne (turn z v)
  rw [p.lift] at h
  exact h

lemma taut_project (v : Phase 3) : taut z (project s h a z v) = 0 := by
  have h := p.hor.taut_lift le_rfl (mem_univ a) p.az_ne (turn z v)
  rw [p.lift] at h
  exact h

lemma dir_project (v : Phase 3) :
    fderiv ℝ dir z (project s h a z v) = project s h a z v := by
  have h := p.toBase.dir_tangent a p.az_ne (turn z v)
  rw [p.lift] at h
  exact h

lemma turn_project (v : Phase 3) : turn z (project s h a z v) = turn z v := by
  have h := p.hor.diff_ang_lift le_rfl (mem_univ a) p.az_ne (turn z v)
  rw [p.lift, fderiv_ang_of_mem p.az_mem] at h
  exact h.trans (tanPart_of_dot (shell_fderiv_tan (differentiableAt_ang p.ne)
    ((eventually_ne_nhds p.ne).mono fun _ hx => ang_mem hx) v.1))

lemma turn_taut {v : Phase 3} (hp : turn z v = 0) (ht : taut z v = 0) : v.1 = 0 := by
  change fderiv ℝ ang z.1 v.1 = 0 at hp
  rw [fderiv_ang p.ne, smul_eq_zero] at hp
  have hv : v.1 = (az z ⬝ᵥ v.1) • az z :=
    sub_eq_zero.mp (hp.resolve_left (inv_ne_zero (len_pos.mpr p.ne).ne'))
  have h := p.hor.lift_sign (by decide) (mem_univ a) p.az_ne
  rw [p.lift] at h
  rw [taut, hv, dotProduct_smul, smul_eq_mul, mul_eq_zero] at ht
  rw [hv, ht.resolve_right (right_ne_zero_of_mul h.ne'), zero_smul]

/-- On contact vectors projection preserves spatial component: it
preserves its angular projection, and radial ambiguity is killed
by pairing with momentum. -/
lemma fst_project {v : Phase 3} (ht : taut z v = 0) :
    (project s h a z v).1 = v.1 := by
  apply sub_eq_zero.mp
  apply p.turn_taut (v := project s h a z v - v)
  · rw [map_sub, p.turn_project, sub_self]
  · rw [taut, Prod.fst_sub, dotProduct_sub]
    exact sub_eq_zero.mpr ((p.taut_project v).trans ht.symm)

end Point

lemma dir_radial (hf : freq z = 1) : fderiv ℝ dir z (0, z.2) = 0 := by
  have hf : z.2 ∈ shell 3 := hf
  simp only [fderiv_dir_ang (ne_zero_of_mem_shell hf), fderiv_ang_of_mem hf,
    tanPart, dot_of_mem_shell hf, one_smul, sub_self, Prod.mk_zero_zero]

namespace Point
variable (p : Point s g h a z)
include p

/-- A vector orthogonal to the conic tangent lies in that tangent.
Pairing with the radial vector first shows it is contact. Its projection
has the same spatial component. Pair both with projections of arbitrary
contact vectors: we get zero for the given vector by assumption, and
likewise for its projection by isotropy. This forces the difference to
have purely radial momentum component. -/
lemma nu_lagrangian (v : Phase 3)
    (ho : ∀ u, nu s h a z u = 0 → omega u v = 0) :
    nu s h a z v = 0 := by
  have ht : taut z v = 0 := by
    have hn : nu s h a z (0, z.2) = 0 := by
      rw [← p.nu_dir, dir_radial p.unit, ContinuousLinearMap.map_zero]
    simpa only [omega, taut, dotProduct_zero, sub_zero] using ho _ hn
  have vbase := p.fst_project ht
  -- It remains to see the momentum difference is radial.
  let w := v - project s h a z v
  have hw : w.1 = 0 := sub_eq_zero.mpr vbase.symm
  suffices hd : fderiv ℝ dir z w = 0 by
    simp only [w, ContinuousLinearMap.map_sub, p.dir_project] at hd
    exact hd
  have hf : z.2 ∈ shell 3 := p.unit
  rw [fderiv_dir_ang p.snd_ne, hw, fderiv_ang_of_mem hf]
  set x := tanPart z.2 w.2
  let u : Phase 3 := (x, 0)
  have orth : z.2 ⬝ᵥ x = 0 := dot_tanPart hf _
  have ubase : (project s h a z u).1 = x := p.fst_project (v := u) orth
  have h : w.2 ⬝ᵥ x = 0 := by
    have eq : omega (project s h a z u) v =
        omega (project s h a z u) (project s h a z v) :=
      (ho _ (p.nu_project u)).trans
        (p.hor.omega_lift le_rfl (mem_univ a) p.az_ne _ _).symm
    simp only [omega, taut, ubase, vbase, sub_right_inj] at eq
    rw [show w.2 = _ - _ from rfl, sub_dotProduct, eq, sub_self]
  have hx : x ⬝ᵥ x = 0 := by
    change (w.2 - _ • z.2) ⬝ᵥ x = _
    rw [sub_dotProduct, h, smul_dotProduct, orth, smul_zero, sub_zero]
  rw [← len_sq_dot, sq_eq_zero_iff, len_eq_zero] at hx
  exact Prod.ext rfl hx

lemma stretch_tangent_dir (b : ℝ) {v : Phase 3} (hv : nu s h a z v = 0) :
    fderiv ℝ dir (dflow g a b z) (stretch g a b z v) =
      fderiv ℝ (horLift s h b) (az (dflow g a b z))
        (fderiv ℝ (horFlow s g h a b) (az z) (turn z v)) := by
  have he := p.hor.diff_dflow_lift p.good a b p.az_ne (turn z v)
  rw [p.lift, p.hor_flow] at he
  have hex : fderiv ℝ dir z v = project s h a z v := sub_eq_zero.mp hv
  rw [← ((p.seg b).flows.stretch_unit p.unit v).1, ← (p.seg b).flows.ddflow_dir,
    dir_of_freq p.unit, hex]
  exact he

lemma stretch_tangent (b : ℝ) {v : Phase 3} (hv : nu s h a z v = 0) :
    nu s h b (dflow g a b z) (stretch g a b z v) = 0 := by
  rw [← (p.move b).nu_dir, p.stretch_tangent_dir b hv]
  simpa only [(p.move b).lift] using p.toBase.nu_tangent b (p.move b).az_ne
    (fderiv ℝ (horFlow s g h a b) (az z) (turn z v))

end Point
end

/-! ## Helpers: timing, compactness -/

/-- Signed duration; positive in the normal attracting direction. `fwd`/`bwd`
for advancing/reversing time in this orientation. -/
def dur (s : Side) (a b : ℝ) : ℝ := s.sign * (b-a)
def fwd (s : Side) (a t : ℝ) : ℝ := a + s.sign * t
def bwd (s : Side) (b t : ℝ) : ℝ := b - s.sign * t

lemma dur_add (s : Side) (a b c : ℝ) : dur s a b + dur s b c = dur s a c := by
  unfold dur; ring

lemma dur_fwd (s : Side) (a t : ℝ) : dur s a (fwd s a t) = t := by
  rw [dur, fwd, add_sub_cancel_left, s.sign_cancel]

lemma dur_bwd (s : Side) (b t : ℝ) : dur s (bwd s b t) b = t := by
  rw [dur, bwd, sub_sub_cancel, s.sign_cancel]

lemma fwd_dur (s : Side) (a b : ℝ) : fwd s a (dur s a b) = b := by
  rw [fwd, dur, s.sign_cancel, add_sub_cancel]

lemma bwd_dur (s : Side) (a b : ℝ) : bwd s b (dur s a b) = a := by
  rw [bwd, dur, s.sign_cancel, sub_sub_cancel]

lemma abs_dur {a b} (hab : 0 ≤ dur s a b) : |b-a| = dur s a b :=
  (Side.sign_mul_of_nonneg hab).symm

lemma dur_uIcc {a b c} (hab : 0 ≤ dur s a b) :
    c ∈ uIcc a b ↔ 0 ≤ dur s a c ∧ 0 ≤ dur s c b :=
  Side.sign_uIcc hab

lemma bwd_mem {a b t} (ht : 0 ≤ t) (h : t ≤ dur s a b) :
    bwd s b t ∈ uIcc a b := by
  rw [dur_uIcc (ht.trans h), dur_bwd]
  rw [← dur_add s a (bwd s b t), dur_bwd] at h
  exact ⟨nonneg_of_le_add_left h, ht⟩

section
variable {a b t B : ℋ ℝ} {a₀ b₀ t₀ : ℝ}

lemma cv_bwd (s : Side) (hb : Cv (b-B) b₀) (ht : Cv t t₀) :
    Cv (bwd s b t - B) (bwd s b₀ t₀) :=
  Cv.congr_ev (hb.sub (cv_const.mul ht)) (by evt []; rw [bwd, sub_right_comm])

lemma cv_fwd (s : Side) (ha : Cv (a-B) a₀) (ht : Cv t t₀) :
    Cv (fwd s a t - B) (fwd s a₀ t₀) :=
  Cv.congr_ev (ha.add (cv_const.mul ht)) (by evt []; rw [fwd, sub_add_eq_add_sub])

lemma cv_earlier (hb : Cv (b-B) b₀) (ht : Cv (dur s a b) t₀) :
    Cv (a-B) (bwd s b₀ t₀) :=
  (cv_bwd s hb ht).congr_ev (by evt []; rw [bwd_dur])

lemma cv_later (ha : Cv (a-B) a₀) (ht : Cv (dur s a b) t₀) :
    Cv (b-B) (fwd s a₀ t₀) :=
  (cv_fwd s ha ht).congr_ev (by evt []; rw [fwd_dur])

/-- Positive unlimited. -/
def Long (t : ℋ ℝ) := ∀ R : ℝ, Ev (R ≤ t)

lemma Long.tendsto (ht : Long t) : Tendsto @t curU atTop :=
  tendsto_atTop.2 ht

lemma long_or_cv (ht : Ev (0 ≤ t)) : Long t ∨ ∃ t₀, Cv t t₀ := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨R, hR⟩ := not_forall.mp h
  have hm : Ev (t ∈ Icc 0 R) := by
    evt [ht, Ev.not_iff.mpr hR] with ht hlo
    exact ⟨ht, le_of_not_ge hlo⟩
  obtain ⟨t₀, _, ht₀⟩ := exists_cv_mem isCompact_Icc hm
  exact ⟨t₀, ht₀⟩
end

/-- Unit momentum phase space for a cylinder section. -/
def disk := ball 1 ×ˢ shell 3

lemma disk_compact : IsCompact disk := (ball_compact 1).prod (isCompact_shell 3)

lemma disk_end {a b z} (hs : Segment g a b z (tube 1)) : dflow g a b z ∈ disk :=
  ⟨hs.mem, hs.flows.freq_dflow⟩

/-- A generic bound to test for proving uniform estimates by sequences. -/
def big [Cur] : ℝ := Cur.n + 1

lemma big_pos [Cur] : 0 < big := by unfold big; positivity

lemma big_long : Long big := by
  intro R
  obtain ⟨n, hn⟩ := exists_nat_gt R
  evt [Ev.le_n n] with h
  exact hn.le.trans ((Nat.cast_le.mpr h).trans (le_add_of_nonneg_right zero_le_one))

lemma big_test {P : ℝ → Prop} (h : Ev (P big)) : ∃ C > 0, P C := by
  apply Ev.const_iff.mp
  evt [h]
  exact ⟨_, big_pos, h⟩

lemma big_bound {t : ℋ ℝ} {a : ℝ} (ht : Cv t a) : Ev (t ≤ big) := by
  have he : Ev (t < a+1) := ht.eventually (gt_mem_nhds (lt_add_one a))
  evt [he, big_long (a+1)] with he hb
  exact he.le.trans hb

/-- Induct a bound `P` over endpoints starting at `a`.
* prove it on every finite window;
* at an unlimited duration, assume it holds at each `bwd` cut going back
  a standard time `t ≥ 1`.

This works by strong induction reducing duration by at least 1. -/
lemma dur_induct {a : ℋ ℝ} {P : ℋ (ℝ → Prop)}
    (short : ∀ b : ℋ ℝ, Ev (0 ≤ dur s a b) → ∀ r, Cv (dur s a b) r → Ev (P b))
    (long : ∀ b : ℋ ℝ, Long (dur s a b) →
      (∀ t, 1 ≤ t → Ev (P (bwd s b t))) → Ev (P b)) :
    Ev (∀ b, 0 ≤ dur s a b → P b) := by
  have hs : Ev (∀ b, 0 ≤ dur s a b →
      (∀ t ∈ Icc 1 (dur s a b), P (bwd s b t)) → P b) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro b hb ih
    rcases long_or_cv hb with hl | ⟨r, hc⟩
    · exact long b hl (fun t ht => ih t ((Ev.const_iff.mpr ht).and (hl t)))
    · exact short b hb r hc
  evt [hs]
  intro b hb
  obtain ⟨n, hn⟩ := exists_nat_gt (dur s a b)
  induction n generalizing b with
  | zero => rw [Nat.cast_zero] at hn; exact (hn.not_ge hb).elim
  | succ n ih =>
    refine hs b hb fun T ⟨hT, h⟩ => ?_
    rw [← dur_add s a (bwd s b T) b, dur_bwd] at h hn
    rw [Nat.cast_succ] at hn
    exact ih _ (nonneg_of_le_add_left h) (by linarith only [hT, hn])

/-- After an unlimited forward time, if we have a comparison in the
endpoint window with an attracting limit horizon, then the limit direction
must be on that horizon. Indeed it is trapped. -/
lemma enter {g : ℋ GField} {B a b : ℋ ℝ} {g₁ : GField} {h₁ : Horizon}
    {z : ℋ (Phase 3)} {b₁ : ℝ} {z₁ : Phase 3}
    (m : RayCmp g B g₁) (hh : IsHorizon 2 s g₁ univ h₁) (ha : Attracts s g₁ h₁)
    (hs : Ev (Segment g a b z (tube 1))) (hl : Long (dur s a b))
    (hb : Cv (b-B) b₁) (hz : Cv (dflow g a b z) z₁) :
    (b₁, z₁) ∈ horSet s h₁ := by
  have hm := hz.mem_closed disk_compact.isClosed (hs.mono disk_end)
  rw [← dir_of_freq hm.2]
  apply ha.mem_of_trapped hh
  intro c hc
  have ht : Cv (bwd s b (dur s c b₁)-B) c := by
    simpa only [bwd_dur] using cv_bwd s hb (cv_const (a := dur s c b₁))
  refine (m.ray hb ht hz (hs.mono fun h => h.flows.freq_dflow) ?_).1
  evt [hs, hl (dur s c b₁)] with hs hl
  exact hs.dchange (hs.mono (bwd_mem hc hl))

/-! ## Periodic windows -/

/-- In a single periodic geometry, recenter time by a period. -/
structure Sync (s : Side) (g : GField) (h : Horizon) (B : ℋ ℝ) : Prop extends Base s g h where
  pg : Ev (Periodic g B)
  ph : Ev (Periodic h B)

lemma Base.anchor (H : Base s g h) (a : ℋ ℝ) :
    ∃ B : ℋ ℝ, ∃ a₀, Sync s g h B ∧ Cv (a-B) a₀ := by
  obtain ⟨L, hL, hg, hh⟩ := H.period
  obtain ⟨n, a₀, ha⟩ := cv_anchor a L ⟨L, by evt []; exact ⟨hL, le_rfl⟩⟩
  exact ⟨n*L, a₀, ⟨H, by evt []; exact hg.int_mul n, by evt []; exact hh.int_mul n⟩, ha⟩

section

variable {B a b : ℋ ℝ} {a₀ b₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3}

lemma cv_comp {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : ℋ (F →L[ℝ] G)} {N : ℋ (E →L[ℝ] F)} {M₀ N₀}
    (h : Cv M M₀) (g : Cv N N₀) :
    Cv (M.comp N) (M₀.comp N₀) :=
  Cv.post (h.prodMk_nhds g) (continuousAt_fst.clm_comp continuousAt_snd)

lemma cv_turn (hz : Cv z z₀) (hn : z₀.1 ≠ 0) : Cv (turn z) (turn z₀) := by
  have h : CvJet 1 ang z.1 ang z₀.1 :=
    CvJet.fixed (contDiffAt_ang hn) hz.fst_nhds
  exact cv_comp (h.fderiv_cv le_rfl) cv_const

namespace Sync
variable (H : Sync s g h B)
include H

lemma liftJet (ha : Cv (a-B) a₀) {θ : ℋ (X 3)} {θ₀ : X 3} (ht : Cv θ θ₀) (hn : θ₀ ≠ 0) :
    CvJet 1 (horLift s h a) θ (horLift s h a₀) θ₀ := by
  have h' := CvJet.fixed (H.hor.reg_lift (j := 1) (by decide) (mem_univ a₀) hn)
    (ha.prodMk_nhds ht)
  refine h'.right.congr ?_ .rfl
  evt [H.ph] with hp
  refine .of_forall fun y => ?_
  simpa only [sub_add_cancel] using congrFun (hp.lift s (a-B)) y

lemma nu_cv (ha : Cv (a-B) a₀) (hz : Cv z z₀) (hx : z₀.1 ≠ 0) (hn : z₀.2 ≠ 0) :
    Cv (nu s h a z) (nu s h a₀ z₀) := by
  have ht : Cv (az z) (az z₀) := hz.post (az_diff hx).continuousAt
  have hd := (H.liftJet ha ht (ne_zero_of_mem_shell (ang_mem hx))).fderiv_cv le_rfl
  exact ((CvJet.fixed (dir_reg hn) hz).fderiv_cv le_top).sub (cv_comp hd (cv_turn hz hx))

lemma point_limit (ha : Cv (a-B) a₀) (hz : Cv z z₀) (p : Ev (Point s g h a z)) :
    Point s g h a₀ z₀ := by
  obtain ⟨θ, ht, hc⟩ := exists_cv_mem (isCompact_shell 3) (p.mono fun p => p.az_mem)
  have h' := H.liftJet ha hc (ne_zero_of_mem_shell ht)
  have he : z₀ = horLift s h a₀ θ :=
    tendsto_nhds_unique hz (h'.val.congr_ev (p.mono fun p => p.lift))
  exact ⟨H.toBase, θ, ht, he⟩

lemma met_high {j : ℕ∞} (hg : GoodSide j s g) : MetCmp j g B g := by
  have h0 : MetCmp j g 0 g := by
    intro a a₀ x x₀ ha hx hm
    have ha' : Cv a a₀ := ha.congr_ev (by evt []; rw [sub_zero])
    have hx₀ := hx.mem_closed (ball_compact _).isClosed hm
    exact CvJet.fixed (hg.good _ (tube_mem_cons.mpr hx₀)).1
      (Cv.post (ha'.prodMk_nhds hx) X.continuous_cons.continuousAt)
  intro _ _ _ _ ha
  exact MetCmp.shift (B' := B) h0 (by evt [H.pg] with hp; rw [sub_zero]; exact hp) ha

lemma met : MetCmp 2 g B g := H.met_high H.good

lemma weak : WeakCmp g Corr.id B g univ :=
  MetCmp.weak H.met (Ev.const_iff.mpr H.good) H.good

lemma ray : RayCmp g B g := H.weak.toRayCmp

lemma stretch_cv (ha : Cv (a-B) a₀) (hb : Cv (b-B) b₀)
    (hz : Cv z z₀) (hn : z₀.2 ≠ 0) (hs : Ev (Segment g a b z (tube 1))) :
    Cv (stretch g a b z) (stretch g a₀ b₀ z₀) := by
  obtain ⟨hs₀, hj, _⟩ := MetCmp.segment (k := 1) H.met (Ev.const_iff.mpr H.good)
    H.good ha hb hz hn hs
  have hq := hj.val.post (freq_reg hs₀.flows.ne_flow).continuousAt
  exact cv_comp (Cv.post (hq.inv₀ hs₀.flows.freq_pos.ne') continuous_dilL.continuousAt)
    (cv_comp (hj.right.right.fderiv_cv le_rfl)
      ((hz.post (freq_reg hn).continuousAt).post continuous_dilL.continuousAt))

end Sync
end

namespace Base
variable (H : Base s g h)
include H

lemma lift_bound :
    ∃ C > (0 : ℝ), ∀ a, ∀ θ ∈ shell 3, ‖fderiv ℝ (horLift s h a) θ‖ ≤ C := by
  apply big_test
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro a θ ht
  obtain ⟨B, a₀, H, ha⟩ := H.anchor a
  obtain ⟨θ₀, ht, hc⟩ := exists_cv_mem (isCompact_shell 3) ht
  exact big_bound ((H.liftJet ha hc (ne_zero_of_mem_shell ht)).fderiv_cv le_rfl).norm

lemma turn_bound :
    ∃ C > (0 : ℝ), ∀ a z, Point s g h a z →
      ‖turn z‖ ≤ C ∧ ‖nu s h a z‖ ≤ C := by
  apply big_test
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro a z p
  obtain ⟨B, a₀, H, ha⟩ := H.anchor a
  obtain ⟨z₀, _, hz⟩ := exists_cv_mem disk_compact
    (x := z) (p.mono fun p => ⟨(p.seg a).start, p.unit⟩)
  have p₀ := H.point_limit ha hz p
  exact (big_bound (cv_turn hz p₀.ne).norm).and
    (big_bound (H.nu_cv ha hz p₀.ne p₀.snd_ne).norm)

end Base

/-! ## Growth on the tangent cone -/

variable {μ r : ℝ}

private lemma inflate {a b x y : ℝ} (h : a ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a*x*y ≤ b*x*y :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hx) hy

lemma rate_bound (hw : HorGrowth s g h μ) :
    ∃ C > (0 : ℝ), ∀ a b, ∀ θ ∈ shell 3,
      ‖fderiv ℝ (horFlow s g h a b) θ‖ ≤ C * exp (μ * |b-a|) := by
  obtain ⟨u, hu, C, hC, hh⟩ := hw
  refine ⟨C, hC, fun a b θ ht => (hh a b θ ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hu.le (abs_nonneg _))) hC.le

lemma lower_rate (hw : HorGrowth s g h μ) (hm : 0 < μ) :
    ∃ u ∈ Ioo 0 μ, HorGrowth s g h u := by
  obtain ⟨r, hr, hh⟩ := hw
  obtain ⟨u, hu, hlt⟩ := exists_between (max_lt hm hr)
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hu
  exact ⟨u, ⟨h₁, hlt⟩, r, h₂, hh⟩

lemma radial_norm {y : X 3} (hy : y ∈ shell 3) :
    ‖((0, y) : Phase 3)‖ ≤ 1 ∧ 1 ≤ 2 * ‖((0, y) : Phase 3)‖ := by
  rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg y)]
  refine ⟨norm_le_one_of_mem_shell hy, ?_⟩
  exact (len_of_mem_shell hy).ge.trans (len_le_double y)

lemma stretch_radial_bound {a b : ℝ} {z v : Phase 3} (hf : freq z = 1)
    (h : Flows g 0 a b z) (hv : fderiv ℝ dir z v = 0) :
    ‖v‖ ≤ 2 * ‖stretch g a b z v‖ := by
  have hr := h.stretch_radial
  rw [dir_of_freq hf] at hr
  rw [radial_of_fderiv_dir_eq_zero h.ne_start hv, map_smul, hr,
    norm_smul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((radial_norm hf).1.trans (radial_norm h.freq_dflow).2) (norm_nonneg _)

lemma vanishes (hm : 0 < μ) {x C : ℝ} (h : ∀ t : ℝ, 1 ≤ t → x ≤ C * exp (-(μ*t))) : x ≤ 0 := by
  have hm' : Tendsto (fun t => exp (-(μ*t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hm)
  have hh := ge_of_tendsto (hm'.const_mul C) ((eventually_ge_atTop 1).mono h)
  simpa only [mul_zero] using hh

lemma vanishes_gap {x C : ℝ} (hgap : r < μ)
    (h : ∀ t : ℝ, 1 ≤ t → x ≤ C * exp (r*t) * exp (-(μ*t))) : x ≤ 0 := by
  refine vanishes (C := C) (sub_pos.mpr hgap) fun t ht => ?_
  rw [sub_mul, neg_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← mul_assoc]
  exact h t ht

lemma clm_bound {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : ℝ} {M : E →L[ℝ] F} {x : E}
    (hm : ‖M‖ ≤ A) (hx : ‖x‖ ≤ B) : ‖M x‖ ≤ A * B :=
  (M.le_opNorm x).trans (mul_le_mul hm hx (norm_nonneg _) ((norm_nonneg _).trans hm))

namespace Base
variable (H : Base s g h)
include H

/-- Stretch on conic tangents has controlled projection to direction space. -/
lemma tangent_angle_bound (hw : HorGrowth s g h μ) :
    ∃ C > (0 : ℝ), ∀ a b z v, Point s g h a z → nu s h a z v = 0 →
      ‖fderiv ℝ dir (dflow g a b z) (stretch g a b z v)‖ ≤
        C * (exp (μ * |b-a|) * ‖v‖) := by
  obtain ⟨A, ha, hA⟩ := H.turn_bound
  obtain ⟨B, hb, hB⟩ := H.lift_bound
  obtain ⟨C, hc, hC⟩ := rate_bound hw
  refine ⟨B*C*A, by positivity, fun a b z v p hv => ?_⟩
  rw [p.stretch_tangent_dir b hv]
  exact (clm_bound (hB b _ (p.move b).az_mem)
    (clm_bound (hC a b _ p.az_mem)
      (clm_bound (hA a z p).1 (le_refl ‖v‖)))).trans (by apply le_of_eq; ring)

end Base

lemma abs_bwd (e : Side) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |b - bwd e b t| = t :=
  (abs_dur ((dur_bwd e b t).symm ▸ ht)).trans (dur_bwd e b t)

/-- Decays at rate μ **backwards**, with constant normalized to one. -/
private def Decay (g : GField) (e : Side) (μ b : ℝ) (y w : Phase 3) :=
  ∀ t, 1 ≤ t → ‖stretch g b (bwd e b t) y w‖ ≤ exp (-(μ*t))

private lemma Point.tangent_no_decay {b y w e} (p : Point s g h b y)
    (hw : HorGrowth s g h μ) (hm : 0 < μ)
    (hd : Decay g e μ b y w) (ht : nu s h b y w = 0) : w = 0 := by
  obtain ⟨r, hr, hw'⟩ := lower_rate hw hm
  obtain ⟨C, hC, hc⟩ := p.toBase.tangent_angle_bound hw'
  have hrad : fderiv ℝ dir y w = 0 := by
    refine norm_le_zero_iff.mp (vanishes_gap (C := C) hr.2 fun t h => ?_)
    have hx := hc _ b _ _ (p.move (bwd e b t)) (p.stretch_tangent _ ht)
    rw [(p.seg _).flows.stretch_symm, (p.seg _).flows.dflow_symm,
      dir_of_freq p.unit, abs_bwd e b (zero_le_one.trans h)] at hx
    rw [← mul_assoc] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (hd t h) (by positivity))
  refine norm_le_zero_iff.mp (vanishes (C := 2) hm fun t h => ?_)
  exact (stretch_radial_bound p.unit (p.seg (bwd e b t)).flows hrad).trans
    (mul_le_mul_of_nonneg_left (hd t h) (by norm_num))

namespace Base
variable (H : Base s g h)
include H

/-- First-crossing principle for growth. In trying to get the exponential
bound with prefactor `big`, it suffices to prove rigidity of endpoints
in the limit: after unlimited time, if the transported vector (rescaled)
has an endpoint limit which decays at rate μ backwards, it is zero. -/
private lemma crossing (e : Side) (hm : 0 < μ) (a : ℋ ℝ) (z v : ℋ (Phase 3))
    (rigid : ∀ (b : ℋ ℝ), Ev (Segment g a b z (tube 1)) → Long (dur e a b) →
      ∀ {B : ℋ ℝ} {b₀ : ℝ} {y : Phase 3} {d : ℋ ℝ} {w : Phase 3},
        Sync s g h B → Cv (b-B) b₀ → Cv (dflow g a b z) y →
        Cv (d • stretch g a b z v) w → Decay g e μ b₀ y w → w = 0) :
    Ev (∀ b, 0 ≤ dur e a b → Segment g a b z (tube 1) →
      ‖stretch g a b z v‖ ≤ big * exp (μ * dur e a b) * ‖v‖) := by
  refine dur_induct ?_ ?_
  · intro b hb r hr
    apply Ev.imp_iff.mpr; intro hs
    obtain ⟨B, a₀, sync, ha⟩ := H.anchor a
    have hz : Ev (dir z ∈ disk) :=
      hs.mono fun h => ⟨h.start, freq_dir h.flows.ne_start⟩
    obtain ⟨z₀, hz₀, hc⟩ := exists_cv_mem disk_compact hz
    have hv := big_bound (sync.stretch_cv ha (cv_later ha hr) hc
      (ne_of_freq_eq hz₀.2) (hs.mono fun h => h.to_dir)).norm
    evt [hb, hs, hv]
    rw [hs.flows.stretch_dir] at hv
    exact clm_bound (hv.trans (le_mul_of_one_le_right big_pos.le
      (Real.one_le_exp (mul_nonneg hm.le hb)))) le_rfl
  intro b hl ih
  apply Ev.imp_iff.mpr; intro hs
  by_contra h
  -- Unlimited duration and violation; end vector has positive norm.
  -- Normalize it using `d` to get a unit-vector limit.
  have hi := (Ev.not_iff.mpr h).mono fun h => lt_of_not_ge h
  have hp : Ev (0 < ‖stretch g a b z v‖) := by
    evt [hi]
    exact lt_of_le_of_lt (mul_nonneg (mul_nonneg big_pos.le (Real.exp_pos _).le) (norm_nonneg _)) hi
  let d : ℋ ℝ := ‖stretch g a b z v‖⁻¹
  have hu : Ev (d • stretch g a b z v ∈ Metric.sphere 0 1) := by
    evt [hp]
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hp.ne']
  obtain ⟨B, b₀, sync, hb⟩ := H.anchor b
  obtain ⟨y, hym, hy⟩ := exists_cv_mem disk_compact (hs.mono disk_end)
  obtain ⟨w, hw, cw⟩ := exists_cv_mem (isCompact_sphere ..) hu
  suffices w = 0 by rw [this, mem_sphere_zero_iff_norm, norm_zero] at hw; exact zero_ne_one hw
  -- Check decay by going back an arbitrary length `t ≥ 1`.
  -- The growth bound holds up to that earlier point, but not up to `b`.
  refine rigid b hs hl sync hb hy cw ?_
  intro t ht
  have hr : Ev (bwd e b t ∈ uIcc a b) := (hl t).mono (bwd_mem (zero_le_one.trans ht))
  have hc : Ev (Segment g b (bwd e b t) (dflow g a b z) (tube 1)) := by
    evt [hs, hr]; exact hs.dchange (hs.mono hr)
  have hcv := sync.stretch_cv hb (cv_bwd e hb cv_const) hy (ne_of_freq_eq hym.2) hc
  refine le_of_tendsto (hcv.clm_apply cw).norm ?_
  change Ev _
  evt [hs, hr, hc, hp, hi, ih t ht] with hs hr hc hp hi ih
  rw [map_smul, hs.flows.stretch_trans hc.flows, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_le_iff₀ hp,
    Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rw [← dur_add e a (bwd e b t), dur_bwd, mul_add, Real.exp_add,
    ← mul_assoc, mul_right_comm] at hi
  exact (mul_le_mul_of_nonneg_right (ih (hs.mono hr)) (Real.exp_pos _).le).trans hi.le

lemma tangent_growth (hw : HorGrowth s g h μ) (hm : 0 < μ) :
    ∃ C > (0 : ℝ), ∀ a b z v, Point s g h a z → nu s h a z v = 0 →
      ‖stretch g a b z v‖ ≤ C * exp (μ * |b-a|) * ‖v‖ := by
  apply big_test
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro a b z v p hv
  have h (e : Side) := H.crossing e hm a z v (by
    intro b _ _ B b₀ y d w sync hb hy cw hd
    have p₀ := sync.point_limit hb hy (p.mono fun p => p.move b)
    refine p₀.tangent_no_decay hw hm hd ?_
    have cv := (sync.nu_cv hb hy p₀.ne p₀.snd_ne).clm_apply cw
    refine tendsto_nhds_unique (cv.congr_ev ?_) cv_const
    evt [p, hv]; rw [map_smul, p.stretch_tangent b hv, smul_zero])
  evt [h .inner, h .outer, p] with hi ho p
  rcases le_total (b-a) 0 with hn | hp
  · have hd : 0 ≤ dur .inner a b := by rwa [dur, Side.sign, neg_mul, one_mul, neg_nonneg]
    rw [abs_dur hd]; exact hi b hd (p.seg b)
  · have hd : 0 ≤ dur .outer a b := by rwa [dur, Side.sign, one_mul]
    rw [abs_dur hd]; exact ho b hd (p.seg b)

/-- Normal bound with the precise frequency-factor dependence. -/
lemma normal_stretch (hw : HorGrowth s g h μ) (hm : 0 < μ) :
    ∃ C > (0 : ℝ), ∀ a b z, Point s g h a z → ∀ v,
      factor g a b z * ‖nu s h b (dflow g a b z) (stretch g a b z v)‖ ≤
        C * exp (μ * |b-a|) * ‖v‖ := by
  obtain ⟨A, hA, ha⟩ := H.turn_bound
  obtain ⟨B, hB, hb⟩ := H.tangent_growth hw hm
  obtain ⟨K, hK, hk⟩ := omega_dual_bound 3
  refine ⟨K*A*B, by positivity, fun a b z p v => ?_⟩
  refine (hk _ (B * exp (μ * |b-a|)) (by positivity) _ _ _
    (p.seg b).flows.stretch_adjoint ?_ v).trans ?_
  · intro w hw
    rw [abs_sub_comm]
    exact hb _ _ _ _ (p.move b) ((p.move b).nu_lagrangian _ hw)
  · rw [mul_assoc _ B]
    exact inflate (mul_le_mul_of_nonneg_left (ha _ _ (p.move b)).2 hK.le)
      (by positivity) (norm_nonneg _)

lemma normal_dflow (hw : HorGrowth s g h μ) (hm : 0 < μ) :
    ∃ C > (0 : ℝ), ∀ a b z, Point s g h a z → ∀ v,
      factor g a b z * ‖nu s h b (dflow g a b z) (fderiv ℝ (dflow g a b) z v)‖ ≤
        C * exp (μ * |b-a|) * ‖v‖ := by
  obtain ⟨C, hC, hc⟩ := H.normal_stretch hw hm
  refine ⟨C, hC, fun a b z p v => ?_⟩
  rw [((p.seg b).flows.stretch_unit p.unit v).1, (p.move b).nu_dir]
  exact hc _ _ _ p _

end Base

/-! ## Full growth -/

lemma gain_exp {u C t f : ℝ} (hf : 0 < f) (ht : 0 ≤ t)
    (hu : r ≤ u) (h : u*t-C ≤ Real.log f) :
    exp (r*t) ≤ exp C * f := by
  rw [sub_le_iff_le_add'] at h
  calc
    _ ≤ exp (C + Real.log f) := Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right hu ht).trans h)
    _ = _ := by rw [Real.exp_add, Real.exp_log hf]

lemma point_gain (hr : HorGain s g h r) :
    ∃ C > (0 : ℝ), ∀ a b z, Point s g h a z → 0 ≤ dur s a b →
      exp (r * |b-a|) ≤ C * factor g a b z := by
  obtain ⟨u, hu, C, h⟩ := hr
  refine ⟨exp C, Real.exp_pos _, fun a b z p hd => ?_⟩
  have h := h a b hd _ p.az_mem
  rw [p.lift] at h
  exact gain_exp (p.seg b).flows.factor_pos (abs_nonneg _) hu.le h

section

variable (H : IsAttractor k s g h)
include H

lemma gain_zero : HorGain s g h 0 := by
  obtain ⟨_, hu, _, hr⟩ := H.bunched
  exact hr.mono (mul_pos (bunch_pos _) hu).le

private lemma no_decay {b y w} (hw : HorGrowth s g h μ) (hm : 0 < μ)
    (p : Point s g h b y) (hdec : Decay g s μ b y w) : w = 0 := by
  apply p.tangent_no_decay hw hm hdec
  obtain ⟨r, hr, hw'⟩ := lower_rate hw hm
  obtain ⟨A, hA, ha⟩ := point_gain (gain_zero H)
  obtain ⟨C, hC, hc⟩ := p.toBase.normal_stretch hw' hr.1
  refine norm_le_zero_iff.mp (vanishes_gap (C := A*C) hr.2 fun t ht => ?_)
  have h := hc _ b _ (p.move (bwd s b t)) (stretch g b (bwd s b t) y w)
  rw [abs_bwd s b (zero_le_one.trans ht), (p.seg _).flows.stretch_symm, (p.seg _).flows.dflow_symm,
    dir_of_freq p.unit] at h
  have hq := ha _ b _ (p.move (bwd s b t)) (by rw [dur_bwd]; exact zero_le_one.trans ht)
  rw [zero_mul, Real.exp_zero] at hq
  refine (le_mul_of_one_le_left (norm_nonneg _) hq).trans ?_
  rw [mul_assoc, mul_assoc A C, mul_assoc A]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) hA.le
  exact mul_le_mul_of_nonneg_left (hdec t ht) (by positivity)

lemma stretch_forward (hw : HorGrowth s g h μ) (hm : 0 < μ) :
    ∃ C > (0 : ℝ), ∀ a b z, Segment g a b z (tube 1) → 0 ≤ dur s a b →
      ∀ v, ‖stretch g a b z v‖ ≤ C * exp (μ * |b-a|) * ‖v‖ := by
  apply big_test
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro a b z hs hd v
  have h := H.hbase.crossing s hm a z v (by
    intro b hs hl B b₀ y d w sync hb hy _ hdec
    exact no_decay H hw hm ⟨H.hbase, enter sync.ray sync.hor H.attracts hs hl hb hy⟩ hdec)
  evt [h, hs, hd]
  rw [abs_dur hd]; exact h b hd hs

/-- Frequency weight loss in backward growth bounds. -/
def loss (s : Side) (g : GField) (a b : ℝ) (z : Phase 3) : ℝ :=
  if 0 ≤ dur s a b then 1 else (factor g a b z)⁻¹

omit H in
lemma loss_pos {a b z} (hs : Segment g a b z (tube 1)) :
    0 < loss s g a b z := by
  unfold loss
  split
  · exact zero_lt_one
  · exact inv_pos.mpr hs.flows.factor_pos

lemma stretch_op (hw : HorGrowth s g h μ) (hm : 0 < μ) :
    ∃ C > (0 : ℝ), ∀ a b z, Segment g a b z (tube 1) →
      ‖stretch g a b z‖ ≤ C * exp (μ * |b-a|) * loss s g a b z := by
  obtain ⟨A, hA, ha⟩ := stretch_forward H hw hm
  obtain ⟨K, _, hk⟩ := omega_dual_bound 3
  let D := K * ‖ContinuousLinearMap.id ℝ (Phase 3)‖ * A
  refine ⟨max A D, hA.trans_le (le_max_left ..), fun a b z hs => ?_⟩
  have hp := loss_pos (s := s) hs
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  unfold loss
  split_ifs with hd
  · rw [mul_one]
    refine (ha _ _ _ hs hd v).trans ?_
    exact inflate (le_max_left ..) (Real.exp_pos _).le (norm_nonneg _)
  · have hd' : 0 ≤ dur s b a := by
      have hd := (not_le.mp hd).le
      unfold dur at hd ⊢
      rwa [← neg_sub b, mul_neg, neg_nonneg]
    rw [mul_right_comm _ _ ‖v‖, ← div_eq_mul_inv, le_div_iff₀' hs.flows.factor_pos]
    have h := hk _ (A * exp (μ * |a-b|)) (by positivity) _ _
      (ContinuousLinearMap.id ℝ _) hs.flows.stretch_adjoint
      (fun w _ => ha _ _ _ hs.dsymm hd' w) v
    rw [ContinuousLinearMap.id_apply, abs_sub_comm, ← mul_assoc _ A] at h
    refine h.trans ?_
    exact inflate (le_max_right ..) (Real.exp_pos _).le (norm_nonneg _)

end

/-! ## First-order growth consequences -/

lemma snd_dot_bound {z : Phase 3} (hf : freq z = 1) (v : Phase 3) :
    ‖z.2 ⬝ᵥ v.2‖ ≤ 2 * ‖v‖ := by
  rw [Real.norm_eq_abs]
  refine (abs_dot_le _ _).trans ?_
  rw [show len z.2 = 1 from hf, one_mul]
  exact (len_le_double v.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) (by norm_num))

lemma stretch_lower {a b z} (hs : Segment g a b z (tube 1)) :
    1 ≤ 2 * ‖stretch g a b z‖ := by
  refine (radial_norm hs.flows.freq_dflow).2.trans ?_
  rw [← hs.flows.stretch_radial]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (ContinuousLinearMap.le_opNorm ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) (radial_norm (freq_dir hs.flows.ne_start)).1)

namespace Base

variable (H : Base s g h)
include H

private lemma rhs_dir_bound :
    ∃ K > (0 : ℝ), ∀ a z, z ∈ disk → ‖rhs g 0 a z‖ ≤ K ∧ ‖fderiv ℝ dir z‖ ≤ K := by
  apply big_test
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro a z hz
  obtain ⟨B, a₀, H', ha⟩ := H.anchor a
  obtain ⟨z₀, hz₀, hz⟩ := exists_cv_mem disk_compact hz
  have hn := ne_of_freq_eq hz₀.2
  have hg : Ray.Good g 0 a₀ z₀ := good_null.mpr ⟨H.good.good _ hz₀.1, hn⟩
  have hr : Cv (rhs g 0 a z) (rhs g 0 a₀ z₀) := by
    refine (Cv.post (ha.prodMk_nhds hz) hg.reg_rhs.continuousAt).congr_ev ?_
    evt [H'.pg] with hp
    change rhs g 0 (a-B) z = _
    simpa only [sub_add_cancel] using congrFun (hp.rhs (a-B)).symm z
  exact (big_bound hr.norm).and
    (big_bound ((CvJet.fixed (dir_reg hn) hz).fderiv_cv le_top).norm)

/-- Log frequency derivative along the lifted horizon. -/
lemma log_growth (hw : HorGrowth s g h μ) (hm : 0 < μ) :
    ∃ C > (0 : ℝ), ∀ (a b : ℝ), ∀ θ ∈ shell 3,
      ‖fderiv ℝ (fun x => Real.log (factor g a b (horLift s h a x))) θ‖ ≤
        C * exp (μ * |b-a|) := by
  obtain ⟨A, hA, ha⟩ := H.tangent_growth hw hm
  obtain ⟨B, hB, hb⟩ := H.lift_bound
  refine ⟨2*A*B, by positivity, fun a b θ ht => ?_⟩
  have hn := ne_zero_of_mem_shell ht
  have p := H.point a hn
  have hf := (p.seg b).flows
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  let w := fderiv ℝ (horLift s h a) θ v
  have hw : (horLift s h a θ).2 ⬝ᵥ w.2 = 0 := by
    have he := fderiv_dir_tangent p.snd_ne w
    rw [dir_of_freq p.unit, show fderiv ℝ dir _ w = w from H.dir_tangent a hn v] at he
    exact he
  have hc := fderiv_chain hf.log_factor_reg.right.right.diff1 (H.lift_reg a hn).diff1 v
  change fderiv ℝ (fun x => Real.log (factor g a b (horLift s h a x))) θ v =
    fderiv ℝ (fun z => Real.log (factor g a b z)) _ w at hc
  rw [hc, (hf.stretch_unit p.unit w).2, hw, sub_zero]
  refine (snd_dot_bound hf.freq_dflow _).trans ?_
  calc
    _ ≤ 2 * (A * exp (μ * |b-a|) * ‖w‖) :=
      mul_le_mul_of_nonneg_left (ha _ _ _ w p (H.nu_tangent a hn v)) (by norm_num)
    _ ≤ 2 * (A * exp (μ * |b-a|) * (B * ‖v‖)) := by
      gcongr; exact clm_bound (hb a θ ht) le_rfl
    _ = _ := by ring

private lemma total_vs_stretch {α : ℝ} (hα : 0 < α) :
    ∃ C > (0 : ℝ), ∀ a b z, α ≤ freq z → Segment g a b z (tube 1) →
     ∀ u : ℝ × ℝ × Phase 3,
      ‖fderiv ℝ (fun p => dflow g p.1 p.2.1 p.2.2) (a, b, z) u‖ ≤ C * ‖stretch g a b z‖ * ‖u‖ ∧
      ‖fderiv ℝ (fun p => Real.log (factor g p.1 p.2.1 p.2.2)) (a, b, z) u‖ ≤
        C * ‖stretch g a b z‖ * ‖u‖ := by
  obtain ⟨K, hK, hk⟩ := H.rhs_dir_bound
  have hd : ∃ D > (0 : ℝ), ∀ t ∈ Icc 0 α⁻¹, ‖dilL (n := 3) t‖ ≤ D := by
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := 0) (b := α⁻¹)).exists_bound_of_continuousOn
      (continuous_dilL (n := 3)).continuousOn
    exact ⟨max D 1, zero_lt_one.trans_le (le_max_right ..),
      fun _ ht => (hD _ ht).trans (le_max_left ..)⟩
  obtain ⟨D, hD, hd⟩ := hd
  -- Bound the `v₀` and `w` of `stretch_all` directly. Absorb
  -- flow-independent terms too since `1 ≤ 2*‖stretch‖`.
  let B := 2*K+(D+K)
  refine ⟨max (K*B) (2*B+4*D), by unfold B; positivity, ?_⟩
  intro a b z hz hs u
  let x := dir z
  let y := dflow g a b z
  let v := dil (freq z)⁻¹ u.2.2
  let M := stretch g a b z
  let w := u.2.1 • rhs g 0 b y + M (v - u.1 • rhs g 0 a x)
  have hx : x ∈ disk := ⟨hs.start, freq_dir hs.flows.ne_start⟩
  have hy : y ∈ disk := disk_end hs
  have hm : 1 ≤ 2 * ‖M‖ := stretch_lower hs
  have hv : ‖v‖ ≤ D*‖u‖ :=
    clm_bound (hd (freq z)⁻¹ ⟨inv_nonneg.mpr (hα.le.trans hz),
        (inv_le_inv₀ (hα.trans_le hz) hα).mpr hz⟩)
      ((norm_snd_le u.2).trans (norm_snd_le u))
  have hw : ‖w‖ ≤ B * ‖M‖ * ‖u‖ := by
    refine (norm_add_le ..).trans ?_
    rw [norm_smul]
    calc
      _ ≤ ‖u‖ * K + ‖M‖ * (D*‖u‖ + ‖u‖ * K) := by
        refine add_le_add (mul_le_mul ((norm_fst_le _).trans (norm_snd_le _)) (hk b y hy).1
          (norm_nonneg _) (norm_nonneg _)) (clm_bound le_rfl ((norm_sub_le ..).trans ?_))
        rw [norm_smul]
        exact add_le_add hv (mul_le_mul (norm_fst_le _) (hk a x hx).1 (norm_nonneg _) (norm_nonneg _))
      _ ≤ (2*‖M‖) * (‖u‖ * K) + ‖M‖ * (D*‖u‖ + ‖u‖ * K) :=
        add_le_add (le_mul_of_one_le_left (by positivity) hm) le_rfl
      _ = _ := by unfold B; ring
  obtain ⟨he₁, he₂⟩ := hs.flows.stretch_all u.1 u.2.1 u.2.2
  simp only [Prod.mk.eta] at he₁ he₂
  rw [he₁, he₂]
  constructor
  · refine (clm_bound (hk b y hy).2 hw).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact inflate (le_max_left ..) (norm_nonneg _) (norm_nonneg _)
  · refine (norm_sub_le ..).trans ?_
    calc
      _ ≤ 2 * ‖w‖ + 2 * ‖v‖ := add_le_add (snd_dot_bound hy.2 w) (snd_dot_bound hx.2 v)
      _ ≤ 2 * (B * ‖M‖ * ‖u‖) + 2 * ((2*‖M‖) * (D*‖u‖)) := by
        rw [← mul_add, ← mul_add]
        refine mul_le_mul_of_nonneg_left (add_le_add hw ?_) (by norm_num)
        exact hv.trans (le_mul_of_one_le_left (by positivity) hm)
      _ = (2*B+4*D) * ‖M‖ * ‖u‖ := by ring
      _ ≤ _ := inflate (le_max_right ..) (norm_nonneg _) (norm_nonneg _)

end Base

private lemma norm_partial {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ × E → F} {a b : ℝ} {z : E}
    (hf : CAt 1 f (a, b, z)) :
    ‖fderiv ℝ (fun x => f (a, b, x)) z‖ ≤ ‖fderiv ℝ f (a, b, z)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have h := (fderiv_right hf.right.diff1 v).trans (fderiv_right hf.diff1 (0, v))
  rw [h]
  exact clm_bound le_rfl (by simp [Prod.norm_mk])

/-- Total first derivative bounds, forward and backward. -/
lemma first_growth (H : IsAttractor k s g h)
    (hw : HorGrowth s g h μ) (hm : 0 < μ) {α : ℝ} (hα : 0 < α) :
    ∃ C > (0 : ℝ), ∀ a b z,
      α ≤ freq z → Segment g a b z (tube 1) →
      ‖fderiv ℝ (dflow g a b) z‖ +
        ‖fderiv ℝ (fun x => Real.log (factor g a b x)) z‖ +
        ‖fderiv ℝ (fun p => dflow g p.1 p.2.1 p.2.2) (a, b, z)‖ +
        ‖fderiv ℝ (fun p => Real.log (factor g p.1 p.2.1 p.2.2)) (a, b, z)‖ ≤
        C * exp (μ * |b-a|) * loss s g a b z := by
  obtain ⟨A, hA, ha⟩ := stretch_op H hw hm
  obtain ⟨B, hB, hb⟩ := H.hbase.total_vs_stretch hα
  refine ⟨4*B*A, by positivity, fun a b z hz hs => ?_⟩
  have hp : 0 ≤ B * ‖stretch g a b z‖ := by positivity
  have hd := ContinuousLinearMap.opNorm_le_bound _ hp fun u => (hb a b z hz hs u).1
  have hl := ContinuousLinearMap.opNorm_le_bound _ hp fun u => (hb a b z hz hs u).2
  have hd' := (norm_partial hs.flows.dreg).trans hd
  have hl' := (norm_partial hs.flows.log_factor_reg).trans hl
  refine (add_le_add (add_le_add (add_le_add hd' hl') hd) hl).trans ?_
  calc
    _ = 4 * B * ‖stretch g a b z‖ := by ring
    _ ≤ 4 * B * (A * exp (μ * |b-a|) * loss s g a b z) :=
      mul_le_mul_of_nonneg_left (ha _ _ _ hs) (by positivity)
    _ = _ := by ring

/-! ## Displacement from the invariant lift

Use the normal bound on sufficiently long steps ending late.
Compactness (after periodic recentering) and the mean value estimate
give the requisite nonlinear contraction from its linear version. -/

lemma cv_lipschitz {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type} [Axes E ι] [Fintype ι]
    {x y : ℋ E} {z₀ : E} {f : ℋ (E → F)} {f₀ : E → F}
    {k : ℋ ℝ} {k₀ : ℝ}
    (hf : ∀ z : ℋ E, Cv z z₀ → CvJet 1 f z f₀ z₀)
    (hk : Cv k k₀) (hb : ‖fderiv ℝ f₀ z₀‖ < k₀)
    (hx : Cv x z₀) (hy : Cv y z₀) :
    Ev (‖f y - f x‖ ≤ k * ‖y-x‖) := by
  have hm : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ k) := by
    simp only [Ev.forall_iff, Ev.imp_iff, Ev.and_iff]
    intro z hz
    have hj := hf z (cv_segment hx hy hz)
    exact ⟨(hj.uc.ev_one le_rfl).mono fun h => h.diff1,
      ((hj.fderiv_cv le_rfl).norm.eventually_lt hk hb).mono fun _ h => h.le⟩
  evt [hm]
  exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (fun z h => (hm z h).1) (fun z h => (hm z h).2)
    (left_mem_segment ..) (right_mem_segment ..)

lemma pick_time {μ r : ℝ} (hg : r < μ) (C : ℝ) :
    ∃ t : ℝ, 1 ≤ t ∧ C * exp (r*t) < exp (μ*t) := by
  have h : Tendsto (fun t => exp ((μ-r)*t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hg))
  obtain ⟨t, ht, hc⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (h.eventually (eventually_gt_atTop C))).exists
  exact ⟨t, ht, by simpa only [sub_mul, Real.exp_sub, lt_div_iff₀ (Real.exp_pos _)] using hc⟩

/-- Same-angle projection, corresponding to `project`. -/
def snap (s : Side) (h : Horizon) (a : ℝ) (z : Phase 3) :=
  horLift s h a (az z)

/-- Displacement in direction space (projects out frequency), for `Horizon.Thread`. -/
def offset (s : Side) (h : Horizon) (a : ℝ) (z : Phase 3) :=
  dir z - snap s h a z

namespace Point
variable {a : ℝ} {z : Phase 3} (p : Point s g h a z)
include p

lemma offset_diff : HasFDerivAt (offset s h a) (nu s h a z) z := by
  have hj := (p.toBase.lift_reg a p.az_ne).diff1.hasFDerivAt
  exact (diff_dir p.snd_ne).hasFDerivAt.sub (hj.comp z (az_diff p.ne))

lemma len_range : len z.1 ∈ Ioo 0.24 0.26 := by
  rw [← p.lift]
  exact p.hor.len_lift (mem_univ _) p.az_ne

lemma ball_mem : ball 1 ∈ 𝓝 z.1 := by
  rw [← mem_interior_iff_mem_nhds, ball_interior]
  exact p.len_range.2.trans (by norm_num)
end Point

lemma norm_disk {z : Phase 3} (hm : z ∈ disk) : ‖z‖ ≤ 1 :=
  max_le ((norm_le_len _).trans hm.1) (norm_le_one_of_mem_shell hm.2)

lemma Base.norm_lift (H : Base s g h) (a : ℝ) (θ : X 3) : ‖horLift s h a θ‖ ≤ 1 := by
  by_cases hn : θ = 0
  · subst θ
    have ha (v : X 3) : ‖ang v‖ ≤ 1 := by
      by_cases hn : v = 0
      · rw [hn, ang_zero, norm_zero]; exact zero_le_one
      · exact norm_le_one_of_mem_shell (ang_mem hn)
    simp only [horLift, horPos, ang_zero, smul_zero, Prod.norm_mk, norm_zero]
    exact max_le zero_le_one (ha _)
  · have p := H.point a hn
    exact norm_disk ⟨(p.seg a).start, p.unit⟩

section
variable {a b B : ℋ ℝ} {a₀ b₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3}

/-- A window whose starting point limits to the graph. -/
structure AtGraph (s : Side) (g : GField) (h : Horizon) (B a : ℋ ℝ) (z : ℋ (Phase 3))
    (a₀ : ℝ) (z₀ : Phase 3) : Prop extends Sync s g h B where
  time : Cv (a-B) a₀
  cv : Cv z z₀
  graph : Point s g h a₀ z₀

lemma late (H : IsAttractor k s g h) (hs : Ev (Segment g a b z (tube 1)))
    (hl : Long (dur s a b)) :
    ∃ B : ℋ ℝ, ∃ b₀ y, AtGraph s g h B b (dflow g a b z) b₀ y := by
  obtain ⟨B, b₀, sync, hb⟩ := H.hbase.anchor b
  obtain ⟨y, _, hy⟩ := exists_cv_mem disk_compact (hs.mono disk_end)
  exact ⟨B, b₀, y, sync, hb, hy, H.hbase, enter sync.ray sync.hor H.attracts hs hl hb hy⟩

namespace AtGraph

variable (P : AtGraph s g h B a z a₀ z₀)
include P

lemma replace {z' : ℋ (Phase 3)} (hc : Cv z' z₀) :
    AtGraph s g h B a z' a₀ z₀ := { P with cv := hc }

lemma pos_ne : Ev (z.1 ≠ 0) := P.cv.fst_nhds.eventually (eventually_ne_nhds P.graph.ne)

lemma snap_point : Ev (Point s g h a (snap s h a z)) :=
  P.pos_ne.mono fun hn => P.toBase.point a (ne_zero_of_mem_shell (ang_mem hn))

lemma snapJet : CvJet 1 (snap s h a) z (snap s h a₀) z₀ := by
  have haz : CAt 1 az z₀ := (contDiffAt_ang P.graph.ne).comp z₀ contDiffAt_fst
  have hj := CvJet.fixed haz P.cv
  exact (P.toSync.liftJet P.time hj.val P.graph.az_ne).comp hj

lemma snap_cv : Cv (snap s h a z) z₀ := by
  have he : snap s h a₀ z₀ = z₀ := P.graph.lift
  simpa only [he] using P.snapJet.val

lemma segment (hd : Ev (0 ≤ dur s a b)) : Ev (Segment g a b z (tube 1)) := by
  have hn : Ev (z.2 ≠ 0) := P.cv.snd_nhds.eventually (eventually_ne_nhds P.graph.snd_ne)
  have hx : Ev (z.1 ∈ ball 1) := P.cv.fst_nhds P.graph.ball_mem
  evt [hn, hx, hd]
  exact P.good.segment le_rfl hn hx hd

variable (hb : Cv (b-B) b₀) (hd : Ev (0 ≤ dur s a b))
include hb hd

lemma dflowJet : CvJet 1 (dflow g a b) z (dflow g a₀ b₀) z₀ :=
  (MetCmp.segment (k := 1) P.toSync.met (Ev.const_iff.mpr P.good) P.good
    P.time hb P.cv P.graph.snd_ne (P.segment hd)).2.2.1.right.right

lemma factor_cv : Cv (factor g a b z) (factor g a₀ b₀ z₀) :=
  (P.toSync.ray.segment_full P.time hb P.cv P.graph.snd_ne (P.segment hd)).2.2.2

lemma move : AtGraph s g h B b (dflow g a b z) b₀ (dflow g a₀ b₀ z₀) :=
  ⟨P.toSync, hb, (P.dflowJet hb hd).val, P.graph.move b₀⟩

end AtGraph
end

section
variable {a b : ℋ ℝ} {z : ℋ (Phase 3)}

lemma Long.bwd (h : Long (dur s a b)) (T : ℝ) :
    Long (dur s a (bwd s b T)) := by
  intro R
  evt [h (R+T)] with h
  rwa [← dur_add s a (Hor.bwd s b T), dur_bwd, add_le_add_iff_right] at h

end

/-! ### The residual estimate

Use any projection to the lift which is regular near the lift. The
`residue` after flowing kills graph tangents upon differentiation, so we
can see its contraction directly from the normal estimate. We bound
both the residue (it vanishes along generators) and the flow derivative
on vectors killed by the differential of the projection at each step.

First we'll use this for the same-angle projection, on points only
(via `point_decay`). Later, once we have a regular asymptotic label,
we'll run it again on the projection that respects the labeling. Then
we can include all vectors annihilated by the label differential. -/

def residue (R : ℝ → Phase 3 → Phase 3) (a : ℝ) :=
  id - R a

/-- Combined measure for the nonlinear and linear problems. -/
def bill (R : ℝ → Phase 3 → Phase 3) (K a : ℝ) (z v : Phase 3) :=
  K * ‖residue R a z‖ + ‖v‖

/-- Projection for the residual estimate. `near` expresses uniform regularity
and exact projection to the lift, needed only infinitesimally near the lift. -/
structure Retraction (s : Side) (g : GField) (h : Horizon) (R : ℝ → Phase 3 → Phase 3) : Prop where
  fixes : ∀ {a z}, Point s g h a z → R a z = z
  bound : ∀ a, ∀ z ∈ disk, ‖R a z‖ ≤ 1
  near : ∀ {B a : ℋ ℝ} {z : ℋ (Phase 3)} {a₀ z₀}, AtGraph s g h B a z a₀ z₀ →
    Ev (Point s g h a (R a z)) ∧ CvJet 1 (R a) z (R a₀) z₀

namespace Retraction

variable {R : ℝ → Phase 3 → Phase 3} (ret : Retraction s g h R)
include ret

lemma zero {a : ℝ} {z : Phase 3} (p : Point s g h a z) : residue R a z = 0 :=
  sub_eq_zero.mpr (ret.fixes p).symm

lemma jet {B a : ℋ ℝ} {z : ℋ (Phase 3)} {a₀ : ℝ} {z₀ : Phase 3}
    (P : AtGraph s g h B a z a₀ z₀) :
    CvJet 1 (residue R a) z (residue R a₀) z₀ :=
  (CvJet.fixed contDiffAt_id P.cv).sub (ret.near P).2

lemma uniform (H : Base s g h) :
    ∃ A > (0 : ℝ), ∀ a z, Point s g h a z →
      DifferentiableAt ℝ (residue R a) z ∧ ‖fderiv ℝ (residue R a) z‖ ≤ A := by
  apply big_test
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro a z p
  obtain ⟨B, a₀, sync, ha⟩ := H.anchor a
  obtain ⟨z₀, _, hz⟩ := exists_cv_mem disk_compact
    (x := z) (p.mono fun p => ⟨(p.seg a).start, p.unit⟩)
  have j := ret.jet ⟨sync, ha, hz, sync.point_limit ha hz p⟩
  exact ((j.uc.ev_one le_rfl).mono (fun h => h.diff1)).and
    (big_bound (j.fderiv_cv le_rfl).norm)

lemma normal {a : ℝ} {z v : Phase 3} (p : Point s g h a z)
    (d : DifferentiableAt ℝ (residue R a) z) (hv : fderiv ℝ dir z v = v) :
    fderiv ℝ (residue R a) z (nu s h a z v) = fderiv ℝ (residue R a) z v := by
  have e : (fun θ => residue R a (horLift s h a θ)) =ᶠ[𝓝 (az z)] fun _ => 0 :=
    (eventually_ne_nhds p.az_ne).mono fun _ hn => ret.zero (p.toBase.point _ hn)
  rw [← p.lift] at d
  have q := fderiv_chain d (p.toBase.lift_reg _ p.az_ne).diff1 (turn z v)
  rw [p.lift, e.fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_apply] at q
  rw [nu, sub_apply, hv, map_sub, project, ContinuousLinearMap.comp_apply, ← q, sub_zero]

/-- On the graph itself, choose a time seeing residual contraction
uniformly, by the sharp weighted bound on the normal map. -/
lemma block (H : Base s g h) (hw : HorGrowth s g h μ) (hm : 0 < μ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ a b z, dur s a b = T → Point s g h a z →
      ‖fderiv ℝ (residue R b ∘ dflow g a b) z‖ < exp (μ*T) / factor g a b z := by
  obtain ⟨A, hA, bd⟩ := ret.uniform H
  obtain ⟨r, hr, hwr⟩ := lower_rate hw hm
  obtain ⟨C, hC, hc⟩ := H.normal_dflow hwr hr.1
  obtain ⟨T, hT, ht⟩ := pick_time hr.2 (A*C)
  refine ⟨T, hT, fun a b z he p => ?_⟩
  have hs := p.seg b
  have pos := hs.flows.factor_pos
  have e : |b-a| = T := (abs_dur (zero_le_one.trans (hT.trans he.ge))).trans he
  refine lt_of_le_of_lt ?_ ((div_lt_div_iff_of_pos_right pos).mpr ht)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  obtain ⟨d, low⟩ := bd _ _ (p.move b)
  rw [fderiv_comp _ d hs.flows.diff_dflow,
    ContinuousLinearMap.comp_apply, ← ret.normal (p.move b) d
      (fderiv_dir_of_tangent hs.flows.freq_dflow (hs.flows.ddflow_tangent v))]
  rw [mul_assoc, mul_div_assoc, mul_assoc]
  apply clm_bound low
  rw [div_mul_eq_mul_div, le_div_iff₀' pos]
  simpa only [e] using hc a b z p v

/-- For that time, the contraction step also works near the graph.
Value estimate by comparing to starting at the projected point.
Linear estimate if projected-away at end (unchanged by D-residue). -/
lemma contract (H : Base s g h) (hw : HorGrowth s g h μ) (hm : 0 < μ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {a b B : ℋ ℝ} {a₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3},
      Ev (dur s a b = T) → AtGraph s g h B a z a₀ z₀ →
      Ev (∀ K, 0 ≤ K → ∀ v,
        let w := fderiv ℝ (dflow g a b) z v
        fderiv ℝ (residue R b) (dflow g a b z) w = w →
        factor g a b z * bill R K b (dflow g a b z) w ≤ exp (μ*T) * bill R K a z v) := by
  obtain ⟨T, hT, r⟩ := ret.block H hw hm
  refine ⟨T, hT, ?_⟩
  intro a b B a₀ z z₀ he P
  have hd : Ev (0 ≤ dur s a b) := by evt [he]; rw [he]; exact zero_le_one.trans hT
  let b₀ := fwd s a₀ T
  have hb : Cv (b-B) b₀ := cv_later P.time (cv_const.congr_ev (he.mono Eq.symm))
  have hj (y : ℋ (Phase 3)) (hy : Cv y z₀) :
      CvJet 1 (residue R b ∘ dflow g a b) y
        (residue R b₀ ∘ dflow g a₀ b₀) z₀ :=
    (ret.jet ((P.replace hy).move hb hd)).comp ((P.replace hy).dflowJet hb hd)
  obtain ⟨pt, jr⟩ := ret.near P
  have cs : Cv (R a z) z₀ := by
    simpa only [ret.fixes P.graph] using jr.val
  have ck : Cv (exp (μ*T) / factor g a b z) (exp (μ*T) / factor g a₀ b₀ z₀) :=
    cv_const.div (P.factor_cv hb hd) (P.graph.seg b₀).flows.factor_pos.ne'
  have low := r a₀ b₀ z₀ (dur_fwd ..) P.graph
  have l := cv_lipschitz hj ck low cs P.cv
  have d : Ev (‖fderiv ℝ (residue R b ∘ dflow g a b) z‖ < exp (μ*T) / factor g a b z) :=
    ((hj _ P.cv).fderiv_cv le_rfl).norm.eventually_lt ck low
  evt [P.segment hd, pt, l, d, (ret.jet (P.move hb hd)).uc.ev_one le_rfl] with hs pt l d reg
  intro K hK v w hw
  rw [← le_div_iff₀' hs.flows.factor_pos, ← div_mul_eq_mul_div, bill, bill, mul_add]
  apply add_le_add
  · rw [Function.comp_apply, Function.comp_apply, ret.zero (pt.move b), sub_zero] at l
    rw [mul_left_comm _ K]
    exact mul_le_mul_of_nonneg_left l hK
  · rw [← hw, ← fderiv_chain reg.diff1 hs.flows.diff_dflow]
    exact clm_bound d.le (le_refl ‖v‖)

/-- Estimate both the point residual and the flow derivative, the
latter in a vector unchanged (after flowing) by D-residue on each cut.
The joint bill has a homogeneity parameter K for the size of this vector. -/
lemma decay (H : IsAttractor k s g h) (hw : HorGrowth s g h μ) (hm : 0 < μ) :
    ∃ C > (0 : ℝ), ∀ a z, z.1 ∈ ball 1 → z.2 ≠ 0 →
      ∀ v K, ‖fderiv ℝ dir z v‖ ≤ K →
        (∀ b, Segment g a b z (tube 1) →
          let w := fderiv ℝ (dflow g a b) z v
          fderiv ℝ (residue R b) (dflow g a b z) w = w) →
        ∀ b, 0 ≤ dur s a b →
          factor g a b z * bill R K b (dflow g a b z) (fderiv ℝ (dflow g a b) z v) ≤
            C * K * exp (μ * dur s a b) := by
  obtain ⟨T, hT, step⟩ := ret.contract H.hbase hw hm
  apply big_test
  refine Ev.forall_iff.mpr fun a => Ev.forall_iff.mpr fun z =>
    Ev.imp_iff.mpr fun hx => Ev.imp_iff.mpr fun hn =>
      Ev.forall_iff.mpr fun v => Ev.forall_iff.mpr fun K =>
        Ev.imp_iff.mpr fun hv => Ev.imp_iff.mpr fun invisible => ?_
  have hk : Ev (0 ≤ K) := hv.mono fun h => (norm_nonneg _).trans h
  have seg (b : ℋ ℝ) (hd : Ev (0 ≤ dur s a b)) :
      Ev (Segment g a b z (tube 1)) := by
    evt [hx, hn, hd]
    exact H.good.segment (by decide) hn hx hd
  refine dur_induct ?_ ?_
  · intro b hd r hr
    have hs := seg b hd
    obtain ⟨B, a₀, sync, ha⟩ := H.hbase.anchor a
    obtain ⟨z₀, hz₀, hz⟩ := exists_cv_mem disk_compact (x := dir z)
      (hs.mono fun s => ⟨s.start, freq_dir s.flows.ne_start⟩)
    -- On bounded times we just use boundedness by recentering.
    have cb := cv_later ha hr
    have cf := (sync.ray.segment ha cb hz hs).2.2
    have j := (MetCmp.segment (k := 1) sync.met (Ev.const_iff.mpr sync.good) sync.good
      ha cb hz (ne_zero_of_mem_shell hz₀.2) (hs.mono Segment.to_dir)).2.2.1.right.right
    have low : Ev (factor g a b z * (1+1 + ‖fderiv ℝ (dflow g a b) (dir z)‖) ≤ big) :=
      big_bound (cf.mul (cv_const.add (j.fderiv_cv le_rfl).norm))
    evt [hd, hs, hv, hk, low]
    apply le_trans _ (le_mul_of_one_le_right (mul_nonneg big_pos.le hk)
      (Real.one_le_exp (mul_nonneg hm.le hd)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right low hk)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hs.flows.factor_pos.le
    rw [add_mul, bill, mul_comm K]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right ((norm_sub_le ..).trans
        (add_le_add (norm_disk (disk_end hs)) (ret.bound _ _ (disk_end hs)))) hk
    · rw [← hs.flows.ddflow_dir]; exact clm_bound le_rfl hv
  · intro b hl ih
    specialize ih T hT
    let c : ℋ ℝ := bwd s b T
    have he : Ev (dur s c b = T) := by evt []; exact dur_bwd s b T
    have hb := seg b (hl 0)
    have hc := seg c (hl.bwd T 0)
    have hcb : Ev (Segment g c b (dflow g a c z) (tube 1)) := by
      evt [hc, hb]; exact hc.dchange hb
    obtain ⟨_, _, _, P⟩ := late H hc (hl.bwd T)
    have one := step he P
    evt [hc, hb, hcb, he, hk, ih, invisible, one]
    specialize one K hk (fderiv ℝ (dflow g a c) z v)
    rw [hc.flows.ddflow_trans hcb.flows, hc.flows.dflow_trans hcb.flows] at one
    have hs := one (invisible b hb)
    rw [← hc.flows.factor_trans hcb.flows, mul_comm (factor _ _ b _), mul_assoc]
    refine (mul_le_mul_of_nonneg_left hs hc.flows.factor_pos.le).trans ?_
    rw [mul_left_comm, ← dur_add s a c, he, mul_add, Real.exp_add,
      ← mul_assoc (big * K), mul_comm _ (exp (μ*T))]
    exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le

lemma point_decay (H : IsAttractor k s g h) (hw : HorGrowth s g h μ) (hm : 0 < μ) :
    ∃ C > (0 : ℝ), ∀ a z, z.1 ∈ ball 1 → z.2 ≠ 0 → ∀ b, 0 ≤ dur s a b →
      factor g a b z * ‖residue R b (dflow g a b z)‖ ≤ C * exp (μ * dur s a b) := by
  obtain ⟨C, hC, d⟩ := ret.decay H hw hm
  refine ⟨C, hC, fun a z hx hz b hb => ?_⟩
  simpa [bill] using d a z hx hz 0 1 (by simp) (by simp) b hb

end Retraction

lemma Base.retract_snap (H : Base s g h) : Retraction s g h (snap s h) where
  fixes p := p.lift
  bound _ _ _ := H.norm_lift ..
  near P := ⟨P.snap_point, P.snapJet⟩

end Hor

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
