module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.BandChain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitScan
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Prep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Leg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice

/-!
# Transmission through a tuned cell

Here we build the bands of `BandChain`, prove the links across each leg,
and stitch the bands together. The core result is
`Scan.Shuttle.link` about a single tuned cell:

* **Contacts**. Use a synthetic propagation (the one defining the readings):
  exactly on the cards and across each leg, with negligible jumps of base
  between steps. So the contact form is respected up to negligible error.
  The plane Lagrangian property propagates exactly!
* **Taylor**. On the final sheet the tuned tests and the contact identity imply
  negligible Taylor coefficients (vs. horizontal) for *all* position
  coordinates. Hence position accuracy on the smaller aperture, yielding
  momentum accuracy by contact again.
* **Bands and links**. This gives accuracy for bands following the synthetic
  propagation at all inner cuts; also controls the planes and positivity
  through ideal sweeps, via passage to the limiting cell.
* **Rotation**. After aiming frames using the actual metric, it suffices to
  measure one error (one scalar entry) thanks to a local chart modulo tilts
  on the little group near pure tilt. Then we can also return from these
  frames to those used to mark the bands.

The bands are defined after the accuracy theorem for the final
synthetic cut. We construct them from synthetic propagation (using
the bands given by actual label cards at seams between cells).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

noncomputable section

open scoped BdRewrite Dominance Est EvRW

open Filter Topology Ep
open Ray (taut omega Flows flow flow_self event symplectic_of_taut vel)
open scoped Cache Accelerate SpaceMemo EstAuto

/-! ## Contact and symplectic identities in aperture variables -/

/-- The label center in uncentered label coordinates. -/
def origin : Pose := (0, Pi.single 2 1)

theorem origin_taut (x v : Pose) :
    taut (origin + x) v = v.1 2 + x.2 ⬝ᵥ v.1 := by
  simp [taut, origin, add_dotProduct]

/-- An exact step in aperture variables, respecting the two forms. -/
structure Canonical (L : ℝ) (a b : Pose) (f : Pose → Pose) (x : Pose) : Prop where
  diff : DifferentiableAt ℝ f x
  contact (v : Pose) :
    taut (b + L • f x) (fderiv ℝ f x v) = taut (a + L • x) v
  symplectic (u v : Pose) : omega (fderiv ℝ f x u) (fderiv ℝ f x v) = omega u v

section

variable {f g : Pose → Pose} {a b x : Pose} {L : ℝ}

theorem magnify_der (h : DifferentiableAt ℝ f (a + L • x)) (p : L ≠ 0) :
    HasFDerivAt (magnify f a L) (fderiv ℝ f (a + L • x)) x := by
  have w := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul L).const_add a
  have r := ((h.hasFDerivAt.comp x w).sub_const (f a)).const_smul L⁻¹
  refine r.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro
  simp [smul_smul, p]

theorem Canonical.inverse
    (h : Canonical L a b f (g x)) (d : DifferentiableAt ℝ g x)
    (e : ∀ᶠ z in 𝓝 x, f (g z) = z) :
    Canonical L b a g x := by
  have z : f ∘ g =ᶠ[𝓝 x] id := e
  have w := (h.diff.hasFDerivAt.comp x d.hasFDerivAt).fderiv
  rw [z.fderiv_eq, fderiv_id] at w
  have r (v : Pose) : fderiv ℝ f (g x) (fderiv ℝ g x v) = v := DFunLike.congr_fun w.symm v
  refine ⟨d, fun v => ?_, fun u v => ?_⟩
  · rw [← h.contact, r, e.self_of_nhds]
  · rw [← h.symplectic, r, r]

theorem canonical_align {A : Mat 3} (h : Anchored A) :
    Canonical L origin origin (align A) x := by
  have d := (align A).hasFDerivAt (x := x)
  refine ⟨d.differentiableAt, fun v => ?_, fun u v => ?_⟩
  · rw [d.fderiv, origin_taut, origin_taut, h.phase, ← map_smul, align_pair h.pos.ne']
  · rw [d.fderiv]; simp only [omega, taut, align_pair h.pos.ne']

theorem canonical_cross {l : Leg} {g : Met}
    (h : Flows g 0 l.start l.stop (l.z + L • x)) (p : L ≠ 0) :
    Canonical L l.z (l.realOut g l.z) (l.realAp g L) x := by
  unfold Leg.realOut
  let u := flow g 0 l.start l.stop
  change Canonical _ _ (u _) (magnify u l.z L) _
  have d := magnify_der (f := u) h.differentiableAt p
  refine ⟨d.differentiableAt, fun v => ?_, fun v w => ?_⟩
  · rw [← magnify_eq _ _ p, d.fderiv]; exact h.contact _
  · rw [d.fderiv]; exact h.symplectic _ _

theorem canonical_encode (s : CAt 2 f (a + L • x))
    (h : ∀ᶠ z in 𝓝 (a + L • x), Card.contact f z)
    (c : f a = 0) (p : L ≠ 0) :
    Canonical L a origin (magnify f a L) x := by
  have d := magnify_der (s.diff (by decide)) p
  refine ⟨d.differentiableAt, fun v => ?_, fun v w => ?_⟩
  · have eqn := magnify_eq f a p x
    rw [c, zero_add] at eqn
    rw [origin_taut, ← eqn, d.fderiv]
    exact (h.self_of_nhds v).symm
  · rw [d.fderiv, ← fderiv_const_add origin]
    refine symplectic_of_taut (contDiffAt_const.add s) ?_ v w
    exact h.mono fun z hz v => by rw [origin_taut, fderiv_const_add]; exact (hz v).symm

end

namespace Card.Ok

variable [Epoch]

variable {L : ℋ ℝ} {c : ℋ Card} {x : ℋ Pose}

theorem canonical_exit (h : Ok c) (q : Zoom L) (hx : K.Bd 0 x) :
    Ev (Canonical L c.base origin (c.exit L) x) := by
  let z : ℋ Pose := c.base + L • x
  have hz : Cv (z - c.base) 0 := by simpa [z] using q.cv hx
  have a : Ev (∀ᶠ u in 𝓝 z, Card.contact c.encode u) := by
    refine Scale.monad_nhds (K := K) fun y hy => h.contact ?_
    have g : Cv (y - z) 0 := by rw [cv_zero_iff]; dominance only [hy]
    simpa [Cv] using g.add hz
  evt [(h.encode hz).uc 2 le_top, a, h.center, q.nz] with b a e p
  exact canonical_encode b a e p

theorem canonical_enter (h : Ok c) (q : Zoom L) (hx : K.Bd 0 x) :
    Ev (Canonical L origin c.base (c.enter L) x) := by
  have e : Ev (∀ᶠ y in 𝓝 x, c.exit L (c.enter L y) = y) := by
    refine Scale.monad_nhds (K := K) fun y hy => h.cancel_left q ?_
    bdrew [hy] only
    exact hx
  evt [h.canonical_exit q ((h.enter q).val hx), (h.enter q).diff hx, e] with a b e
  exact a.inverse b e

end Card.Ok

/-! ## Propagating sheets -/

/-- Contact and Lagrangian properties of a synthetic sheet, based at a. -/
structure Coherent (L : ℋ ℝ) (a : ℋ Pose) (f : ℋ (X 3 → Pose)) : Prop where
  tame : Tame f
  contact {x : ℋ (X 3)} : K.Bd 0 x → ∀ v : X 3,
    K.Negl (taut (a + L • f x) (fderiv ℝ f x v) - v 2)
  iso {x : ℋ (X 3)} : K.Bd 0 x →
    Ev (∀ u v, omega (fderiv ℝ f x u) (fderiv ℝ f x v) = 0)

namespace Coherent

variable {L : ℋ ℝ} {a b : ℋ Pose} {f : ℋ (X 3 → Pose)}

theorem initial : Coherent L origin horizontal where
  tame := .linear (K.const_bd horizontal)
  contact hx v := by
    refine fun d => Scale.Bd.zero.congr (Ev.all ?_)
    intro
    rw [horizontal.fderiv, origin_taut]
    simp [horizontal]
  iso hx := Ev.all (by simp [horizontal, omega, taut])

theorem step (h : Coherent L a f) {g : ℋ (Pose → Pose)} (t : Tame g)
    (k : ∀ {y : ℋ Pose}, K.Bd 0 y → Ev (Canonical L a b g y)) :
    Coherent L b (g ∘ f) where
  tame := t.comp h.tame
  contact hx v := by
    refine fun d => (h.contact hx v d).congr ?_
    evt [k (h.tame.val hx), h.tame.diff hx] with r e
    rw [fderiv_comp _ r.diff e, Function.comp_apply, ContinuousLinearMap.comp_apply, r.contact]
  iso hx := by
    evt [k (h.tame.val hx), h.tame.diff hx, h.iso hx] with r e i
    simp only [fderiv_comp _ r.diff e, ContinuousLinearMap.comp_apply, r.symplectic]
    exact i

theorem move (h : Coherent L a f) (e : K.Negl (b-a)) :
    Coherent L b f where
  tame := h.tame
  contact hx v := by
    unfold taut
    bdrew +defeq [e] only [h.tame.der.val hx]
    exact h.contact hx v
  iso := h.iso

end Coherent

variable [Epoch] {n : ℕ}

namespace Scan

section

variable [Cur] (s : Scan n)

/-- Two center choices at cuts: feed is used as input by the next step;
land comes from the preceding step. -/
def feed : Fin (n+1) → Pose :=
  Fin.snoc (fun j => (s.leg j).z) s.right.base

def land : Fin (n+1) → Pose :=
  Fin.cons s.left.base s.output

@[simp] theorem pass_zero (j : Fin (n+1)) : s.panel.pass j 0 = 0 := by
  induction j using Fin.induction with
  | zero => simp [panel]
  | succ j h =>
    rw [Panel.pass_next, h]
    exact magnify_zero ..

@[simp] theorem sheet_zero : s.panel.sheet 0 = 0 := by
  rw [Panel.sheet, pass_zero]
  simp [panel]

end

namespace Tuned

variable {s : ℋ (Scan n)} {c₀ : Cell txJ n} (h : Tuned s c₀)
include h

theorem jump (j : Fin (n+1)) : K.Negl (s.feed j - s.land j) := by
  change K.Negl (s.read.1.1 j)
  exact fun d => .of_dom (((h.read d).dom.clm (.fst ..)).clm (.fst ..) |>.clm (.proj j))

theorem pass (j : Fin (n+1)) :
    Coherent s.aperture (s.feed j) (s.panel.pass j) := by
  induction j using Fin.induction with
  | zero =>
    refine Coherent.move ?_ (h.jump 0)
    simp only [land, Fin.cons_zero]
    exact Coherent.initial.step
      (h.left.toOk.enter h.zoom) (h.left.toOk.canonical_enter h.zoom)
  | succ j ih =>
    refine Coherent.move ?_ (h.jump j.succ)
    simp only [feed, Fin.snoc_castSucc] at ih
    simp only [land, Fin.cons_succ]
    have eqn [Cur] : s.panel.pass j.succ = _ := funext (Panel.pass_next s.panel j)
    simp only [eqn]
    refine ih.step (h.cross_tame j) (fun hx => ?_)
    evt [((h.mimic j).clear hx).flows, h.zoom.nz] with f p
    exact canonical_cross f p

theorem sheet [TxBase] : Coherent s.aperture origin s.panel.sheet := by
  have w := h.pass (Fin.last _)
  simp only [feed, Fin.snoc_last] at w
  exact (w.step (h.right.toOk.exit h.zoom) (h.right.toOk.canonical_exit h.zoom)).step
    h.align_tame (fun _ => h.anchored.mono fun a => canonical_align a)

theorem tests : K.Negl (test txJ s.panel.sheet) :=
  fun d => .of_dom ((h.read d).dom.clm (.snd ..))

end Tuned
end Scan

/-! ## Reading out the contact identity -/

/-- Sheet after undoing the target. -/
structure Calibrated (L : ℋ ℝ) (f : ℋ (X 3 → Pose)) : Prop extends Coherent L origin f where
  center : Ev (f 0 = 0)
  zoom : Zoom L
  test : K.Negl (test txJ f)

def slide (f : X 3 → Pose) (x : X 3) : X 3 := (f x).1 - x
def phaseError (f : X 3 → Pose) (x : X 3) : ℝ := slide f x 2

namespace Calibrated

variable {L : ℋ ℝ} {f : ℋ (X 3 → Pose)} (h : Calibrated L f)
include h

theorem position : Tame (slide f) :=
  (h.tame.clm (.fst ..)).sub .id

theorem phase : Tame (phaseError f) :=
  h.position.clm (.proj _)

theorem vertical (i : Fin 3) : Tame (verticalError f i) :=
  (h.tame.clm (.snd ..)).dot ((h.tame.clm (.fst ..)).partials i)

/-- The phase is a potential up to negligible error. -/
theorem potential (i : Fin 3) (d : ℝ) :
    Shadow d (pd i (phaseError f)) (fun x => -L * verticalError f i x) := by
  refine ⟨h.phase.partials _, ⟨fun hx => ?_⟩, fun {x} hx => ?_⟩
  · have b : K.g.Dom (-L) 1 := by simpa using h.zoom.size.neg.dom
    simpa using (Gauge.Sym.const b).mul ((h.vertical i).sym hx)
  · refine (h.contact hx (axis _ i) d).congr ?_
    evt [h.tame.diff hx] with hf
    rw [origin_taut]
    unfold verticalError phaseError slide
    have e := pd_clm i (.fst ..) hf
    simp only [ContinuousLinearMap.coe_fst'] at e
    have g : DifferentiableAt ℝ (fun y => y) x := differentiableAt_id
    rw [pd_apply i (hf.fst.fun_sub g), pd_sub i hf.fst g, pd_id, e]
    simp only [pd, Prod.smul_snd, smul_dotProduct, smul_eq_mul, Pi.sub_apply]
    ring

theorem selected (i : Fin 3) (w : List (Fin 3)) (ord : (w ++ [i]).Pairwise (· ≤ ·))
    (hw : w.length ≤ txJ) : K.Negl (pds w (verticalError f i) 0) := by
  by_cases hn : w = []
  · subst w
    refine fun d => Scale.Bd.zero.congr ?_
    evt [h.center] with e
    simp [verticalError, e]
  have p := List.pairwise_append.mp ord
  let j : LastWord txJ :=
    ⟨(⟨w, p.1, List.length_pos_iff.mpr hn, hw⟩, i), fun _ hk => p.2.2 _ hk _ (by simp)⟩
  exact fun d => .of_dom (((h.test d).dom.clm (.snd ..)).clm (.proj j))

theorem phase_sorted (w : List (Fin 3)) (hn : w ≠ [])
    (ord : w.Pairwise (· ≤ ·)) (hw : w.length ≤ txJ) :
    K.Negl (pds w (phaseError f) 0) := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton u i _ =>
    simp only [pds_snoc]
    have hu := h.selected i u ord (by simp at hw; omega)
    intro d
    bdrew [(h.potential i d).jet .zero u] only
    have e : Ev (pds u (fun x => -L * verticalError f i x) 0 =
        -L * pds u (verticalError f i) 0) :=
      ((h.vertical i).sym .zero).uc u.length le_top |>.mono
        fun g => pds_clm (-L • ContinuousLinearMap.id ℝ ℝ) u g
    evrw [e]
    simpa using h.zoom.size.neg.mul (hu d)

theorem sorted (w : List (Fin 3)) (ord : w.Pairwise (· ≤ ·)) (hw : w.length ≤ txJ) :
    K.Negl (pds w (slide f) 0) := by
  by_cases hn : w = []
  · subst w
    refine fun d => Scale.Bd.zero.congr ?_
    evt [h.center] with e
    simp [slide, e]
  let j : Word txJ := ⟨w, ord, List.length_pos_iff.mpr hn, hw⟩
  intro d
  have g := (h.position.sym .zero).uc w.length le_top
  have p := (((h.test d).dom.clm (.fst ..)).clm (.proj j)).congr
    (g.mono (fun z => pds_clm scrL w z))
  have v := (h.phase_sorted w hn ord hw d).dom.congr (g.mono (fun z => pds_apply w z 2))
  refine .of_dom (.pi (fun i => ?_))
  fin_cases i
  · exact p.clm (.proj 0)
  · exact p.clm (.proj 1)
  · exact v

theorem jet (w : List (Fin 3)) (hw : w.length ≤ txJ) :
    K.Negl (pds w (slide f) 0) := by
  let r (i j : Fin 3) := decide (i ≤ j)
  have ord : (w.mergeSort r).Pairwise (· ≤ ·) := by
    simpa [r] using List.pairwise_mergeSort (le := r)
      (by simp [r]; omega) (by simp [r]; omega) w
  have z := (h.position.sym .zero).uc w.length le_top
  exact fun d => (h.sorted _ ord (by simpa) d).congr
    (z.mono fun g => (pds_perm (w.mergeSort_perm r).symm g).symm)

end Calibrated

/-! ## Accuracy inside a smaller aperture -/

section
open scoped Price

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℋ (X 3 → F)} {x : ℋ (X 3)}

/-- Scale separation, paying with the large jet order. -/
theorem aperture_pay : a * (0.01 * txJ) = 100 := by
  rw [txJ_eq, a, Epoch.tiny, Epoch.big]
  have h : (Epoch.num a_stage : ℝ) ≠ 0 := by exact_mod_cast (Epoch.num_pos _).ne'
  push_cast
  field_simp
  ring

theorem Tame.flat (t : Tame f)
    (jet : ∀ w : List (Fin 3), w.length ≤ txJ → K.Negl (pds w f 0))
    (hx : H.Bd (-0.01) x) : K.Bd (-100) (f x) := by
  -- Taylor/propagation of the symbol bound. Moving inside the smaller
  -- aperture, we only need crude control of the top derivative.
  let R : ℋ ℝ := H.val ^ (0.01 : ℝ)
  let S : ℋ ℝ := K.val ^ (-100 : ℝ)
  have p : K.g.Dom (1 : ℋ ℝ) (S * R^txJ) := by
    unfold R S
    evrw [← Ev.all (Real.rpow_mul_natCast H.pos.le 0.01 txJ)]
    dominance only [aperture_pay]
  have z : K.g.Sym txJ f 0 (fun _ => R) S := by
    refine ⟨(t.sym .zero).uc.lower le_top, fun w hn _ => ?_⟩
    simp only [List.map_const', List.prod_replicate]
    unfold R S
    evrw [← Ev.all (Real.rpow_mul_natCast H.pos.le (0.01 : ℝ) w.length)]
    refine (jet w (by exact_mod_cast hn) (-100)).dom.trans ?_
    dominance only
  have bx : K.g.Box (fun _ => R) x 1 := by
    rw [Gauge.Box.iso (Ev.all (Real.rpow_pos_of_pos H.pos _).ne')]
    dominance only [hx]
  have v := z.move bx
  simp only [zero_add] at v
  refine .of_dom ((v ?_).val)
  intro u hu
  obtain ⟨_, _, c⟩ := exists_cv_mem isCompact_Icc hu
  have h := t.sym (x := u • x) (by dominance only [hx, c.dom])
  refine ⟨h.uc _ le_top, fun w hw => (h.bound w le_top).trans ?_⟩
  simpa [hw] using p

theorem Tame.fine_der {d : ℝ} (t : Tame f)
    (fine : ∀ y : ℋ (X 3), H.Bd (-0.01) y → K.Bd d (f y))
    (hx : H.Bd (-0.01) x) :
    K.Bd (d + 1) (fderiv ℝ f x) := by
  have h : K.Bd (a*(-0.01)) x := by dominance only [hx]
  have z := t.sharpen_on (d := d) (by price only [a_pos])
    (fun _ hy => fine _ (by dominance only [hy])) h
  exact .of_dom ((z.drift.fderiv_iso (l := ⊤) le_top).val.trans (by dominance only [a_le, a_pos]))

end

namespace Calibrated

variable {L : ℋ ℝ} {f : ℋ (X 3 → Pose)} (h : Calibrated L f) {x : ℋ (X 3)}
include h

theorem accuracy (hx : H.Bd (-0.01) x) :
    K.Bd (-90) (f x - horizontal x) := by
  have b : K.Bd 0 x := by dominance only [hx]
  have p := h.position.flat h.jet hx
  have d := h.position.fine_der (fun _ => h.position.flat h.jet) hx
  -- The position follows from Taylor. For momentum, use the
  -- contact identity with the derivative of position now accurate.
  have pairing (v : X 3) : K.Bd (-90) ((f x).2 ⬝ᵥ v) := by
    have e : K.Bd (-100 + 1) ((fderiv ℝ f x v).1 - v) := by
      have z : Ev ((fderiv ℝ f x v).1 - v = fderiv ℝ (slide f) x v) := by
        evt [h.tame.diff b] with r
        have l := (r.hasFDerivAt.fst.sub (hasFDerivAt_id (𝕜 := ℝ) x)).fderiv
        exact DFunLike.congr_fun l.symm v
      evrw [z]
      exact .of_dom (by simpa using d.dom.eval (Gauge.Dom.const v))
    have u := h.contact b v (-100 + 1)
    simp only [origin_taut, Prod.smul_snd, smul_dotProduct, smul_eq_mul] at u
    bdrew +defeq [e] only [h.tame.val b, h.zoom.size] at u
    simp only [add_sub_cancel_left] at u
    dominance only [u, h.zoom.large, a_le]
  refine .of_dom (.prodMk (p.mono (by norm_num)).dom (.pi fun i => ?_))
  change K.g.Dom ((f x).2 i - 0) _
  simpa using (pairing (Pi.single i 1)).dom

end Calibrated

/-! ## High accuracy of the last synthetic cut -/

namespace Scan

section

variable (s : Scan n)

/-- Inverse exit, in aperture coordinates. -/
def release (w : Pose) : Pose :=
  s.right.enter s.aperture (align s.cell.A.inv w)

/-- Desired sheet at last cut. -/
def target (x : X 3) : Pose := s.release (horizontal x)

theorem target_eq (d : s.cell.A.det ≠ 0) (x : X 3) :
    s.target x = s.right.enter s.aperture (horizontal (s.cell.A.mv x)) := by
  rw [target, release, align_horizontal, Mat.inv_inv d]

@[simp] theorem target_zero : s.target 0 = 0 := by simp [target, release]

end

namespace Tuned

variable [TxBase] {s : ℋ (Scan n)} {c₀ : Cell txJ n} (h : Tuned s c₀) {x : ℋ (X 3)}
include h

theorem undo_tame : Tame (align s.cell.A.inv) := by
  have d := h.tracks.det.ne'
  have a : Cv (align s.cell.A.inv) (align c₀.A.inv) :=
    (((Reg.id (k := 1)).A.invMat d).align (by rw [Mat.det_inv]; exact inv_ne_zero d)).close
      h.tracks.close
  exact .linear a.tx_bd

theorem release_tame : Tame s.release :=
  (h.right.toOk.enter h.zoom).comp h.undo_tame

theorem target_coherent : Coherent s.aperture s.right.base s.target :=
  (Coherent.initial.step h.undo_tame (fun _ =>
    h.anchored.mono fun a => canonical_align a.inv)).step
    (h.right.toOk.enter h.zoom) (h.right.toOk.canonical_enter h.zoom)

theorem last_accuracy (hx : H.Bd (-0.01) x) :
    K.Bd (-90) (s.panel.pass (Fin.last _) x - s.target x) := by
  have b : K.Bd 0 x := by dominance only [hx]
  have cal : Calibrated s.aperture s.panel.sheet :=
    ⟨h.sheet, Ev.all (sheet_zero s), h.zoom, h.tests⟩
  have g := h.release_tame.lip (h.sheet.tame.val b) ((Tame.linear (K.const_bd horizontal)).val b)
  have e : Ev (s.release (s.panel.sheet x) = s.panel.pass (Fin.last _) x) := by
    evt [h.anchored, h.right.toOk.cancel_right h.zoom ((h.pass (Fin.last _)).tame.val b)] with a r
    rw [release, Panel.sheet]
    rw [show s.panel.A = s.cell.A from rfl, align_inv a.pos.ne']
    exact r
  evrw [e] at g
  exact .of_dom (g.trans (cal.accuracy hx).dom.norm)

end Tuned
end Scan

/-! ## Bands: actual vs synthetic -/

@[expose] public def Card.band [Cur] (c : Card) (e : Endpt) (P : Mat 3) : Band :=
  ⟨fun y => c.send (P.mv y), e.frame stationI⟩

namespace Scan

variable [Cur] (s : Scan n)

def leftEnd : Endpt :=
  s.cell.left.shift (mark s.epoch)

def rightEnd : Endpt :=
  s.cell.right.shift (mark s.epoch)

/-- Band at a leg input, using the synthetic propagation from the left. -/
def inner (P : Mat 3) (j : Fin n) : Band where
  line y := (s.leg j).z + s.aperture •
    s.panel.pass j.castSucc (s.aperture⁻¹ • P.mv y)
  frame := (s.begin j).frame stationI

/-- Bands through this cell. Always use the actual label card at ends. -/
def band (P : Mat 3) (i : Fin (n+1)) : Band :=
  if i = 0 then s.left.band s.leftEnd P
  else Fin.lastCases (s.right.band s.rightEnd (s.cell.A.mm P)) (s.inner P) i

end Scan

namespace Scan

open Mat

section

variable [Cur] (s : Scan n)

/-- Aperture model of the band. -/
def strip : Fin (n+1) → X 3 → Pose :=
  Fin.snoc (fun j => s.panel.pass j.castSucc) s.target

@[simp] theorem strip_start (j : Fin n) :
    s.strip j.castSucc = s.panel.pass j.castSucc :=
  Fin.snoc_castSucc ..

@[simp] theorem strip_last : s.strip (Fin.last _) = s.target :=
  Fin.snoc_last ..

theorem strip_first (h : 0 < n) :
    s.strip 0 = s.panel.pass 0 :=
  s.strip_start ⟨0, h⟩

@[simp] theorem strip_zero (i : Fin (n+1)) : s.strip i 0 = 0 := by
  induction i using Fin.lastCases <;> simp

end

namespace Tuned

variable [TxBase] {s : ℋ (Scan n)} {c₀ : Cell txJ n} (h : Tuned s c₀)
include h

theorem strip (i : Fin (n+1)) :
    Coherent s.aperture (s.feed i) (s.strip i) := by
  induction i using Fin.lastCases with
  | last => simpa only [feed, Fin.snoc_last, strip_last] using h.target_coherent
  | cast j => simp only [strip_start]; exact h.pass _

theorem strip_accuracy (i : Fin (n+1)) {x : ℋ (X 3)} (hx : H.Bd (-0.01) x) :
    K.Bd (-90) (s.panel.pass i x - s.strip i x) := by
  induction i using Fin.lastCases with
  | last => simp only [strip_last]; exact h.last_accuracy hx
  | cast => simp only [strip_start, sub_self]; exact .zero

theorem strip_der (i : Fin (n+1)) :
    K.Bd (-90 + 1) (fderiv ℝ (s.panel.pass i) 0 - fderiv ℝ (s.strip i) 0) := by
  have t := (h.pass i).tame
  have r := (h.strip i).tame
  refine ((t.sub r).fine_der (fun _ => h.strip_accuracy i) .zero).congr ?_
  evt [t.diff .zero, r.diff .zero] with a b
  exact fderiv_fun_sub a b

end Tuned

def input (s : Scan n) (P : Mat 3) (y : X 3) : X 3 :=
  s.aperture⁻¹ • P.mv y

def stamp (s : Scan n) (i : Fin (n+1)) (z : Pose) : Endpt :=
  (s.cell.mold.cut i, z)

/-- The band is given by a center and the scaled strip.
Its frame is that of a nearby marked pose at this cut. -/
structure Model (s : ℋ (Scan n)) (P : ℋ (Mat 3)) (i : Fin (n+1)) (b : ℋ Band) : Prop where
  lines : Ev (∀ y, b.line y =
    b.ctr + s.aperture • s.strip i (s.input P y))
  center : K.Negl (b.ctr - s.feed i)
  print : ∃ z : ℋ Pose, H.Bd (-0.2) (s.feed i - z) ∧
    Ev (b.frame = (s.stamp i z).frame stationI)

private theorem card_center [Cur] (c : Card) (e : Endpt) (P : Mat 3) :
    (c.band e P).ctr = c.base := by simp [Band.ctr, Card.band, Card.send, Card.base]

private theorem card_line [Cur] (c : Card) (e : Endpt) (P : Mat 3)
    {L : ℝ} (h : L ≠ 0) (y : X 3) :
    (c.band e P).line y = (c.band e P).ctr +
      L • c.enter L (horizontal (L⁻¹ • P.mv y)) := by
  rw [card_center, ← Card.launch_eq _ h, map_smul, smul_smul, mul_inv_cancel₀ h, one_smul]
  rfl

@[simp] theorem inner_center [Cur] (s : Scan n) (P : Mat 3) (j : Fin n) :
    (s.inner P j).ctr = (s.leg j).z := by simp [Band.ctr, inner]

theorem Tuned.model [TxBase] {s : ℋ (Scan n)} {c₀ : Cell txJ n}
    (h : Tuned s c₀) (P : ℋ (Mat 3)) (i : Fin (n+1)) : Model s P i (s.band P i) := by
  by_cases e : i = 0
  · subst i
    simp only [band, ite_eq_left]
    have n := h.limit.length_pos
    have j := h.jump 0
    simp only [land, Fin.cons_zero] at j
    refine ⟨?_, ?_, s.cell.left.z, ?_, ?_⟩
    · evt [h.zoom.nz] with p
      intro y
      rw [strip_first _ n, Panel.pass_first]
      exact card_line _ _ _ p _
    · simpa [card_center] using j.neg
    · bdrew [j] only
      exact h.left.base
    · evt [env] with g
      exact Endpt.shift_frame (e := s.cell.left) (g.periodic _)
  induction i using Fin.lastCases with
  | last =>
    simp only [band, ite_eq_right e, Fin.lastCases_last]
    refine ⟨?_, ?_, s.cell.right.z, ?_, ?_⟩
    · evt [h.zoom.nz, h.anchored] with p a
      intro y
      rw [strip_last, target_eq _ a.pos.ne', input, mv_smul, ← mm_mv]
      exact card_line _ _ _ p _
    · simp only [feed, Fin.snoc_last, card_center, sub_self]
      exact .zero
    · simpa only [feed, Fin.snoc_last] using h.right.base
    · evt [env] with g
      exact Endpt.shift_frame (e := s.cell.right) (g.periodic _)
  | cast j =>
    simp only [band, ite_eq_right e, Fin.lastCases_castSucc]
    refine ⟨Ev.all ?_, ?_, (s.leg j).z, ?_, Ev.all rfl⟩
    · intro _ y; rw [inner_center, strip_start]; rfl
    · simp only [inner_center, feed, Fin.snoc_castSucc, sub_self]
      exact .zero
    · simp only [feed, Fin.snoc_castSucc, sub_self]
      exact .zero

/-- A tuned slot with a prefix change of linear labels. -/
structure Shuttle (s : ℋ (Scan n)) (c₀ : Cell txJ n) (P : ℋ (Mat 3)) : Prop extends Tuned s c₀ where
  active : Ev (Anchored P)
  prefix_bd : K.Bd 0 P
  inverse : K.Bd 0 P.inv

namespace Shuttle

variable {s : ℋ (Scan n)} {c₀ : Cell txJ n} {P : ℋ (Mat 3)} (h : Shuttle s c₀ P)
include h

theorem input_small {y : ℋ (X 3)} (hy : H.Bd (-0.995) y) :
    H.Bd (-0.01) (s.input P y) := by
  unfold input
  dominance only [hy, h.prefix_bd.dom_mv y, h.zoom.large]

theorem prefix_op : K.Bd 0 P.clm := by
  exact .of_dom (h.prefix_bd.dom.clm Mat.clmEquiv.toContinuousLinearMap)

theorem prefix_mag {v : ℋ (X 3)} (hv : K.Mag 0 v) :
    K.Mag 0 (P.mv v) := by
  exact ⟨h.prefix_bd.mv₀ hv.bd,
    h.inverse.lo_mv (h.active.mono fun g => g.pos.ne') hv.lo⟩

variable [TxBase]

theorem start (j : Fin n) :
    K.Negl ((s.band P j.castSucc).ctr - (s.leg j).z) := by
  simpa only [feed, Fin.snoc_castSucc] using (h.model P j.castSucc).center

theorem stop (j : Fin n) :
    K.Negl ((s.band P j.succ).ctr - s.output j) := by
  have a := (h.model P j.succ).center
  bdrew [h.jump j.succ] only at a
  simpa only [land, Fin.cons_succ] using a

theorem line (i : Fin (n+1)) {r : ℝ} {y : ℋ (X 3)}
    (hr : r ≤ -0.995) (hy : H.Bd r y) :
    H.Bd r ((s.band P i).line y - (s.band P i).ctr) := by
  evrw [(h.model P i).lines.mono (fun g => g y)]
  simp only [add_sub_cancel_left]
  have b : K.Bd 0 (s.input P y) := by dominance only [h.input_small (hy.mono hr)]
  have z := (h.strip i).tame.lip b .zero
  simp only [strip_zero, sub_zero] at z
  unfold input at z ⊢
  dominance only [z, hy, h.prefix_bd.dom_mv y]

theorem pl (i : Fin (n+1)) :
    Ev ((s.band P i).pl = (fderiv ℝ (s.strip i) 0).comp P.clm) := by
  evt [(h.model P i).lines, (h.strip i).tame.diff .zero, h.zoom.nz] with a b p
  let U := s.aperture⁻¹ • P.clm
  have d : DifferentiableAt ℝ (s.strip i) (U 0) := by simpa
  have z := ((d.hasFDerivAt.comp (0 : X 3) U.hasFDerivAt).const_smul s.aperture).const_add
    (s.band P i).ctr
  unfold Band.pl
  rw [funext a]
  refine z.fderiv.trans ?_
  rw [map_zero]
  apply ContinuousLinearMap.ext
  intro x
  simp [U, smul_smul, p]

theorem pl_bd (i : Fin (n+1)) : K.Bd 0 (s.band P i).pl := by
  evrw [h.pl i]
  est [(h.strip i).tame.der.val .zero, h.prefix_op]

theorem iso (i : Fin (n+1)) (u v : ℋ (X 3)) :
    ¬ K.Lo 0 (omega ((s.band P i).pl u) ((s.band P i).pl v)) := by
  evrw [h.pl i]
  simp only [ContinuousLinearMap.comp_apply]
  evrw [((h.strip i).iso .zero).mono (fun z => z (P.clm u) (P.clm v))]
  dominance only

theorem follow (j : Fin n) {y : ℋ (X 3)} (hy : H.Bd (-0.995) y) :
    ∃ z : ℋ Pose, K.Bd (-20) (z - (s.band P j.castSucc).line y) ∧
      K.Bd (-20) ((s.leg j).realOut s.metric z - (s.band P j.succ).line y) := by
  let z : ℋ Pose :=
    (s.leg j).z + s.aperture • s.panel.pass j.castSucc (s.input P y)
  refine ⟨z, ?_, ?_⟩
  · evrw [(h.model P j.castSucc).lines.mono (fun g => g y)]
    bdrew [h.start j] only
    simp only [z, strip_start, sub_self]
    exact .zero
  · have e : Ev ((s.leg j).realOut s.metric z =
        s.output j + s.aperture • s.panel.pass j.succ (s.input P y)) := by
      evt [h.zoom.nz] with p
      unfold z
      rw [Panel.pass_next]
      exact magnify_eq _ _ p _
    evrw [e, (h.model P j.succ).lines.mono (fun g => g y)]
    bdrew [h.stop j, h.strip_accuracy j.succ (h.input_small hy)] only [h.zoom.size]
    simp only [sub_self]
    exact .zero

theorem cross_plane (j : Fin n) (v : ℋ (X 3)) :
    Ev (fderiv ℝ (s.panel.cross j) 0 ((s.band P j.castSucc).pl v) =
        fderiv ℝ (s.panel.pass j.succ) 0 (P.clm v)) := by
  evt [h.pl j.castSucc, (h.cross_tame j).diff .zero,
    (h.pass j.castSucc).tame.diff .zero] with e d b
  have step : s.panel.pass j.succ = s.panel.cross j ∘ s.panel.pass j.castSucc :=
    funext (Panel.pass_next _ _)
  rw [e, strip_start, step, fderiv_comp _ (by simpa) b, pass_zero]
  rfl

theorem plane [Ladder] (j : Fin n) {v : ℋ (X 3)} (hv : K.Bd 0 v) :
    ¬ K.Lo 0
      (fderiv ℝ ((s.leg j).apOut stationI txJ) 0 ((s.band P j.castSucc).pl v)
        - (s.band P j.succ).pl v) := by
  bdrew +defeq [← (h.shadow_leg j).der .zero] only [h.pl_bd j.castSucc, hv, rate_neg]
  evrw [h.cross_plane j v, h.pl j.succ]
  bdrew +defeq [h.strip_der j.succ] only [h.prefix_op, hv]
  simp only [ContinuousLinearMap.comp_apply, sub_self]
  dominance only

end Shuttle
end Scan

/-! ## Positivity at all stages -/

omit [Epoch] in
theorem lo_image {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℋ (E →L[ℝ] F))
    (cv : ∀ (z : ℋ E) (y : E), Cv z y → y ≠ 0 → ∃ x, Cv (L z) x ∧ x ≠ 0)
    {v : ℋ E} (hv : K.Lo 0 v) : K.Lo 0 (L v) := by
  let z : ℋ E := ‖v‖⁻¹ • v
  have p : Ev (z ∈ Metric.sphere 0 1) := by
    evt [hv.ne_zero] with h
    simp [z, norm_smul, h]
  obtain ⟨y, hy, t⟩ := exists_cv_mem (isCompact_sphere _ _) p
  obtain ⟨x, e, ne⟩ := cv z y t (by rintro rfl; simp at hy)
  have a : ordinary.Dom (1 : ℋ ℝ) ‖L z‖ :=
    by_contra fun n => ne (tendsto_nhds_unique e (cv_zero_iff.mpr n))
  unfold z at a
  simp only [map_smul] at a
  dominance only [a, hv]

omit [Epoch] in
theorem Cell.stage_formula {J : ℕ} (c : Cell J n) (G : Met) (j : Fin n) (u θ : ℝ) (y : X 3) :
    fderiv ℝ ((c.leg G j).ap G J u θ) 0
      (fderiv ℝ ((c.panel G).pass j.castSucc) 0 y)
    = fderiv ℝ (c.block.through G c.kicks j u θ) 0 (c.left.enter G (horizontal y)) := by
  let A := (c.leg G j).ap G J u θ
  let B := fun x => c.block.pass G c.kicks x j.castSucc
  let C := (c.left.enter G).comp horizontal
  have a : Differentiable ℝ A := ((c.leg G j).ap_smooth G J u θ 1).differentiable (by simp)
  have b : Differentiable ℝ B := (c.block.pass_smooth G _ _ 1).differentiable (by simp)
  have z : B 0 = 0 := c.block.pass_zero ..
  change fderiv ℝ A 0 (fderiv ℝ (B ∘ C) 0 y) = fderiv ℝ (A ∘ B) 0 (C y)
  rw [fderiv_comp _ (b _) C.differentiableAt, fderiv_comp _ (a _) (b _),
      z, map_zero, C.fderiv]
  rfl

omit [Epoch] in
theorem Tracks.panel_pass {J : ℕ} {G : 𝕊 Met} {c : 𝕊 (Cell J n)}
    (h : Tracks G c) (i : Fin (n+1)) :
    Close (fderiv ℝ ((c.panel G).pass i) 0) := by
  have r : Reg 1 ((c.panel G).pass i) 0 :=
    ((Reg.const h.enter_close).eval (Reg.id.clm horizontal)).chain
      ((h.pass i _).lower le_top)
  exact r.der_close (.fixed _)

namespace Scan

variable [TxBase] [Ladder] {s : ℋ (Scan n)} {c₀ : Cell txJ n} {P : ℋ (Mat 3)}

theorem Good.pass_cv (h : Good s c₀) (i : Fin (n+1)) :
    Cv (fderiv ℝ (s.panel.pass i) 0) (fderiv ℝ ((c₀.panel flatI).pass i) 0) := by
  have r : Cv (fderiv ℝ ((s.cell.panel stationI).pass i) 0)
      (fderiv ℝ ((c₀.panel flatI).pass i) 0) := h.tracks.panel_pass i
  exact r.perturb_bd ((h.compare.pass i).der .zero) rate_neg

omit [Ladder] in
theorem Good.stage_cv (h : Good s c₀) (j : Fin n) {u θ : ℋ ℝ} {t a : ℝ}
    (hu : Cv u t) (hb : Cv θ a) :
    Cv (fderiv ℝ ((s.cell.leg stationI j).ap stationI txJ u θ) 0)
      (fderiv ℝ ((c₀.leg flatI j).ap flatI txJ t a) 0) := by
  let S : 𝕊 (Stencil txJ) :=
    lay (stencil stationI txJ (s.cell.leg stationI j) u θ)
      (stencil flatI txJ (c₀.leg flatI j) t a)
  have c : Close S :=
    (h.tracks.leg_cv j).stencil TxBase.climate (h.tracks.leg j).live txJ hu hb
  simp only [← stencil_leg]
  exact ((Reg.const c).run Reg.id).der_close (.fixed 0)

namespace Shuttle

variable (h : Shuttle s c₀ P)
include h

theorem stage (j : Fin n) {u θ : ℋ ℝ} {v : ℋ (X 3)} (hv : K.Mag 0 v)
    (hs : Ev ((s.leg j).Stage u θ)) :
    K.Lo 0 (fderiv ℝ ((s.leg j).ap stationI txJ u θ) 0
      ((s.band P j.castSucc).pl v)).1 := by
  let t : ℋ ℝ := u - mark s.epoch
  have ht : Ev ((s.cell.leg stationI j).Stage t θ) := by
    evt [hs] with g
    rwa [← Leg.shift_stage (mark s.epoch), show t + mark s.epoch = u from sub_add_cancel ..]
  obtain ⟨r, a, cu, cb, g⟩ := (h.tracks.leg_cv j).stage ht
  have shift : Ev ((s.leg j).ap stationI txJ u =
      (s.cell.leg stationI j).ap stationI txJ t) := by
    evt [h.period_stage j] with e
    simpa [t] using e t
  evrw [shift, h.pl j.castSucc]
  simp only [strip_start]
  refine lo_image ((ContinuousLinearMap.fst ℝ _ _).comp
    ((fderiv ℝ ((s.cell.leg stationI j).ap stationI txJ t θ) 0).comp
      (fderiv ℝ (s.panel.pass j.castSucc) 0))) ?_ (h.prefix_mag hv).lo
  intro z y hz hy
  refine ⟨_, ((h.stage_cv j cu cb).clm_apply ((h.pass_cv _).clm_apply hz)).fst_nhds, ?_⟩
  rw [Cell.stage_formula]
  exact h.limit.clear y hy j r a g

omit [Ladder] in
theorem ok (j : Fin n) : Ev ((s.leg j).Ok stationI) := by
  evt [ambient.good_strict TxBase.ground.district h.tracks.close h.limit.toGood h.limit.strict,
    env] with a g
  obtain ⟨_, r⟩ := g.regular
  exact (a.1.short a.2 g.flowing j).toOk.shift r (g.periodic _)

theorem start_pos (j : Fin n) {v : ℋ (X 3)} (hv : K.Mag 0 v) :
    K.Lo 0 ((s.band P j.castSucc).pl v).1 := by
  have r := h.stage j hv ((h.ok j).mono Leg.Ok.start_stage)
  refine r.congr ?_
  evt [h.ok j, env] with k g
  obtain ⟨_, rg⟩ := g.regular
  rw [k.live.ap_pre rg, show flow stationI 0 _ _ = id from funext fun _ => flow_self,
    fderiv_id, ContinuousLinearMap.fderiv]
  rfl

theorem stop_pos (j : Fin n) {v : ℋ (X 3)} (hv : K.Mag 0 v) :
    K.Lo 0 ((s.band P j.succ).pl v).1 := by
  bdrew [← h.plane j hv.bd] only
  exact h.stage j hv ((h.ok j).mono Leg.Ok.stop_stage)

end Shuttle
end Scan

/-! ## Nearby frames, measurement vs exact -/

open Mat

section
variable {E F : Type}

/-- Converging neighbors (to within frame tolerance). -/
structure Neighbor [NormedAddCommGroup E] (x y : ℋ E) (z : E) : Prop where
  left : Cv x z
  error : H.Bd (-0.1) (x - y)

attribute [local ev_congr] cv_congr_ev

derive_ev Neighbor

namespace Neighbor

variable [NormedAddCommGroup E] [NormedAddCommGroup F] {x y w : ℋ E} {z : E}

theorem self (h : Cv x z) : Neighbor x x z :=
  ⟨h, by simp only [sub_self]; exact .zero⟩

theorem trans (h : Neighbor x y z) (g : Neighbor y w z) : Neighbor x w z :=
  ⟨h.left, by simpa using h.error.add g.error⟩

theorem right (h : Neighbor x y z) : Cv y z := by
  exact h.left.perturb_bd (h.error.neg.congr (Ev.all (neg_sub x y))) (by norm_num)

theorem symm (h : Neighbor x y z) : Neighbor y x z :=
  ⟨h.right, by simpa using h.error.neg⟩

theorem pair {u v : ℋ F} {a : F} (h : Neighbor x y z) (g : Neighbor u v a) :
    Neighbor (x, u) (y, v) (z, a) :=
  ⟨h.left.prodMk_nhds g.left, .of_dom (h.error.dom.prodMk g.error.dom)⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

@[elab_without_expected_type]
theorem map [FiniteDimensional ℝ E] (h : Neighbor x y z)
    {f : 𝕊 (E → F)} (k : Reg 1 f z) :
    Neighbor (row f x) (row f y) (tip f z) :=
  ⟨k.close (a := lay x z) h.left, .of_dom <| k.stable h.left h.right h.error.dom⟩

end Neighbor
end

/-- Endpoint frame neighbors: band point and true null frame. -/
structure Match (g : ℋ (Mat 4)) (p : ℋ (X 3)) (F B : ℋ (Mat 4)) (F₀ : Mat 4) : Prop where
  band : Neighbor F B F₀
  det : F₀.det ≠ 0
  exact_frame : ∃ X : ℋ (Mat 4), Neighbor F X F₀ ∧ Ev (Aimed g p X)

section

/-- Aiming a frame for a perturbed metric. -/
theorem Neighbor.aimed {G g F : ℋ (Mat 4)} {G₀ F₀ : Mat 4} {p : ℋ (X 3)} {p₀ : X 3}
    (m : Neighbor G g G₀) (t : Ev (Temporal g))
    (u : Cv p p₀) (v : Cv F F₀)
    (a : Ev (Aimed G p F)) (a₀ : Aimed G₀ p₀ F₀) :
    ∃ X : ℋ (Mat 4), Neighbor F X F₀ ∧ Ev (Aimed g p X) := by
  have k := (m.pair (.self u)).map (Reg.id.fst.vel Reg.id.snd a₀.temporal a₀.ne)
  change Neighbor (vel G 0 p) (vel g 0 p) (vel G₀ 0 p₀) at k
  rw [← a₀.first] at k
  evrw [← a.mono Aimed.first] at k
  have z := m.pair (k.pair (Neighbor.self v))
  obtain ⟨e₀, n⟩ := project_exact a₀.nullFrame
  have r := z.map (Reg.id.smooth (n.self_of_nhds.1.lower le_top))
  change Neighbor (project (G, F.tp 0, F)) (project (g, vel g 0 p, F)) (project _) at r
  rw [e₀] at r
  have e : Ev (project (G, F.tp 0, F) = F) := a.mono fun h => (project_exact h.nullFrame).1
  evrw [e] at r
  refine ⟨_, r, ?_⟩
  evt [a, t, z.right.ev n, r.right.ev (Mat.continuous_det.continuousAt.eventually
    (lt_mem_nhds a₀.det))] with a t pr d
  obtain ⟨nf, k⟩ := pr.2 t.lorentz.symm (Ray.lightlike_vel t a.ne).1
  exact Aimed.of_vel t nf d a.ne k

variable [TxBase]

theorem Match.marked {e y : ℋ Endpt} {e₀ : Endpt} {i : ℋ ℤ} {g : ℋ (Mat 4)}
    {B : ℋ (Mat 4)} (h : Neighbor e y e₀) (q : e₀.Good flatI)
    (t : Ev (Temporal g))
    (d : H.Bd (-0.1) (g - stationI (e.shift (mark i)).event))
    (b : Ev (B = y.frame stationI)) :
    Match g e.z.2 (e.frame stationI) B (e₀.frame flatI) := by
  have fr : Neighbor (e.frame stationI) B (e₀.frame flatI) := by
    evrw [b]
    exact h.map (ambient.frame Reg.id q)
  have a : Neighbor (stationI e.event) g (flatI e₀.event) := by
    refine ⟨(h.map (ambient.eval (Reg.id.time.event Reg.id.endZ))).left, d.neg.congr ?_⟩
    evt [env] with r
    rw [Endpt.shift_event, r.periodic i, neg_sub]
  refine ⟨fr, q.det.ne', a.aimed t h.left.snd_nhds.snd_nhds fr.left ?_
    (q.pointing ambient.limit)⟩
  have ce : Close (lay e e₀) := h.left
  evt [ambient.good_end ce q, env] with k g
  exact k.pointing g.flowing

end

/-! ## Reading out rotation

At the exact endpoints the ratio of aimed frames (one transported)
is in the little group. At the marked endpoints we have tuned one
scalar of that ratio. These are neighbors. Near pure tilt, that scalar
detects rotation modulo tilt, hence we obtain the rotation accuracy.
-/

open Bruhat (mid)

section
open scoped Entries
omit [Epoch]

/-- Reconstruct the rotation from one entry (near identity). -/
def rotor (y : ℝ) : Mat 2 :=
  let x := Real.sqrt (1 - y*y)
  ![![x, -y], ![y, x]]

theorem rotor_zero : rotor 0 = one 2 := by
  simp only [rotor, zero_mul, sub_zero, Real.sqrt_one]
  entries

theorem rotor_reg : Reg 1 rotor 0 := by
  have h : Reg 1 (fun y => Real.sqrt (1-y*y)) 0 := by
    refine ((Reg.fix _).sub (Reg.id.mul Reg.id)).sqrt ?_
    change (1:ℝ) - 0*0 ≠ 0
    norm_num
  unfold rotor
  est

theorem rotor_recover {R : Mat 2} (h : R.IsRot) (e : 0 < R 0 0) :
    rotor (R 1 0) = R := by
  have z : 1 - R 1 0 * R 1 0 = R 0 0 ^ 2 :=
    by entries [ortho_tp h.1]
  simp only [rotor, z, Real.sqrt_sq e.le]
  entries [rot_format h]

theorem lever_reg (F : Mat 4) : Reg 1 lever F := by unfold lever; est

end

theorem detect {X B : ℋ (Mat 4)} {t : StableAttractors.X 2}
    (h : Neighbor X B (tilt t))
    (g : Ev (Little X))
    (a : Neighbor (X 2 1) 0 0) :
    Neighbor B (tilt (lever B)) (tilt t) := by
  have eqn : Ev (rotor (X 2 1) = mid X) := by
    have d := h.left.ev (Mat.continuous_det.continuousAt.eventually
      (lt_mem_nhds (by rw [tilt_det]; norm_num : 0 < (tilt t).det)))
    have c : Cv (X 1 1) 1 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h.left 1) 1
    evt [g, d, c.ev (lt_mem_nhds zero_lt_one)] with g d p
    exact rotor_recover (g.rot d) p
  have l : Neighbor (spin (mid X)) (one 4) (one 4) := by
    evrw [← eqn]
    rw [← spin_one, ← rotor_zero]
    exact a.map rotor_reg.spin
  have v : Neighbor (tilt (lever X)) (tilt (lever B)) (tilt t) :=
    h.map (lever_reg _).tilt
  apply h.symm.trans
  have w : Neighbor ((tilt (lever X)).mm (spin (mid X)))
      ((tilt (lever B)).mm (one 4)) ((tilt t).mm (one 4)) :=
    (v.pair l).map (Reg.id.fst.mm Reg.id.snd)
  evrw [← g.mono Little.form] at w
  simpa only [mm_one] using w

/-! ## Applying to a scan -/

namespace Scan

theorem neighbor_excess {B C X Y T : ℋ (Mat 4)} {B₀ X₀ T₀ : Mat 4}
    (l : Neighbor B C B₀) (r : Neighbor X Y X₀) (h : Cv T T₀) (d : X₀.det ≠ 0) :
    Neighbor (excess B X T) (excess C Y T) (excess B₀ X₀ T₀) :=
  ((l.pair r).pair (.self h)).map
    ((Reg.id.fst.snd.invMat d).mm (Reg.id.snd.mm Reg.id.fst.fst))

section

variable {s : ℋ (Scan n)} {c₀ : Cell txJ n}

theorem Good.flows (h : Good s c₀) (j : Fin n) :
    Ev (Flows s.metric 0 (s.leg j).start (s.leg j).stop (s.leg j).z) := by
  simpa using ((h.mimic j).clear .zero).flows

theorem Tuned.angle (h : Tuned s c₀) (j : Fin n) :
    K.Negl (s.log.spin stationI j 2 1) :=
  fun d => .of_dom (((h.read d).dom.clm (.fst ..)).clm (.snd ..) |>.clm (.proj j))

variable [TxBase]

theorem Good.straight (h : Good s c₀) (j : Fin n) :
    ∃ t, (c₀.log flatI).spin flatI j = tilt t := by
  have a := (h.tracks.sound j).angle_rot ambient.limit (c₀.kicks j)
  have z : (c₀.block.cast j).angle = 0 := congrFun h.limit.exact.straight j
  rw [z, rot_zero, spin_one] at a
  obtain ⟨t, e⟩ := a.symm
  rw [one_mm] at e
  exact ⟨t, e⟩
end

def residual [Cur] (s : Scan n) (P : Mat 3) (j : Fin n) : Mat 4 :=
  excess (s.band P j.castSucc).frame (s.band P j.succ).frame (s.par j)

namespace Shuttle

variable [TxBase] [Ladder] {s : ℋ (Scan n)} {c₀ : Cell txJ n} {P : ℋ (Mat 3)}
  (h : Shuttle s c₀ P)
include h

theorem first (j : Fin n) :
    Match (s.metric (event (s.leg j).start (s.leg j).z)) (s.leg j).z.2
      ((s.begin j).frame stationI) (s.band P j.castSucc).frame
      ((c₀.block.cast j).begin.frame flatI) := by
  obtain ⟨z, a, e⟩ := (h.model P j.castSucc).print
  simp only [feed, Fin.snoc_castSucc] at a
  refine Match.marked (i := s.epoch) ⟨h.begin_cv j, ?_⟩ (h.tracks.sound j).first
    ((h.flows j).mono fun w => w.start.metric.temporal) (h.mimic j).start_metric e
  exact .of_dom (.prodMk (.congr .zero (Ev.all (sub_self _).symm)) (a.mono (by norm_num)).dom)

theorem last (j : Fin n) :
    Match (s.metric (event (s.leg j).stop (s.output j))) (s.output j).2
      ((s.finish j).frame stationI) (s.band P j.succ).frame
      (((c₀.block.cast j).finish flatI).frame flatI) := by
  obtain ⟨z, a, e⟩ := (h.model P j.succ).print
  bdrew [h.jump j.succ] only at a
  simp only [land, Fin.cons_succ] at a
  refine Match.marked (i := s.epoch) ⟨h.finish_cv j, ?_⟩ (h.tracks.sound j).last
    ((h.flows j).mono fun w => w.good.metric.temporal) (h.mimic j).stop_metric e
  exact .of_dom (.prodMk (.congr .zero (Ev.all (sub_self _).symm)) (a.mono (by norm_num)).dom)

theorem detection (j : Fin n) :
    Neighbor (s.residual P j) (tilt (lever (s.residual P j))) ((c₀.log flatI).spin flatI j) := by
  obtain ⟨X, x, p⟩ := (h.first j).exact_frame
  obtain ⟨Y, y, q⟩ := (h.last j).exact_frame
  have b : Neighbor (s.log.spin stationI j) (s.residual P j) ((c₀.log flatI).spin flatI j) :=
    neighbor_excess (h.first j).band (h.last j).band (h.par_cv j) (h.last j).det
  have a : Neighbor (s.log.spin stationI j) (excess X Y (s.par j)) ((c₀.log flatI).spin flatI j) :=
    neighbor_excess x y (h.par_cv j) (h.last j).det
  obtain ⟨t, eqn⟩ := h.straight j
  rw [eqn] at a b ⊢
  refine detect (a.symm.trans b) ?_ ?_
  · evt [p, q, h.flows j] with p q w
    have z := Pointing.transport p w
    exact little_relative q.nullFrame z.nullFrame (q.first.trans z.first.symm)
  · have e : Neighbor ((excess X Y (s.par j)) 2 1) (s.log.spin stationI j 2 1) 0 :=
      a.symm.map ((Reg.id.apply 2).apply 1)
    refine e.trans ⟨e.right, ?_⟩
    simp only [sub_zero]
    dominance only [h.angle j]

/-! ## Single-cell transmission -/

theorem link (j : Fin n) :
    Link s.metric (s.leg j) (s.band P j.castSucc) (s.band P j.succ) where
  left :=
    ⟨(h.first j).band.right.tx_bd, h.line _, h.pl_bd _, fun _ _ => h.iso _ _ _, h.start_pos j⟩
  right :=
    ⟨(h.last j).band.right.tx_bd, h.line _, h.pl_bd _, fun _ _ => h.iso _ _ _, h.stop_pos j⟩
  start := h.start j
  stop := h.stop j
  stage hv := h.stage j hv
  plane := h.plane j
  follow := h.follow j
  tame := ((h.detection j).map (lever_reg _)).left.tx_bd
  transport := by
    have cv := (h.last j).band.right
    have w := ((Neighbor.self cv).pair (h.detection j)).map (Reg.id.fst.mm Reg.id.snd)
    refine w.error.congr ?_
    have d := Mat.continuous_det.continuousAt.eventually (eventually_ne_nhds (h.last j).det)
    evt [cv.ev d] with q
    change (s.band P j.succ).frame.mm (s.residual P j) - _ = _
    rw [residual, excess, ← mm_assoc, mm_inv q, one_mm]
    rfl

end Shuttle
end Scan

/-! ## Assembling over all slots -/

open Program

private theorem link_congr {g : ℋ Met} {l l' : ℋ Leg} {b b' d d' : ℋ Band}
    (h : Link g l b d) (e : Ev (l = l' ∧ b = b' ∧ d = d')) :
    Link g l' b' d' := by
  evrw [← e.mono And.left, ← e.mono (fun h => h.2.1), ← e.mono (fun h => h.2.2)]
  exact h

namespace Rig

section

variable [Cur] (r : Rig)

def seamBand (i : ℕ) : Band :=
  (r.seam i).band (r.q.seam i) (r.q.prod i)

def segment (i : ℕ) : Fin (r.q.extent i + 1) → Band :=
  (r.scan (n := r.q.extent i) i (r.q.slot i).cell).band (r.q.prod i)

public def trace : ℕ → Band :=
  stitch r.q.extent r.q.count r.seamBand r.segment

variable {p : Port} (h : r.q.Sound p)
include h

theorem glue (i : ℕ) (hi : i < r.q.count) :
    0 < r.q.extent i ∧
    r.segment i 0 = r.seamBand i ∧
    r.segment i (Fin.last _) = r.seamBand (i+1) := by
  let c : Cell txJ (r.q.extent i) := (r.q.slot i).cell
  have hc : r.q.At i c := here hi
  have hf := h.fits hc
  have npos : 0 < r.q.extent i := (h.works hc).1.length_pos
  have ne : Fin.last (r.q.extent i) ≠ 0 := fun e => npos.ne' (congrArg Fin.val e)
  refine ⟨npos, ?_, ?_⟩
  · rw [segment, Scan.band, ite_eq_left rfl, seamBand, ← hf.left]
    rfl
  · rw [segment, Scan.band, ite_eq_right ne, Fin.lastCases_last, seamBand, ← hf.right, ← hf.prod]
    rfl

theorem trace_at {i n : ℕ} {c : Cell txJ n} (hc : r.q.At i c)
    (j : Fin (n+1)) :
    r.trace (r.q.off i + j) = (r.scan i c).band (r.q.prod i) j := by
  induction hc using At.casesOnAt
  exact stitch_at (r.glue h) ‹_› j

public theorem trace_start :
    r.trace 0 = (r.seam 0).band (gate p) (Mat.one 3) := by
  have e := stitch_seam (r.glue h) (Nat.zero_le _)
  rw [shiftBy_zero, seamBand, h.start, h.prod_start] at e
  exact e

public theorem trace_stop :
    r.trace r.q.wire.n = (r.seam r.q.count).band (dest p) (matrixGoal p) := by
  have e := stitch_seam (r.glue h) le_rfl
  rw [seamBand, h.stop, h.prod_stop] at e
  exact e

end

variable [TxBase] [Ladder] {r : ℋ Rig} {p : ℋ Port}

/-- Through this slot the trace is linked. -/
theorem Running.link (t : Running r p) {i : ℋ ℕ} {n : ℕ} {c : ℋ (Cell txJ n)}
    {c₀ : Cell txJ n} (h : View r.q i c c₀) (u : Scan.Tuned (r.scan i c) c₀)
    (j : Fin n) {k : ℋ ℕ} (e : Ev (k = r.q.off i + j)) :
    Link r.metric (r.q.wire.leg k) (r.trace k) (r.trace (k+1)) := by
  have a : Ev (i ≤ r.q.count) := h.index.mono Nat.le_of_lt
  have hp := (t.safe.fits.and a).mono fun x => x.1.anchored _ x.2
  obtain ⟨p, q⟩ := t.safe.products a
  have z := Scan.Shuttle.link ⟨u, hp, p, q⟩ j
  apply link_congr z
  evt [e, h.here, t.safe.sound] with e h g
  rw [e, h.wire, Nat.add_assoc]
  exact ⟨rfl, (r.trace_at g h j.castSucc).symm, (r.trace_at g h j.succ).symm⟩

public theorem Running.relay (t : Running r p) :
    Relay r.q.wire r.metric r.trace where
  pos := t.safe.sound.mono Sound.pos
  count := t.safe.size
  cut := by
    intro i hi
    evt [hi, t.safe.sound] with hi h
    exact ⟨by simp [Wire.cut, hi], (h.stop_eq hi).symm⟩
  link := by
    intro k hk
    obtain ⟨i, hi⟩ := Ev.exists_iff.mp (hk.mono shiftBy_exists)
    obtain ⟨n, c, c₀, h, u⟩ := t.localize (hi.mono And.left)
    have hj : Ev (∃ j : Fin n, k = r.q.off i + j) := by
      evt [hi, h.here] with hi hc
      rw [← hc.extent]
      exact hi.2
    obtain ⟨j, e⟩ := Ev.exists_finite.mp hj
    exact t.link h u j e

end Rig

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
