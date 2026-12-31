module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentEdge
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo.FifthFarInk
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalInv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPrinters
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Adm
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentSight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra

-- end internal

/-! # Sight geometry and tilt margins: proof

`Ep.edgeKit` below also yields `SightKit`, by inheritance.
See Send.2.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

-- begin internal

namespace FarGeo
open scoped BdRewrite Dominance Est EvRW Price

open Fifth Fifth.Canon Topology Filter
open scoped Accelerate EstAuto

/-- Geometric inputs for verifying EdgeKit. -/
class Press [Epoch] : Prop extends Ink, PhotoExtra, Printers where
  ducts : GoodDucts

attribute [local instance] Press.ducts

/-! ### Centered contact patch -/

lemma row_mm {m n k : ℕ} (A : Mat m n) (B : Mat n k) (i : Fin m) :
    A.mm B i = B.tp.mv (A i) := by
  ext
  simp [Mat.mm_apply, Mat.mv_apply, mul_comm]

lemma keeps_time {F : X 4 → X 4} {x : X 4} (hf : DifferentiableAt ℝ F x)
    (c : ℝ) (hc : ∀ y, F y 0 = y 0 + c) (v : X 4) : (jac F x).mv v 0 = v 0 := by
  let L : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have h : HasFDerivAt (fun y => F y 0) (L.comp (fderiv ℝ F x)) x :=
    L.hasFDerivAt.comp x hf.hasFDerivAt
  simp_rw [hc] at h
  rw [jac_mv]
  exact DFunLike.congr_fun (h.unique (L.hasFDerivAt.add_const _)) v

section
variable [Epoch] {x : ℋ (X 4)}

/-! Under coordinate change, the printing carrier stays null,
future, and parallel to label fibers. -/

abbrev nibVector [Cur] (f : Fibre) (x : X 4) :=
  (print0 f.sender x).inv.mv ((sight f).cov x)

structure Contact [Cur] (f : Fibre) (x : X 4) (i : ℤ) : Prop where
  row : (sight f).cov x = jac (printY f) x 2
  cov : (sight f).cov x = (printJacobian f.sender x).tp.mv
    ((duct f.port i).cov (fromPrint f.sender i x))
  jac : jac (printY f) x =
    (StableAttractors.jac (duct f.port i).labels (fromPrint f.sender i x)).mm (printJacobian f.sender x)
  null : (print0 f.sender x).inv.bil ((sight f).cov x) ((sight f).cov x) = 0
  future : 0 < nibVector f x 0
  along : (StableAttractors.jac (printY f) x).mv (nibVector f x) = 0
  push : (printJacobian f.sender x).mv (nibVector f x) =
    (duct f.port i).k (ER.tensor g0) (fromPrint f.sender i x)

/-! There are three patch sizes in this file:

* World (innermost), where we use the full sight coordinate chart;
* wide patch at exponent -z, for the signal;
* Aperture (outermost), where two-beam intersection to label precision
  implies proximity. Here we exploit linearization: the landing
  estimates work even at the edge of our aperture. -/
abbrev Aperture (x : ℋ (X 4)) := K.Bd (-0.998 * a) x

section
variable [Ladder]

lemma broad (h : World x) : K.Bd (-z) x := (show K.Bd _ x from h).mono (by price)
lemma halo (h : World x) : H.Bd (-0.8) x := by dominance only [broad h]

end

variable [Press] {f : ℋ Fibre}

lemma offset (late : ℋ Bool) (i : ℋ ℤ) {b : ℝ} (hx : K.Bd b x) :
    K.Bd b (fromPrint late i x - fromPrint late i 0) := by
  have g : K.Bd b (x - 0) := by simpa only [sub_zero]
  exact (g.wander_lip (fun u _ => Photo.from_reg late i u)).mono (by price only)

lemma label_eq (f : ℋ Fibre) (i : ℋ ℤ) :
    Ev (∀ x, (duct f.port i).labels (fromPrint f.sender i x) = printY f x) := by
  filter_upwards [Photo.data] with j hj x
  have e := hj.from_shift f.sender 0 i x
  rw [zero_add] at e
  rw [e]
  simp only [printY, duct, mark_zero, Duct.shift_zero, Duct.shift_labels]

lemma sight_tube (hf : Ev (f ∈ fibres)) (i : ℋ ℤ) : DuctGood f.port i :=
  GoodDucts.good i ((fibre_prints hf).mono fun h => h.1)

variable (hf : Ev (f ∈ fibres))
include hf

lemma zero_labels : K.Bd (-0.9) (printY f 0) :=
  (Landings.good 0 (fibre_prints hf)).labels

lemma aperture (hx : Aperture x) (i : ℋ ℤ) :
    Duct.Inside (duct f.port i) (fromPrint f.sender i x) ∧
    Ev ((duct f.port i).time (fromPrint f.sender i x) = fromPrint f.sender i x 0) := by
  have h := (Landings.good i (fibre_prints hf)).aperture
    (x := fromPrint f.sender i x) (by dominance only [offset f.sender i hx])
  exact ⟨h.1, h.2.mono fun g => g.eq_of_nhds⟩

lemma drift (hx : Aperture x) : K.Wander z (-z) (printY f) x := by
  have d := sight_tube hf 0
  have hy := (aperture hf hx 0).1
  have br := (d.clear.sound hy.here).back_drift
  evrw [hy.eq] at br
  exact (br.clm (X.tailL 3)).comp (by est [Photo.from_reg f.sender 0 x])

variable [Ladder]

lemma wide (hx : K.Bd (-z) x) : SightEdge f x := by
  have ha : Aperture x := hx.mono (by price)
  have dr := drift hf ha
  have sz : K.Bd (-z) (printY f x) := by
    have g : K.Bd (-z) (x - 0) := by simpa only [sub_zero]
    have h := g.wander_lip (fun u hu => drift hf (x := u) ((by simpa only [sub_zero] using hu :
      K.Bd (-z) u).mono (by price)))
    dominance only [h, zero_labels hf]
  have sy : K.Sym z (-z) (printY f) x := dr.sym (by dominance only [sz])
  refine ⟨fun i => (aperture hf ha i).1, fun i => (aperture hf ha i).2,
    fun i => offset _ i hx, fun i => (label_eq f i).mono fun h => h x, sz, sy, ?_⟩
  change K.Sym z 0 (fun x i j => pd j (printY f) x i) x
  est

variable (hx : World x)
include hx

lemma contact (i : ℋ ℤ) : Ev (Contact f x i) := by
  have b := wide hf (broad hx)
  have y := b.inside i
  have w := (sight_tube hf i).clear.sound y.here
  filter_upwards [b.sym.uc.diff le_top, y.eq, w.works, w.emb.diff le_top, w.back.diff le_top,
    Photo.data, (Photo.from_reg f.sender i x).uc.diff le_top, pull_print f.sender i x,
    (lens_frame f.sender (halo hx)).1.ne, label_eq f i] with _ dy he m de db g df pp det labs
  have a := m.k_labels de db
  have u := m.eik
  have v := m.future
  rw [he] at a u v db
  obtain ⟨dl, jl⟩ := Duct.jac_labels db
  have row : (sight f).cov x = jac (printY f) x 2 := funext fun j => pd_apply j dy 2
  have jm := jac_comp dl df
  have eq : (duct f.port i).labels ∘ fromPrint f.sender i = printY f := funext labs
  rw [eq, g.jac_from] at jm
  have cov := row.trans (congrFun jm 2)
  rw [row_mm, jl] at cov
  have push : (printJacobian f.sender x).mv (nibVector f x) =
      (duct f.port i).k (ER.tensor g0) (fromPrint f.sender i x) := by
    rw [nibVector, cov, ← pp, Mat.mv_inv_pull_mv _ det]
    rfl
  refine ⟨row, cov, jm, ?_, ?_, ?_, push⟩
  · rw [cov, ← pp, Mat.inv_pull_bil _ det]; exact u
  · rw [← keeps_time df _ (g.from_time _ _) (nibVector f x), g.jac_from, push]
    exact v
  · rw [jm, Mat.mm_mv, push]
    exact a

lemma world_offset : H.Bd (-0.8) (fromPrint f.sender 0 x - fromPrint f.sender 0 0) := by
  dominance only [(wide hf (broad hx)).offset 0]

-- The landing differential is close to the seat differential;
-- also seen in print coordinates for the axial readings below.

lemma right_inv :
    tiltScale.Bd 0 (jac (printY f) x) ∧
    ∃ A : ℋ (Mat 4 3), tiltScale.Bd 0 A ∧ Ev ((jac (printY f) x).mm A = Mat.one 3) := by
  let P : ℋ (Mat 3 4) := jac (duct f.port 0).labels (fromPrint f.sender 0 x)
  let J : ℋ (Mat 4) := printJacobian f.sender x
  have j : IsFrame tiltScale J := (lens_frame f.sender (halo hx)).1
  have h := fibre_prints hf
  have dn : ¬ tiltScale.Lo 0 (P - seatJac f.port f.sender) :=
    tiny ((Landings.good 0 h).derivative (world_offset hf hx))
  obtain ⟨-, s, ⟨A, a, t⟩, -⟩ := Ink.ink h
  have p : tiltScale.Bd 0 P := by dominance only [s, dn]
  have l : IsFrame tiltScale (P.mm A) := by
    apply IsFrame.one.near
    obtain ⟨_, c, b⟩ := Scale.not_lo_iff.mp dn
    evrw [← t]
    simp only [← Mat.sub_mm]
    dominance only [b.mm a, c]
  have eq : Ev (jac (printY f) x = P.mm J) := (contact hf hx 0).mono fun h => h.jac
  evrw [eq]
  refine ⟨by est [j.bd], (J.inv.mm A).mm (P.mm A).inv, by est [j.inv, l.inv], ?_⟩
  filter_upwards [j.ne, l.ne] with i h g
  rw [← Mat.mm_assoc, Mat.mm_assoc P, ← Mat.mm_assoc J, Mat.mm_inv h, Mat.one_mm, Mat.mm_inv g]

lemma cov_bd : tiltScale.Bd 0 ((sight f).cov x) := by
  evrw [(contact hf hx 0).mono fun h => h.row]
  exact (right_inv hf hx).1.coord _

lemma vec_bd : tiltScale.Bd 0 (nibVector f x) := by
  unfold nibVector
  est [(IsFrame.ofAdm (printAdm tiltScale f.sender (halo hx))).inv, cov_bd hf hx]

lemma reading : tiltScale.Lo 0 (jac (printY f) x 0 0) ∧ tiltScale.Lo 0 ((sight f).cov x 0) := by
  have h := fibre_prints hf
  have d := tiny ((Landings.good 0 h).centered (halo hx))
  change ¬ tiltScale.Lo 0 (jac (printY f) x - _) at d
  evrw [(contact hf hx 0).mono fun h => h.row]
  constructor
  · bdrew [d] only []; exact (Ink.ink h).reads
  · bdrew [d] only []; exact (Ink.ink h).cross

lemma crossing {g : ℋ Fibre} (hg : Ev (g ∈ fibres))
    (hs : Ev (f.sender = g.sender)) (hne : Ev (f ≠ g)) :
    tiltScale.Lo 0 ((print0 f.sender x).inv.bil ((sight f).cov x) ((sight g).cov x)) := by
  apply (ink_cross (fibre_prints hf) _ (hne.mono fun h => Fibre.port_injective.ne h)
      (world_offset hf hx)).congr
  · filter_upwards [contact hf hx 0, contact hg hx 0, hs, pull_print f.sender 0 x,
      (lens_frame f.sender (halo hx)).1.ne] with i A B s pp d
    rw [A.cov, B.cov, ← s, ← pp, Mat.inv_pull_bil _ d]
  · evrw [hs]; exact fibre_prints hg

end

/-! ### Outgoing axial direction -/

open Ray

section

variable {S : Scale} {G : ℋ (Mat 4)}

def pole : X 3 := X.cons (-1) 0
lemma pole_ne : pole ≠ 0 := fun h => by simpa [pole] using congrFun h 0
lemma pole_mag (S : Scale) : S.Mag 0 pole := by dominance only [Ev.all pole_ne]

lemma axial {u : ℋ (X 4)} (g : S.g.Adm G) (hs : ¬ S.Lo 0 (speed G 0 pole))
    (hu : S.Bd 0 u) (hl : S.Lo 0 (u 0)) :
    S.Lo 0 (G.inv.bil u (cov G 0 pole)) ∧ S.Lo 0 (G.inv.mv u 1) := by
  -- V (raised axial) is almost along time. Thus pairs appreciably with u.
  let V : ℋ (X 4) := vel G 0 pole
  have vb : S.Bd 0 V := by unfold V; dominance +defeq only [g.vel pole]
  have vm : S.Mag 0 (V 0) := by
    have d : S.g.Dom pole (V 0) := g.lo_vel _
    dominance only [d, pole_mag S, vb.coord 0]
  have sv : Ev (speed G 0 pole = (V 0)⁻¹ • V.tail) :=
    g.temporal.mono fun h => by rw [speed, clock_eq h]
  have vt : ¬ S.Lo 0 V.tail := by
    evrw [sv] at hs; dominance only [hs, vm]
  have l : S.Lo 0 (G.inv.bil u (cov G 0 pole)) := by
    simp only [Mat.bil_eq_dot]
    change S.Lo 0 (u ⬝ᵥ V)
    evrw [Ev.all (X.dot_tail u V)]
    obtain ⟨_, r, b⟩ := Scale.not_lo_iff.mp vt
    dominance +defeq only [hu.tail.dot b, r, vm, hl]
  refine ⟨l, ?_⟩
  -- By Euler, axial covector almost -dx₁; so raised u has appreciable component 1.
  have h0 : ¬ S.Lo 0 (ham G 0 pole) := by
    have id : Ev (ham G 0 pole = pole ⬝ᵥ speed G 0 pole) := g.temporal.mono fun h => by
      rw [dot_speed h ((radicand_zero_pos h).mpr pole_ne), mul_zero, sub_zero]
    obtain ⟨_, r, b⟩ := Scale.not_lo_iff.mp hs
    evrw [id]
    dominance +defeq only [r, (pole_mag S).bd.dot b]
  have id : Ev (G.inv.bil u (cov G 0 pole) = -ham G 0 pole * G.inv.mv u 0 - G.inv.mv u 1) :=
    g.temporal.mono fun h => by
      rw [h.lorentz.symm.inv.bil, Mat.bil_eq_dot, cov, X.dot_tail, X.cons_zero, X.tail_cons,
        pole, X.dot_tail (X.cons _ _)]
      simp [sub_eq_add_neg, X.tail]
  have w : S.Bd 0 (G.inv.mv u 0) := by est [(IsFrame.ofAdm g).inv]
  evrw [id] at l
  dominance only [l, h0, w]

end

lemma near_pair {E : Type} [SeminormedAddCommGroup E] {x y z : ℋ E}
    (a : ¬ K.Lo 0 (x - z)) (b : ¬ K.Lo 0 (y - z)) : ¬ K.Lo 0 (x - y) := by
  evrw [Ev.all (sub_sub_sub_cancel_right x y z).symm]
  dominance only [a, b]

section
variable [Epoch] [Press] {x : ℋ (X 4)}

lemma pole_center (late : ℋ Bool) : ¬ K.Lo 0 (speed (print0 late 0) 0 pole) := by
  have e : Ev (speed (print0 late 0) 0 pole = (rhs (print0 late) 0 0 (0, pole)).1) := by
    filter_upwards [(pixel late .zero).temporal] with i h
    have g : Ray.Good (print0 late) 0 0 (0, pole) := by
      rw [good_null, event, X.cons_zero_zero]
      exact ⟨⟨h.smooth.of_le (by decide), h.eventually_temporal⟩, pole_ne⟩
    rw [g.rhs_fst, event, X.cons_zero_zero]; rfl
  have b : K.Bd (-1) (rhs (print0 late) 0 0 (0, pole)).1 := by
    simpa [pole] using (PhotoExtra.axis_rhs late 0).fst
  evrw [e]
  dominance only [b]

variable [Ladder]

lemma metric_near (late : ℋ Bool) (hx : World x) :
    ¬ K.Lo 0 (print0 late x - print0 late 0) :=
  near_pair (Landings.centered_metric late x (halo hx))
    (Landings.centered_metric late 0 .zero)

lemma pole_small (late : ℋ Bool) (hx : World x) :
    ¬ K.Lo 0 (speed (print0 late x) 0 pole) := by
  have d := metric_near late hx
  have c := ((printAdm K late (halo hx)).direction_lip (printAdm K late .zero)
    (pole_mag K) (pole_mag K)).2
  simp only [sub_self, norm_zero, add_zero] at c
  dominance +defeq only [c, d, pole_center late]

variable {f : ℋ Fibre}

lemma transverse (hf : Ev (f ∈ fibres)) (hx : World x) :
    tiltScale.Lo 0 ((print0 f.sender x).inv.bil ((sight f).cov x)
      (cov (print0 f.sender x) 0 pole)) ∧ tiltScale.Lo 0 (nibVector f x 1) :=
  axial (printAdm _ _ (halo hx)) (tiny (pole_small _ hx))
    (cov_bd hf hx) (reading hf hx).2

lemma out_lo (hf : Ev (f ∈ fibres)) (hx : World x) {ξ : ℋ (X 3)} (h : TestDir ξ) :
    K.Lo 0 ((print0 f.sender x).inv.bil ((sight f).cov x)
      (cov (print0 f.sender x) 0 ξ)) := by
  have m : K.Mag 0 ξ :=
    ⟨h.bd, h.mag.lo.mono_left (Ev.all (norm_le_pi_norm ξ 0))⟩
  have v : K.Mag 0 (-ξ 0 • pole) := by dominance only [h.mag, pole_mag K]
  have d : K.Bd (-(10 * l)) (ξ - -ξ 0 • pole) := by
    apply Scale.Bd.pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [pole, Scale.Bd.zero]
    · simpa [pole] using (h.angle j).mono (neg_le_neg (PrismWindow.p j).1)
  have g := printAdm K f.sender (halo hx)
  have dv := (g.direction_lip g m v).1
  simp only [sub_self, norm_zero, zero_add] at dv
  open scoped ActualSize in
    bdrew +defeq [dv] only [d, rise.bd (cov_bd hf hx), (IsFrame.ofAdm g).inv]
  evrw [h.neg.mono fun h => by
    simpa only [mul_zero] using cov_dil (print0 f.sender x) 0 (neg_nonneg.mpr h.le) pole]
  simp only [Mat.bil_smul_right]
  dominance only [h.mag, rise.lo (transverse hf hx).1]

end

/-! ### Label-longitudinal chart -/

abbrev Win := X 3 × ℝ

/-- Recover tangent by lifting label component, then correcting along V. -/
def rejoin (A : Mat 4 3) (V : X 4) : Win →L[ℝ] X 4 :=
  let base : Win →L[ℝ] X 4 := A.clm.comp (.fst ..)
  base + (ContinuousLinearMap.snd ℝ _ _ -
    (ContinuousLinearMap.proj 1).comp base).smulRight ((V 1)⁻¹ • V)

lemma rejoin_apply (A : Mat 4 3) (V : X 4) (w : Win) :
    rejoin A V w = A.mv w.1 + (w.2 - A.mv w.1 1) • ((V 1)⁻¹ • V) := rfl

lemma rejoin_inv {J : Mat 3 4} {A : Mat 4 3} {V : X 4} {F : X 4 →L[ℝ] Win}
    (ha : J.mm A = Mat.one 3) (hv : J.mv V = 0) (hne : V 1 ≠ 0)
    (hf : ∀ x, F x = (J.mv x, x 1)) :
    Function.LeftInverse (rejoin A V) F ∧ Function.RightInverse (rejoin A V) F := by
  have h : Function.RightInverse (rejoin A V) F := by
    intro x
    rw [hf, rejoin_apply, Mat.mv_add, ← Mat.mm_mv, ha]
    simp [hv, hne]
  have e : Module.finrank ℝ (X 4) = Module.finrank ℝ Win := by simp [Win, X]
  have j : Function.Injective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := F.toLinearMap) e).mpr h.surjective
  exact ⟨fun x => j (h (F x)), h⟩

lemma project {J R : Mat 3 4} {V : X 4} {B : Win → X 4}
    (he : Function.RightInverse B (fun x => (J.mv x, x 1)))
    (hl : Function.LeftInverse B (fun x => (J.mv x, x 1)))
    (hr : ∀ t, R.tp.mv t = B (t, 0))
    (hv : J.mv V = 0) (hn : V 1 ≠ 0) :
    R.mm J.tp = Mat.one 3 ∧ ∀ w : X 4, w ⬝ᵥ V = 0 → J.tp.mv (R.mv w) = w := by
  constructor
  · have g : J.mm R.tp = Mat.one 3 := by
      apply Mat.ext_mv
      intro t
      rw [Mat.mm_mv, hr, Mat.one_mv]
      exact congrArg Prod.fst (he (t, 0))
    simpa using congrArg Mat.tp g
  intro w hw
  have d (x : X 4) : R.tp.mv (J.mv x) = x - (x 1 / V 1) • V := by
    rw [hr]
    simpa [Mat.mv_sub, hv, hn] using hl (x - (x 1 / V 1) • V)
  have a (x : X 4) : x ⬝ᵥ J.tp.mv (R.mv w) = x ⬝ᵥ w := by
    rw [Mat.dot_tp_mv, dotProduct_comm, ← Mat.dot_tp_mv, d, dotProduct_sub, dotProduct_smul, hw]
    simp [dotProduct_comm]
  ext i
  simpa using a (Pi.single i 1)

section
variable [Epoch] {x : ℋ (X 4)}

lemma row_mv [Cur] (f : Fibre) (x : X 4) (t : X 3) :
    (labelRows f x).tp.mv t = fderiv ℝ (sight f).back ((sight f).forward x) (t, 0) := by
  let L := (fderiv ℝ (sight f).back ((sight f).forward x)).comp (.inl ℝ (X 3) ℝ)
  have e : (labelRows f x).tp = Mat.ofCLM L := by
    ext i j
    simp [labelRows, pd, Mat.ofCLM, L]
  rw [e, Mat.mv_ofCLM]; rfl

lemma local_eq (f : ℋ Fibre) :
    Ev ((sight f).back = localInv (sight f).forward 0) := Ev.all rfl

lemma ball (hx : World x) : K.g.Dom (x - 0) (K.val ^ (-0.8 * l)) := by
  unfold World at hx; simp only [sub_zero]
  dominance only [hx]

variable [Press] [Ladder] {f : ℋ Fibre}
variable (hf : Ev (f ∈ fibres))
include hf

lemma forward_jac (hx : World x) :
    Ev (∀ w, fderiv ℝ (sight f).forward x w = ((jac (printY f) x).mv w, w 1)) := by
  filter_upwards [(wide hf (broad hx)).sym.uc.diff le_top] with i d w
  have g := (d.hasFDerivAt.prodMk (ContinuousLinearMap.proj 1).hasFDerivAt).fderiv
  rw [jac_mv]; exact DFunLike.congr_fun g w

lemma forward_reg (hx : World x) : K.Wander z (-z) (sight f).forward x := by
  refine (wide hf (broad hx)).sym.drift.prodMk ?_
  open scoped SymbolEst.Linear in est

lemma inverse (hx : World x) :
    ∃ B : ℋ (Win →L[ℝ] X 4), tiltScale.Bd 0 B ∧
      Ev (Function.LeftInverse B (fderiv ℝ (sight f).forward x) ∧
          Function.RightInverse B (fderiv ℝ (sight f).forward x)) := by
  obtain ⟨-, A, a, ha⟩ := right_inv hf hx
  have lo := (transverse hf hx).2
  refine ⟨rejoin A (nibVector f x), .of_clm fun w hw => ?_, ?_⟩
  · simp only [rejoin_apply]; est [vec_bd hf hx]
  · have n := lo.ne_zero
    filter_upwards [ha, contact hf hx 0, n, forward_jac hf hx] with i j c g v
    exact rejoin_inv j c.along g v

lemma chart : K.g.IsChart ⊤ (sight f).forward 0 (K.val ^ z) (K.val ^ (-0.8 * l)) where
  order := le_top
  cost := by dominance only
  radius := by dominance only
  strict := by dominance only
  drift u hu := by
    simp only [sub_zero] at hu
    have h : World u := by unfold World; dominance only [hu]
    est [forward_reg hf h]
  regular := by
    obtain ⟨B, b, h⟩ := inverse hf (x := 0) Scale.Bd.zero
    exact ⟨B, by dominance only [rise.bd b], h.mono fun g => ⟨g.1, g.2.injective⟩⟩

lemma inverse_reg (hx : World x) : K.Wander z (-z) (sight f).back ((sight f).forward x) := by
  have C := chart hf
  evrw [local_eq f]
  est [C.inv (C.maps (ball hx))]

lemma left_germ (hx : World x) : Ev (∀ᶠ y in 𝓝 x, (sight f).back ((sight f).forward y) = y) := by
  evrw [local_eq f]; exact (chart hf).left_germ (ball hx)

lemma slide (hx : World x) {v : ℋ ℝ} (hv : K.Bd (-0.8 * l) v) :
    World ((sight f).atV x v) ∧
    Ev ((sight f).forward ((sight f).atV x v) = ((sight f).Y x, v)) ∧
    K.g.Dom ((sight f).atV x v - x) (v - x 1) := by
  let F : ℋ (X 4 → Win) := (sight f).forward
  let Y : ℋ Win := ((sight f).Y x, v)
  have e : K.g.Dom (Y - F x) (v - x 1) := by
    apply Gauge.Dom.prodMk
    · simp [Y, F, Sight.forward, Gauge.Dom.zero]
    · exact .refl
  have N : K.g.Dom (Y - F 0) (K.val ^ (-0.8 * l)) := by
    have g : K.g.Dom (F x - F 0) (K.val ^ (-0.8 * l)) := (chart hf).maps (ball hx)
    evrw [Ev.all (sub_add_sub_cancel Y (F x) (F 0)).symm]
    unfold World at hx
    dominance only [g, e, hx.coord 1, hv]
  obtain ⟨b, j⟩ := (chart hf).right_near N
  have p := (chart hf).lower b (ball hx)
  evrw [j] at p
  simp only [sub_zero] at b
  unfold Sight.atV World; evrw [local_eq f]
  refine ⟨?_, j, p.trans ?_⟩
  · dominance +defeq only [b]
  · exact e.norm

lemma rows (hx : World x) :
    tiltScale.Bd 0 (labelRows f x) ∧
    Ev ((labelRows f x).mm (jac (printY f) x).tp = Mat.one 3 ∧
      ∀ w, (print0 f.sender x).inv.bil w ((sight f).cov x) = 0 →
        (jac (printY f) x).tp.mv ((labelRows f x).mv w) = w) := by
  obtain ⟨B, b, h⟩ := inverse hf hx
  have e : Ev (fderiv ℝ (sight f).back ((sight f).forward x) = B) := by
    filter_upwards [left_germ hf hx, (inverse_reg hf hx).uc.diff le_top,
      (forward_reg hf hx).uc.diff le_top, h] with i hl db df hb
    change (sight f).back ∘ (sight f).forward =ᶠ[𝓝 x] id at hl
    have d := hl.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp x db df, fderiv_id] at d
    refine ContinuousLinearMap.ext fun w => ?_
    simpa [hb.2 w] using DFunLike.congr_fun d (B w)
  constructor
  · unfold labelRows pd
    evrw [e]
    exact Scale.Bd.pi fun i => by est
  · have n := (transverse hf hx).2.ne_zero
    filter_upwards [forward_jac hf hx, contact hf hx 0, h, e, n] with i d c hb eb hn
    rw [← eb] at hb
    simp only [Mat.bil_eq_dot]
    exact project (by rw [← funext d]; exact hb.2) (by rw [← funext d]; exact hb.1)
      (row_mv f x) c.along hn

lemma point (hx : World x) : SightPoint f x where
  cov_pull i := by
    evt [contact hf hx i, Photo.data] with c p
    rw [p.jac_from]
    exact c.cov
  cov_eq := (contact hf hx 0).mono fun h => h.row
  cov_sym := by
    change K.Sym z 0 (fun x i => pd i (fun x => printY f x 2) x) x
    est [(wide hf (broad hx)).sym]
  null := (contact hf hx 0).mono fun h => h.null
  future := (contact hf hx 0).mono fun h => h.future
  transverse := rise.lo (transverse hf hx).2
  along := (contact hf hx 0).mono fun h => h.along
  jac_sym := (wide hf (broad hx)).jac_sym
  rows_sym := by
    unfold labelRows
    est [inverse_reg hf hx, forward_reg hf hx]
  rows_left := (rows hf hx).2.mono fun h => h.1
  project := (rows hf hx).2.mono fun h => h.2

lemma ok : Sight.Ok (sight f) (nom f.sender) where
  phi_reg x hx := by
    change K.Wander z (-z) (fun x => printY f x 2) x
    est [(wide hf (broad hx)).sym]
  Y_reg x hx := (wide hf (broad hx)).sym.drift
  back_reg _ := inverse_reg hf
  eikonal x hx := by
    have p := (point hf hx).null
    simp only [Mat.bil_eq_dot] at p
    simp only [Sight.vec, nom_tensor]; evrw [p]; exact .zero
  along x hx := by
    simp only [Sight.vec, nom_tensor]
    change K.Negl ((jac (printY f) x).mv _)
    evrw [(point hf hx).along]; exact .zero
  transverse x hx := by simpa only [Sight.vec, nom_tensor] using (point hf hx).transverse
  left_inv x hx := (left_germ hf hx).mono fun h => h.self_of_nhds
  right_inv _ hx _ hv := (slide hf hx hv).2.1
  closed _ hx _ hv := (slide hf hx hv).1

lemma prism (hx : Prism x) {v : ℋ ℝ} (hv : K.Bd (-j) v) :
    Prism ((sight f).atV x v) := by
  have g : K.Bd (-j) (x 1) := by simpa only [prismR_succ, prismX_zero] using! hx (Fin.succ 0)
  have p := (slide hf (hx.bd.mono (by price)) (hv.mono (by price))).2.2
  have r : Prism ((sight f).atV x v - x) := Prism.of_bd (by dominance only [p, g, hv])
  simpa using r.add hx

end

/-! ### Skew lines

`heading`: ray direction with unit component 1. If lines f from q
and g from r meet (to label precision) at x, analyze the
displacements x-q and x-r at their joint scale d. If tail(q-r) and
label errors are power-smaller, both displacements linearize to
a *common* parameter t times the respective heading, modulo these
power-small relative errors. Hence t times the difference of heading
tails is too small, contradiction since the headings are separated
even after dropping the clock component.
-/

section
variable [Epoch]

-- Null direction normalized at coordinate 1

abbrev coeff [Cur] (f : Fibre) := (nibVector f 0 1)⁻¹
abbrev heading [Cur] (f : Fibre) := coeff f • nibVector f 0

lemma vertex_world : World 0 := Scale.Bd.zero

variable [Press] {f : ℋ Fibre} (hf : Ev (f ∈ fibres))
  {x y : ℋ (X 4)} {d : ℝ}
include hf

lemma jac_near (hx : Aperture x) : ¬ K.Lo 0 (jac (printY f) x - jac (printY f) 0) :=
  let h := Landings.good 0 (fibre_prints hf)
  near_pair (h.centered (by dominance only [hx])) (h.centered .zero)

lemma linear (hx : Aperture x) (hy : Aperture y) (h : K.Bd d (y - x)) :
    ¬ K.Lo d (printY f y - printY f x - (jac (printY f) 0).mv (y - x)) := by
  have aperture' (u : ℋ (X 4)) (hu : Ev (u ∈ segment ℝ x y)) : Aperture u := by
    dominance only [hx, (hy.sub hx).segment_left hu]
  obtain ⟨u, hu, hg⟩ := mvt_offset (f := printY f) ((jac (printY f) 0).mv (y - x))
    (fun u hu => (drift hf (aperture' u hu)).uc.diff le_top)
  simp only [← jac_mv, ← Mat.sub_mv] at hg
  obtain ⟨_, c, b⟩ := Scale.not_lo_iff.mp (jac_near hf (aperture' u hu))
  dominance +defeq only [b.mv h, c, hg]

variable [Ladder]

lemma address (hx : K.Bd (-l) x) (hy : K.Bd (-l) y)
    (ht : K.Lo (-l) ((x - y) 0)) (hs : K.Bd (-1.2 * l) (X.tail (x - y))) :
    K.Lo (-l) (printY f x 0 - printY f y 0) := by
  have v : K.Lo (-l) ((jac (printY f) 0).mv (x - y) 0) := by
    change K.Lo (-l) (jac (printY f) 0 0 ⬝ᵥ (x - y))
    evrw [Ev.all (X.dot_tail (jac (printY f) 0 0) (x - y))]
    dominance +defeq only [((point hf vertex_world).jac_sym.kval.coord 0).tail.dot hs,
      rise.lo (reading hf vertex_world).1, ht]
  change K.Lo (-l) ((printY f x - printY f y) 0)
  have b := linear hf (hy.mono (by price)) (hx.mono (by price)) (hx.sub hy)
  bdrew [b] only []
  exact v

lemma coeff_mag : K.Mag 0 (coeff f) := by
  have h : K.Mag 0 (nibVector f 0 1) :=
    ⟨(rise.bd (vec_bd hf vertex_world)).coord 1, (point hf vertex_world).transverse⟩
  simpa only [neg_zero] using h.inv

lemma heading_bd : K.Bd 0 (heading f) := by
  unfold heading
  dominance only [coeff_mag hf, rise.bd (vec_bd hf vertex_world)]

lemma heading_one : Ev (heading f 1 = 1) :=
  (point hf vertex_world).transverse.ne_zero.mono fun h => inv_mul_cancel₀ h

lemma along_heading (hx : Aperture x) (hy : Aperture y) (h : K.Bd d (y - x))
    (tiny : ¬ K.Lo d (printY f y - printY f x))
    (t : ℋ ℝ) (ht : ¬ K.Lo d ((y - x) 1 - t)) :
    ¬ K.Lo d (y - x - t • heading f) := by
  obtain ⟨B, b, e⟩ := inverse hf vertex_world
  have eq : Ev (B ((jac (printY f) 0).mv (y - x), (y - x) 1 - t) = y - x - t • heading f) := by
    evt [e, forward_jac hf vertex_world, (point hf vertex_world).along, heading_one hf]
      with e j a one
    have p := e.1 (y - x - t • heading f)
    rw [j, Mat.mv_sub, Mat.mv_smul, Pi.sub_apply, Pi.smul_apply, one] at p
    simpa [heading, a] using p
  evrw [← eq]
  have m : ¬ K.Lo d ((jac (printY f) 0).mv (y - x)) := by dominance only [linear hf hx hy h, tiny]
  bdrew [m, ht] only [rise.bd b]
  simp only [sub_self, Prod.mk_zero_zero, map_zero]
  dominance only

/-- The difference of headings has appreciable norm square (Lorentz),
by nullity and cross-pairing. Even dropping component 0 it must be
appreciable, since the lowered covector has tiny component 0. -/
lemma heading_sep {g : ℋ Fibre} (hg : Ev (g ∈ fibres))
    (hs : Ev (f.sender = g.sender)) (hne : Ev (f ≠ g)) :
    K.Lo 0 (X.tail (heading f - heading g)) := by
  let u : ℋ (X 4) := coeff f • (sight f).cov 0 - coeff g • (sight g).cov 0
  let G : ℋ (Mat 4) := print0 f.sender 0
  have adm : K.g.Adm G := printAdm _ _ .zero
  have uf := coeff_mag hf
  have ug := coeff_mag hg
  have bd : K.Bd 0 u := by
    unfold u
    dominance only [uf, ug, rise.bd (cov_bd hf vertex_world), rise.bd (cov_bd hg vertex_world)]
  have raise : Ev (G.inv.mv u = heading f - heading g) := by
    evt [hs]
    simp [G, u, heading, nibVector, hs, Mat.mv_sub]
  have clock : ¬ K.Lo 0 (u 0) := by
    intro l
    have r := (axial adm (pole_center _) bd l).2
    apply Ev.not_iff.mp r.ne_zero
    evt [raise, heading_one hf, heading_one hg] with r i j
    simp only [r, Pi.sub_apply, i, j, sub_self]
  have cross : K.Lo 0 (G.inv.bil ((sight f).cov 0) ((sight g).cov 0)) :=
    rise.lo (crossing hf vertex_world hg hs hne)
  have energy : K.Lo 0 (G.inv.bil u u) := by
    have h := (((K.const_mag (show (-2 : ℝ) ≠ 0 by norm_num)).mul uf).mul ug).lo.mul cross
    apply (h.mono (by norm_num)).congr
    evt [adm.temporal, (point hf vertex_world).null, (point hg vertex_world).null, hs]
      with ht nullF nullG hs
    rw [← hs] at nullG
    simp only [G, u, Mat.bil_sub_left, Mat.bil_sub_right, Mat.bil_smul_left,
      Mat.bil_smul_right, nullF, nullG, smul_eq_mul]
    rw [ht.lorentz.symm.inv.bil ((sight g).cov 0) ((sight f).cov 0)]
    ring
  simp only [Mat.bil_eq_dot] at energy
  evrw [raise, Ev.all (X.dot_tail u (heading f - heading g))] at energy
  by_contra h
  obtain ⟨_, r, b⟩ := Scale.not_lo_iff.mp h
  dominance +defeq only [energy, clock, r, bd.tail.dot b,
    ((heading_bd hf).sub (heading_bd hg)).coord 0]

lemma skew {g : ℋ Fibre} (hg : Ev (g ∈ fibres))
    (hs : Ev (f.sender = g.sender)) (hne : Ev (f ≠ g))
    {q r : ℋ (X 4)} {b : ℝ}
    (hq : Aperture q) (hr : Aperture r) (hx : Aperture x)
    (tail : K.Bd b (X.tail (q - r)))
    (hf' : K.Bd b (printY f x - printY f q))
    (hg' : K.Bd b (printY g x - printY g r)) :
    K.Bd b (q - r) ∧ K.Bd b (x - q) := by
  suffices K.Bd b (‖x - q‖ + ‖x - r‖) by
    have h : K.Bd b (x - q) := by dominance only [this]
    exact ⟨h.sub_flip.sub_tri (by dominance only [this]), h⟩
  by_contra m
  obtain ⟨d, hd⟩ := ((hx.sub hq).norm.add (hx.sub hr).norm).modt.mag (fun h => m (h b))
  have lt : b < d := lt_of_not_ge fun h => m (hd.bd.mono h)
  let t : ℋ ℝ := (x - q) 1
  have df := along_heading hf hq hx (d := d) (by dominance only [hd])
    (by dominance only [lt, hf']) t (by simp only [t, sub_self]; dominance only)
  have dg := along_heading hg hr hx (d := d) (by dominance only [hd])
    (by dominance only [lt, hg']) t (by
      simp only [t, ← Pi.sub_apply, sub_sub_sub_cancel_left]
      change ¬ K.Lo d ((X.tail (q - r)) 0)
      dominance only [lt, tail.coord 0])
  have near : ¬ K.Lo d (X.tail (t • (heading g - heading f))) := by
    simp only [smul_sub]
    bdrew [← df, ← dg] only []
    simp only [sub_sub_sub_cancel_left]
    exact Scale.not_lo_iff.mpr ⟨_, lt, tail⟩
  simp only [X.tail_smul] at near
  have small : ¬ K.Lo d t := by
    dominance +defeq only [near, heading_sep hg hf (hs.mono Eq.symm) (hne.mono Ne.symm)]
  dominance only [df, dg, hd, small, heading_bd hf, heading_bd hg]

/-! The transverse modulation-direction test at a dab is again measured
at center: push the exact raised frequency to identify duct tangent,
then use stability of Jacobian and raised frequency. -/

lemma jac_ray {g : ℋ Fibre} (hg : Ev (g ∈ fibres)) {p : ℋ Bool}
    (hs : Ev (f.sender = p)) (hs' : Ev (g.sender = p))
    {q : ℋ (X 4)} (hq : World q) (i : ℋ ℤ) :
    ∃ c : ℋ ℝ, K.Bd 0 c ∧
      Ev ((jac (printY f) q).mv (nibVector g q) =
        c • (jac (duct f.port i).labels (fromPrint p i q)).mv
          (pd 0 (duct g.port i).emb ((duct g.port i).back (fromPrint p i q)))) := by
  have y := (wide hg (broad hq)).inside i
  have w := (sight_tube hg i).clear.sound y.here
  refine ⟨_, (w.k.bd.div w.speed.lo).mono (sub_zero _).le, ?_⟩
  evt [contact hf hq i, contact hg hq i, w.works, y.eq, hs, hs'] with A B h e hs hs'
  have t := h.tangent
  rw [e] at t ⊢
  rw [A.jac, Mat.mm_mv, hs, ← hs', B.push, ← Mat.mv_smul, ← t]

lemma direction {g : ℋ Fibre} (hg : Ev (g ∈ fibres))
    {q : ℋ (X 4)} (hq : World q)
    {v : ℋ (X 3)} (hv : K.Bd 0 v)
    (ht : K.Lo 0 ((jac (printY f) 0).tp.mv v ⬝ᵥ printRay g)) :
    K.Lo 0 ((jac (printY f) q).mv (nibVector g q) ⬝ᵥ v) := by
  let H := IsFrame.ofAdm (printAdm K g.sender .zero)
  have ap : Aperture q := (broad hq).mono (by price)
  unfold nibVector
  evrw [(point hg hq).cov_eq]
  let H' := IsFrame.ofAdm (printAdm K g.sender (halo hq))
  bdrew +defeq [jac_near hf ap, H.near_inv (metric_near _ hq), jac_near hg ap] only
    [hv, (point hf hq).jac_sym.kval, (point hg vertex_world).jac_sym.kval,
      H.bd, H.det, H'.bd, H'.det]
  apply ht.congr
  evt []
  rw [dotProduct_comm, Mat.dot_tp_mv, dotProduct_comm]
  rfl

end

variable [Epoch] [Press] [Ladder]

/-! ### Assembly -/

lemma regular {l : ℋ Loom} (hl : Ev (l ∈ looms)) : Trio.Regular tiltScale (baseTrio l) := by
  have mem (b : Bool) : Ev (l.beam b ∈ fibres) := by simpa
  have w := vertex_world
  have g := printAdm tiltScale l.sender (halo w)
  have f := IsFrame.ofAdm g
  have ab := crossing (mem false) w (mem true) (Ev.all (by simp)) (Ev.all (Loom.beam_ne l))
  have ak := (transverse (mem false) w).1
  have bk := (transverse (mem true) w).1
  have an := (point (mem false) w).null
  have bn := (point (mem true) w).null
  simp only [Loom.sender_beam] at ab ak bk an bn
  refine ⟨?_, ?_, f.det, ab, ak, bk⟩
  · filter_upwards [g.temporal, an, bn, ab.ne_zero, ak.ne_zero, bk.ne_zero] with i h a b s t u
    refine ⟨h.lorentz, a, b, ?_, s, t, u⟩
    exact (inv_bil_cov h ((radicand_zero_pos h).mpr pole_ne).le).trans (neg_zero)
  · unfold baseTrio
    have kb : tiltScale.Bd 0 (cov (print0 l.sender 0) 0 (X.cons (-1) 0)) := by
      unfold cov
      have hb : tiltScale.Bd 0 (ham (print0 l.sender 0) 0 (X.cons (-1) 0)) :=
        by dominance +defeq only [g.ham (X.cons (-1) 0)]
      est
    est [f.bd, cov_bd (mem false) w, cov_bd (mem true) w]

lemma kit : EdgeKit where
  ok := ok
  point := fun hf _ hx => point hf hx
  prism_atV := fun hf _ hx _ hv => prism hf hx hv
  prism_foot := fun hf _ hx => prism hf hx .zero
  cross := fun hf hg hs hn _ hx => rise.lo (crossing hf hx hg hs hn)
  outLo := fun hf _ hx _ hv => out_lo hf hx hv
  wide := fun hf _ hx => wide hf hx
  margins hf := ⟨(right_inv hf vertex_world).1, (rows hf vertex_world).1⟩
  regular := regular
  address := fun hf _ _ => address hf
  intersection {p f g} hf hg hs hs' hn _ _ x i _ hq hq' hx h F G := by
    have e (f : ℋ Fibre) (hs : Ev (f.sender = p)) :
        Ev (printY f (toPrint p i x) = (duct f.port i).labels x) := by
      evt [Photo.data, label_eq f i, hs] with photo he hs
      rw [← he, hs, photo.from_to]
    refine skew hf hg (by evt [hs, hs']; rw [hs, hs']) hn
      (hq.mono (by price)) (hq'.mono (by price)) ?_ h ?_ ?_
    · apply ((hx.wander_lip (fun u _ => Photo.to_reg p i u)).mono (by price)).congr
      evt [Photo.data] with photo
      rw [photo.to_from, sub_zero]
    · evrw [e f hs]; exact F
    · evrw [e g hs']; exact G
  transverse hf hg hs hs' q hq _ hv ht i := by
    have w : World q := hq.mono (by price)
    have s := direction hf hg w hv ht
    obtain ⟨c, b, e⟩ := jac_ray hf hg hs hs' w i
    evrw [e] at s
    simp only [smul_dotProduct, smul_eq_mul] at s
    dominance +defeq only [s, b]

end FarGeo

-- end internal

public theorem edgeKit : Usually EdgeKit := /-impl-/ by
  filter_upwards [ladder, FarGeo.ink_ready, photoExtra, printers, goodDucts] with e _ _ _ _ d
  let : FarGeo.Press := ⟨d⟩
  exact FarGeo.kit

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
