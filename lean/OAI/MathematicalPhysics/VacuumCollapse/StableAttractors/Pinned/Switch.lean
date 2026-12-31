module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Hearing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.SecondKernelRehearsal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pour.CalcComplexChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelTrack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Pitch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPinnedPristine -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WKB -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Costs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPullSmooth -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff

-- internal

/-!
# Passage interfaces at varying backgrounds

Short ray tube for crossing a packet line transversally, or going through
the source. Combine tube geometry and WKB, delivering the rules to be
used for microlocal propagation. We also prepare the change of tensor
components to interface with wave tests in lab components. [V] M3–4.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false
open scoped Accelerate
public section
noncomputable section

open Wedge ER Aug Focus Set Filter Topology Ray Pinned.Track
variable {c : Source.Config} {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)}

@[expose] section

/-- Change of tensor components from lab to aligned. -/
structure Frame where
  enter : ℋ (X 4 → Ten ℂ →L[ℂ] Ten ℂ)
  leave : ℋ (X 4 → Ten ℂ →L[ℂ] Ten ℂ)

structure Frame.Valid (A : Frame) (K : Scale) (p : ℋ (Play c)) : Prop where
  left : Ev (∀ x u, A.leave x (A.enter x u) = u)
  right : Ev (∀ x u, A.enter x (A.leave x u) = u)
  smooth : Ev (COn ⊤ A.enter univ ∧ COn ⊤ A.leave univ)
  enter {x : ℋ (X 4)} {y} : Cv x y → K.g.Sym ⊤ A.enter x 1 1
  leave {x : ℋ (X 4)} {y} : Cv x y → K.g.Sym ⊤ A.leave x 1 1
  intertwine : Ev (∀ x ∈ p.D, ∀ u : Field, CAt 2 u x →
    forward (eqn p) (fun y => A.enter y (u y)) x =
      A.enter x (forward p.alignedEqn u x))
  lab : Ev (∀ (f : Field) x, pull p (f ∘ p.psi) x = A.enter x (f x))

/-- Passage availability, including WKB. -/
def Ticket (j : Job c) (K : Scale) (p : ℋ (Play c))
    (U : Set Finger) (I : Set ℝ) (s : ℝ) (line : ℝ → Finger) (cross : Bool) : Prop :=
  (line s).1 ∈ clean j →
  ∀ (r : Burst) (transpose : Bool), (transpose = true → cross = false) →
    r.Aimed K (line s).1 (line s).2 →
    ∀ O ∈ 𝓝 (line s).1,
      ∃ (R : Ride) (calm : ℋ (Set Base)) (u : ℋ Field),
        R.Pass K j.base j.D r (Track.area j.D I cross) cross ∧
        Follows R U I s line ∧ Ev (R.diag ⊆ O) ∧
        (∀ x ∈ clean j, ∀ y : ℋ Base, Ev (y ∈ R.live) → Cv y.2 x → Ev (y ∈ calm)) ∧
        (cross = true → Ev (∀ y ∈ R.live,
          j.D.v y.2 < j.D.lo (j.D.θ y.2) → y ∈ calm)) ∧
        R.Sends K (Track.area j.D I cross) calm (eqn p) r transpose (level c cross) u

end

-- begin internal

/-! ## Changing tensor components -/

namespace Frame

open Packet.Pour

private def side (L : ℂ →L[ℝ] ℝ) : Ten ℂ →L[ℝ] Ten ℝ := .piMap fun _ => L

private def lift (A : Mat 4) : Ten ℂ →L[ℂ] Ten ℂ :=
  chord (pullSym A).toContinuousLinearMap

private theorem lift_smooth : ContDiff ℝ (⊤ : ℕ∞) lift :=
  (chord (I := IdS) (J := IdS)).contDiff.comp smooth_pullSym

private theorem inv_lift {A : Mat 4} (hd : A.det ≠ 0) (u : Ten ℂ) :
    lift A.inv (lift A u) = u := by
  unfold lift
  refine Packet.Pour.split ?_ ?_
  · rw [re_chord, re_chord]; exact pullSym_inv hd _
  · rw [im_chord, im_chord]; exact pullSym_inv hd _

private def create (p : ℋ (Play c)) : Frame where
  enter x := lift (jac p.phi x)
  leave x := lift (jac p.phi x).inv

private theorem proj (L : Wave.LinearEq IdS) (i : ℂ →L[ℝ] ℝ)
    {u : Field} {x : X 4} (hu : CAt 2 u x) :
    side i (forward L u x) = (L x).lhs (side i ∘ u) x :=
  ((L x).lhs_clm i hu).symm

private theorem intertwine [c.Ready] {p : Play c} {x : X 4}
    (hp : Robust.Rechart p) (hx : x ∈ p.D) {u : Field} (hu : CAt 2 u x) :
    forward (eqn p) (fun y => lift (jac p.phi y) (u y)) x =
      lift (jac p.phi x) (forward p.alignedEqn u x) := by
  let w := fun y => lift (jac p.phi y) (u y)
  have hv : CAt 2 (lift ∘ jac p.phi) x :=
    ((lift_smooth.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)).comp x (hp.regP x)
  have hw : CAt 2 w x :=
    ((ContinuousLinearMap.restrictScalarsL ℂ (Ten ℂ) (Ten ℂ) ℝ ℝ).contDiff.contDiffAt.comp
      x hv).clm_apply hu
  have go (i : ℂ →L[ℝ] ℝ)
      (hi : ∀ A v, side i (lift A v) = pullSym A (side i v)) :
      side i (forward (eqn p) w x) =
        side i (lift (jac p.phi x) (forward p.alignedEqn u x)) := by
    have he : side i ∘ w = Robust.mulAct (Robust.jacP p) (side i ∘ u) :=
      funext fun _ => (hi _ _).trans (pullSym_apply ..)
    rw [hi, proj _ _ hw, proj _ _ hu, he, pullSym_apply]
    exact hp.forward hx (hu.clm _)
  exact Packet.Pour.split
    (go Complex.reCLM fun _ _ => re_chord)
    (go Complex.imCLM fun _ _ => im_chord)

end Frame

-- end internal

namespace World
open scoped Source.Config

variable [c.Ready] (h : World v K p)
include h

open Pinned.Frame in
/-- A frame changing tensor components (see `Frame.Valid`). -/
theorem frame : ∃ A : Frame, A.Valid K p := /-impl-/ by
  refine ⟨Frame.create p, ?_⟩
  have hc {x : ℋ (X 4)} {y} (hx : Cv x y) :
      CvJet ⊤ (jac p.phi) x (jac j.base.phi) y :=
    .pi fun i => .pi fun l => ((h.cv_phi hx).pd l (l := ⊤) le_top).apply i
  let := Axes.ofBasis (Module.finBasis ℝ (Mat 4))
  have hd := Robust.rechart h.polyBase
  have hd₀ (y) : (jac j.base.phi y).det ≠ 0 :=
    (h.house.solves.charts.phi_det (by budget c []) _).ne'
  refine ⟨hd.mono fun hp _ _ => inv_lift (hp.det _) _, ?_, ?_, ?_, ?_,
    hd.mono fun hp _ hx _ hu => intertwine hp hx hu, ?_⟩
  · evt [hd]
    intro x u
    rw [show (create p).enter x = lift (jac p.phi x).inv.inv
      from by rw [Mat.inv_inv (hd.det _)]; rfl]
    exact inv_lift (by rw [Mat.det_inv]; exact inv_ne_zero (hd.det _)) u
  · evt [hd, h.smooth_phi] with hp hh
    have hj (x) : CAt ⊤ (jac p.phi) x := jac_reg (by rw [top_add]; exact hh _ trivial)
    exact ⟨fun x _ => lift_smooth.contDiffAt.comp x (hj x),
      fun x _ => lift_smooth.contDiffAt.comp x ((hj x).matInv (hp.det _))⟩
  · intro x y hx
    exact ((CvJet.fixed lift_smooth.contDiffAt (hc hx).val).comp (hc hx)).sym.of_ordinary
  · intro x y hx
    have hl : CAt ⊤ (fun a => lift (Mat.inv a)) (jac j.base.phi y) :=
      lift_smooth.contDiffAt.comp _ (CAt.matInv contDiffAt_id (hd₀ y))
    exact ((CvJet.fixed hl (hc hx).val).comp (hc hx)).sym.of_ordinary
  · evt [hd]
    intro f x
    have he : f (p.psi (p.phi x)) = f x := congrArg f (hd.solves.charts.psi_phi _)
    refine Eq.trans ?_ (congrArg (lift (jac p.phi x)) he)
    funext i
    unfold pull lift
    rw [pullTen_eq, pullTen_eq, Packet.Pour.chord_apply]
    rfl

-- begin internal

private theorem ticket
    {U V : Set Finger} {I s line cross} {H : Halo} {f : ℋ Image}
    (hf : Resolves j K p f)
    (hH : ∀ x d : ℋ (X 4), Ev ((x, d) ∈ V ∧ x ∈ j.arena) → H.At j f cross x d)
    (hl : Leg j.base j.D (U ∩ V) I s line cross) :
    Ticket j K p U I s line cross := by
  intro hc r tr ht hr O hO
  obtain ⟨A, ha, hd⟩ := Halo.clean_dark h hf hc
  obtain ⟨R, hg, hz, hi⟩ := hl K r hr _ (inter_mem hO ha)
  have halo (y : ℋ Base) (hy : Ev (y ∈ R.core)) : H.At j f cross y.2 (R.dψ y) := by
    apply hH
    evt [hy, hz.core, hg.arena] with hy e a
    exact ⟨(e y hy).2, interior_subset (a y hy).1, (a y hy).2⟩
  have diag : Ev (R.diag ⊆ f.dark) :=
    (hi.and hd).mono fun ⟨i, d⟩ _ hx => d (i hx).2
  obtain ⟨u, sends⟩ := (hg.pitch h hf halo diag ht).sends hr.toFast
  refine ⟨R, _, u, hg, ⟨hz.core.mono fun e y hy => (e y hy).1, hz.live⟩,
    hi.mono (fun i _ hx => (i hx).1), ?_, ?_, sends⟩
  · intro x hx y _ cv
    obtain ⟨A', ha', hd'⟩ := Halo.clean_dark h hf hx
    exact (hd'.and (cv.eventually ha')).mono fun ⟨i, e⟩ => i e
  · intro w
    refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
    have k := halo y (hy.mono (·.1))
    evt [hy, k.low w, k.one, hg.sub, (hg.damp w).cove] with hy lo one sub cove
    intro hv
    change y.2 ∈ f.dark
    by_contra h
    exact zero_ne_one (((lo (cove y (sub hy.1)) hv.le).2).symm.trans (one h))

-- end internal

/-- Availability near a transverse ray. -/
theorem amble {σ t : ℝ} {z : Phase 3} (hs : σ ≠ 0) (hz : z.2 ≠ 0)
    (ht : Transverse j t z)
    (U : Set Finger) (hU : U ∈ 𝓝 (finger j.G σ t z)) :
    ∃ I, Session I t ∧ ∀ᶠ x : ℝ × Phase 3 in 𝓝 (t, z),
      Ticket j K p U I x.1 (path j.G σ x.1 x.2) false := /-impl-/ by
  obtain ⟨f, hf⟩ := h.image
  obtain ⟨V, hv, H, hH⟩ := Halo.amble h hf hs hz ht
  have ha := ht.1.1
  rw [Job.arena, interior_inter] at ha
  obtain ⟨I, hi, k⟩ := h.deck.tracks.regular σ t z
    ⟨ha.1, interior_subset ha.2⟩ hs hz _ (inter_mem hU hv)
  refine ⟨I, hi, ?_⟩
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually k] with x hx
  exact ticket h hf hH hx

/-- Availability for a transverse crossing of the source. -/
theorem pass {σ t : ℝ} {z : Phase 3} (hs : σ ≠ 0) (hz : z.2 ≠ 0)
    (hi : z.1 = j.D.o) (ht : (finger j.G σ t z).2 0 ≠ 0)
    (U : Set Finger) (hU : U ∈ 𝓝 (finger j.G σ t z)) :
    ∀ᶠ s in 𝓝[<] t, ∃ I, Session I t ∧ s ∈ I ∧
      Ticket j K p U I s (path j.G σ t z) true := /-impl-/ by
  obtain ⟨f, hf⟩ := h.image
  obtain ⟨V, hv, H, hH⟩ := Halo.pass h hf hs hz hi ht
  filter_upwards [h.deck.tracks.crossing σ t z hi hs hz ht _ (inter_mem hU hv)]
  rintro s ⟨I, hi, his, hk⟩
  exact ⟨I, hi, his, ticket h hf hH hk⟩

end World

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
