module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
public import OAI.Analysis.Fourier.RectangularTorus.Lattice
import OAI.Analysis.Fourier.RectangularTorus.Periodize

/-!
# Motions on the torus

Periodic displacement means that translation by any lattice vector commutes
with the action. A motion supported in a concentric ball strictly inside the fundamental box
can be periodized, retaining the velocity on the box, joint jet bounds, and composition laws.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Set Metric Filter Function
open scoped Topology ContDiff

namespace VolumePreserving
open scoped FastNormed FastVector

namespace Motion

/-- Periodic displacement. -/
def Per (F : Motion) (L : ℝ) : Prop :=
  ∀ t, IsPer L (F t - id)

/-- Single-time periodization. We record agreement as germs on the box, so
that derivatives transfer immediately. -/
structure Tiled (L : ℝ) (f p : R3 → R3) : Prop where
  periodic : IsPer L (p - id)
  germ {x} : x ∈ perBox L → p =ᶠ[𝓝 x] f

/-- Slice-by-slice periodization with spatial germ agreement. -/
def IsPeriodization (F P : Motion) (L : ℝ) : Prop :=
  ∀ t, Tiled L (F t) (P t)

open Classical in
/-- Periodization, intended for motions supported in a ball strictly inside
the fundamental box. -/
def per (F : Motion) (L : ℝ) : Motion :=
  if h : ∃ P, F.IsPeriodization P L then h.choose else F

/-! ## Periodic displacement -/

variable {F G : Motion} {L r : ℝ}

private theorem disp_iff {f : R3 → R3} {x v} :
    (f - id : R3 → R3) (x + v) = (f - id : R3 → R3) x ↔ f (x + v) = f x + v := by
  rw [Pi.sub_apply, id_eq, sub_eq_iff_eq_add, Pi.sub_apply, id_eq,
    ← add_assoc, sub_add_cancel]

private theorem disp_comp {p q : R3 → R3} (hp : IsPer L (p - id)) (hq : IsPer L (q - id)) :
    IsPer L (q ∘ p - id) := by
  intro i x
  refine disp_iff.mpr ?_
  rw [comp_apply, disp_iff.mp (hp i x)]
  exact disp_iff.mp (hq i (p x))

theorem per_iff :
    F.Per L ↔ ∀ t i x, F t (x + L • unitVec i) = F t x + L • unitVec i :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => disp_iff

theorem per_refl : refl.Per L :=
  per_iff.mpr fun _ _ _ => rfl

namespace Per

theorem add (h : F.Per L) (t i x) :
    F t (x + L • unitVec i) = F t x + L • unitVec i :=
  per_iff.mp h t i x

theorem perShift (h : F.Per L) (t x k) :
    F t (x + perShift L k) = F t x + perShift L k :=
  disp_iff.mp ((h t).perShift x k)

theorem comp (h : F.Per L) (t) {E : Type*} {f : R3 → E} (hf : IsPer L f) :
    IsPer L (f ∘ F t) := by
  intro i x
  rw [Function.comp_apply, h.add, hf]
  rfl

theorem symm (h : F.Per L) : F.symm.Per L := by
  refine per_iff.mpr fun t i x => (F.bijective t).1 ?_
  rw [F.apply_symm_apply, h.add, F.apply_symm_apply]

theorem trans (h : F.Per L) (g : G.Per L) : (F.trans G).Per L :=
  fun t => disp_comp (p := F t) (q := G t) (h t) (g t)

theorem velocity (h : F.Per L) (t) : IsPer L (F.velocity t) := by
  intro i x
  simp only [Motion.velocity, h.symm.add, h.add, deriv_add_const]

/-- Avoidance of a ball by the image, modulo periods, transfers back along
an ordinary local inclusion estimate. -/
theorem perDist_transfer
    (h : F.Per L) (hL : 0 < L) (t) {z y u r s}
    (hm : ∀ x ∈ ball z r, dist (F t x) u < s)
    (hs : s ≤ perDist L u (F t y)) : r ≤ perDist L z y := by
  rw [perDist_comm]
  obtain ⟨k, e⟩ := exists_perDist_eq hL y z
  rw [e]
  by_contra! hx
  rw [perDist_comm] at hs
  apply (hm _ hx).not_ge
  rw [h.perShift]
  exact hs.trans (perDist_le_shift ..)

end Per

private theorem disp_isPer_fderiv {f : R3 → R3} (h : IsPer L (f - id)) :
    IsPer L (fderiv ℝ f) := by
  intro i x
  rw [← fderiv_comp_add_right, show (fun y => f (y + L • unitVec i)) =
      (fun y => f y + L • unitVec i) from funext fun y => disp_iff.mp (h i y),
    fderiv_add_const]

theorem Per.fderiv (h : F.Per L) (t) : IsPer L (fderiv ℝ (F t)) :=
  disp_isPer_fderiv (h t)

/-! ## The periodization relation
Operating at a single time slice lets us prove multiplicativity and uniqueness
before worrying about existence; this will easily give the inverse in the
periodic construction.
-/

namespace Tiled
variable {f g p q : R3 → R3}

theorem one : Tiled L id id :=
  ⟨per_refl 0, fun _ => EventuallyEq.rfl⟩

theorem eq_of_eq (h : Tiled L f p) (k : Tiled L g q) (hL : 0 < L) (e : f = g) : p = q := by
  apply (sub_left_inj (a := id)).mp
  refine IsPer.ext hL h.periodic k.periodic (fun _ hx => ?_)
  rw [Pi.sub_apply, Pi.sub_apply, (h.germ hx).eq_of_nhds, (k.germ hx).eq_of_nhds, e]

theorem trans (h : Tiled L f p) (k : Tiled L g q)
    (hf : Continuous f) (hm : MapsTo f (perBox L) (perBox L)) : Tiled L (g ∘ f) (q ∘ p) :=
  ⟨disp_comp h.periodic k.periodic,
   fun hx => ((h.germ hx).fun_comp q).trans ((k.germ (hm hx)).comp_tendsto hf.continuousAt)⟩

end Tiled

theorem SupportedIn.mapsTo_perBox (h : F.SupportedIn (closedBall 0 r)) (hr : r < L / 2)
    (t) : MapsTo (F t) (perBox L) (perBox L) :=
  (h.mono ((closedBall_subset_ball hr).trans (ball_subset_perBox L))).mapsTo t

namespace IsPeriodization
variable {P : Motion}

theorem per (h : F.IsPeriodization P L) : P.Per L := fun t => (h t).periodic

theorem eventuallyEq (h : F.IsPeriodization P L) (t) {x} (hx : x ∈ perBox L) :
    P t =ᶠ[𝓝 x] F t :=
  (h t).germ hx

theorem eq (h : F.IsPeriodization P L) (t) {x} (hx : x ∈ perBox L) :
    P t x = F t x :=
  (h.eventuallyEq t hx).eq_of_nhds

theorem eq_of_eq (h : F.IsPeriodization P L) {Q : Motion} (g : G.IsPeriodization Q L)
    (hL : 0 < L) {t s} (ht : F t = G s) : P t = Q s :=
  (h t).eq_of_eq (g s) hL ht

theorem unique {Q : Motion} (h : F.IsPeriodization P L) (g : F.IsPeriodization Q L)
    (hL : 0 < L) : P = Q :=
  Motion.ext fun t => congrFun (h.eq_of_eq g hL (s := t) rfl)

theorem id (h : F.IsPeriodization P L) (hL : 0 < L) {t} (ht : F t = id) :
    P t = id :=
  (h t).eq_of_eq Tiled.one hL ht

theorem isMove (h : F.IsPeriodization P L) (hL : 0 < L) {a b} (hF : F.IsMove a b) :
    P.IsMove a b :=
  ⟨fun t ht => h.id hL (hF.start t ht), fun t ht => h.eq_of_eq h hL (hF.stop t ht)⟩

theorem trans (h : F.IsPeriodization P L) {Q} (k : G.IsPeriodization Q L)
    (s : F.SupportedIn (closedBall 0 r)) (room : r < L / 2) :
    (F.trans G).IsPeriodization (P.trans Q) L :=
  fun t => (h t).trans (k t) (F.diff t).continuous (s.mapsTo_perBox room t)

theorem symm (h : F.IsPeriodization P L) (s : F.SupportedIn (closedBall 0 r))
    (room : r < L / 2) : F.symm.IsPeriodization P.symm L := by
  refine fun t => ⟨h.per.symm t, fun {x} hx => ?_⟩
  have e := h.eventuallyEq t (s.symm.mapsTo_perBox room t hx)
  filter_upwards [(F.symm.diff t x).continuousAt.eventually e] with y hy
  apply (P.bijective t).1
  rw [P.apply_symm_apply, hy, F.apply_symm_apply]

theorem freeze (h : F.IsPeriodization P L) (b) :
    (F.freeze b).IsPeriodization (P.freeze b) L := fun _ => h b

theorem rebase (h : F.IsPeriodization G L)
    (s : F.SupportedIn (closedBall 0 r)) (room : r < L / 2) (b : ℝ) :
    ((F.symm.freeze b).trans F).IsPeriodization ((G.symm.freeze b).trans G) L :=
  ((h.symm s room).freeze b).trans h (s.symm.freeze b) room

end IsPeriodization

/-! ## Construction -/

private def tile (F : Motion) (L t : ℝ) : R3 → R3 :=
  periodize L (F t - id) + id

namespace SupportedIn

private theorem support (h : F.SupportedIn (closedBall 0 r)) (t) :
    support (F t - id) ⊆ closedBall 0 r :=
  support_subset_iff'.mpr fun x hx => sub_eq_zero.mpr (h t x hx)

variable (h : F.SupportedIn (closedBall 0 r)) (hL : 0 < L) (hr : r < L / 2)
include h hL hr

private theorem tiled (t) : Tiled L (F t) (tile F L t) where
  periodic := by
    rw [tile, add_sub_cancel_right]; exact isPer_periodize _ _
  germ hx := by
    filter_upwards [periodize_eventuallyEq hL hr (h.support t) hx] with y hy
    rw [tile, Pi.add_apply, hy, Pi.sub_apply, sub_add_cancel]

private theorem tile_smooth : ContDiff ℝ ∞ (uncurry (tile F L)) :=
  (periodize_contDiff_joint hL hr h.support (F.smooth.sub contDiff_snd)).add contDiff_snd

private theorem tile_left (t x) :
    tile F.symm L t (tile F L t x) = x := by
  have p := (h.tiled hL hr t).trans (h.symm.tiled hL hr t)
    (F.diff t).continuous (h.mapsTo_perBox hr t)
  exact congrFun (p.eq_of_eq Tiled.one hL (funext (F.symm_apply_apply t))) x

/-- Periodization exists, hence our selector realizes it. -/
theorem periodization : F.IsPeriodization (F.per L) L := by
  have he : ∃ P, F.IsPeriodization P L := by
    let P : Motion :=
      { toFun := tile F L
        invFun := tile F.symm L
        left_inv := h.tile_left hL hr
        right_inv := h.symm.tile_left hL hr
        smooth := h.tile_smooth hL hr
        smooth_inv := h.symm.tile_smooth hL hr
        det := by
          intro t x
          obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL x
          have p := h.tiled hL hr t
          rw [← (disp_isPer_fderiv p.periodic).perShift x k, (p.germ hk).fderiv_eq, F.det] }
    exact ⟨P, h.tiled hL hr⟩
  rw [per, dite_eq_left he]; exact he.choose_spec

/-! ## Formulas -/

theorem per_apply (t) {x} (hx : x ∈ perBox L) : F.per L t x = F t x :=
  (h.periodization hL hr).eq t hx

theorem symm_per : (F.per L).symm = F.symm.per L :=
  ((h.periodization hL hr).symm h hr).unique (h.symm.periodization hL hr) hL

theorem freeze_per (t) : (F.per L).freeze t = (F.freeze t).per L :=
  ((h.periodization hL hr).freeze t).unique ((h.freeze t).periodization hL hr) hL

theorem trans_per (g : G.SupportedIn (closedBall 0 r)) :
    (F.per L).trans (G.per L) = (F.trans G).per L :=
  ((h.periodization hL hr).trans (g.periodization hL hr) h hr).unique
    ((h.trans g).periodization hL hr) hL

theorem velocity_per_apply (t) {x} (hx : x ∈ perBox L) :
    (F.per L).velocity t x = F.velocity t x := by
  have hy := h.symm.mapsTo_perBox hr t hx
  simp only [Motion.velocity, h.symm_per hL hr, h.symm.per_apply hL hr t hx,
    fun s => h.per_apply hL hr s hy]

theorem velocity_per (t) : (F.per L).velocity t = periodize L (F.velocity t) := by
  refine IsPer.ext hL ((h.periodization hL hr).per.velocity t) (isPer_periodize _ _) ?_
  have hv : Function.support (F.velocity t) ⊆ closedBall 0 r :=
    support_subset_iff'.mpr fun _ => h.velocity t
  exact fun _ hx => (h.velocity_per_apply hL hr t hx).trans
    (periodize_of_mem hL hr hv hx).symm

theorem disp_per : (F.per L).disp = uncurry (fun t => periodize L (F t - id)) := by
  funext ⟨t, x⟩
  rw [disp, (h.periodization hL hr t).eq_of_eq (h.tiled hL hr t) hL rfl]
  exact add_sub_cancel_right ..

private theorem jetNorm_per {k σ ρ A} (hj : ∀ z, JetBoundAt k σ ρ F.disp z A) :
    ∀ z, JetBoundAt k σ ρ (F.per L).disp z A := by
  rw [h.disp_per hL hr]
  exact periodize_jetNorm_joint hL hr h.support hj

end SupportedIn

theorem Bound.to_periodic {P} (h : F.Bound P) (hs : F.SupportedIn (closedBall 0 r))
    (hL : 0 < L) (hr : r < L / 2) : (F.per L).Bound P where
  one_le := h.one_le
  fwd k := hs.jetNorm_per hL hr (h.fwd k)
  bwd k := by
    rw [hs.symm_per hL hr]
    exact hs.symm.jetNorm_per hL hr (h.bwd k)

end Motion

end VolumePreserving

end

end OAI.Analysis.IncompressibleFlow
