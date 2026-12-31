module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.Eaves
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.RoofPress
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.SeatLook
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.OldScene

/-!
# Node fibers of old bounded points
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements _root_.Filter Patchwork _root_.MeasureTheory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]


namespace Press

variable [HaveSun] {d : Press B}
open Node Node.Raw Conservatory

variable {E : Finset Nat.Primes} {p : E}
variable {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law]
variable {X : Node.Station (d.raw E) L} (H : (X.D p).Playback)

structure BalconySeat where
  g (e : (d.raw E).Sample p) :
    (fiber (d.spot e)).Embedding (((X.D p).site e).pull L.inclR)
  listen {A : Row B.R.Bs} (x : (d.raw E).O p A) (hx : IsScalarBound 0 x) :
    let y := fun e => g e ((hall B p).rep x (d.spot e))
    H.receiver.Rx (X.reg.old A) ((d.raw E).report x) y ∧
      (X.D p).d.Rel (X.old p x) y

theorem balcony [LMS.RelTheory.{0}] (hd : d.Ready) :
    Nonempty (BalconySeat H) := by
  let v (j : (d.raw E).Ix p) := (d.c.harp j.ω).pitch
  obtain ⟨a,h,r,iso,xy⟩ := (old_scene H (hall B p) hall_all v
    (fun _ _ hx hy j => (hd.roof j.n p).stage_dist hx hy j.ω)).some
  have : a = d.spot := funext fun e => tendsto_nhds_unique (h e) (d.spot_lim e)
  subst a
  have gen e := fillFiber (d.spot e) (r e) fun x hx =>
    let ⟨_,_,_,h⟩ := xy x hx; ⟨_,h e⟩
  choose g hg using fun e =>
    (LMS.RelTheory.embedding (r e) (iso e) (gen e)).exists
  refine ⟨⟨g,fun x hx => ?_⟩⟩
  obtain ⟨u,hu,hr,hxy⟩ := xy x hx
  have hu' := funext fun e => hg e (hxy e)
  subst u
  exact ⟨hu,hr⟩


variable (d)

theorem spot_integral {f : (B.prime p).Eval → ℝ} (hf : Continuous f) :
    Integrable (fun e => f (d.spot e)) ((d.raw E).ν p) ∧
      ∫ e, f (d.spot e) ∂((d.raw E).ν p) = ∫ v, f v ∂(B.prime p).law := by
  have h : Node.Raw.Reads (fun j : (d.raw E).Ix p => f (d.c.harp j.ω).pitch)
      (fun e => f (d.spot e)) := fun e => (hf.tendsto _).comp (d.spot_lim e)
  exact ⟨h.integrable,tendsto_nhds_unique h.integral
    (tendsto_const_nhds.congr (fun _ => (d.c.mean_pitch hf).symm))⟩

end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
