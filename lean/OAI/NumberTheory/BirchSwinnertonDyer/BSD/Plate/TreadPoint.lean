module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Woven.Tread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Probe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Latch.Parameter

/-!
# Tread at an algebraic point and along the line
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Ad.Door Common.TruncPath

variable {R : Type} [CommRing R]

theorem Dia.Woven.tread_point {D : Dia (QP R)} (h : D.Woven)
    (hr : WebBase R) (A : Type) [CommRing A] [GalTag A]
    (r : R →+* Qbar) (g : GalAbs ℚ) (hg : ∀ x, g (r x) = r x) (x) :
    h.tread hr A (.point r g rfl hg) x = D.gact r A g x := by
  have he := (mem_fixer r g).mpr (RingHom.ext hg)
  rw [Trail.point, show Trail.ofEq (Eq.refl (arch r)) = .refl _ by rfl,
    Trail.refl_trans, h.tread_trans, h.tread_gal, h.tread_ofEq, D.gact_of_mem_fixer r A he]
  rfl

namespace QP.Woven

theorem tread_point {X : QP R} (h : X.Woven)
    (hr : WebBase R) (A : Type) [CommRing A] [GalTag A]
    (r : R →+* Qbar) (g : GalAbs ℚ) (hg : ∀ x, g (r x) = r x) (x) :
    h.tread hr A (.point r g rfl hg) x = X.gact r A g x :=
  h.singleton.tread_point hr A r g hg x

theorem tread_point_bc {X : QP R} (h : X.Woven)
    (hr : WebBase R) (A : Type) [CommRing A] [GalTag A]
    {K : Type} [CommRing K] (u : R →+* K) (b : K →+* Qbar)
    (g : GalAbs ℚ) (hg : ∀ x, g (b x) = b x) (x) :
    h.tread hr A (.point (b.comp u) g rfl (fun _ ↦ hg _)) x =
      (X.bc u).gact b A g x := by
  have e := (eventually_seat.mp (X.eventually_gact_bc u b)).2 g
    ((mem_fixer b g).mpr (RingHom.ext hg)) A
  rw [e]
  exact h.tread_point hr A (b.comp u) g (fun x => hg (u x)) x

theorem tread_trail {L : Latch} {X : QP L.R} (h : X.Woven)
    (A : Type) [CommRing A] [GalTag A]
    {z w : L.U} (p : Arc z w) (x) :
    h.tread L.webBase A (L.minus.trail p) x =
      (h.threaded L.param).motionQ A p x := by
  induction p using Path.Homotopic.Quotient.ind
  rw [Strip.trail_mk, h.tread_path]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Woven
