module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Motion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang.Doorstep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang.Orientation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Visit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Language

/-!
# Desuspension on Thom spaces
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang

open CategoryTheory Plate Common

open Dia
open scoped Common.Analytic

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth) (s : ℕ)

@[expose] section

abbrev IsFlat (D : Dia (VI R)) := (space k a ha D).Threaded (.spec a archQ)

structure Line where
  sus (x : R →+* Qbar) (D : Dia (VI R)) :
    (vista k a ha x (D.map (VI.plus s))).Hom (vista k a ha x D) (-(2*s))
  natural (x) {D E} {n : ℤ} (f : Dia.Hom D E n) (z) :
    visit k a ha x f (sus x E z) = sus x D (visit k a ha x (f.map (VI.plus s)) z)
  cell (x) (v : VI R) {i : ℕ} (h : v.rank ≤ i) :
    sus x (of v) (ori k a ha x ((VI.plus s).obj v) (s+i)) = ori k a ha x v i
  hom {V : Type} (b : V → R →+* Qbar) (D : Dia (VI R)) :
    ((space k a ha (D.map (VI.plus s))).cord b).Hom (((space k a ha D).cord b).twist (-(s:ℤ)))
      (fun v => (sus (b v) D).overQ)
  travel {x y} (p : PathQ (loomPoint a ha x) (loomPoint a ha y))
      {D : Dia (VI R)} (d : IsFlat k a ha D) (e : IsFlat k a ha (D.map (VI.plus s))) (z) :
    d.motionQ ℚ p (sus x D z) = sus y D (e.motionQ ℚ p z)

end

/-- Desuspension via the projective bundle formula. After adjoining
a trivial summand of rank s, the map lowers degree by 2s and carries
the orientation class indexed by s+i to the one indexed by i
whenever i is at least the cell rank. -/
noncomputable def line : Line k a ha s := by
  exact ⟨fun x => shrink k a ha x s, fun x => shrink_natural k a ha x s,
    fun x => shrink_cell k a ha x s, shrink_hom k a ha s, shrink_travel k a ha s⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang
