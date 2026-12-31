module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Diagonal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.PencilPoly

/-!
# Naturality of the wave pencil and diagonal operators
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open ER

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

section
open scoped ER.PolyRel.Tactic
variable {X : Type*} (B : PolyRel X R S)

theorem driven.polyrel (j : X → Inp R) (j' : Inp S)
    (hj : ∀ i, B.rel 0 (fun x => j x i) (j' i))
    (b : X → Ten R) (b' : Ten S) (hb : ∀ i, B.rel 0 (fun x => b x i) (b' i)) :
    ∀ i, B.rel 0 (fun x => driven (j x) (b x) i) (driven j' b' i) := by
  delta driven
  polyrel

namespace Pencil

variable (P : X → Pencil R) (P' : Pencil S) (hP : ∀ i, B.rel 0 (fun x => P x i) (P' i))
include hP

theorem amp.polyrel :
    ∀ i, B.rel 0 (fun x => (P x).amp i) (P'.amp i) := by
  delta Pencil.amp
  polyrel

variable (u : X → Ten R) (u' : Ten S) (hu : ∀ i, B.rel 0 (fun x => u x i) (u' i))
include hu

theorem trQ.polyrel : B.rel 0 (fun x => (P x).trQ (u x)) (P'.trQ u') := by
  delta trQ
  polyrel

theorem transport.polyrel
    (g : X → Ten R) (g' : Ten S) (hg : ∀ i, B.rel 0 (fun x => g x i) (g' i))
    (dg : X → Four (Ten R)) (dg' : Four (Ten S))
    (hdg : ∀ s i, B.rel 0 (fun x => dg x s i) (dg' s i)) :
    ∀ i, B.rel 0 (fun x => (P x).transport (u x) (g x) (dg x) i)
      (P'.transport u' g' dg' i) := by
  delta transport
  polyrel

variable (Q : X → Pencil R) (Q' : Pencil S) (hQ : ∀ i, B.rel 0 (fun x => Q x i) (Q' i))
include hQ

theorem eikDiag.polyrel :
    B.rel 0 (fun x => (P x).eikDiag (u x) (Q x)) (P'.eikDiag u' Q') := by
  delta eikDiag
  polyrel

theorem waveDiag.polyrel (r : X → R) (r' : S) (hr : B.rel 0 r r') :
    ∀ i, B.rel 0 (fun x => (P x).waveDiag (u x) (r x) (Q x) i)
      (P'.waveDiag u' r' Q' i) := by
  delta waveDiag
  polyrel

end Pencil
end

variable (F : R →+* S)

/-- Relation for mapping by a ring hom. -/
def mapPoly : PolyRel Unit R S where
  rel _ x y := F (x ()) = y
  zero _ := map_zero _
  rat q := RingHom.map_rat_algebraMap F q
  add h g := (map_add ..).trans (congrArg₂ _ h g)
  mul h g := (map_mul ..).trans (congrArg₂ _ h g)

theorem map_driven (j : Inp R) (b : Ten R) (i : IdS) :
    F (driven j b i) = driven (F ∘ j) (F ∘ b) i :=
  driven.polyrel (mapPoly F) (fun _ => j) (F ∘ j) (fun _ => rfl)
    (fun _ => b) (F ∘ b) (fun _ => rfl) i

namespace Pencil

variable (P : Pencil R)

def map : Pencil S := F ∘ P

theorem map_eik : F P.eik = (P.map F).eik :=
  eik.polyrel (mapPoly F) (fun _ => P) (P.map F) fun _ => rfl

theorem map_wave (i : IdS) : F (P.wave i) = (P.map F).wave i :=
  wave.polyrel (mapPoly F) (fun _ => P) (P.map F) (fun _ => rfl) i

theorem map_full (a : R) (i : IdS) : F (P.full a i) = (P.map F).full (F a) i :=
  full.polyrel (mapPoly F) (fun _ => P) (P.map F) (fun _ => rfl) (fun _ => a) (F a) rfl i

theorem map_total (a : R) (i : IdI) : F (P.total a i) = (P.map F).total (F a) i :=
  total.polyrel (mapPoly F) (fun _ => P) (P.map F) (fun _ => rfl) (fun _ => a) (F a) rfl i

variable (u : Ten R)

theorem map_transport (g : Ten R) (dg : Four (Ten R)) (i : IdS) :
    F (P.transport u g dg i) =
      (P.map F).transport (F ∘ u) (F ∘ g) (fun s => F ∘ dg s) i :=
  transport.polyrel (mapPoly F) (fun _ => P) (P.map F) (fun _ => rfl)
    (fun _ => u) (F ∘ u) (fun _ => rfl)
    (fun _ => g) (F ∘ g) (fun _ => rfl)
    (fun _ => dg) (fun s => F ∘ dg s) (fun _ _ => rfl) i

theorem map_eikDiag (Q : Pencil R) :
    F (P.eikDiag u Q) = (P.map F).eikDiag (F ∘ u) (Q.map F) :=
  eikDiag.polyrel (mapPoly F) (fun _ => P) (P.map F) (fun _ => rfl)
    (fun _ => u) (F ∘ u) (fun _ => rfl)
    (fun _ => Q) (Q.map F) (fun _ => rfl)

theorem map_waveDiag (r : R) (Q : Pencil R) (i : IdS) :
    F (P.waveDiag u r Q i) = (P.map F).waveDiag (F ∘ u) (F r) (Q.map F) i :=
  waveDiag.polyrel (mapPoly F) (fun _ => P) (P.map F) (fun _ => rfl)
    (fun _ => u) (F ∘ u) (fun _ => rfl)
    (fun _ => Q) (Q.map F) (fun _ => rfl)
    (fun _ => r) (F r) rfl i

variable {P u} {r : R}

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem Quiet.map (h : P.Quiet) : (P.map F).Quiet where
  A := by funext i; change F (P.A i) = 0; rw [h.A]; exact map_zero F
  A1 := by funext i j; change F (P.A1 i j) = 0; rw [h.A1]; exact map_zero F
  A2 := by funext i j k; change F (P.A2 i j k) = 0; rw [h.A2]; exact map_zero F
  dot := by funext i; change F (P.dot i) = 0; rw [h.dot]; exact map_zero F
  dot1 := by funext i j; change F (P.dot1 i j) = 0; rw [h.dot1]; exact map_zero F
  ddot := by funext i; change F (P.ddot i) = 0; rw [h.ddot]; exact map_zero F

theorem Standing.map (h : P.Standing u r) :
    (P.map F).Standing (F ∘ u) (F r) where
  toQuiet := h.toQuiet.map F
  inv i j := by
    simpa only [map_sum, map_mul, apply_ite F, map_zero, map_one] using!
      congrArg F (h.inv i j)
  norm := by simpa only [map_mul, map_one] using! congrArg F h.norm
  eq := by
    funext i
    have hm : F (P.slow.F u r i) = (P.map F).slow.F (F ∘ u) (F r) i :=
      Inp.F.polyrel (mapPoly F) 0 0
        (fun _ => P.slow) (P.map F).slow (by intro j; cases j <;> rfl)
        (fun _ => u) (F ∘ u) (fun _ => rfl)
        (fun _ => r) (F r) rfl i
    rw [← hm, h.eq]; rfl

end Pencil

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
