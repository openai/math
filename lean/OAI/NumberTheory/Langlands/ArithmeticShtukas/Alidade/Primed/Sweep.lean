module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Look
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Fare
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Layover

/-!
# The zipper mirror at unary sights
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}

namespace Alidade
open AbsPlan

variable {p p' : AbsPlan g K} {x y : Ramp g.clock I}
    {t t' : Ray g d} {c : Face} {i j : R.Pad U}


variable [Serre.Available.{0}] {r : Q.RHitch R} {q : Fuel} {m : Multiplier}

namespace Primed
open Lab

variable {n : ℕ}
  [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]

theorem sweep (h : Primed r q) (a : Look t p R n x i) (a' : Look t' p' R n x i)
    (tip : p' = p ∨ p'.Tip p) {D : Depot L} (l : D.Law) (v : Vista g K) (m : Multiplier) :
    Q.film.Mirrors D x.shape x.shape (fun _ => t.terrain Q) (fun _ => t'.terrain Q)
      (width m) (arrow r U m) i (fun _ => t'.cost v / t.cost v) := by
  have same := a.here.same a'.here
  obtain ⟨_,pr⟩ := h.ovation.promo
  rw [← slotScale_single (t'.cost v / t.cost v) a.slots]
  have echo := (h.finale a.legal U m).echo (h.finale a'.legal U m) l a.ne
    (a.fits h.up) (a'.fits h.up) pr.proper (h.wake a.legal U) (h.wake a'.legal U)
    (repeatsTo h.up a.legal a'.legal same tip _)
    (h.fare a.legal a'.legal same v (stage (Draw.frame U)))
    (.of_forall fun _ => h.fare a.legal a'.legal same v frame)
  exact echo

end Primed
end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
