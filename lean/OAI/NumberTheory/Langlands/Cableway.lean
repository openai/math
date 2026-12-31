module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Runoff
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetty

/-!
# A cableway from wide to narrow
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Sq
open scoped Ac

variable {C : Ac} [Abel C] {X Y X' Y' X'' Y'' : C}
variable {q : Sq X Y} {r : Sq X' Y'} {s : Sq X'' Y''} {f : Mor X X'} {g : Mor X' X''}

theorem Hinge.seq (a : q.Hinge r f) (b : r.Hinge s g) : q.Hinge s (f ≫ₐ g) :=
  Square.hinge_of_iso (e := a.iso.trans b.iso) (a.square.seq b.square)

theorem Hinge.map {D : Ac} [Abel D] {F : AF C D}
    (a : q.Hinge r f) (h : F.Exact) : (h.sq q).Hinge (h.sq r) (F.map f) :=
  Square.hinge_of_iso (e := F.iso a.iso) (h.square a.square)

theorem hinge_of_fields (x : Sb X) (a : ∀ b, q.rim b = x ⊓ f.pull (r.rim b))
    (b : f.push q.hi = r.hi) : q.Hinge r f where
  at_lo := by
    refine le_antisymm ?_ ?_
    · change f.pull (r.rim true) ⊓ q.rim false ≤ q.rim true
      rw [a, a]
      exact le_inf (inf_le_right.trans inf_le_left) inf_le_left
    · exact le_inf ((a true).le.trans inf_le_right) q.lo_le_hi
  at_hi := by rw [b, sup_eq_left.mpr r.lo_le_hi]

end OAI.NumberTheory.Langlands.Sq

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Timbral Vista

namespace Rise

open High
variable (rd : x.RawD s r) (z : x.Pose v)


variable {k : x.Season}

namespace Season.Vase

variable (U) in
def Mast.lower (e : k.level ≤ j.level) : Mast z k U (z.dome j U).plan.cat :=
  ⟨(z.high U e).travels.ride,(z.high U e).travels.exact_ride,(z.high U e).travels.cost⟩

variable {E κ : Type}
variable (a : j.Vase s r U f D ι) (b : k.Vase s r U f E κ)
variable (e : k.level ≤ j.level)

/-- Cableway between two vases from unwashed price pull and fixation. -/
theorem cable {P : rd.gang} (w : _) (u : _)
    (price : ∀ h, a.ridgeLine ⟨P,w⟩ h =
      (Season.high t U e).reach (rd.quay P).wire (b.ridgeLine ⟨P,u⟩ h))
    (fix : (rd.quay P).Fixed (Season.high t U e) z.ray (z.rises j U)) :
    ((Mast.native z j U).win a rd ⟨P,w⟩).Hinge
      ((Mast.lower U z e).win b rd ⟨P,u⟩) (z.lower U rd e P) := by
  have native (p : a.Cargo) (h) :
      ((Mast.native z j U).win a rd p).rim h = (a.viewSq rd z p).rim h :=
    ((Mast.native z j U).exact.rim _ h).trans (AF.id_sub _)
  refine Sq.hinge_of_fields ((rd.quay P).ceiling z.ray (z.rises j U)) ?_ ?_
  · intro h
    rw [native,Mast.win,AF.Exact.rim,a.view_rim,b.view_rim,price]
    exact fix.reach (z.high U e) (z.rises k U) _
  · change (z.lower U rd e P).push (((Mast.native z j U).win a rd ⟨P,w⟩).rim false) =
      ((Mast.lower U z e).win b rd ⟨P,u⟩).rim false
    rw [native,Mast.win,AF.Exact.rim,a.view_rim,b.view_rim,price]
    exact (fix.compress_display (z.high U e) (z.rises k U) _).push

end Season.Vase
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
