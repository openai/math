module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.JointTabs
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Face
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Nudge
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Glaze
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Ticket
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fat

/-!
# Tinting all day
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open _root_.CategoryTheory LatticeModifications Cache DG

open Supply PIT Emission Cuisine Cache.Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]
variable {M : Type} [GeneralizedBooleanAlgebra M]

namespace Banco

variable {h : Perch x U F G m} {t : Trolley h M}

open Rees Filter
open Cache.Pane hiding Tint

section

omit [Serre.Available] in
private lemma pair_add {X Y Z : DGCat.{0}} (f : X ⟶ Y) (g : Strict Y Z) :
    (f.h ⋙ g.h).Additive := inferInstance

lemma see_add (D : Gleaner x U m) (p) : (see x U F m D p).Additive := by
  exact pair_add (look x U F m D) ((test x U F m).atPacket _ p)

end

variable [MoritaLaw]
 {P : M → Prop} (root : ∃ Ω, P Ω)
 (day : ∀ {Ω}, P Ω → Day (cart t Ω))
 (paid : Funds P t)

attribute [local irreducible] tw DGCat.instCategoryObj DGCat.instPreadditiveObj
  Aisle.glance atGens
attribute [local irreducible] Trolley.hull WalletTab.Funded Funds Earns

include root day paid

private lemma allX (q : Pane.Tint t) :
    Tinted P (fun Ω => (cart t Ω).hull.T q.1) := by
  obtain ⟨D,lit⟩ := (day root.choose_spec).existsLight
  obtain ⟨l,good,test⟩ := lit.left
  let stamp {Ω} (p : P Ω) : XS t q Ω :=
    (((stamp_iff ..).mp (day p).voucher).2 q).some
  let r (Ω : M) := (cart t Ω).hull.T q.1
  let grant (a : h.seed) {Ω} (p : P Ω) :
      (cart t Ω).LeaseX a q.1 (Spot (atGens h.X) r a Ω) :=
    (stamp p).letX a
  let B : Tables P (aerial h.ex U F m D l) (atGens h.X) r := {
    u := fun a => seatX root (grant a)
    k := fun a => walletX root (grant a)
    credit := fun a => (test a).mono fun _ hot =>
      creditX root (grant a) q.2 paid _ hot lit.mint lit.drawX.some
    agree := fun p s _ _ u => alongX (day p).hinge (stamp p) (stamp s) u
  }
  have := add_atGens (S := h.seed) h.X
  exact B.tinted good (fun i => see_add (x := h.ex) D i) (fun f => Scanner.Fat.warm f)
    (fun _ _ w z => atGens_quietFF (fun a b => good.noNeg (w a) (z b)))

private lemma allY :
    Tinted P (fun Ω => (cart t Ω).hull.S) := by
  obtain ⟨D,lit⟩ := (day root.choose_spec).existsLight
  obtain ⟨l,good,test⟩ := lit.right
  let stamp {Ω} (p : P Ω) : YS t Ω :=
    ((stamp_iff ..).mp (day p).voucher).1.some
  let r (Ω : M) := (cart t Ω).hull.S
  let glance := (sill t).glance h.Y
  let grant (a : Gilt t) {Ω} (p : P Ω) :
      (cart t Ω).LeaseY a.s a.x (Spot glance r a Ω) :=
    (stamp p).letY a
  let B : Tables P (aerial h.ey U G m D l) glance r := {
    u := fun a => seatY root (grant a)
    k := fun a => walletY root (grant a)
    credit := fun a => test.mono fun _ hot =>
      creditY root (grant a) a.ok paid _ hot lit.mint lit.drawY.some
    agree := fun p s _ _ u => alongY (day p).hinge (stamp p) (stamp s) u
  }
  have : glance.Additive := add_glance h.Y (sill t)
  have v : (sill t).Valid := (day root.choose_spec).sill
  exact B.tinted good (fun i => see_add (x := h.ey) D i) (fun f => Scanner.Fat.warm f)
    (fun _ _ w z => v.quietFF (fun a b => good.noNeg (w a) (z b)))

omit root in
theorem daily : RawCuts P t := by
  by_cases h : ∃ Ω, P Ω
  · exact ⟨allY h day paid, fun q hot => allX h day paid ⟨q,hot⟩⟩
  · exact ⟨⟨fun m p => (h ⟨m,p⟩).elim⟩, fun _ _ => ⟨fun m p => (h ⟨m,p⟩).elim⟩⟩

end Banco
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
