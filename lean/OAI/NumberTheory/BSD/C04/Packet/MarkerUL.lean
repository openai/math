module
public import OAI.NumberTheory.BSD.C04.Packet.ULink

/-!
# Transport of marker action through ultralimits
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Filter

namespace OAI.NumberTheory.BSD

variable {J : Type*} {u : Ultrafilter J}
    {κ : Type} [Finite κ] {M : MarkAlg}

namespace MarkerAct

variable {C : J → Stage} {D : Stage} {P : Transport C D}
    {I : Type*} [AddCommGroup I] {inc : Herm κ ℚ →+ I}
    {X : ∀ j, I → (C j).Obj} {x : I → D.Obj}
    (l : ∀ i, P.Link (fun j => X j i) (x i))
    (F : ∀ j, MarkerAct M inc (X j))

def RelU (f : MarkerAct M inc x) : Prop :=
  ∀ a, GOp.RelU l l (fun j => F j a) (f a)

def transport : MarkerAct M inc x where
  op a := GOp.transport l l (fun j => F j a) _ (fun j => (F j).deg a)
  deg _ := rfl
  one := (GOp.rel_transport ..).eq_of_deg (GOp.rel_one l) (by simp) (fun j => (F j).one)
  mul a b := (GOp.rel_transport ..).eq_of_deg
    ((GOp.rel_transport ..).mul (GOp.rel_transport ..))
    (by simp [add_comm]) (fun j => (F j).mul a b)
  add h i k := ((GOp.rel_transport ..).run i k).unique
    ((((GOp.rel_transport ..).run i k).add ((GOp.rel_transport ..).run i k)).congr
      (fun j => ((F j).add h i k).symm))

theorem rel_transport : RelU l F (transport l F) :=
  fun a => GOp.rel_transport _ _ _ _ (fun j => (F j).deg a)

end MarkerAct

namespace PacketSys.ULink

open RankCircuits.EC

variable [RFClosed] {ι : Type} [Finite ι]
    {inc : Herm κ ℚ →+ Herm ι ℚ}
    {S : J → ArithSys} {T : ArithSys} {E : Geo}
    {P : AC.Transport u (fun j => (S j).A) T.A}
    {h : P.RFProps (fun j => (S j).goodEnv E) (T.goodEnv E)}
    {X : ∀ j, PacketSys (S j) E ι} {x : PacketSys T E ι}
    (l : ULink h X x)
    {F : ∀ j, MarkerAct M inc (X j).W}
    {f : MarkerAct M inc x.W}

theorem markValid (hk : P.C.Linear (fun j => (S j).k.C.toScalars) T.k.C.toScalars)
    (hf : MarkerAct.RelU l.link F f)
    (hv : ∀ᶠ j in u, (X j).MarkValid (F j)) :
    x.MarkValid f where
  linear r A := h.limit.hom_eq ((hf _).run A A)
    ((h.linear hk).rel_scalar _ _) (hv.mono fun _ hj => hj.linear r A)
  commutes a p := (hf a).commute (l.rel_wall p) h.limit (hv.mono fun _ hj => hj.commutes a p)
  cover _ _ hab A e := (hf _).cover (hf _) h.limit (hv.mono fun _ hj => hj.cover hab A e)
  respects a A C := l.respects ((hf a).run A C) (hv.mono fun _ hj => hj.respects a A C)

end PacketSys.ULink
end OAI.NumberTheory.BSD
