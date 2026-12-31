module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Patron

/-!
# Allocation and licensing in D
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

namespace Icarus

open PIT Supply Filter
open scoped Ac

section
variable {I J : Type} {U : UFrame I} {V : UFrame J}
    {T : I → Tray} {f : Face} {w : I → Tokens} {π : J → I}

private lemma pulled_use (hπ : Tendsto π V.f U.f)
    {T' : J → Tray} (eq : T' =ᶠ[V.f] T ∘ π)
    (h : Usage U (fun i => (T i).kit) f (fun _ => Costume.seedRoles) w) :
    Usage V (fun j => (T' j).kit) f (fun _ => Costume.seedRoles) (w ∘ π) where
  valid := (eq.and (hπ.eventually h.valid)).mono fun _ ⟨e,g⟩ => by rw [e]; exact g
  fits := hπ.eventually h.fits
  regular := hπ.eventually h.regular
  roles := hπ.eventually h.roles
  spare := {
    batchSpare := by
      obtain ⟨g,u,t⟩ := h.spare.batchSpare
      exact ⟨g,u,hπ.eventually t⟩
    roleSpare := by
      obtain ⟨g,u,t⟩ := h.spare.roleSpare
      exact ⟨g,u,hπ.eventually t⟩ }

private lemma pulled_width (hπ : Tendsto π V.f U.f) {d} (h : HasWidth U f w d) :
    HasWidth V f (w ∘ π) d :=
  ⟨h.supports,hπ.eventually h.current,hπ.eventually h.le,h.tendsto.comp hπ⟩

end

namespace Camera
open Carrier

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
    {x : Costume E S} {r : S.Record} {T : Tray} (a : Camera x r T)
    {g h k : Grade} {X Y Z : x.B.N}

private abbrev PaidFor (f : Car (x.gear r) x.B.A g X Y) :=
  bank x f.arr ∧ a.pen.Legal f

private lemma paid_pure (f : x.B.Arr X Y) (m : bank x f) (o : a.ink.ok f)
    (e : 0 = g) : PaidFor a ((Car.pure _ _ f).regrade e) := by
  subst g
  exact ⟨m.seq (x.B.s.supports_passive ..),a.pen.legal_pure o⟩

private lemma paid_then
    {f : Car (x.gear r) x.B.A g X Y} {u : Car (x.gear r) x.B.A h Y Z}
    (m : PaidFor a f) (n : PaidFor a u) (e : g+h=k) : PaidFor a (f.thenTo u e) :=
  ⟨m.1.seq ((n.1.wr _).seq (x.B.s.supports_passive ..)),m.2.thenTo n.2 e⟩

private lemma paid_tie {f : x.entry r (pearl K g) (pearl K h)}
    (m : PaidFor a f) : PaidFor a (Hem.tie x f) :=
  paid_then a
    (paid_pure a _ (x.B.s.supports_passive ..) a.still.one.1 _)
    (paid_then a m (paid_pure a _ (x.B.s.supports_passive ..) a.still.one.2 _) _) _

private lemma paid_note (p : ParcelNote x r T (pearl K g) (pearl K h))
    (s : p.Sound a.jacket a.ink) (m : p.Money) :
    PaidFor a p.first ∧ PaidFor a p.second :=
  ⟨paid_tie a (paid_pure a p.peg m.1 s.peg _),
    paid_tie a ⟨m.2, _,s.rep,s.num_ok a.still⟩⟩

end Camera

open Place Display Alps

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}

namespace Atlas
variable {c : Cabin}

namespace Cache

set_option backward.isDefEq.lazyProjDelta false

variable (z : Cache k n T) {f : Face} {a b : x.Guest f}

lemma guest_grown (c : Cabin) (a : x.Guest f) :
    (z.hedge f c).Grown (Point (x.ship n c) (x.onwards a)) := by
  have e : (x.ship n c).tray =ᶠ[V.f] x.old.tray ∘ x.b.base :=
    (x.b.tendsto.eventually z.ae).mono fun j h => (z.tray c j).trans (z.fuel _ h).tray.symm
  exact ⟨pulled_use (w := a.val.w) (f := f) x.b.tendsto e a.property.usage,
    pulled_width (w := a.val.w) (f := f) x.b.tendsto a.property.width,
    1,Eventually.of_forall fun j => (x.actor c j).B.rank_unit.le⟩

lemma issueD_legal (g : Index a b) (m : MailD n T c a b)
    (pays : ∀ᶠ j in V.f, (m j).Sound (z.caps c j) (x.dye c j) ∧ (m j).Money) :
    (z.hedge f c).Legal (issueD m).peg ∧ (z.hedge f c).Legal (issueD m).num := by
  let ok j R (p : Camera (x.actor c j) (n c j) R) :=
    Camera.PaidFor p (m j).first ∧ Camera.PaidFor p (m j).second
  have h : ∀ᶠ j in V.f, ok j _ (z.rawCam c j) :=
    pays.mono fun j p => z.midday (c := c) (j := j) (e := false)
      (fun R q _ => ok j R q) (Camera.paid_note (z.noon c j) (m j) p.1 p.2)
  exact ⟨⟨Eventually.of_forall fun _ => le_rfl,
        h.mono fun _ p => p.1.1,h.mono fun _ p => p.1.2⟩,
    ⟨x.b.tendsto.eventually g.legal.width,h.mono fun _ p => p.2.1,h.mono fun _ p => p.2.2⟩⟩

end Cache
end Atlas
end Icarus
end OAI.NumberTheory.Langlands.ArithmeticShtukas
