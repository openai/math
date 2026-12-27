module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Office
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CatalogPort
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Boarding


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

namespace Bill
variable {α K : Type} [Finite K] [LinearOrder K]
variable {C : Context} {P : Primary} {b : Budget α}
variable {D : α → AxBlock ℝ K} {c c' : α → ℝ}

/-- The cutoff increase at a rectangle is paid. -/
theorem rect {A B : α → AxBlock ℝ Unit}
    (e f : Unit ↪ K) (u : Bill C P b D (e ()) c) (v : Bill C P b D (e ()) c')
    (le : c ≤ c')
    (h : ∀ i, (A i).Sub e (D i)) (k : ∀ i, (B i).Sub f (D i))
    (sep : ∀ i, Disjoint (A i).s (B i).s)
    (room : ∀ i, Roomy C (A i) 4) (ok : ∀ i, C.model.Allows (B i))
    (d s : OTb b.loose Unit) (hs : 0 ≤ s.width ()) :
    (u.ward _).Paid (v.ward _) ((Γmap (u.jump v)).app (joinTw C.R b.loose e f d s)) := by
  obtain ⟨g,rfl⟩ := find_guest ok s (Lamp.wide.mpr hs)
  have t : Hitch C A B D e f := ⟨u.allows,h,k,sep⟩
  have x : Bill C P b A () c := ⟨⟨u.low,fun i => (room i).allows,u.hc⟩,room⟩
  have y := x.edit v.hc
  exact Ward.paid_there
    ((t.coat g x u exists_accurate.choose_spec exists_accurate.choose_spec).app d)
    ((t.coat g y v exists_accurate.choose_spec exists_accurate.choose_spec).app d)
    (((x.paid_jump y le).app d).hike _) ((t.jump g x u y v le).comm d)

variable {I : Type} [Finite I] [LinearOrder I]
variable {A : α → AxBlock ℝ I} {x : I}
open Twist

abbrev PinPSM (u : Bill C P b A x c) (v : Bill C P b A x c')
    (cash : Bool) (p : Cut (Ctrl b.loose.u Pole)) (d : OTb b.loose I) : Prop :=
  (((u.dress.slot [unaryCut x p]).ward d).opt cash).PSM
    (((v.dress.slot [unaryCut x p]).ward d).opt cash)
    ((Γmap (QSlot.map [unaryCut x p] (u.jump v))).app d)

section
variable {U : α → AxBlock ℝ Unit}

/-- Remove spectator axes from split detection of a pin. -/
theorem psm_pin_of_inflate (u : Bill C P b U () c) (v : Bill C P b U () c')
    (le : c ≤ c') (e : Unit ↪ K) (m : Bill C P b D (e ()) c) (n : Bill C P b D (e ()) c')
    (h : ∀ i, (U i).Sub e (D i)) (hs : ∀ i, (U i).s = (D i).s)
    (cash : Bool) (p : Cut (Ctrl b.loose.u Pole)) (d : OTb b.loose Unit)
    (k :
      let ps : List (Cut (OTb b.loose K)) := [unaryCut (e ()) p]
      let z := inflateTw C.R b.loose e d
      Concentrated (QSlot m.dress.Y ps) z → Concentrated (QSlot n.dress.Y ps) z →
      ((m.dress.slot ps).ward z).Paid ((n.dress.slot ps).ward z)
        ((Γmap (QSlot.map ps (m.jump n))).app z) →
      m.PinPSM n cash p z) :
    u.PinPSM v cash p d := by
  have t : Stretch C U D e b b := ⟨m.allows,h,.rfl⟩
  obtain ⟨x,y,a,f,j⟩ := t.pin u v m n p le
  refine t.reflect hs cash (Ward.psm_here ((a.app d).opt cash) ((f.app d).opt cash)
    (k (a.choose.conc (u.lamp.pin _ d)) (f.choose.conc (v.lamp.pin _ d)) ?_) (j.comm d))
  let l : List (Cut (OTb b.loose Unit)) := [unaryCut () p]
  have pay : (u.dress.slot l).PaidHom (v.dress.slot l) (QSlot.map l (u.jump v)) := by
    unfold Dress.PaidHom
    rw [← Sat.ofNat_qslot]
    exact Dress.Paid.slot (u.paid_jump v le) l
  exact Ward.paid_there (a.app d) (f.app d) ((pay.app d).hike _) (j.comm d)

end
end Bill
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
