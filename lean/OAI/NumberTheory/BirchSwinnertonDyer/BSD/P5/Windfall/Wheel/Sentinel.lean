module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Bill.Gate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Loop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Encore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Start
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Latch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Drawer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Voucher
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Jump

/-! # Retraction on a narrow pin -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Haul Log BSD.Bound
open scoped SharedCat.Cut

variable {α : Type} {b : Budget α} {C : Context} {P : Primary}
  {U A B : α → AxBlock ℝ Unit} {D : α → AxBlock ℝ Bool}
  {cash : Bool}

section
variable {I : Type} [Finite I] [LinearOrder I] {W V : Store}
  {X Y : Sh I (OTb b.loose I) (Obj W.O)}
  {δ : I → Ctrl b.loose.u ℝ}
  (u : Dress W X) (v : Dress W Y) (g : X ⟶ Y)

private lemma spy (z : Aisle W V) (f : Loop b.loose I)
    (hw : Paired δ u.Y) (d) (h : f.Quota d δ)
    (c : Concentrated (QSlot u.Y [f.pin f.x]) d)
    (wire : ∀ a : OTb b.loose I, a.seam = 0 → 0 ≤ a →
      (u.ward (d+a)).Paid (v.ward _) ((Γmap g).app _))
    (ret : ∀ t, Pay u v g f.joint t → Win z u v g f.joint t)
    (pay : Pay u v g [f.pin f.x] d) :
    Win z u v g [f.pin f.x] d := by
  have reg : QSlot.Regular u.Y f.joint :=
    hw.frame.regular_contact hw.pm.toIsSheaf (f.E.contact f.E.x_mem (f.p.pole f.a))
  refine latch z u v g _ f.E.cut d hw.pm reg (f.detect d hw h)
    ((hw.pm.qslot (hw.single _)).repr c)
    (Filter.Eventually.of_forall fun w a => wire _ ?_ (map_nonneg _ w.prop)) ret pay
  exact Atlas.seam_bump ..

end

private abbrev route (s : Pass b.loose) : Loop b.loose Bool :=
  ⟨s,false,true,by decide,s.d,s.ld⟩

variable (s : Pass b.loose)
  (u : Bill C P b U () s.c) (v : Bill C P b U () s.d)
  (room : ∀ i, Roomy C (U i) 5)
  (odd : ∀ i, (s.p.p i).val ≠ 2) (good : ∀ i, P.obj.GoodAt (s.p.p i))
  (den : cash = true → Poly b.loose.u (fun i => (s.p.p i : ℝ)))

private lemma quota (m : Bill C P b D false s.c) (d : OTb b.loose Unit)
    (h : ∀ i, C.R.b + 1 ≤ Real.exp (s.d i) * mass (rev Swoop.phi)) :
    (route s).Quota (inflateTw C.R b.loose (axis false) d) m.margin := by
  intro i
  erw [across,m.margin_apply true, ite_eq_right (by decide)]
  change _ + (0:ℝ) + _ ≤ _
  rw [add_zero]
  exact h i


include room odd good den

private lemma retreat (d)
    (k : CloseBy (route s).H (route s).K)
    (ev : ∀ i, Even ((route s).pt i).n)
    (h : ∀ i, C.R.b + 1 ≤ Real.exp (s.d i) * mass (rev Swoop.phi)) :
    u.PinPSM v cash (s.p.pole s.a) d := by
  choose A B D r using fun i => drawer (room i)
  have m : Bill C P b D false s.c :=
    ⟨⟨u.low, fun i => (r i).total.allows, s.lc⟩, fun i => (r i).total⟩
  have n := m.edit s.ld
  refine u.psm_pin_of_inflate v s.le (axis false) m n
    (fun i => (r i).grew) (fun i => (r i).same) _ _ _ fun c _ pay => ?_
  refine spy m.dress n.dress (m.jump n) (rebate C.R b D cash) (route s)
    ⟨m.frame,m.pmat⟩ _ (quota s m d h) c ?_ ?_ pay
  · intro a seam nn
    obtain ⟨x,y,e,w⟩ := rectangle C.R d a seam nn
    rw [e]
    exact Bill.rect _ _ m n s.le (fun i => (r i).left) (fun i => (r i).right)
      (fun i => (r i).sep) (fun i => (r i).room) (fun i => (r i).ok) _ _ w
  · intro t p; exact encore (route s) m n k odd good ev den t (Ward.Paid.opt _ p)

omit room odd good den in
lemma jump_fee {c c'} (u : Bill C P b U () c) (v : Bill C P b U () c')
    (h : c ≤ c') (ps) (d) (cash : Bool) :
    (((u.dress.slot ps).ward d).opt cash).Paid (((v.dress.slot ps).ward d).opt cash)
      ((Γmap (QSlot.map ps (u.jump v))).app d) := by
  have p : (u.dress.slot ps).PaidHom (v.dress.slot ps) (QSlot.map ps (u.jump v)) := by
    unfold Dress.PaidHom
    rw [← Sat.ofNat_qslot]
    exact Dress.Paid.slot (u.paid_jump v h) ps
  exact (p.app d).opt cash

theorem narrow (d) : u.PinPSM v cash (s.p.pole s.a) d := by
  obtain ⟨a,la,h,g,k,ev,q⟩ := lift_pass s (C.R.b + 1)
  let t : Pass b.loose := ⟨s.p,s.a,s.c,a,s.lc,la,s.le.trans h,g⟩
  have w := v.edit la
  unfold Bill.PinPSM
  apply Ward.PSM.of_comp _ (jump_fee _ _ s.le _ _ cash) (jump_fee v w h _ _ cash)
  rw [← NatTrans.comp_app, ← Γmap_comp, ← QSlot.map_comp,u.jump_comp v w s.le h]
  exact retreat t u w room odd good den d k ev q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
