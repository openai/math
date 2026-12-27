module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Sprocket
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AccurateArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Paths
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Steady
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot

/-! # Pay after descent to a marker -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Haul Log BSD.Bound
open scoped SharedCat.Cut

variable {α β I : Type} {b : Budget α} {C : Context}
variable {B : α → AxBlock ℝ I} {t : Trip b.loose I} {s : I → α → ℝ}
variable [Finite I] [LinearOrder I]

private lemma arch_short {P x c} (u : Bill C P b B x c) (d : Span b.loose)
    (hd : Slate c d.val) :
    (u.dress.slot [arch x d]).Paid (u.ink.slot [arch x d]) (u.table.eval _ 0 (u.exitOp d)) ∧
    (u.ink.slot [arch x d]).Paid (u.dress.slot [arch x d]) (u.table.eval _ 0 (u.enterOp d)) := by
  rw [show arch x d = iarch x d by rw [iarch_eq]; rfl]
  obtain ⟨l,r⟩ := u.short d hd
  simpa [Dress.PaidHom,Draft.exit,Draft.enter,Station.eval0] using And.intro l r

namespace Walk
variable (w : Walk C b B t s) (g : ℤˣ)

private def sig := if g = 1 then 1 else t.A.obj.conj

private abbrev signOp (i) : WOp (w.src.blankWord i) (w.tgt.blankWord i) :=
  (WAtom.coeff _ _ (sig (t := t) g)).op

private lemma signworks : w.src.table.Works .glob 0 (w.signOp g) :=
  Station.Basic.uniform (S := w.src.table) w.src.blankValid w.src.blankValid
    (fun _ => sig (t := t) g) (fun _ => .base ..) (BoxMat.const (sig (t := t) g))

private lemma pay_sign : w.src.ink.Paid w.src.ink (w.src.table.evalX 0 (w.signOp g)) := by
  suffices w.src.ink.PaidHom w.src.ink (w.src.table.evalX 0 (w.signOp g)).nat by
    simpa [Dress.PaidHom]
  apply Dress.paidHom_high w.src.ink_pmat w.src.ink_pmat
  refine Filter.Eventually.of_forall (fun e => ?_)
  obtain ⟨d,rfl⟩ : ∃ d : OTb b I, d.reindex id b.linLe_loose.lin = e :=
    ⟨e.reindex id b.loose_lin,rfl⟩
  have h := Station.Basic.uniform (S := C.model.station b B) w.src.paperValid w.src.paperValid
    (fun _ => sig (t := t) g) (fun _ => .base ..) (BoxMat.const (sig (t := t) g))
  have n := (C.model.reindex_evalX id b.linLe_loose h.has (w.signworks g).has rfl).nat d
  apply (w.src.ink_premium d).pse.paid_of_comp
  exact ((premium_paid _ _ _ _ _).comp (w.src.ink_premium d).hom).congr n

variable (d : Span b.loose)
private abbrev marks := t.marked t.x d

private lemma unbetti {S : Type} [Semiring S] {n : Type} [Fintype n] [DecidableEq n]
    {U V F C B : Matrix n n S} (h : U * V = 1) (e : V * F = C * B) :
    U * (C * B) = F := by rw [← e, ← Matrix.mul_assoc, h, one_mul]

omit [Finite I] [LinearOrder I] in
private lemma test_sign (r : Span b.loose)
    (hg : ∀ i z, 0 < t.e.val i z → Common.gaussChar z.g = g)
    (i p n l) (hl : t.labels i l) :
    (w.tgt.enterOp d i).testMat p n l *
      ((w.signOp g i).testMat p n l * (w.src.exitOp r i).testMat p n l) =
        (t.op i).testMat p n l := by
  obtain ⟨a,ha⟩ := hl
  have eq : Common.gaussChar (l t.x / l t.y) = g := hg i ⟨a,_⟩ ha
  subst g
  simp only [WOp.testMat, ← Matrix.map_mul]
  exact congrArg (Matrix.map · _) (unbetti (n := t.A.obj.ι)
    (WAtom.bettiIn_out (t.tgt i) t.x (d.atIndex i) p (l t.x))
    (WAtom.bettiOut_tran t.x t.y (d.atIndex i) t.A (t.c i) (t.d i)
      (t.e.atIndex i) t.atX (t.P i) p (l t.x) (l t.y) (r.atIndex i)))


private lemma acc (j : Sonde C.R b.loose B) {r}
    (rr : w.src.table.Restr [arch t.y r] (marks (t := t) d)) :
    j.sense.Accurate (t.zone j.i) (j.cuts (.ord b.loose I) (t.marked t.x d)) (t.labels j.i) := by
  have L {k : Gate b.loose I} (h : w.src.table.Restr (k.cuts (.ord ..)) (t.marked t.x d)) :
      j.sense.Listens (j.cuts (.ord ..) (t.marked t.x d)) (k.key j.i) := by
    have e := h j
    rw [j.cuts_gate] at e
    exact e.listens
  apply j.sense.accurate_arch_edge _
    (L (k := t.gate) (t.restr d w.src.table)) t.x_mem t.y_mem (t.wf.key _)
  rintro v (rfl|rfl)
  · exact L (k := .arch _ d) (t.restr_arch d w.src.table)
  · exact L (k := .arch _ r) rr

private lemma mark_pm {P : Type*} [Category* P] [Preadditive P] [IsIdempotentComplete P] [HasFiniteBiproducts P] {m}
    {X : Sh I (OTb b.loose I) (Obj P)} (p : Paired m X) :
    IsPMat (blankRays b I) (QSlot X (t.marked t.x d)) :=
  p.pm.qslot ((p.frame.regular_contact p.pm.toIsSheaf (t.contact t.x_mem _)).subperm
    (List.Perm.swap ..).subperm)

private lemma tailor {X} (z : Dress (booth C.R b B) X) {ps}
    (h : IsPMat (blankRays b I) (QSlot z.Y ps)) :
    IsPMat (blankRays b I) (z.slot ps).Y := h

lemma pay_mark (hue : t.Hue) (sl : Slate (s t.x) d.val) :
    ∃ a b, (w.src.dress.slot (t.marked t.x d)).Paid (w.tgt.dress.slot (t.marked t.x d))
      (w.eval.descend a b) := by
  obtain ⟨g,hg⟩ := hue
  obtain ⟨r,sr,rr⟩ := mark_guard w.stunt w.src.table sl
  have x := t.marked_slot t.x_mem d w.src.valid
  have y := t.marked_slot t.x_mem d w.tgt.valid
  have z := t.marked_slot t.x_mem d w.src.blankValid
  have px := tailor (C := C) w.src.dress (mark_pm (t := t) d w.src_pair)
  have py := tailor (C := C) w.tgt.dress (mark_pm (t := t) d w.tgt_pair)
  have pz := tailor (C := C) w.src.ink (mark_pm (t := t) d ⟨w.src.ink_frame,w.src.ink_pmat⟩)
  have a := x.restr (t.restr d _)
  have k := y.restr (t.restr d _)
  have o := (arch_short w.src r (w.neary.slate.mpr sr)).1.descend px pz (x.restr rr) (z.restr rr)
  have i := (arch_short w.tgt d (w.nearx.slate.mpr sl)).2.descend pz py
    (z.restr (t.restr_arch d _)) (y.restr (t.restr_arch d _))
  have m := (w.pay_sign g).slot (t.marked t.x d)
  erw [(w.signworks g).has.evalX_qslot z z] at m
  have hfee : 0 + 0 + 0 ≤ t.fee := by simpa using t.fee_nonneg
  have c := ((o.comp m).comp i).relax hfee
  refine ⟨a,k, (congrArg _ (Station.ext_shows x y ?_)).mp c⟩
  intro j
  have lo := ((w.src.exit_works r).has.shows j (K := t.zone j.i)
    (by simp [Draft.exitOp,Track.zone_arch _ t.y_mem])).descend x z rr
  have lm := ((w.signworks g).has.res z z w.src.table.restr_nil).shows j (K := t.zone j.i)
    (by simp [signOp,Track.zone_glob])
  have hi := (C.model.shortWorks b.loose B).bettiIn _ _ w.tgt.valid d (w.nearx.slate.mpr sl)
  have li := (hi.has.shows j (K := t.zone j.i)
    (by simp [Track.zone_arch _ t.x_mem])).descend z y (t.restr_arch d _)
  have rhs := (w.has.shows j (K := t.zone j.i)
    (by simpa [Trip.op,WOp.keys_tranSign_plus,Track.gate] using t.zone_gate j.i)).descend x y (t.restr d _)
  exact (((lo.comp lm).comp li).relax hfee).compared rhs (w.acc d j rr)
    (w.test_sign g d r hg _ _ _)

end Walk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
