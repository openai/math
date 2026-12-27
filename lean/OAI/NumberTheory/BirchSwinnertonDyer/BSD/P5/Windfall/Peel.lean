module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GermRig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Paths
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl

/-!
# Reindexing the scalar dress

We check sharp comparison along pullback using uniqueness
on the original models.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {α β I : Type} [Finite I] [LinearOrder I]
variable {C : Context} {P : Primary} {b : Budget α}
variable {B : α → AxBlock ℝ I} {x : I} {c : α → ℝ}

section
variable {R : Realization} [R.World] {M : Model R}
  {γ : Type} {d : Budget β} {e : Budget γ} {v : α → Wrd I}
  (hv : M.Valid b B v)
  (p : β → α) (hp : (b.comp p).LinLe d)
  (q : γ → β) (hq : (d.comp q).LinLe e)

private theorem fits :
    (M.scan hv).FitsPull p hp (M.scan (hv.reindex p hp)) (M.reindex hv p hp) :=
  M.reindex_test hv p hp

theorem two_passes (x) (hx : Concentrated (M.X b B v) x) :
    (Obj.change (House.pull _ q hq.le)).mapIso ((M.reindex hv p hp).app x) ≪≫
      (M.reindex (hv.reindex p hp) q hq).app ((Twist.reindexMap p hp.lin) x) =
      (M.reindex hv (p ∘ q) (hp.then hq)).app x := by
  have h1 := (fits hv p hp).lands x
  have h2 := (fits (hv.reindex p hp) q hq).lands ((Twist.reindexMap p hp.lin) x)
  have h3 := (fits hv (p ∘ q) (hp.then hq)).lands x
  have hy := (M.reindex hv (p ∘ q) (hp.then hq)).conc hx
  apply Iso.ext
  refine (((M.scan hv).repr hx).pull (p ∘ q) (hp.then hq).le).ap_injective
    ((M.scan (hv.reindex (p ∘ q) (hp.then hq))).repr hy) ?_
  unfold Scan.FitsPull.Lands at h1 h2 h3
  let a := ((M.scan hv).rig x).pull (p ∘ q) (hp.then hq).le
  let y := (Twist.reindexMap p hp.lin) x
  let b' := ((M.scan (hv.reindex p hp)).rig y).pull q hq.le
  let c := (M.scan (hv.reindex (p ∘ q) (hp.then hq))).rig ((Twist.reindexMap q hq.lin) y)
  have h0 := congrArg (Seen.pull e q).map h1
  refine (a.ap_comp b' c _ _).trans (Eq.trans ?_ h3.symm)
  exact (congrArg₂ (· ≫ ·) h0 h2).trans (Category.id_comp _)

end

private theorem via_iso {W : Store} {a b c : Obj W.O} {x : Ward W a} {y : Ward W b}
    {z : Ward W c} {i : a ≅ b} {j : a ≅ c} {k : b ≅ c}
    (hi : x.PIso y i) (hj : x.PIso z j) (e : i ≪≫ k = j) :
    y.PIso z k := by
  subst j
  simpa using hi.symm.trans hj

theorem ink_coat (C) {v : α → Wrd I} (hv : C.model.Valid b B v) (q : β → α) :
    (ink C hv).Coat (haul C.R b B q) (ink C (hv.reindex q .rfl))
      (C.model.reindex (hv.reindex id b.linLe_loose) q .rfl) := by
  refine Dress.coat_high (Twist.reindexMap_rays _ _) (ink_pmat C hv)
    (ink_pmat C (hv.reindex q .rfl)) ?_
  let m := (hv.reindex id b.linLe_loose).margin
  refine (Atlas.wideWith_high _ m).mono fun d hd => ⟨?_,?_⟩
  · exact (ink_frame C (hv.reindex q .rfl)).toInertia.inZero (hd.reindex q (.refl _))
  let e := d.reindex id b.loose_lin
  have he : Concentrated (C.model.X b B v) e :=
    (C.model.frame hv).toInertia.inZero (hd.reindex id b.loose_lin)
  refine via_iso ((ink_premium C hv e).pull q) (j := (C.model.reindex hv q
    (b.comp q).linLe_loose).app e) ?_ ?_
  swap
  · exact two_passes hv id b.linLe_loose q .rfl e he
  erw [premium_pull]
  have h := (premium_pIso _ _ _ true ((C.model.reindex hv q .rfl).app e)).trans
    (ink_premium C (hv.reindex q .rfl) _)
  erw [two_passes hv q .rfl id (b.comp q).linLe_loose e he] at h
  exact h

namespace Draft

theorem ink_coat (u : Draft C P b B x c) (q : β → α) :
    u.ink.Coat (haul C.R b B q) (u.pull q).ink (u.blankPullTxn q) :=
  Windfall.ink_coat C u.paperValid q

/-! ## Image of the reading at the sensors -/

open Short ShelfSpot

private theorem ap_right {D E : Type*} [Category* D] [Category* E]
    {F : D ⥤ E} {X Y Z : E} {x' : Rig F X} {y' : Rig F Y}
    (e : Z ≅ Y) {f : x'.rep ⟶ y'.rep} {g : X ⟶ Z}
    (h : x'.ap y' f = g ≫ e.hom) :
    x'.ap (y'.trans e.symm) f = g := by
  rw [← cancel_mono e.hom, ← h]
  simp [Rig.ap,Rig.trans]

variable (u : Draft C P b B x c) (d : OTb b.loose I) (s : Cut (Ctrl b.loose.u ℝ))

abbrev archPanel (_u : Draft C P b B x c) (s : Cut (Ctrl b.loose.u ℝ)) :
    Panel b.loose I := .ofList [iarch x s]

theorem arch_open : OpenOn C.R B (u.archPanel s) {x} :=
  have h : (u.archPanel s).Armed {x} := by
    intro y hy
    rw [show y = x from hy]
    exact ⟨s,Panel.guard_mem (by simp [archPanel, iarch_eq])⟩
  h.openOn C.R B

abbrev xSeat := (u.exit_has s).src.seatRig (u.archPanel s) d
abbrev blankSeat := (u.exit_has s).tgt.seatRig (u.archPanel s) d
abbrev clearWash : WashAll {x} u.word u.blankWord :=
  fun _ => .read _ x (by simp [word, imprint])

theorem ap_exit : (u.xSeat d s).ap (u.blankSeat d s) ((Γmap (u.exit s)).app d) =
    ((u.arch_open s).iso u.clearWash d).hom := by
  let e : WashAll {x} u.word u.blankWord :=
    fun i => .betti _ x (by simp [word, imprint]) (s.atIndex i)
  have h := u.arch_open s
  rw [h.iso_eq h u.clearWash e d (fun _ _ _ => rfl)]
  exact (h.vote (fun i => (e i).hom) d).ap (u.exit_has s) (add_zero d).le

theorem slotWire : u.table.Slot [] u.word :=
  u.table.slot_nil.mpr (u.exit_has 0).src.valid

abbrev wireRig := u.slotWire.seatRig .nil d

theorem ap_mark :
    (u.wireRig d).ap (u.xSeat d s) ((Γmap (QSlot.π u.X [iarch x s])).app d) =
      (seats C.R B u.word).hop (rd x d s) := by
  have a : Step C.R B d .nil d (u.archPanel s) := ShelfSpot.step C.R B (rd x d s)
  have h := a.ap u.slotWire (u.exit_has s).src
  unfold QSlot.Step.arrow at h
  erw [QSlot.Step.hom_eq_cut] at h
  exact h

theorem ap_post_clear :
    (u.wireRig d).ap (u.blankSeat d s) (u.post d s) =
      (seats C.R B u.word).hop (rd x d s) ≫
      ((u.arch_open s).iso u.clearWash d).hom := by
  refine (Rig.ap_comp _ (u.xSeat d s) _ _ _).trans ?_
  rw [u.ap_mark, u.ap_exit]

theorem wireRig_repr (hc : Concentrated u.X d) : (u.wireRig d).Represented :=
  Station.HotSeat.represented (S := u.table) (w := u.word) (x := d) (P := .nil) ⟨u.slotWire,hc⟩

abbrev pinRig := (u.arch_open s).washRig u.clearWash (u.exit_has s).tgt d

theorem post_seen :
    (u.wireRig d).ap (u.pinRig d s) (u.post d s) =
      (seats C.R B u.word).hop (rd x d s) :=
  ap_right ((u.arch_open s).iso u.clearWash d) (u.ap_post_clear d s)

theorem tear_seen {s t} (h : s ≤ t) :
    (u.pinRig d t).ap (u.pinRig d s) (u.tear d h) =
      (seats C.R B u.word).hop (short x d h) := by
  have a : Step C.R B d (u.archPanel t) d (u.archPanel s) :=
    ShelfSpot.step C.R B (short x d h)
  have h' := a.wash_ap (u.arch_open t) (u.arch_open s) u.clearWash
    (u.exit_has t).tgt (u.exit_has s).tgt
  unfold QSlot.Step.arrow at h'
  rw [QSlot.Step.hom_eq_res] at h'
  exact h'

/-!
## On loosening the budget

On marker rigs, the reindexing of the blank models from the original to
the loose budget shows up as the identity on sensors.
-/

theorem paper_fit : (C.model.scan u.paperValid).FitsPull id b.linLe_loose
    (C.model.scan u.blankValid) u.paperTxn :=
  C.model.reindex_test u.paperValid id b.linLe_loose

abbrev atPaper (s : Cut (Ctrl b.loose.u ℝ)) : Cut (Ctrl b.u ℝ) :=
  ⟨Ctrl.reindex id b.loose_lin s.val,s.prop⟩

abbrev paperPanel (_u : Draft C P b B x c) (s : Cut (Ctrl b.loose.u ℝ)) :
    Panel b I := .ofList [iarch x (atPaper s)]

theorem paper_open : OpenOn C.R B (u.paperPanel s) {x} :=
  have h : (u.paperPanel s).Armed {x} := by
    intro y hy
    rw [show y = x from hy]
    exact ⟨atPaper s,Panel.guard_mem (by simp [paperPanel, iarch_eq])⟩
  h.openOn C.R B

theorem paper_slot : (C.model.station b B).Slot [iarch x (atPaper s)] u.blankWord := by
  rw [← archCuts]
  exact C.model.gate u.paperValid (Gate.wf_arch ..)

abbrev paperSeat := (u.paper_slot s).seatRig (u.paperPanel s) (d.reindex id b.loose_lin)

abbrev paperPin := (u.paper_open s).washRig u.clearWash (u.paper_slot s)
  (d.reindex id b.loose_lin)

theorem paper_desc :
    u.paperTxn.Descends [iarch x (atPaper s)] [iarch x s] :=
  u.paper_fit.descends (u.paperPanel s)
    (u.paper_slot s).regScan (u.exit_has s).tgt.regScan

abbrev paper_pin :
    (Obj.change (ease C.R b B)).obj (u.paperPin d s).rep ≅ u.Sheet d s :=
  (u.paperTxn.qslot (u.paper_desc s)).app _

theorem paper_seat :
    ((u.paperSeat d s).pull id b.linLe_loose.le).ap (u.blankSeat d s) (u.paper_pin d s).hom =
      𝟙 _ :=
  (u.paper_fit.panel (u.paperPanel s)
    (u.paper_slot s).regScan (u.exit_has s).tgt.regScan).lands (d.reindex id b.loose_lin)

private theorem conjug {D E : Type*} [Category* D] [Category* E]
    {F : D ⥤ E} {X Y : E} {x y : Rig F Y} {z : Rig F X} {e : X ≅ Y}
    {f} (h : x.ap y f = 𝟙 _) {i} (k : z.ap x i = e.hom) :
    z.ap (y.trans e.symm) (i ≫ f) = 𝟙 _ := by
  apply ap_right
  erw [Rig.ap_comp _ x, h, k, Category.comp_id, Category.id_comp]

private theorem ap_id' {D E : Type*} [Category* D] [Category* E]
    {F : D ⥤ E} {X Y : E} (x : Rig F Y) (e : X ≅ Y) :
    (x.trans e.symm).ap x (𝟙 _) = e.hom := by simp [Rig.ap, Rig.trans]

omit [Finite I] [LinearOrder I] in
private theorem rekey {X Y : Seen C.R b B}
    (x : Rig (saw C.R b B) Y) (e : X ≅ Y)
    (y : Rig (saw C.R b.loose B) ((Seen.pull b.loose id).obj Y))
    (e' : (Seen.pull b.loose id).obj X ≅ ((Seen.pull b.loose id).obj Y))
    {f} (eq : (Seen.pull b.loose id).map e.hom = e'.hom)
    (p : (x.pull id b.linLe_loose.le).ap y f = 𝟙 _) :
    ((x.trans e.symm).pull id b.linLe_loose.le).ap (y.trans e'.symm) f = 𝟙 _ := by
  have h := Rig.ap_pull (u := x.trans e.symm) (v := x) id b.linLe_loose.le (𝟙 _)
  have g := conjug p (h.trans ((congrArg _ (ap_id' x e)).trans eq))
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at g
  exact g

theorem paper_pin_ap :
    ((u.paperPin d s).pull id b.linLe_loose.le).ap (u.pinRig d s)
      (u.paper_pin d s).hom = 𝟙 _ :=
  without_expected_type rekey
    (u.paperSeat d s)
    ((u.paper_open s).iso u.clearWash (d.reindex id b.loose_lin))
    (u.blankSeat d s) ((u.arch_open s).iso u.clearWash d)
    rfl (u.paper_seat d s)

end Draft
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
