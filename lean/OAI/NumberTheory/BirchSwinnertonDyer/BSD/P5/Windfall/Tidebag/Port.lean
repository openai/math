module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Tidebag.Spume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Office
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Pack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Lamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Repeat

/-!
# Prices on components; assembly; detection test
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall

open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat QSlot Twist

namespace Tidebag

variable {α α' : Type} {b : Budget α} {β : α → Type} [∀ i, Fintype (β i)]
  [∀ i, DecidableEq (β i)]

variable {C : Context} {P : Primary} {B : α → AxBlock ℝ Unit} {c : α → ℝ}
  (u : Bill C P b B () c) (p : Pool b.loose β) (d : OTb b.loose Unit)

abbrev tag (m) : Ward (booth C.R b B) (CutSlot u p d m) :=
  (u.dress.slot [p.cut m]).ward d

lemma sharpReg (s) : Regular u.dress.Y [s] :=
  u.frame.regular_single u.pmat.toIsSheaf _

lemma price_onto (m) :
    (tag u p d ⊤).Paid (tag u p d m) (onto u p d m) :=
  have h : p.cut m ≤ p.cut ⊤ := p.cut_mono le_top
  have s : (u.dress.slot _).MatchHom (u.dress.slot _) (shrink u.X h) (shrink u.dress.Y h) :=
    u.dress.matchHom_res _ _ _ _
  (s.app d).paid

lemma price_fill (m) :
    (tag u p d m).Paid (tag u p d ⊤) (fill u p d m) :=
  ((match_into u.dress (brush u p m) (p.tint u.pmat u.frame m)).app d).paid

lemma jacket (q : α' → α) :
    (u.dress.slot [p.cut ⊤]).Coat (haul C.R b B q)
      ((u.pull q).dress.slot [(p.pull q).cut ⊤]) (reattach u p q) :=
  (u.coat q).slot (reindexMap_rays q _) u.pmat (u.pull q).pmat
    (sharpReg u _) (sharpReg (u.pull q) _) (cuts p q) ((u.pullTxn q).natRel_π (descend u p q))

lemma price_reattach (q : α' → α) :
    ((tag u p d ⊤).pull q).PIso (tag (u.pull q) (p.pull q) (up b q d) ⊤)
      ((reattach u p q).app d) :=
  (jacket u p q).app d

local notation "π₁" => Sigma.fst (β := β)
local notation "d'" => up b π₁ d

abbrev stamp :
    Ward (booth C.R (b.comp π₁) (fun i => B (π₁ i))) (Piece u p d) :=
  tag (u.pull π₁) (p.pull π₁) d' (dot β)

variable (h : b.Batch β) (cash : Bool)

abbrev Fleet : Obj (House C.R b.loose B) :=
  (Obj.change (VP.total (batch_loose b h))).obj (Piece u p d)

abbrev read : CutSlot u p d ⊤ ⟶ Fleet u p d h :=
  (VP.adj (batch_loose b h)).change.lift (spray u p d)

abbrev write : Fleet u p d h ⟶ CutSlot u p d ⊤ :=
  (VP.adj (batch_loose b h)).change.desc (pour u p d)

abbrev manifest : Ward (booth C.R b B cash) (Fleet u p d h) :=
  ((stamp u p d).opt cash).sack h

lemma read_paid :
    ((tag u p d ⊤).opt cash).Paid (manifest u p d h cash) (read u p d h) := by
  apply Ward.Paid.lift
  rw [← Ward.opt_pull]
  exact ((price_reattach u p d π₁).hom.comp (price_onto (u.pull π₁) (p.pull π₁) d' (dot β))).opt _

lemma write_paid :
    (manifest u p d h cash).Paid ((tag u p d ⊤).opt cash) (write u p d h) := by
  apply Ward.Paid.desc
  rw [← Ward.opt_pull]
  exact ((price_fill (u.pull π₁) (p.pull π₁) d' (dot β)).comp (price_reattach u p d π₁).inv).opt _

/-! ## Priced assembly -/

omit [∀ i, Fintype (β i)] in
lemma slot_repr (s) : (reps _).essImage (CutSlot u p d s) := by
  have l : Lamp b.loose u.X (u.margin ()) := ⟨ordinaryPM u, u.frameX⟩
  exact l.pin_repr _ _

lemma read_write :
    read u p d h ≫ write u p d h = 𝟙 _ ∧ write u p d h ≫ read u p d h = 𝟙 _ :=
  decompose u p d (slot_repr ..) (slot_repr (u.pull π₁) (p.pull π₁) d' (dot β)) _

def fleetIso : CutSlot u p d ⊤ ≅ Fleet u p d h where
  hom := read u p d h
  inv := write u p d h
  hom_inv_id := (read_write ..).1
  inv_hom_id := (read_write ..).2

theorem fleetPrice :
    ((tag u p d ⊤).opt cash).PIso (manifest u p d h cash) (fleetIso u p d h) :=
  ⟨read_paid .., write_paid ..⟩

/-! ## Split monomorphism to the fleet of pin slots -/

abbrev post (s) : u.Wire d ⟶ CutSlot u p d s :=
  (Γmap (π u.X [p.cut s])).app d

abbrev view : (Obj.change (VP.fan β)).obj (u.Wire d) ⟶ Piece u p d :=
  ((u.pullTxn π₁).app d).hom ≫ post (u.pull π₁) (p.pull π₁) d' (dot β)

/-- From wire to individual pins, in parallel. -/
@[instance_reducible] def haulPins : u.Wire d ⟶ Fleet u p d h :=
  (VP.adj (batch_loose b h)).change.lift (view u p d)

lemma post_onto (s) : post u p d ⊤ ≫ onto u p d s = post u p d s := by
  unfold post onto shrink
  rw [← NatTrans.comp_app, ← Γmap_comp, π_res]

lemma post_spray : (Obj.change (VP.fan β)).map (post u p d ⊤) ≫ spray u p d = view u p d := by
  unfold spray view
  rw [← Category.assoc]
  have eq : (Obj.change (VP.fan β)).map (post u p d ⊤) ≫ ((reattach u p π₁).app d).hom =
      ((u.pullTxn π₁).app d).hom ≫ post (u.pull π₁) (p.pull π₁) d' ⊤ :=
    (u.pullTxn π₁).natRel_π (descend u p π₁) d
  rw [eq, Category.assoc, post_onto]

theorem haulPins_eq : haulPins u p d h = post u p d ⊤ ≫ read u p d h := by
  rw [haulPins, read, BatchAdj.comp_lift, post_spray]

theorem haulPins_paid :
    ((u.ward d).opt cash).Paid (manifest u p d h cash) (haulPins u p d h) := by
  rw [haulPins_eq]
  exact ((u.dress.match_pi _ d).paid.opt cash).comp (read_paid u p d h cash)

theorem haulPins_psm (hc : Concentrated u.dress.Y d)
    (hw : d.width () + u.rent ≤ mass (p.pole ⊤).val) :
    ((u.ward d).opt cash).PSM (manifest u p d h cash) (haulPins u p d h) := by
  have l : Lamp b.loose u.dress.Y (u.margin ()) := ⟨u.pmat, u.frame⟩
  have m := l.wire_mono hc (p := p.cut ⊤) (by
    simp [Pool.cut, unaryCut, u.margin_x]
    rwa [add_comm])
  rw [haulPins_eq]
  exact (((u.dress.match_pi _ d).psm m).opt cash).comp (fleetPrice u p d h cash).psm

/-! ## The detection test -/

variable {c' : α → ℝ} (v : Bill C P b B () c')

abbrev jump := (Γmap (u.jump v)).app d

abbrev jumpSlot (s) : CutSlot u p d s ⟶ CutSlot v p d s :=
  (Γmap (QSlot.map [p.cut s] (u.jump v))).app d

omit [∀ i, Fintype (β i)] in
lemma jump_post (s) :
    jump u d v ≫ post v p d s = post u p d s ≫ jumpSlot u p d v s := by
  unfold jump post jumpSlot
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Γmap_comp, ← Γmap_comp, π_map]

abbrev jumpPiece : Piece u p d ⟶ Piece v p d :=
  jumpSlot (u.pull π₁) (p.pull π₁) d' (v.pull π₁) (dot β)

omit [∀ i, Fintype (β i)] in
lemma jump_view (k : c ≤ c') :
    (Obj.change (VP.fan β)).map (jump u d v) ≫ view v p d =
      view u p d ≫ jumpPiece u p d v := by
  have eq : (Obj.change (VP.fan β)).map (jump u d v) ≫ ((v.pullTxn π₁).app d).hom =
      ((u.pullTxn π₁).app d).hom ≫ jump (u.pull π₁) d' (v.pull π₁) :=
    u.pullJump v k π₁ d
  unfold view
  rw [← Category.assoc, eq, Category.assoc, jump_post, Category.assoc]

theorem jump_haulPins (k : c ≤ c') :
    jump u d v ≫ haulPins v p d h =
      haulPins u p d h ≫ (Obj.change (VP.total (batch_loose b h))).map (jumpPiece u p d v) := by
  unfold haulPins
  rw [BatchAdj.comp_lift, BatchAdj.lift_total, jump_view u p d v k]

include h in
theorem detect (k : c ≤ c')
    (fee : ((u.ward d).opt cash).Paid ((v.ward d).opt cash) (jump u d v))
    (hc : Concentrated u.dress.Y d)
    (hw : d.width () + u.rent ≤ mass (p.pole ⊤).val)
    (pins : ((stamp u p d).opt cash).PSM ((stamp v p d).opt cash) (jumpPiece u p d v)) :
    ((u.ward d).opt cash).PSM ((v.ward d).opt cash) (jump u d v) := by
  refine Ward.PSM.of_comp ?_ fee (haulPins_paid v p d h cash)
  rw [jump_haulPins u p d h v k]
  exact (haulPins_psm u p d h cash hc hw).comp (pins.sack _)

end Tidebag

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
