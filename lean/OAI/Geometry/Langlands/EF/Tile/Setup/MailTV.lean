module

public import OAI.Geometry.Langlands.EF.Tile.Setup.Spokes
public import OAI.Geometry.Langlands.EF.Tile.Setup.MasksTV
import OAI.Geometry.Langlands.EF.BV.Arithmetic

/-!
# Trivalent realization of the audit fields and of the Mail assignment
-/


@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

set_option synthInstance.maxSize 1024

@[tv_rule] lemma tc_stampsFields : TC 0 c.stampsFields := by
  unfold stampsFields
  tvolume
  simp

@[tv_rule] lemma tc_auditFields :
    TC (c.total 40) (fun x : c.Tokens × c.Jobs => c.auditFields x.1 x.2) := by
  change TC _ (fun x : c.Tokens × c.Jobs =>
    let X := c.src x.1
    (fun z : c.Key => (z.2,x.2 z), fun f i => c.pull (X f i) x.1))
  tvolume
  tile_grade

@[tv_rule] lemma tc_send :
    TC (c.total 40) (fun x : c.Tokens × c.Stamps => c.send x.1 x.2) := by
  change TC _ (fun x : c.Tokens × c.Stamps =>
    let X := c.src x.1
    let Y := fun f (i : c.Step f) => c.push (X f i) (x.2 f i.castSucc)
    fun a f i => (X f i a, Y f i a))
  tvolume
  tile_grade

@[tv_rule] lemma tc_recv :
    TC (c.total 40) (fun x : c.Layers × c.Stamps => c.recv x.1 x.2) := by
  change TC _ (fun x : c.Layers × c.Stamps =>
    let Y := fun f (i : c.Step f) => c.push (x.1 f i) (x.2 f i.succ)
    fun a f i => (x.1 f i a, Y f i a))
  tvolume
  tile_grade


abbrev Map := c.Addr → c.Addr

@[tv_rule] lemma tc_encode : TC 0 c.encode := .rewire c.encode_rewire

@[tv_rule] lemma tc_metadata :
    TC (c.total 50) (fun x : c.Map × c.Tokens × c.Layers × c.Stamps =>
      c.metadata x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  change TC _ (fun x : c.Map × c.Tokens × c.Layers × c.Stamps =>
    let X := c.send x.2.1 x.2.2.2
    let Y := c.recv x.2.2.1 x.2.2.2
    fun a => ((true,c.encode (Y a)), (true,x.1 a,c.encode (X a))))
  tvolume
  tile_grade

@[tv_rule] lemma tc_sent (f i d) : TC (c.row 10) (c.sent f i d) := by
  change TC _ (fun j : c.PathJob f => (BitVec.ofFin d).ult (j.2.2.2 i))
  tvolume
  tile_grade

@[tv_rule] lemma tc_spoke (f i d) :
    TC (c.total 20) (fun x : c.Jobs × c.Stamps × c.Cargo × c.Cargo =>
      c.spoke x.1 x.2.1 x.2.2.1 x.2.2.2 f i d) := by
  unfold spoke
  tvolume
  tile_grade


local instance : c.Bound (Nat.card c.Lane) .base := inferInstanceAs (c.Bound c.slots .base)

abbrev MailIn := c.Map × c.Tokens × c.Jobs × c.Cargo × c.Aux

@[tv_rule] lemma tc_letters :
    TC (c.total 60) (fun x : c.MailIn =>
      c.letters x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  refine TC.mono (TC.pi (n := fun _ => c.total 55) ?_) ?_
  · rintro (_|⟨f,i,d⟩) <;> simp only [letters] <;> tvolume <;> tile_grade
  · tile_grade

@[tv_rule] lemma tc_castSlot (s : c.Slot) : TC 0 (fun L => c.castSlot L s) := by
  unfold castSlot
  cases c.slot s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> tvolume <;> simp

@[tv_rule] lemma tc_post : TC 0 c.post := by
  unfold post
  tvolume
  simp

@[tv_rule] lemma tc_mail :
    TC (c.total 65) (fun x : c.MailIn =>
      c.mail x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold mail
  tvolume
  tile_grade

end OAI.Geometry.Langlands.EF.Tile.Setup
