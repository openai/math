module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Activate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.PF.Freeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Pane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrameHue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.PlainRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.HubBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Restrict.Concord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Inscribe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Market
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Thin

/-!
# Panes in plain gauges

On a pane band there is a specific rectangular gauge: regard
it as the sections of a rectangle with root width equal to the
band duration, via a common bridge. We derive the formula for
band maps of pane inclusions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P5.PF
open SharedCat P2 P4

section Decode
/- Slot calculation in wrappers, to dodge reductions of a long
slot at a complicated sheaf. -/
variable {I : Type} [Fintype I]
variable {L : Type*} [Category* L] [Abelian L]
variable {X : Sh I (Tw I) L}

def blurb (X : Sh I (Tw I) L) (ps) {d e} (h : d ≤ e) :
    Alcove X d ⟶ Alcove (QSlot X ps) e :=
  Folio.restrict X (x:=⟨[],d⟩) (y:=⟨ps,e⟩)
    (Folio.le_of_subset h (by simp))

variable {d e : Tw I}

lemma blurb_nil (h : d ≤ e) : blurb X [] h = up X h :=
  Folio.Sends.res_of_deg _

end Decode

end BSD.P5.PF

namespace BSD.P3.Raw.Cabin
open SharedCat P2 P4 P5 PF

variable {C : Context} {b : Cabin C} {D E : C.R.Rect}
variable (W : b.Inscriber) (M : ModuleCat.{0} ℤ)

def Inscriber.sheet {ps e Y} (hc : b.Caption ⟨ps,e⟩ Y) :
    (C.R.eval.obj M).obj Y.raw ≅ Alcove (QSlot (b.studio M) ps) e :=
  (W.iso hc M).symm

def Inscriber.rectangle (hd : b.Seated D) :
    (C.R.eval.obj M).obj (C.specs.obj D) ≅ Alcove (b.studio M) (b.slab D) :=
  W.sheet M hd.caption

lemma Inscriber.blurb {ps e Y} (hd : b.Seated D)
    (hc : b.Caption ⟨ps,e⟩ Y) (j : b.slab D ≤ e) :
    (W.rectangle M hd).hom ≫ blurb (b.studio M) ps j =
    (C.R.eval.obj M).map ((C.plain D).res Y) ≫ (W.sheet M hc).hom := by
  rw [← Iso.eq_inv_comp, ← Category.assoc, ← Iso.comp_inv_eq]

  exact W.res hd.caption hc (Folio.le_of_subset j (by simp)) M

def Inscriber.screen : b.Screen M where
  read h := (W.rectangle M h).hom
  inc h k j := by
    have a := (W.blurb M h k.caption (b.slab_mono j)).symm
    rw [blurb_nil] at a
    rw [← h.plain.res k.plain j]
    exact a

end BSD.P3.Raw.Cabin

namespace BSD.P4.Ribbon
open P2 SharedCat P5 PF

variable {C : Context} {X Y : Ribbon} {z : Zone}

/-- A scalar pane. -/
structure Board (X : Ribbon) (C : Context) : Prop where
  valid : X.Valid C
  pane : X.pane = X
  scalar : X.coeff = 1

/-- The corresponding rectangle. -/
abbrev plate (X : Ribbon) (C : Context) (z : Zone) :=
  X.frameRect C z.v z.k z.l

namespace Board

lemma eq (h : X.Board C) (z : Zone) :
    X.bandObj C z = C.specs.obj (X.plate C z) :=
  h.valid.pane_scalar h.pane h.scalar ..

def turn (h : X.Board C) (q : X.bandObj C z ⟶ X.bandObj C z) : End (C.specs.obj (X.plate C z)) :=
  eqToHom (h.eq z).symm ≫ q ≫ eqToHom (h.eq z)

end Board


lemma Board.lit (h : X.Board C) : X.Lit C :=
  ⟨h.valid,by rw [← h.pane,leaves_pane],h.scalar⟩

lemma Board.plain (h : X.Board C) (z : Zone) : C.Plain (X.plate C z) :=
  h.lit.plain ..

lemma Board.plain_res (h : X.Board C) (z : Zone) {Z : Dress C} (hz : Z.Valid)
    (s : (X.bridge C z.v z.k z.l).cell.Refines Z.cell) :
    ((X.wire C).dressB z.v z.k z.l).res Z =
    eqToHom (h.eq z) ≫ (C.plain (X.plate C z)).res Z := by
  suffices ∀ e : ((X.wire C).dressB z.v z.k z.l).raw = C.specs.obj (X.plate C z),
      ((X.wire C).dressB z.v z.k z.l).res Z =
      eqToHom e ≫ (C.plain (X.plate C z)).res Z from this _
  rw [h.valid.pane_dress h.pane]
  exact fun _ => h.lit.hub_res _ _ _ hz s

lemma Restrict.bridge_refines (h : X.Restrict Y)
    (hx : X.Valid C) (hy : Y.Valid C)
    (fixed : X.base X.star.root = Y.base X.star.root) (v k l) :
    (X.bridge C v k l).cell.Refines (Y.bridge C v k l).cell := by
  have eq : X.frameCap v k l = Y.frameCap v k l := by
    rw [frameCap,frameCap,width,width,fixed,h.root]
  let r := h.refines hx hy
  change ((X.wireData C).readCell v k l (X.frameCap v k l)).Refines
    ((Y.wireData C).readCell v k l (Y.frameCap v k l))
  rw [TreeWireData.readCell,TreeWireData.readCell,eq,
    TreeWireData.mark,TreeWireData.mark,r.root]
  exact (r.cellE _).cut _

/-- Postcompose with the bridge of Y. -/
def hop (Y : Ribbon) (C : Context) (z : Zone) :
    Y.bandObj C z ⟶ (Y.bridge C z.v z.k z.l).raw :=
  ((Y.wire C).dressB z.v z.k z.l).res _

lemma Board.transfer (hx : X.Board C) (hy : Y.Valid C)
    (h : X.Restrict Y)
    (fixed : X.base X.star.root = Y.base X.star.root) (z : Zone) :
    bandRes C X Y z ≫ hop Y C z =
    eqToHom (hx.eq z) ≫ (C.plain (X.plate C z)).res (Y.bridge C z.v z.k z.l) := by
  rw [(h.tight hx.valid hy z.v).bandRes_eq,h.res_app hx.valid hy]
  exact ((hx.valid.dressB ..).res_comp (hy.dressB ..) (hy.bridge ..)
    ((h.refines hx.valid hy).cellB ..) (hy.band_bridge ..)).trans
    (hx.plain_res z (hy.bridge ..) (h.bridge_refines hx.valid hy fixed ..))

lemma PaneInc.root_plate (h : PaneInc X Y) (C : Context) (z : Zone) :
    X.plate C z X.star.root = Y.plate C z X.star.root := by
  rw [plate,plate,frameRect_root,h.root, frameRect_root,
    frameRoot,frameRoot,width,width,h.fixed,h.root]

lemma PaneInc.plate_le (h : PaneInc X Y)
    (hx : X.Valid C) (hy : Y.Valid C) (z : Zone) :
    X.plate C z ≤ Y.plate C z := by
  intro i
  by_cases e : i = X.star.root
  · rw [e, h.root_plate]
  rw [plate,plate,hx.frameRect_ne _ _ _ e,hy.frameRect_ne _ _ _ (h.root ▸ e)]
  exact h.base _

lemma PaneInc.band (h : PaneInc X Y)
    (hx : X.Board C) (hy : Y.Board C) (z : Zone) :
    bandRes C X Y z = eqToHom (hx.eq z) ≫
      Box.inc C.specs (h.plate_le hx.valid hy.valid z) ≫ eqToHom (hy.eq z).symm := by
  have i : IsIso (hop Y C z) :=
    (hy.valid.iso_bridge (hy.valid.dressB ..) le_rfl rfl).isIso
  rw [← cancel_mono (hop Y C z),hx.transfer hy.valid h.restrict h.fixed]
  have e : hop Y C z = _ := hy.plain_res z (hy.valid.bridge ..) (.refl _)
  simp only [e,Category.assoc,eqToHom_trans_assoc,eqToHom_refl, Category.id_comp]
  have m := h.plate_le hx.valid hy.valid z
  rw [← (hx.plain z).res (hy.plain z) m,
    (hx.plain z).valid.res_comp (hy.plain z).valid (hy.valid.bridge ..)
      (Context.plain_refines_iff.mpr m) (hy.lit.bridge ..)]

def Zone.mark (z : Zone) := stud z.v (z.l-z.k)

lemma Zone.spare (z : Zone) : apart (Pole.atBase z.v.spare) z.mark.val := by
  classical
  rintro (x | t)
  · by_cases h : x.base = z.v
    · left; simp [Pole.atBase_inl,h, z.v.spare_ne.symm]
    right; simp [Zone.mark,stud,Pole.atBase_inl,h]
  · left; simp

lemma width_plate (X : Ribbon) (C : Context) (z : Zone) :
    (X.plate C z X.star.root).width = z.mark.val.width := by
  simp [plate,Zone.mark,stud]

abbrev LeafIndex (Y : Ribbon) := ↥Y.leaves

lemma Board.turn_nprod (b : X.Board C) {J : Type} [Fintype J]
    (q : J → End (X.bandObj C z)) :
    b.turn (nprod Finset.univ q) = nprod Finset.univ (fun j => b.turn (q j)) :=
  map_nprod (eqToIso (b.eq z)).conj _ q

variable {I : Type} {u : I → ℝ} {x y : I → Ribbon} {z : I → Zone}

namespace Skinny

lemma board (h : Skinny C u x) (i) : (x i).pane.Board C :=
  ⟨h.pane.valid i, rfl, h.scalar i⟩

lemma slim_plate (h : Skinny C u x) (hz : Zone.Small u z) :
    Box.Slim u (fun i => (x i).plate C (z i)) :=
  h.slim_frame hz.size hz.k hz.l

/-- Price and splitting for arbitrary pane increases. -/
lemma price_pane (hx : Skinny C u x) (hy : Skinny C u y) (hz : Zone.Small u z)
    (e : ∀ i, PaneInc (x i) (y i)) :
    SubQ u (fun i => bandRes C (x i) (y i) (z i)) ∧
    ∃ f, SubQ u f ∧ ∀ i, bandRes C (x i) (y i) (z i) ≫ f i = 𝟙 _ := by
  have bx i : (x i).Board C := ⟨hx.valid i,(e i).src,hx.scalar i⟩
  have by' i : (y i).Board C := ⟨hy.valid i,(e i).tgt,hy.scalar i⟩
  let j i := (e i).plate_le (hx.valid i) (hy.valid i) (z i)
  constructor
  · have a := Context.subQ_specs_inc (hx.slim_plate hz) (hy.slim_plate hz) j
    exact ((Affordable.along_eq (fun i => (bx i).eq (z i))).comp
      (a.comp (.along_eq (fun i => ((by' i).eq (z i)).symm)))).congr
      (fun i => ((e i).band (bx i) (by' i) (z i)).symm)
  · obtain ⟨f,a,r⟩ := Context.split_specs_inc (hx.slim_plate hz) (hy.slim_plate hz) j
    refine ⟨_,(Affordable.along_eq (fun i => (by' i).eq (z i))).comp
      (a.comp (.along_eq (fun i => ((bx i).eq (z i)).symm))), fun i => ?_⟩
    rw [(e i).band (bx i) (by' i)]
    simp [reassoc_of% r]

end Skinny
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
