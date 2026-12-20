module
public import OAI.NumberTheory.EllipticRank.Flux.Shade

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth HX Flux FQ
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

variable {z : Input} {m : Mill z} {r : Pool z} {X Y Z W : m.C.Obj}

/-- PP evidence for source, target and map graph. -/
structure Dress (r : Pool z) (f : X ⟶ₕ Y) where
  src : Canvas r X
  dst : Canvas r Y
  map : Shade r f.graph

abbrev pigment : Space := (internalSpace Dyn.{1}).prod ((internalSpace Dyn.{1}).prod
  ((internalSpace Dyn.{1}).prod ((internalSpace Dyn.{0}).prod (internalSpace Dyn.{0}))))
abbrev silk := pigment.prod pigment
abbrev basket := silk.prod (silk.prod pigment)

variable {f : X ⟶ₕ Y}

instance : Law (Dress r f) basket :=
  Law.pull (β := Canvas r X × Canvas r Y × Shade r f.graph) (fun a => (a.src,a.dst,a.map))

instance : AllLegal (Dress r f) :=
  ⟨fun a i => ⟨legal_all a.src i,legal_all a.dst i,legal_all a.map i⟩⟩

namespace Dress

@[legal] theorem legal_mk : Legal (fun X Y => @Dress.mk z m X Y r) := by
  legal_intro T X hX Y hY f hf x h y g u k
  exact ⟨h,g,k⟩

@[legal] theorem legal_src : Legal (fun X Y => @Dress.src z m X Y r) := by
  legal_intro T X hX Y hY f hf x h
  exact h.1

@[legal] theorem legal_dst : Legal (fun X Y => @Dress.dst z m X Y r) := by
  legal_intro T X hX Y hY f hf x h
  exact h.2.1

@[legal] theorem legal_map : Legal (fun X Y => @Dress.map z m X Y r) := by
  legal_intro T X hX Y hY f hf x h
  exact h.2.2

def spell (cx : Canvas r X) (cy : Canvas r Y) (a : Spell f) : Dress r f :=
  ⟨cx,cy,cx.graph cy a⟩

def id (cx : Canvas r X) : Dress r (Hom.id X) := spell cx cx (Spell.id X)

def move {g : X ⟶ₕ Y} (a : Dress r f) (_e : f = g) : Dress r g :=
  ⟨a.src,a.dst,a.map.move (by rw [_e])⟩

def meet {U V : X.Sub} (a : Shade r U) (b : Shade r V) : Shade r (U ⊓ V) :=
  ⟨a.val.meet b.val,by rw [Pool.Paint.read_meet,a.prop,b.prop]; rfl⟩

def comp {g : Y ⟶ₕ Z} (b : Dress r g) (a : Dress r f) : Dress r (g.comp f) :=
  let c := a.src.prod (b.src.prod b.dst)
  let l := Spell.fst X (Y ×ₕ Z)
  let rt := Spell.snd X (Y ×ₕ Z)
  let d := meet (a.map.preimage (l.pair ((Spell.fst Y Z).comp rt)) c.1)
    (b.map.preimage rt c.1)
  ⟨a.src,b.dst,(d.image (l.pair ((Spell.snd Y Z).comp rt)) (a.src.prod b.dst).2).move (by
    ext
    simp [hx_mem,Obj.El.ext_iff,Obj.El.exists_pair])⟩

def twin {g : Z ⟶ₕ W} (a : Dress r f) (b : Dress r g) : Dress r (f.prod g) :=
  let c := a.src.prod b.src
  let d := a.dst.prod b.dst
  let l := Spell.fst (X ×ₕ Z) (Y ×ₕ W)
  let rt := Spell.snd (X ×ₕ Z) (Y ×ₕ W)
  let p := ((Spell.fst X Z).comp l).pair ((Spell.fst Y W).comp rt)
  let q := ((Spell.snd X Z).comp l).pair ((Spell.snd Y W).comp rt)
  ⟨c,d,((a.map.prod b.map).preimage (p.pair q) (c.prod d).1).move
    (by ext; simp [Obj.El.ext_iff])⟩

def copair {g : Z ⟶ₕ Y} (a : Dress r f) (b : Dress r g) : Dress r (f.copair g) :=
  ((spell (a.dst.prod b.dst) a.dst ((Spell.fst Y Y).add (Spell.snd Y Y))).comp (a.twin b)).move
    (Hom.ext fun _ => by simp)

def neg (a : Dress r f) : Dress r (-f) :=
  ((spell a.dst a.dst (Spell.id Y).neg).comp a).move (Hom.ext fun _ => by simp)

def inverse (a : Dress r f) (h : f.Bijective) : Dress r (f.inv h) :=
  ⟨a.dst,a.src,(a.map.preimage ((Spell.snd Y X).pair (Spell.fst Y X)) (a.dst.prod a.src).1).move (by
    ext u; simp
    constructor
    · intro e; rw [←e]; simp
    · intro e; rw [←e]; simp)⟩

@[legal] theorem legal_spell : Legal (@spell z m r) := by unfold spell; legal

@[legal] theorem legal_id : Legal (@id z m r) := by unfold id; legal

@[legal] theorem legal_move : Legal (@move z m r) := by unfold move; legal

@[legal] theorem legal_meet : Legal (@meet z m r) := by unfold meet; legal

@[legal] theorem legal_comp : Legal (@comp z m r) := by unfold comp; legal

@[legal] theorem legal_twin : Legal (@twin z m r) := by unfold twin; legal

@[legal] theorem legal_copair : Legal (@copair z m r) := by unfold copair; legal

@[legal] theorem legal_neg : Legal (@neg z m r) := by unfold neg; legal

@[legal] theorem legal_inverse : Legal (@inverse z m r) := by unfold inverse; legal

variable {I : NSA.Obj.{0}} [z.G.Small I]

def block {g : I → X ⟶ₕ Y} (a : ∀ i, Dress r (g i))
    (hg : Legal g := by legal) (ha : Legal a := by legal) :
    Dress r (Hom.block (A := fun _ => X) (B := fun _ => Y) g) :=
  let c := Canvas.pi (A := fun _ => X) (fun i => (a i).src)
  let d := Canvas.pi (A := fun _ => Y) (fun i => (a i).dst)
  let l := Spell.fst (X.pow I) (Y.pow I)
  let rt := Spell.snd (X.pow I) (Y.pow I)
  let p := Spell.pi (fun i => ((Spell.eval (fun _ => X) i).comp l).pair
    ((Spell.eval (fun _ => Y) i).comp rt))
  let u := Shade.pi (A := fun _ => X ×ₕ Y) (T := fun i => (g i).graph) (fun i => (a i).map)
  ⟨c,d,(u.preimage p (c.prod d).1).move (by
    ext
    simp (disch := licit)
    constructor
    · intro h; exact Obj.El.pi_ext fun i => by simpa (disch := licit) using h i
    · intro h i; rw [←h]; simp (disch := licit))⟩

def copi {g : I → X ⟶ₕ Y} (d : Canvas r Y) (a : ∀ i, Dress r (g i))
    (hg : Legal g := by legal) (ha : Legal a := by legal) :
    Dress r (Hom.copi (A := fun _ => X) g) :=
  (spell (d.pow I) d (Spell.codiag I Y)).comp (block a)

@[legal] theorem legal_block : Legal (@block z m r) := by unfold block; legal

@[legal] theorem legal_copi : Legal (@copi z m r) := by unfold copi; legal

end Dress
end OAI.NumberTheory.EllipticRank.Desk
