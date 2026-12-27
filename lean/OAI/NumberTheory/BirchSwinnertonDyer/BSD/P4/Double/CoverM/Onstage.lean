module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Cameo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Trials
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Play.Deed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SensorFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pledge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Extend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ForestMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Query.Divide

/-!
# Trials tensored with H

This is the interface between `Corner` (the approximation argument
on tagged objects) and the spare-axis descent. Joint-axes product
identifications on dry tagged objects are what
transfer trials to the tensor of a unary query.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Short Core Germ Log

variable {R : Realization} [R.World] {N : Model R} {P : Stage N}
variable {α : Type} {b : Budget α} {Z X : α → AxBlock ℝ Unit} {B : α → AxBlock ℝ Ax}

namespace Play

abbrev Deed.token (d : Deed P b Z) (h : Level R b) : Token R b Z :=
  ⟨d.H h,d.rig h,d.repr h⟩

abbrev deed (s : Seat N b Z) (w : P.Window α) : Deed P b Z :=
  ⟨w,s⟩

def deal (P : Stage N) : P.Deal where
  coupon s w := (deed s w).token (floor _ _)
  pull s w _ _ r le h := ⟨_,(deed s w).pull_floor r h le⟩
  split s w l r hw hl hr := (deed s w).split _ (deed s l) (deed s r) hw hl hr
  gain_bump s := ⟨(deed s _).retract,(deed s _).copies rfl⟩

lemma change (d : Deed P b Z) (h : Level R b) :
    ((deal P).coupon d.toSeat d.toWindow).Twin (d.token h) :=
  d.shift h

/-- Trial setting from Cameo, plus a choice of tray. -/
structure Tile (P : Stage N) (b : Budget α)
    (Z X : α → AxBlock ℝ Unit) (B : α → AxBlock ℝ Ax) where
  r : P.Run b X
  zSeat : Seat N b Z
  f : Foyer Z X B
  jointSeat : Seat N b B
  t : P.Tip b
  tray : Tray (r.pilot jointSeat t)

namespace Tile

variable (T : Tile P b Z X B)

abbrev L := T.r.pilot T.jointSeat T.t

abbrev d := deed T.zSeat T.t.toWindow
abbrev h : Level R b := ⟨T.tray.height, T.tray.height_lin, T.tray.tall⟩
abbrev width := T.tray.wire .dry
lemma pos : T.width = iheft z T.h.val + iheft x (T.r.c.times P.T) := rfl

abbrev fork := Paired.fork T.f

abbrev tensor := Seen.tensor (R := R) (b := b) T.fork

def xpin : Option (Cut ℝ) → Panel b Unit
  | none => .nil
  | some q => pinPanel (T.r.mark q)

def pin (u : Option (Cut ℝ)) : Panel b Ax := .ofList (T.L.cuts u)

lemma pair (u) : Paired T.h.width .nil T.r.width (T.xpin u) T.width (T.pin u) where
  left := Panel.safe_nil
  right := by cases u; exact Panel.safe_nil; exact Germ.safe _
  both := by cases u; exact Panel.safe_nil; exact Panel.safe_one _
  degree := by
    rw [T.pos,knot,Level.width,Stage.Run.width,add_comm]
    simp only [iheft_eq, extend_heft]
    rfl
  cuts := by
    cases u with
    | none => exact Seamless.nil
    | some q =>
      change Seamless [] [iarch _ _] [iarch _ _]
      simp only [iarch_eq]
      exact Seamless.nil.old ..

abbrev vz := Rise.word T.d.hi

abbrev both (w : α → Wrd Unit) := Paired.pair T.vz w

abbrev ordinary (w u) := seat R X w T.r.width (T.xpin u)

abbrev slot (s : Sonde R b B) (w : α → Wrd Ax) (u) :=
  s.sense.slot (w s.i) (T.L.cutsT s u)

abbrev plain (w : α → Wrd Ax) (u : Option (Cut ℝ)) : Seen R b B :=
  fun s => (Γ (s.sense.slot (w s.i) (T.L.marks s u))).obj (T.tray.tone s .dry)

@[reducible] def Tagged (w : α → Wrd Ax) (u : Option (Cut ℝ)) : Seen R b B :=
  fun s => (Γ (T.slot s w u)).obj (T.tray.tone s .dry)

def strip (w u) : T.plain w u ⟶ T.Tagged w u :=
  fun s => (Γmap (s.sense.res _ (T.L.impose s u))).app _

def read (w u) : T.Tagged w none ⟶ T.Tagged w u :=
  fun s => (Γmap (s.sense.res _ (T.L.more s u))).app _

abbrev stack (w u) :=
  T.tensor.obj (T.d.H T.h) (T.ordinary w u)

/-! Package up the comparisons, indexing by the *joint* word as well as
the unary one. This way we can just match words (and operation codes
and band) when specializing to the tray's words, saving on defeq.
-/

structure Port (w v u) where
  iso : T.stack w u ≅ T.Tagged v u
  external
    (hx : (N.station b X).Slot (T.xpin u).cuts w)
    (hb : (N.station b B).Slot (T.L.cuts u) v)
    {r : Rig (saw R b B) (T.Tagged v u)}
    (l : (hb.rig T.width).LSE r (T.strip v u)) :
    (Rig.times T.fork (T.d.rig T.h) (hx.seatRig (T.xpin u) T.r.width)).LIso r iso

structure Marked (w v) where
  port (u) : T.Port w v u
  square (u) (t' : Step R X T.r.width (T.xpin none) T.r.width (T.xpin u)) :
    T.tensor.map (𝟙 _) (t'.arrow w) ≫ (port u).iso.hom =
      (port none).iso.hom ≫ T.read v u

def relay {v w : α → Wrd Ax} (f : ∀ i, WOp (v i) (w i))
    (h : ∀ s : Sonde R b B, (f s.i).Fair .glob) (u) :
    T.Tagged v u ⟶ T.Tagged w u :=
  fun s => ((h s).sat s.sense (T.L.cutsT s u)).Γ.app _ _ (add_zero _).le

def act {v w w' v' u} (e : T.Port w v u) (c : T.Port w' v' u)
    (g : T.ordinary w u ⟶ T.ordinary w' u) :
    T.Tagged v u ⟶ T.Tagged v' u :=
  e.iso.inv ≫ T.tensor.map (𝟙 _) g ≫ c.iso.hom

-- Hold back reduction in defeq comparisons of band inc.
private def silenced {p : Nat.Primes} {A : Type*} [Category* A] [HasZeroMorphisms A]
    (F : STw p Ax ⥤ A) (q : Cut (STw p Ax)) (t : STw p Ax) {Y : A} (g : F.obj t ⟶ Y) :=
  QSlot.inc F q t ≫ g = 0

structure Hook (v w : α → Wrd Ax) (f : ∀ i, WOp (v i) (w i))
    (h : ∀ s : Sonde R b B, (f s.i).Fair .glob)
    (j : ∀ s : Sonde R b B, Cut (STw s.p Ax)) where
  c : T.Port T.r.C v none
  e : T.Port T.r.E w none
  square :
    T.tensor.map (𝟙 _) T.r.ce ≫ e.iso.hom =
      c.iso.hom ≫ T.relay f h none
  quiet {g} (hg : T.r.Compatible g) (s : Sonde R b B) :
    silenced (Γ (T.slot s w none)) (j s) (T.tray.tone s .dry) (T.act e c g s)

/-! ## Constructing the ports -/

section
variable (s : Sonde R b B)

lemma tag_reg (w : Wrd Ax) (u) : QSlot.Regular (s.sense.X w) (T.L.cutsT s u) := by
  have m : LegTwist.Mark true z (T.L.band s) := .leg _ rfl
  refine s.sense.regular_forest (leg := true) w ?_
  cases u with
  | none => exact P2.Forest.mark m
  | some q =>
    have p : LegTwist.Mark true x ((plate s).cut (iarch x (T.r.mark q))) := by
      rw [iarch_eq,archMark_eq]
      change LegTwist.Mark _ _ ((s.tw (.ord b Ax)).cut ((Dial.ord b Ax).cut (unaryCut x _)))
      rw [s.tw_cut_unaryCut,STw.ordPin_apply]
      exact .pin _
    exact ⟨_,(P2.Rooted.mark p).cons_mark m (by simp)⟩

open Plus

lemma tag_arrange (u) :
    (LegTwist.joinMap s.sense.ref fresh old).Arranges
      [T.d.band (s.withBlock Z)] ((T.xpin u).on (s.withBlock X)) (T.L.cutsT s u) := by
  have a : (LegTwist.joinMap s.sense.ref fresh old).Arranges
      [] ((T.xpin u).on (s.withBlock X)) ((T.pin u).on s) := by
    rw [Panel.on_eq,Panel.on_eq]
    exact (Paired.port R T.f b T.vz T.vz).arranges ((T.pair u).cuts.arranges _) s
  intro l
  change _ ∈ T.L.band s :: (T.pin u).on s ↔ _
  rw [List.mem_cons,List.map_cons,List.cons_append,List.mem_cons,a l]
  apply or_congr _ Iff.rfl
  exact eq_iff_iff.mp (congrArg (l = ·) (Subtype.ext (LegTwist.extend_oneLeg
    (fresh (I := Unit)) () _).symm))

lemma joint (u) :
    JointStack (s.withBlock Z).sense fresh old
      ((T.f.spare s.i).map phy) ((T.f.active s.i).map phy)
      (AxBlock.disjoint_map phy (T.f.disjoint s.i))
      [T.d.band (s.withBlock Z)] ((T.xpin u).on (s.withBlock X)) (T.L.cutsT s u) := by
  have l (w) : QSlot.Regular ((s.withBlock Z).sense.X w) [T.d.band (s.withBlock Z)] :=
    (s.withBlock Z).sense.regular_forest (leg := true) _ (P2.Forest.mark (.leg _ rfl))
  have r := ((T.pair u).joint T.f s).right
  exact ⟨l,r,(T.tag_reg s · u), fun a b =>
    (s.withBlock Z).sense.stack_descends _ _ _ _ _ _ _
      (l _) (r _) (T.tag_reg s _ u) (T.tag_arrange s u)⟩

end

def iso (w u) :
    T.tensor.obj (T.d.H T.h) (T.ordinary w u) ≅ T.Tagged (T.both w) u :=
  Pi.isoMk fun s => (T.joint s u).iso ((T.pair u).deg_here Z X s) _ _

lemma quotient (w u) :
    ((T.pair u).iso R T.f T.vz w).hom ≫ T.strip (T.both w) u =
      T.tensor.map (T.d.strip T.h) (𝟙 _) ≫ (T.iso w u).hom := by
  funext s
  have m := (T.pair u).deg_here Z X s
  have g := ((T.pair u).joint T.f s).step m m (T.joint s u) (T.vz s.i) (w s.i)
    (.sub (List.nil_subset _)) (.refl _ _ _)
    (.sub (List.subset_cons_of_subset _ (List.Subset.refl _)))
  rw [QSlot.Step.arrow_id] at g
  simp only [QSlot.Step.arrow,QSlot.Step.hom_eq_res] at g
  exact g

def port (w u) : T.Port w (T.both w) u where
  iso := T.iso w u
  external hx hb _ l :=
    change_layer ((T.d.layer T.h).lse.tensor (tensorSquare T.fork)
      (hx.seatRig (T.xpin u) T.r.width).lIso_refl.lse) l
      ((T.pair u).dry N.catalog T.f T.d.hiDir.slot hx hb) _ (T.quotient w u)

lemma add_pin (s : Sonde R b B) (u) : T.L.cutsT s none ⊆ T.L.cutsT s u :=
  List.cons_subset_cons _ (List.nil_subset _)

lemma read_square (w u)
    (t : Step R X T.r.width (T.xpin none) T.r.width (T.xpin u)) :
    T.tensor.map (𝟙 _) (t.arrow w) ≫ (T.iso w u).hom =
      (T.iso w none).hom ≫ T.read (T.both w) u := by
  funext s
  have m := (T.pair none).deg_here Z X s
  have g := (T.joint s none).step m m (T.joint s u) (T.vz s.i) (w s.i)
    (.refl _ _ _) (t.on (s.withBlock X) _) (.sub (T.add_pin s u))
  rw [QSlot.Step.arrow,QSlot.Step.hom_eq_res,QSlot.Step.arrow_id] at g
  exact g.symm

def marked (w) : T.Marked w (T.both w) :=
  ⟨T.port w,T.read_square w⟩

/-! ## Including operations on x -/

section
open P3
variable {p : Nat.Primes} {S : Sense R p Unit}
variable {E : AxBlock (Refinement.Axis 0) Unit} {C : AxBlock (Refinement.Axis 0) Ax}
variable {ps qs : List (Cut (STw p Unit))} {ls : List (Cut (STw p Ax))}
variable {i j : Unit ↪ Ax} {h : S.B.Sub i C} {k : E.Sub j C}
  {hd : Disjoint S.B.s E.s}
  (d : JointStack S i j h k hd ps qs ls)
  {a b : STw p Unit} {c : STw p Ax}
  (m : LegTwist.joinMap S.ref i j a b = c)

private lemma inc_right (u v : Wrd Unit)
    (l : Cut (STw p Unit)) (j' : Cut (STw p Ax))
    (m' : LegTwist.joinMap S.ref i j a (b-l.val) = c-j'.val) :
    (S.tensor h k hd).day.map (𝟙 _) (QSlot.inc _ l b) ≫ (d.iso m u v).hom =
      (d.iso m' u v).hom ≫ QSlot.inc _ j' c := by
  have q := (d.lift u v).naturality_land m' m le_rfl
    (sub_le_self _ l.property) (sub_le_self _ j'.property)
  rw [show homOfLE (le_refl a) = 𝟙 a from rfl, CategoryTheory.Functor.map_id] at q
  exact q

private lemma quiet_right (u v v' : Wrd Unit)
    (l : Cut (STw p Unit)) (j' : Cut (STw p Ax))
    (m' : LegTwist.joinMap S.ref i j a (b-l.val) = c-j'.val)
    (g : QSlot.seat ((S.withB E).X v) b qs ⟶ QSlot.seat ((S.withB E).X v') b qs)
    (w : QSlot.inc _ l b ≫ g = 0) :
    silenced _ j' c ((d.iso m u v).inv ≫ (S.tensor h k hd).day.map (𝟙 _) g ≫ (d.iso m u v').hom) := by
  unfold silenced
  erw [← cancel_epi (d.iso m' u v).hom,
    ← Category.assoc, ← inc_right d m u v l j' m', Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← BiAdd.map_comp, w]
  simp

private lemma vote_right (u : Wrd Unit) {v w : Wrd Unit} {f : WOp v w}
    (hv : (S.withB E).Vote qs b b f)
    (hl : (S.withB C).Vote ls c c ((f.reaxis j).left (u.reaxis i))) :
    (S.tensor h k hd).day.map (𝟙 _) hv.arrow ≫ (d.iso m u w).hom =
      (d.iso m u v).hom ≫ hl.arrow := by
  have hu : S.Vote ps a a (.id u) := .id le_rfl
  have e := d.vote m m hu hv ((Sense.Vote.id le_rfl).comp hl)
  have l := (Sense.Vote.id le_rfl).arrow_comp hl
  rw [Sense.Vote.arrow_id,QSlot.Step.arrow_id,Category.id_comp] at l
  rw [l]
  rw [hu.arrow_id,QSlot.Step.arrow_id] at e
  exact e.symm
end

abbrev op (i : α) : WOp (T.both T.r.C i) (T.both T.r.E i) :=
  (WOp.cutoff plus x (T.r.c i) (ce (T.r.c i))).left
    ((T.vz i).reaxis Plus.fresh)

lemma fair (s : Sonde R b B) : (T.op s.i).Fair .glob :=
  ((WOp.sharp_cutoff (p := s.p) x (T.r.le_ce s.i)).left _).fair

lemma call (s : Sonde R b B) :
    s.sense.Vote (T.L.cutsT s none) (plate s T.width) (plate s T.width) (T.op s.i) := by
  have f := T.fair s
  exact ⟨f.single.heard (f.avail.ready _) (by simp), by simp⟩

lemma relay_square :
    T.tensor.map (𝟙 _) T.r.ce ≫ (T.iso _ none).hom =
      (T.iso _ none).hom ≫ T.relay T.op T.fair none :=
  funext fun s =>
    vote_right (T.joint s none) ((T.pair none).deg_here Z X s)
      (T.vz s.i) ((Rise.vote R X T.r.le_ce .nil T.r.width).on (s.withBlock X))
      (T.call s)

abbrev testBand (s : Sonde R b B) := Tune.chordI s.p x (T.r.c s.i)

private lemma around {w w' u}
    (g : T.ordinary w u ⟶ T.ordinary w' u)
    (s : Sonde R b B) (l : Cut (STw s.p Unit)) (j : Cut (STw s.p Ax))
    (e' : LegTwist.joinMap s.sense.ref Plus.fresh Plus.old
      (plate (s.withBlock Z) T.h.width) (plate (s.withBlock X) T.r.width - l.val) =
        plate s T.width - j.val)
    (h : QSlot.inc _ l (plate (s.withBlock X) T.r.width) ≫ g (s.withBlock X) = 0) :
    silenced _ j (plate s T.width)
      (((T.iso w u).inv ≫ T.tensor.map (𝟙 _) g ≫ (T.iso w' u).hom) s) :=
  quiet_right (T.joint s u) ((T.pair u).deg_here Z X s)
    (T.vz s.i) (w s.i) (w' s.i) l j e' (g (s.withBlock X)) h

open Plus in
lemma act_quiet {g} (hg : T.r.Compatible g) (s : Sonde R b B) :
    silenced (Γ (T.slot s (T.both T.r.E) none)) (T.testBand s) (T.tray.tone s .dry)
      (T.act (T.port T.r.E none) (T.port T.r.C none) g s) := by
  let l := T.r.q (s.withBlock X)
  let M : TMap₂ (STw s.p Unit) (STw s.p Unit) (STw s.p Ax) :=
     LegTwist.joinMap s.sense.ref fresh (old (I:=Unit))
  let a := plate (s.withBlock Z) T.h.width
  let b := plate (s.withBlock X) T.r.width
  have e : M a b = plate s T.width := (T.pair none).deg_here Z X s
  have e' : M a (b - l.val) = plate s T.width - (T.testBand s).val := by
    rw [sub_eq_add_neg, M.add₂,map_neg,e,← sub_eq_add_neg]
    congr 1
    exact LegTwist.extend_oneLeg (old (I:=Unit)) () _
  exact T.around (w := T.r.E) (w' := T.r.C) (u := none) g s _ _ e' (hg.silt _)

def hook : T.Hook _ _ T.op T.fair T.testBand :=
  ⟨T.port T.r.C none,T.port T.r.E none,T.relay_square,fun hg => T.act_quiet hg⟩

/-! ## Y -/

abbrev H := T.d.token T.h

def y : T.Marked T.r.Y (T.L.word .y true) := T.marked _

lemma slotY (u) : (N.station b X).Slot (T.xpin u).cuts T.r.Y := by
  cases u
  · exact T.r.dirY.slot
  · exact T.r.dirY.pinSlot _

abbrev rigY (u) := T.H.rig.times T.fork ((T.slotY u).seatRig (T.xpin u) T.r.width)

def isoY (u) : T.stack T.r.Y u ≅ T.tray.Tag .y .dry u :=
  (T.y.port u).iso

lemma extY (u) : (T.rigY u).LIso (T.tray.tagRig .y .dry u) (T.isoY u) :=
  (T.y.port u).external _ (T.L.slot .y true u) (T.tray.lse_strip .y .dry u)

def readY {L : P.Pilot b B} (A : Tray L) (g t u) : A.Tag g t none ⟶ A.Tag g t u :=
  fun s => (Γmap (s.sense.res _ (L.more s u))).app _

lemma squareY (u) (t : Step R X T.r.width (T.xpin none) T.r.width (T.xpin u)) :
    T.tensor.map (𝟙 _) (t.arrow T.r.Y) ≫ (T.isoY u).hom =
      (T.isoY none).hom ≫ readY T.tray .y .dry u :=
  T.y.square u t

lemma marker_square (q) :
    T.tensor.map (𝟙 _) (T.r.readY q) ≫ (T.isoY (some q)).hom =
      (T.isoY none).hom ≫ T.tray.read .y .dry q :=
  T.squareY (some q) (ShelfSpot.step R X (ShelfSpot.rd () T.r.width (T.r.mark q)))

/-! ## Comparator -/

def ceHook : T.Hook (T.L.word .c true) (T.L.word .e true)
    (T.L.go .j true)
    (fun s => (T.L.go_sharp s .j true).fair)
    (fun s => T.L.leg s .i) :=
  T.hook

def c : T.stack T.r.C none ≅ T.tray.Tag .c .dry none := T.ceHook.c.iso
def e : T.stack T.r.E none ≅ T.tray.Tag .e .dry none := T.ceHook.e.iso

abbrev stackC := T.H.rig.times T.fork T.r.rigC
abbrev stackE := T.H.rig.times T.fork T.r.rigE

lemma extC : T.stackC.LIso (T.tray.tagRig .c .dry none) T.c :=
  T.ceHook.c.external T.r.dirC.slot (T.L.slot .c true none) (T.tray.lse_strip .c .dry none)

lemma extE : T.stackE.LIso (T.tray.tagRig .e .dry none) T.e :=
  T.ceHook.e.external T.r.dirE.slot (T.L.slot .e true none) (T.tray.lse_strip .e .dry none)

lemma square :
    T.tensor.map (𝟙 _) T.r.ce ≫ T.e.hom = T.c.hom ≫ T.tray.ce :=
  T.ceHook.square

def stacked (g : T.r.wireE ⟶ T.r.wireC) :
    T.tray.Tag .e .dry none ⟶ T.tray.Tag .c .dry none :=
  T.e.inv ≫ T.tensor.map (𝟙 _) g ≫ T.c.hom

lemma acts (g) :
    T.tensor.map (𝟙 _) g ≫ T.c.hom = T.e.hom ≫ T.stacked g :=
  (T.e.hom_inv_id_assoc _).symm

private lemma conj {A : Type*} [Category* A] {x y x' y' : A}
    {e : x ≅ x'} {i : y ≅ y'} {a : x ⟶ y} {c : x' ⟶ y'} {b : y ⟶ x} {d : y' ⟶ x'}
    (h : a ≫ i.hom = e.hom ≫ c) (k : b ≫ e.hom = i.hom ≫ d) {ab : x ⟶ x} (l : ab = a ≫ b) :
    e.inv ≫ ab ≫ e.hom = c ≫ d := by
  simp [l,k,reassoc_of% h]

lemma valid {g} (hg : T.r.Compatible g) :
    (T.tray.tagRig .c .dry none).Lift (T.tray.tagRig .c .dry none) (T.tray.ce ≫ T.stacked g) := by
  have c : T.stackC.Lift T.stackC (T.tensor.map (𝟙 _) (T.r.ce ≫ g)) :=
    (T.d.rig T.h).lift_id.tensor _ hg.valid
  refine (T.extC.inv.comp (c.comp T.extC.hom)).congr ?_
  exact conj T.square (T.acts g) ((T.tensor.left (T.d.H T.h)).map_comp T.r.ce g)

lemma quiet {g} (hg : T.r.Compatible g) (s) :
    silenced (Γ ((T.r.pilot T.jointSeat T.t).tagged s .e none))
      ((T.r.pilot T.jointSeat T.t).leg s .i) (T.tray.tone s .dry) (T.stacked g s) :=
  T.ceHook.quiet hg s

/-! ## Trials -/

def Solved (q : Query R b X) : Prop :=
  (q.tensor T.fork T.H).Approx (T.t.error T.r.c.val)

lemma short : T.Solved T.r.qShort :=
  Query.tensor_section (T.tray.ticket .y .dry (some P.short)) (T.tray.ticket .y .dry none)
    (T.tray.read .y .dry P.short) _ _ (T.extY (some P.short)) (T.extY none)
    (T.marker_square P.short) T.tray.short

lemma mid : T.Solved T.r.qMid :=
  Query.tensor_retraction (T.tray.ticket .y .dry (some P.mid)) (T.tray.ticket .y .dry none)
    (T.tray.read .y .dry P.mid) _ _ (T.extY (some P.mid)) (T.extY none)
    (T.marker_square P.mid) T.tray.mid

lemma comparator (g) (hg : T.r.Compatible g) : T.Solved (T.r.qComparator g) :=
  Query.tensor_exact (T.tray.ticket .e .dry none) (T.tray.ticket .c .dry none)
    (T.stacked g) _ _ T.extE T.extC (T.acts g)
    (T.tray.comparator (T.stacked g) (T.valid hg) (T.quiet hg))

lemma at_coupon :
    T.r.Trials T.f ((deal P).coupon T.zSeat T.t.toWindow) (T.t.error T.r.c.val) :=
  have via (q : Query R b X) := q.via_tensor T.fork (change T.d T.h)
  ⟨(via _).approx T.short, (via _).approx T.mid,
    fun _ hg => (via _).approx (T.comparator _ hg)⟩

end Tile
end Play

public theorem Stage.cameo (P : Stage N) : Nonempty P.Cameo := by
  refine ⟨⟨Play.deal P, ?_⟩⟩
  intro α b B Z D r s joint sd t
  obtain ⟨T⟩ := (inferInstance : Nonempty (Tray (r.pilot sd t)))
  exact Play.Tile.at_coupon ⟨r,s,joint,sd,t,T⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
