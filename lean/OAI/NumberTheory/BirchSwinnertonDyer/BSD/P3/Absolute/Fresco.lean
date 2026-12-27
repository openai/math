module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Camera.Drop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Atelier.Tiny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Camera.Mount
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Atelier.Key.Peak

/-!
# Lifting the raw face diagram to tile products

`Fresco` gives charts for a star system, as well as coefficient
spin. Suppose that at some palette we have local frames (`Batch`):
a choice of coefficient basis change at each colour transforming
as dictated by the spin, such that on a fitted sector the transition
to that star is by the relative frame change between roots.

We show the palette-level absolute cover exists (in the form
`Camera.Mount`). We obtain it by explicit sandwich, using the
tiny tests. The maps are canonical including under palette refinement
preserving the frames.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}

open Mobile


variable {J : Finset ℝ} {s t : Faces J} {i j : ℝ}
variable {W V : Coloring} {a b : ℝ → Tile p W}

variable {C : Type u} [Category.{v} C]
variable [Abelian C]

variable {Z : C} {U : Atelier J p}
variable {A : U.Key s} {B : U.Key t}
variable (N : Camera J I p Z)

open Atelier

variable {S : U.Wheel ⥤ C} {F : Stars.FaceLimit (S ⋙ Pro.const)}


abbrev floorFaces (F : Stars.FaceLimit (S ⋙ Pro.const)) : Diagram J (Pro C) :=
  faceIncl J ⋙ F.diagram

abbrev tread (F : Stars.FaceLimit (S ⋙ Pro.const)) (A : U.Key s) :
    (floorFaces F).obj s ⟶ Pro.const.obj (S.obj A.wheel) :=
  Atelier.read F A

structure Fresco (F : Stars.FaceLimit (S ⋙ Pro.const)) where
  subd : Stars.Subdivision (S ⋙ Pro.const)
  cell {s : Faces J} (A : U.Key s) : N.Chart A (S.obj A.wheel)
  spin : WeilGroup p →* N.Op

namespace Fresco
variable {N} (D : Fresco N F)

abbrev proj (A : U.Key s) (α : Tag p W s) := (D.cell A).proj α

def look (A : U.Key s) (α : Tag p W s) :
    (floorFaces F).obj s ⟶ Pro.const.obj (N.shard A α) :=
  tread F A ≫ Pro.const.map (D.proj A α)

omit [Abelian C] in
@[reassoc] lemma move_read (h : A.wheel ≤ B.wheel) (e : s ≤ t) :
    tread F A ≫ Pro.const.map (move S h) =
      (floorFaces F).map (homOfLE e) ≫ tread F B :=
  read_move F h e

@[reassoc] lemma look_same {R : U.Key s} (h : R.wheel ≤ A.wheel) (α : Tag p W s) :
    tread F R ≫ Pro.const.map (move S h ≫ D.proj A α) = D.look A α := by
  rw [Functor.map_comp]
  exact read_same_assoc F h _

include D in
lemma occupied {α : Tag p W s} (k : ¬IsZero (Pro.const.obj (N.shard A α))) :
    A.star.mask.Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro e
  have := (D.cell A).epi_proj α
  exact k (IsZero.of_epi (Pro.const.map ((D.cell A).proj α)) (D.subd.empty A.wheel e))

structure Batch (W : Coloring) where
  allows : U.Allows W
  tick : W.Color → N.Opˣ
  action (c w) : (tick (c * W.dye (WeilGroup.deck w))).val = (tick c).val * D.spin w
  travel {s t : Faces J} {A : U.Key s} {B : U.Key t} (h : A.wheel ≤ B.wheel)
    {b : ℝ → Tile p W} {β : Tag p W t} (hb : B.Fit b) (hc : β.Covers b) :
    (D.cell A).Travels (D.cell B) h.1 β (move S h)
      ((tick (b (prong t)).color / tick (b (prong s)).color).val)

namespace Batch
variable {D} (H : D.Batch W)

abbrev ink (s : Faces J) (a : ℝ → Tile p W) := H.tick (a (prong s)).color

variable {α β : Tag p W s}

abbrev drop (h : A.Fit a) (ha : α.Covers a) :=
  N.drop (H.ink s a) h ha

include H

lemma still {R : U.Key s} (e : R.wheel ≤ A.wheel) (h : A.Fit a) (ha : α.Covers a) :
    (D.cell R).Travels (D.cell A) le_rfl α (move S e) 1 := by
  simpa using H.travel e h ha

@[reassoc] lemma mark_move {R : U.Key s} (e : R.wheel ≤ A.wheel)
    (h : A.Fit a) (ha : α.Covers a) :
    Pro.const.map ((D.cell R).mark (H.ink s a)) ≫ Pro.const.map (move S e ≫ D.proj A α) =
      N.input s a ≫ H.drop h ha := by
  rw [← Pro.const.map_comp, (H.still e h ha).still, (D.cell A).mark_drop]

lemma exists_at (s : Faces J) (a : ℝ → Tile p W) :
    ∃ l : (floorFaces F).obj s ⟶ N.lift s a,
      ∀ (A : U.Key s) (h : A.Fit a) (α : Tag p W s) (ha : α.Covers a),
        l ≫ H.drop h ha = D.look A α := by
  refine N.lift_drop (H.ink s a) _ H.allows ?_
  intro A B α β hA hB ha hb _ v w eq
  obtain ⟨R,_,(e : R.wheel ≤ A.wheel),(k : R.wheel ≤ B.wheel)⟩ := hA.pair hB
  have := (D.cell R).epi_mark (H.ink s a)
  have u : Pro.const.map (move S e ≫ D.proj A α) ≫ v =
      Pro.const.map (move S k ≫ D.proj B β) ≫ w := by
    rw [← cancel_epi (Pro.const.map ((D.cell R).mark (H.ink s a))),
      H.mark_move_assoc e hA ha,H.mark_move_assoc k hB hb,eq]
  rw [← D.look_same e,← D.look_same k, Category.assoc,Category.assoc,u]

/-- Coordinate of the canonical inclusion of faces. -/
def lift (s : Faces J) (a : ℝ → Tile p W) :
    (floorFaces F).obj s ⟶ N.lift s a :=
  (H.exists_at s a).choose

@[reassoc] lemma lift_drop (h : A.Fit a) (ha : α.Covers a) :
    H.lift s a ≫ H.drop h ha = D.look A α :=
  (H.exists_at s a).choose_spec ..

section
variable (K : D.Batch V) (f : V.Push W)
    (co : ∀ c, H.tick (f.send c) = K.tick c)
    (w : WeilGroup p)
    {b : ℝ → Tile p V} {β : Tag p V t}

include co

lemma square (h : A.wheel ≤ B.wheel) (sa : Same s a (shift (project f b) w))
    (hA : A.Fit a) (hB : B.Fit b) (ha : α.Covers a) (hb : β.Covers b) :
    ∃ u, D.proj A α ≫ u = move S h ≫ D.proj B β ∧
      H.drop hA ha ≫ Pro.const.map u =
        N.fly (D.spin w) ⟨h.1,f,w,sa⟩ ≫ K.drop hB hb := by
  have e : (H.ink s a).val = (K.ink s b).val * D.spin w := by
    unfold ink
    rw [sa _ (prong_mem _),shift,project,Tile.shift_color,Tile.push_color,H.action,co]
  refine (K.travel h hB hb).square _ hA hB ha hb ?_
  rw [e,← mul_assoc,← Units.val_mul]
  unfold ink; rw [div_mul_cancel]

lemma lift_raid (e : s ≤ t) (sa : Same s a (shift (project f b) w)) :
    H.lift s a ≫ N.fly (D.spin w) (show Raid s a t b from ⟨e,f,w,sa⟩) =
      (floorFaces F).map (homOfLE e) ≫ K.lift t b := by
  have hc := Tag.covers t b
  refine N.ext_drop K.allows hc (K.ink t b) ?_
  intro B hB
  obtain ⟨A,_,hA,h⟩ := hB.sender H.allows e f w sa
  obtain ⟨u,l,r⟩ := H.square K f co w (show A.wheel ≤ B.wheel from h)
    sa hA hB.fit (Tag.covers s a) hc
  rw [Category.assoc, ← r, H.lift_drop_assoc, Category.assoc, K.lift_drop,
    look,look, Category.assoc, ← Pro.const.map_comp,l,
    Pro.const.map_comp,move_read_assoc _ e]
  rfl

lemma lift_refine (e : s ≤ t) (sa : Same s a (project f b)) :
    H.lift s a ≫ N.fly 1 (show Raid s a t b from ⟨e,f,1,by simpa⟩) =
      (floorFaces F).map (homOfLE e) ≫ K.lift t b := by
  rw [← map_one D.spin]
  exact H.lift_raid K f co 1 e (by simpa)

end

lemma lift_act (e : s ≤ t) (sa : Same s a b) :
    H.lift s a ≫ (N.board W).act e sa =
      (floorFaces F).map (homOfLE e) ≫ H.lift t b := by
  rw [N.act_eq]
  exact H.lift_refine H (.id W) (fun _ => rfl) e sa

omit H [Abelian C] in
private lemma map_self (s : Faces J) :
    (floorFaces F).map (homOfLE (le_refl s)) = 𝟙 _ :=
  (floorFaces F).map_id s

def layer (s : Faces J) : (floorFaces F).obj s ⟶ (N.whole W).obj s :=
  (N.board W).draw (H.lift s) (fun _ _ sa => by
    rw [H.lift_act,map_self,Category.id_comp])

lemma layer_tile (s) (a) : H.layer s ≫ (N.board W).atTile s a = H.lift s a :=
  (N.board W).draw_atTile ..

def inc : floorFaces F ⟶ N.whole W where
  app := H.layer
  naturality s t f := (N.board W).whole_ext (fun _ => by
    rw [Category.assoc,Category.assoc,H.layer_tile, Wallpaper.map_atTile _ f,
      ← Category.assoc,H.layer_tile,H.lift_act]
    rfl)

lemma inc_tile (s) (a) : H.inc.app s ≫ (N.board W).atTile s a = H.lift s a :=
  H.layer_tile ..

lemma inc_refine (K : D.Batch V) (f : V.Push W) (co : ∀ c, H.tick (f.send c) = K.tick c) :
    H.inc ≫ N.refineMap f = K.inc := NatTrans.ext (funext fun s =>
  (N.board V).whole_ext fun _ => by
    rw [NatTrans.comp_app,Category.assoc,N.refine_tile,← Category.assoc,
      H.inc_tile,K.inc_tile,H.lift_refine K f co le_rfl Same.refl,
      map_self,Category.id_comp])

lemma invariant (w) : H.inc ≫ N.turn D.spin W w = H.inc :=
  NatTrans.ext (funext fun s =>
    (N.board W).whole_ext fun a => by
      rw [NatTrans.comp_app,Category.assoc,N.turn_tile,← Category.assoc,
        H.inc_tile,H.inc_tile,
        H.lift_raid H (.id W) (fun _ => rfl) w le_rfl (.refl (a := shift a w)),map_self,Category.id_comp])

lemma trivial {w} (k : w ∈ W.kernel p) : D.spin w = 1 := by
  have e := H.action 1 w
  rw [one_mul,(W.mem_kernel.mp k).2] at e
  exact (Units.mul_right_inj (H.tick 1)).mp (by rw [mul_one,← e])

lemma mono (s : Faces J) : Mono (H.inc.app s) := by
  constructor
  intro X f g e
  have h (A : U.Key s) (hA : A.Tiny W) : f ≫ tread F A = g ≫ tread F A := by
    refine (D.cell A).ext (W := W) (fun α => ?_)
    by_cases k : IsZero (Pro.const.obj (N.shard A α))
    · exact k.eq_of_tgt ..
    obtain ⟨a,ha,h⟩ := N.shard_fit hA (mt Pro.const.map_isZero k)
    rw [Category.assoc,Category.assoc]
    change f ≫ D.look A α = g ≫ D.look A α
    rw [← H.lift_drop h.fit ha,← H.inc_tile,
      Category.assoc, ← Category.assoc f, ← Category.assoc g,e]
  exact (reads_tiny F D.subd H.allows s).hom_ext (f := f) (g := g) h

section

variable {X : Pro C} (f : X ⟶ (N.whole W).obj s)
    (hf : ∀ w, f ≫ (N.turn D.spin W w).app s = f)

include hf

lemma same_sector (ha : α.Covers a) (hb : α.Covers b)
    (h : A.Fit a) (g : A.Fit b) (k : A.star.mask.Nonempty) :
    f ≫ (N.board W).atTile s a ≫ H.drop h ha =
      f ≫ (N.board W).atTile s b ≫ H.drop g hb := by
  obtain ⟨w,sa : Same s a (shift b w)⟩ := g.orbit h k hb ha
  obtain ⟨u,l,r⟩ := H.square H (.id W) (fun _ => rfl) w (le_refl A.wheel) sa h g ha hb
  have := (D.cell A).epi_proj α
  have eu : u = 𝟙 _ := (cancel_epi ((D.cell A).proj α)).mp (by
    rw [l,show move S (le_refl A.wheel) = 𝟙 _ from S.map_id _,Category.id_comp,Category.comp_id])
  rw [eu,Pro.const.map_id,Category.comp_id] at r
  have e : f ≫ (N.board W).atTile s b =
      f ≫ (N.board W).atTile s a ≫ N.fly (D.spin w)
        (show Raid s a s b from ⟨le_rfl,.id W,w,sa⟩) := by
    conv_lhs => rw [← hf w,Category.assoc,N.turn_tile,
      ← (N.board W).same_atTile_assoc sa,N.act_eq,N.fly_two,mul_one]
  rw [r,← Category.assoc f ((N.board W).atTile s b),e,Category.assoc,Category.assoc]

lemma slot_lift (hA : A.Tiny W) :
    ∃ g : X ⟶ Pro.const.obj (S.obj A.wheel),
      ∀ (a) (h : A.Fit a) (α : Tag p W s) (ha : α.Covers a),
        g ≫ Pro.const.map (D.proj A α) = f ≫ (N.board W).atTile s a ≫ H.drop h ha := by
  have ex (α : Tag p W s) :
      ∃ v, ∀ a (h : A.Fit a) (ha : α.Covers a),
        v = f ≫ (N.board W).atTile s a ≫ H.drop h ha := by
    by_cases k : IsZero (Pro.const.obj (N.shard A α))
    · exact ⟨0, fun _ _ _ => k.eq_of_tgt ..⟩
    obtain ⟨a,ha,h⟩ := N.shard_fit hA (mt Pro.const.map_isZero k)
    exact ⟨_,fun _ g hb => H.same_sector f hf ha hb h.fit g (D.occupied k)⟩
  choose v e using ex
  obtain ⟨g,r⟩ := (D.cell A).put_lift v
  exact ⟨g,fun a h α ha => (r α).trans (e α a h ha)⟩

lemma factor :
    ∃ l : X ⟶ (floorFaces F).obj s, l ≫ H.inc.app s = f := by
  choose g e using fun (A : U.Key s) => H.slot_lift f hf (A := A)
  have compat (A B : U.Key s) hA hB (h : A.wheel ≤ B.wheel) :
      g A hA ≫ Pro.const.map (move S h) = g B hB := by
    refine (D.cell B).ext (W := W) fun α => ?_
    by_cases k : IsZero (Pro.const.obj (N.shard B α))
    · exact k.eq_of_tgt ..
    obtain ⟨a,ha,b⟩ := N.shard_fit hB (mt Pro.const.map_isZero k)
    have fit := hA.transfer b h (D.occupied k)
    obtain ⟨u,l,r⟩ := H.square H (.id W) (fun _ => rfl) 1 h
      (by simpa using Same.refl (s := s) (a := a)) fit b.fit ha ha
    rw [map_one, N.fly_id, Category.id_comp] at r
    rw [Category.assoc, ← Pro.const.map_comp, ← l, Pro.const.map_comp,
      ← Category.assoc,e A hA a fit α ha,e B hB a b.fit α ha,
      Category.assoc,Category.assoc,r]
  obtain ⟨l,k⟩ := (reads_tiny F D.subd H.allows s).lift g compat
  change X ⟶ (floorFaces F).obj s at l
  refine ⟨l,(N.board W).whole_ext fun a => ?_⟩
  rw [Category.assoc,H.inc_tile]
  have hc := Tag.covers s a
  refine N.ext_drop H.allows hc (H.ink s a) ?_
  intro A hA
  have kl : l ≫ tread F A = g A hA.tiny := k A hA.tiny
  rw [Category.assoc, Category.assoc,H.lift_drop hA.fit hc,look,
    ← Category.assoc,kl]
  exact e A hA.tiny _ hA.fit _ hc

end

def mount : N.Mount D.spin W (floorFaces F) where
  trivial := H.trivial
  inc := H.inc
  invariant := H.invariant
  mono := H.mono
  factor := H.factor

/-- Coordinate evaluation criterion.

At a tile lift `a`, `y` is typically a generator feeding an ambient
cochain to evaluation in a given simplicial degree; `z` is the same
cochain applied at the colours of the facet. It suffices to evaluate
in the sector units of raw stars fitted there. -/
lemma eval_criterion {X : Pro C}
    (y : X ⟶ (floorFaces F).obj s) (z : X ⟶ Pro.const.obj Z)
    (k : ∀ (A : U.Key s), A.Fit a →
      y ≫ tread F A ≫ Pro.const.map (D.proj A (tag s a)) =
        z ≫ Pro.const.map (N.entry (N.full s) ≫
          (D.cell A).mark (H.ink s a) ≫ D.proj A (tag s a))) :
    y ≫ H.mount.inc.app s ≫ (N.board W).atTile s a =
      z ≫ (N.board W).leg s a := by
  change y ≫ H.inc.app s ≫ _ = _
  rw [H.inc_tile]
  have ha := Tag.covers s a
  refine N.ext_drop H.allows ha (H.ink s a) ?_
  intro A hA
  rw [Category.assoc, H.lift_drop hA.fit ha, look, k A hA.fit, Pro.const.map_comp,
    (D.cell A).mark_drop _ hA.fit ha,← Category.assoc (Pro.const.map _), N.entry_input,Category.assoc z]

end Batch
end Fresco
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
