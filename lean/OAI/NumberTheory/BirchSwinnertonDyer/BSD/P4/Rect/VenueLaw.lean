module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.RectVenue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.FrameLaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.EyeSupport

/-!
# Finite laws in any venue

On retained faces `Venue` gives us tags; use actual Wide moves, readings,
and flights to compute both sides of each law. Exactness comes with
splittings supported within `S`, so continues to hold. For split epi and
bisection in the Eye we are using the roominess.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Rect

variable {cat : Type*} [Category* cat] [Abelian cat]

section Bisect

variable {x y z : cat} {f : x ⟶ y} {g : x ⟶ z}

private lemma bisect_zero (hx : IsZero x) (hy : IsZero y) (hz : IsZero z) :
    Bisect f g where
  joint _ _ := hx.eq_of_tgt ..
  pair _ _ := ⟨0,hy.eq_of_tgt ..,hz.eq_of_tgt ..⟩

private lemma bisect_of_sections {l : y ⟶ x} {r : z ⟶ x}
    (lf : l ≫ f = 𝟙 _) (lg : l ≫ g = 0) (rf : r ≫ f = 0) (rg : r ≫ g = 𝟙 _)
    (total : f ≫ l + g ≫ r = 𝟙 _) : Bisect f g where
  joint {Z a b} h i := by
    simpa only [Category.comp_id] using show a ≫ 𝟙 _ = b ≫ 𝟙 _ from by
      simp only [← total, Preadditive.comp_add, ← Category.assoc,h,i]
  pair a b := ⟨a ≫ l + b ≫ r, by simp [lf,rf,Preadditive.add_comp],
    by simp [lg,rg,Preadditive.add_comp]⟩

private lemma bisect {R : Type} [Ring R] {S : Subring R}
    {F : Log.RawOver S ⥤ cat} [F.Additive] {X Y Z : Log.Raw R}
    {a : Tag F x X} {b : Tag F y Y} {c : Tag F z Z} {φ : X ⟶ Y} {ψ : X ⟶ Z}
    (tf : a.Travels b f φ) (tg : a.Travels c g ψ)
    (h : BisectOver φ ψ S) : Bisect f g := by
  obtain ⟨l,r,hl,hr,lf,lg,rf,rg,total⟩ := h
  have L := b.runs a hl
  have R' := c.runs a hr
  exact bisect_of_sections ((L.comp tf).eq_id lf) ((L.comp tg).eq_zero lg)
    ((R'.comp tf).eq_zero rf) ((R'.comp tg).eq_id rg)
    (((tf.comp L).add (tg.comp R')).eq_id total)

end Bisect

namespace Venue
open P3.Stars Wide

variable {C : Context} {p : Site} {Y : Primary}
variable {D E : Backdrop C} {A : Set ℝ}
variable {X : Raw p.cfg cat} {y : p.Admits Y} (g : Venue D E A y X)

section Eye
variable {i j k l : Eye p.cfg}

public lemma down (e : i ⟶ j) (hj : ↑j.face ⊆ A) : ↑i.face ⊆ A :=
  fun _ m => hj (Eye.face_mono e m)

include g

public lemma eye_edge (e : i ⟶ j) (hj : ↑j.face ⊆ A) :
    (g.eye (down e hj)).Travels (g.eye hj)
      (X.sight.map e) (D.go Y (D.contactY y e)) :=
  g.move (Frame.Edge.eyeEdge e) _ _

private lemma eye_id (e : i ⟶ i) : X.sight.map e = 𝟙 _ := by
  by_cases h : ↑i.face ⊆ A
  · exact (g.eye_edge e h).eq_id (D.go_id ..)
  · exact (g.outside (.eye i) h).eq_of_src ..

private lemma eye_comp (e : i ⟶ j) (f : j ⟶ k) (w : i ⟶ k) :
    X.sight.map e ≫ X.sight.map f = X.sight.map w := by
  by_cases h : ↑k.face ⊆ A
  · exact ((g.eye_edge e (down f h)).comp (g.eye_edge f h)).eq (g.eye_edge w h) (D.go_go ..)
  · exact (g.outside (.eye k) h).eq_of_tgt ..

private lemma eye_square (e : i ⟶ j) (f : j ⟶ k) (w : i ⟶ l) (v : l ⟶ k) :
    X.sight.map e ≫ X.sight.map f = X.sight.map w ≫ X.sight.map v := by
  by_cases h : ↑k.face ⊆ A
  · exact ((g.eye_edge e (down f h)).comp (g.eye_edge f h)).eq
      ((g.eye_edge w (down v h)).comp (g.eye_edge v h))
      ((D.go_go ..).trans (D.go_go ..).symm)
  · exact (g.outside (.eye k) h).eq_of_tgt ..

end Eye

public lemma act {B P : Plate} (e : B ≤ P) (hp : ↑P.face ⊆ A) :
    (g.cell (B := B) (fun _ m => hp (e.1 m))).Travels (g.cell hp)
      (X.sight.act e) (D.act Y (D.plate_le_plate.mpr e)) :=
  g.eye_edge (Eye.Edge.act e) hp

variable {s t : p.cfg.Plays} {a b : PVec p.cfg} {v : p.cfg.V}
    {c d k l k' l' : ℝ}

public lemma turn {I J} (e : Pass s t I J) (ht : Has A t) :
    (g.step (ht.down e.le) I).Travels (g.step ht J)
      (X.sight.turn e) (D.turn Y (D.toLens.pass e)) :=
  g.eye_edge (Eye.Edge.turn e) ht

public lemma showCell {B} (e : Thick p.cfg.height s B) (hb : ↑B.face ⊆ A) :
    (g.step (s := s) (fun _ m => hb (e.face.le m)) _).Travels (g.cell hb)
      (X.sight.showCell e) (D.showCell Y (D.toLens.thick (e.weaken y.height_le))) :=
  g.eye_edge (Eye.Edge.showCell e) hb

include g

private lemma cell_split (B : Plate) (i) (hi : i ∈ B.face) (c) :
    Bisect (X.sight.act (B.le_left i c)) (X.sight.act (B.le_right i c)) := by
  by_cases hb : ↑B.face ⊆ A
  · have any (L R : Plate) (l : D.plate B ≤ L) (r : D.plate B ≤ R)
        (hl : L = (D.plate B).left i (D.cut i c))
        (hr : R = (D.plate B).right i (D.cut i c)) :
        BisectOver (D.act Y l) (D.act Y r) (C.inBlockQ g.S) := by
      subst L R
      exact D.cell_split_over Y g.inf g.incl (D.plate B) (g.halo hb) i hi _
    exact bisect (g.act (B.le_left i c) hb) (g.act (B.le_right i c) hb)
      (any _ _ _ _ (D.plate_left ..) (D.plate_right ..))
  · exact bisect_zero (g.out_cell hb) (g.out_cell hb) (g.out_cell hb)

private lemma step_split (s : p.cfg.Plays) (I : Slab) (c) :
    Bisect (X.sight.proj s (I.le_left c)) (X.sight.proj s (I.le_right c)) := by
  by_cases hs : Has A s
  · let i := s.val.root
    have any (L R : Slab) (l : Pass (D.star s) (D.star s) (D.slab i I) L)
        (r : Pass (D.star s) (D.star s) (D.slab i I) R)
        (hl : L = (D.slab i I).left (D.cut i c))
        (hr : R = (D.slab i I).right (D.cut i c)) :
        BisectOver (D.turn Y l) (D.turn Y r) (C.inBlockQ g.S) := by
      subst L R
      exact D.step_split_over Y g.inf g.incl (D.star s) (g.halo hs) _ _
    exact bisect (g.turn (.self s (I.le_left c)) hs) (g.turn (.self s (I.le_right c)) hs)
      (any _ _ _ _ (D.slab_left ..) (D.slab_right ..))
  · exact bisect_zero (g.out_step hs) (g.out_step hs) (g.out_step hs)

public lemma sight : SightLaw X.sight where
  act_id _ := g.eye_id _
  act_act _ _ := g.eye_comp ..
  cell_split := g.cell_split
  cell_empty B m := by
    by_cases h : ↑B.face ⊆ A
    · exact (g.cell h).isZero (D.cell_empty Y _ ((D.live_plate _).not.mpr m))
    · exact g.out_cell h
  turn_id _ _ := g.eye_id _
  turn_turn _ _ _ := g.eye_comp ..
  step_split := g.step_split
  step_empty s I m := by
    by_cases h : Has A s
    · exact (g.step h I).isZero (D.step_empty Y (D.star s) (D.slab s.val.root I)
        ((D.cut_le_cut _).mpr m))
    · exact g.out_step h
  step_dead s I m := by
    by_cases h : Has A s
    · exact (g.step h I).isZero (D.step_dead Y (D.star s) _ ((D.mask_star_empty _).mpr m))
    · exact g.out_step h
  skim_turn _ _ _ _ := g.eye_square ..
  showCell_skim _ _ _ := g.eye_comp ..
  epi_showCell {s B} e := by
    by_cases h : ↑B.face ⊆ A
    · obtain ⟨_,t,o⟩ := D.show_splitEpi_over Y g.inf g.incl (D.toLens.thick (e.weaken y.height_le)) (g.halo h)
      exact (g.showCell e h).epi t o
    · exact ⟨fun _ _ _ => (g.out_cell h).eq_of_src ..⟩

section Zero

variable {C' : Type*} [Category* C'] [Preadditive C'] {V : Type} {W : Wide V C'}

omit g in
private lemma deadB [Nonempty V] (h : IsZero W) (v k l) : IsZero ((W.band v).B k l) := by
  have e : 𝟙 (W.band v) = 0 :=
    congrArg (fun f => Hom.localMap f v) (h.eq_of_src (𝟙 _) 0)
  rw [IsZero.iff_id_eq_zero,← Band.Hom.app_id_self,
    Band.Hom.congr_app e,Band.Hom.app_zero]

omit g in
private lemma deadE [Nonempty V] (h : IsZero W) {a} (ha : W.High a) : IsZero (W.E a) := by
  rw [IsZero.iff_id_eq_zero,← Hom.onE_id_self W ha,
    Hom.congr_onE (h.eq_of_src (𝟙 _) 0),Hom.onE_zero]

private lemma dead (hs : Has A s) (m : s.val.mask = ∅) (c) : IsZero (D.w Y s c) :=
  Ribbon.isZero_of_dead (D.play_valid Y (g.here hs) c) (by
    change ¬(D.star s).uniform.mask.Nonempty
    rw [Aster.mask_uniform_nonempty,Set.not_nonempty_iff_eq_empty,Lens.mask_star_empty]
    exact m)

private lemma high_dead (s : p.cfg.Plays) (c a) (m : s.val.mask = ∅) :
    IsZero (X.high s c a) := by
  by_cases hs : Has A s; swap
  · exact g.outE hs
  by_cases ha : (E.rate p).High s c a
  · exact (g.eTag hs ha).isZero (deadE (g.dead hs m c) (g.top hs ha))
  · exact g.high_out ha

private lemma band_dead (s : p.cfg.Plays) (v k l) (m : s.val.mask = ∅) :
    IsZero (X.band s v k l) := by
  by_cases hs : Has A s
  · exact (g.bTag hs 0 v k l).isZero (deadB (g.dead hs m 0) _ _ _)
  · exact g.outB hs

private lemma band_empty (s v) {k l} (h : l ≤ k) : IsZero (X.band s v k l) := by
  by_cases hs : Has A s
  · exact (g.bTag hs 0 v k l).isZero (((D.w Y s 0).band v.val).empty ((D.depth_le_depth _).mpr h))
  · exact g.outB hs

end Zero

variable {u : p.cfg.Plays}

private lemma scroll_id (s v k l) : X.scroll (le_refl s) v k l k l = 𝟙 _ := by
  by_cases hs : Has A s
  · exact (g.tr hs 0 v le_rfl le_rfl).eq_id (BandData.tr_refl ..)
  · exact (g.outB hs).eq_of_src ..

private lemma carry_id (s c a) : X.carry (le_refl s) c a c a = 𝟙 _ := by
  by_cases hs : Has A s; swap
  · exact (g.outE hs).eq_of_src ..
  by_cases ha : (E.rate p).High s c a
  · exact (g.inc hs ha le_rfl).eq_id (Data.inc_refl ..)
  · exact (g.high_out ha).eq_of_src ..

private lemma scroll_scroll {k'' l''}
    (a : (E.rate p).Cost s t v k l k' l') (b : (E.rate p).Cost t u v k' l' k'' l'')
    (c : (E.rate p).Cost s u v k l k'' l'') :
    X.scroll a.le v k l k' l' ≫ X.scroll b.le v k' l' k'' l'' =
      X.scroll c.le v k l k'' l'' := by
  by_cases h : Has A u
  · obtain ⟨d,i⟩ := (eventually_switch s t 0).exists
    obtain ⟨e,j,m⟩ := ((eventually_switch t u d).and (eventually_switch s u 0)).exists
    exact ((g.scroll (h.down b.le) a i).comp (g.scroll h b j)).eq (g.scroll h c m)
      (D.bMap_bMap ..)
  · exact (g.outB h).eq_of_tgt ..

omit g in
private lemma triangle {C : Type*} [Category* C] [Preadditive C] {V : Type} [Nonempty V]
    {X Y Z : Wide V C} {f : X ⟶ Y} {m : Y ⟶ Z} {j : X ⟶ Z} (h : f ≫ m = j)
    {a b c} {ha : X.High a} {hb : Y.High b} {hc : Z.High c}
    {i : f.Allows a b} {k : m.Allows b c} {l : j.Allows a c} :
    f.onE ha hb i ≫ m.onE hb hc k = j.onE ha hc l := by
  rw [Hom.onE_onE,Hom.congr_onE h]

private lemma carry_carry {e f} (i : (E.rate p).Trip s t c a d b)
    (j : (E.rate p).Trip t u d b e f) (k : (E.rate p).Trip s u c a e f) :
    X.carry i.le c a d b ≫ X.carry j.le d b e f = X.carry k.le c a e f := by
  by_cases h : Has A u
  · exact ((g.carry (h.down j.le) i).comp (g.carry h j)).eq (g.carry h k)
      (triangle ((D.shiftLink Y i.le i.cut (g.here (h.down j.le))).comp
        (D.shiftLink Y j.le j.cut (g.here h))))
  · exact (g.outE h).eq_of_tgt ..

private lemma expand_scroll (j : (E.rate p).Trip s t c a d b)
    (q : (E.rate p).Cost s t v k l k' l')
    (ka : k ≤ -a v) (kb : k' ≤ -b v) :
    X.expand s c a v k l ka ≫ X.scroll j.le v k l k' l' =
      X.carry j.le c a d b ≫ X.expand t d b v k' l' kb := by
  by_cases h : Has A t
  · exact ((g.expand (h.down j.le) j.src ka l).comp (g.scroll h q j.cut)).eq
      ((g.carry h j).comp (g.expand h j.dst kb l'))
      ((D.shift Y s t c d).read_app' ..)
  · exact (g.outB h).eq_of_tgt ..

omit g in
private lemma can (j : (E.rate p).Trip s t c a d b) :
    (D.star s).uniform.CanSwitch (D.star t).uniform (D.cut s.val.root c) (D.cut t.val.root d) :=
  (Aster.canSwitch_uniform ..).mpr (D.toLens.canSwitch j.le j.cut)

private lemma see_turn {I J} (j : (E.rate p).Trip s t c a d b) (pass : Pass s t I J) :
    X.see s c a I ≫ X.sight.turn pass =
      X.carry j.le c a d b ≫ X.see t d b J := by
  by_cases h : Has A t
  · exact ((g.see (h.down j.le) j.src I).comp (g.turn pass h)).eq
      ((g.carryQ h j).comp (g.see h j.dst J))
      (D.see_turn Y (D.toLens.pass pass) (can j) _ _ _)
  · exact (g.out_step h).eq_of_tgt ..

private lemma thick_act (j : (E.rate p).Trip s t c a d b)
    {B P : Plate} (bp : B ≤ P) (m : Thick p.cfg.height s B) (n : Thick p.cfg.height t P) :
    X.see s c a _ ≫ X.sight.showCell m ≫ X.sight.act bp =
      X.carry j.le c a d b ≫ X.see t d b _ ≫ X.sight.showCell n := by
  by_cases h : ↑P.face ⊆ A
  · have ht : Has A t := fun _ i => h (n.face.le i)
    have hb : ↑B.face ⊆ A := fun _ i => h (bp.1 i)
    refine ((g.see (ht.down j.le) j.src _).comp (((g.showCell m hb).comp (g.act bp h)).congr
      (D.go_go Y (.showCell (D.toLens.thick (m.weaken y.height_le))) (.act (D.plate_le_plate.mpr bp))))).eq
      ((g.carryQ ht j).comp ((g.see ht j.dst _).comp (g.showCell n h))) ?_
    exact Backdrop.see_switch Y (le_refl D)
      (D.toLens.star_le_star.mpr j.le) (can j) _ _ _ le_rfl _ _
  · exact (g.out_cell h).eq_of_tgt ..

omit g in
public lemma zero_ses {x y z : cat} {f : x ⟶ y} {m : y ⟶ z}
    (hx : IsZero x) (hy : IsZero y) (hz : IsZero z) :
    IsSES f m := by
  have h : Splits f m :=
    ⟨⟨0,0,hx.eq_of_src ..,hx.eq_of_src ..,hz.eq_of_src ..,hy.eq_of_src ..⟩⟩
  exact h.ses.isSES

private lemma see_ses (cd : c ≤ d) (ha : (E.rate p).High s d a) :
    IsSES (X.carry (le_refl s) c a d a) (X.see s d a ⟨c,d⟩) := by
  by_cases h : Has A s
  · obtain ⟨_,o⟩ := D.see_splits_over Y (s := D.star s)
      (g.here h) ((D.cut_le_cut _).mpr cd) (g.top h (ha.lower cd)) (g.top h ha)
    exact (g.carryQ h (ha.cut cd)).ses (g.see h ha ⟨c,d⟩) (o.mono (g.widenQ h))
  · exact zero_ses (g.outE h) (g.outE h) (g.out_step h)

public lemma support (hs : Has A s) (c) :
    ((D.play Y s c).frame C).Over (C.inBlock g.S) :=
  (D.play_valid Y (g.here hs) c).frame_over.mono (g.widen hs)

private lemma band_ses (s v) {k l m} (kl : k ≤ l) (lm : l ≤ m) :
    IsSES (X.scroll (le_refl s) v l m k m) (X.scroll le_rfl v k m k l) := by
  by_cases h : Has A s
  · exact (g.tr h 0 v kl le_rfl).ses (g.tr h 0 v le_rfl lm)
      (((g.support h 0).band v.val).split
        ((D.depth_le_depth _).mpr kl) ((D.depth_le_depth _).mpr lm))
  · exact zero_ses (g.outB h) (g.outB h) (g.outB h)

omit g in
private lemma bump {a b} (uv : Bump (V := p.cfg.V) v a b) (i) :
    Bump v.val (D.pole i a) (D.pole i b) := by
  refine ⟨(D.pole_le_pole _).mpr uv.le, ?_⟩
  intro w h
  by_cases e : w ∈ Common.Splaces ℚ p.S
  · let t : p.cfg.V := ⟨w,e⟩
    change D.pole i a t.val = D.pole i b t.val
    rw [Lens.pole_val,Lens.pole_val]
    exact congrArg (D.depth i) (uv.away (show t ≠ v from fun eq => h (congrArg Subtype.val eq)))
  · rw [D.pole_off _ _ e,D.pole_off _ _ e]

omit g in
private lemma edge (i) (v : p.cfg.V) (a : PVec p.cfg) :
    D.depth i (-a v) = -(D.pole i a v.val) := by
  rw [Lens.pole_val,Lens.depth_neg]
  rfl

section

omit g

variable {R : Type*} [Ring R] {S : Subring R} {V : Type}
    {W : Wide V (Log.Raw R)} {F : W.Frame} (h : F.Over S)
    {v : V} {a b : Pole V} (uv : Bump v a b) {k l : ℝ} (hk : k = -b v) (hl : l = -a v)

include h uv hk hl

private lemma split_read (ha : W.High a) :
    ∃ t : Splitting (W.inc ha uv.le) (W.read v l (ha.mono uv.le) hk.le), t.Over S := by
  subst k l
  exact ⟨_,h.bump ha uv⟩

private lemma detect_read (ha : W.Low a) (hb : W.High b) :
    ∃ r, W.read v l hb hk.le ≫ r = 𝟙 _ ∧ r.over S := by
  subst k l
  exact ⟨_,(F.detect ha hb uv).id,h.detect ha hb uv⟩

end

private lemma expand_ses (ha : (E.rate p).High s c a) (u : Bump v a b) :
    IsSES (X.carry (le_refl s) c a c b) (X.expand s c b v (-b v) (-a v) le_rfl) := by
  by_cases h : Has A s
  · obtain ⟨_,o⟩ := split_read (g.support h c) (bump u s.val.root)
      (edge _ v b) (edge _ v a) (g.top h ha)
    exact (g.inc h ha u.le).ses (g.expand h (ha.mono u.le) le_rfl _) o
  · exact zero_ses (g.outE h) (g.outE h) (g.outB h)

private lemma expand_detect (ha : (E.rate p).Low s c a) (u : Bump v a b) :
    Mono (X.expand s c b v (-b v) (-a v) le_rfl) := by
  by_cases h : Has A s; swap
  · exact ⟨fun _ _ _ => (g.outE h).eq_of_tgt ..⟩
  by_cases hb : (E.rate p).High s c b
  · obtain ⟨_,i,o⟩ := detect_read (g.support h c) (bump u s.val.root)
      (edge _ v b) (edge _ v a) (g.base h ha) (g.top h hb)
    exact (g.expand h hb le_rfl _).mono i o
  · exact ⟨fun _ _ _ => (g.high_out hb).eq_of_tgt ..⟩

/-- Finite laws. -/
public theorem law : FrameLaw X (E.rate p) where
  toSightLaw := g.sight
  high_out := g.high_out
  high_dead := g.high_dead
  band_dead := g.band_dead
  band_empty := g.band_empty
  scroll_id := g.scroll_id
  scroll_scroll := g.scroll_scroll
  band_ses := g.band_ses
  carry_id := g.carry_id
  carry_carry := g.carry_carry
  expand_scroll := g.expand_scroll
  expand_ses := g.expand_ses
  expand_detect := g.expand_detect
  see_ses := g.see_ses
  see_turn := g.see_turn
  thick_act j := g.thick_act j

end Venue
end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
