module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Swatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.PerformanceOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.StrokeCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Dip

/-!
# The arithmetic colors

A `Swatch` (primary and mark list) is realized on every standard placement.
The raw quiver over AQ uses `Rect.Backdrop.perform` on pigments; mark
columns are the rational strokes at displayed cutoff zero. We check the wet
rules, in particular agreement at the quoted scroll fees.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Rect.Backdrop

open Category Wide Canvas P3.Stars

variable {C : Context} (D : Backdrop C) (hd : D.Standard)
    {p : Site} {M : Type} (W : Swatch p M)

abbrev leaf : P3.Raw.Sheet C := ⟨D.box, D.axes, hd.width_pos⟩
abbrev paper : QA C := (payQ C).obj (D.leaf hd).lamp

variable (m : M) {s t : p.cfg.Plays}

lemma loom_valid (hs : Here C s.val.face) : (D.loom s).Valid C :=
  D.ribbon_valid hs

abbrev canvasBand (Y : Primary) (s : p.cfg.Plays) (c : ℝ) (v : p.cfg.V) :=
  ((D.play Y s c).wideQ C).band v.val

abbrev color (s : p.cfg.Plays) (c : ℝ) (v : p.cfg.V) :
    (D.canvasBand (W.mark m).E s c v).Local (D.paper hd) :=
  (W.mark m).stroke (D.leaf hd) (D.loom s) (D.cut s.val.root c) v.val

abbrev white (s : p.cfg.Plays) (c : ℝ) :
    ((D.play .unit s c).wideQ C).Global (D.paper hd) :=
  ((D.leaf hd).white (D.loom s) (D.cut s.val.root c)).toQ

lemma color_depth (hs : Here C s.val.face) (c v) :
    (D.color hd W m s c v).Depth (D.depth s.val.root 0) := by
  rw [Lens.depth_zero]
  exact (W.mark m).stroke_depth _ (D.loom_valid hs) _ _

lemma white_bound (hs : Here C s.val.face) (c) {a : PVec p.cfg} (h : 0 ≤ a) :
    (D.white hd s c).Bound (D.pole s.val.root a) :=
  ((D.leaf hd).white_bound (D.loom_valid hs) _).toQ.mono (by
    rw [← D.toLens.pole_zero p.S s.val.root, Lens.pole_le_pole]; exact h)

lemma throughPush {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] (F : A ⥤ B) [F.Additive]
    {X Y : Band A} {a : X.CanPush F} {b : Y.CanPush F}
    {U : B} {x : (X.push F a).Local U} {y : (Y.push F b).Local U}
    (f : X ⟶ Y) {k l u v} (hk : f.Allows k u) (hl : f.Allows l v)
    (h : x.map (f.push F a b) = y) (hx : x.Depth k) :
    ∃ hy, x.app hx l ≫ F.map (f.app hk hl) = y.app hy v := by
  subst y
  rw [← f.push_app F a b hk hl]
  exact ⟨_, (Band.Local.map_app hx _ _).symm⟩

variable {v : p.cfg.V} {k l k' l' c d : ℝ}

lemma color_shift (hs : Here C s.val.face) (ht : Here C t.val.face)
    (le : s ≤ t) (can : s.val.CanSwitch t.val c d) (v : p.cfg.V) :
    (D.color hd W m s c v).map
      (((D.shift (W.mark m).E s t c d).localMap v.val).push (payQ C) _ _) =
      D.color hd W m t d v :=
  (W.mark m).stroke_same _ (D.loom_valid hs) (D.loom_valid ht) rfl rfl
    ((Aster.uniform_le ..).mpr (D.toLens.star_le_star.mpr le))
    ((Aster.canSwitch_uniform ..).mpr (D.toLens.canSwitch le can)) v.val

lemma color_bMap (hs : Here C s.val.face) (ht : Here C t.val.face)
    (j : (D.rate p).Cost s t v k l k' l') (can : s.val.CanSwitch t.val c d)
    (h : (D.color hd W m s c v).Depth (D.depth s.val.root k)) :
    ∃ h', (D.color hd W m s c v).app h (D.depth s.val.root l) ≫
          (payQ C).map (D.bMap (W.extra m) j ht can) =
        (D.color hd W m t d v).app h' (D.depth t.val.root l') :=
  throughPush (payQ C) ((D.shift (W.mark m).E s t c d).localMap v.val)
    (D.allowBand (W.extra m) j.le ht can j.left)
    (D.allowBand (W.extra m) j.le ht can j.right)
    (D.color_shift hd W m hs ht j.le can v) h

lemma color_bArrow (hs : Here C s.val.face) {v : p.cfg.V} {c k} (l)
    (h : (D.color hd W m s c v).Depth (D.depth s.val.root k)) :
    ∃ h', (D.color hd W m s c v).app h (D.depth s.val.root l) ≫
          (payQ C).map (D.bArrow (W.mark m).π hs c v k l) =
        ((D.white hd s c).view v.val).app h' (D.depth s.val.root l) :=
  throughPush (payQ C) ((D.wArrow (W.mark m).π s c).localMap v.val)
    ((D.wArrow_fits (W.mark m).π hs c _).refl _)
    ((D.wArrow_fits (W.mark m).π hs c _).refl _)
    ((W.mark m).stroke_pi _ (D.loom_valid hs) rfl _ _) h

open scoped Classical

/-- The band column, at displayed depth 0. -/
def wash (s : p.cfg.Plays) (v : p.cfg.V) (l : ℝ) :
    D.paper hd ⟶ (D.perform (W.extra m)).band s v 0 l :=
  if hs : Here C s.val.face then
    (D.color hd W m s 0 v).app (D.color_depth hd W m hs _ _) (D.depth s.val.root l) ≫
      (D.porch (W.extra m) hs 0 v 0 l).hom
  else 0

lemma color_tune (hs : Here C s.val.face) (v : p.cfg.V) (l) (h : c ≤ d) :
    (D.color hd W m s c v).app (D.color_depth hd W m hs _ _) (D.depth s.val.root l) ≫
          D.tune (W.extra m) hs v 0 l h =
      (D.color hd W m s d v).app (D.color_depth hd W m hs _ _) (D.depth s.val.root l) :=
  (D.color_bMap hd W m hs hs (.self le_rfl le_rfl) (Aster.canSwitch_same rfl h) _).choose_spec

@[reassoc] lemma wash_eq (hs : Here C s.val.face) (c) (v : p.cfg.V) (l : ℝ) :
    D.wash hd W m s v l =
      (D.color hd W m s c v).app (D.color_depth hd W m hs _ _) (D.depth s.val.root l) ≫
        (D.porch (W.extra m) hs c v 0 l).hom := by
  rw [wash, dite_eq_left hs]
  have eq (d) : (D.porch (W.extra m) hs d v 0 l).hom =
      D.tuneOut (W.extra m) hs v 0 l d ≫ View.shut _ _ := rfl
  rw [eq, eq, tuneOut_zero, id_comp, ← assoc]
  refine (?_ : _ = _) =≫ _
  rw [← cancel_mono (D.tune (W.extra m) hs v 0 l (le_max_right c 0)),
    assoc, color_tune, tuneOut_tune _ _ _ _ _ _ _ (le_max_left c 0), color_tune]

lemma wash_move (hs : Here C s.val.face) (ht : Here C t.val.face)
    (j : (D.rate p).Cost s t v 0 l k' l') (can : s.val.CanSwitch t.val c d) :
    ∃ h, D.wash hd W m s v l ≫ (D.perform (W.extra m)).scroll j.le v 0 l k' l' =
        (D.color hd W m t d v).app h (D.depth t.val.root l') ≫
          (D.porch (W.extra m) ht d v k' l').hom := by
  obtain ⟨h, hh⟩ := D.color_bMap hd W m hs ht j can (D.color_depth hd W m hs _ _)
  exact ⟨h, by rw [D.wash_eq_assoc hd W m hs c, D.scroll_perform _ j hs ht can, ← assoc, hh]⟩

lemma wash_trunc (hl : l' ≤ l) :
    D.wash hd W m s v l ≫ (D.perform (W.extra m)).scroll le_rfl v 0 l 0 l' =
      D.wash hd W m s v l' := by
  by_cases hs : Here C s.val.face
  · rw [D.wash_eq hd W m hs 0 v l']
    exact (D.wash_move hd W m hs hs (.self le_rfl hl) (Aster.canSwitch_same rfl le_rfl)).choose_spec
  · exact (D.perform_band_zero (W.extra m) hs v 0 l').eq_of_tgt ..

lemma wash_level {s' : p.cfg.Plays} {l''}
    (j : (D.rate p).Cost s t v 0 l k' l')
    (j' : (D.rate p).Cost s' t v 0 l'' k' l') :
    D.wash hd W m s v l ≫ (D.perform (W.extra m)).scroll j.le v 0 l k' l' =
      D.wash hd W m s' v l'' ≫ (D.perform (W.extra m)).scroll j'.le v 0 l'' k' l' := by
  by_cases ht : Here C t.val.face
  · obtain ⟨d, h, g⟩ := ((eventually_switch s t 0).and (eventually_switch s' t 0)).exists
    exact (D.wash_move hd W m (fun _ a => ht (j.le.1 a)) ht j h).choose_spec.trans
      (D.wash_move hd W m (fun _ a => ht (j'.le.1 a)) ht j' g).choose_spec.symm
  · exact (D.perform_band_zero (W.extra m) ht v k' l').eq_of_tgt ..

/-- The high unit column, over nonnegative displayed poles. -/
def shine (s : p.cfg.Plays) (c : ℝ) (a : PVec p.cfg) :
    D.paper hd ⟶ (D.perform W.unit).high s c a :=
  if h : Here C s.val.face ∧ (D.rate p).High s c a ∧ 0 ≤ a then
    (D.white hd s c).app (D.wideHigh W.unit h.2.1) (D.white_bound hd h.1 c h.2.2) ≫
      (D.hatch W.unit h.1 h.2.1).hom
  else 0

variable {a : PVec p.cfg} (hs : Here C s.val.face) (ha : (D.rate p).High s c a) (nn : 0 ≤ a)

@[reassoc] lemma shine_eq :
    D.shine hd W s c a =
      (D.white hd s c).app (D.wideHigh W.unit ha) (D.white_bound hd hs c nn) ≫
        (D.hatch W.unit hs ha).hom := dite_eq_left ⟨hs, ha, nn⟩

lemma shade (ha : (D.rate p).High s c a) (nn : 0 ≤ a) :
    D.wash hd W m s v l ≫
        (D.performMap (W.extra m) W.unit (W.mark m).π).app (.band s v 0 l) ≫
        (D.perform W.unit).scroll le_rfl v 0 l (-a v) l =
      D.shine hd W s c a ≫ (D.perform W.unit).expand s c a v (-a v) l le_rfl := by
  by_cases hs : Here C s.val.face; swap
  · exact (D.perform_band_zero W.unit hs v (-a v) l).eq_of_tgt ..
  rw [← View.Hom.nat_scroll, ← assoc]
  obtain ⟨h, e⟩ := D.wash_move hd W m (v := v) hs hs
    (.self (neg_nonpos.mpr (nn v)) (le_refl l)) (Aster.canSwitch_same rfl (le_refl c))
  obtain ⟨h', e'⟩ := D.color_bArrow hd W m hs l h
  rw [e, assoc, porch_performMap, ← assoc, e', D.shine_eq_assoc hd W hs ha nn,
    expand_perform, ← assoc]
  refine (?_ : _ = _) =≫ _
  exact (Global.app_read' (x := D.white hd s c) (D.wideHigh W.unit ha) (D.white_bound hd hs c nn)
    v.val (D.under le_rfl _) (D.depth s.val.root l)).symm

lemma paper_over : (D.paper hd).over (C.inBlockQ D.live) :=
  fun i j => (D.leaf hd).valid_lampDress.over i j

lemma wash_over (s v l) : (D.wash hd W m s v l).over (D.apronQ s.val.face) := by
  unfold wash
  split
  next hs =>
    exact ((W.mark m).stroke_app_over (D.leaf hd) (D.loom_valid hs) rfl _ _ _ _).comp
      (D.porch_over (W.extra m) hs 0 v 0 l)
  next => exact .zero

lemma white_app_integral (hh : (D.rate p).High s c a)
    (b : ((D.leaf hd).white (D.loom s) (D.cut s.val.root c)).Bound (D.pole s.val.root a)) :
    (D.white hd s c).app (D.wideHigh W.unit hh) b.toQ =
      (payQ C).map (((D.leaf hd).white ..).app (D.wideHigh W.unit hh) b) :=
  Global.push_app ..

lemma shine_over (s c a) : (D.shine hd W s c a).over (D.apronQ s.val.face) := by
  unfold shine
  split
  next h =>
    have b := ((D.leaf hd).white_bound (D.loom_valid h.1) (D.cut s.val.root c)).mono
      (show 0 ≤ D.pole s.val.root a by
        rw [← D.toLens.pole_zero p.S s.val.root, Lens.pole_le_pole]; exact h.2.2)
    rw [white_app_integral _ _ W h.2.1 b]
    exact .comp
      (fun i j => ((D.leaf hd).white_over (D.loom_valid h.1) rfl _).app _ _ i j)
      (D.hatch_over W.unit h.1 h.2.1)
  next => exact .zero

@[instance_reducible]
def tin : Tin p.cfg M (QA C) where
  base := D.paper hd
  hue x := D.perform (W.admits x)
  includeMark m := D.performMap W.main (W.extra m) (W.mark m).ι
  project m := D.performMap (W.extra m) W.unit (W.mark m).π
  up x := D.shine hd W (p.cfg.single x)
  stroke m x := D.wash hd W m (p.cfg.single x)

@[instance_reducible]
def ink := (D.tin hd W).ink

lemma wet : Wet (D.ink hd W) (D.rate p) where
  in_sq m _ _ f := ((D.tin hd W).includeMark m).naturality f
  out_sq m _ _ f := ((D.tin hd W).project m).naturality f
  unit_eye i := D.perform_unit_eye W.unit i
  trunc _ _ _ _ _ h := D.wash_trunc _ _ _ h
  shade _ _ _ _ ha nn _ _ := D.shade _ _ _ ha nn
  level _ _ _ _ _ _ _ _ _ _ _ j j' := D.wash_level _ _ _ j j'

lemma ink_skirt (i) : ((D.ink hd W).obj i).over (D.skirtQ i.face) := by
  cases i with
  | base =>
      apply larger_obj D.apronQ_skirt
      change (D.paper hd).over (C.inBlockQ (D.foot ∅))
      rw [foot_empty]
      exact D.paper_over _
  | hue x i => exact D.perform_obj_over (W.admits x) i

lemma ink_map_skirt {i j} (f : i ⟶ j) :
    ((D.ink hd W).map f).over (D.skirtQ j.face) := by
  cases f with
  | pigment x g => exact D.perform_hom_over (W.admits x) g
  | inMark | outMark => exact D.performMap_over _ _ _ _
  | up => exact larger_hom D.apronQ_skirt <| D.shine_over hd W _ _ _
  | stroke => exact larger_hom D.apronQ_skirt <| D.wash_over hd W _ _ _ _

lemma ink_over {u S : Set ℝ} (live : D.live ⊆ S) (axes : u ⊆ S) :
    (D.ink hd W).OverOn (onAxes u) (C.inBlockQ (C.halo S)) where
  obj hi i j := C.inBlockQ_mono (C.halo_mono (Set.union_subset (hi.trans axes) live))
    (D.ink_skirt hd W _ i j)
  map f _ hj i j := C.inBlockQ_mono (C.halo_mono (Set.union_subset (hj.trans axes) live))
    (D.ink_map_skirt hd W f i j)

end BSD.P4.Rect.Backdrop

end OAI.NumberTheory.BirchSwinnertonDyer
