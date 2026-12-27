module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Arc

/-!
Comparing normalized slot choices.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]

/-- Equality of arrows (with endpoints). -/
inductive Same : {X Y X' Y' : C} → (X ⟶ Y) → (X' ⟶ Y') → Prop where
| refl {X Y : C} {f : X ⟶ Y} : Same f f

namespace Same
variable {X Y Z X' Y' Z' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} {D : Type*} [Category* D]

attribute [refl] Same.refl

@[symm] theorem symm (h : Same f g) : Same g f := by cases h; rfl

theorem trans {k : Z ⟶ Z'} (h : Same f g) (w : Same g k) : Same f k := by cases h; exact w

theorem of_eq {j : X ⟶ Y} (h : f = j) : Same f j := by cases h; rfl
theorem eq {j : X ⟶ Y} (h : Same f j) : f = j := by cases h; rfl

instance : Trans (@Same C _ X Y X' Y') (@Same C _ X' Y' Z Z')
    (@Same C _ X Y Z Z') := ⟨trans⟩

theorem src (h : Same f g) : X = X' := by cases h; rfl
theorem tgt (h : Same f g) : Y = Y' := by cases h; rfl

@[reassoc] theorem square (h : Same f g) : f ≫ eqToHom h.tgt = eqToHom h.src ≫ g := by
  cases h; simp

theorem conj (h : Same f g) : f = eqToHom h.src ≫ g ≫ eqToHom h.tgt.symm := by cases h; simp

theorem cast (s : X = X') (t : Y = Y') : Same (eqToHom s ≫ g ≫ eqToHom t.symm) g := by
  subst s; subst t; simp; rfl

theorem mk (s : X = X') (t : Y = Y') (h : f ≫ eqToHom t = eqToHom s ≫ g) : Same f g := by
  subst s; subst t
  exact of_eq (by simpa using h)

theorem heq (h : Same f g) : HEq f g := by cases h; rfl
theorem of_heq (s : X = X') (t : Y = Y') (h : HEq f g) : Same f g := by
  subst s; subst t; cases h; rfl

theorem id (s : X = X') : Same (𝟙 X) (𝟙 X') := by subst s; rfl

theorem cast_id (s : X = X') : Same (eqToHom s) (𝟙 X) := by subst s; rfl

theorem comp {i : Y ⟶ Z} {j : Y' ⟶ Z'}
    (h : Same f g) (w : Same i j) : Same (f ≫ i) (g ≫ j) := by cases h; cases w; rfl

theorem map (F : C ⥤ D) (h : Same f g) : Same (F.map f) (F.map g) := by cases h; rfl

theorem op (h : Same f g) : Same f.op g.op := by cases h; rfl

theorem iso (h : Same f g) (hf : IsIso f) : IsIso g := by cases h; exact hf

theorem inv [IsIso f] [IsIso g] (h : Same f g) : Same (inv f) (inv g) := by cases h; rfl

theorem cancel_epi [Epi f] {i : Y ⟶ Z} {j : Y' ⟶ Z'}
    (h : Same f g) (w : Same (f ≫ i) (g ≫ j)) : Same i j := by
  have := w.tgt; subst Z'
  cases h
  exact of_eq ((CategoryTheory.cancel_epi _).mp w.eq)

theorem cancel_mono [Mono f] {i : Z ⟶ X} {j : Z' ⟶ X'}
    (h : Same f g) (w : Same (i ≫ f) (j ≫ g)) : Same i j := by
  have := w.src; subst Z'
  cases h
  exact of_eq ((CategoryTheory.cancel_mono _).mp w.eq)

variable {A : Type*} [Preorder A] {F G : A ⥤ C}

theorem go (F : A ⥤ C) {i j i' j'} (s : i = i') (t : j = j') (h : i ≤ j) (h' : i' ≤ j') :
    Same (F.go h) (F.go h') := by subst s; subst t; rfl

theorem app (α : F ⟶ G) {i j} (e : i = j) : Same (α.app i) (α.app j) := by subst e; rfl

theorem functor_eq (h : ∀ {i j} (a : i ≤ j), Same (F.go a) (G.go a)) : F = G :=
  Functor.eq_of_go (fun i => (h (le_refl i)).src) (fun a => (h a).square)

end Same


variable [Preadditive C]
variable {P W : Type*}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
  {o : W}
  {a b : P}
  {V F : Arc P ⥤ C} {z : Zoom P o}

namespace Calibrated

omit [Preadditive C] in
theorem shift_same [Preadditive C]
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {o : W} {a b : P} {V : Arc P ⥤ C} {z : Zoom P o}
    (hV : Calibrated z V) (h : a ≤ b) :
    Same (V.go (z.atSlot h).fromSlot.shift) (V.go (z.atSlot h).arrow) := by
  obtain ⟨e,k⟩ := hV.slot_eq h
  exact Same.mk e rfl (by simpa)

omit [Preadditive C] in
theorem obs_same [Preadditive C]
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {o : W} {V : Arc P ⥤ C} {z : Zoom P o}
    (hV : Calibrated z V) (a : P) :
    Same (V.go (connLE (z.le_top a))) (𝟙 (V.obj (slot a _ (z.le_top a)))) := by
  obtain ⟨e,k⟩ := hV.obs_eq a
  rw [k]
  exact .cast_id e

/-- In normalized systems the component at any arc coincides with
the component at the representing section arc. -/
theorem natural (hV : Calibrated z V) (hF : Calibrated z F) (eF : Arced o F)
    (α : V ⟶ F) (x : Arc P) :
    Same (α.app x) (α.app (sec (z.rep x))) := by
  have hs {a b : P} (h : a ≤ b) :
      Same (α.app (slot a b h)) (α.app (sec (z.atSlot h).s)) := by
    have := eF.excision (z.atSlot h).fromSlot
    apply (hF.shift_same h).cancel_mono
    rw [← α.go_naturality, ← α.go_naturality]
    exact (hV.shift_same h).comp .refl
  cases x with
  | sec => rfl
  | slot _ _ h => exact hs h
  | obs a =>
    refine Same.trans ?_ (hs (z.le_top a))
    have := (hV.obs_same a).symm.iso (by infer_instance)
    apply (hV.obs_same a).cancel_epi
    rw [α.go_naturality, Category.id_comp]
    simpa using Same.comp (.refl (f := α.app _)) (hF.obs_same a)

end Calibrated

/-! ### Pulling back along a change of poles. -/

namespace Arc
section
variable {P Q : Type*} [Preorder P] [Preorder Q]
/-- Map arcs by an order map. -/
def functor (f : P →o Q) : Arc P ⥤ Arc Q := (monotone_map f).functor

theorem slot_eq {a b c d : P} {h : a ≤ b} {g : c ≤ d} (l : a = c) (r : b = d) :
    slot a b h = slot c d g := by subst l; subst r; rfl
end
end Arc

variable {Q W' : Type*} [AddCommGroup Q] [Lattice Q] [IsOrderedAddMonoid Q]
  [AddCommGroup W'] [Lattice W'] [IsOrderedAddMonoid W'] [Mass Q W']
  {o' : W'} {z' : Zoom Q o'}

/-- Preserve lattice squares, act on widths by a lattice-ordered group morphism. -/
structure Align (o : W) (o' : W') (f : P →o Q) (s : W →+o W') : Prop where
  tile {a b c d : P} : Tile a b c d → Tile (f a) (f b) (f c) (f d)
  width (a : P) : mass (f a) + o' = s (mass a + o)
  pos (x : W) : s x⁺ = (s x)⁺

structure Zoom.Follows (z : Zoom P o) (z' : Zoom Q o') (f : P →o Q) : Prop where
  s {a b : P} (h : a ≤ b) : f (z.atSlot h).s = (z'.atSlot (f.monotone h)).s
  c {a b : P} (h : a ≤ b) : f (z.atSlot h).c = (z'.atSlot (f.monotone h)).c
  d {a b : P} (h : a ≤ b) : f (z.atSlot h).d = (z'.atSlot (f.monotone h)).d
  top (a : P) : f (z.top a) = z'.top (f a)

variable {f : P →o Q} {s : W →+o W'} {G : Arc Q ⥤ C}

theorem Align.size (h : Align o o' f s) (a b : P) :
    mass (f b - f a) = s (mass (b - a)) := by
  rw [gain o',h.width,h.width,gain o,map_sub]

theorem Arced.pull (hG : Arced o' G) (g : Align o o' f s) :
    Arced o (Arc.functor f ⋙ G) where
  null _ _ := hG.null _ _
  slot_zero h w := hG.slot_zero (f.monotone h) (by rw [g.size,w,map_zero])
  excision t := hG.excision (g.tile t)
  crit_eval h w := hG.crit_eval (f.monotone h) (by rw [g.size,w,g.pos,g.width])
  crit_conn h w := hG.crit_conn (f.monotone h) (by
    rw [g.size,w,g.width,← posPart_neg,g.pos,map_neg,posPart_neg])
  ses_slot h k := hG.ses_slot (f.monotone h) (f.monotone k)

omit [Preadditive C] in
theorem Calibrated.of_same [Preadditive C]
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {o : W} {V : Arc P ⥤ C} {z : Zoom P o}
    (hs : ∀ {a b : P} (h : a ≤ b),
      Same (V.go (z.atSlot h).fromSlot.shift) (V.go (z.atSlot h).arrow))
    (ho : ∀ a, Same (V.go (connLE (z.le_top a))) (𝟙 (V.obj (slot a _ (z.le_top a))))) :
    Calibrated z V where
  slot_eq h := ⟨_, by simpa using (hs h).square⟩
  obs_eq a := ⟨_, by simpa using (ho a).conj⟩

omit [Preadditive C] in
theorem Same.cast_obs [Preadditive C]
    {X Y T : C} {f : X ⟶ Y} (h : Same f (𝟙 T)) : Same f (𝟙 X) :=
  h.trans (.id h.src.symm)

theorem Calibrated.pull (hG : Calibrated z' G) (g : z.Follows z' f) :
    Calibrated z (Arc.functor f ⋙ G) := by
  apply of_same
  · intro a b h
    let r := z.atSlot h
    let m := monotone_map f
    have k : Arc.map f (slot r.c r.d r.fromSlot.cd) =
        slot _ _ (z'.atSlot (f.monotone h)).fromSlot.cd :=
      Arc.slot_eq (g.c h) (g.d h)
    exact (Same.go G rfl k (m r.fromSlot.shift)
      (z'.atSlot (f.monotone h)).fromSlot.shift).trans <|
      (hG.shift_same _).trans (Same.go G (congrArg sec (g.s h).symm) k.symm _ (m r.arrow))
  · intro a
    exact ((Same.go G (Arc.slot_eq rfl (g.top a)) rfl
        (monotone_map f (connLE (z.le_top a))) (connLE (z'.le_top _))).trans
      (hG.obs_same (f a))).cast_obs

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
