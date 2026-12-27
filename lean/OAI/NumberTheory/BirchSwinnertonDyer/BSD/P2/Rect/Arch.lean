module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.MultiExt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.MultiDual

/-!
# Naturality tools for arced diagrams

Compare natural transformations on arcs with their section data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
attribute [local instance 2000] Preorder.smallCategory

variable {C D : Type*} [Category* C] [Category* D]

namespace Same

theorem of_isZero {X X' Y Y' : C} (x : X = X') (y : Y = Y') (h : IsZero X)
    (f : X ⟶ Y) (g : X' ⟶ Y') : Same f g := by
  subst x; subst y
  exact .of_eq (h.eq_of_src ..)

theorem strip {X X' Y Y' : C} (f : X ⟶ Y) (x : X' = X) (y : Y = Y') :
    Same (eqToHom x ≫ f ≫ eqToHom y) f :=
  Same.cast x y.symm

variable {A : Type*} [Preorder A] {F G F' G' : Net A C} {f : F ⟶ G} {g : F' ⟶ G'}

theorem component (h : Same f g) (x) : Same (f.app x) (g.app x) := by cases h; rfl

theorem of_component (x : F = F') (y : G = G') (h : ∀ a, Same (f.app a) (g.app a)) :
    Same f g := by subst x; subst y; exact .of_eq <| NatTrans.ext (funext fun a => (h a).eq)

theorem pre {B : Type*} [Category* B] (h : Same f g) (H : B ⥤ A) :
    Same (Functor.whiskerLeft H f) (Functor.whiskerLeft H g) := by cases h; rfl

theorem post (h : Same f g) (H : C ⥤ D) :
    Same (Functor.whiskerRight f H) (Functor.whiskerRight g H) := by cases h; rfl

theorem of_functor_eq (e : F = G) {a b : A} (w : a ≤ b) :
    Same (F.go w) (G.go w) := by subst e; rfl

end Same

variable {I P R : Type*}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup R] [Lattice R] [IsOrderedAddMonoid R] [Mass P R]
variable [Preadditive C] [Preadditive D]
  {F G F' G' : Net (I → Arc P) C} {f : F ⟶ G}
  {V W : Net (I → P) C} {a : V ⟶ W}
  {o p : I → R} {z : ∀ i, Zoom P (o i)} {t : ∀ i, Zoom P (p i)}

structure Arch (o p : I → R) (f : F ⟶ G) (a : V ⟶ W) : Prop where
  left : ArcLaw o F
  right : ArcLaw p G
  secs : Same (secsNat f) a

structure Bay (z : ∀ i, Zoom P (o i)) (t : ∀ i, Zoom P (p i))
    (f : F ⟶ G) (a : V ⟶ W) : Prop extends Arch o p f a where
  calL : CalLaw z F
  calR : CalLaw t G

variable [Finite I] [Flexible P]

theorem BoxLaw.bay (v : BoxLaw o V) (w : BoxLaw p W)
    (z : ∀ i, Zoom P (o i)) (t : ∀ i, Zoom P (p i)) (a : V ⟶ W) :
    Bay z t (v.prolongNat w z t a) a where
  left := v.prolong_arc z
  right := w.prolong_arc t
  secs := .of_component (v.prolong_secs z) (w.prolong_secs t)
    fun _ => .of_eq (v.prolongNat_sections ..)
  calL := v.prolong_cal z
  calR := w.prolong_cal t

omit [IsOrderedAddMonoid P] [AddCommGroup R] [Lattice R] [IsOrderedAddMonoid R] [Mass P R]
    [Preadditive C] [Finite I] [Flexible P] in
theorem Arch.component [IsOrderedAddMonoid P] [AddCommGroup R] [Lattice R]
    [IsOrderedAddMonoid R] [Mass P R] [Preadditive C] {F G : Net (I → Arc P) C} {f : F ⟶ G}
    {V W : Net (I → P) C} {a : V ⟶ W} {o p : I → R} [Finite I] [Flexible P]
    (h : Arch o p f a) (x) : Same (f.app (sections x)) (a.app x) :=
  h.secs.component x

theorem Bay.unique {g : F' ⟶ G'} (h : Bay z t f a) (h' : Bay z t g a) :
    Same f g := by
  have e := h.secs.trans h'.secs.symm
  obtain rfl := h.left.unique h'.left h.calL h'.calL e.src
  obtain rfl := h.right.unique h'.right h.calR h'.calR e.tgt
  exact .of_eq ((h.left.secsNat_bij h.right).injective e.eq)

omit [Finite I] [Flexible P] in
theorem Arch.post [Finite I] [Flexible P] (h : Arch o p f a) (H : C ⥤ D) [H.Additive] :
    Arch o p (Functor.whiskerRight f H) (Functor.whiskerRight a H) :=
  ⟨h.left.post H,h.right.post H,h.secs.post H⟩

theorem Bay.post (h : Bay z t f a) (H : C ⥤ D) [H.Additive] :
    Bay z t (Functor.whiskerRight f H) (Functor.whiskerRight a H) :=
  ⟨h.toArch.post H,h.calL.post H,h.calR.post H⟩

omit [IsOrderedAddMonoid P] [AddCommGroup R] [Lattice R] [IsOrderedAddMonoid R] [Mass P R]
    [Preadditive C] [Finite I] [Flexible P] in
theorem Bay.convert [IsOrderedAddMonoid P] [AddCommGroup R] [Lattice R]
    [IsOrderedAddMonoid R] [Mass P R] [Preadditive C] {F G : Net (I → Arc P) C} {f : F ⟶ G}
    {V W : Net (I → P) C} {a : V ⟶ W} {o p : I → R} {z : ∀ i, Zoom P (o i)}
    {t : ∀ i, Zoom P (p i)} [Finite I] [Flexible P] {V' W' : Net (I → P) C} {b : V' ⟶ W'}
    (h : Bay z t f a) (e : Same a b) :
    Bay z t f b := by cases e; exact h

section

variable {Q S : Type*}
  [AddCommGroup Q] [Lattice Q] [IsOrderedAddMonoid Q]
  [AddCommGroup S] [Lattice S] [IsOrderedAddMonoid S] [Mass Q S]
  {o' p' : I → S} {z' : ∀ i, Zoom Q (o' i)} {t' : ∀ i, Zoom Q (p' i)}
  {m : I → Q →o P} {w : I → S →+o R}

@[instance_reducible]
def pullNat {A B : Type*} [Preorder A] [Preorder B]
    {V W : Net (I → B) C} (a : V ⟶ W) (m : I → A →o B) :
    pullNet V m ⟶ pullNet W m :=
  Functor.whiskerLeft (axisMap m).monotone.functor a

omit [Finite I] [Flexible P] in
theorem Arch.pull [Finite I] [Flexible P] {Q S : Type*} [AddCommGroup Q] [Lattice Q]
    [IsOrderedAddMonoid Q] [AddCommGroup S] [Lattice S] [IsOrderedAddMonoid S] [Mass Q S]
    {o' p' : I → S} {m : I → Q →o P} {w : I → S →+o R} (h : Arch o p f a)
    (i : ∀ j, Align (o' j) (o j) (m j) (w j))
    (k : ∀ j, Align (p' j) (p j) (m j) (w j)) :
    Arch o' p' (pullNat f fun j => arcs (m j)) (pullNat a m) :=
  ⟨h.left.pull i,h.right.pull k,h.secs.pre (axisMap m).monotone.functor⟩

theorem Bay.pull (h : Bay z t f a)
    (i : ∀ j, Align (o' j) (o j) (m j) (w j))
    (k : ∀ j, Align (p' j) (p j) (m j) (w j))
    (l : ∀ j, (z' j).Follows (z j) (m j))
    (r : ∀ j, (t' j).Follows (t j) (m j)) :
    Bay z' t' (pullNat f fun j => arcs (m j)) (pullNat a m) :=
  ⟨h.toArch.pull i k,h.calL.pull l,h.calR.pull r⟩

end

/-- Split surjective on simultaneous obstructions. -/
def Soft (f : F ⟶ G) : Prop :=
  ∀ B : I → P, IsSplitEpi (f.app (fun i => obs (B i)))

omit [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Preadditive C] [Preadditive D]
    [Finite I] in
theorem Soft.post [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Preadditive C]
    [Preadditive D] {F G : Net (I → Arc P) C} {f : F ⟶ G} [Finite I]
    (h : Soft f) (H : C ⥤ D) : Soft (Functor.whiskerRight f H) := fun B => by
  have := h B; change IsSplitEpi (H.map _); infer_instance

/-- Split surjective on obstructions (for some extension, so for all). -/
def Softens (o p : I → R) (a : V ⟶ W) : Prop :=
  ∃ F G, ∃ f : F ⟶ G, Arch o p f a ∧ Soft f

omit [Finite I] [Flexible P] [IsOrderedAddMonoid P] [AddCommGroup R] [Lattice R]
    [IsOrderedAddMonoid R] [Mass P R] [Preadditive C] in
theorem Arch.softens [IsOrderedAddMonoid P] [AddCommGroup R] [Lattice R]
    [IsOrderedAddMonoid R] [Mass P R] [Preadditive C] {F G : Net (I → Arc P) C} {f : F ⟶ G}
    {V W : Net (I → P) C} {a : V ⟶ W} {o p : I → R}
    (h : Arch o p f a) (s : Soft f) : Softens o p a :=
  ⟨_,_,_,h,s⟩

theorem Softens.post (h : Softens o p a) (H : C ⥤ D) [H.Additive] :
    Softens o p (Functor.whiskerRight a H) := by
  obtain ⟨_,_,_,e,s⟩ := h
  exact (e.post H).softens (s.post H)

theorem Soft.transfer {g : F' ⟶ G'} (s : Soft g)
    (l : ArcLaw o F) (r : ArcLaw p G)
    (l' : ArcLaw o F') (r' : ArcLaw p G')
    (e : secsNet F ≅ secsNet F') (e' : secsNet G ≅ secsNet G')
    (w : secsNat f ≫ e'.hom = e.hom ≫ secsNat g) : Soft f := by
  let i := l.liftIso l' e
  let j := r.liftIso r' e'
  have t : f ≫ j.hom = i.hom ≫ g := by
    apply l.nat_ext r'
    intro B
    simp only [i,j,NatTrans.comp_app,ArcLaw.liftIso,ArcLaw.liftNat_app]
    exact NatTrans.congr_app w B
  rw [show f = i.hom ≫ g ≫ j.inv by rw [← Category.assoc,← t]; simp]
  intro B; rw [NatTrans.comp_app,NatTrans.comp_app]; have := s B; infer_instance

theorem Softens.on_iso (s : Softens o p a) (l : ArcLaw o F) (r : ArcLaw p G)
    (e : secsNet F ≅ V) (e' : secsNet G ≅ W)
    (w : secsNat f ≫ e'.hom = e.hom ≫ a) : Soft f := by
  obtain ⟨_,_,_,⟨l',r',k⟩,h⟩ := s
  cases k
  exact h.transfer l r l' r' e e' w

theorem Softens.on (s : Softens o p a) (h : Arch o p f a) : Soft f := by
  cases h.secs
  exact s.on_iso h.left h.right (.refl _) (.refl _) (by simp)

theorem BoxLaw.softens (h : BoxLaw o V) : Softens o o (𝟙 V) := by
  let z : ∀ i, Zoom P (o i) := fun i => Pad.zoom (Classical.choice inferInstance) (o i)
  apply (h.bay h z z (𝟙 V)).toArch.softens
  rw [BoxLaw.prolongNat_id]
  intro B; infer_instance

theorem Softens.pull {Q S : Type*}
    [AddCommGroup Q] [Lattice Q] [IsOrderedAddMonoid Q]
    [AddCommGroup S] [Lattice S] [IsOrderedAddMonoid S] [Mass Q S]
    {o' p' : I → S} {m : I → Q →o P} {w : I → S →+o R}
    (s : Softens o p a)
    (i : ∀ j, Align (o' j) (o j) (m j) (w j))
    (k : ∀ j, Align (p' j) (p j) (m j) (w j)) :
    Softens o' p' (pullNat a m) := by
  obtain ⟨_,_,_,h,e⟩ := s
  exact (h.pull i k).softens (fun B => e (axisMap m B))

section Diagonal
omit [Preadditive C] [Preadditive D]
variable {A : Type*} [Preorder A] {F G H F' G' : Net A C} {a b c : A}

/-- Evaluate at an increase in the source index also. -/
def step (f : F ⟶ G) (h : a ≤ b) : F.obj a ⟶ G.obj b :=
  F.go h ≫ f.app b

theorem step' (f : F ⟶ G) (h : a ≤ b) : step f h = f.app a ≫ G.go h :=
  f.go_naturality h

@[simp] theorem step_refl (f : F ⟶ G) (a) : step f (le_refl a) = f.app a := by simp [step]
@[simp] theorem step_id (F : Net A C) (h : a ≤ b) : step (𝟙 F) h = F.go h := by simp [step]

theorem step_comp (f : F ⟶ G) (g : G ⟶ H) (h : a ≤ b) (k : b ≤ c) :
    step (f ≫ g) (h.trans k) = step f h ≫ step g k := by
  rw [step', step', step', NatTrans.comp_app, Category.assoc, Category.assoc,
    g.go_naturality_assoc, H.go_go]

theorem step_square {f : F ⟶ G} {g : F' ⟶ G'} {l : F ⟶ F'} {r : G ⟶ G'}
    (w : f ≫ r = l ≫ g) (h : a ≤ b) :
    step f h ≫ r.app b = l.app a ≫ step g h := by
  rw [← step_refl, ← step_comp, w]
  rw [step_comp _ _ le_rfl h,step_refl]

theorem step_post (f : F ⟶ G) (T : C ⥤ D) (h : a ≤ b) :
    step (Functor.whiskerRight f T) h = T.map (step f h) :=
  (T.map_comp ..).symm

theorem Same.stepped {f : F ⟶ G} {g : F' ⟶ G'} (w : Same f g) (h : a ≤ b) :
    Same (step f h) (step g h) := by cases w; rfl

theorem Same.step_congr (f : F ⟶ G) {a' b'} (i : a = a') (j : b = b')
    (h : a ≤ b) (h' : a' ≤ b') :
    Same (step f h) (step f h') := by subst i; subst j; rfl

theorem Same.of_stepped {f : F ⟶ G} {g : F' ⟶ G'} (x : F = F') (y : G = G')
    (h : ∀ {a b} (l : a ≤ b), Same (step f l) (step g l)) : Same f g :=
  .of_component x y (fun a => by simpa using h (le_refl a))

end Diagonal

/-- Obstruction coordinates. -/
def obsAll (a : I → P) : I → Arc P := fun i => obs (a i)

omit [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Finite I] in
theorem obs_mono [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Finite I]
    : Monotone (obsAll (P := P) (I := I)) := fun _ _ h i => h i

def back (k : P) (a : I → P) : I → Arc P := revAll k (sections a)

omit [Finite I] in
theorem back_anti [Finite I] (k : P) : Antitone (back (I := I) k) :=
  fun _ _ w => revAll_anti k (sections_mono w)

omit [Preadditive C] [Finite I] in
theorem step_dual [Preadditive C] {F G : Net (I → Arc P) C} {f : F ⟶ G} [Finite I]
    (k : P) {x y} (w : x ≤ y) :
    step (dualNat k f) w = (step f (revAll_anti k w)).op := by
  rw [step,step',op_comp]
  rfl

omit [Preadditive C] [Finite I] in
theorem Soft.dual_component [Preadditive C] {F G : Net (I → Arc P) C} {f : F ⟶ G} [Finite I]
    (s : Soft f) (k : P) (a) :
    IsSplitMono ((secsNat (dualNat k f)).app a) := by
  change IsSplitMono (f.app (fun i => obs (k - a i))).op
  have := s (fun i => k - a i)
  infer_instance

theorem Soft.dual_step (s : Soft f) (g : ArcLaw p G)
    {k : P} (hk : mass k = 0) {a b} (w : a ≤ b) :
    IsSplitMono (step (secsNat (dualNat k f)) w) := by
  have := s.dual_component k b
  have := (g.dual hk).secs.split w
  unfold step
  infer_instance

omit [IsOrderedAddMonoid R] [Mass P R] [Preadditive C] [Finite I] [Flexible P] in
theorem Arch.soft_dual [IsOrderedAddMonoid R] [Mass P R] [Preadditive C]
    {F G : Net (I → Arc P) C} {f : F ⟶ G} {V W : Net (I → P) C} {a : V ⟶ W} {o p : I → R}
    [Finite I] [Flexible P] (h : Arch o p f a)
    (g : ∀ x, IsSplitMono (a.app x)) (k : P) :
    Soft (dualNat k f) := by
  cases h.secs
  intro B
  change IsSplitEpi ((secsNat f).app (fun i => k - B i)).op
  have := g (fun i => k - B i)
  infer_instance

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
