module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cross.Obstructions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistBasic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Data.Fintype.Prod


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Extend
open P2 Twist

variable {C : Type*} [Category* C]
  {I P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S]

section Switch

variable [Finite I] [IsOrderedAddMonoid S] [Apart S] [SeamSite S]

/-- To prove a predicate on seams that descends across separated
increments on a single edge, it is enough to prove it on null seams. -/
theorem from_null {q : SeamTuple I S → Prop} (on_null : ∀ s, s.Null → q s)
    (descend : ∀ s i j, i ≠ j → ∀ a b : S, 0 ≤ a → 0 ≤ b → Separated a b →
      q (s + SeamTuple.pair i j a) → q (s + SeamTuple.pair i j b) → q s)
    (s : SeamTuple I S) : q s := by
  classical
  cases nonempty_fintype I
  suffices ∀ (E : Finset (I × I)) (s : SeamTuple I S),
      (∀ i j, (i,j) ∉ E → s i j ∈ nulls S) → q s from this .univ s (by simp)
  intro E
  induction E using Finset.induction with
  | empty => exact fun _ h => on_null _ fun i j => h i j (by simp)
  | @insert e E _ ih =>
    obtain ⟨i,j⟩ := e
    intro s hs
    by_cases h : i = j
    · subst j
      refine ih _ fun k l hl => ?_
      by_cases he : k = i ∧ l = i
      · simp [he.1, he.2]
      · exact hs k l (by simp [hl, he])
    obtain ⟨t,ht⟩ := SeamSite.switch (s i j)
    have pos := ht.minus_nonneg
    have up (b) : q (s + SeamTuple.pair i j (t.minus b)) := by
      refine ih _ fun k l hl => ?_
      have new : (s + SeamTuple.pair i j (t.minus b)) i j ∈ nulls S := by
        rw [SeamTuple.add_apply, SeamTuple.pair_left h, add_comm]
        exact ht.minus_packet b
      by_cases he : k = i ∧ l = j
      · rwa [he.1, he.2]
      by_cases he' : k = j ∧ l = i
      · rw [he'.1, he'.2, ← SeamTuple.symm]
        exact SeamSite.rev_mem_nulls new
      rw [SeamTuple.add_apply, SeamTuple.pair_outside _ he he', add_zero]
      exact hs k l (by simp [he, hl])
    refine descend s i j h _ _ (pos false) (pos true) ?_ (up _) (up _)
    have packet (b) : t.part b ∈ nulls S := by
      have := (nulls S).add_mem (ht.plus_packet b) (ht.minus_packet b)
      simpa [SwitchPair.part, add_comm (t.minus _), ← add_assoc] using this
    have le (b) : t.minus b ≤ t.part b := le_add_of_nonneg_left (ht.plus_nonneg b)
    exact ⟨_, packet false, _, packet true, le _, le _, ht.apart_parts⟩

theorem null_above (s : SeamTuple I S) : ∃ t : SeamTuple I S, s ≤ t ∧ t.Null := by
  refine from_null (q := fun s => ∃ t : SeamTuple I S, s ≤ t ∧ t.Null)
    (fun _ h => ⟨_, le_rfl, h⟩) ?_ s
  rintro _ i j _ a _ ha _ _ ⟨t, le, n⟩ _
  exact ⟨_, (le_add_of_nonneg_right (SeamTuple.pair_nonneg i j ha)).trans le, n⟩

theorem twist_from_null [AddCommGroup P]
    {q : Twist I P S → Prop} (on_null : ∀ x, x.Null → q x)
    (descend : ∀ x i j, i ≠ j → ∀ a b : S, 0 ≤ a → 0 ≤ b → Separated a b →
      q (x + pair i j a) → q (x + pair i j b) → q x)
    (x : Twist I P S) : q x := by
  refine from_null (q := fun s => q ⟨x.pole, s⟩) (fun s => on_null ⟨_,s⟩) ?_ x.seam
  intro s i j h a b ha hb e qa qb
  have eq c : (⟨x.pole, s⟩ : Twist I P S) + pair i j c =
      ⟨x.pole, s + SeamTuple.pair i j c⟩ := Twist.ext (add_zero _) rfl
  exact descend _ i j h a b ha hb e (by rwa [eq]) (by rwa [eq])

end Switch

section Glue

variable {T : Type*} [Preorder T] {F G : T ⥤ C} {r : T → T → Prop}
  (s : Cross F G r)

/-- Cofinality by joint increase. -/
def Common (r : T → T → Prop) : Prop :=
  ∀ a b c d : T, ∃ x y : T, a ≤ x ∧ b ≤ y ∧ c ≤ x ∧ d ≤ y ∧ r x y

/-- All increases monic. -/
def Inclusions (G : T ⥤ C) : Prop := ∀ ⦃x y : T⦄ (h : x ≤ y), Mono (G.go h)

/-- Compatibility with the given cross, tested at one upper pair. -/
def Agrees {a b : T} (f : F.obj a ⟶ G.obj b) : Prop :=
  ∃ (x y : T) (hx : a ≤ x) (hy : b ≤ y) (h : r x y),
    F.go hx ≫ s.app x y h = f ≫ G.go hy

/-- One can extend at the pair a,b. -/
def ExtendibleAt (a b : T) : Prop := ∃ f : F.obj a ⟶ G.obj b, Agrees s f

variable (e : Common r) (m : Inclusions G)

include e m

theorem Agrees.at_pair {a b : T} {f : F.obj a ⟶ G.obj b} (hf : Agrees s f)
    {x y : T} (hx : a ≤ x) (hy : b ≤ y) (h : r x y) :
    F.go hx ≫ s.app x y h = f ≫ G.go hy := by
  obtain ⟨c,d,hc,hd,k,q⟩ := hf
  obtain ⟨u,v,hu,hv,hu',hv',l⟩ := e x y c d
  have := m hv
  rw [← cancel_mono (G.go hv), Category.assoc, ← s.natGo hu hv h l,
    F.go_go_assoc, F.go_via_assoc c hc hu', s.natGo hu' hv' k l,
    ← Category.assoc, q, Category.assoc, Category.assoc, G.go_go, G.go_go]

/-- Glue across pullback. -/
theorem extendible_pullback {a b c c' d d' z : T}
    (ac : a ≤ c) (ac' : a ≤ c') (bd : b ≤ d) (bd' : b ≤ d') (dz : d ≤ z) (dz' : d' ≤ z)
    (pb : IsPullback (G.go bd) (G.go bd') (G.go dz) (G.go dz'))
    (h : ExtendibleAt s c d) (h' : ExtendibleAt s c' d') : ExtendibleAt s a b := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := h'
  obtain ⟨x,y,cx,zy,cx',_,k⟩ := e c z c' z
  have w := hf.at_pair s e m cx (dz.trans zy) k
  have w' := hg.at_pair s e m cx' (dz'.trans zy) k
  have := m zy
  have q : (F.go ac ≫ f) ≫ G.go dz = (F.go ac' ≫ g) ≫ G.go dz' := by
    rw [← cancel_mono (G.go zy)]
    simp only [Category.assoc, G.go_go, ← w, ← w', F.go_go_assoc]
  refine ⟨pb.lift _ _ q, x, y, ac.trans cx, bd.trans (dz.trans zy), k, ?_⟩
  rw [F.go_via_assoc c ac cx, w, G.go_via d bd (dz.trans zy),
    pb.lift_fst_assoc, Category.assoc]

/-- Assemble an extension. -/
theorem assemble {p : T → T → Prop} (h : ∀ a b, r a b → p a b)
    (ex : ∀ a b, p a b → ExtendibleAt s a b) :
    ∃ t : Cross F G p, t.restrict h = s := by
  choose f hf using ex
  refine ⟨⟨f, ?_⟩, Cross.ext fun a b hab => ?_⟩
  · intro a c b d ac bd hab hcd
    obtain ⟨x,y,ax,by',cx,dy,k⟩ := e a b c d
    have := m dy
    change F.go ac ≫ _ = _ ≫ G.go bd
    rw [← cancel_mono (G.go dy), Category.assoc, Category.assoc,
      G.go_go, ← (hf c d hcd).at_pair s e m cx dy k,
      ← (hf a b hab).at_pair s e m ax by' k, F.go_go_assoc]
  · simpa using! ((hf _ _ (h _ _ hab)).at_pair s e m le_rfl le_rfl hab).symm

theorem common_ext {p : T → T → Prop} (h : ∀ a b, r a b → p a b) :
    Function.Injective fun t : Cross F G p => t.restrict h := by
  intro s t he
  refine Cross.ext fun a b hab => ?_
  obtain ⟨x,y,ax,by',_,_,k⟩ := e a b a b
  have := m by'
  rw [← cancel_mono (G.go by'), ← s.natGo ax by' hab (h _ _ k),
    ← t.natGo ax by' hab (h _ _ k)]
  exact congrArg (fun s => F.go ax ≫ s.app x y k) he

end Glue

/-- Effective packet-zero seam tuple. -/
def Positive (s : SeamTuple I S) := s.Null ∧ 0 ≤ s

lemma positive_zero : Positive (0 : SeamTuple I S) :=
  ⟨fun _ _ => (nulls S).zero_mem, le_rfl⟩

variable [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

/-- Pullback descent for separated increments. -/
def SeamPullbacks [Apart S] (G : Twist I P S ⥤ C) : Prop :=
  ∀ (y : Twist I P S) (i j : I) (_ : i ≠ j) (a b : S) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (_ : Separated a b),
    ∃ (z : Twist I P S) (h : y + pair i j a ≤ z) (k : y + pair i j b ≤ z),
      IsPullback (G.go (le_add_of_nonneg_right (pair_nonneg i j ha)))
        (G.go (le_add_of_nonneg_right (pair_nonneg i j hb)))
        (G.go h) (G.go k)

variable [Module ℝ P] [Module ℝ S] [SMulFlip ℝ S]

/-- Matching relation restricted to positive seam tuples. -/
def Plus (J : Slope) (u v : I → P) (x y : Twist I P S) : Prop :=
  J.Match (rectangle u) (rectangle v) x y ∧ Positive x.seam ∧ Positive y.seam

variable [IsOrderedModule ℝ P] [IsOrderedModule ℝ S]
  [Finite I] [Apart S] [SeamSite S] [IsDirectedOrder (SeamTuple I S)]

omit [Module ℝ S] [SMulFlip ℝ S] [IsOrderedModule ℝ S] in
theorem positive_above (a b : SeamTuple I S) :
    ∃ s, a ≤ s ∧ b ≤ s ∧ Positive s := by
  obtain ⟨x,ax,bx⟩ := exists_ge_ge a b
  obtain ⟨y,xy,n⟩ := exists_ge_ge x 0
  obtain ⟨s,ys,h⟩ := null_above y
  exact ⟨s, ax.trans (xy.trans ys), bx.trans (xy.trans ys), h, n.trans ys⟩

theorem common_plus (J : Slope) (u v : I → P) : Common (Plus (S := S) J u v) := by
  intro a b c d
  obtain ⟨s,as',cs,sp⟩ := positive_above a.seam c.seam
  obtain ⟨t,bt,dt⟩ := exists_ge_ge b.seam d.seam
  obtain ⟨y,ty,hy,yp⟩ := positive_above t (J.hi • s)
  let x := a.pole ⊔ c.pole
  let p i := b.pole i ⊔ d.pole i ⊔ J.target (u i) (v i) (x i)
  refine ⟨⟨x,s⟩, ⟨p,y⟩, ⟨le_sup_left, as'⟩,
    ⟨fun _ => le_sup_of_le_left le_sup_left, bt.trans ty⟩, ⟨le_sup_right, cs⟩,
    ⟨fun _ => le_sup_of_le_left le_sup_right, dt.trans ty⟩,
    Slope.match_twist.mpr ⟨Slope.match_pi.mpr fun _ =>
      J.match_iff_target_le.mpr le_sup_right, ?_⟩, sp, yp⟩
  change J.Match 0 0 s y
  intro r hr
  simpa using (smul_le_smul_of_nonneg_right hr.2 sp.2).trans hy

variable {F G : Twist I P S ⥤ C}
  {J : Slope} {u v : I → P}

theorem extend_from_null (s : Cross F G (Plus J u v)) (hj : J.hi ≤ 1)
    (m : Inclusions G) (pb : SeamPullbacks G)
    (on_null : ∀ x y, J.Match (rectangle u) (rectangle v) x y →
      x.Null → y.Null → ExtendibleAt s x y) :
    ∃ t : Cross F G (J.Match (rectangle u) (rectangle v)),
      t.restrict (fun _ _ h => h.1) = s := by
  let R := J.Match (rectangle (S := S) u) (rectangle v)
  have e := common_plus (S := S) J u v
  refine assemble s e m _ fun x => twist_from_null
    (q := fun x => ∀ y, R x y → ExtendibleAt s x y) ?_ ?_ x
  · intro x hx y
    refine twist_from_null (q := fun y => R x y → ExtendibleAt s x y)
      (fun _ hy h => on_null _ _ h hx hy) ?_ y
    intro y i j h a b ha hb sep ih₁ ih₂ k
    obtain ⟨z,p,q,r⟩ := pb y i j h a b ha hb sep
    have ma := le_add_of_nonneg_right (a := y) (pair_nonneg i j ha)
    have mb := le_add_of_nonneg_right (a := y) (pair_nonneg i j hb)
    exact extendible_pullback s e m le_rfl le_rfl ma mb p q r
      (ih₁ (k.weaken le_rfl ma)) (ih₂ (k.weaken le_rfl mb))
  · intro x i j h a b ha hb sep ih₁ ih₂ y k
    obtain ⟨z,p,q,r⟩ := pb y i j h a b ha hb sep
    have ma (x : Twist I P S) := le_add_of_nonneg_right (a := x) (pair_nonneg i j ha)
    have mb (x : Twist I P S) := le_add_of_nonneg_right (a := x) (pair_nonneg i j hb)
    have up t (ht : 0 ≤ t) : R (x + pair i j t) (y + pair i j t) :=
      k.add_inc fun _ h => (smul_le_smul_of_nonneg_right (h.2.trans hj)
        (pair_nonneg i j ht)).trans_eq (one_smul ..)
    exact extendible_pullback s e m (ma _) (mb _) (ma _) (mb _) p q r
      (ih₁ _ (up _ ha)) (ih₂ _ (up _ hb))

end BSD.P3.Extend

/-!
## Detection by rectangles

Assume the section diagram on packet-zero seams is identified with
the all-section part of an arc system; assume obstruction maps are
epic along increases from zero seam. Then any matched operation is
determined over effective packet-zero seams by its rectangle restriction.
-/

namespace BSD.P3.Extend

open P2 Rect Twist Cross

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C]
  {I P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S]

/-- Packet-zero seam tuples. -/
def packetKernel (I S : Type*) [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S] :
    AddSubgroup (SeamTuple I S) where
  carrier := {s | s.Null}
  add_mem' h k _ _ := (nulls S).add_mem (h _ _) (k _ _)
  zero_mem' := positive_zero.1
  neg_mem' h _ _ := (nulls S).neg_mem (h _ _)

abbrev NS (I S : Type*) [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S] :=
  ↥(packetKernel I S)

variable [Lattice P]

/-- Fix a seam, leaving poles free. -/
def fixSeam (s : NS I S) : (I → P) ⥤ Twist I P S :=
  Monotone.functor (f := fun a => ⟨a,s⟩) fun _ _ h => ⟨h,le_rfl⟩

/-- Comparison across seams (constant on poles). -/
def rise (F : Twist I P S ⥤ C) {s s' : NS I S} (h : s ≤ s') :
    fixSeam s ⋙ F ⟶ fixSeam s' ⋙ F :=
  Functor.whiskerRight (show fixSeam (P := P) s ⟶ fixSeam s' from
    { app := fun _ => homOfLE ⟨le_rfl,h⟩
      naturality := by intros; rfl }) F

@[reassoc (attr := simp)]
theorem rise_rise (F : Twist I P S ⥤ C) {s s' s'' : NS I S}
    (h : s ≤ s') (k : s' ≤ s'') (a) :
    (rise F h).app a ≫ (rise F k).app a = (rise F (h.trans k)).app a :=
  F.go_go _ _

@[simp] theorem rise_rfl (F : Twist I P S ⥤ C) {s : NS I S} (a) :
    (rise F (le_refl s)).app a = 𝟙 _ := F.go_refl _

/-- Increase seam then poles. -/
def both (F : Twist I P S ⥤ C) {s t : NS I S} (h : s ≤ t)
    {a b : I → P} (k : a ≤ b) :
    (fixSeam s ⋙ F).obj a ⟶ (fixSeam t ⋙ F).obj b :=
  F.go ⟨k,h⟩

theorem both_eq (F : Twist I P S ⥤ C) {s t : NS I S} (h : s ≤ t)
    {a b : I → P} (k : a ≤ b) :
    both F h k = (rise F h).app a ≫ (fixSeam t ⋙ F).go k :=
  (F.go_go _ _).symm

/-- Presentation on null seams in terms of arc networks. -/
structure Layers (F : Twist I P S ⥤ C) where
  arc : Net (NS I S) (Net (I → Arc P) C)
  iso (s) : fixSeam s ⋙ F ≅ secsNet (arc.obj s)
  comm {s s'} (h : s ≤ s') (a) :
    (rise F h).app a ≫ (iso s').hom.app a =
      (iso s).hom.app a ≫ (arc.go h).app (sections a)

variable {F G : Twist I P S ⥤ C}

namespace Layers

variable (A : Layers F) (B : Layers G)

/-- Section vertex at (s,a). -/
def tile (s : NS I S) (a : I → P) :
    (fixSeam s ⋙ F).obj a ≅ (A.arc.obj s).obj (sections a) :=
  (A.iso s).app a

@[reassoc]
theorem square {s s'} (h : s ≤ s') (a) :
    (rise F h).app a ≫ (A.tile s' a).hom =
      (A.tile s a).hom ≫ (A.arc.go h).app (sections a) :=
  A.comm h a

@[reassoc]
theorem square_inv {s s'} (h : s ≤ s') (a) :
    (A.tile s a).inv ≫ (rise F h).app a =
      (A.arc.go h).app (sections a) ≫ (A.tile s' a).inv := by
  rw [← cancel_mono (A.tile s' a).hom, Category.assoc, square]
  simp

def EpiObs (A : Layers F) : Prop :=
  ∀ (s : NS I S) (h : 0 ≤ s) (a), Epi ((A.arc.go h).app (obstructions.obj a))

variable [AddCommGroup P] [Module ℝ P]
  {s s' t t' : NS I S} {J : Slope} {u v : I → P}

/-- Read an arc operator at sections. -/
def read (c : Cross (A.arc.obj s) (B.arc.obj t) (arcMatch J u v)) :
    Cross (fixSeam s ⋙ F) (fixSeam t ⋙ G) (J.Match u v) :=
  (c.toSections.whisker (A.iso s).hom (B.iso t).inv).restrict
    fun _ _ => Slope.match_pi.mp

theorem read_app (c : Cross (A.arc.obj s) (B.arc.obj t) (arcMatch J u v))
    (a b : I → P) (h : J.Match u v a b) :
    (A.read B c).app a b h =
      (A.tile s a).hom ≫
        c.app (sections a) (sections b) (Slope.match_pi.mp h) ≫
          (B.tile t b).inv := rfl

/-- Reading at sections respects seam comparison. -/
theorem read_square (c : Cross (A.arc.obj s) (B.arc.obj t) (arcMatch J u v))
    (d : Cross (A.arc.obj s') (B.arc.obj t') (arcMatch J u v))
    (hs : s ≤ s') (ht : t ≤ t')
    (sq : ∀ a b h, (A.arc.go hs).app a ≫ d.app a b h =
      c.app a b h ≫ (B.arc.go ht).app b)
    (a b : I → P) (h : J.Match u v a b) :
    (rise F hs).app a ≫ (A.read B d).app a b h =
      (A.read B c).app a b h ≫ (rise G ht).app b := by
  simp only [read_app, square_assoc, Category.assoc, reassoc_of% sq, square_inv]

end Layers

variable [AddCommGroup P]

section
variable [Module ℝ P] {s t : NS I S} {J : Slope} {u v : I → P}
variable [Module ℝ S] [SMulFlip ℝ S]

/-- Positive match on seam tuples. -/
structure Hit (J : Slope) (s t : NS I S) : Prop where
  left : 0 ≤ s
  right : 0 ≤ t
  seam : J.Match 0 0 (s : SeamTuple I S) (t : SeamTuple I S)

namespace Hit

theorem zero : Hit J (0 : NS I S) 0 := ⟨le_rfl, le_rfl, Slope.match_base _ _ _⟩

theorem mkPlus {a b : I → P} (p : Hit J s t) (h : J.Match u v a b) :
    Plus J u v ⟨a,(s : SeamTuple I S)⟩ ⟨b,(t : SeamTuple I S)⟩ :=
  ⟨Slope.match_twist.mpr ⟨h,p.seam⟩, ⟨s.2,p.left⟩, ⟨t.2,p.right⟩⟩

def clip (p : Hit J s t) (c : Cross F G (Plus J u v)) :
    Cross (fixSeam s ⋙ F) (fixSeam t ⋙ G) (J.Match u v) :=
  c.pull _ _ fun _ _ h => p.mkPlus h

theorem anchored (p : Hit J s t) (c : Cross F G (Plus J u v))
    (a b) (h : J.Match u v a b) :
    (rise F p.left).app a ≫ (p.clip c).app a b h =
      (zero.clip c).app a b h ≫ (rise G p.right).app b :=
  c.naturality (a' := ⟨a,s⟩) (b' := ⟨b,t⟩) (a := ⟨a,0⟩) (b := ⟨b,0⟩)
    ⟨le_rfl,p.left⟩ ⟨le_rfl,p.right⟩ (zero.mkPlus h) (p.mkPlus h)

end Hit

theorem Plus.hit {x y} (p : Plus (P := P) (S := S) J u v x y) :
    Hit J (⟨x.seam,p.2.1.1⟩ : NS I S) ⟨y.seam,p.2.2.1⟩ :=
  ⟨p.2.1.2,p.2.2.2,(Slope.match_twist.mp p.1).2⟩

theorem Plus.poles {x y} (p : Plus (P := P) (S := S) J u v x y) :
    J.Match u v x.pole y.pole :=
  (Slope.match_twist.mp p.1).1

end

variable [Preadditive C]
  {W : Type*} [AddCommGroup W] [Lattice W] [Mass P W]

def Layers.Law (A : Layers F) : Prop :=
  ∀ s, ∃ o, ArcLaw o (A.arc.obj s)

variable [Finite I] [Flexible P] [IsOrderedAddMonoid W] [IsOrderedAddMonoid P]
  [Module ℝ P] [IsOrderedModule ℝ P]
  {A : Layers F} {B : Layers G} (f : A.Law) (g : B.Law) (epi : A.EpiObs)
  {s t : NS I S} {J : Slope} {u v : I → P}

namespace Layers

include f g

theorem read_surjective : Function.Surjective (A.read B (s := s) (t := t)
    (J := J) (u := u) (v := v)) := by
  intro c
  let d : Cross (secsNet (A.arc.obj s)) (secsNet (B.arc.obj t)) (vecMatch J u v) :=
    (c.whisker (A.iso s).inv (B.iso t).hom).restrict fun _ _ => Slope.match_pi.mpr
  obtain ⟨_,F⟩ := f s
  obtain ⟨_,G⟩ := g t
  obtain ⟨e,h⟩ := (match_sec_bijective F G).surjective d
  refine ⟨e, Cross.ext fun a b k => ?_⟩
  have key : e.app (sections a) (sections b) (Slope.match_pi.mp k) =
      (A.tile s a).inv ≫ c.app a b k ≫ (B.tile t b).hom :=
    congrArg (fun c => c.app a b (Slope.match_pi.mp k)) h
  simp [read_app, key]

include epi

/-- Detection on sections after increase from zero source seam.
The crucial point is to first pass to all arcs with the source
still restricted, then detect equality on obstructions. -/
theorem detect (h : 0 ≤ s)
    (c d : Cross (fixSeam s ⋙ F) (fixSeam t ⋙ G) (J.Match u v))
    (e : ∀ a b k, (rise F h).app a ≫ c.app a b k = (rise F h).app a ≫ d.app a b k) :
    c = d := by
  obtain ⟨c,rfl⟩ := read_surjective f g c
  obtain ⟨d,rfl⟩ := read_surjective f g d
  obtain ⟨_,f₀⟩ := f 0
  obtain ⟨_,fs⟩ := f s
  obtain ⟨_,gt⟩ := g t
  have he : c.whisker (A.arc.go h) (𝟙 _) = d.whisker (A.arc.go h) (𝟙 _) := by
    refine (match_sec_bijective f₀ gt).injective (Cross.ext fun a b k => ?_)
    change (c.whisker _ _).app (sections a) (sections b) k =
      (d.whisker _ _).app (sections a) (sections b) k
    simp only [whisker_app, NatTrans.id_app, Category.comp_id]
    rw [← cancel_epi (A.tile 0 a).hom, ← cancel_mono (B.tile t b).inv]
    simpa only [read_app, square_assoc, Category.assoc] using e a b (Slope.match_pi.mpr k)
  suffices c = d by rw [this]
  refine (match_obs_bijective fs gt).injective (Cross.ext fun a b k => ?_)
  have p := congrArg (fun z => z.app (obstructions.obj a) (obstructions.obj b) k) he
  simp only [whisker_app, NatTrans.id_app, Category.comp_id] at p
  exact (epi s h a).left_cancellation _ _ p

end Layers

variable [Module ℝ S] [SMulFlip ℝ S]

include f g epi

theorem plus_injective : Function.Injective (Hit.zero.clip (F := F) (G := G)
    (J := J) (u := u) (v := v)) := by
  intro c d e
  refine Cross.ext fun x y p => ?_
  have he := Layers.detect f g epi p.hit.left (p.hit.clip c) (p.hit.clip d)
    (fun a b k => by rw [p.hit.anchored, p.hit.anchored, e])
  exact congrArg (fun c => c.app x.pole y.pole p.poles) he

theorem rect_faithful [IsOrderedAddMonoid S] [IsOrderedModule ℝ S]
    [Apart S] [SeamSite S] [IsDirectedOrder (SeamTuple I S)]
    (m : Inclusions G) : RectFaithful F G := by
  intro J u v c d e
  exact common_ext (common_plus J u v) m (fun _ _ h => h.1)
    (plus_injective f g epi e)

/-- Construct operations by extending separately at each seam match. -/
theorem plus_of_hits (c : Cross (fixSeam 0 ⋙ F) (fixSeam 0 ⋙ G) (J.Match u v))
    (ex : ∀ (s t : NS I S) (p : Hit J s t),
      ∃ d : Cross (fixSeam s ⋙ F) (fixSeam t ⋙ G) (J.Match u v),
        ∀ a b h, (rise F p.left).app a ≫ d.app a b h = c.app a b h ≫ (rise G p.right).app b) :
    ∃ e : Cross F G (Plus J u v), Hit.zero.clip e = c := by
  choose d hd using ex
  have sq {s t s' t'} (p : Hit J s t) (q : Hit J s' t') (hs : s ≤ s') (ht : t ≤ t') (a b h) :
      (rise F hs).app a ≫ (d _ _ q).app a b h =
        (d _ _ p).app a b h ≫ (rise G ht).app b := by
    have e := Layers.detect f g epi p.left
      ((d _ _ q).whisker (rise F hs) (𝟙 _)) ((d _ _ p).whisker (𝟙 _) (rise G ht)) (by
        intro a b k
        simp only [whisker_app, NatTrans.id_app, Category.comp_id, Category.id_comp]
        rw [rise_rise_assoc, hd, ← Category.assoc, hd, Category.assoc, rise_rise])
    simpa using congrArg (fun e => e.app a b h) e
  have both_sq {s t s' t'} (p : Hit J s t) (q : Hit J s' t')
      (hs : s ≤ s') (ht : t ≤ t') {a b a' b'} (ha : a ≤ a') (hb : b ≤ b') (h k) :
      both F hs ha ≫ (d _ _ q).app a' b' k =
        (d _ _ p).app a b h ≫ both G ht hb := by
    rw [both_eq, both_eq, Category.assoc, (d _ _ q).natGo ha hb h k,
      ← Category.assoc, sq p q hs ht, Category.assoc]
  refine ⟨⟨fun _ _ p => (d _ _ p.hit).app _ _ p.poles, fun hx hy p q =>
    both_sq p.hit q.hit hx.2 hy.2 hx.1 hy.1 p.poles q.poles⟩, Cross.ext fun a b h => ?_⟩
  simpa using! hd _ _ Hit.zero a b h

end BSD.P3.Extend

/-!
## Anchor criteria and extension across seams

We formulate the detection criteria in an abstract form, in terms
of *tests* at arcs. The test satisfied by a particular entry is
vanishing after mapping to (or from) the arc. Only tests admitting
transfer are asked to detect. This file does not constrain the arc
shapes. In the application we will use paired anchors on an edge.

Assuming the criterion on obstructions, any slope-match on rectangles
extends uniquely on positive seams (no refinement required).
With both criteria, pulling back across separated increments, we get
extension to all seams for refinable operators (`rect_full`).
-/

namespace BSD.P3.Extend

open P2 Rect Twist Cross
attribute [local instance 2000] Preorder.smallCategory

variable {I P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S]
  [Module ℝ S] [SMulFlip ℝ S] [AddCommGroup P] [Lattice P] [Module ℝ P]
  {C : Type*} [Category* C] [Preadditive C]
  {F G : Twist I P S ⥤ C}

local notation "obs" => obstructions.obj

section Criteria

variable (A : Layers F) (B : Layers G)

/-- Criterion on obstructions: To descend from seam zero to positive s
(an arrow from obstruction at a to obstruction at b on positive t)
it suffices to vanish on every test x which transfers to a valid one y
at the target. -/
def ObsCriterion : Prop :=
  ∀ ⦃J : Slope⦄ ⦃s t : NS I S⦄ (p : Hit J s t)
    ⦃u v a b : I → P⦄ (_ : J.Match u v a b)
    (f : (A.arc.obj 0).obj (obs a) ⟶ (B.arc.obj t).obj (obs b)),
    (∀ (x y : I → Arc P) (hx : x ≤ obs a) (hy : y ≤ obs b),
      arcMatch J u v x y →
      (B.arc.obj 0).go hy ≫ (B.arc.go p.right).app (obs b) = 0 →
      (A.arc.obj 0).go hx ≫ f = 0) →
    ∃ g, (A.arc.go p.left).app (obs a) ≫ g = f

/-- Criterion on sections: To restrict an arrow into a section at b
along the increase t ≤ t' it suffices to vanish at every **strict**
test y. Strict means: for some r < 1, the test can be matched by a
vanishing test whenever the seam increment and the source and target
poles are related by slopes of that relative precision. -/
def SecCriterion : Prop :=
  ∀ ⦃s t t' : NS I S⦄ (ht : t ≤ t')
    ⦃a b : I → P⦄
    (f : (A.arc.obj s).obj (sections a) ⟶ (B.arc.obj t').obj (sections b)),
    (∀ (y : I → Arc P) (hy : sections b ≤ y) (r : ℝ), 0 < r → r < 1 →
      (∀ ⦃K : Slope⦄ ⦃u v⦄, r * K.hi ≤ K.lo → K.Match u v a b →
        ∀ ⦃s' : NS I S⦄ (hs : s ≤ s'),
          K.hi • ((s' : SeamTuple I S) - s) = (t' : SeamTuple I S) - t →
          ∃ (x : I → Arc P) (hx : sections a ≤ x), arcMatch K u v x y ∧
            (A.arc.go hs).app (sections a) ≫ (A.arc.obj s').go hx = 0) →
      f ≫ (B.arc.obj t').go hy = 0) →
    ∃ g, g ≫ (B.arc.go ht).app (sections b) = f

end Criteria

variable {A : Layers F} {B : Layers G}
  {J : Slope} {u v : I → P} {s t : NS I S}
  (epi : A.EpiObs) (crit : ObsCriterion A B)

include epi crit

/-- Transport the arc operator on rectangles to arbitrary matched
positive seams, first on obstructions by the criterion. -/
theorem carry_obs (p : Hit J s t)
    (c : Cross (A.arc.obj 0) (B.arc.obj 0) (arcMatch J u v)) :
    ∃ d : Cross (obstructions ⋙ A.arc.obj s) (obstructions ⋙ B.arc.obj t) (vecMatch J u v),
      ∀ a b h, (A.arc.go p.left).app (obs a) ≫ d.app a b h =
        c.app (obs a) (obs b) h ≫ (B.arc.go p.right).app (obs b) := by
  have ex a b (h : vecMatch J u v a b) := crit p (Slope.match_pi.mpr h)
    (c.app (obs a) (obs b) h ≫ (B.arc.go p.right).app (obs b)) (by
      intro x y hx hy k hy0
      rw [c.natGo_assoc hx hy k h, hy0, Limits.comp_zero])
  choose d hd using ex
  refine ⟨⟨d,?_⟩, hd⟩
  intro a a' b b' ha hb h k
  have x : obs a ≤ obs a' := fun i => Arc.obsLE (ha i)
  have y : obs b ≤ obs b' := fun i => Arc.obsLE (hb i)
  change (A.arc.obj s).go x ≫ d _ _ k = d _ _ h ≫ (B.arc.obj t).go y
  apply (epi _ p.left a).left_cancellation
  rw [← (A.arc.go p.left).go_naturality_assoc x, hd, c.natGo_assoc x y h k,
    (B.arc.go p.right).go_naturality, ← Category.assoc, ← hd, Category.assoc]

variable {W : Type*} [AddCommGroup W] [Lattice W] [Mass P W]
  [Finite I] [Flexible P] [IsOrderedAddMonoid W] [IsOrderedAddMonoid P]
  [IsOrderedModule ℝ P]
  (f : A.Law) (g : B.Law)

include f g

theorem plus_surjective : Function.Surjective (Hit.zero.clip (F := F) (G := G)
    (J := J) (u := u) (v := v)) := by
  intro c
  obtain ⟨c,rfl⟩ := Layers.read_surjective f g c
  refine plus_of_hits f g epi _ ?_
  intro s t p
  obtain ⟨d,h⟩ := carry_obs epi crit p c
  obtain ⟨_,fs⟩ := f s
  obtain ⟨_,f₀⟩ := f 0
  obtain ⟨_,gt⟩ := g t
  obtain ⟨d,rfl⟩ := (match_obs_bijective fs gt).surjective d
  exact ⟨A.read B d, A.read_square B c d p.left p.right
    (c.comm_of_obstructions d _ _ f₀ gt h)⟩

/-- Restrict a refinement piece to the original slope range. -/
def window {K : Slope} (c : Cross F G (Plus K u v)) (hk : K ≤ J) :
    Cross F G (Plus J u v) :=
  c.restrict fun _ _ p => ⟨p.1.mono hk, p.2⟩

/-- On positive seams, refinement transports by uniqueness. -/
theorem plus_refinement (c : Cross F G (Plus J u v)) (hc : (Hit.zero.clip c).Refinable)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ (n : ℕ) (K : Fin n → Slope) (h : ∀ i, K i ≤ J)
      (d : ∀ i, Cross F G (Plus (K i) u v)),
      (∀ i, r * (K i).hi ≤ (K i).lo) ∧ c = ∑ i, window (d i) (h i) := by
  obtain ⟨n,K,h,d,z,e⟩ := hc r hr hr'
  choose w hw using fun i => plus_surjective epi crit f g (d i)
  refine ⟨n,K,h,w,z, plus_injective f g epi (e.trans (Cross.ext fun a b k => ?_))⟩
  change _ = (∑ i, window (w i) (h i)).app _ _ (Hit.zero.mkPlus k)
  rw [sum_app, sum_app]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hw i]
  rfl

omit epi crit f g

/-!
### Extension to signed null seams

Fix an endpoint with signed seam tuples s,t. Raise both by N effective
null, large enough to make both positive, and apply the known operator.
Need show this restricts. For the section criterion, refine the slope
range, getting again operators known on positive seams. For each piece
with slope K, increase the source seam at s+N to s+N/K.hi (still
matched), so the two seam increases are matched on the nose by K.hi.
Then every strict test on the target transfers to the source as soon
as K is narrow enough. By arc naturality it kills the arrow of that
piece. Hence it kills the total arrow; use detection.
-/

section Geometry

variable [IsOrderedAddMonoid S] [IsOrderedModule ℝ S] [SMulNulls ℝ S]
  [Apart S] [SeamSite S] [IsDirectedOrder (SeamTuple I S)]

theorem raising (j : J.hi ≤ 1)
    (m : J.Match 0 0 (s : SeamTuple I S) (t : SeamTuple I S)) :
    ∃ s₀ t', s ≤ s₀ ∧ t ≤ t' ∧ Hit J s₀ t' ∧
      ∀ K : Slope, K ≤ J → ∃ s' ≥ s₀, Hit K s' t' ∧
        K.hi • ((s' : SeamTuple I S) - s) = (t' : SeamTuple I S) - t := by
  obtain ⟨n,ns,nt,np⟩ := positive_above (-(s : SeamTuple I S)) (-(t : SeamTuple I S))
  let s₀ : NS I S := s + ⟨n,np.1⟩
  let t' : NS I S := t + ⟨n,np.1⟩
  have sp : (0 : SeamTuple I S) ≤ s.val + n := neg_le_iff_add_nonneg'.mp ns
  have tp : (0 : SeamTuple I S) ≤ t.val + n := neg_le_iff_add_nonneg'.mp nt
  have mn := m.add_inc fun _ h => (smul_le_smul_of_nonneg_right (h.2.trans j) np.2).trans_eq
    (one_smul _ _)
  refine ⟨s₀, t', le_add_of_nonneg_right (a := s.val) np.2,
    le_add_of_nonneg_right (a := t.val) np.2, ⟨sp,tp,mn⟩, ?_⟩
  intro K k
  let d := K.hi⁻¹ • n
  let s' : NS I S := s + ⟨d,np.1.smul _⟩
  have e : K.hi • d = n := smul_inv_smul₀ K.hi_pos.ne' _
  have dn : n ≤ d := (le_inv_smul_iff_of_pos K.hi_pos).mpr
    ((smul_le_smul_of_nonneg_right (k.2.trans j) np.2).trans_eq (one_smul _ _))
  have ss : s.val + n ≤ s.val + d := add_le_add le_rfl dn
  have mk := (m.mono k).raise (np.2.trans dn)
  rw [e] at mk
  refine ⟨s', ss, ⟨sp.trans ss, tp, mk⟩, ?_⟩
  simpa [s', t'] using e

end Geometry

variable {s₀ : NS I S} {a b : I → P}

/-- Entry on the unraised source and raised target, read in the network. -/
def entry (A : Layers F) (B : Layers G) (hs : s ≤ s₀)
    (p : Hit J s₀ t) (h : J.Match u v a b) (c : Cross F G (Plus J u v)) :
    (A.arc.obj s).obj (sections a) ⟶ (B.arc.obj t).obj (sections b) :=
  (A.tile s a).inv ≫ (rise F hs).app a ≫ (p.clip c).app a b h ≫ (B.tile t b).hom

omit [Preadditive C] [Finite I] [IsOrderedAddMonoid P] [IsOrderedModule ℝ P] in
theorem entry_via (hs : s ≤ s₀) {s' : NS I S} (h₀ : s₀ ≤ s')
    (p : Hit J s₀ t) {K : Slope} (k : K ≤ J) (q : Hit K s' t)
    (h : J.Match u v a b) (c : Cross F G (Plus K u v)) :
    entry A B hs p h (window c k) = entry A B (hs.trans h₀) q (h.mono k) c := by
  have e : (rise F h₀).app a ≫ (q.clip c).app _ _ (h.mono k) =
      (p.clip (window c k)).app _ _ h := c.pre (a := ⟨a,s₀⟩) (a' := ⟨a,s'⟩) ⟨le_rfl,h₀⟩
    ⟨(p.mkPlus h).1.mono k,(p.mkPlus h).2⟩ (q.mkPlus (h.mono k))
  rw [entry, entry, ← e, Category.assoc, rise_rise_assoc]

omit [Finite I] [IsOrderedAddMonoid P] [IsOrderedModule ℝ P] in
theorem entry_sum (hs : s ≤ s₀) (p : Hit J s₀ t) (h : J.Match u v a b)
    {ι : Type*} [Fintype ι] (c : ι → Cross F G (Plus J u v)) :
    entry A B hs p h (∑ i, c i) = ∑ i, entry A B hs p h (c i) := by
  have e : (p.clip (∑ i, c i)).app a b h = ∑ i, (p.clip (c i)).app a b h :=
    sum_app _ _ (p.mkPlus h) _ c
  simp only [entry, e, Preadditive.sum_comp, Preadditive.comp_sum]

include f g in
theorem entry_vanish (hs : s ≤ s₀) (p : Hit J s₀ t) (h : J.Match u v a b)
    (c : Cross F G (Plus J u v))
    (x y : I → Arc P) (hx : sections a ≤ x) (hy : sections b ≤ y)
    (k : arcMatch J u v x y)
    (hv : (A.arc.go hs).app (sections a) ≫ (A.arc.obj s₀).go hx = 0) :
    entry A B hs p h c ≫ (B.arc.obj t).go hy = 0 := by
  obtain ⟨d,e⟩ := Layers.read_surjective f g (p.clip c)
  rw [entry, ← e, Layers.read_app]
  simp only [Category.assoc, Layers.square_assoc, Iso.inv_hom_id_assoc]
  rw [← d.natGo hx hy _ k, ← Category.assoc, hv, Limits.zero_comp]

omit [Preadditive C] [Finite I] [IsOrderedAddMonoid P] [IsOrderedModule ℝ P] in
theorem extendible_of_entry {t' : NS I S} (hs : s ≤ s₀) (ht : t ≤ t')
    (p : Hit J s₀ t') (h : J.Match u v a b) (c : Cross F G (Plus J u v))
    (he : ∃ g, g ≫ (B.arc.go ht).app (sections b) = entry A B hs p h c) :
    ExtendibleAt c ⟨a,s⟩ ⟨b,t⟩ := by
  obtain ⟨g,e⟩ := he
  let z := (A.tile s a).hom ≫ g ≫ (B.tile t b).inv
  have q : (rise F hs).app a ≫ (p.clip c).app a b h = z ≫ (rise G ht).app b := by
    dsimp only [z]
    rw [Category.assoc, Category.assoc, B.square_inv, ← Category.assoc g, e]
    simp [entry]
  exact ⟨z,⟨a,s₀⟩,⟨b,t'⟩,⟨le_rfl,hs⟩,⟨le_rfl,ht⟩,p.mkPlus h,q⟩

variable [IsOrderedAddMonoid S] [IsOrderedModule ℝ S] [SMulNulls ℝ S]
  [Apart S] [SeamSite S] [IsDirectedOrder (SeamTuple I S)]

include epi crit f g

theorem signed (anchor : SecCriterion A B)
    (c : Cross F G (Plus J u v)) (j : J.hi ≤ 1) (hc : (Hit.zero.clip c).Refinable)
    (h : J.Match u v a b) (m : J.Match 0 0 (s : SeamTuple I S) (t : SeamTuple I S)) :
    ExtendibleAt c ⟨a,s⟩ ⟨b,t⟩ := by
  obtain ⟨s₀,t',hs,ht,p,raise⟩ := raising j m
  refine extendible_of_entry hs ht p h c (anchor ht (entry A B hs p h c) ?_)
  intro y hy r r0 r1 test
  obtain ⟨n,K,k,d,z,e⟩ := plus_refinement epi crit f g c hc r r0 r1
  rw [e, entry_sum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨s',hs',q,w⟩ := raise (K i) (k i)
  obtain ⟨x,hx,a,v⟩ := test (z i) (h.mono (k i)) (hs.trans hs') w
  rw [entry_via hs hs' p (k i) q]
  exact entry_vanish f g _ _ _ _ x y hx hy a v

theorem rect_full (anchor : SecCriterion A B)
    (mono : Inclusions G) (pb : SeamPullbacks G) :
    RectFull F G := by
  intro J u v c j hc
  obtain ⟨d,h⟩ := plus_surjective epi crit f g c
  have dh : (Hit.zero.clip d).Refinable := h.symm ▸ hc
  have good (x y : Twist I P S) (m : J.Match (rectangle u) (rectangle v) x y)
      (hx : x.Null) (hy : y.Null) : ExtendibleAt d x y := by
    obtain ⟨a,b⟩ := Slope.match_twist.mp m
    exact signed (s := ⟨_,hx⟩) (t := ⟨_,hy⟩) epi crit f g anchor d j dh a b
  obtain ⟨e,k⟩ := extend_from_null d j mono pb good
  exact ⟨e, (congrArg Hit.zero.clip k).trans h⟩

end BSD.P3.Extend

end OAI.NumberTheory.BirchSwinnertonDyer
