import OAI.Geometry.Manifold.OrientedEmbeddings
import OAI.Geometry.Skein.TangleCategory

/-!
Simultaneous placements of finitely many chambers compose and restrict to subfamilies.
-/

namespace OAI.Geometry.Skein.VacuumPlacement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function

structure ChamberFamily where
  ι : Type
  chamber : ι → Manifold.Collars.CollaredPiece 2
  [finite : Finite ι]

attribute [instance] ChamberFamily.finite

variable {M N K : Manifold.Collars.CollaredPiece 2} {X Y Z : ChamberFamily}

namespace ChamberFamily

abbrev ofFamily {ι : Type} [Finite ι] (m : ι → Manifold.Collars.CollaredPiece 2) : ChamberFamily :=
  ⟨ι, m⟩

def none : ChamberFamily := ofFamily (Empty.elim)

def one (M : Manifold.Collars.CollaredPiece 2) : ChamberFamily := ofFamily (fun _ : Unit => M)

def pair (X Y : ChamberFamily) : ChamberFamily := ofFamily (Sum.elim X.chamber Y.chamber)

abbrev interior (X : ChamberFamily) (i : X.ι) := (X.chamber i).inside

abbrev TotalSpace (X : ChamberFamily) := Σ i, (X.interior i).X

def sumEquiv (X Y : ChamberFamily) : X.TotalSpace ⊕ Y.TotalSpace ≃ (X.pair Y).TotalSpace where
  toFun := Sum.elim (fun z => ⟨.inl z.1, z.2⟩) (fun z => ⟨.inr z.1, z.2⟩)
  invFun
    | ⟨.inl i, x⟩ => .inl ⟨i, x⟩
    | ⟨.inr i, x⟩ => .inr ⟨i, x⟩
  left_inv := by rintro (x|x) <;> rfl
  right_inv := by rintro ⟨(i|i), x⟩ <;> rfl

end ChamberFamily

structure Component (M : Manifold.Collars.CollaredPiece 2) (Y : ChamberFamily) where
  i : Y.ι
  place : Manifold.Collars.OrientedEmbedding M.inside (Y.interior i)

def Component.pt (l : Component M Y) (x : M.inside.X) : Y.TotalSpace := ⟨l.i, l.place.f x⟩

lemma Component.injective (l : Component M Y) : Injective l.pt :=
  fun _ _ e => l.place.inj (by have := sigma_mk_injective e; exact this)

lemma Component.ext {l r : Component M Y} (h : l.i = r.i) (e : ∀ x, l.pt x = r.pt x) : l = r := by
  cases l; cases r; cases h
  congr 1
  exact Manifold.Collars.OrientedEmbedding.ext_fun (funext fun x => (by have := sigma_mk_injective (e x); exact this))

structure Placement (X Y : ChamberFamily) where
  component : ∀ i, Component (X.chamber i) Y
  inj : Injective (fun z : X.TotalSpace => (component z.1).pt z.2)

namespace Placement

variable {X' Y' : ChamberFamily}

abbrev route (s : Placement X Y) (i : X.ι) := (s.component i).i

abbrev place (s : Placement X Y) (i : X.ι) := (s.component i).place

abbrev pt (s : Placement X Y) (z : X.TotalSpace) : Y.TotalSpace := (s.component z.1).pt z.2

lemma ext {s t : Placement X Y} (h : ∀ i, s.component i = t.component i) : s = t := by
  cases s; cases t; congr; exact funext h

def Surjective (s : Placement X Y) : Prop := _root_.Function.Surjective s.pt

def id (X : ChamberFamily) : Placement X X :=
  ⟨fun i => ⟨i, .refl _⟩, injective_id⟩

def seq (s : Placement X Y) (t : Placement Y Z) : Placement X Z :=
  ⟨fun i => ⟨t.route (s.route i), (s.place i).comp (t.place _)⟩, t.inj.comp s.inj⟩

lemma surjective_id (X : ChamberFamily) : (id X).Surjective := _root_.Function.surjective_id

lemma Surjective.seq {s : Placement X Y} {t : Placement Y Z} (hs : s.Surjective)
    (ht : t.Surjective) :
    (s.seq t).Surjective := Surjective.comp ht hs

def start (X : ChamberFamily) : Placement .none X :=
  ⟨fun i => Empty.elim i, fun {z} => Empty.elim z.1⟩

def inl (X Y : ChamberFamily) : Placement X (X.pair Y) :=
  ⟨fun i => ⟨.inl i, .refl _⟩, (X.sumEquiv Y).injective.comp Sum.inl_injective⟩

def inr (X Y : ChamberFamily) : Placement Y (X.pair Y) :=
  ⟨fun i => ⟨.inr i, .refl _⟩, (X.sumEquiv Y).injective.comp Sum.inr_injective⟩

def join (s : Placement X Z) (t : Placement Y Z)
    (d : Disjoint (range s.pt) (range t.pt)) : Placement (X.pair Y) Z where
  component
    | .inl i => s.component i
    | .inr i => t.component i
  inj := by
    rintro ⟨(i|i), x⟩ ⟨(j|j), y⟩ e
    · exact congrArg (inl X Y).pt (s.inj (a₁ := ⟨i, x⟩) (a₂ := ⟨j, y⟩) e)
    · exact False.elim (disjoint_left.mp d ⟨⟨_, x⟩, e⟩ ⟨⟨_, y⟩, rfl⟩)
    · exact False.elim (disjoint_left.mp d.symm ⟨⟨_, x⟩, e⟩ ⟨⟨_, y⟩, rfl⟩)
    · exact congrArg (inr X Y).pt (t.inj (a₁ := ⟨i, x⟩) (a₂ := ⟨j, y⟩) e)

def pair (s : Placement X Y) (t : Placement X' Y') : Placement (X.pair X') (Y.pair Y') :=
  join (s.seq (inl _ _)) (t.seq (inr _ _)) (disjoint_left.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact Sum.inr_ne_inl (congrArg Sigma.fst e)))

def single (l : Component M Y) : Placement (.one M) Y where
  component _ := l
  inj := by
    rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ e
    cases l.injective e
    rfl

def inclusion (X : ChamberFamily) (i : X.ι) : Placement (.one (X.chamber i)) X :=
  single ⟨i, .refl _⟩

def one (M N : Manifold.Collars.CollaredPiece 2) (p : Manifold.Collars.OrientedEmbedding M.inside
      N.inside) :
    Placement (.one M) (.one N) :=
  single ⟨(), p⟩

def two (M N K : Manifold.Collars.CollaredPiece 2)
    (p : TangleCategory.SplitPlace M.inside N.inside K.inside) :
    Placement (.pair (.one M) (.one N)) (.one K) :=
  join (one _ _ p.l) (one _ _ p.r) (disjoint_left.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact disjoint_left.mp p.disjointRanges ⟨x.2,rfl⟩ ⟨y.2,by have := sigma_mk_injective e; exact this⟩))

def many (X : ChamberFamily) (N : Manifold.Collars.CollaredPiece 2)
    (p : ∀ i, Manifold.Collars.OrientedEmbedding (X.interior i) N.inside)
    (d : Pairwise (fun i j => Disjoint (range (p i).f) (range (p j).f))) :
    Placement X (.one N) where
  component i := ⟨(), p i⟩
  inj := by
    rintro ⟨i, x⟩ ⟨j, y⟩ e
    have k : (p i).f x = (p j).f y := by have := sigma_mk_injective e; exact this
    have : i = j := by
      by_contra h; exact disjoint_left.mp (d h) ⟨x, k⟩ ⟨y, rfl⟩
    cases this; cases (p i).inj k
    rfl

def Isotopic (s t : Placement X Y) : Prop :=
  ∃ f : ℝ → Placement X Y, f 0 = s ∧ f 1 = t ∧ ∀ i : X.ι,
    ∃ j : Y.ι, ∃ p : ℝ → Manifold.Collars.OrientedEmbedding (X.interior i) (Y.interior j),
      (∀ a, (f a).component i = ⟨j, p a⟩) ∧
      (realLine.prod (X.interior i).atlas).SmoothMap (Y.interior j).atlas (fun q => (p q.1).f q.2)

end Placement

namespace Placement

def braid (X Y : ChamberFamily) : Placement (X.pair Y) (Y.pair X) :=
  join (inr _ _) (inl _ _) (disjoint_left.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact Sum.inl_ne_inr (congrArg Sigma.fst e)))

def assoc (X Y Z : ChamberFamily) : Placement ((X.pair Y).pair Z) (X.pair (Y.pair Z)) :=
  join ((id X).pair (inl Y Z)) ((inr Y Z).seq (inr X _)) (disjoint_left.mpr (by
    rintro _ ⟨⟨(i|i),x⟩, rfl⟩ ⟨y, e⟩
    · exact Sum.inr_ne_inl (congrArg Sigma.fst e)
    · exact Sum.inr_ne_inl (Sum.inr_injective (congrArg Sigma.fst e))))

variable {ι : Type}

def of_inj (Y : ChamberFamily) [Finite ι] (f : ι → Y.ι) (h : Injective f) :
    Placement (.ofFamily (Y.chamber ∘ f)) Y where
  component i := ⟨f i, .refl _⟩
  inj := by
    rintro ⟨i, x⟩ ⟨j, y⟩ e
    cases h (congrArg Sigma.fst e)
    cases sigma_mk_injective e; rfl

lemma surjective_of_inj (Y : ChamberFamily) [Finite ι] (f : ι → Y.ι) (h : Injective f)
    (s : _root_.Function.Surjective f) :
    (of_inj Y f h).Surjective := by
  rintro ⟨j, y⟩
  obtain ⟨i, rfl⟩ := s j
  exact ⟨⟨i, y⟩, rfl⟩

lemma surjective_empty (X : ChamberFamily) (h : IsEmpty X.ι) : (start X).Surjective :=
  fun z => (h.false z.1).elim

end Placement

namespace ChamberFamily

def slice (X : ChamberFamily) (l : List X.ι) : ChamberFamily :=
  ofFamily (fun i : {i // i ∈ l} => X.chamber i)

def includeSlice (X : ChamberFamily) (l : List X.ι) : Placement (slice X l) X :=
  Placement.of_inj X Subtype.val Subtype.val_injective

def includeAll (X : ChamberFamily) [Fintype X.ι] : Placement (slice X Finset.univ.toList) X :=
  X.includeSlice _

lemma surjective_includeAll (X : ChamberFamily) [Fintype X.ι] : X.includeAll.Surjective :=
  Placement.surjective_of_inj _ _ Subtype.val_injective (fun i => ⟨⟨i, by simp⟩, rfl⟩)

lemma slice_empty (X : ChamberFamily) : IsEmpty (X.slice []).ι := ⟨by rintro ⟨_, ⟨⟩⟩⟩

def tailSlice (X : ChamberFamily) (i : X.ι) (l : List X.ι) :
    Placement (X.slice l) (X.slice (i::l)) :=
  Placement.of_inj (X.slice (i::l))
    (fun j : (X.slice l).ι => ⟨j.val, List.mem_cons_of_mem _ j.prop⟩)
    (fun _ _ e => Subtype.ext (by have := congrArg Subtype.val e; exact this))

def nextSlice (X : ChamberFamily) (i : X.ι) (l : List X.ι) (h : i ∉ l) :
    Placement (.pair (.one (X.chamber i)) (X.slice l)) (X.slice (i::l)) :=
  Placement.join (Placement.inclusion (X.slice (i::l)) ⟨i, List.mem_cons_self⟩)
    (X.tailSlice i l) (disjoint_left.mpr (by
      rintro _ ⟨x, rfl⟩ ⟨y, e⟩
      have : y.1.val = i := congrArg Subtype.val (congrArg Sigma.fst e)
      exact h (this ▸ y.1.prop)))

lemma surjective_nextSlice (X : ChamberFamily) (i : X.ι) (l : List X.ι) (h : i ∉ l) :
    (X.nextSlice i l h).Surjective := by
  rintro ⟨⟨j, hj⟩, x⟩
  rcases List.mem_cons.mp hj with rfl | tail
  · exact ⟨⟨.inl (), x⟩, rfl⟩
  exact ⟨⟨.inr ⟨j, tail⟩, x⟩, rfl⟩

end ChamberFamily

end

end OAI.Geometry.Skein.VacuumPlacement
