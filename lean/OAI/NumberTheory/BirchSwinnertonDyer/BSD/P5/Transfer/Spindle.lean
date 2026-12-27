module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.KnotVector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharpKnot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellDress
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price.ArchPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Deal

/-!
# Peeling a priced diagram

Scalar spectators in supports disjoint from a chosen active block.
We permit a core arrow and its spectatorized version to have rational
coefficients. Composition with supported arrows is preserved. Label
parts then give the estimates.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory

variable {I J : Type} {C : Context} {u : I → ℝ}


abbrev silk (C : Context) := Raw.baseChange C.R.W.toΛ
abbrev circle (C : Context) (s : Set ℝ) := C.R.paletteΛ.live (C.model.spread s)

section
variable {s t : Set ℝ}

lemma circle_mono (C : Context) (h : s ⊆ t) : circle C s ≤ circle C t :=
  C.R.paletteΛ.live.mono (C.model.spread_mono h)

lemma toΛ_circle {x : C.R.A} (h : x ∈ C.inBlock s) :
    C.R.W.toΛ x ∈ circle C s :=
  C.R.toΛ_mem_Λsupport.mpr h

lemma silk_obj {M : Raw C.R.A} (h : M.over (C.inBlock s)) (e : s ⊆ t) :
    ((silk C).obj M).over (circle C t) :=
  fun i j => toΛ_circle (C.inBlock_mono e (h i j))

lemma silk_over {M N : Raw C.R.A} {f : M ⟶ N}
    (h : f.over (C.inBlock s)) (e : s ⊆ t) :
    ((silk C).map f).over (circle C t) :=
  fun i j => toΛ_circle (C.inBlock_mono e (h i j))

variable {X Y : I → Raw C.R.A} {f : ∀ i, X i ⟶ Y i}

lemma silk_ordinary (h : Ordinary u f) :
    Ordinary u (fun i => (silk C).map (f i)) := h

lemma silk_afford {r : Rate} (h : Affordable r u f) :
    Affordable r u (fun i => (silk C).map (f i)) := h

end

structure Spindle (C : Context) where
  hub : Set ℝ
  rim : Set ℝ
  spectator : Raw C.R.A
  left : C.Block hub
  right : C.Block rim
  apart : Disjoint hub rim
  over : spectator.over (C.inBlock rim)

namespace Spindle
variable (p : Spindle C)

lemma cross : Cross (circle C p.hub) (circle C p.rim) ⊤ :=
  ⟨le_top, le_top, C.R.paletteΛ.live.commute
    (C.model.spread_disjoint p.left.subset p.right.subset p.apart)⟩

lemma over' : ((silk C).obj p.spectator).over (circle C p.rim) :=
  silk_obj p.over (Set.Subset.rfl)

/-- Rational footprint. -/
abbrev yarn (C : Context) := circle C C.model.axes

structure Wound (M N : Raw C.R.A) where
  k : Knot ((silk C).obj M) ((silk C).obj p.spectator) ((silk C).obj N)
  tight : k.Tight
  support : k.Over (yarn C)
  over : ((silk C).obj M).over (circle C p.hub)

variable {p} {M M' M'' N N' N'' : Raw C.R.A}

abbrev Arrow {C : Context} (M N : Raw C.R.A) :=
  (silk C).obj M ⟶ (silk C).obj N

variable (x : p.Wound M N) (y : p.Wound M' N') (z : p.Wound M'' N'')

@[reducible] def Wound.weave (f : Arrow M M') : Arrow N N' :=
  x.k.map y.k f (𝟙 _)

structure Spin (f : Arrow M M') (g : Arrow N N') : Prop where
  over : f.over (circle C p.hub)
  weave : x.weave y f = g


namespace Spin
variable {x y z} {f f' : Arrow M M'} {g g' : Arrow N N'}

lemma of_over (x : p.Wound M N) (y : p.Wound M' N')
    (o : f.over (circle C p.hub)) : Spin x y f (x.weave y f) := ⟨o,rfl⟩

lemma id : Spin x x (𝟙 _) (𝟙 _) := ⟨x.over.id, x.tight.map_id⟩
lemma zero : Spin x y 0 0 := ⟨.zero,Knot.map_zero₁ ..⟩

lemma eq (h : Spin x y f g) (k : Spin x y f' g') (e : f = f') : g = g' := by
  rw [← h.weave,← k.weave,e]

lemma comp {i : Arrow M' M''} {j : Arrow N' N''}
    (h : Spin x y f g) (k : Spin y z i j) :
    Spin x z (f ≫ i) (g ≫ j) :=
  ⟨h.over.comp k.over, by
    rw [← h.weave,← k.weave]
    unfold Wound.weave
    rw [y.tight.map_comp' _ _ p.cross p.over' h.over p.over'.id,Category.id_comp]⟩

lemma add (h : Spin x y f g) (k : Spin x y f' g') : Spin x y (f+f') (g+g') :=
  ⟨h.over.add k.over, by rw [← h.weave,← k.weave]; exact Knot.map_add₁ ..⟩

lemma sum (s : Finset I) {f : I → Arrow M M'} {g : I → Arrow N N'}
    (h : ∀ i, Spin x y (f i) (g i)) :
    Spin x y (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on <;> simp_all
  · exact zero
  · exact add (h _) ‹_›

lemma yarn_over (h : Spin x y f g) : g.over (yarn C) := by
  rw [← h.weave]
  exact x.support.map y.support (fun i j => circle_mono _ p.left.subset (h.over i j))
    (fun i j => circle_mono _ p.right.subset (p.over'.id i j))

end Spin

def Wound.Marked := Nonempty x.k.Label

@[reducible] def ball (p : Spindle C) (k : Knot M p.spectator N)
    (t : k.Tight) (sup : k.Over (C.inBlock C.model.axes)) (o : M.over (C.inBlock p.hub)) :
    p.Wound M N :=
  ⟨k.push _,t.push _,sup.push _ (fun _ h => toΛ_circle h),silk_obj o Set.Subset.rfl⟩

lemma marked (p : Spindle C) {k : Knot M p.spectator N} {t sup o}
    (l : k.Label) :
    (p.ball k t sup o).Marked := ⟨l.push _⟩

lemma Spin.of_ball {k : Knot M p.spectator N} {t sup o}
    {k' : Knot M' p.spectator N'} {t' sup' o'}
    {f : M ⟶ M'} {g : N ⟶ N'}
    (h : f.over (C.inBlock p.hub)) (e : k.map k' f (𝟙 _) = g) :
    Spin (p.ball k t sup o) (p.ball k' t' sup' o') ((silk C).map f) ((silk C).map g) :=
  ⟨silk_over h Set.Subset.rfl,by rw [← e,Knot.push_map,(silk C).map_id]⟩

end Spindle

namespace Spindle.Spin
variable {p : I → Spindle C} {M M' N N' : I → Raw C.R.A}
  {x : ∀ i, (p i).Wound (M i) (N i)} {y : ∀ i, (p i).Wound (M' i) (N' i)}
  {f : ∀ i, Arrow (M i) (M' i)} {g : ∀ i, Arrow (N i) (N' i)}


lemma ordinary (h : ∀ i, Spin (x i) (y i) (f i) (g i))
    (m : ∀ i, (x i).Marked) (m' : ∀ i, (y i).Marked)
    (size : Moderate u (fun i => Fintype.card (N' i).shape))
    (q : Ordinary u f) : Ordinary u g :=
  (q.by_knotΛ (fun i => (m i).some) (fun i => (m' i).some)
    size (fun i => (p i).cross) (fun i => (x i).over)
    (fun i => (p i).over') (fun i => (h i).over)).congr (fun i => (h i).weave)

lemma afford {r : Rate} (h : ∀ i, Spin (x i) (y i) (f i) (g i))
    (m : ∀ i, (x i).Marked) (m' : ∀ i, (y i).Marked)
    (size : ExpLin u (fun i => Fintype.card (N' i).shape))
    (q : Affordable r u f) : Affordable r u g :=
  (q.by_knotΛ (fun i => (m i).some) (fun i => (m' i).some)
    size (fun i => (p i).cross) (fun i => (x i).over)
    (fun i => (p i).over') (fun i => (h i).over)).congr (fun i => (h i).weave)

end Spindle.Spin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
