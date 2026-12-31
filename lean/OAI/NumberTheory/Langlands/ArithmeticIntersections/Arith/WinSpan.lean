module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Transition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ShortPull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.AF.Carries.CarriesDesc

/-!
# Effectiveness of window arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}


variable {a b c d : ℝ}

namespace Place

/-- Represent a window arrow by a span between the bundles presenting the
two windows. Such spans have good UI properties, even for completely arbitrary
families of arrows and even when the source and target endpoints are unrelated. -/
structure WinSpan (w : S.Place) {X Y W : S.C}
    (f : Mor (w.reduce a b X) (w.reduce c d Y))
    (x : Mor W (w.shift b X)) (y : Mor W (w.shift d Y))
    (k : Mor (w.shift (min c d) Y) W) : Prop where
  short : ShortExactA k x
  comm : x ≫ₐ w.proj a b X ≫ₐ f = y ≫ₐ w.proj c d Y

theorem exists_winSpan (w : S.Place) {X Y} [IsBundle X] [IsBundle Y]
    (f : Mor (w.reduce a b X) (w.reduce c d Y)) :
    ∃ (E : S.Bundle) (x : Mor E.obj _), ∃ y k, w.WinSpan f x y k := by
  obtain ⟨W,k,x,y,h⟩ := (w.short_proj_min c d Y).exists_pull (w.proj a b X ≫ₐ f)
  exact ⟨⟨W,_,.refl _,IsBundle.of_exact h.top⟩,x,y,k,h.top,h.right⟩

theorem WinSpan.unique {w : S.Place} {X Y W}
    {f g : Mor (w.reduce a b X) (w.reduce c d Y)}
    {x : Mor W (w.shift b X)} {y k} (h : w.WinSpan f x y k)
    (h' : w.WinSpan g x y k) : f = g := by
  rw [← (w.proj_epic a b X).cancel, ← h.short.epic.cancel, h.comm, h'.comm]

theorem WinSpan.carries (m : Map S T) {v : S.Place} {w : T.Place} (hv : m.place v = w)
    {X Y W} {f : Mor (v.reduce a b X) (v.reduce c d Y)} {g}
    {x : Mor W (v.shift b X)} {y k x' y' k'}
    (h : v.WinSpan f x y k) (h' : w.WinSpan (a := a) (c := c)
      (X := m.c X) (Y := m.c Y) (b := b) (d := d) (W := m.c W) g x' y' k')
    (hx : x' = m.c.map x ≫ₐ (m.shiftIso hv b X).hom)
    (hy : y' = m.c.map y ≫ₐ (m.shiftIso hv d Y).hom) :
    m.c.Carries (m.reduceIso hv _ _ X) (m.reduceIso hv _ _ Y) f g := by
  have hx : m.c.Carries (.refl _) (m.shiftIso hv b X) x x' :=
    hx.symm.trans (Mor.aid_seq _).symm
  have hy : m.c.Carries (.refl _) (m.shiftIso hv d Y) y y' :=
    hy.symm.trans (Mor.aid_seq _).symm
  exact (hx.seq (m.carries_proj hv a b X)).desc (hy.seq (m.carries_proj hv c d Y))
    (m.exactC.map_epic (h.short.epic.seq (v.proj_epic _ _ _)))
    ((Mor.seq_assoc ..).trans h.comm) ((Mor.seq_assoc ..).trans h'.comm)

end Place

namespace PlaceBridge

variable {C E : ∀ i, (R i).Bundle} {D F : S.Bundle}
  {v : ∀ i, (R i).Place} {w : S.Place} (br : PlaceBridge p v w)
  (q : Bridge p A B) (r : Bridge p C D) (s' : Bridge p E F)
  (f : ∀ i, Mor ((v i).reduce a b (A i).obj) ((v i).reduce c d (C i).obj))
  (m : GoodModel p)

include br q r in
theorem exists_winSpan :
    ∃ (E : ∀ i, (R i).Bundle) (_ : UI U E)
      (x : ∀ i, Mor (E i).obj _) (y : ∀ i, Mor (E i).obj _) (k : ∀ i, Mor _ (E i).obj),
      ∀ i, (v i).WinSpan (f i) (x i) (y i) (k i) := by
  choose E x y k h using fun i => (v i).exists_winSpan (f i)
  refine ⟨E,?_,x,y,k,h⟩
  have := p.coherent_src
  exact UI.extension (r.tensor (br.line (min c d))).ui (q.tensor (br.line b)).ui
    (.of_forall fun i => ⟨_, _, (h i).short⟩)

variable (x : ∀ i, Mor (E i).obj ((v i).shift b (A i).obj))
  (y : ∀ i, Mor (E i).obj ((v i).shift d (C i).obj))
  (k : ∀ i, Mor ((v i).shift (min c d) (C i).obj) (E i).obj)


theorem frame_span (h : ∀ᶠ i in U.f, (v i).WinSpan (f i) (x i) (y i) (k i)) :
    w.WinSpan ((br.reduceFrame m q a b).mor (br.reduceFrame m r c d) f)
      (s'.mor (q.tensor (br.line b)) x)
      (s'.mor (r.tensor (br.line d)) y)
      ((r.tensor (br.line (min c d))).mor s' k) where
  short := Bridge.mor_short _ _ _ (h.mono fun _ hi => hi.short)
  comm := by
    rw [← br.mor_proj m q a b, ← br.mor_proj m r c d,
      ← s'.good_mor _ m, ← s'.good_mor _ m,
      ← GoodBridge.mor_seq, ← GoodBridge.mor_seq, ← GoodBridge.mor_seq]
    exact GoodBridge.mor_congr _ _ (h.mono fun _ hi => hi.comm)

variable [GoodModelAPI]

theorem span (h : ∀ᶠ i in U.f, (v i).WinSpan (f i) (x i) (y i) (k i)) :
    w.WinSpan (br.mor q r f)
      (s'.mor (q.tensor (br.line b)) x)
      (s'.mor (r.tensor (br.line d)) y)
      ((r.tensor (br.line (min c d))).mor s' k) :=
  br.frame_span q r s' f p.model x y k h

/-- The arrow operation is independent of the model for good sequences. -/
theorem mor_frame :
    br.mor q r f = (br.reduceFrame m q a b).mor (br.reduceFrame m r c d) f := by
  obtain ⟨E,u,x,y,k,h⟩ := br.exists_winSpan q r f
  exact (br.span q r (p.bridge u) f x y k (.of_forall h)).unique
    (br.frame_span q r (p.bridge u) f m x y k (.of_forall h))

end PlaceBridge

theorem Bridge.mor_via_right {C : ∀ i, (R i).Bundle} {D F : S.Bundle}
    (q : Bridge p A B) (r : Bridge p C D) (e : IsoA D.obj F.obj)
    (x : ∀ i, Mor (A i).obj (C i).obj) :
    q.mor (r.via e) x = q.mor r x ≫ₐ e.hom := by
  simp [mor, via]
  rfl

section Diagonal

variable {u : Passage U (fun _ => S) T} {m : Map S T} (δ : Diagonal u m)
  {v : S.Place} {w : T.Place} (br : PlaceBridge u (fun _ => v) w) (hv : m.place v = w)

theorem Diagonal.tensor_line (B : S.Bundle) (a : ℝ) :
    (δ.bridge B).tensor (br.line a) =
      (δ.bridge (B.tensor (v.lineBundle a))).via (m.shiftIso hv a B.obj) := by
  have h := (δ.bridge B).via_tensor (δ.bridge (v.lineBundle a)) (Z := m.bundle B)
    (W := w.lineBundle a) (.refl _) (m.lineIso hv a)
  rw [Bridge.via_refl, Bridge.via_symm (δ.tensor B (v.lineBundle a)), Bridge.via_via] at h
  rw [Subsingleton.elim br (δ.place hv)]
  exact h.symm

theorem Diagonal.carries [GoodModelAPI] (X Y : S.Bundle)
    (f : Mor (v.reduce a b X.obj) (v.reduce c d Y.obj)) :
    m.c.Carries (m.reduceIso hv a b X.obj) (m.reduceIso hv c d Y.obj)
      f (br.mor (δ.bridge X) (δ.bridge Y) (fun _ => f)) := by
  obtain ⟨E,x,y,k,h⟩ := v.exists_winSpan f
  refine h.carries m hv (br.span (δ.bridge X) (δ.bridge Y) (δ.bridge E)
    (fun _ => f) (fun _ => x) (fun _ => y) (fun _ => k) (.of_forall fun _ => h)) ?_ ?_
  · rw [δ.tensor_line br hv X b, Bridge.mor_via_right, δ.mor]
  · rw [δ.tensor_line br hv Y d, Bridge.mor_via_right, δ.mor]

end Diagonal

namespace Reindexing

variable {J : Type} {V : UFrame J} {r : V.Reindex U}
  {q : Passage V (fun j => R (r j)) T}
  {m : Map S T} (δ : Reindexing r p q m)
  {v : ∀ i, (R i).Place} {w : S.Place} (br : PlaceBridge p v w)
  {z : T.Place} (br' : PlaceBridge q (fun j => v (r j)) z)
  (hv : m.place w = z) (b₁ : Bridge p A B)

theorem tensor_line (a : ℝ) :
    (δ.bridge b₁).tensor (br'.line a) =
      (δ.bridge (b₁.tensor (br.line a))).via (m.shiftIso hv a B.obj) := by
  have h := (δ.bridge b₁).via_tensor (δ.bridge (br.line a)) (Z := m.bundle B)
    (W := z.lineBundle a) (.refl _) (m.lineIso hv a)
  rw [Bridge.via_refl, Bridge.via_symm (δ.tensor b₁ (br.line a)), Bridge.via_via] at h
  rw [Subsingleton.elim br' (δ.place br hv)]
  exact h.symm

theorem carries [GoodModelAPI] {C : ∀ i, (R i).Bundle} {D : S.Bundle} (b₂ : Bridge p C D)
    (f : ∀ i, Mor ((v i).reduce a b (A i).obj) ((v i).reduce c d (C i).obj)) :
    m.c.Carries (m.reduceIso hv a b B.obj) (m.reduceIso hv c d D.obj)
      (br.mor b₁ b₂ f) (br'.mor (δ.bridge b₁) (δ.bridge b₂) (fun j => f (r j))) := by
  obtain ⟨E,u,x,y,k,h⟩ := br.exists_winSpan b₁ b₂ f
  refine (br.span b₁ b₂ (p.bridge u) f x y k (.of_forall h)).carries m hv
    (br'.span (δ.bridge b₁) (δ.bridge b₂) (δ.bridge (p.bridge u)) _
      (fun j => x (r j)) (fun j => y (r j)) (fun j => k (r j))
      (.of_forall fun j => h (r j))) ?_ ?_
  · rw [δ.tensor_line br br' hv b₁ b, Bridge.mor_via_right, δ.mor]
  · rw [δ.tensor_line br br' hv b₂ d, Bridge.mor_via_right, δ.mor]

end Reindexing
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
