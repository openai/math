module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Signal
public import OAI.NumberTheory.HeckeWeil.T.GetsAPI
public import OAI.NumberTheory.HeckeWeil.T.Basic.Gen

/-!
# Pairs of routes

A sparse wiring with tagged choice of route. The view on a route
tells which part of the row data goes to each site. The precise
interaction of alphabets between the two routes can also affect cost,
but only up to bounded error provided the branch tag is available.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare
open OAI.NumberTheory.HeckeWeil T
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {A B : Type}

/-- Structure of routes. Each sends one column per row index.
A tag is present at some site. -/
structure Routes (g : Gen ℚ A) where
  x : Bool → A → g.X
  col : ∀ i a b, g.T a (x i b) = if a = b then 1 else 0
  cover : ∀ a k, g.T a k ≠ 0 → ∃ i b, x i b = k
  tag : ∃ p, ∀ i a j b, g.view.rel p (x i a) (x j b) → i = j

namespace Routes
variable {g h : Gen ℚ A}

def view (r : Routes g) (i : Bool) : View Plane A := g.view.comap (r.x i)

def Flat (r : Routes g) : Prop := ∀ i a, g.s (r.x i a) = 0

lemma full [Finite A] (r : Routes g) : g.Full := by
  let := Fintype.ofFinite A
  refine Fintype.linearIndependent_iff.mpr fun w hw a => ?_
  simpa [r.col] using congrFun hw (r.x false a)

def slice (r : Routes g) (i : Bool) : Matrix A g.X ℚ :=
  Matrix.of fun a k => if k = r.x i a then 1 else 0

lemma slice_col (r : Routes g) (i : Bool) (a b : A) :
    r.slice i a (r.x i b) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · simp [slice, h]
  have he : r.x i b ≠ r.x i a := by
    intro e
    have := r.col i a b
    simp [e, r.col, h] at this
  simp [slice, he, h]

lemma slices (r : Routes g) (a : A) (k : g.X) : g.T a k = ∑ i, r.slice i a k := by
  by_cases he : ∃ i b, r.x i b = k
  · obtain ⟨i,b,rfl⟩ := he
    rw [Finset.sum_eq_single i, slice_col, r.col]
    · intro j _ hj
      have : r.x i b ≠ r.x j a := by
        intro e
        obtain ⟨p,hp⟩ := r.tag
        exact hj (hp j a i b (e ▸ g.view.refl ..))
      simp [slice, this]
    · simp
  · rw [not_ne_iff.mp (mt (r.cover a k) he)]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right (fun e => he ⟨i,a,e.symm⟩)).symm

def noise (s : Finset Plane) : ℝ :=
  0 + 2 * (Tariff.cold ℚ).unit 1 s * Real.log (Nat.card Bool)

lemma compare (f : Fare) [Gen.GetsRules] [Law.VolRules] [Finite A] [Nonempty A]
    {s : Finset Plane} (hg : g.In s) (hh : h.In s)
    (r : Routes g) (t : Routes h) (hr : r.Flat) (ht : t.Flat)
    (he : ∀ i, r.view i = t.view i) :
    f.law.vol 1 g ≤ f.law.vol 1 h + noise s := by
  refine Law.vol_gets _ (Gen.Gets.of_sum hg hh r.slice ?_ (fun i => ?_)) r.full
  · ext a k
    rw [Matrix.sum_apply, ← slices]
  · refine Gen.Gets.piece (g := g.set (r.slice i)) hg hh (r.x i) (t.x i) 1 ?_ ?_ ?_ ?_ ?_
    · intro p a b
      change (r.view i).rel p a b ↔ (t.view i).rel p a b
      rw [he]
    · simp [Gen.set, hr _ _, ht _ _]
    · simp [Gen.set, slice_col, t.col]
    · intro a k hk
      simp [Gen.set, slice] at hk
      exact ⟨a,hk.symm⟩
    · intro a k hk hbox
      obtain ⟨j,b,rfl⟩ := t.cover _ _ hk
      obtain ⟨p,hp⟩ := t.tag
      obtain ⟨c,hc⟩ := hbox p
      obtain rfl := hp _ _ _ _ hc
      exact ⟨_,rfl⟩

def move (r : Routes g) (m : Plane → Plane) : Routes (g.move m) where
  x := r.x
  col := r.col
  cover := r.cover
  tag := by
    obtain ⟨p,hp⟩ := r.tag
    exact ⟨m p, fun _ _ _ _ h => hp _ _ _ _ (h p rfl)⟩

lemma view_move (r : Routes g) (m : Plane → Plane) (i : Bool) :
    (r.move m).view i = (r.view i).map m := rfl

lemma Flat.move {r : Routes g} (hr : r.Flat) (m : Plane → Plane) :
    (r.move m).Flat := hr

def prodWire (r : Routes g) (B : Type) [Finite B] (p : Plane) :
    Routes (g.prod (Gen.wire ℚ B p)) where
  x i ab := (r.x i ab.1, ab.2)
  col := by
    rintro i ⟨a,b⟩ ⟨a',b'⟩
    simp [Gen.prod, Gen.wire, r.col, Matrix.one_apply, ite_and]
    split_ifs <;> rfl
  cover := by
    rintro ⟨a,b⟩ ⟨k,b'⟩ h
    obtain ⟨i,a',rfl⟩ := r.cover a k (left_ne_zero_of_mul h)
    exact ⟨i,(a',b'),rfl⟩
  tag := by
    obtain ⟨v,hv⟩ := r.tag
    exact ⟨v, fun _ _ _ _ h => hv _ _ _ _ h.1⟩

lemma view_prodWire [Finite B] (r : Routes g) (p : Plane) (i : Bool) :
    (r.prodWire B p).view i = (r.view i).prod (View.atom p B) := rfl

lemma Flat.prodWire {r : Routes g} (hr : r.Flat) (B : Type) [Finite B] (p : Plane) :
    (r.prodWire B p).Flat :=
  fun i ab => (add_zero _).trans (hr i ab.1)

end Routes

namespace Sketch

variable {S : Type} [Finite S]

def stencil (v : Bool → View S A) : View S (Bool × A) where
  rel p a b := a.1 = b.1 ∧ (v a.1).rel p a.2 b.2
  equivalence p := by
    refine ⟨fun _ => ⟨rfl, View.refl ..⟩, ?_, ?_⟩
    · rintro ⟨i,a⟩ ⟨j,b⟩ ⟨e,h⟩
      change i = j at e; subst j
      exact ⟨rfl,(v i).symm h⟩
    · rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩ ⟨e,h⟩ ⟨e',h'⟩
      change i = j at e; change j = k at e'; subst k j
      exact ⟨rfl,(v i).trans h h'⟩
  fin := Set.toFinite _

variable [Nonempty S] {v : Bool → View S A} (hv : ∀ i, (v i).Separates)

lemma stencil_sep (hv : ∀ i, (v i).Separates) : (stencil v).Separates :=
  fun a _ h => Prod.ext (h (Classical.ofNonempty)).1 (hv a.1 (fun p => (h p).2))

variable [Finite A]

def draw (m : S → Plane) : Gen ℚ A :=
  Gen.placed (stencil_sep hv)
    (Matrix.of fun a l => if a = l.2 then 1 else 0) m (fun _ => 0) (.const 0)

def tracks (m : S → Plane) : Routes (draw hv m) where
  x i a := (i,a)
  col _ _ _ := rfl
  cover := fun _ k _ => ⟨k.1,k.2,rfl⟩
  tag := ⟨m Classical.ofNonempty, fun _ _ _ _ h => (h _ rfl).1⟩

lemma view_tracks (m : S → Plane) (i : Bool) :
    (tracks hv m).view i = (v i).map m :=
  View.ext fun _ _ _ => ⟨fun h p hp => (h p hp).2, fun h p hp => ⟨rfl,h p hp⟩⟩

lemma in_draw {m : S → Plane} {s : Finset Plane} (h : ∀ p, m p ∈ insert 0 s) :
    (draw hv m).In s := by
  rintro q ⟨a,b,hq⟩
  by_contra he
  exact hq (by rintro p rfl; exact False.elim (he (by simpa using h p)))

lemma midpoint [Law.VolRules] (f : Fare) (m n l : S → Plane)
    (h : ∀ p, (2:ℝ)⁻¹ • m p + (2:ℝ)⁻¹ • n p = l p) :
    f.law.vol 1 (draw hv l) ≤ (2:ℝ)⁻¹ * f.law.vol 1 (draw hv m) +
      (2:ℝ)⁻¹ * f.law.vol 1 (draw hv n) := by
  replace h : (2:ℝ)⁻¹ • m + (2:ℝ)⁻¹ • n = l := funext h
  subst l
  exact Law.vol_joint _ not_false _ (stencil_sep hv)
    (.const 0) (.const 0) (.const 0) (tracks hv m).full m n (by norm_num)
    (by norm_num) (by norm_num) (by ext; simp)

end Sketch
end OAI.NumberTheory.BSD.RADCOM.Sep.Fare
