module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Homotopy
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open Category Preadditive

namespace BSD.P3.Paired

variable {C : Type*} [Category* C] [Preadditive C] {X Y : C}

/-- Run-up data for one comparing lane `f`, pivots `p,q`:
geometric sums `j,k` and cut-back paths `head,echo`. -/
structure Runup (p : X ⟶ X) (q : Y ⟶ Y) (f : X ⟶ Y) where
  comm : p ≫ f = f ≫ q
  j : X ⟶ X
  k : Y ⟶ Y
  slide : j ≫ f = f ≫ k
  head : Y ⟶ X
  echo : Y ⟶ X
  head_left : f ≫ head = 𝟙 _ - p ≫ j
  head_right : head ≫ f = 𝟙 _ - q ≫ k
  echo_left : f ≫ echo = 𝟙 _ - j ≫ p
  echo_right : echo ≫ f = 𝟙 _ - k ≫ q

namespace Runup

attribute [reassoc] comm slide head_left head_right echo_left echo_right

variable {p : X ⟶ X} {q : Y ⟶ Y} {f : X ⟶ Y} (r : Runup p q f)

def map {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    Runup (F.map p) (F.map q) (F.map f) where
  j := F.map r.j
  k := F.map r.k
  head := F.map r.head
  echo := F.map r.echo
  comm := by simpa using congrArg F.map r.comm
  slide := by simpa using congrArg F.map r.slide
  head_left := by simpa using congrArg F.map r.head_left
  head_right := by simpa using congrArg F.map r.head_right
  echo_left := by simpa using congrArg F.map r.echo_left
  echo_right := by simpa using congrArg F.map r.echo_right

include r in
lemma bicartesian : BicartesianSq p f f q := by
  -- Adjust head for coherence with echo.
  let d := r.head ≫ p - q ≫ r.echo
  have df : d ≫ f = 0 := by
    dsimp [d]
    rw [sub_comp, assoc, r.comm, r.head_right_assoc, assoc, r.echo_right]
    simp
  have fd : f ≫ d = 0 := by
    dsimp [d]
    rw [comp_sub, r.head_left_assoc, ← assoc f q, ← r.comm, assoc, r.echo_left]
    simp
  let t := r.head - d ≫ r.j
  have l : f ≫ t = 𝟙 _ - p ≫ r.j := by
    rw [comp_sub, ← assoc, fd, zero_comp, sub_zero, r.head_left]
  have h : t ≫ f = 𝟙 _ - q ≫ r.k := by
    rw [sub_comp, assoc, r.slide, ← assoc, df, zero_comp, sub_zero, r.head_right]
  have e' : r.j ≫ p = 𝟙 _ - f ≫ r.echo := by rw [r.echo_left, sub_sub_cancel]
  have coh : t ≫ p = q ≫ r.echo := by
    rw [sub_comp, assoc, e', comp_sub, ← assoc, df, zero_comp, sub_zero, comp_id]
    exact sub_sub_cancel ..
  apply BicartesianSq.of_isPullback_isPushout
  · refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk r.comm
      (fun s => s.fst ≫ r.j + s.snd ≫ t) ?_ ?_ ?_)
    · intro s
      rw [add_comp, assoc, e', comp_sub, comp_id, ← assoc, s.condition, assoc, assoc, coh,
        sub_add_cancel]
    · intro s
      rw [add_comp, assoc, r.slide, ← assoc, s.condition, assoc, assoc, h, comp_sub, comp_id,
        add_sub_cancel]
    · intro s m a b
      rw [← a, ← b, assoc, assoc, l, comp_sub, comp_id, add_sub_cancel]
  · have qk : q ≫ r.k = 𝟙 _ - t ≫ f := by rw [h, sub_sub_cancel]
    refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk r.comm
      (fun s => r.echo ≫ s.inl + r.k ≫ s.inr) ?_ ?_ ?_)
    · intro s
      rw [comp_add, r.echo_left_assoc, sub_comp, id_comp, assoc, s.condition,
        ← r.slide_assoc, sub_add_cancel]
    · intro s
      rw [comp_add, ← assoc, ← coh, assoc, s.condition, ← assoc q, qk]
      conv_lhs => rhs; rw [sub_comp, id_comp, assoc]
      rw [add_sub_cancel]
    · intro s m a b
      rw [← a, ← b, r.echo_right_assoc, sub_comp, id_comp, assoc, sub_add_cancel]

end Runup

namespace Runup

section
/-! A degreewise square root needn't be a chain map. -/

variable {I : Type*} {c : ComplexShape I} {A B : HomologicalComplex C c}

def sqHomotopy {x : A ⟶ A} (h : Homotopy x (𝟙 _)) : Homotopy (x ≫ x) (𝟙 _) :=
  (h.comp h).trans (.ofEq (id_comp _))

variable (g : A ⟶ B) (x : A ⟶ A) (y : B ⟶ B)
  (cut : ∀ i, B.X i ⟶ A.X i)

def repeatCut
    (hx : ∀ i, g.f i ≫ cut i = x.f i) (hy : ∀ i, cut i ≫ g.f i = y.f i) :
    B ⟶ A where
  f i := cut i ≫ g.f i ≫ cut i
  comm' i j _ := by
    rw [hx, assoc, x.comm, ← hx, ← assoc (A.d i j), ← g.comm, assoc,
      ← assoc, hy, ← assoc, y.comm, ← hy, assoc, assoc]

def cutEquiv (hx : ∀ i, g.f i ≫ cut i = x.f i) (hy : ∀ i, cut i ≫ g.f i = y.f i)
    (xx : Homotopy x (𝟙 _)) (yy : Homotopy y (𝟙 _)) : HomotopyEquiv A B where
  hom := g
  inv := repeatCut g x y cut hx hy
  homotopyHomInvId := by
    refine (Homotopy.ofEq ?_).trans (sqHomotopy xx)
    ext i
    simp [repeatCut, ← hx]
  homotopyInvHomId := by
    refine (Homotopy.ofEq ?_).trans (sqHomotopy yy)
    ext i
    simp [repeatCut, ← hy]

end

section
/-! A cut on either diagonal gives a cut on the entire second iterate. -/

variable {E H E' H' : C} (s : BinSum E H) (t : BinSum E' H')
  (u : E ⟶ E') (v : H ⟶ H') (a : E' ⟶ E) (b : H' ⟶ H)
  (o : E ⟶ H) (o' : E' ⟶ H')

def twice : t.pt ⟶ s.pt :=
  t.mat s
    (a ≫ u ≫ a) 0
    (a ≫ o + o' ≫ b)
    (b ≫ v ≫ b)

lemma twice_left (ho : u ≫ o' = o ≫ v) :
    s.map t u v ≫ twice s t u v a b o o' =
      s.mat s (u ≫ a) 0 o (v ≫ b) ≫ s.mat s (u ≫ a) 0 o (v ≫ b) := by
  simp only [twice, BinSum.map, BinSum.mat_mat, zero_comp, comp_zero, zero_add, add_zero,
    assoc, comp_add, reassoc_of% ho]

lemma twice_right (ho : u ≫ o' = o ≫ v) :
    twice s t u v a b o o' ≫ s.map t u v =
      t.mat t (a ≫ u) 0 o' (b ≫ v) ≫ t.mat t (a ≫ u) 0 o' (b ≫ v) := by
  simp only [twice, BinSum.map, BinSum.mat_mat, zero_comp, comp_zero, zero_add, add_zero,
    assoc, add_comp, ho]

end

variable {I : Type*} [AddCommGroup I] [One I]

section
variable (A : Pair C I) (s : Sums A.R) (j : ∀ i, A.R i ⟶ A.R i)

def path : A.complex' s ⟶ A.complex' s :=
  𝟙 _ - A.boundary A s s j

def cross (i : I) : A.R (i - 1) ⟶ A.R i :=
  -(off A.blocks A.blocks j (i - 1) ≫ eqToHom (congrArg A.R (sub_add_cancel i 1)))

lemma path_f (i : I) :
    (path A s j).f i =
      (s i).mat (s i)
        (𝟙 _ - j _ ≫ A.blocks.p _) 0
        (cross A j i)
        (𝟙 _ - A.blocks.p _ ≫ j _) := by
  change 𝟙 (s i).pt - (A.boundary A s s j).f i = _
  rw [Pair.boundary_f, ← (s i).mat_id, ← BinSum.mat_sub, sub_self, zero_sub]
  rfl

def pathHomotopy : Homotopy (path A s j) (𝟙 _) := by
  refine Homotopy.symm (Homotopy.equivSubZero.symm ?_)
  refine (Homotopy.ofEq ?_).trans (A.nullHomotopy A s s j)
  exact sub_sub_cancel ..

end

variable {A B : Pair C I} (g : A ⟶ B)
  (r : ∀ i, Runup (A.blocks.p i) (B.blocks.p i) (g.f i))

lemma cross_comm (i : I) :
    g.f (i - 1) ≫ cross B (fun l => (r l).k) i =
      cross A (fun l => (r l).j) i ≫ g.f i := by
  have off_comm (l : I) :
      g.f l ≫ off B.blocks B.blocks (fun m => (r m).k) l =
        off A.blocks A.blocks (fun m => (r m).j) l ≫ g.f (l+1) := by
    simp only [off, comp_add, add_comp, assoc, g.comm.a_assoc,
      ← (r _).slide, ← (r _).slide_assoc, g.comm.c]
  have cast_comm {m n : I} (e : m = n) :
      g.f m ≫ eqToHom (congrArg B.R e) = eqToHom (congrArg A.R e) ≫ g.f n := by
    subst n; simp
  unfold cross
  rw [comp_neg, neg_comp, ← assoc, off_comm, assoc, cast_comm (sub_add_cancel i 1), assoc]

variable (s : Sums A.R) (t : Sums B.R)

def secondCut (i : I) : (t i).pt ⟶ (s i).pt :=
  twice (s i) (t i) (g.f (i - 1)) (g.f i) (r _).echo (r _).head
    (cross A (fun l => (r l).j) i) (cross B (fun l => (r l).k) i)

/-- With run-ups for every pivot, comparison is a homotopy equivalence.
Use the square of the path operator to get degreewise cuts and
run via comparison twice to get an inverse. -/
def pathEquiv : HomotopyEquiv (A.complex' s) (B.complex' t) :=
  cutEquiv (Pair.complexMap' s t g) _ _ (secondCut g r s t)
    (by
      intro i
      rw [HomologicalComplex.comp_f, path_f, ← (r i).head_left, ← (r (i-1)).echo_left]
      exact twice_left _ _ _ _ _ _ _ _ (cross_comm g r i))
    (by
      intro i
      rw [HomologicalComplex.comp_f, path_f, ← (r i).head_right, ← (r (i-1)).echo_right]
      exact twice_right _ _ _ _ _ _ _ _ (cross_comm g r i))
    (sqHomotopy (pathHomotopy A s (fun l => (r l).j)))
    (sqHomotopy (pathHomotopy B t (fun l => (r l).k)))

lemma pathEquiv_hom :
    (pathEquiv g r s t).hom = Pair.complexMap' s t g := rfl

end Runup
end BSD.P3.Paired

end OAI.NumberTheory.BirchSwinnertonDyer
