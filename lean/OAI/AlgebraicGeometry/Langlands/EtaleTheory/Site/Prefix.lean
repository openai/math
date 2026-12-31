module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Godement
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.OpTotal
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Resolution
import all OAI.AlgebraicGeometry.Langlands.EtaleTheory.Resolution

/-!
# Right-supported cup annihilator

The Godement resolution cup takes its left input from the initial segment.
Thus if the right input has support disjoint from the *stalks* of the left
coefficient, the cup vanishes strictly. This is sharper than what one
gets from disjoint-support arguments on cohomology only; useful also to
define point Gysin maps at the level of cochains.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Prefix

set_option autoImplicit false

open CategoryTheory

variable {S : Site} {X U V : Spc} {u : U ⟶ X} {A B C : Coeff X}

def DisjointAt (A : Coeff X) (i : ℕ) {j : ℕ}
    (y : ((S.G.obj B).val u).X j) : Prop :=
  ∀ q : S.Pt U, y q ≠ 0 → Subsingleton (((A.pull u).stalk S q.x).X i)

lemma DisjointAt.restrict {i j : ℕ} {y : ((S.G.obj B).val u).X j}
    (h : DisjointAt A i y) {v : V ⟶ U} (hv : S.Chart v) :
    DisjointAt A i (((S.G.obj B).r u v).f j y) := by
  intro q hq
  have hz : y (q.map v) ≠ 0 := fun e =>
    hq (show (((B.pull u).base S v (y := q.x) rfl).f j) (y (q.map v)) = 0 by rw [e]; exact AddMonoidHom.map_zero _)
  have : Subsingleton (((A.pull u).stalk S (q.x ≫ v)).X i) := h _ hz
  exact ((A.pull u).base_bijective S hv rfl i).surjective.subsingleton

variable {i j k : ℕ} (e : i+j=k)

/-- Prefix propagation. -/
lemma step {D : Coeff X} (p : A.Pair B C) (f : D.Hom A) (y : (B.val u).X j)
    (h : ∀ ⦃V⦄ (v : V ⟶ U), S.Chart v → ∀ x,
      (p.app (v ≫ u)).cup e ((f.app _).f i x) ((B.r u v).f j y) = 0)
    (x) :
    ((S.G.pair p).app u).cup e (((S.G.mapX f).app u).f i x)
      (((S.η.app B).app u).f j y) = 0 := by
  funext q
  change ((p.pull u).stalk S q.x).cup e (((f.pull u).stalk S q.x).f i (x q))
    (((B.pull u).η S q.x).f j y) = 0
  obtain ⟨M,a,ha⟩ := ((D.pull u).colim S q.x i).rep (x q)
  have hb : ((B.pull u).germ M).f j ((B.r u M.u).f j y) = ((B.pull u).η S q.x).f j y :=
    ((B.pull u).term j).germ_ρ M y
  rw [← ha, Coeff.Hom.stalk_germ, ← hb, ← (p.pull u).stalk_germ M]
  exact (congrArg (((C.pull u).germ M).f k) (h _ M.chart a)).trans (map_zero _)

lemma first {D : Coeff X} (p : A.Pair B C) (f : D.Hom A)
    {y : ((S.G.obj B).val u).X j} (h : DisjointAt D i y)
    (x) : ((S.G.pair p).app u).cup e (((S.G.mapX f).app u).f i x) y = 0 := by
  funext q
  change ((p.pull u).stalk S q.x).cup e (((f.pull u).stalk S q.x).f i (x q)) (y q) = 0
  by_cases z : y q = 0
  · rw [z, map_zero]
  · have := h q z
    rw [Subsingleton.elim (x q) 0, map_zero, map_zero]; rfl

lemma front {a b : ℕ} (h : a ≤ b) :
    Δ.front (Nat.succ_le_succ h) = (Δ.front h).take := by
  ext x
  cases x using Fin.cases <;> simp

lemma back {a b : ℕ} (h : a ≤ b) :
    Δ.back (Nat.le_succ_of_le h) = (Δ.back h).skip := by
  ext x; simp; omega

lemma stitch (p : A.Pair B C) {a b c : ℕ} (e' : a+b=c)
    {y : (((S.G.power (b+1)).obj B).val u).X j} (h : DisjointAt A i y) (x) :
    (((S.G.power (c+1)).pair p).app u).cup e
      ((((S.η.coMap (.front (show a+1 ≤ c+1 by omega))).app A).app u).f i x)
      ((((S.η.coMap (.back (show b+1 ≤ c+1 by omega))).app B).app u).f j y) = 0 := by
  induction a generalizing c U with
  | zero =>
    obtain rfl : b = c := by omega
    rw [front (by omega), Op.Hom.coMap_take, Δ.back_self, Op.Hom.coMap_id]
    exact first e ((S.G.power b).pair p)
      ((S.η.coMap (.front (Nat.zero_le b))).app A) h x
  | succ a ih =>
    obtain _ | c := c
    · omega
    have le : a+1 ≤ c+1 := by omega
    have le' : b+1 ≤ c+1 := by omega
    rw [front le, back le', Op.Hom.coMap_take, Op.Hom.coMap_skip]
    refine step e ((S.G.power (c+1)).pair p) ((S.η.coMap (.front le)).app A)
      ((((S.η.coMap (.back le')).app B).app u).f j y) ?_ x
    intro V v hv x
    rw [Coeff.Hom.natural]
    exact ih (by omega) (h.restrict hv) _

lemma total_zero {P Q R : Bix} (p : P.Pair Q R) (x : P.totalX i) (y : Q.totalX j)
    (h : ∀ (a b c d : ℕ) (ed : c+d=j) (w : P.X a b),
      (p.col rfl).cup rfl w (Q.coord ed y) = 0) :
    p.lifted e x y = 0 := by
  induction x using Bix.induction with
  | add _ _ ha hb => rw [map_add, AddMonoidHom.add_apply, ha, hb, add_zero]
  | single a b _ x =>
    conv_lhs => rw [← Finset.univ_sum_single y, map_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    change p.lifted e _ (Q.single (Finset.mem_antidiagonal.mp t.property)
      (Q.coord (Finset.mem_antidiagonal.mp t.property) y)) = 0
    rw [p.lifted_single, h, map_zero, smul_zero]

lemma vanish (p : A.Pair B C) (x y)
    (h : ∀ (l : ℕ) (t : Finset.antidiagonal j), DisjointAt (S := S) (u := u)
      (B := (S.G.power t.val.1).obj B) A l (y t)) :
    ((S.η.powers.total.pair p).app u).cup e x y = 0 :=
  total_zero e (S.η.powers.valuePair p u).bix x y (fun _ b _ _ ed w =>
    stitch rfl p rfl (h b (Bix.index ed)) w)

lemma coord {v : V ⟶ U} (hv : S.Chart v) (y : ((S.G.obj B).val u).X j)
    (h : (((S.G.obj B).r u v).f j y) = 0) (q : S.Pt V) :
    y (q.map v) = 0 :=
  ((B.pull u).base_bijective S hv (y := q.x) rfl j).1
    ((congrFun h q).trans (map_zero _).symm)

/-- If the right input restricts to zero along a chart and the left
coefficient has all stalks zero outside the chart, cup is zero. -/
public lemma right_support {v : V ⟶ U} (hv : S.Chart v) (p : A.Pair B C) (x y)
    (left : ∀ r : S.Pt U, (¬ ∃ q : S.Pt V, q.map v = r) →
      ∀ l, Subsingleton (((A.pull u).stalk S r.x).X l))
    (right : ((S.resolution.obj B).r u v).f j y = 0) :
    ((S.resolution.pair p).app u).cup e x y = 0 := by
  revert x y
  unfold resolution
  rw [S.package.property]
  intro x y right
  refine vanish e p x y (fun l t r ne => left r ?_ l)
  rintro ⟨q,rfl⟩
  exact ne (coord (B := (S.G.power t.val.1).obj B) hv (y t) (congrFun right t) q)

open Function

lemma extendPi {I J : Type*} {f : I → J} (h : Injective f)
    {R : J → Type*} [∀ j, Nonempty (R j)] (x : ∀ i, R (f i)) :
    ∃ y : ∀ j, R j, ∀ i, y (f i) = x i := by
  have (j : J) : ∃ z : R j, ∀ i (e : f i = j), z = e ▸ x i := by
    by_cases t : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := t
      exact ⟨x i,fun k e => by cases h e; rfl⟩
    · exact ⟨Classical.ofNonempty,fun i e => (t ⟨i,e⟩).elim⟩
  choose y hy using this
  exact ⟨y,fun i => hy _ _ rfl⟩

lemma restriction {v : V ⟶ U} (hv : S.Chart v) [Mono v] :
    Surjective (((S.G.obj A).r u v).f i) := by
  have inj : Injective (fun q : S.Pt V => q.map v) := by
    rintro ⟨_,_⟩ ⟨_,_⟩ eq
    obtain ⟨rfl,e⟩ := Pt.mk.inj eq
    cases (cancel_mono v).mp (eq_of_heq e)
    rfl
  intro z
  choose x hx using fun q => ((A.pull u).base_bijective S hv (y := Pt.x q) rfl i).2 (z q)
  obtain ⟨y,hy⟩ := extendPi inj (R := fun r => (((A.pull u).stalk S r.x).X i)) x
  exact ⟨y,funext fun q =>
    (congrArg (((A.pull u).base S v (y := q.x) rfl).f i) (hy q)).trans (hx q)⟩

/-- Surjective restriction of cochains along a mono chart. -/
public lemma extend {v : V ⟶ U} (hv : S.Chart v) [Mono v] :
    Surjective (((S.resolution.obj A).r u v).f i) := by
  unfold resolution
  rw [S.package.property]
  intro z
  choose x hx using fun t : Finset.antidiagonal i =>
    restriction (u := u) (A := (S.G.power t.val.1).obj A) (i := t.val.2) hv (z t)
  exact ⟨x,funext hx⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Prefix
