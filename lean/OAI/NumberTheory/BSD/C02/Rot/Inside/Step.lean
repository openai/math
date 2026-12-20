module

public import OAI.NumberTheory.BSD.C02.Rot.Inside.Branch

/-!
## Induction step adding a tripod

* Feed unit-vector foldings (from the triangle capacity input) to a cold
  envelope; draw a perfect price attaining the triangle.
* Exact crossing gives full distances by rigidity.
* Transfer arithmetic and pass to tangent.
* Realize the enlarged board inside triplicated-page coordinates.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot

open HeckeWeil.T Transcendence.Tensor Twist

lemma Twist.Deck.load_map {X Y S K A : Type} [Field K] [Finite A]
    (D : Deck) (page : X → Page) (o : S) (f : D.Col → X → S)
    (p : Book S K) (l : D.Col → ℕ) (L : Layout Y A) (g : Y → X) (T : A → K) :
    D.load page o f p l (L.map g) T =
      D.load (page ∘ g) o (fun c => f c ∘ g) p l L T := by
  have e : D.layout page o f (fun c => (L.map g).pow (l c)) =
      D.layout (page ∘ g) o (fun c => f c ∘ g) (fun c => L.pow (l c)) := by
    refine Layout.ext fun s x y => ?_
    simp only [Layout.pow, ← Layout.map_pi, Deck.rel_layout, Layout.rel_map]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · exact fun h c u hu b => h c (g u) hu b u rfl
    · rintro h c _ hz b u rfl
      exact h c u hz b
  unfold Deck.load Deck.value
  rw [e]

namespace Inside.Branch

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {F : NF}

local notation "B" => Branch E ι
local notation "H" => (sheet : Sheet B)

def folded (G : Frame H) : Spec F G.S :=
  Pairs G.d (fun x y => ∃ (i : G.I) (u v : B), rel u v ∧ G.fold i u = x ∧ G.fold i v = y)

/-- Eligibility at given foldings: global price and criterion,
exact thermal rates retained for images of relevant pairs. -/
structure Eligible (F : NF) (G : Frame H) (p : Book G.S F) : Prop where
  perfect : Perfect G.d (Tariff.cold F) p
  pair [DecidableEq G.S] (x y : G.S) : p.rate {x,y} = G.d x y
  criterion : Criterion G.d p (folded G)

variable (E ι F) in
def Crossings :=
  ∀ ε : ℝ, 0 < ε → ∃ (G : Frame H) (p : Book G.S F) (R : Run G),
    Eligible F G p ∧ 0 < R.m ∧ R.err ≤ ε * R.m ∧
      ↑(R.m * (6 * Real.log 2 - ε)) ≤ R.load p (triangleLayout.map tip) (triangle F)

variable (h : Crossings E ι F)

def lineage (s : Crossings E ι F) : Lineage F H where
  cold := {
    ok := Eligible F
    perfect := fun ok => ok.perfect
    sparse := by
      intro ε he
      obtain ⟨G,p,R,hp,hm,he',-⟩ := s ε he
      exact ⟨G,p,R,hp,hm,he'⟩
  }
  Q := folded
  criterion := fun ok => Eligible.criterion ok

lemma flat_cold {p : Book B F} (hp : Draw (lineage h).cold.book p)
    [DecidableEq B] {u v : B} (e : u.page = v.page) : p.rate {u,v} = d u v := by
  have he := (lineage h).cold.exact_pair hp u v e
    (by intros G j ok _ i; rw [Eligible.pair ok, Tariff.cold_c, add_zero])
  rwa [Tariff.cold_c, add_zero] at he

lemma flat_warm {t : ℕ+} {v : Spot F} {j : Book B v.K}
    (hj : Draw ((lineage h).warm t v).book j) : Pairs d rel t v j := by
  intro _ x y e
  apply ((lineage h).warm t v).exact_pair hj x y e.1
  rintro G p ⟨_,_,_,q⟩ _ i
  exact q _ _ ⟨i,x,y,e,rfl,rfl⟩

include h in
lemma Crossings.possible : Possible F (X := B) d rel := by
  obtain ⟨p,hp,e⟩ := (lineage h).cold.estimate.draw (triangleLayout.map tip) (triangle F)
  have full : ↑(6 * Real.log 2) ≤ p.val (triangleLayout.map tip) (triangle F) :=
    e.symm ▸ (lineage h).cold.lower h
  exact Seed.possible {
    toPreSystem := (lineage h).preSystem
    stable := fun e _ _ => scale_rel e _
    draw := hp
    exactCold := triangle_rigidity (hp.perfect (lineage h).cold.estimate) full (flat_cold h hp)
    rays := by
      intros j dj _ x r s hr hs
      exact flat_cold h dj rfl
    exactWarm := flat_warm h
  } conic

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Parent (E ι : Type) (n : ℕ) := Board (WithLp 2 (E × Space n)) ι

variable {n : ℕ}

def lift (x : Board E ι) (w : Space n) : Parent E ι n :=
  WithLp.toLp _ (WithLp.toLp _ (x.fst,w), x.snd)

def fold (w : Space n) (u : B) : Parent E ι n :=
  lift u.x (u.r • w)

def axis (w : Space n) : Parent E ι n := lift Board.center w

omit [NormedSpace ℝ E] in
lemma dist_lift (x y : Board E ι) (w z : Space n) :
    dist (lift x w) (lift y z) = hypot (dist x y) (dist w z) := by
  rw [Site.dist_prod₂, Site.dist_prod₂, hypot, Site.dist_prod₂ x,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), add_right_comm]
  rfl

omit [NormedSpace ℝ E] in
lemma dist_axis (w z : Space n) :
    dist (axis w : Parent E ι n) (axis z) = dist w z := by
  rw [axis, axis, dist_lift, dist_self]
  simp [hypot, Real.sqrt_sq dist_nonneg]

omit [NormedSpace ℝ E] in
lemma dist_fold {w : Space n} (hw : ‖w‖ = 1) (x y : B) :
    dist (fold w x) (fold w y) = hypot (dist x.x y.x) (x.r-y.r) := by
  rw [fold, fold, dist_lift, dist_eq_norm_sub (_ • w), ← sub_smul]
  simp [hypot, norm_smul, hw]

def frame {I : Type} [Fintype I] [Nonempty I] (w : I → Space n) (hw : ∀ i, ‖w i‖ = 1) :
    Frame H where
  S := Parent E ι n
  d := dist
  o := axis 0
  self := dist_self _
  I := I
  fold i := fold (w i)
  radius i x := by
    change dist _ _ ≤ d root x
    rw [axis, fold, dist_lift, dist_zero_left, norm_smul, hw, mul_one,
      Real.norm_of_nonneg x.nonneg, d_root]
  flat i x y e := (dist_fold (hw i) ..).trans (by
    change _ = d x y
    rw [d, ite_eq_left (show x.page = y.page from e)])
  wall := by
    rintro i j x y ⟨hx,hy,r⟩
    simp [fold, hx, hy, r]

lemma eligible {p : Book (Parent E ι n) F} (hp : Global dist p)
    (hc : Criterion dist p (Pairs dist parallel))
    {I : Type} [Fintype I] [Nonempty I] (w : I → Space n) (hw : ∀ i, ‖w i‖ = 1) :
    Eligible F (frame w hw : Frame H) p where
  perfect := hp.perfect
  pair := by
    intro dec
    change DecidableEq (Parent E ι n) at dec
    exact hp.pair
  criterion := by
    intro t s hs A _ L T ht hi ε he
    obtain ⟨j,jok,pf⟩ := hc t s hs L T ht hi ε he
    refine ⟨j,fun v => ⟨(jok v).1,?_⟩,pf⟩
    rintro dec _ _ ⟨i,x,y,r,rfl,rfl⟩
    change DecidableEq (Parent E ι n) at dec
    exact (jok v).2 _ _ r.2.1

lemma crossings [TriangleFull]
    (ih : ∀ n, Possible F (X := Parent E ι n) dist parallel) :
    Crossings E ι F := by
  classical
  intro ε he
  obtain ⟨n,high⟩ := TriangleFull.high ε he
  obtain ⟨p,hp,hc⟩ := ih n
  obtain ⟨D,l,w,hw,hm,herr,hval⟩ := high hp.perfect.coldPrice axis
    (fun x y => (hp.pair _ _).trans (dist_axis ..))
  have : Nonempty D.Col := by
    by_contra! hem
    simp [Deck.copies] at hm
  let G : Frame H := frame w hw
  refine ⟨G,p,⟨D,l,id⟩,eligible hp hc w hw,hm,herr,?_⟩
  change ↑(D.copies l * _) ≤ D.load page (axis 0)
    (fun c => fold (w c)) p l (triangleLayout.map tip) (triangle F)
  have e : (fun c => fold (w c) ∘ tip) = fun c _ => (axis (w c) : Parent E ι n) := by
    funext c a
    simp [tip, fold, axis]
  rw [Deck.load_map, e, mul_comm (D.copies l)]
  exact hval

end Inside.Branch
end OAI.NumberTheory.BSD.C02.Rot

namespace OAI.NumberTheory.BSD.C02.Rot.Inside
open EllipticRank.Star

namespace Board
variable {E ι : Type}

abbrev Rest (i : ι) := {j : ι // j ≠ i}

def remove (i : ι) (x : Board E ι) : Branch E (Rest i) :=
  ⟨(x.snd i).dir,
    WithLp.toLp _ (x.fst,WithLp.toLp _ fun j => x.snd j.val),
    (x.snd i).radius, Hub.radius_nonneg _⟩

lemma remove_rel (i : ι) (x y : Board E ι) (h : parallel x y) :
    Branch.rel (remove i x) (remove i y) := by
  unfold parallel at h
  simp [Branch.rel, parallel, remove, h]

private lemma dir (x : Tripod) {t : ℝ} (ht : 0 < t) : (t • x).dir = x.dir := by
  by_cases h : x = 0
  · simp [h]
  · exact Hub.dir_ray _ (mul_pos ht (Hub.radius_pos h))

variable [NormedAddCommGroup E]

lemma remove_smul [NormedSpace ℝ E] (i : ι) (t : ℝ) (ht : 0 < t) (x : Board E ι) :
    remove i (t • x) = t • remove i x := by
  rw [Branch.smul_eq _ ht.le]
  exact Branch.ext (dir _ ht) rfl
    (Hub.radius_ray _ (mul_nonneg ht.le (Hub.radius_nonneg _)))

variable [Fintype ι]

lemma dist_sq (x y : Board E ι) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + ∑ i, dist (x.snd i) (y.snd i) ^ 2 := by
  rw [Site.dist_prod₂, Real.sq_sqrt (by positivity), Site.dist_pi₂, Real.sq_sqrt (by positivity)]

set_option backward.isDefEq.respectTransparency false in
lemma remove_dist [DecidableEq ι] (i : ι) (x y : Board E ι) :
    Branch.d (remove i x) (remove i y) = dist x y := by
  rw [Branch.d, Branch.hypot]
  conv => rhs; rw [← Real.sqrt_sq dist_nonneg, dist_sq, Fintype.sum_eq_add_sum_subtype_ne _ i,
    add_comm (dist (x.snd i) _ ^ 2), ← add_assoc, Hub.dist_eq (x.snd i)]
  rw [dist_sq]
  congr 2
  simp only [remove]
  split <;> simp

lemma empty_dist [IsEmpty ι] (x y : Board E ι) :
    dist x.fst y.fst = dist x y := by
  rw [Site.dist_prod₂, Site.dist_pi₂]
  simp [Real.sqrt_sq dist_nonneg]

end Board

theorem induction_board [Twist.TriangleFull]
    (start : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (F : NF), Possible F (X := E) dist (fun _ _ => True)) :
    BoardPF where
  boards E ι _ _ _ _ := by
    classical
    induction n : Fintype.card ι using Nat.strong_induction_on generalizing E ι with
    | h k ih =>
      intro F
      cases isEmpty_or_nonempty ι
      · exact (start E F).map Board.empty_dist (fun _ _ _ => rfl) (fun _ _ _ => trivial)
      · let i := Classical.ofNonempty (α := ι)
        have lt : Fintype.card (Board.Rest i) < k := by
          rw [← n]
          exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
        apply Possible.map _ (Board.remove_dist i) (Board.remove_smul i) (Board.remove_rel i)
        apply Branch.Crossings.possible
        apply Branch.crossings
        intro m
        exact ih _ lt (WithLp 2 (E × Branch.Space m)) (Board.Rest i)
          inferInstance inferInstance inferInstance inferInstance rfl F

end OAI.NumberTheory.BSD.C02.Rot.Inside
