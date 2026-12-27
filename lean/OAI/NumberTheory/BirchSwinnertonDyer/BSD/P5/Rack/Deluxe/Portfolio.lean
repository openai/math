module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.SharpRapid


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack

open CategoryTheory CategoryTheory.Preadditive Real
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound Depth Depth.RankCat P3.Stars P4 P4.Slice.Test

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C] [Price C]
variable {β : ℝ}

namespace Deluxe

inductive Mode where
  | layer
  | sparse

def Mode.weight : Mode → ℝ → ℝ
  | .layer => pace
  | .sparse => logpace

lemma Mode.one_le (k : Mode) (t : ℝ) : 1 ≤ k.weight t := by
  cases k; exact one_le_pace t; exact one_le_logpace t

lemma Mode.nonneg (k : Mode) (t : ℝ) : 0 ≤ k.weight t :=
  zero_le_one.trans (k.one_le t)

lemma Mode.le_pace (k : Mode) (t : ℝ) : k.weight t ≤ pace t := by
  cases k; exact le_rfl; exact logpace_le_pace t

variable {r : Rack} {M : Type} {W : M → Window}
variable {X : Pond r.domain W C}

/-- Layer of direct removals, at full spoke widths; terminal equivalence just
standardizes the representative for the subtest with those leaves removed. -/
inductive Draining (x : Aquifer β X) (t : ℝ) :
    ∀ {a b : Test r}, (X.obj a ⟶ X.obj b) → Prop where
  | done {a b : Test r} (f : a.Sprout b) (eq : a.face = b.face) :
      Draining x t (X.arr f.le)
  | erase {a b c : Test r} (v : Spring β) {j} (eq : v.w = b.wind j)
      (bubbles : Bubbles β t v.w)
      (cover : a.Cover b j r.center v.w) {f : X.obj a ⟶ X.obj c} :
      Draining x t f → Draining x t (x.remove v cover ≫ f)

inductive Asset (x : Aquifer β X) (t : ℝ) :
    ∀ {a b : Test r}, (X.obj a ⟶ X.obj b) → Mode → Prop where
  | arr {a b : Test r} (h : a.Restrict b) : Asset x t (X.arr h.le) .layer
  | undo {a b : Test r} (h : a.Critical b β) : Asset x t (x.cube.undo h) .layer
  | box {a : Test r} {c s} (h : BoxSector a.face c s) : Asset x t (X.cut a s) .layer
  | drain {a b : Test r} {f : X.obj a ⟶ X.obj b} (h : Draining x t f) : Asset x t f .layer
  | sparse {a b : Test r} (h : a.Sparse b) : Asset x t (X.arr h.le) .sparse
  | interval {a : Test r} {j k} (hj : j ∈ a.face) (hk : k ∈ a.face)
      {s : Set ℝ} (h : s.OrdConnected) :
      Asset x t (X.cut a {t | t j - t k ∈ s}) .sparse
  | remove {a b : Test r} (m : M) {j k} (h : a.Cover b j k (W m)) :
      Asset x t (X.remove m h) .sparse
  | gate {a : Test r} (g : Gate) {j} (hj : j ∈ a.face) :
      Asset x t (X.inv (g.test_clip a hj)) .sparse

/-- Signed product, charged at its exact total weight. Negation
can occur anywhere, i.e. an overall sign. The empty product is allowed.
All letters have the price bound of their mode with the common coefficient
`s L` at tolerance exponent `L`; both endpoints of every letter
must be in the given set of tests `U`. -/
inductive SignedWord (x : Aquifer β X) (t : ℝ) (U : Set (Test r)) (s : ℝ → ℝ) :
    ∀ {a b : Test r}, (X.obj a ⟶ X.obj b) → ℝ → Prop where
  | nil (a) : SignedWord x t U s (𝟙 (X.obj a)) 0
  | neg {a b} {f : X.obj a ⟶ X.obj b} {w} :
      SignedWord x t U s f w → SignedWord x t U s (-f) w
  | cons {a b c} {f : X.obj a ⟶ X.obj b} {g : X.obj b ⟶ X.obj c} {k : Mode} {w} :
      a ∈ U → b ∈ U → Asset x t f k →
      (∀ L, price f (s L * (spiral t * k.weight t)) (exp (-L * pace t))) →
      SignedWord x t U s g w →
      SignedWord x t U s (f ≫ g) (k.weight t + w)

variable {a b c : Test r}

/-- Sum of at most `exp d` signed words, each of weight at most `d`.
Multiplicities allowed. -/
def Portfolio (x : Aquifer β X) (t : ℝ) (U : Set (Test r)) (s : ℝ → ℝ)
    (f : X.obj a ⟶ X.obj b) (d : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (g : J → (X.obj a ⟶ X.obj b)),
    Fintype.card J ≤ exp d ∧ ∑ j, g j = f ∧
    ∀ j, ∃ w ≤ d, SignedWord x t U s (g j) w

variable {x : Aquifer β X} {t : ℝ} {U U' : Set (Test r)} {s s' : ℝ → ℝ}
variable {f : X.obj a ⟶ X.obj b} {g : X.obj b ⟶ X.obj c} {d e : ℝ}

namespace SignedWord

lemma mono (h : SignedWord x t U s f d) (sub : U ⊆ U') (le : s ≤ s') :
    SignedWord x t U' s' f d := by
  induction h with
  | nil => exact .nil _
  | neg _ ih => exact .neg ih
  | cons ua ub a p _ ih =>
    exact .cons (sub ua) (sub ub) a
      (fun L => price_mono (p L) (mul_le_mul_of_nonneg_right (le L)
        (mul_nonneg (spiral_pos _).le (Mode.nonneg ..))) le_rfl) ih

lemma comp (h : SignedWord x t U s f d) (h' : SignedWord x t U s g e) :
    SignedWord x t U s (f ≫ g) (d + e) := by
  induction h with
  | nil => simpa
  | neg _ ih => rw [neg_comp]; exact .neg (ih h')
  | cons ua ub a p _ ih =>
    rw [Category.assoc, add_assoc]
    exact .cons ua ub a p (ih h')

lemma pay (h : SignedWord x t U s f d) (L : ℝ) :
    price f (s L * (spiral t * d)) (d * exp (-L * pace t)) := by
  induction h with
  | nil => simpa using price_id _
  | neg _ ih => exact price_neg ih
  | cons _ _ _ p _ ih =>
    rw [mul_add (spiral t), mul_add (s L), add_mul]
    exact price_comp (price_mono (p L) le_rfl
      (le_mul_of_one_le_left (exp_pos _).le (Mode.one_le ..))) ih

end SignedWord

namespace Portfolio

lemma relax (h : Portfolio x t U s f d) (le : d ≤ e) :
    Portfolio x t U s f e := by
  obtain ⟨J,i,g,hc,eq,w⟩ := h
  refine ⟨J,i,g,hc.trans (exp_le_exp.mpr le),eq,fun j => ?_⟩
  obtain ⟨_,b,h⟩ := w j
  exact ⟨_,b.trans le,h⟩

lemma mono (h : Portfolio x t U s f d) (sub : U ⊆ U') (le : s ≤ s') :
    Portfolio x t U' s' f d := by
  obtain ⟨J,i,g,hc,eq,w⟩ := h
  refine ⟨J,i,g,hc,eq,fun j => ?_⟩
  obtain ⟨_,b,h⟩ := w j
  exact ⟨_,b,h.mono sub le⟩

lemma single (h : SignedWord x t U s f d) (hd : 0 ≤ d) : Portfolio x t U s f d :=
  ⟨Unit,inferInstance,fun _ => f,by simpa using one_le_exp hd,by simp,fun _ => ⟨_,le_rfl,h⟩⟩

lemma id (a : Test r) : Portfolio x t U s (𝟙 (X.obj a)) 0 := single (.nil _) le_rfl

lemma zero : Portfolio x t U s (0 : X.obj a ⟶ X.obj b) d :=
  ⟨Empty,inferInstance,fun _ => 0,by simp [exp_nonneg],by simp,nofun⟩

lemma neg (h : Portfolio x t U s f d) : Portfolio x t U s (-f) d := by
  obtain ⟨J,i,g,hc,eq,w⟩ := h
  refine ⟨J,i,fun j => -g j,hc,by rw [Finset.sum_neg_distrib, eq],fun j => ?_⟩
  obtain ⟨_,b,h⟩ := w j
  exact ⟨_,b,h.neg⟩

lemma comp (h : Portfolio x t U s f d) (h' : Portfolio x t U s g e) :
    Portfolio x t U s (f ≫ g) (d + e) := by
  obtain ⟨J,_,F,hc,rfl,w⟩ := h
  obtain ⟨J',_,G,hc',rfl,w'⟩ := h'
  refine ⟨J × J', inferInstance, fun z => F z.1 ≫ G z.2, ?_, ?_, fun z => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, exp_add]
    exact mul_le_mul hc hc' (by positivity) (exp_pos _).le
  · rw [Fintype.sum_prod_type, sum_comp]
    simp_rw [comp_sum]
  · obtain ⟨_,b,h⟩ := w z.1
    obtain ⟨_,b',h'⟩ := w' z.2
    exact ⟨_, add_le_add b b', h.comp h'⟩

lemma sum {I : Type} [Fintype I] {F : I → (X.obj a ⟶ X.obj b)}
    (he : 0 ≤ e) (card : Fintype.card I ≤ exp e)
    (h : ∀ i, Portfolio x t U s (F i) d) :
    Portfolio x t U s (∑ i, F i) (e + d) := by
  choose J t g hc eq w using h
  refine ⟨Sigma J,inferInstance,fun z => g z.1 z.2,?_,?_,fun z => ?_⟩
  · rw [Fintype.card_sigma,Nat.cast_sum,exp_add]
    refine (Finset.sum_le_sum (fun i _ => hc i)).trans ?_
    simpa using mul_le_mul_of_nonneg_right card (exp_pos d).le
  · rw [Fintype.sum_sigma' g]
    simp_rw [eq]
  · obtain ⟨_,b,p⟩ := w z.1 z.2
    exact ⟨_,b.trans (le_add_of_nonneg_left he),p⟩

lemma prod {I : Type} {F : I → End (X.obj a)} (h : ∀ i, Portfolio x t U s (F i) d)
    (l : List I) :
    Portfolio x t U s (l.map F).prod (l.length * d) := by
  induction l with
  | nil => simpa using id (x:=x) (t:=t) (U:=U) (s:=s) a
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ih.comp (h i)

lemma pay (h : Portfolio x t U s f d) (hs : ∀ L, 0 ≤ s L) (hd : 0 ≤ d) (L : ℝ) :
    price f ((1 + s L) * (spiral t * d)) (exp (2*d) * exp (-L * pace t)) := by
  obtain ⟨J,i,g,hc,rfl,w⟩ := h
  have sg j : price (g j) (s L * (spiral t * d)) (d * exp (-L * pace t)) := by
    obtain ⟨_,b,h⟩ := w j
    exact price_mono (h.pay L)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (spiral_pos _).le) (hs L))
      (mul_le_mul_of_nonneg_right b (exp_pos _).le)
  refine price_mono (price_sum (fun j _ => sg j) ?_) le_rfl ?_
  · rw [add_mul, one_mul, exp_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
    exact hc.trans (exp_le_exp.mpr (le_mul_of_one_le_left hd (one_le_spiral t)))
  · rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,← mul_assoc,two_mul, exp_add]
    gcongr
    linarith [add_one_le_exp d]

end Portfolio
end Deluxe
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack
