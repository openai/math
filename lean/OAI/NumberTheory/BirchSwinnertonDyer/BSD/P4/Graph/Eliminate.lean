module

public import Mathlib.CategoryTheory.Preadditive.Basic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P4.Graph

noncomputable section

variable {C : Type*} [Category C] {I : Type*} [AddCommGroup I] [One I]

abbrev Up (X : I → C) := ∀ i, X i ⟶ X (i+1)
abbrev Down (X : I → C) := ∀ i, X (i+1) ⟶ X i

variable [Preadditive C] {S X Y : I → C}

/-- Retraction by chain maps with contracted kernel. (We do not require
that `d` squares to zero.) -/
structure Retraction (d : Up S) (e : Up X) where
  q : ∀ i, S i ⟶ X i
  j : ∀ i, X i ⟶ S i
  h : Down S
  commute_q : ∀ i, d i ≫ q (i+1) = q i ≫ e i
  commute_j : ∀ i, e i ≫ j (i+1) = j i ≫ d i
  qj : ∀ i, q (i+1) ≫ j (i+1) =
    𝟙 _ - h i ≫ d i - d (i+1) ≫ h (i+1)
  jq : ∀ i, j i ≫ q i = 𝟙 _

/-- Data for a homotopy equivalence. -/
structure Move (d : Up X) (e : Up Y) where
  hom : ∀ i, X i ⟶ Y i
  inv : ∀ i, Y i ⟶ X i
  left : Down X
  right : Down Y
  commute_hom : ∀ i, d i ≫ hom (i+1) = hom i ≫ e i
  commute_inv : ∀ i, e i ≫ inv (i+1) = inv i ≫ d i
  hom_inv : ∀ i, hom (i+1) ≫ inv (i+1) =
    𝟙 _ - left i ≫ d i - d (i+1) ≫ left (i+1)
  inv_hom : ∀ i, inv (i+1) ≫ hom (i+1) =
    𝟙 _ - right i ≫ e i - e (i+1) ≫ right (i+1)

namespace Retraction

attribute [reassoc] commute_q commute_j qj jq

variable {d : Up S} {e : Up X} {f : Up Y}
variable (R : Retraction d e) (T : Retraction d f)

include R in
lemma sq (hd : ∀ i, d i ≫ d (i+1) = 0) (i : I) :
    e i ≫ e (i+1) = 0 := by
  rw [← Category.comp_id (e (i+1)), ← R.jq,
    R.commute_j_assoc, R.commute_j_assoc]
  rw [← Category.assoc (d i), hd, zero_comp, comp_zero]

lemma exchange_aux (i : I) :
    (R.j (i+1) ≫ T.q (i+1)) ≫ T.j (i+1) ≫ R.q (i+1) =
      𝟙 _ - (R.j (i+1) ≫ T.h i ≫ R.q i) ≫ e i -
        e (i+1) ≫ R.j (i+1+1) ≫ T.h (i+1) ≫ R.q (i+1) := by
  simp [qj_assoc, jq, commute_q, commute_j_assoc]

/-- Compose retractions at their common source. -/
def exchange : Move e f where
  hom i := R.j i ≫ T.q i
  inv i := T.j i ≫ R.q i
  left i := R.j (i+1) ≫ T.h i ≫ R.q i
  right i := T.j (i+1) ≫ R.h i ≫ T.q i
  commute_hom i := by rw [commute_j_assoc, commute_q, Category.assoc]
  commute_inv i := by rw [commute_j_assoc, commute_q, Category.assoc]
  hom_inv := R.exchange_aux T
  inv_hom := T.exchange_aux R

end Retraction

/-- Data for eliminating pairs.

The pair of maps `h` and `k` encodes a collection of pairs split off on
terms; what remains is `X` via `e` and `r`. We require `h d h = h`; in the
application this bounds all that is needed of the would-be bad deep pair
column, namely its pivot. -/
structure Cuts (d : Up S) (X : I → C) where
  h : Down S
  k : Up S
  e : ∀ i, X i ⟶ S i
  r : ∀ i, S i ⟶ X i
  sq : ∀ i, d i ≫ d (i+1) = 0
  hdh : ∀ i, h i ≫ d i ≫ h i = h i
  hh : ∀ i, h (i+1) ≫ h i = 0
  eh : ∀ i, e (i+1) ≫ h i = 0
  hr : ∀ i, h i ≫ r i = 0
  er : ∀ i, e i ≫ r i = 𝟙 _
  total : ∀ i, r (i+1) ≫ e (i+1) = 𝟙 _ - h i ≫ k i - k (i+1) ≫ h (i+1)

namespace Cuts

attribute [reassoc] sq hdh hh eh hr er total

private theorem shift {P : I → Prop} (h : ∀ i, P (i+1)) (i : I) : P i := by
  simpa using h (i-1)

variable {d : Up S} (G : Cuts d X)

def projAux (i : I) : S (i+1) ⟶ S (i+1) :=
  𝟙 _ - G.h i ≫ d i - d (i+1) ≫ G.h (i+1)

def P (i : I) : S i ⟶ S i :=
  eqToHom (congrArg S (sub_add_cancel i 1).symm) ≫
    G.projAux (i-1) ≫ eqToHom (congrArg S (sub_add_cancel i 1))

lemma proj (i : I) :
    G.P (i+1) = 𝟙 _ - G.h i ≫ d i - d (i+1) ≫ G.h (i+1) := by
  suffices ∀ (j : I) (h : j = i),
      eqToHom (congrArg S (show i+1 = j+1 by rw [h])) ≫ G.projAux j ≫
        eqToHom (congrArg S (show j+1 = i+1 by rw [h])) = G.projAux i from
    this _ (add_sub_cancel_right _ _)
  rintro _ rfl; simp

@[reassoc]
lemma commute : ∀ i, d i ≫ G.P (i+1) = G.P i ≫ d i := by
  apply shift
  intro i
  rw [proj, proj]
  simp [G.sq, G.sq_assoc]

@[reassoc]
lemma Ph (i : I) : G.P (i+1) ≫ G.h i = 0 := by
  simp [proj, hdh, hh]

@[reassoc]
lemma hP : ∀ i, G.h i ≫ G.P i = 0 := by
  apply shift
  intro i
  simp [proj, hdh, hh_assoc]

@[reassoc]
lemma idem : ∀ i, G.P i ≫ G.P i = G.P i := by
  apply shift
  intro i
  nth_rw 2 [proj]
  simp [Ph_assoc, ← G.commute_assoc, Ph]

def q (i : I) : S i ⟶ X i := G.P i ≫ G.r i

def j (i : I) : X i ⟶ S i := G.e i ≫ G.P i

/-- Differential on the reduced terms. -/
def out : Up X := fun i =>
  G.e i ≫ (d i - d i ≫ G.h i ≫ d i) ≫ G.r (i+1)

lemma q_formula (i : I) :
    G.q (i+1) = G.r (i+1) - G.h i ≫ d i ≫ G.r (i+1) := by
  simp [q, proj, hr]

lemma j_formula :
    ∀ i, G.j i = G.e i - G.e i ≫ d i ≫ G.h i := by
  apply shift
  intro i
  simp [j, proj, eh_assoc]

@[reassoc]
lemma qj : ∀ i, G.q i ≫ G.j i = G.P i := by
  apply shift
  intro i
  simp [q, j, total_assoc, Ph_assoc, hP, idem]

@[reassoc]
lemma eq : ∀ i, G.e i ≫ G.q i = 𝟙 _ := by
  apply shift
  intro i
  simp [q_formula, er, eh_assoc]

@[reassoc]
lemma Pq (i : I) : G.P i ≫ G.q i = G.q i := by simp [q, idem_assoc]

@[reassoc]
lemma jP (i : I) : G.j i ≫ G.P i = G.j i := by simp [j, idem]

@[reassoc]
lemma jq (i : I) : G.j i ≫ G.q i = 𝟙 _ := by simp [j, Pq, eq]

@[reassoc]
lemma hq (i : I) : G.h i ≫ G.q i = 0 := by simp [q, hP_assoc]

lemma out_eq_e (i : I) : G.out i = G.e i ≫ d i ≫ G.q (i+1) := by
  simp [out, q_formula]

lemma out_eq (i : I) : G.out i = G.j i ≫ d i ≫ G.q (i+1) := by
  rw [out_eq_e, j, Category.assoc, ← G.commute_assoc, Pq]

@[reassoc]
lemma commute_q (i : I) : d i ≫ G.q (i+1) = G.q i ≫ G.out i := by
  rw [out_eq, qj_assoc, ← G.commute_assoc, Pq]

@[reassoc]
lemma commute_j (i : I) : G.out i ≫ G.j (i+1) = G.j i ≫ d i := by
  simp [out_eq, qj, G.commute, jP_assoc]

/-- The resulting retraction. -/
def retraction : Retraction d G.out where
  q := G.q
  j := G.j
  h := G.h
  commute_q := G.commute_q
  commute_j := G.commute_j
  qj i := by rw [qj, proj]
  jq := G.jq

/-- If presenting the output differential in another way. -/
def retractionTo (b : Up X) (hb : ∀ i, b i = G.out i) : Retraction d b where
  q := G.q
  j := G.j
  h := G.h
  commute_q i := by rw [hb, G.commute_q]
  commute_j i := by rw [hb, G.commute_j]
  qj i := by rw [qj, proj]
  jq := G.jq

lemma out_sq (i : I) : G.out i ≫ G.out (i+1) = 0 := G.retraction.sq G.sq i

/-- For trivial cancellations where `e`, `r` are themselves chain maps. -/
def simple (b : Up X)
    (he : ∀ i, b i ≫ G.e (i+1) = G.e i ≫ d i)
    (hr : ∀ i, d i ≫ G.r (i+1) = G.r i ≫ b i) : Retraction d b where
  q := G.r
  j := G.e
  h := G.h
  commute_q := hr
  commute_j := he
  qj i := by
    have hq : G.q (i+1) = G.r (i+1) := by
      rw [q_formula, hr, hr_assoc, zero_comp, sub_zero]
    have hj : G.j (i+1) = G.e (i+1) := by
      rw [j_formula, ← Category.assoc, ← he, Category.assoc, eh, comp_zero, sub_zero]
    rw [← hq, ← hj, qj, proj]
  jq := G.er

end Cuts

end

end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
