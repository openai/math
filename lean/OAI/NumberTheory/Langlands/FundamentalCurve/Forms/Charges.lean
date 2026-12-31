module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Cost.CostBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.TropBasic

/-!
# Dominance
Paper 2, fc:fm:dom.

Work relative to a fixed catalog and uniform constant (`Cost`).
Our domain is the target of the specified arrow; typically a meromorphic ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory

variable {k : Type} [Field k] {R S R' S' : CommAlgCat.{0} k}

/-- Dominance at exact cost bound. The inductive certificates amount to domination by
a finite nonnegative rational combination of pencil terms as in fc:fm:dom. Indeed
add/scalar combine certificates, and an inequality costs nothing. -/
inductive Charges (s : Set (R × ℝ)) (f : R ⟶ S) : Trop k S → ℝ → Prop
  | pair {a b p} (ha : (a, p) ∈ s) (hb : (b, p) ∈ s) (hunit : IsUnit (f b))
      {e : ℕ} (he : 0 < e) {v : S} (hv : IsUnit v) (eqn : f a = (f b) * v ^ e) :
      Charges s f (Trop.pair k v) (p / e)
  | nonpos {D t} (hD : D ≤ 0) (ht : 0 ≤ t) : Charges s f D t
  | add {D E t u} : Charges s f D t → Charges s f E u → Charges s f (D + E) (t + u)
  | smul {D t} {q : ℚ} : Charges s f D t → 0 ≤ q → Charges s f (q • D) (↑q * t)

namespace Cost

/-- Dominance at given nonnegative tolerance. -/
def Covers (c : Cost R) (f : R ⟶ S) (D : Trop k S) (t : ℝ) : Prop :=
  0 ≤ t ∧ Charges c.entries f D (c.bound * t)

end Cost

variable {s s' : Set (R × ℝ)} {f : R ⟶ S} {f' : R' ⟶ S'}
  {D E : Trop k S} {t u : ℝ} {q : ℚ}

namespace Charges

theorem mono (h : Charges s f D t) (hs : s ⊆ s') : Charges s' f D t := by
  induction h with
  | pair ha hb hu he hv eqn => exact .pair (hs ha) (hs hb) hu he hv eqn
  | nonpos hD ht => exact .nonpos hD ht
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | smul _ hq ih => exact .smul ih hq

theorem le (h : Charges s f D t) (hE : E ≤ D) (hu : t ≤ u) : Charges s f E u := by
  rw [← sub_add_cancel E D, ← sub_add_cancel u t]
  exact .add (.nonpos (sub_nonpos.mpr hE) (sub_nonneg.mpr hu)) h

theorem zero : Charges s f 0 0 := .nonpos le_rfl le_rfl

theorem map (h : Charges s f D t) (g : R ⟶ R') (j : S ⟶ S') (comm : f ≫ j = g ≫ f') :
    Charges (Cost.push g '' s) f' (Trop.map j.hom D) t := by
  have com x : j.hom (f x) = f' (g x) := congrArg (fun z : R ⟶ S' => z x) comm
  induction h with
  | @pair a b p ha hb hu e he v hv eqn =>
    rw [Trop.map_pair]
    refine .pair (a := g a) (b := g b) ?_ ?_ ?_ he (hv.map j.hom) ?_
    · exact ⟨_, ha, rfl⟩
    · exact ⟨_, hb, rfl⟩
    · rw [← com]; exact hu.map _
    · rw [← com, ← com, eqn, map_mul, map_pow]
  | nonpos hD ht =>
    exact .nonpos (by simpa only [map_zero] using Trop.map_mono j.hom hD) ht
  | add _ _ ih₁ ih₂ => rw [map_add]; exact .add ih₁ ih₂
  | smul _ hq ih => rw [map_smul]; exact .smul ih hq

theorem sum {ι : Type*} {I : Finset ι} {D : ι → Trop k S} {t : ι → ℝ}
    (h : ∀ i ∈ I, Charges s f (D i) (t i)) :
    Charges s f (∑ i ∈ I, D i) (∑ i ∈ I, t i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact .add (h _ (Finset.mem_insert_self ..)) (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))

end Charges

namespace Cost.Covers

variable {c c' : Cost R}

theorem mono (h : c.Covers f D t) (hc : c ≤ c') : c'.Covers f D t :=
  ⟨h.1, (h.2.mono hc.1).le le_rfl (mul_le_mul_of_nonneg_right hc.2 h.1)⟩

theorem le (h : c.Covers f D t) (hE : E ≤ D) (hu : t ≤ u) : c.Covers f E u :=
  ⟨h.1.trans hu, h.2.le hE (mul_le_mul_of_nonneg_left hu c.nonneg)⟩

theorem nonpos (hD : D ≤ 0) (ht : 0 ≤ t) : c.Covers f D t :=
  ⟨ht, .nonpos hD (mul_nonneg c.nonneg ht)⟩

theorem zero : c.Covers f 0 0 := nonpos le_rfl le_rfl

theorem add (h : c.Covers f D t) (h' : c.Covers f E u) : c.Covers f (D + E) (t + u) :=
  ⟨add_nonneg h.1 h'.1, by rw [mul_add]; exact h.2.add h'.2⟩

theorem smul (h : c.Covers f D t) (hq : 0 ≤ q) : c.Covers f (q • D) (↑q * t) :=
  ⟨mul_nonneg (by exact_mod_cast hq) h.1, by rw [mul_left_comm]; exact h.2.smul hq⟩

theorem map (h : c.Covers f D t) (g : R ⟶ R') (j : S ⟶ S') (comm : f ≫ j = g ≫ f') :
    (c.map g).Covers f' (Trop.map j.hom D) t := ⟨h.1, h.2.map g j comm⟩

theorem post (h : c.Covers f D t) (j : S ⟶ S') :
    c.Covers (f ≫ j) (Trop.map j.hom D) t := by
  rw [← c.map_id]
  exact h.map _ _ rfl

theorem sum {ι : Type*} {I : Finset ι} {D : ι → Trop k S} {t : ι → ℝ}
    (h : ∀ i ∈ I, c.Covers f (D i) (t i)) :
    c.Covers f (∑ i ∈ I, D i) (∑ i ∈ I, t i) :=
  ⟨Finset.sum_nonneg (fun i hi => (h i hi).1),
    by rw [Finset.mul_sum]; exact Charges.sum fun i hi => (h i hi).2⟩

end Cost.Covers
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
