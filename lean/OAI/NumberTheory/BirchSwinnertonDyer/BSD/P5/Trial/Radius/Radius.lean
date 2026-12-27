module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cost

/-!
# Radius estimates

Equivalence of pointwise and family estimates we use throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.CategoryTheory CategoryTheory Real BSD.Bound BSD.SharedCat
open scoped ENNReal

variable {r : Rate}

namespace Radius

def add (R S : Radius r) : Radius r where
  fee v t := R.fee v t + S.fee v t
  nonneg v t := add_nonneg (R.nonneg v t) (S.nonneg v t)
  mono v _ _ ht := add_le_add (R.mono v ht) (S.mono v ht)
  poly := by
    obtain ⟨P,hP⟩ := R.poly
    obtain ⟨Q,hQ⟩ := S.poly
    exact ⟨P + Q, fun v t => add_le_add (hP v t) (hQ v t)⟩
  rays M := (R.rays M).add (S.rays M)

theorem le_add (R S : Radius r) : R.fee ≤ (R.add S).fee :=
  fun v t => le_add_of_nonneg_right (S.nonneg v t)

theorem le_add' (R S : Radius r) : S.fee ≤ (R.add S).fee :=
  fun v t => le_add_of_nonneg_left (R.nonneg v t)

def allow (R : Radius .lin) (r : Rate) : Radius r :=
  { R with rays := fun M => .of_lin (R.rays M) }

def tame (R : Radius r) : Radius .poly :=
  { R with rays := fun M => (R.rays M).poly }

variable {ι : Type*} {u v t : ι → ℝ}

theorem poly_fee (R : Radius r) (hv : Poly u v) (ht : Poly u t) :
    Poly u (fun i => R.fee (v i) (t i)) := by
  obtain ⟨P,hP⟩ := R.poly
  exact ((hv.abs.add ht.abs).growth P).of_le' fun i => by
    rw [abs_of_nonneg (R.nonneg ..)]; exact hP _ _

theorem rate_fee (R : Radius r) (hv : Lin u v) (ht : Lin v t) :
    r.Allows u (fun i => R.fee (v i) (t i)) := by
  obtain ⟨M,-,hM⟩ := ht
  refine (((R.rays M).comp v).mono hv).of_le fun i => ?_
  rw [abs_of_nonneg (R.nonneg ..)]
  exact (R.mono _ ((le_abs_self _).trans (hM i))).trans (le_abs_self _)

theorem lon : Poly (padded id) (fun p : ℝ × ℝ => p.1) :=
  (lin_padded id).poly

theorem lat : Poly (padded id) (fun p : ℝ × ℝ => p.2) :=
  (Poly.refl _).of_le' fun p => le_add_of_nonneg_left (abs_nonneg p.1)

theorem of_poly {fee : ℝ → ℝ → ℝ}
    (h : Poly (padded id) (fun p => fee p.1 p.2)) :
    ∃ P : Growth, ∀ v t, fee v t ≤ P (|v|+|t|) := by
  obtain ⟨P,hP⟩ := h
  refine ⟨P,fun v t => (le_abs_self _).trans ?_⟩
  simpa [padded, abs_of_nonneg (show 0 ≤ |v|+|t| by positivity)] using hP (v,t)

def fixed (f : ℝ → ℝ) (hn : ∀ v, 0 ≤ f v) (hr : r.Allows id f) : Radius r where
  fee v _ := f v
  nonneg v _ := hn v
  mono _ := monotone_const
  poly := of_poly ((hr.poly.comp Prod.fst).mono lon)
  rays _ := hr

def minCash (r) : Radius r :=
  fixed pace (fun v => (pace_pos v).le) (.of_lin (lin_pace id))

variable {C : Type*} [Category* C] [Preadditive C] [Price C]
variable {X Y : ι → C} {f : ∀ i, X i ⟶ Y i}

theorem affordable (R : Radius r) (h : ∀ i, R.For (v i) (f i)) :
    Affordable r v f :=
  fun M => ⟨_, (R.rays M).comp v, fun i => by rw [neg_mul]; exact h i _⟩

theorem ordinary (R : Radius r) (h : ∀ i, R.For (v i) (f i)) :
    Ordinary v f := by
  obtain ⟨P,hP⟩ := R.poly
  refine ⟨P,fun i t ht => price_mono (h i t) ?_ le_rfl⟩
  simpa [abs_of_nonneg (zero_le_one.trans ht)] using hP (v i) t

/-- The uniform pointwise estimate with radius exists whenever the
associated family is both ordinarily tame and affordable. -/
theorem of_family (ho : Ordinary v f) (ha : Affordable r v f) :
    ∃ R : Radius r, ∀ i, R.For (v i) (f i) := by
  let S (x t : ℝ) : Set ℝ := {b | 0 ≤ b ∧ ∀ i, v i = x → price (f i) b (exp (-t))}
  obtain ⟨P,hP⟩ := ho
  have bound (x t) : P (|x|+pace t) ∈ S x t := by
    refine ⟨P.nonneg _,?_⟩
    rintro i rfl
    have h : t ≤ pace t := (le_abs_self t).trans (le_add_of_nonneg_left zero_le_one)
    exact price_mono (hP i _ (one_le_pace t)) le_rfl (by gcongr)
  have ne (x t) : (S x t).Nonempty := ⟨_,bound _ _⟩
  have bdd (x t) : BddBelow (S x t) := ⟨0,fun _ h => h.1⟩
  let low x t := sInf (S x t)
  have pos (x t) : 0 ≤ low x t := le_csInf (ne ..) (fun _ h => h.1)
  refine ⟨{
    fee := fun x t => low x t + 1
    nonneg := fun x t => add_nonneg (pos ..) zero_le_one
    mono := ?_
    poly := ?_
    rays := ?_ }, ?_⟩

  · intro x s t h
    refine add_le_add (csInf_le_csInf (bdd ..) (ne ..) ?_) le_rfl
    intro b hb
    exact ⟨hb.1, fun i hi => price_mono (hb.2 i hi) le_rfl (by gcongr)⟩
  · apply of_poly
    refine .add ?_ (Poly.const _ _)
    refine ((lon.abs.add ((Poly.const _ 1).add lat.abs)).growth P).of_le' ?_
    intro p
    rw [abs_of_nonneg (pos ..)]
    exact csInf_le (bdd ..) (bound ..)
  · intro M
    obtain ⟨g,hg,gpos,gprice⟩ := ha.envelope M
    refine .add (hg.of_le ?_) (.const ..)
    intro x
    rw [abs_of_nonneg (pos ..), abs_of_nonneg (gpos x)]
    refine csInf_le (bdd ..) ⟨gpos x, ?_⟩
    rintro i rfl
    rw [← neg_mul]
    exact gprice i
  · intro i t
    obtain ⟨_, hb, h⟩ := exists_lt_of_csInf_lt (ne (v i) t) (lt_add_one _)
    exact price_mono (hb.2 i rfl) h.le le_rfl

theorem of_ordinary (ho : Ordinary v f) :
    ∃ R : Radius .poly, ∀ i, R.For (v i) (f i) :=
  of_family ho (ho.mild (Poly.refl _))

end Radius
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
