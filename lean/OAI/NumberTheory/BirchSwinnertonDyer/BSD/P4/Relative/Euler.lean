module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Mask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LES
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.CategoryTheory.Abelian.Refinements
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Cancellation

/-!
# Projected Euler characteristics

For an LES ladder from a sequence to itself consisting of idempotents, we prove additivity
of the Euler number on projected images. We package this absolute alternating sum condition
as a predicate `HasEuler` on an endomorphism family.

`Tracks` = projected Euler characteristic of (realized) paired-complex cohomology.
`Tracks.of_pivot` uses pair cancellation for masked pivots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative

open BSD.SharedCat _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

section

variable {C : Type*} [Category* C] [Abelian C]
variable {M : Type*} [AddCommMonoid M] [PartialOrder M]
  {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Resolution of the middle projected image, assuming projection preserves the kernel. -/
lemma proj_rk (L : Len C M) (h : ExactPair f g) {e : Y ⟶ Y} (he : e ≫ e = e)
    (w : f ≫ e ≫ g = 0) :
    L.rk (f ≫ e) + L.rk (e ≫ g) = L.rk e := by
  have split : image.ι e ≫ factorThruImage e = 𝟙 _ := by
    rw [← cancel_epi (factorThruImage e), ← cancel_mono (image.ι e)]
    simpa
  have hex : ExactPair (f ≫ factorThruImage e) (image.ι e ≫ g) := by
    refine ⟨by simpa, ?_⟩
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro T x hx
    obtain ⟨T', q, hq, y, hy⟩ := h.exact.exact_up_to_refinements (x ≫ image.ι e)
      ((Category.assoc _ _ _).trans hx)
    refine ⟨T', q, hq, y, ?_⟩
    simpa [split] using hy =≫ factorThruImage e
  have := L.rk_add_rk hex.exact
  dsimp at this
  rwa [← L.rk_comp_mono _ (image.ι e), Category.assoc, image.fac,
    ← L.rk_epi_comp (factorThruImage e), image.fac_assoc, ← L.rk_eq_len_image] at this


/-- If an endomorphism exhibits a finite sum retract. -/
lemma proj_sum {ι : Type} [Fintype ι] [DecidableEq ι] (L : Len C M)
    (a : ι → (X ⟶ Y)) (b : ι → (Y ⟶ X))
    (h : ∀ i j, a i ≫ b j = if i = j then 𝟙 _ else 0) :
    L.rk (∑ i, b i ≫ a i) = Fintype.card ι • L X := by
  have inv : (biproduct.desc a) ≫ biproduct.lift b = 𝟙 _ := by
    apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
    by_cases hij : i = j
    · subst j; simpa using h i i
    · simpa [biproduct.ι_π, hij] using h i j
  have : Mono (biproduct.desc a) := mono_of_mono_fac inv
  have : Epi (biproduct.lift b) := epi_of_epi_fac inv
  have eq : biproduct.lift b ≫ biproduct.desc a = ∑ i, b i ≫ a i := biproduct.lift_desc
  rw [← eq, L.rk_comp_mono, L.rk_of_epi, L.len_biproduct]
  simp

end

/-- A convergent Euler sum. -/
structure Alternates (f : ℤ → ℝ≥0∞) (x : ℝ) : Prop where
  finite : ∑' i, f i < ∞
  tsum : (∑' i, (-1) ^ i * (f i).toReal) = x

namespace Alternates

variable {f g : ℤ → ℝ≥0∞} {x y : ℝ}

lemma congr (hf : Alternates f x) (h : ∀ i, f i = g i) : Alternates g x :=
  funext h ▸ hf

lemma unique (hf : Alternates f x) (hg : Alternates f y) : x = y :=
  hf.tsum.symm.trans hg.tsum

lemma lt (hf : Alternates f x) (i : ℤ) : f i < ∞ :=
  ENNReal.lt_top_of_tsum_ne_top hf.finite.ne i

lemma summable (hf : Alternates f x) : Summable (fun i => (-1)^i * (f i).toReal) := by
  refine .of_norm_bounded (ENNReal.summable_toReal hf.finite.ne) (fun i => ?_)
  simp [Real.norm_eq_abs, abs_mul, abs_zpow]

lemma add (hf : Alternates f x) (hg : Alternates g y) :
    Alternates (fun i => f i + g i) (x + y) := by
  constructor
  · rw [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hf.finite,hg.finite⟩
  · rw [← hf.tsum, ← hg.tsum, ← hf.summable.tsum_add hg.summable]
    exact tsum_congr fun i => by rw [ENNReal.toReal_add (hf.lt i).ne (hg.lt i).ne, mul_add]

lemma of_le (hf : Alternates f x) (h : ∀ i, g i ≤ f i) : ∃ y, Alternates g y :=
  ⟨_,(ENNReal.tsum_le_tsum h).trans_lt hf.finite,rfl⟩

lemma zero : Alternates (fun _ => 0) 0 := ⟨by simp, by simp⟩

lemma nsmul (hf : Alternates f x) (n : ℕ) :
    Alternates (fun i => n • f i) ((n:ℝ) * x) := by
  induction n with
  | zero => simp only [zero_smul, Nat.cast_zero, zero_mul]; exact zero
  | succ n ih =>
    simp only [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact ih.add hf

lemma shift (hf : Alternates f x) : Alternates (fun i => f (i+1)) (-x) := by
  constructor
  · simpa [← (Equiv.addRight (1:ℤ)).tsum_eq f] using hf.finite
  · rw [← hf.tsum, ← tsum_neg]
    conv_rhs => rw [← (Equiv.addRight (1:ℤ)).tsum_eq]
    exact tsum_congr fun i => by simp [zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]

/-- The bookkeeping for a long exact sequence, using rank sums.
We only need to compare the three sums assuming they already converge. -/
lemma les {a b c : ℤ → ℝ≥0∞} {x y z : ℝ}
    (ha : Alternates a x) (hb : Alternates b y) (hc : Alternates c z)
    (p q r : ℤ → ℝ≥0∞)
    (hx : ∀ i, r i + p (i+1) = a (i+1)) (hy : ∀ i, p i + q i = b i)
    (hz : ∀ i, q i + r i = c i) : y = x + z := by
  obtain ⟨u,hu⟩ := hb.of_le (g := p) fun i => by rw [← hy]; exact le_self_add
  obtain ⟨v,hv⟩ := hb.of_le (g := q) fun i => by rw [← hy]; exact le_add_self
  obtain ⟨w,hw⟩ := hc.of_le (g := r) fun i => by rw [← hz]; exact le_add_self
  have xm := ha.shift.unique ((hw.add hu.shift).congr hx)
  rw [hb.unique ((hu.add hv).congr hy), hc.unique ((hv.add hw).congr hz),
    ← neg_neg x, xm]
  abel

end Alternates

section
variable {C : Type*} [Category* C] [Abelian C]
variable {L : Len C ℝ≥0∞} {X Y Z : ℤ → C}

/-- Euler characteristic of projected images. -/
def HasEuler (L : Len C ℝ≥0∞) (a : ∀ i, X i ⟶ X i) :=
  Alternates (fun i => L.rk (a i))

namespace HasEuler

variable {a : ∀ i, X i ⟶ X i} {b : ∀ i, Y i ⟶ Y i} {c : ∀ i, Z i ⟶ Z i}
variable {x y z : ℝ}

lemma iso (h : HasEuler L a x) (e : ∀ i, X i ≅ Y i)
    (he : ∀ i, a i ≫ (e i).hom = (e i).hom ≫ b i) : HasEuler L b x :=
  h.congr fun i => by
    rw [← L.rk_comp_mono (a i) (e i).hom, he, L.rk_epi_comp]

lemma zero (h : ∀ i, a i = 0) : HasEuler L a 0 :=
  Alternates.zero.congr fun i => by rw [h, Len.rk_zero]

lemma of_single (j : ℤ) (hj : L.rk (a j) < ∞) (h : ∀ i, i ≠ j → a i = 0) :
    HasEuler L a ((-1)^j * (L.rk (a j)).toReal) := by
  constructor
  · rw [tsum_eq_single j (fun i hij => by rw [h i hij, Len.rk_zero])]
    exact hj
  · exact tsum_eq_single j fun i hij => by simp [h i hij]

lemma multiple (h : HasEuler L (fun i => 𝟙 (X i)) x) (n : ℕ)
    (σ : ∀ i, Fin n → (X i ⟶ Y i)) (π : ∀ i, Fin n → (Y i ⟶ X i))
    (hσ : ∀ i j k, σ i j ≫ π i k = if j = k then 𝟙 _ else 0)
    (hπ : ∀ i, ∑ j, π i j ≫ σ i j = b i) : HasEuler L b ((n:ℝ) * x) :=
  (h.nsmul n).congr fun i => by
    rw [L.rk_id, ← hπ, proj_sum L _ _ (hσ i), Fintype.card_fin]

/-- Additivity for projected Euler characteristics in an intertwining LES. -/
lemma les {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
    (ha : HasEuler L a x) (hb : HasEuler L b y) (hc : HasEuler L c z)
    (ha₂ : ∀ i, a i ≫ a i = a i) (hb₂ : ∀ i, b i ≫ b i = b i)
    (hc₂ : ∀ i, c i ≫ c i = c i) (s : LES f g) (hs : s.Ladder s a b c) :
    y = x + z := by
  refine Alternates.les ha hb hc (fun i => L.rk (a i ≫ f i)) (fun i => L.rk (b i ≫ g i))
    (fun i => L.rk (c i ≫ s.δ i)) (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · rw [hs.comm₃]
    exact proj_rk L (s.exact₁ i) (ha₂ _) (by rw [hs.comm₁, (s.exact₁ i).zero_assoc, zero_comp])
  · rw [hs.comm₁]
    exact proj_rk L (s.exact₂ i) (hb₂ _) (by rw [hs.comm₂, (s.exact₂ i).zero_assoc, zero_comp])
  · rw [hs.comm₂]
    exact proj_rk L (s.exact₃ i) (hc₂ _) (by rw [hs.comm₃, (s.exact₃ i).zero_assoc, zero_comp])

end HasEuler

end

open BSD.P3.Paired HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C]
variable {D : Type*} [Category* D] [Abelian D]


/-- Realized cohomology. -/
@[instance_reducible] def readH (F : C ⥤ D) [F.Additive] (i : ℤ) : Pair C ℤ ⥤ D :=
  Pair.mapFunctor ℤ F ⋙ Pair.complexFunctor D ℤ ⋙ homologyFunctor D _ i

instance (F : C ⥤ D) [F.Additive] (i : ℤ) : (readH F i).Additive := by
  unfold readH; infer_instance

/-- Realized projected Euler sum. -/
def Tracks (F : C ⥤ D) [F.Additive] (L : Len D ℝ≥0∞)
    {Q : Pair C ℤ} (b : Q ⟶ Q) (x : ℝ) :=
  HasEuler L (fun i => (readH F i).map b) x

namespace Tracks

open P3.Jensen

variable {F : C ⥤ D} [F.Additive] {L : Len D ℝ≥0∞}
  {Q : Pair C ℤ} {b : Q ⟶ Q} {x : ℝ}

/-- Pair cancellation on a mask realizes projected cohomology of the original. -/
lemma of_pivot (hb : b ≫ b = b) (a : ℤ → ℝ≥0∞) (ha : ∑' i, a i < ∞)
    (hx : (∑' i, (-1) ^ (i+1) * (a i).toReal) = x)
    (hp : ∀ i, let p := (((Q.mask b hb).map F).blocks.p i)
               Mono p ∧ L (cokernel p) = a i) :
    Tracks F L b x := by
  let K := (Q.mask b hb).map F
  have e : a = fun i => L (cokernel (K.blocks.p i)) := funext fun i => (hp i).2.symm
  rw [e] at ha hx
  have m (i) : Mono (K.blocks.p i) := (hp i).1
  have h : Alternates (fun i => L (K.complex.homology i)) x :=
    ⟨(tsum_le_pivot K L m).trans_lt ha, (euler K L m ha).trans hx⟩
  refine h.congr fun i => ?_
  rw [L.rk_eq_len_image]
  exact L.len_iso (Q.maskImageIso b hb F (std _) (std _) i)

lemma of_vanishing (h : ∀ i, IsZero ((readH F i).obj Q)) : Tracks F L b 0 :=
  HasEuler.zero (fun i => (h i).eq_of_src _ _)

end Tracks

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative
