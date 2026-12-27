module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Safe


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped Classical

variable {d : Type}
variable {C : Type*} [Category* C] [Abelian C] [Linear ℚ C]

namespace Test

/-- Copies for a test. Only need split coordinates, not joint extensionality. -/
structure Ports (T : Test d) (X : C) where
  N : C
  pn : T.n → (N ⟶ X)
  in_ : T.n → (X ⟶ N)
  np (j k) : in_ j ≫ pn k = if j = k then 𝟙 X else 0
  M : C
  pm : T.m → (M ⟶ X)
  im : T.m → (X ⟶ M)
  mp (j k) : im j ≫ pm k = if j = k then 𝟙 X else 0

def standard (T : Test d) (X : C) : T.Ports X where
  N := ⨁ fun _ : T.n => X
  pn := biproduct.π _
  in_ := biproduct.ι _
  np j k := by by_cases h : j = k <;> simp [h]
  M := ⨁ fun _ : T.m => X
  pm := biproduct.π _
  im := biproduct.ι _
  mp j k := by by_cases h : j = k <;> simp [h]

namespace Ports

variable {T : Test d} {X Y Z : C} (P : T.Ports X)

def row (i : T.I) : P.N ⟶ P.M :=
  ∑ z : T.n × T.m, T.s (i,z) • (P.pn z.1 ≫ P.im z.2)

def w (j : T.I) : P.N ⟶ P.M :=
  (T.t j)⁻¹ • P.row j

def diff (j i : T.I) := P.row i - T.t i • P.w j

def denom (j : T.I) (U : Subobject P.N) : Subobject P.M :=
  Finset.univ.sup fun i => U.push (P.diff j i)

/-- The rank gap: the length gained on adding the distinguished image. -/
def gap [Length C] (j : T.I) (U : Subobject P.N) : ℝ :=
  dirDist (U.push (P.w j)) (P.denom j U)

/-! ## Relation with factorizations -/

theorem factors_iff (g : Y ⟶ Z) :
    T.Factors X g ↔ ∃ (a : Y ⟶ P.N) (b : P.M ⟶ Z),
      ∀ i, T.t i • g = a ≫ P.row i ≫ b := by
  have eq (a : Y ⟶ P.N) (b : P.M ⟶ Z) (i : T.I) :
      a ≫ P.row i ≫ b =
        ∑ z : T.n × T.m, T.s (i,z) • ((a ≫ P.pn z.1) ≫ P.im z.2 ≫ b) := by
    simp [row, Preadditive.sum_comp, Preadditive.comp_sum]
  constructor
  · rintro ⟨u,v,h⟩
    let a := ∑ j, u j ≫ P.in_ j
    let b := ∑ k, P.pm k ≫ v k
    have ua j : a ≫ P.pn j = u j := by simp [a, Preadditive.sum_comp, P.np, apply_ite]
    have vb k : P.im k ≫ b = v k := by
      simp [b, Preadditive.comp_sum, ← Category.assoc, P.mp, ite_comp]
    exact ⟨a,b,fun i => by simp only [eq, ua, vb, h]⟩
  · rintro ⟨a,b,h⟩
    exact ⟨fun j => a ≫ P.pn j, fun k => P.im k ≫ b, fun i => (h i).trans (eq a b i)⟩

variable [Length C]

theorem attain (j : T.I) (U : Subobject P.N) :
    ∃ (Y Z : C) (g : Y ⟶ Z), T.Factors X g ∧ rk g = P.gap j U := by
  let b := (P.denom j U).proj
  refine ⟨_, _, (U.arrow ≫ P.w j) ≫ b, (P.factors_iff _).mpr ⟨U.arrow,b,fun i => ?_⟩, ?_⟩
  · have e : (U.arrow ≫ P.diff j i) ≫ b = 0 := by
      rw [← Subobject.image_le_kernel_iff, Subobject.kernel_proj]
      exact Finset.le_sup (f := fun i => U.push (P.diff j i)) (Finset.mem_univ i)
    apply Eq.symm
    apply sub_eq_zero.mp
    simpa [diff] using e
  · rw [rk_comp_eq_dirDist, Subobject.kernel_proj]
    rfl

theorem bound {g : Y ⟶ Z} (h : T.Factors X g) {j : T.I} (hj : T.t j ≠ 0) :
    ∃ U, rk g ≤ P.gap j U := by
  obtain ⟨a,b,e⟩ := (P.factors_iff _).mp h
  have hg : (a ≫ P.w j) ≫ b = g := by simp [w, ← e, hj]
  refine ⟨imageSubobject a, ?_⟩
  rw [← hg, rk_comp_eq_dirDist, Subobject.image_comp]
  refine dirDist_mono le_rfl (Finset.sup_le fun i _ => ?_)
  rw [← Subobject.image_comp, Subobject.image_le_kernel_iff]
  rw [Category.assoc] at hg
  simp [diff, ← e, hg]

end Ports
end Test

variable {p : SVal d}

section
variable [Length C] {X : C}

/-- Safe implies all cut bounds. -/
theorem Safe.criterion (h : Safe p X) {T : Test d} (P : T.Ports X) (j : T.I) (U : Subobject P.N) :
    T.price p * P.gap j U ≤ T.budget p * len X := by
  obtain ⟨_,_,g,hg,e⟩ := P.attain j U
  rw [← e]
  exact h _ g hg

/-- It suffices to check the rank criterion, even excluding zero
tests (empty legs included in this exclusion). -/
theorem Safe.of_criterion (hp : Scalar p)
    (h : ∀ (T : Test d) (j : T.I), T.t j ≠ 0 → T.s ≠ 0 →
      ∃ P : T.Ports X, ∀ U, T.price p * P.gap j U ≤ T.budget p * len X) :
    Safe p X := by
  intro T Y Z g hg
  have rhs : 0 ≤ T.budget p * len X := mul_nonneg (hp.nonneg ..) (len_nonneg _)
  by_cases ht : T.t = 0
  · rw [Test.price, ht, hp.zero, zero_mul]
    exact rhs
  obtain ⟨j,hj⟩ : ∃ j, T.t j ≠ 0 := by simpa [funext_iff] using ht
  by_cases hs : T.s = 0
  · obtain ⟨_,_,e⟩ := hg
    have : g = 0 := by simpa [hs,hj] using e j
    rw [this, rk_zero, mul_zero]
    exact rhs
  obtain ⟨P,hP⟩ := h T j hj hs
  obtain ⟨U,hu⟩ := P.bound hg hj
  exact (mul_le_mul_of_nonneg_left hu (hp.nonneg ..)).trans (hP _)

end

/-! ## Passage through exact functors -/

variable {D : Type*} [Category* D] [Abelian D] [Linear ℚ D]

namespace Test.Ports

variable {T : Test d} {X : C} (P : T.Ports X) (F : C ⥤ D)
variable [PreservesFiniteLimits F]

local instance add_inst : F.Additive := F.additive_of_preserves_binary_products

abbrev map : T.Ports (F.obj X) where
  N := F.obj P.N
  M := F.obj P.M
  pn j := F.map (P.pn j)
  pm j := F.map (P.pm j)
  in_ j := F.map (P.in_ j)
  im j := F.map (P.im j)
  np j k := by rw [← F.map_comp, P.np]; split <;> simp
  mp j k := by rw [← F.map_comp, P.mp]; split <;> simp

theorem map_row (i) : (P.map F).row i = F.map (P.row i) := by
  simp [row, map]

theorem map_w (j) : (P.map F).w j = F.map (P.w j) := by
  simp [w, map_row]

theorem map_diff (j i) : (P.map F).diff j i = F.map (P.diff j i) := by
  simp [diff, map_row, map_w]

variable [PreservesFiniteColimits F]

theorem map_denom (j) (U : Subobject P.N) :
    (P.map F).denom j (U.fmap F) = (P.denom j U).fmap F := by
  simp [denom, map_diff, Subobject.fmap_finset_sup, Subobject.fmap_push]

variable [Length D]

omit [Abelian C] [Linear ℚ C] [Linear ℚ D] [PreservesFiniteColimits F] in
private theorem size_fmap {X : C} (S : Subobject X) :
    size (S.fmap F) = len (F.obj S) := by rw [Subobject.fmap_eq_mk,size_mk]

theorem map_gap (j) (U : Subobject P.N) :
    (P.map F).gap j (U.fmap F) =
      len (F.obj (U.push (P.w j))) -
        len (F.obj ((U.push (P.w j) ⊓ P.denom j U : Subobject P.M))) := by
  rw [gap, map_w, map_denom, ← Subobject.fmap_push,
    dirDist, ← Subobject.fmap_inf, size_fmap, size_fmap]

end Test.Ports


open Filter Topology

/-- Permanence in a rank limit. We present the limit abstractly:
a category C of representing families, evaluation functors, and
an exact functor surjective on cuts. This is in particular
applicable to the Serre quotient used for rank ultralimits.
-/
theorem Safe.of_limit
    [Length D] (Q : C ⥤ D) [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    {ι : Type*} {E : ι → Type*} [∀ i, Category* (E i)] [∀ i, Abelian (E i)]
    [∀ i, Linear ℚ (E i)] [∀ i, Length (E i)]
    (F : ∀ i, C ⥤ E i) [∀ i, PreservesFiniteLimits (F i)] [∀ i, PreservesFiniteColimits (F i)]
    (l : Filter ι) [l.NeBot]
    (hQ : ∀ A, Function.Surjective (Subobject.fmap (X := A) Q))
    (w : ι → ℝ) (hw : ∀ᶠ i in l, 0 ≤ w i)
    (hlen : ∀ A, Tendsto (fun i => w i * len ((F i).obj A)) l (𝓝 (len (Q.obj A))))
    (pi : ι → SVal d) (hp : Scalar p)
    (t : ∀ {I} (G : Format (Point d) I) (a : I → ℚ),
      Tendsto (fun i => pi i G a) l (𝓝 (p G a)))
    (X : C) (h : ∀ᶠ i in l, Safe (pi i) ((F i).obj X)) : Safe p (Q.obj X) := by
  apply Safe.of_criterion hp
  intro T j _ _
  let P := T.standard X
  refine ⟨P.map Q, fun U => ?_⟩
  obtain ⟨V,rfl⟩ := hQ _ U
  rw [P.map_gap]
  refine le_of_tendsto_of_tendsto ((t _ _).mul ((hlen _).sub (hlen _))) ((t _ _).mul (hlen _)) ?_
  filter_upwards [hw,h] with i hw hi
  have h' := hi.criterion (P.map (F i)) j (V.fmap (F i))
  rw [P.map_gap] at h'
  rw [← mul_sub, mul_left_comm _ (w i), mul_left_comm _ (w i)]
  exact mul_le_mul_of_nonneg_left h' hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss
