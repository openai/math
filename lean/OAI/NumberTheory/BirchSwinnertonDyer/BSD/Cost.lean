module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Affordable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Price in cost categories

Also the elementary bridge from (scaled) weights.
-/
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Real BSD.Bound BSD.P3.Vol
open scoped ENNReal
namespace BSD.P5
noncomputable section

variable {ι C : Type*} [Category* C] [Preadditive C]

section Cost
variable [CostCat C]

instance (priority := low) : Price C where
  price f s b := 0 ≤ b ∧ ocost f s ≤ ENNReal.ofReal b
  price_id X := ⟨le_rfl, by simp [ocost_id X le_rfl]⟩
  price_zero s := ⟨le_rfl, by simp⟩
  price_mono h le le' := ⟨h.1.trans le', (ocost_mono _ le).trans <|
    h.2.trans (ENNReal.ofReal_le_ofReal le')⟩
  price_neg h := ⟨h.1, by rw [ocost_neg]; exact h.2⟩
  price_comp h k := ⟨add_nonneg h.1 k.1, by
    rw [ENNReal.ofReal_add h.1 k.1]
    exact (ocost_comp _ _ _ _).trans (add_le_add h.2 k.2)⟩
  price_add h k b := ⟨add_nonneg h.1 k.1, by
    rw [ENNReal.ofReal_add h.1 k.1]
    exact (ocost_add _ _ b).trans (add_le_add h.2 k.2)⟩

theorem price_iff_ocost {X Y : C} {f : X ⟶ Y} {s b} :
    price f s b ↔ 0 ≤ b ∧ ocost f s ≤ ENNReal.ofReal b := Iff.rfl

variable {X Y : ι → C} {T v t w : ι → ℝ} {R : Rate} {F : ∀ i, X i ⟶ Y i}

theorem affordable_iff_ocost : Affordable R T F ↔
    ∀ M : ℝ, ∃ s, R.Allows T s ∧
      ∀ i, ocost (F i) (s i) ≤ ENNReal.ofReal (exp (-M * pace (T i))) := by
  simp [Affordable, price_iff_ocost, (exp_pos _).le]

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ScaledWeight.affordable
    (h : ScaledWeight v t w F)
    (h₁ : Lin T (fun i => scale (t i))) (h₂ : Lin (fun i => scale (t i)) T)
    (hv : ∃ A, ∀ i, |v i| ≤ A) (hw : R.Allows T w) :
    Affordable R T F := by
  obtain ⟨P,h⟩ := h
  obtain ⟨B,hB,hT⟩ := h₂.pace_bound
  obtain ⟨A,hA⟩ := hv
  refine affordable_iff_ocost.mpr (fun M => ?_)
  let b := |M| * B * 2 + 1
  have hb : 1 ≤ b := le_add_of_nonneg_left (by positivity)
  refine ⟨_, hw.add (.of_lin (h₁.mul_const (P (A+b)))), fun i => ?_⟩
  refine le_trans (ocost_mono _ ?_) (le_trans (h i b hb)
    (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)))
  · show _ ≤ w i + _
    gcongr
    exact hA i
  · have hs : pace (scale (t i)) ≤ 2 * scale (t i) := by
      rw [pace, abs_of_pos (scale_pos _)]
      linarith [one_le_scale (t i)]
    rw [neg_mul,neg_le_neg_iff]
    calc
      _ ≤ |M| * (B * pace (scale (t i))) := by
        gcongr
        exact le_abs_self _
        exact hT i
      _ ≤ |M| * (B * (2 * scale (t i))) := by gcongr
      _ ≤ _ := by unfold b; linarith [scale_pos (t i)]

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ScaledWeight.cheap
    (h : ScaledWeight v t (fun _ => 0) F) (hv : ∃ A, ∀ i, |v i| ≤ A) :
    Cheap (fun i => scale (t i)) F :=
  h.affordable (.refl _) (.refl _) hv (.const _ _ _)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ScaledWeight.mildWeight
    (h : Weight v w F) (hv : Poly T v) (hw : Poly T w) :
    Mild T F := by
  obtain ⟨P,h⟩ := weight_iff.mp h
  refine affordable_iff_ocost.mpr (fun M => ?_)
  let b i := |M| * pace (T i) + 1
  have hb : Lin T b := ((lin_pace T).const_mul _).add (.const _ _)
  refine ⟨_,hw.add ((hv.abs.add hb.poly).growth P), fun i => ?_⟩
  refine (h i (b i) (le_add_of_nonneg_left (by positivity))).trans
    (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
  rw [neg_mul,neg_le_neg_iff]
  exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self M) (pace_pos _).le)
    (le_add_of_nonneg_right zero_le_one)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ScaledWeight.mild
    (h : Weight v (fun _ => 0) F) (hv : Poly T v) :
    Mild T F :=
  h.mildWeight hv (.const _ _)

variable {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]

theorem price_smul {X Y : C} {f : X ⟶ Y} {s t b} (h : price f s b)
    (a : 𝕜) (ha : ‖a‖ * exp s ≤ exp t) : price (a • f) t b :=
  ⟨h.1,(ocost_smul _ _ ha).trans h.2⟩

theorem Affordable.smul_log (h : Affordable R T F)
    {a : ι → 𝕜} {r : ι → ℝ} (hr : R.Allows T r) (ha : ∀ i, ‖a i‖ ≤ exp (r i)) :
    Affordable R T (fun i => a i • F i) := by
  intro M
  obtain ⟨s,hs,g⟩ := h M
  exact ⟨_,hr.add hs,fun i => price_smul (g i) _ (by rw [exp_add]; gcongr; exact ha _)⟩

theorem Affordable.smul (h : Affordable R T F)
    {a : ι → 𝕜} (ha : ExpLin T (fun i => ‖a i‖)) :
    Affordable R T (fun i => a i • F i) :=
  h.smul_log (.of_lin ha.ell) (by intro i; simp)

end Cost

section Pullback
variable {D : Type*} [Category* D] [Preadditive D] [Price D]

/-- Pullback of prices by an additive functor. All estimates (`price`, `Affordable`,
`CanShrink`) are then by definition the estimates in the target. -/
@[instance_reducible] def Price.pull (Φ : C ⥤ D) [Φ.Additive] : Price C where
  price f := price (Φ.map f)
  price_id X := by rw [Φ.map_id]; exact price_id _
  price_zero s := by rw [Φ.map_zero]; exact price_zero _
  price_mono h le le' := price_mono h le le'
  price_neg h := by rw [Φ.map_neg]; exact price_neg h
  price_comp h k := by rw [Φ.map_comp]; exact price_comp h k
  price_add h k b := by rw [Φ.map_add]; exact price_add h k b

end Pullback

end
end BSD.P5

namespace BSD.P5
noncomputable section
variable {ι κ C : Type*} [Category* C] [Preadditive C]

section
variable [Price C] {X Y Z : ι → C} {u T : ι → ℝ} {F G : ∀ i, X i ⟶ Y i}

/-- Ordinary (unscaled) price=tameness on the archimedean part.
Unlike `Mild`, this requires uniformity over tolerances with polynomial bounds. -/
def Ordinary (u : ι → ℝ) (F : ∀ i, X i ⟶ Y i) : Prop :=
  ∃ P : Growth, ∀ i (h : ℝ), 1 ≤ h →
    price (F i) (P (|u i| + h)) (exp (-h))

theorem Ordinary.reindex (h : Ordinary u F) (r : κ → ι) :
    Ordinary (fun j => u (r j)) (fun j => F (r j)) := by
  obtain ⟨P,h⟩ := h
  exact ⟨P,fun _ => h _⟩

theorem Ordinary.mild (h : Ordinary u F) (le : Poly T u) : Mild T F := by
  obtain ⟨P,h⟩ := h
  intro M
  let b i := 1 + |M| * pace (T i)
  have hb : Lin T b := (Lin.const _ _).add ((lin_pace _).const_mul _)
  refine ⟨_,(le.abs.add hb.poly).growth P, fun i => ?_⟩
  refine price_mono (h i (b i) (le_add_of_nonneg_right (by positivity))) le_rfl
    (exp_le_exp.mpr ?_)
  rw [neg_mul,neg_le_neg_iff]
  exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self M) (pace_pos _).le)
    (le_add_of_nonneg_left zero_le_one)

def padded (u : ι → ℝ) (p : ι × ℝ) := |u p.1| + |p.2|

theorem lin_padded (u : ι → ℝ) : Lin (padded u) (fun p => u p.1) :=
  (Lin.refl (padded u)).of_le' (fun _ => le_add_of_nonneg_right (abs_nonneg _))

theorem ordinary_iff_pad : Ordinary u F ↔ Mild (padded u) (fun p => F p.1) := by
  constructor
  · intro h
    exact (h.reindex Prod.fst).mild (lin_padded u).poly
  · intro h
    obtain ⟨s, ⟨P,hP⟩, hs⟩ := h 1
    refine ⟨P,fun i t ht => price_mono (hs (i,t)) ?_ ?_⟩
    · have eq : |padded u (i,t)| = |u i| + t := by
        rw [padded, abs_of_nonneg (by positivity), abs_of_pos (show 0 < (i,t).2 by dsimp; linarith)]
      rw [← eq]
      exact (le_abs_self _).trans (hP _)
    · rw [exp_le_exp, neg_mul, neg_le_neg_iff, one_mul, pace]
      refine (le_abs_self _).trans (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _)

theorem Ordinary.mono (h : Ordinary u F) (le : Poly T u) : Ordinary T F :=
  ordinary_iff_pad.mpr ((h.reindex Prod.fst).mild
    ((lin_padded T).poly.trans (le.comp _)))

/-- Check ordinary prices by padding a larger parameter. -/
theorem ordinary_iff_pad_poly (h₁ : Poly u T) (h₂ : Poly T u) :
    Ordinary u F ↔ Mild (padded T) (fun p => F p.1) := by
  rw [←ordinary_iff_pad]
  exact ⟨fun h => h.mono h₂,fun h => h.mono h₁⟩

/-- Often used before padding to include matrix dimensions or total term counts. -/
def inflate (u g : ι → ℝ) (i : ι) := |u i| + ell (g i)

theorem lin_inflate (u g : ι → ℝ) : Lin (inflate u g) u :=
  (Lin.refl _).of_le' (fun _ => le_add_of_nonneg_right (ell_nonneg _))

theorem inflate_expLin (u g : ι → ℝ) : ExpLin (inflate u g) g := by
  refine (Lin.refl (inflate u g)).of_le' (fun i => ?_)
  rw [abs_of_nonneg (ell_nonneg _)]
  apply le_add_of_nonneg_left (abs_nonneg _)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Moderate.poly_inflate {g : ι → ℝ} (h : Moderate u g) :
    Poly u (inflate u g) :=
  (Poly.refl _).abs.add h

theorem Ordinary.zero : Ordinary u (fun i => (0 : X i ⟶ Y i)) :=
  ordinary_iff_pad.mpr Affordable.zero

theorem Ordinary.id (X : ι → C) : Ordinary u (fun i => 𝟙 (X i)) :=
  ordinary_iff_pad.mpr (Affordable.id _)

theorem Ordinary.add (h : Ordinary u F) (k : Ordinary u G) :
    Ordinary u (fun i => F i + G i) :=
  ordinary_iff_pad.mpr ((ordinary_iff_pad.mp h).add (ordinary_iff_pad.mp k))

theorem Ordinary.neg (h : Ordinary u F) : Ordinary u (fun i => -F i) :=
  ordinary_iff_pad.mpr (ordinary_iff_pad.mp h).neg

theorem Ordinary.comp {G : ∀ i, Y i ⟶ Z i} (h : Ordinary u F) (k : Ordinary u G) :
    Ordinary u (fun i => F i ≫ G i) :=
  ordinary_iff_pad.mpr ((ordinary_iff_pad.mp h).comp (ordinary_iff_pad.mp k))

theorem Ordinary.sum {K : ι → Type*} [∀ i, Fintype (K i)] {F : ∀ i, K i → (X i ⟶ Y i)}
    (hc : Moderate u (fun i => (Fintype.card (K i) : ℝ)))
    (h : Ordinary (fun p : Sigma K => u p.1) (fun p => F p.1 p.2)) :
    Ordinary u (fun i => ∑ j, F i j) := by
  let n i := (Fintype.card (K i) : ℝ)
  let T := padded (inflate u n)
  have ht : Lin T (fun i => u i.1) :=
    (lin_padded _).trans ((lin_inflate u n).comp _)
  rw [ordinary_iff_pad_poly hc.poly_inflate (lin_inflate _ _).poly]
  refine Affordable.sum (F:=fun i : ι × ℝ => F i.1) ?_ ?_
  · exact ((inflate_expLin u n).comp Prod.fst).mono (lin_padded _)
  · let r (p : Σ i : ι × ℝ, K i.1) : Sigma K := ⟨p.1.1,p.2⟩
    exact (h.reindex r).mild (ht.poly.comp Sigma.fst)

theorem price_zsmul_id (X : C) (n : ℤ) :
    price (n • 𝟙 X) (ell n) 0 := by
  have h (k : ℕ) : price (k • 𝟙 X) (ell k) 0 := by
    simpa using price_sum_uniform (F:=fun _ : Fin k => 𝟙 X) (S:=Finset.univ)
      (fun _ _ => price_id _)
  rcases n with k|k
  · simpa using h k
  · change price ((-((k+1 : ℕ) : ℤ)) • _) (ell ((-((k+1 : ℕ) : ℤ) : ℤ) : ℝ)) _
    simpa only [neg_smul,natCast_zsmul, Int.cast_neg, Int.cast_natCast, ell_neg] using
      price_neg (h (k+1))

theorem price_zsmul {X Y : C} {f : X ⟶ Y} {s b} (h : price f s b) (n : ℤ) :
    price (n • f) (s + ell n) b := by
  simpa using price_comp h (price_zsmul_id Y n)

theorem Affordable.zsmul {R : Rate} (h : Affordable R T F)
    {n : ι → ℤ} (hn : ExpLin T (fun i => (n i : ℝ))) :
    Affordable R T (fun i => n i • F i) := by
  intro M
  obtain ⟨s,k,b⟩ := h M
  exact ⟨_,k.add (.of_lin hn.ell),fun i => price_zsmul (b i) _⟩

end

theorem ordinary_iff_weight [CostCat C] {X Y : ι → C} {u : ι → ℝ} {F : ∀ i, X i ⟶ Y i} :
    Ordinary u F ↔ Weight u (fun _ => 0) F := by
  simp [Ordinary,price_iff_ocost,(exp_pos _).le, weight_iff]

end
end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
