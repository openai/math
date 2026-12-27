module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Decay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Composition of decaying matrices

In a product of two decaying matrices, the changes of radii at the
intermediate depth cancel, and we have extra decay with the square root
of that depth (in absolute value) for summation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.Depth

universe w

variable {I : Type w} {u c : I → ℝ}

/-- The grading on coordinates given by absolute depth. -/
def Format.depthGrading {S : I → Shape} (h : Format u S) :
    Grading u (fun i => (S i).ι) where
  deg i j := ((S i).d j).natAbs
  finite i := (S i).finite
  moderate := h

@[simp] lemma Format.depthGrading_deg {S : I → Shape} (h : Format u S) (i : I) (j) :
    h.depthGrading.deg i j = ((S i).d j).natAbs := rfl

namespace DecayRate

variable {J : I → Type*}

lemma powGrade_bound (hc : DecayRate u c) (G : Grading u J) {a : ℝ} (ha : 0 < a) :
    Moderate (fun x : Sigma J =>
      |u x.1| + ell (⌊c x.1 * (G.deg x.1 x.2 : ℝ)^a⌋₊ : ℕ))
      (fun x => G.deg x.1 x.2) := by
  let d (x : Sigma J) : ℕ := ⌊c x.1 * (G.deg x.1 x.2 : ℝ)^a⌋₊
  let v (x : Sigma J) := |u x.1| + ell (d x)
  have hu : Poly v (fun x => u x.1) :=
    (Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (ell_nonneg _)
  have hd : Moderate v (fun x => d x) :=
    (Poly.refl _).of_le' fun _ => by
      rw [abs_of_nonneg (ell_nonneg _)]
      exact le_add_of_nonneg_left (abs_nonneg _)
  refine ((((hc.inv.comp Sigma.fst).mono hu).mul
    (hd.add (.const _ 1))).pow ⌈a⁻¹⌉₊).of_le' fun x => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have he : c x.1 * (G.deg x.1 x.2 : ℝ)^a ≤ d x + 1 := (Nat.lt_floor_add_one _).le
  have hb := (le_inv_mul_iff₀ (hc.pos _)).mpr he
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb _)
  rcases Nat.eq_zero_or_pos (G.deg x.1 x.2) with h|h
  · rw [h, Nat.cast_zero]
    positivity
  rw [← Real.rpow_mul_natCast (by positivity)]
  conv_lhs => rw [← Real.rpow_one ((G.deg x.1 x.2) : ℝ)]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h)
  rw [← div_le_iff₀' ha, one_div]
  exact Nat.le_ceil _

/-- Replace a grading by a positive multiple of a power (rounded down). -/
def powGrading (hc : DecayRate u c) (G : Grading u J) {a : ℝ} (ha : 0 < a) :
    Grading u J :=
  G.regrade (fun i j => ⌊c i * (G.deg i j : ℝ)^a⌋₊) (hc.powGrade_bound G ha)

@[simp] lemma powGrading_deg (hc : DecayRate u c) (G : Grading u J) {a : ℝ} (ha : 0 < a) (i : I) (j) :
    (hc.powGrading G ha).deg i j = ⌊c i * (G.deg i j : ℝ)^a⌋₊ :=
  rfl

lemma poly_powGrading (hc : DecayRate u c) (G : Grading u J) {a : ℝ} (ha : 0 < a) :
    Poly (hc.powGrading G ha).param G.param :=
  (hc.powGrading G ha).poly_base.abs.add (hc.powGrade_bound G ha).ell

end DecayRate

variable {C : Type*} [Category* C] {R : Type} [AddCommMonoid R] [SemilatticeSup R]
    [Preadditive C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    {S : WSys.{w} C R} [S.Law]
    {w : I → ℝ} {r : I → R}

/-- Weight series with power-law decay. -/
lemma WSys.Good.series_rpow {X Y : I → C} {J : I → Type} {F : ∀ i, J i → (X i ⟶ Y i)}
    (hc : DecayRate u c) (G : Grading u J) {a : ℝ} (ha : 0 < a)
    (h : S.Good G.param (fun x => r x.1)
      (fun x => w x.1 - c x.1 * (G.deg x.1 x.2 : ℝ)^a) (fun x => F x.1 x.2)) :
    (∀ i, Summable (F i)) ∧ S.Good u r w (fun i => ∑' j, F i j) := by
  refine WSys.Good.series _ (hc.powGrading G ha).finite (hc.powGrading G ha).moderate
    ((h.mono (hc.poly_powGrading G ha)).of_le fun x => ?_)
  rw [DecayRate.powGrading_deg]
  exact sub_le_sub_left (Nat.floor_le (mul_nonneg (hc.pos _).le (by positivity))) _

/-- Weight series with square root decay. -/
lemma WSys.Good.series_sqrt {X Y : I → C} {J : I → Type} {F : ∀ i, J i → (X i ⟶ Y i)}
    (hc : DecayRate u c) (G : Grading u J)
    (h : S.Good G.param (fun x => r x.1)
      (fun x => w x.1 - c x.1 * √(G.deg x.1 x.2)) (fun x => F x.1 x.2)) :
    (∀ i, Summable (F i)) ∧ S.Good u r w (fun i => ∑' j, F i j) := by
  refine WSys.Good.series_rpow hc G (show (0 : ℝ) < 1/2 by norm_num) ?_
  simpa only [Real.sqrt_eq_rpow] using h

namespace DecayWt

variable {X Y Z : I → DSeq C}
    {F : ∀ i, Mat (X i) (Y i)} {G : ∀ i, Mat (Y i) (Z i)}
    {p : ∀ i, (X i).ι → ℝ} {q : ∀ i, (Y i).ι → ℝ} {s : ∀ i, (Z i).ι → ℝ}
    {w' d : I → ℝ} {r' : I → R}

/-- Use entries at depths moderate in the working parameter.
Specify `(v := ...)` if needed to avoid slow elaboration. -/
lemma terms (h : DecayWt S u F p q c r w) {J : Type w} {v : J → ℝ}
    (e : J → I) (x : ∀ j, (X (e j)).ι) (y : ∀ j, (Y (e j)).ι)
    (hu : Poly v (fun j => u (e j)))
    (hx : Moderate v (fun j => (X (e j)).d (x j)))
    (hy : Moderate v (fun j => (Y (e j)).d (y j))) :
    S.Good v (fun j => r (e j))
      (fun j => w (e j) - c (e j) *
        (√|((X (e j)).d (x j):ℝ)| + √|((Y (e j)).d (y j):ℝ)|) -
        p (e j) (x j) + q (e j) (y j))
      (fun j => F (e j) (y j) (x j)) :=
  (h.entries.reindex (fun j => ⟨e j, x j, y j⟩)).mono ((hu.abs.add hx.ell).add hy.ell)

private lemma compose (h : DecayWt S u F p q c r w) (k : DecayWt S u G q s c r' w') :
    (∀ i, (F i).Pair (G i)) ∧
      DecayWt S u (fun i => (F i).comp (G i)) p s c
        (fun i => r i + r' i) (fun i => w i + w' i) := by
  let c₀ (e : MEntry X Z) := c e.i
  have hc₀ : DecayRate (Entry.param u) c₀ :=
    (h.rate.reindex Entry.i).mono (Entry.poly u)
  let D : Grading (Entry.param u) (fun e : MEntry X Z => (Y e.i).ι) :=
    (h.target.reindex Entry.i (Entry.poly u)).depthGrading
  let w₀ (e : MEntry X Z) :=
    w e.i + w' e.i - c₀ e * (√|(e.dx:ℝ)| + √|(e.dy:ℝ)|) - p e.i e.x + s e.i e.y
  let F₀ (e : MEntry X Z) (y : (Y e.i).ι) := F e.i y e.x ≫ G e.i e.y y
  have hu : Poly D.param (fun x => u x.1.i) :=
    ((Entry.poly u).comp Sigma.fst).mono D.poly_base
  have hx : Moderate D.param (fun x => x.1.dx) :=
    ((Entry.moderate_x u).comp Sigma.fst).mono D.poly_base
  have hz : Moderate D.param (fun x => x.1.dy) :=
    ((Entry.moderate_y u).comp Sigma.fst).mono D.poly_base
  have de (e : MEntry X Z) (y) : (D.deg e y : ℝ) = |((Y e.i).d y : ℝ)| :=
    by
      change (↑((Y e.i).d y).natAbs : ℝ) = _
      simp
  have hy : Moderate D.param (fun x => (Y x.1.i).d x.2) :=
    D.moderate_deg.of_le' fun x => (de ..).ge
  have good : S.Good D.param (fun x => r x.1.i + r' x.1.i)
      (fun x => w₀ x.1 - c₀ x.1 * √(D.deg x.1 x.2)) (fun x => F₀ x.1 x.2) := by
    have hf := h.terms (v := D.param) (fun x => x.1.i) (fun x => x.1.x) (fun x => x.2) hu hx hy
    have hg := k.terms (v := D.param) (fun x => x.1.i) (fun x => x.2) (fun x => x.1.y) hu hy hz
    refine (hf.comp hg).of_le fun x => ?_
    rw [de]
    unfold w₀ c₀ Entry.dx Entry.dy
    linarith only [mul_nonneg (h.rate.pos x.1.i).le
      (Real.sqrt_nonneg |((Y x.1.i).d x.2 : ℝ)|)]
  obtain ⟨hs,hg⟩ := WSys.Good.series_sqrt (F := F₀) (w := w₀)
    (r := fun e => r e.i + r' e.i) hc₀ D good
  exact ⟨fun i z x => hs ⟨i,x,z⟩, h.source, k.target, h.rate, hg⟩

lemma comp (h : DecayWt S u F p q c r w) (k : DecayWt S u G q s c r' w') :
    DecayWt S u (fun i => (F i).comp (G i)) p s c
      (fun i => r i + r' i) (fun i => w i + w' i) :=
  (compose h k).2

lemma comp_min (h : DecayWt S u F p q c r w) (k : DecayWt S u G q s d r' w') :
    DecayWt S u (fun i => (F i).comp (G i)) p s (fun i => min (c i) (d i))
      (fun i => r i + r' i) (fun i => w i + w' i) :=
  (h.weaken (h.rate.min k.rate) (fun _ => min_le_left ..)).comp
    (k.weaken (h.rate.min k.rate) (fun _ => min_le_right ..))

lemma pair (h : DecayWt S u F p q c r w) (k : DecayWt S u G q s d r' w') (i : I) :
    (F i).Pair (G i) :=
  (compose (h.weaken (h.rate.min k.rate) (fun _ => min_le_left ..))
    (k.weaken (h.rate.min k.rate) (fun _ => min_le_right ..))).1 i

end DecayWt

namespace Decays

variable {X Y Z : DSeq C} {F : Mat X Y} {G : Mat Y Z}
    {p : X.ι → ℝ} {q : Y.ι → ℝ} {s : Z.ι → ℝ}

lemma comp (h : Decays S F p q) (k : Decays S G q s) :
    Decays S (F.comp G) p s := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  exact (h.comp_min k).decays .unit

lemma pair (h : Decays S F p q) (k : Decays S G q s) :
    F.Pair G := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  exact h.pair k .unit

end Decays

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
