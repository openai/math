import OAI.Algebra.ArcAlgebra.PlanarMatchings
import OAI.Geometry.Skein.Lee.ColoringFiltration

/-!
Gluing two matchings determines circles and weights on their colorings. Reduction of an adjacent
pair controls the resulting arrow degree.
-/

/-! Degree and coefficient of the undotted web on complete words. -/

namespace OAI.Algebra.ArcAlgebra

noncomputable section

open Finset OAI.Geometry.Skein.Lee
open scoped Classical

variable {n i k : ℕ} {x y z p : Word} {t : Bool}

def siteWeight (n : ℕ) (p : Word) : ℂ :=
  ∏ l ∈ range (2*n), if l%2 = 0 then leeRoot (color p l) else 1

@[scoped simp]
lemma siteWeight_ne : siteWeight n p ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => by split <;> simp

lemma siteWeight_insertPair (hi : i ≤ 2*n) :
    siteWeight (n+1) (insertPair i t p) = siteWeight n p *
      leeRoot (color (insertPair i t p) i) := by
  unfold siteWeight
  rw [show 2*(n+1) = 2*n+2 by omega, prod_skip _ hi]
  congr 1
  · refine prod_congr rfl fun l _ => ?_
    rw [color_skip, show skip i l % 2 = l % 2 by unfold skip; split <;> omega]
  · rw [color_insertPair]
    split_ifs <;> first | omega | simp

def CommonMatchingLabel (n : ℕ) (x y p : Word) := CompatibleLabel n x p ∧ CompatibleLabel n y p

def circleColor (n : ℕ) (x y : Word) (k : ℕ) (p : Word) :=
  if CommonMatchingLabel n x y p then color p k else false

def circleColors (n : ℕ) (x y : Word) := (range (2*n)).image (circleColor n x y)

def productWeight (s : Finset (Word → Bool)) (p : Word) := ∏ g ∈ s, leeRoot (g p)

def width (n : ℕ) (x y : Word) : ℤ := n - (circleColors n x y).card

def matchingWeight (n : ℕ) (x y p : Word) := siteWeight n p / productWeight (circleColors n x y) p

@[scoped simp]
lemma productWeight_ne {s} : productWeight s p ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => leeRoot_ne_zero _

@[scoped simp]
lemma matchingWeight_ne : matchingWeight n x y p ≠ 0 := div_ne_zero siteWeight_ne productWeight_ne

def degreeFactor (n : ℕ) (x y p : Word) := (width n x y, matchingWeight n x y p)

def degreeFactorStep (s : Bool) (v : ℤ × ℂ) := (v.1 + 1, v.2 * leeRoot s)

lemma circleColors_swap : circleColors n x y = circleColors n y x := by
  have : CommonMatchingLabel n x y = CommonMatchingLabel n y x := funext fun _ => propext and_comm
  unfold circleColors circleColor
  simp_rw [show ∀ p, CommonMatchingLabel n x y p ↔ CommonMatchingLabel n y x p from fun _ => and_comm]

lemma degreeFactor_swap : degreeFactor n x y p = degreeFactor n y x p := by
  unfold degreeFactor matchingWeight width
  rw [circleColors_swap]

private def remainingCircles (n i : ℕ) (x y : Word) :=
  (range (2*n)).image fun j => circleColor (n+1) (insertPair i false x) y (skip i j)

private lemma circleColors_gap (hi : i ≤ 2*n) :
    circleColors (n+1) (insertPair i false x) y =
    insert (circleColor (n+1) (insertPair i false x) y i) (remainingCircles n i x y) := by
  have e : circleColor (n+1) (insertPair i false x) y i =
      circleColor (n+1) (insertPair i false x) y (i+1) := by
    funext p
    unfold circleColor
    split
    next h =>
      obtain ⟨_, _, rfl, _⟩ := (compatibleLabel_insertPair hi).mp h.1
      exact color_insertPair
    next => rfl
  ext
  simp only [circleColors, remainingCircles, mem_image, mem_insert, mem_range]
  constructor
  · rintro ⟨l, hl, rfl⟩
    revert hl
    refine skip_cases l i ?_ ?_ ?_
    · exact fun _ => .inl rfl
    · exact fun _ => .inl e.symm
    · intro j hj; exact .inr ⟨j, by unfold skip at hj; split at hj <;> omega, rfl⟩
  · rintro (rfl | ⟨j,hj,rfl⟩)
    · exact ⟨_, by omega, rfl⟩
    · exact ⟨_, by unfold skip; split <;> omega, rfl⟩

def cut (i : ℕ) (p : Word) := p ∘ skip i

@[scoped simp]
lemma cut_insertPair : cut i (insertPair i t p) = p := funext fun _ => insertPair_skip

private lemma reduce_colorWeights (hi : i ≤ 2*n)
    (h : ∀ p, (∃ t, CompatibleLabel (n+1) y (insertPair i t p)) ↔ CompatibleLabel n z p)
    (hp : CommonMatchingLabel (n+1) (insertPair i false x) y (insertPair i t p)) :
    (remainingCircles n i x y).card = (circleColors n x z).card ∧
      productWeight (remainingCircles n i x y) (insertPair i t p) = productWeight
        (circleColors n x z) p := by
  let lift (g : Word → Bool) (p : Word) :=
    if CommonMatchingLabel (n+1) (insertPair i false x) y p then g (cut i p) else false
  have eq (j) :
      lift (circleColor n x z j) = circleColor (n+1) (insertPair i false x) y (skip i j) := by
    funext q
    unfold lift
    split
    next e =>
      obtain ⟨s, q, rfl, hq⟩ := (compatibleLabel_insertPair hi).mp e.1
      have e' : CommonMatchingLabel n x z q := ⟨hq, (h _).mp ⟨s, e.2⟩⟩
      simp [circleColor, e, e', color_skip]
    next ne => simp [circleColor, ne]
  have eqs : remainingCircles n i x y = (circleColors n x z).image lift := by
    rw [remainingCircles, circleColors, image_image]
    simp [Function.comp_def, eq]
  have inj : Set.InjOn lift (circleColors n x z) := by
    intro g hg k hk e
    funext q
    by_cases e' : CommonMatchingLabel n x z q
    · obtain ⟨s, hs⟩ := (h _).mpr e'.2
      have ret : CommonMatchingLabel (n+1) (insertPair i false x) y (insertPair i s q) :=
        ⟨(compatibleLabel_insertPair' hi).mpr e'.1, hs⟩
      simpa [lift, ret] using congrFun e (insertPair i s q)
    · obtain ⟨_, _, rfl⟩ := mem_image.mp hg
      obtain ⟨_, _, rfl⟩ := mem_image.mp hk
      simp [circleColor, e']
  rw [eqs]
  refine ⟨card_image_iff.mpr inj, ?_⟩
  unfold productWeight
  rw [prod_image inj]
  simp [lift, hp]

lemma degreeFactor_insertPair (hi : i ≤ 2*n)
    (hp : CommonMatchingLabel (n+1) (insertPair i false x) (insertPair i false y)
        (insertPair i t p)) :
    degreeFactor (n+1) (insertPair i false x) (insertPair i false y) (insertPair i t p) =
      degreeFactor n x y p := by
  have h (s) :
      CommonMatchingLabel (n+1) (insertPair i false x) (insertPair i false y)
        (insertPair i s p) := by
    simpa only [CommonMatchingLabel, compatibleLabel_insertPair' hi] using hp
  have ne : circleColor (n+1) (insertPair i false x) (insertPair i false y) i ∉
      remainingCircles n i x (insertPair i false y) := by
    intro e
    obtain ⟨l, _, eq⟩ := mem_image.mp e
    have eq' (s) : color p l = alternate i (!s) := by
      simpa [circleColor, h, color_skip] using congrFun eq (insertPair i s p)
        |>.trans (show circleColor (n+1) (insertPair i false x) (insertPair i false y) i (insertPair i s p)
          = alternate i (!s) by simp [circleColor,h,color])
    simpa [alternate] using (eq' true).symm.trans (eq' false)
  obtain ⟨c, w⟩ := reduce_colorWeights hi (z := y) (by simp [compatibleLabel_insertPair' hi]) hp
  have gap :
      productWeight (circleColors (n+1) (insertPair i false x) (insertPair i false y)) (insertPair i t p) =
      leeRoot (color (insertPair i t p) i) * productWeight (circleColors n x y) p := by
    rw [←w, circleColors_gap hi]
    unfold productWeight
    rw [prod_insert ne]
    simp [circleColor, hp]
  unfold degreeFactor width matchingWeight
  rw [gap, siteWeight_insertPair hi, circleColors_gap hi, card_insert_of_notMem ne, c]
  congr 1
  · omega
  · rw [mul_comm, mul_div_mul_left _ _ (leeRoot_ne_zero _)]

def direct (i : ℕ) (s : Bool) := !alternate i s

lemma color_eq_iff {s : Bool} : color (insertPair i t p) i = s ↔ t = direct i s := by
  simp [color, direct, alternate]
  split <;> cases s <;> cases t <;> decide

lemma MatchingReduction.exists_compatibleLabel (h : MatchingReduction n i y z k) (p) :
    (∃ t, CompatibleLabel (n+1) y (insertPair i t p)) ↔ CompatibleLabel n z p := by
  simp only [h.compatibleLabel_iff, color_eq_iff]
  simp

lemma degreeFactor_matchingReduction (hi : i ≤ 2*n) (b : MatchingReduction n i y z k)
    (hp : CommonMatchingLabel (n+1) (insertPair i false x) y (insertPair i t p)) :
    degreeFactor (n+1) (insertPair i false x) y (insertPair i t p) =
    degreeFactorStep (color (insertPair i t p) i) (degreeFactor n x z p) := by
  have sub : circleColor (n+1) (insertPair i false x) y i ∈ remainingCircles n i x y := by
    refine mem_image.mpr ⟨k, mem_range.mpr b.lt, ?_⟩
    funext q
    unfold circleColor; split
    next e =>
      obtain ⟨_, _, rfl, _⟩ := (compatibleLabel_insertPair hi).mp e.1
      rw [color_skip, (b.compatibleLabel_iff.mp e.2).2]
    next => rfl
  obtain ⟨c, w⟩ := reduce_colorWeights hi b.exists_compatibleLabel hp
  unfold degreeFactorStep degreeFactor matchingWeight width
  rw [siteWeight_insertPair hi, circleColors_gap hi, insert_eq_of_mem sub, w, c]
  congr 1 <;> dsimp
  · omega
  · ring

lemma degreeFactor_self (h : CompatibleLabel n x p) : degreeFactor n x x p = (0, 1) := by
  induction n generalizing x p with
  | zero => simp [degreeFactor,matchingWeight,width,productWeight,circleColors,siteWeight]
  | succ n ih =>
    obtain ⟨i, hi, _, rfl⟩ := h.dyckPath.peak
    obtain ⟨_, _, rfl, h'⟩ := (compatibleLabel_insertPair hi).mp h
    rw [degreeFactor_insertPair hi ⟨h, h⟩, ih h']

variable {m : ℕ}

structure DyckAfterPrefix (m n : ℕ) (x : Word) : Prop where
  balanced : Balanced n x
  dyckPath : DyckPath (m+n) (prefixUp m x)

lemma Balanced.dyckAfterPrefix (h : Balanced n x) : DyckAfterPrefix (2*n) n x :=
  ⟨h, dyckPath_prefixUp h (.inr (by omega))⟩

lemma height_insertPair (hi : i ≤ 2*n) :
    DyckAfterPrefix m (n+1) (insertPair i false x) ↔ DyckAfterPrefix m n x := by
  constructor <;> intro h
  · exact ⟨(balanced_insertPair hi).mp h.balanced, (dyckPath_insertPair (i := m+i) (by omega)).mp
        (by
      rw [←prefixUp_insertPair]; exact h.dyckPath)⟩
  · exact ⟨(balanced_insertPair hi).mpr h.balanced, by rw [prefixUp_insertPair]; exact (dyckPath_insertPair (n := m+n) (by omega)).mpr h.dyckPath⟩

def ExtendedLabel (m n : ℕ) (x p : Word) : Prop :=
  Balanced n p ∧ CompatibleLabel (m+n) (prefixUp m x) (prefixUp m p)

lemma DyckAfterPrefix.extendedLabel (hx : DyckAfterPrefix m n x) : ExtendedLabel m n x x :=
  ⟨hx.balanced, hx.dyckPath.compatibleLabel⟩

lemma ExtendedLabel.dominates (h : ExtendedLabel m n x p) : Dominates n x p :=
  Dominates.of_prefixUp h.2.dominates

lemma MinimumPath.under (h : MinimumPath n x) (hx : Balanced n x) (hp : Balanced n p)
    (d : Dominates n x p) : p = x :=
  hp.ext hx (fun k hk => le_antisymm (d k hk) ((h k hk).trans_le (hp.above hk)))

lemma prefixUp_pair :
    (∃ q, prefixUp m p = insertPair (m+i) t q) ↔ (∃ q, p = insertPair i t q) := by
  rw [insertPair_exists_iff, insertPair_exists_iff, Nat.add_assoc, prefixUp_add, prefixUp_add]

lemma extendedLabel_here (hi : i ≤ 2*n) :
    ExtendedLabel m (n+1) (insertPair i false x) (insertPair i t p) ↔ ExtendedLabel m n x p := by
  unfold ExtendedLabel
  rw [balanced_insertPair hi, prefixUp_insertPair, prefixUp_insertPair, ←Nat.add_assoc m n 1,
      compatibleLabel_insertPair' (by omega)]

lemma ExtendedLabel.inserted (hi : i ≤ 2*n) (h : ExtendedLabel m (n+1) (insertPair i false x) p) :
    ∃ t q, p = insertPair i t q := by
  obtain ⟨_, h⟩ := h
  rw [prefixUp_insertPair] at h
  obtain ⟨t, _, e, _⟩ := (compatibleLabel_insertPair (n := m+n) (by omega)).mp h
  exact ⟨t, prefixUp_pair.mp ⟨_, e⟩⟩

lemma ExtendedLabel.stable {m'} (hx : DyckAfterPrefix m n x) (hx' : DyckAfterPrefix m' n x)
    (h : ExtendedLabel m n x p) :
    ExtendedLabel m' n x p := by
  induction n generalizing x p with
  | zero =>
    rw [show p = x from h.1.zero.trans hx.balanced.zero.symm]
    exact hx'.extendedLabel
  | succ n ih =>
    rcases hx.balanced.dichotomy with pale | ⟨i,hi,_,rfl⟩
    · rw [pale.under hx.balanced h.1 h.dominates]
      exact hx'.extendedLabel
    · obtain ⟨_, _, rfl⟩ := h.inserted hi
      rw [extendedLabel_here hi] at h ⊢
      exact ih ((height_insertPair hi).mp hx) ((height_insertPair hi).mp hx') h

structure AdmissibleLabel (n : ℕ) (x p : Word) : Prop where
  balancedSource : Balanced n x
  witness : ExtendedLabel (2*n) n x p

lemma extendedLabel_iff (hx : DyckAfterPrefix m n x) :
    ExtendedLabel m n x p ↔ AdmissibleLabel n x p :=
  ⟨fun h => ⟨hx.balanced, h.stable hx hx.balanced.dyckAfterPrefix⟩,
    fun h => h.witness.stable hx.balanced.dyckAfterPrefix hx⟩

lemma Balanced.admissibleLabel (h : Balanced n x) : AdmissibleLabel n x x :=
  ⟨h, h.dyckAfterPrefix.extendedLabel⟩

lemma AdmissibleLabel.balanced (h : AdmissibleLabel n x p) : Balanced n p := h.witness.1

lemma AdmissibleLabel.dominates (h : AdmissibleLabel n x p) : Dominates n x p := h.witness.dominates

lemma AdmissibleLabel.full (h : AdmissibleLabel n x p) (hx : DyckAfterPrefix m n x) :
    CompatibleLabel (m+n) (prefixUp m x) (prefixUp m p) :=
  ((extendedLabel_iff hx).mpr h).2

lemma bare_height (hx : DyckPath n x) : DyckAfterPrefix 0 n x := ⟨hx.balanced, by simpa⟩

lemma admissibleLabel_dyckPath (hx : DyckPath n x) :
    AdmissibleLabel n x p ↔ CompatibleLabel n x p := by
  rw [←extendedLabel_iff (bare_height hx)]
  simpa [ExtendedLabel] using and_iff_right_of_imp (@CompatibleLabel.balanced n x p)

lemma AdmissibleLabel.inserted (hi : i ≤ 2*n) (h : AdmissibleLabel (n+1) (insertPair i false x) p) :
    ∃ t q, p = insertPair i t q := h.witness.inserted hi

lemma admissibleLabel_insertPair (hi : i ≤ 2*n) :
    AdmissibleLabel (n+1) (insertPair i false x) (insertPair i t p) ↔ AdmissibleLabel n x p := by
  constructor
  · intro h
    have h' := (height_insertPair hi).mp h.balancedSource.dyckAfterPrefix
    exact (extendedLabel_iff h').mp ((extendedLabel_here hi).mp h.witness)
  · intro h
    exact (extendedLabel_iff ((height_insertPair hi).mpr h.balancedSource.dyckAfterPrefix)).mp
      ((extendedLabel_here hi).mpr h.witness)

lemma AdmissibleLabel.zero_flips (h : AdmissibleLabel n x p) (e : flips n x p = 0) : p = x :=
  prefixUp_eq.mp (h.witness.2.zero_flips (by rwa [flips_prefixUp h.balancedSource]))

def sign (n : ℕ) (x : Word) := evenCount (2*n+n) (prefixUp (2*n) x)

lemma AdmissibleLabel.parity (h : AdmissibleLabel n x p) :
    (ArcAlgebra.sign n x - ArcAlgebra.sign n p - flips n x p)%2 = 0 := by
  unfold ArcAlgebra.sign
  have := h.witness.2.evenCount_pair
  rwa [flips_prefixUp h.balancedSource] at this

abbrev CommonLabel (n : ℕ) (x y p : Word) := AdmissibleLabel n x p ∧ AdmissibleLabel n y p

lemma CommonLabel.full (h : CommonLabel n x y p) (hx : DyckAfterPrefix m n x)
    (hy : DyckAfterPrefix m n y) :
    CommonMatchingLabel (m+n) (prefixUp m x) (prefixUp m y) (prefixUp m p) :=
      ⟨h.1.full hx, h.2.full hy⟩

lemma commonLabel_insertPair (hi : i ≤ 2*n) :
    CommonLabel (n+1) (insertPair i false x) (insertPair i false y) (insertPair i t p) ↔
      CommonLabel n x y p :=
  and_congr (admissibleLabel_insertPair hi) (admissibleLabel_insertPair hi)

variable {d : Word → Bool}

def ColorProjection (d : Word → Bool) : Prop :=
  (∃ t, d = fun _ => t) ∨ ∃ k, d = fun p => color p k

lemma color_prefixUp_add (hm : m%2 = 0) :
    color (prefixUp m p) (m+k) = color p k := by
  simp [color, alternate, show (m+k)%2 = k%2 by omega]

lemma colorProjection_prefixUp (hm : m%2 = 0) (k) :
    ColorProjection (fun p => color (prefixUp m p) k) := by
  rcases lt_or_ge k m with h|h
  · exact .inl ⟨alternate k true, funext fun _ => by simp [color, prefixUp, h]⟩
  · obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le h
    exact .inr ⟨_, funext fun _ => color_prefixUp_add hm⟩

structure LabelReduction (n i : ℕ) (y z : Word) (d : Word → Bool) : Prop where
  index_le : i ≤ 2*n
  avoids : ∀ w, y ≠ insertPair i false w
  balanced : Balanced n z
  colorProjection : ColorProjection d
  admissibleLabel_iff : ∀ {t p}, AdmissibleLabel (n+1) y (insertPair i t p) ↔ AdmissibleLabel n z p ∧ color (insertPair i t p) i = d p
  flipCount_eq : ∀ {t p}, AdmissibleLabel (n+1) y (insertPair i t p) →
    flips (n+1) y (insertPair i t p) + bit t = 1 + flips n z p

lemma LabelReduction.fibre (h : LabelReduction n i y z d) :
    (∃ t, AdmissibleLabel (n+1) y (insertPair i t p)) ↔ AdmissibleLabel n z p := by
  simp [h.admissibleLabel_iff, color_eq_iff]

lemma LabelReduction.joint (h : LabelReduction n i y z d) :
    CommonLabel (n+1) (insertPair i false x) y (insertPair i t p) ↔ CommonLabel n x z p ∧
      color (insertPair i t p) i = d p := by
  rw [CommonLabel, admissibleLabel_insertPair h.index_le, h.admissibleLabel_iff, ←and_assoc]

lemma LabelReduction.unique {z' d'} (h : LabelReduction n i y z d)
    (h' : LabelReduction n i y z' d') :
    z = z' := by
  have a := (h.fibre.mp (h'.fibre.mpr h'.balanced.admissibleLabel)).dominates
  have b := (h'.fibre.mp (h.fibre.mpr h.balanced.admissibleLabel)).dominates
  exact h.balanced.ext h'.balanced fun _ he => le_antisymm (b _ he) (a _ he)

lemma dyckPath_labelReduction (hy : DyckPath (n+1) y) (hi : i ≤ 2*n)
    (avoid : ∀ w, y ≠ insertPair i false w) :
    ∃ z, DyckPath n z ∧ ∃ d, LabelReduction n i y z d := by
  obtain ⟨z, k, h⟩ := matchingReduction hy hi avoid
  refine ⟨z, h.dyckPath, fun p => color p k, hi, avoid, h.dyckPath.balanced, .inr ⟨_, rfl⟩, ?_, ?_⟩
  · intros; rw [admissibleLabel_dyckPath hy, admissibleLabel_dyckPath h.dyckPath, h.compatibleLabel_iff]
  · exact fun f => h.flipCount_eq ((admissibleLabel_dyckPath hy).mp f)

lemma exists_labelReduction (hi : i ≤ 2*n) (avoid : ∀ w, y ≠ insertPair i false w)
    (hp : AdmissibleLabel (n+1) y (insertPair i t p))
    (hm : m%2 = 0) (hy : DyckAfterPrefix m (n+1) y) :
    ∃ z, DyckAfterPrefix m n z ∧ (∃ d, LabelReduction n i y z d) ∧
      ∃ k, MatchingReduction (m+n) (m+i) (prefixUp m y) (prefixUp m z) k := by
  obtain ⟨w, k, b⟩ := matchingReduction (n := m+n) (i := m+i) hy.dyckPath (by omega) (fun q e => by
    obtain ⟨_, e'⟩ := prefixUp_pair.mp ⟨q, e⟩
    exact avoid _ e')
  have held {t p} (f : AdmissibleLabel (n+1) y (insertPair i t p)) :
      CompatibleLabel (m+n+1) (prefixUp m y) (insertPair (m+i) t (prefixUp m p)) := by
    rw [←prefixUp_insertPair]; exact f.full hy
  obtain ⟨z, hz, rfl⟩ := (b.compatibleLabel_iff.mp (held hp)).1.dominates.over_prefixUp
    ((balanced_insertPair hi).mp hp.balanced) b.dyckPath.balanced
  have hz' : DyckAfterPrefix m n z := ⟨hz, b.dyckPath⟩
  refine ⟨z, hz', ⟨_, hi, avoid, hz, colorProjection_prefixUp hm k, ?_, ?_⟩, _, b⟩
  · intro t p
    rw [←extendedLabel_iff hy, ←extendedLabel_iff hz', ExtendedLabel, balanced_insertPair hi,
        prefixUp_insertPair,
      ←Nat.add_assoc m n 1, b.compatibleLabel_iff, ←prefixUp_insertPair, color_prefixUp_add hm, ←and_assoc]
    rfl
  · intro t p f
    have := b.flipCount_eq (held f)
    rwa [←prefixUp_insertPair, Nat.add_assoc, flips_prefixUp hy.balanced, flips_prefixUp hz] at this

lemma labelReduction (hi : i ≤ 2*n) (avoid : ∀ w, y ≠ insertPair i false w)
    (hp : AdmissibleLabel (n+1) y (insertPair i t p)) : ∃ z d, LabelReduction n i y z d := by
  obtain ⟨z, _, h, _⟩ :=
    exists_labelReduction hi avoid hp (by omega) hp.balancedSource.dyckAfterPrefix
  exact ⟨_, h⟩

@[elab_as_elim]
lemma CommonLabel.induct {motive : ℕ → Word → Word → Word → Prop}
    (n x y p) (hp : CommonLabel n x y p)
    (pure : ∀ n p, CommonLabel n p p p → motive n p p p)
    (swap : ∀ n x y p, CommonLabel n x y p → motive n y x p → motive n x y p)
    (twin : ∀ n i x y t p, i ≤ 2*n →
      CommonLabel (n+1) (insertPair i false x) (insertPair i false y) (insertPair i t p) →
      motive n x y p → motive (n+1) (insertPair i false x) (insertPair i false y) (insertPair i t p))
    (veer : ∀ n i x y z d t p, LabelReduction n i y z d →
      CommonLabel (n+1) (insertPair i false x) y (insertPair i t p) →
      motive n x z p → motive (n+1) (insertPair i false x) y (insertPair i t p)) :
    motive n x y p := by
  induction n generalizing x y p with
  | zero =>
    have e := hp.1.balancedSource.zero.trans hp.1.balanced.zero.symm
    have e' := hp.2.balancedSource.zero.trans hp.1.balanced.zero.symm
    subst x y
    exact pure _ _ hp
  | succ n ih =>
    have left {i x y p} (hi : i ≤ 2*n) (h : CommonLabel (n+1) (insertPair i false x) y p) :
        motive (n+1) (insertPair i false x) y p := by
      obtain ⟨_, _, rfl⟩ := h.1.inserted hi
      by_cases e : ∃ w, y = insertPair i false w
      · obtain ⟨_, rfl⟩ := e
        exact twin _ _ _ _ _ _ hi h (ih _ _ _ ((commonLabel_insertPair hi).mp h))
      · obtain ⟨_, _, b⟩ := labelReduction hi (fun w a => e ⟨w, a⟩) h.2
        exact veer _ _ _ _ _ _ _ _ b h (ih _ _ _ (b.joint.mp h).1)
    rcases hp.1.balancedSource.dichotomy with hx | ⟨i,hi,_,rfl⟩
    · rcases hp.2.balancedSource.dichotomy with hy | ⟨i,hi,_,rfl⟩
      · have e := hx.under hp.1.balancedSource hp.1.balanced hp.1.dominates
        have e' := hy.under hp.2.balancedSource hp.2.balanced hp.2.dominates
        subst x y; exact pure _ _ hp
      · exact swap _ _ _ _ hp (left hi ⟨hp.2, hp.1⟩)
    · exact left hi hp

def extendedFactor (m n : ℕ) (x y p : Word) :=
  degreeFactor (m+n) (prefixUp m x) (prefixUp m y) (prefixUp m p)

lemma extendedFactor_insertPair (hi : i ≤ 2*n) (hx : DyckAfterPrefix m (n+1) (insertPair i false x))
    (hy : DyckAfterPrefix m (n+1) (insertPair i false y))
    (hp : CommonLabel (n+1) (insertPair i false x) (insertPair i false y) (insertPair i t p)) :
    extendedFactor m (n+1) (insertPair i false x) (insertPair i false y) (insertPair i t p) =
      extendedFactor m n x y p := by
  have e := hp.full hx hy
  unfold extendedFactor
  rw [prefixUp_insertPair, prefixUp_insertPair, prefixUp_insertPair] at e ⊢
  exact degreeFactor_insertPair (n := m+n) (by omega) e

lemma extendedFactor_labelReduction (h : LabelReduction n i y z d) (hm : m%2 = 0)
    (hx : DyckAfterPrefix m (n+1) (insertPair i false x)) (hy : DyckAfterPrefix m (n+1) y)
    (hp : CommonLabel (n+1) (insertPair i false x) y (insertPair i t p)) :
    DyckAfterPrefix m n z ∧
      extendedFactor m (n+1) (insertPair i false x) y (insertPair i t p) =
      degreeFactorStep (color (insertPair i t p) i) (extendedFactor m n x z p) := by
  obtain ⟨z', hz, ⟨d', h'⟩, k, b⟩ := exists_labelReduction h.index_le h.avoids hp.2 hm hy
  obtain rfl := h.unique h'
  refine ⟨hz, ?_⟩
  have e := hp.full hx hy
  unfold extendedFactor
  rw [prefixUp_insertPair, prefixUp_insertPair, ←Nat.add_assoc m n 1] at e ⊢
  rw [degreeFactor_matchingReduction (by have := h.index_le; omega) b e, ←prefixUp_insertPair, color_prefixUp_add hm]

lemma extendedFactor_stable {m'} (hm : m%2 = 0) (hm' : m'%2 = 0)
    (hx : DyckAfterPrefix m n x) (hy : DyckAfterPrefix m n y)
    (hx' : DyckAfterPrefix m' n x) (hy' : DyckAfterPrefix m' n y)
    (hp : CommonLabel n x y p) :
    extendedFactor m n x y p = extendedFactor m' n x y p := by
  revert hx hy hx' hy'
  refine CommonLabel.induct n x y p hp ?_ ?_ ?_ ?_
  · intro n p h _ hy _ hy'
    unfold extendedFactor
    rw [degreeFactor_self (h.2.full hy), degreeFactor_self (h.2.full hy')]
  · intro n x y p h ih hx hy hx' hy'
    have s (m) : extendedFactor m n x y p = extendedFactor m n y x p := degreeFactor_swap
    rw [s m, s m', ih hy hx hy' hx']
  · intro n i x y t p hi h ih hx hy hx' hy'
    rw [extendedFactor_insertPair hi hx hy h, extendedFactor_insertPair hi hx' hy' h]
    rw [height_insertPair hi] at hx hy hx' hy'
    exact ih hx hy hx' hy'
  · intro n i x y z d t p b h ih hx hy hx' hy'
    obtain ⟨hz, e⟩ := extendedFactor_labelReduction b hm hx hy h
    obtain ⟨hz', e'⟩ := extendedFactor_labelReduction b hm' hx' hy' h
    rw [height_insertPair b.index_le] at hx hx'
    rw [e, e', ih hx hz hx' hz']

def extendedWidth (n : ℕ) (x y : Word) := width (2*n+n) (prefixUp (2*n) x) (prefixUp (2*n) y)

def extendedUnit (n : ℕ) (x y p : Word) := (extendedFactor (2*n) n x y p).2

@[scoped simp]
lemma extendedUnit_ne : extendedUnit n x y p ≠ 0 := matchingWeight_ne

lemma extendedUnit_swap : extendedUnit n x y p = extendedUnit n y x p := by
  unfold extendedUnit extendedFactor; rw [degreeFactor_swap]

lemma extendedWidth_swap : extendedWidth n x y = extendedWidth n y x := by
  unfold extendedWidth width; rw [circleColors_swap]

lemma extendedFactor_pair (hm : m%2 = 0)
    (hx : DyckAfterPrefix m n x) (hy : DyckAfterPrefix m n y)
    (hp : CommonLabel n x y p) :
    extendedFactor m n x y p = (extendedWidth n x y, extendedUnit n x y p) :=
  extendedFactor_stable hm (by omega) hx hy hx.balanced.dyckAfterPrefix hy.balanced.dyckAfterPrefix
    hp

lemma width_and_weight_of_dyck (hp : CommonLabel n x y p) (hx : DyckPath n x) (hy : DyckPath n y) :
    extendedWidth n x y = width n x y ∧ extendedUnit n x y p = matchingWeight n x y p := by
  simpa [extendedFactor, degreeFactor] using (extendedFactor_pair rfl (bare_height hx)
      (bare_height hy) hp).symm

lemma extendedUnit_insertPair (hi : i ≤ 2*n)
    (hp : CommonLabel (n+1) (insertPair i false x) (insertPair i false y) (insertPair i t p)) :
    extendedWidth (n+1) (insertPair i false x) (insertPair i false y) = extendedWidth n x y ∧
    extendedUnit (n+1) (insertPair i false x) (insertPair i false y) (insertPair i t p) =
      extendedUnit n x y p := by
  have hx := hp.1.balancedSource.dyckAfterPrefix
  have hy := hp.2.balancedSource.dyckAfterPrefix
  have e := extendedFactor_insertPair hi hx hy hp
  rw [height_insertPair hi] at hx hy
  rw [extendedFactor_pair (by omega) hx hy ((commonLabel_insertPair hi).mp hp)] at e
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

lemma extendedUnit_labelReduction (h : LabelReduction n i y z d)
    (hp : CommonLabel (n+1) (insertPair i false x) y (insertPair i t p)) :
    extendedWidth (n+1) (insertPair i false x) y = extendedWidth n x z + 1 ∧
    extendedUnit (n+1) (insertPair i false x) y (insertPair i t p) =
      extendedUnit n x z p * leeRoot (color (insertPair i t p) i) := by
  have hx := hp.1.balancedSource.dyckAfterPrefix
  obtain ⟨hz, e⟩ :=
    extendedFactor_labelReduction h (by omega) hx hp.2.balancedSource.dyckAfterPrefix hp
  rw [height_insertPair h.index_le] at hx
  rw [extendedFactor_pair (by omega) hx hz (h.joint.mp hp).1] at e
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

lemma extendedUnit_self (h : AdmissibleLabel n x p) : extendedUnit n x x p = 1 :=
  congrArg Prod.snd (degreeFactor_self h.witness.2)

lemma extendedWidth_self (hx : Balanced n x) : extendedWidth n x x = 0 :=
  congrArg Prod.fst (degreeFactor_self hx.admissibleLabel.witness.2)

lemma CommonLabel.bound (hp : CommonLabel n x y p) :
    extendedWidth n x y ≤ flips n x p + flips n y p ∧
    flips n x p - flips n y p ≤ extendedWidth n x y ∧
    flips n y p - flips n x p ≤ extendedWidth n x y := by
  refine CommonLabel.induct n x y p hp ?_ ?_ ?_ ?_
  · intro n p h; simp [extendedWidth_self h.1.balancedSource]
  · intro n x y p h ih
    rw [extendedWidth_swap]; omega
  · intro n i x y t p hi h ih
    rw [flips_insertPair hi, flips_insertPair hi, (extendedUnit_insertPair hi h).1]
    cases t <;> simp only [bit] <;> omega
  · intro n i x y z d t p b h ih
    rw [flips_insertPair b.index_le, (extendedUnit_labelReduction b h).1]
    have := b.flipCount_eq h.2
    cases t <;> simp only [bit] at this ⊢ <;> omega

lemma AdmissibleLabel.extendedWidth_eq (h : AdmissibleLabel n x p) :
    extendedWidth n x p = flips n x p := by
  have := CommonLabel.bound ⟨h, h.balanced.admissibleLabel⟩
  rw [flips_self] at this; omega

def arrowDegree (n : ℕ) (x y p : Word) := flips n x p + flips n y p

lemma arrowDegree_swap : arrowDegree n x y p = arrowDegree n y x p := add_comm ..

lemma arrowDegree_nonneg : 0 ≤ arrowDegree n x y p := add_nonneg flips_nonneg flips_nonneg

lemma CommonLabel.free (h : CommonLabel n x y p) (e : arrowDegree n x y p = 0) :
    p = x ∧ p = y := by
  obtain ⟨ex, ey⟩ := (add_eq_zero_iff_of_nonneg flips_nonneg flips_nonneg).mp e
  exact ⟨h.1.zero_flips ex, h.2.zero_flips ey⟩

lemma arrowDegree_insertPair (hi : i ≤ 2*n) :
    arrowDegree (n+1) (insertPair i false x) (insertPair i false y) (insertPair i t p) =
      arrowDegree n x y p + 2 * bit t := by
  unfold arrowDegree; rw [flips_insertPair hi, flips_insertPair hi]; omega

lemma LabelReduction.arrowDegree_eq (h : LabelReduction n i y z d)
    (hp : AdmissibleLabel (n+1) y (insertPair i t p)) :
    arrowDegree (n+1) (insertPair i false x) y (insertPair i t p) = arrowDegree n x z p + 1 := by
  unfold arrowDegree; rw [flips_insertPair h.index_le]
  have := h.flipCount_eq hp; omega

end

end OAI.Algebra.ArcAlgebra
