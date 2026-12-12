import OAI.Algebra.ArcAlgebra.CircleWeights

/-!
A filtration on functions of common colorings is computed by weighted restriction and extension at
an adjacent pair.
-/

/-! Raw lattice and cap operators, before passing to leading terms. -/

namespace OAI.Algebra.ArcAlgebra

noncomputable section

open OAI.Geometry.Skein.Lee
open scoped Classical

variable {n i : ℕ} {x y z p : Word} {t : Bool} {d : Word → Bool} {q r : ℤ}

abbrev Raw := Word → ℂ

variable {f g : Raw}

def baseFunction (n : ℕ) (x y : Word) : Raw :=
  fun p => if CommonLabel n x y p then extendedUnit n x y p else 0

def colorSign (k : ℕ) : Raw := fun p => Geometry.Skein.Lee.sign (color p k)

inductive Filtered (n : ℕ) (x y : Word) : ℤ → Raw → Prop
  | zero {q : ℤ} : Filtered n x y q 0
  | add {q : ℤ} {f g : Raw} : Filtered n x y q f → Filtered n x y q g → Filtered n x y q (f + g)
  | smul {q : ℤ} {f : Raw} (a : ℂ) : Filtered n x y q f → Filtered n x y q (a • f)
  | base {q : ℤ} : extendedWidth n x y ≤ q → Filtered n x y q (baseFunction n x y)
  | dot {q : ℤ} {f : Raw} (k : ℕ) : Filtered n x y q f → Filtered n x y (q+2) (colorSign k * f)

def filteredPiece (n : ℕ) (x y : Word) (q : ℤ) : Submodule ℂ Raw where
  carrier := {f | Filtered n x y q f}
  zero_mem' := Filtered.zero
  add_mem' := Filtered.add
  smul_mem' a _ := Filtered.smul a

lemma baseFunction_swap : baseFunction n x y = baseFunction n y x := by
  funext p
  simp [baseFunction, CommonLabel, and_comm, extendedUnit_swap]

lemma baseFunction_ne : baseFunction n x y p ≠ 0 ↔ CommonLabel n x y p := by simp [baseFunction]

lemma baseFunction_self (h : AdmissibleLabel n x p) : baseFunction n x x p = 1 := by
  exact (ite_eq_left (show CommonLabel n x x p from ⟨h, h⟩)).trans (extendedUnit_self h)

namespace Filtered

lemma sub (h : Filtered n x y q f) (k : Filtered n x y q g) :
    Filtered n x y q (f - g) := (filteredPiece n x y q).sub_mem h k

lemma mono (h : Filtered n x y q f) (le : q ≤ r) : Filtered n x y r f := by
  induction h generalizing r with
  | zero => exact zero
  | add h g ih ig => exact add (ih le) (ig le)
  | smul _ _ ih => exact smul _ (ih le)
  | base e => exact base (e.trans le)
  | dot k _ ih =>
    rw [show r = r-2+2 by omega]
    exact dot k (ih (by omega))

lemma swap (h : Filtered n x y q f) : Filtered n y x q f := by
  induction h with
  | zero => exact zero
  | add _ _ ih ig => exact add ih ig
  | smul _ _ ih => exact smul _ ih
  | base e => rw [baseFunction_swap]; exact base (by rwa [extendedWidth_swap])
  | dot _ _ ih => exact dot _ ih

lemma supp (h : Filtered n x y q f) (hp : ¬ CommonLabel n x y p) : f p = 0 := by
  induction h <;> simp [baseFunction, *]

lemma commonLabel (h : Filtered n x y q f) (ne : f p ≠ 0) : CommonLabel n x y p :=
  of_not_not fun a => ne (h.supp a)

lemma exists_commonLabel (h : Filtered n x y q f) (ne : f ≠ 0) : ∃ p, CommonLabel n x y p := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp ne
  exact ⟨_, h.commonLabel hp⟩

lemma low (h : Filtered n x y q f) (lt : q < extendedWidth n x y) : f = 0 := by
  induction h with
  | zero => rfl
  | add _ _ ih ig => simp [ih lt,ig lt]
  | smul _ _ ih => simp [ih lt]
  | base => omega
  | dot _ _ ih => rw [ih (by omega),mul_zero]

lemma bound (h : Filtered n x y q f) (ne : f p ≠ 0) : extendedWidth n x y ≤ q :=
  le_of_not_gt fun g => ne (congrFun (h.low g) p)

lemma span_of_minimal_degree (h : Filtered n x y q f) (le : q ≤ extendedWidth n x y) :
    ∃ a : ℂ, f = a • baseFunction n x y := by
  induction h with
  | zero => exact ⟨0,by simp⟩
  | add _ _ ih ig =>
    obtain ⟨a, rfl⟩ := ih le
    obtain ⟨b, rfl⟩ := ig le
    exact ⟨a+b, (add_smul ..).symm⟩
  | smul a _ ih =>
    obtain ⟨b, rfl⟩ := ih le
    exact ⟨a*b, (mul_smul ..).symm⟩
  | base => exact ⟨1,by simp⟩
  | dot _ h _ =>
    rw [h.low (by omega)]
    exact ⟨0, by simp⟩

lemma commonLabel_base (h : ∀ p, CommonLabel n x y p → extendedWidth n x y ≤ q) :
    Filtered n x y q (baseFunction n x y) := by
  by_cases e : baseFunction n x y = 0
  · rw [e]; exact zero
  obtain ⟨p, ne⟩ := Function.ne_iff.mp e
  exact base (h _ (baseFunction_ne.mp ne))

lemma self : Filtered n x x 0 (baseFunction n x x) :=
  commonLabel_base fun _ hp => (extendedWidth_self hp.1.balancedSource).le

lemma colorProjection (h : Filtered n x y q f) (hd : ColorProjection d) :
    Filtered n x y (q+2) ((fun p => Geometry.Skein.Lee.sign (d p)) * f) := by
  rcases hd with ⟨t,rfl⟩ | ⟨k,rfl⟩
  · exact (h.smul (Geometry.Skein.Lee.sign t)).mono (by omega)
  · exact h.dot k

lemma left_id (h : Filtered n x y q f) : baseFunction n x x * f = f := by
  funext p; rw [Pi.mul_apply]
  by_cases e : f p = 0
  · simp [e]
  · rw [baseFunction_self (h.commonLabel e).1, one_mul]

end Filtered

/-- Weighted pullback with scalar. -/
def weightedPull (w : Raw) (ρ : Word → Word) : Raw →ₗ[ℂ] Raw where
  toFun f p := w p * f (ρ p)
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

lemma weightedPull_filtered {n' x' y' w ρ} (s : ℤ)
    (eq : weightedPull w ρ (baseFunction n x y) = baseFunction n' x' y')
    (le : ∀ p, CommonLabel n' x' y' p → extendedWidth n' x' y' ≤ extendedWidth n x y + s)
    (probe : ∀ k, ColorProjection (fun p => color (ρ p) k))
    (h : Filtered n x y q f) :
    Filtered n' x' y' (q+s) (weightedPull w ρ f) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ ih ig => rw [map_add]; exact .add ih ig
  | smul _ _ ih => rw [map_smul]; exact .smul _ ih
  | base e => rw [eq]; exact .commonLabel_base fun p hp => (le p hp).trans (by omega)
  | @dot q f k _ ih =>
    have e : weightedPull w ρ (colorSign k * f) =
        (fun p => Geometry.Skein.Lee.sign (color (ρ p) k)) * weightedPull w ρ f :=
      funext fun _ => mul_left_comm ..
    rw [e, add_right_comm]
    exact ih.colorProjection (probe k)

lemma weightedPull0_filtered {n' x' y' w ρ}
    (eq : weightedPull w ρ (baseFunction n x y) = baseFunction n' x' y')
    (le : ∀ p, CommonLabel n' x' y' p → extendedWidth n' x' y' = extendedWidth n x y)
    (probe : ∀ k, ColorProjection (fun p => color (ρ p) k))
    (h : Filtered n x y q f) :
    Filtered n' x' y' q (weightedPull w ρ f) := by
  simpa using weightedPull_filtered 0 eq (fun p hp => by rw [le p hp, add_zero]) probe h

def restrictPrefix (n m : ℕ) := weightedPull (fun p => if Balanced n p then 1 else 0) (prefixUp m)

variable {m : ℕ}

lemma restrictPrefix_apply :
    restrictPrefix n m f p = if Balanced n p then f (prefixUp m p) else 0 := by
  simp [restrictPrefix, weightedPull]

lemma restrictPrefix_mul :
    restrictPrefix n m (f*g) = restrictPrefix n m f * restrictPrefix n m g := by
  funext p; simp [restrictPrefix_apply]; exact fun h g => (h g).elim

private lemma degree_prefixUp (hm : m%2 = 0) (hx : DyckAfterPrefix m n x)
    (hy : DyckAfterPrefix m n y)
    (hp : CommonLabel n x y p) :
    extendedWidth n x y = extendedWidth (m+n) (prefixUp m x) (prefixUp m y) ∧
    baseFunction (m+n) (prefixUp m x) (prefixUp m y) (prefixUp m p) = baseFunction n x y p := by
  have pf : CommonLabel (m+n) (prefixUp m x) (prefixUp m y) (prefixUp m p) :=
    ⟨(admissibleLabel_dyckPath hx.dyckPath).mpr (hp.1.full hx), (admissibleLabel_dyckPath hy.dyckPath).mpr (hp.2.full hy)⟩
  obtain ⟨d, g⟩ := width_and_weight_of_dyck pf hx.dyckPath hy.dyckPath
  have r := extendedFactor_pair hm hx hy hp
  rw [d, baseFunction, baseFunction, ite_eq_left pf, ite_eq_left hp, g]
  exact ⟨congrArg Prod.fst r.symm, congrArg Prod.snd r⟩

lemma restrictPrefix_base (hm : m%2 = 0) (hx : DyckAfterPrefix m n x) (hy : DyckAfterPrefix m n y) :
    restrictPrefix n m (baseFunction (m+n) (prefixUp m x) (prefixUp m y)) = baseFunction n x y := by
  funext p
  rw [restrictPrefix_apply]
  by_cases hp : CommonLabel n x y p
  · rw [ite_eq_left hp.1.balanced]
    exact (degree_prefixUp hm hx hy hp).2
  rw [show baseFunction n x y p = 0 from ite_eq_right hp]
  split
  next hg =>
    by_contra! e
    obtain ⟨s, t⟩ := baseFunction_ne.mp e
    exact hp ⟨(extendedLabel_iff hx).mp ⟨hg, (admissibleLabel_dyckPath hx.dyckPath).mp s⟩,
      (extendedLabel_iff hy).mp ⟨hg, (admissibleLabel_dyckPath hy.dyckPath).mp t⟩⟩
  next => rfl

lemma restrictPrefix_filtered (hm : m%2 = 0) (hx : DyckAfterPrefix m n x)
    (hy : DyckAfterPrefix m n y)
    (h : Filtered (m+n) (prefixUp m x) (prefixUp m y) q f) :
    Filtered n x y q (restrictPrefix n m f) :=
  weightedPull0_filtered (restrictPrefix_base hm hx hy)
    (fun _ hp => (degree_prefixUp hm hx hy hp).1)
    (colorProjection_prefixUp hm) h

lemma Filtered.exists_prefixExtension (hm : m%2 = 0) (hx : DyckAfterPrefix m n x)
    (hy : DyckAfterPrefix m n y)
    (h : Filtered n x y q f) :
    ∃ g, Filtered (m+n) (prefixUp m x) (prefixUp m y) q g ∧ restrictPrefix n m g = f := by
  induction h with
  | zero => exact ⟨_,zero,map_zero _⟩
  | add _ _ ih ig =>
    obtain ⟨f, hf, rfl⟩ := ih
    obtain ⟨g, hg, rfl⟩ := ig
    exact ⟨_, hf.add hg, map_add ..⟩
  | smul a _ ih =>
    obtain ⟨f, hf, rfl⟩ := ih
    exact ⟨_, hf.smul a, map_smul ..⟩
  | base e =>
    by_cases ne : baseFunction n x y = 0
    · exact ⟨_, zero, by simp [ne]⟩
    obtain ⟨_, hp⟩ := (base e).exists_commonLabel ne
    rw [(degree_prefixUp hm hx hy hp).1] at e
    exact ⟨_, base e, restrictPrefix_base hm hx hy⟩
  | dot k _ ih =>
    obtain ⟨_, hf, rfl⟩ := ih
    refine ⟨_, hf.dot (m+k), ?_⟩
    funext p
    simp [restrictPrefix_apply, colorSign, color_prefixUp_add hm]

def MultiplicativeFiltration : Prop :=
  ∀ {n x y z q r f g},
    Filtered n x y q f → Filtered n y z r g → Filtered n x z (q+r) (f*g)

lemma multiplicativeFiltration_of_dyckPath
    (mul : ∀ {n x y z q r f g}, DyckPath n x → DyckPath n y → DyckPath n z →
      Filtered n x y q f → Filtered n y z r g → Filtered n x z (q+r) (f*g)) :
    MultiplicativeFiltration := by
  intro n x y z q r f g hf hg
  by_cases f0 : f = 0
  · rw [f0, zero_mul]; exact .zero
  by_cases g0 : g = 0
  · rw [g0, mul_zero]; exact .zero
  obtain ⟨_, a, b⟩ := hf.exists_commonLabel f0
  obtain ⟨_, _, c⟩ := hg.exists_commonLabel g0
  have hx := a.balancedSource.dyckAfterPrefix
  have hy := b.balancedSource.dyckAfterPrefix
  have hz := c.balancedSource.dyckAfterPrefix
  have hm : 2*n%2 = 0 := by omega
  obtain ⟨_, hf', rfl⟩ := hf.exists_prefixExtension hm hx hy
  obtain ⟨_, hg', rfl⟩ := hg.exists_prefixExtension hm hy hz
  rw [←restrictPrefix_mul]
  exact restrictPrefix_filtered hm hx hz (mul hx.dyckPath hy.dyckPath hz.dyckPath hf' hg')

def HasOppositePair (i : ℕ) (p : Word) := ∃ t q, p = insertPair i t q

def cup (i : ℕ) := weightedPull (fun p => if HasOppositePair i p then 1 else 0) (cut i)

lemma cup_apply : cup i f p = if HasOppositePair i p then f (cut i p) else 0 := by
  simp [cup, weightedPull]

@[scoped simp]
lemma cup_insertPair : cup i f (insertPair i t p) = f p := by
  rw [cup_apply, ite_eq_left (show HasOppositePair i (insertPair i t p) from ⟨_, _, rfl⟩),
      cut_insertPair]

lemma cup_mul : cup i (f*g) = cup i f * cup i g := by
  funext p; simp [cup_apply]; exact fun h g => (h g).elim

def evalPair (i : ℕ) (t : Bool) := weightedPull 1 (insertPair i t)

@[scoped simp]
lemma evalPair_apply : evalPair i t f p = f (insertPair i t p) := by simp [evalPair, weightedPull]

lemma colorProjection_cut (k) : ColorProjection (fun p => color (cut i p) k) := by
  refine .inr ⟨skip i k, ?_⟩
  funext p
  simp [color, alternate, cut, show skip i k % 2 = k%2 by unfold skip; split <;> omega]

lemma colorProjection_insertPair (k) : ColorProjection (fun p => color (insertPair i t p) k) := by
  refine skip_cases k i ?_ ?_ ?_
  · exact .inl ⟨alternate i (!t), funext fun _ => by simp [color]⟩
  · exact .inl ⟨alternate (i+1) t, funext fun _ => by simp [color]⟩
  · intro j; exact .inr ⟨j, funext fun _ => color_skip⟩

lemma baseFunction_insertPair (hi : i ≤ 2*n) :
    baseFunction (n+1) (insertPair i false x) (insertPair i false y) (insertPair i t p) =
      baseFunction n x y p := by
  rw [baseFunction, baseFunction]
  by_cases h : CommonLabel n x y p
  · have e := (commonLabel_insertPair (t := t) hi).mpr h
    rw [ite_eq_left h, ite_eq_left e, (extendedUnit_insertPair hi e).2]
  · rw [ite_eq_right h, ite_eq_right fun e => h ((commonLabel_insertPair hi).mp e)]

lemma cup_base (hi : i ≤ 2*n) :
    cup i (baseFunction n x y) = baseFunction (n+1) (insertPair i false x)
      (insertPair i false y) := by
  funext p
  by_cases fit : HasOppositePair i p
  · obtain ⟨_, _, rfl⟩ := fit
    rw [cup_insertPair, baseFunction_insertPair hi]
  · rw [cup_apply, ite_eq_right fit, baseFunction, ite_eq_right fun h => fit (h.1.inserted hi)]

lemma Filtered.cup (hi : i ≤ 2*n) (h : Filtered n x y q f) :
    Filtered (n+1) (insertPair i false x) (insertPair i false y) q (cup i f) := by
  refine weightedPull0_filtered (cup_base hi) ?_ colorProjection_cut h
  intro _ hp
  obtain ⟨_, _, rfl⟩ := hp.1.inserted hi
  exact (extendedUnit_insertPair hi hp).1

lemma Filtered.evalPair (t) (hi : i ≤ 2*n)
    (h : Filtered (n+1) (insertPair i false x) (insertPair i false y) q f) :
    Filtered n x y q (evalPair i t f) := by
  refine weightedPull0_filtered ?_ ?_ colorProjection_insertPair h
  · funext p; simp [baseFunction_insertPair hi, weightedPull]
  · exact fun p hp => (extendedUnit_insertPair (t := t) hi
        ((commonLabel_insertPair hi).mpr hp)).1.symm

def pairDifference (i : ℕ) := evalPair i true - evalPair i false

@[scoped simp]
lemma pairDifference_apply :
    pairDifference i f p = f (insertPair i true p) - f (insertPair i false p) := by
  simp [pairDifference]

lemma Filtered.pairDifference (hi : i ≤ 2*n)
    (h : Filtered (n+1) (insertPair i false x) (insertPair i false y) q f) :
    Filtered n x y (q-2) (pairDifference i f) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ ih ig => rw [map_add]; exact .add ih ig
  | smul _ _ ih => rw [map_smul]; exact .smul _ ih
  | base =>
    have e :
        ArcAlgebra.pairDifference i (baseFunction (n+1) (insertPair i false x) (insertPair i false y)) =
          0 := by
      funext p; simp [baseFunction_insertPair hi]
    rw [e]; exact .zero
  | @dot q f k h ih =>
    rw [add_sub_cancel_right]
    have near {j} (d : Bool → ℂ)
        (e : ∀ t p, colorSign j (insertPair i t p) = d t) :
        Filtered n x y q (ArcAlgebra.pairDifference i (colorSign j * f)) := by
      have : ArcAlgebra.pairDifference i (colorSign j * f) =
          d true • ArcAlgebra.evalPair i true f - d false • ArcAlgebra.evalPair i false f := by
        funext; simp [e]
      rw [this]; exact ((h.evalPair _ hi).smul _).sub ((h.evalPair _ hi).smul _)
    refine skip_cases k i ?_ ?_ ?_
    · exact near (fun t => Geometry.Skein.Lee.sign (alternate i (!t))) (by simp [colorSign, color])
    · exact near (fun t => Geometry.Skein.Lee.sign (alternate (i+1) t)) (by simp [colorSign, color])
    · intro j
      have e : ArcAlgebra.pairDifference i (colorSign (skip i j) * f) = colorSign j * ArcAlgebra.pairDifference i f := by
        funext; simp [colorSign, color_skip, mul_sub]
      rw [e]
      simpa using ih.dot j

def cross (i : ℕ) (d : Word → Bool) (p : Word) := insertPair i (direct i (d p)) p

@[scoped simp] lemma cut_cross : cut i (cross i d p) = p := cut_insertPair

@[scoped simp] lemma color_cross : color (cross i d p) i = d p := color_eq_iff.mpr rfl

lemma colorProjection_cross (hd : ColorProjection d) (k) :
    ColorProjection (fun p => color (cross i d p) k) := by
  refine skip_cases k i ?_ ?_ ?_
  · simpa
  · have e : ∀ p, color (cross i d p) (i+1) = d p :=
      fun _ => color_insertPair.symm.trans color_cross
    simpa [e]
  · intro j; exact .inr ⟨j, funext fun _ => color_skip⟩

def weightedExtension (i : ℕ) (d : Word → Bool) :=
  weightedPull (fun p => if p = cross i d (cut i p) then leeRoot (d (cut i p)) else 0) (cut i)

def weightedRestriction (i : ℕ) (d : Word → Bool) :=
  weightedPull (fun p => (leeRoot (d p))⁻¹) (cross i d)

lemma weightedExtension_apply :
    weightedExtension i d f p =
    if p = cross i d (cut i p) then leeRoot (d (cut i p)) * f (cut i p) else 0 := by simp [weightedExtension, weightedPull]

@[scoped simp] lemma weightedExtension_cross :
    weightedExtension i d f (cross i d p) = leeRoot (d p) * f p := by
  simp [weightedExtension_apply]

@[scoped simp] lemma weightedRestriction_apply :
    weightedRestriction i d f p = (leeRoot (d p))⁻¹ * f (cross i d p) := rfl

@[scoped simp] lemma weightedRestriction_weightedExtension :
    weightedRestriction i d (weightedExtension i d f) = f := by
  funext; simp

lemma LabelReduction.over (b : LabelReduction n i y z d)
    (hp : CommonLabel (n+1) (insertPair i false x) y p) :
    p = cross i d (cut i p) := by
  obtain ⟨_, _, rfl⟩ := hp.1.inserted b.index_le
  rw [cut_insertPair, cross, color_eq_iff.mp (b.joint.mp hp).2]

lemma LabelReduction.cross_commonLabel (b : LabelReduction n i y z d) :
    CommonLabel (n+1) (insertPair i false x) y (cross i d p) ↔ CommonLabel n x z p := by
  rw [cross, b.joint, color_eq_iff, and_iff_left rfl]

lemma LabelReduction.weightedExtension_base (b : LabelReduction n i y z d) :
    weightedExtension i d (baseFunction n x z) = baseFunction (n+1) (insertPair i false x) y := by
  funext p
  by_cases e : p = cross i d (cut i p)
  · obtain ⟨p, rfl⟩ : ∃ q, p = cross i d q := ⟨_, e⟩
    rw [weightedExtension_cross, baseFunction, baseFunction]
    by_cases h : CommonLabel n x z p
    · have h' := b.cross_commonLabel.mpr h
      have eq := (extendedUnit_labelReduction b h').2
      rw [ite_eq_left h, ite_eq_left h', mul_comm]
      simpa only [cross, color_eq_iff.mpr (rfl : direct i (d p) = _)] using eq.symm
    · rw [ite_eq_right h, ite_eq_right fun g => h (b.cross_commonLabel.mp g), mul_zero]
  · rw [weightedExtension_apply, ite_eq_right e, baseFunction, ite_eq_right fun hp => e (b.over hp)]

lemma Filtered.weightedExtension (b : LabelReduction n i y z d) (h : Filtered n x z q f) :
    Filtered (n+1) (insertPair i false x) y (q+1) (weightedExtension i d f) := by
  refine weightedPull_filtered 1 b.weightedExtension_base ?_ colorProjection_cut h
  intro _ hp
  obtain ⟨_, _, rfl⟩ := hp.1.inserted b.index_le
  exact (extendedUnit_labelReduction b hp).1.le

lemma Filtered.weightedRestriction (b : LabelReduction n i y z d)
    (h : Filtered (n+1) (insertPair i false x) y q f) :
    Filtered n x z (q-1) (weightedRestriction i d f) := by
  have eq :
      ArcAlgebra.weightedRestriction i d (baseFunction (n+1) (insertPair i false x) y) =
        baseFunction n x z := by
    rw [←b.weightedExtension_base, weightedRestriction_weightedExtension]
  refine weightedPull_filtered (-1) eq ?_ (colorProjection_cross b.colorProjection) h
  intro p hp
  have := (extendedUnit_labelReduction b (b.cross_commonLabel.mpr hp)).1
  omega

lemma Filtered.weightedExtension_weightedRestriction (b : LabelReduction n i y z d)
    (h : Filtered (n+1) (insertPair i false x) y q f) :
    ArcAlgebra.weightedExtension i d (ArcAlgebra.weightedRestriction i d f) = f := by
  funext p
  rw [weightedExtension_apply]; split
  next e => rw [weightedRestriction_apply, mul_inv_cancel_left₀ (leeRoot_ne_zero _), ←e]
  next e => exact (h.supp (fun hp => e (b.over hp))).symm

lemma Filtered.interpolate_at (hp : CommonLabel n x y p)
    (h : Filtered n x y q f)
    (vanish : ∀ w, CommonLabel n x y w → arrowDegree n x y w ≤ q → f w = 0) :
    f p = 0 := by
  let pred (n : ℕ) (x y p : Word) : Prop := ∀ {q f}, Filtered n x y q f →
    (∀ w, CommonLabel n x y w → arrowDegree n x y w ≤ q → f w = 0) → f p = 0
  suffices u : pred n x y p from u h vanish
  refine @CommonLabel.induct pred n x y p hp ?_ ?_ ?_ ?_
  · intro n p hp q f h v
    by_contra! ne
    have := h.bound ne
    rw [extendedWidth_self hp.1.balancedSource] at this
    exact ne (v p hp (by simpa [arrowDegree]))
  · intro n x y p hp ih q f h v
    exact ih h.swap fun w hw le => v w (And.symm hw) (by rwa [arrowDegree_swap])
  · intro n i x y t p hi hp ih q f h v
    have run (t w) (hw : CommonLabel n x y w) (le : arrowDegree n x y w + 2 * bit t ≤ q) :
        f (insertPair i t w) = 0 :=
      v _ ((commonLabel_insertPair hi).mpr hw) (by rwa [arrowDegree_insertPair hi])
    have l := ih (h.evalPair false hi) fun w hw le =>
      (evalPair_apply.trans (run _ _ hw (by simpa [bit])))
    rw [evalPair_apply] at l
    cases t
    · exact l
    have s := ih (h.pairDifference hi) fun w hw le => by
      rw [pairDifference_apply, run true w hw (by simp only [bit]; omega),
        run false w hw (by simp only [bit]; omega),sub_self]
    rwa [pairDifference_apply, l, sub_zero] at s
  · intro n i x y z d t p b hp ih q f h v
    have g := ih (h.weightedRestriction b) fun w hw le => by
      have h' := b.cross_commonLabel.mpr hw
      rw [weightedRestriction_apply, v _ h' (by rw [cross, b.arrowDegree_eq h'.2]; omega), mul_zero]
    rw [←h.weightedExtension_weightedRestriction b, b.over hp, cut_insertPair,
        weightedExtension_cross, g, mul_zero]

lemma Filtered.interpolate (h : Filtered n x y q f)
    (vanish : ∀ p, CommonLabel n x y p → arrowDegree n x y p ≤ q → f p = 0) : f = 0 := by
  funext p; by_cases hp : CommonLabel n x y p
  · exact interpolate_at hp h vanish
  · exact h.supp hp

end

end OAI.Algebra.ArcAlgebra
