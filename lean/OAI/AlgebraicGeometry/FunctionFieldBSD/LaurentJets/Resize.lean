module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Bounds

/-!
# Resizing jets

`cut` lowers d. `paint` projects to the band (multiplicative on Hor 0).
`trim` lowers the band width. All are instances of linear `resize`,
which can also be used to extend by zero.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf

namespace Jet

variable {k S : Type} [Field k] {d : ℕ} {w : Option ℕ}
variable {z z' : Jet k S d w} {i j : ℤ}


/-- Resize either dimension, zero-padding. -/
def resize (d' : ℕ) (w' : Option ℕ) : Jet k S d w →ₗ[k] Jet k S d' w' :=
  assemble cf fun z ↦ by
    obtain ⟨m,hm⟩ := z.bdd_cf
    exact ⟨m, fun i j _ ↦ hm i j⟩

variable {d' : ℕ} {w' : Option ℕ} {D : Dir} {m : ℤ}

lemma cf_resize (h : Box d' w' i j) (z : Jet k S d w) :
    cf i j (resize d' w' z) = cf i j z := cf_assemble _ _ h z

lemma Bound.resize (h : z.Bound D m) : (resize d' w' z).Bound D m := by
  intro i j he
  rw [cf_resize (cf_box he)] at he
  exact h he

section
variable (h : ∀ ⦃i j⦄, Box d' w' i j → Box d w i j)
include h

lemma resize_resize {d₀ : ℕ} {w₀ : Option ℕ} (z : Jet k S d₀ w₀) :
    resize d' w' (resize d w z) = resize d' w' z := by
  refine ext_box fun i j hp ↦ ?_
  rw [cf_resize hp, cf_resize (h hp), cf_resize hp]

lemma resize_one : resize d' w' (1 : Jet k S d w) = 1 :=
  ext_box fun _ _ hp ↦ by rw [cf_resize hp, cf_one_of_box (h hp), cf_one_of_box hp]

lemma resize_single (c : S → k) :
    resize d' w' (single i j c : Jet k S d w) = single i j c :=
  ext_box fun _ _ hp ↦ by
    simp only [cf_resize hp, cf_single, and_iff_right hp, and_iff_right (h hp)]

lemma resize_mul
    (hz : ∀ i j, cf i j z ≠ 0 → Pos w' i j)
    (hz' : ∀ i j, cf i j z' ≠ 0 → Pos w' i j) :
    resize d' w' (z*z') = resize d' w' z * resize d' w' z' := by
  refine ext_box fun i j hp ↦ ?_
  rw [cf_resize hp, cf_mul (h hp), cf_mul hp]
  refine finsum_congr fun ⟨a,b⟩ ↦ ?_
  dsimp only
  by_cases he : Box d' w' a b ∧ Box d' w' (i-a) (j-b)
  · rw [cf_resize he.1, cf_resize he.2]
  have zeroL : cf a b z * cf (i-a) (j-b) z' = 0 := by
    by_contra hn
    have h1 := hz _ _ (left_ne_zero_of_mul hn)
    have h2 := hz' _ _ (right_ne_zero_of_mul hn)
    exact he ⟨hp.of_sub h1 h2, hp.of_sub h2 (by simpa)⟩
  rw [zeroL]
  symm
  by_contra hn
  exact he ⟨cf_box (left_ne_zero_of_mul hn), cf_box (right_ne_zero_of_mul hn)⟩

end

@[simp] lemma resize_self (z : Jet k S d w) : resize d w z = z :=
  ext_box fun _ _ hp ↦ cf_resize hp z

lemma Box.thicken (hd : d' ≤ d) (hp : Box d' w i j) : Box d w i j :=
  ⟨hp.1, hp.2.1.trans_le (by omega), hp.2.2⟩

section Cut
variable (h : d' ≤ d)

/-- Thin in the normal coordinate. -/
def cut (h : d' ≤ d) : Jet k S d w →ₐ[k] Jet k S d' w :=
  AlgHom.ofLinearMap (resize d' w) (resize_one (fun _ _ ↦ Box.thicken h))
    fun _ _ ↦ resize_mul (fun _ _ ↦ Box.thicken h)
      (fun _ _ he ↦ (cf_box he).pos) (fun _ _ he ↦ (cf_box he).pos)

lemma cut_apply (z : Jet k S d w) : cut h z = resize d' w z := rfl

lemma cf_cut (hp : Box d' w i j) (z : Jet k S d w) :
    cf i j (cut h z) = cf i j z := cf_resize hp z

lemma Bound.cut (hz : z.Bound D m) : (cut h z).Bound D m := hz.resize

@[simp] lemma cut_self (z : Jet k S d w) : cut (le_refl d) z = z := resize_self z

@[simp] lemma cut_resize (z : Jet k S d' w) : cut h (resize d w z) = z :=
  (resize_resize (fun _ _ ↦ Box.thicken h) z).trans (resize_self z)

lemma cut_surjective : Function.Surjective (cut h : Jet k S d w → _) :=
  fun z ↦ ⟨_, cut_resize h z⟩

@[simp] lemma cut_cut {d'' : ℕ} (h' : d'' ≤ d') (z : Jet k S d w) :
    cut h' (cut h z) = cut (h'.trans h) z :=
  resize_resize (fun _ _ ↦ Box.thicken h') z

@[simp] lemma cut_single (c : S → k) :
    cut h (single i j c : Jet k S d w) = single i j c :=
  resize_single (fun _ _ ↦ Box.thicken h) _

@[simp] lemma cut_cn (c : S → k) : cut h (cn c : Jet k S d w) = cn c :=
  cut_single h (i := 0) (j := 0) c

@[simp] lemma cut_mono : cut h (mono i j : Jet k S d w) = mono i j :=
  cut_single h (i := i) (j := j) 1

@[simp] lemma cut_x : cut h (x : Jet k S d w) = x :=
  cut_single h (i := 1) (j := 0) 1

@[simp] lemma cut_e : cut h (e : Jet k S d w) = e :=
  cut_single h (i := 1) (j := -1) 1

@[simp] lemma cut_t : cut h (t i : Jet k S d w) = t i :=
  cut_single h (i := 0) (j := i) 1

lemma cf_cut_of_lt (hi : i < d') (z : Jet k S d w) :
    cf i j (cut h z) = cf i j z := by
  by_cases hp : Box d' w i j
  · exact cf_cut h hp z
  rw [cf_zero_of_not_box hp, cf_zero_of_not_box (fun he ↦ hp ⟨he.1, hi, he.2.2⟩)]

lemma cut_eq_zero : cut h z = 0 ↔ z.X d' := by
  constructor
  · intro hz i j he
    change d' ≤ i
    by_contra! hi
    exact he (by rw [← cf_cut_of_lt h hi, hz, map_zero])
  · intro hz
    refine ext_box fun _ _ hp ↦ ?_
    rw [cf_cut h hp, hz.cf_zero hp.2.1, map_zero]

end Cut

lemma Box.unband (hp : Box d w i j) : Box d none i j :=
  box_none.mpr ⟨hp.1, hp.2.1⟩

section Paint
variable {z z' : Jet k S d}
variable (b : ℕ)

/-- Project to the band. -/
def paint : Jet k S d →ₗ[k] Band k S d b := resize d (some b)

lemma cf_paint {b : ℕ} (hp : Box d (some b) i j) (z : Jet k S d) :
    cf i j (paint b z) = cf i j z := cf_resize hp z

lemma Bound.paint (hz : z.Bound D m) : (paint b z).Bound D m := hz.resize

@[simp] lemma paint_resize (z : Band k S d b) : paint b (resize d none z) = z :=
  (resize_resize (fun _ _ ↦ Box.unband) z).trans (resize_self z)

lemma hor_resize_band (z : Band k S d b) : (resize d none z).Hor 0 :=
  z.hor_band.resize

lemma exists_paint (z : Band k S d b) : ∃ z' : Jet k S d, z'.Hor 0 ∧ paint b z' = z :=
  ⟨_, hor_resize_band b z, paint_resize b z⟩

@[simp] lemma paint_one : paint b (1 : Jet k S d) = 1 :=
  resize_one (fun _ _ ↦ Box.unband)

lemma paint_mul (h : z.Hor 0) (h' : z'.Hor 0) :
    paint b (z*z') = paint b z * paint b z' :=
  resize_mul (fun _ _ ↦ Box.unband)
    (fun _ _ he ↦ ⟨(cf_box he).1, .inr (h he)⟩)
    (fun _ _ he ↦ ⟨(cf_box he).1, .inr (h' he)⟩)

/-- The band map on the horizontally regular subalgebra. -/
def paintH : H k S d →ₐ[k] Band k S d b :=
  AlgHom.ofLinearMap ((paint b).comp (H k S d).val.toLinearMap) (paint_one b)
    fun z z' ↦ paint_mul b z.property z'.property

@[simp] lemma paintH_apply (u : H k S d) : paintH b u = paint b u := rfl

@[simp] lemma paint_single (c : S → k) :
    paint b (single i j c : Jet k S d) = single i j c :=
  resize_single (fun _ _ ↦ Box.unband) _

@[simp] lemma paint_cn (c : S → k) : paint b (cn c : Jet k S d) = cn c :=
  paint_single b (i := 0) (j := 0) c

@[simp] lemma paint_mono : paint b (mono i j : Jet k S d) = mono i j :=
  paint_single b (i := i) (j := j) 1

@[simp] lemma paint_x : paint b (x : Jet k S d) = x :=
  paint_single b (i := 1) (j := 0) 1

@[simp] lemma paint_e : paint b (e : Jet k S d) = e :=
  paint_single b (i := 1) (j := -1) 1

@[simp] lemma paint_t : paint b (t i : Jet k S d) = t i :=
  paint_single b (i := 0) (j := i) 1

lemma cut_paint (h : d' ≤ d) (z : Jet k S d) :
    cut h (paint b z) = paint b (cut h z) :=
  (resize_resize (fun _ _ ↦ Box.thicken h) z).trans
    (resize_resize (fun _ _ ↦ Box.unband) z).symm

lemma cf_paint_of_lt {b : ℕ} (hz : z.Hor 0) (hi : i+j < b) :
    cf i j (paint b z) = cf i j z := by
  by_cases hp : Box d (some b) i j
  · exact cf_paint hp z
  rw [cf_zero_of_not_box hp]
  exact (by_contra fun he ↦ hp (box_some.mpr
    ⟨(cf_box he).1, (cf_box he).2.1, hz he, hi⟩) : cf i j z = 0).symm

lemma paint_eq_zero (hz : z.Hor 0) : paint b z = 0 ↔ z.Hor b := by
  constructor
  · intro h i j he
    change b ≤ i+j
    by_contra! hi
    exact he (by rw [← cf_paint_of_lt hz hi, h, map_zero])
  · intro h
    refine ext_box fun _ _ hp ↦ ?_
    rw [cf_paint hp, h.cf_zero (box_some.mp hp).2.2.2, map_zero]

end Paint

section Trim
variable {b b' : ℕ} (h : b' ≤ b)

lemma Box.widen (h : b' ≤ b) (hp : Box d (some b') i j) : Box d (some b) i j := by
  rw [box_some] at *
  omega

/-- Reduce band width. -/
def trim (h : b' ≤ b) : Band k S d b →ₐ[k] Band k S d b' :=
  AlgHom.ofLinearMap (resize d (some b')) (resize_one (fun _ _ ↦ Box.widen h))
    fun _ _ ↦ resize_mul (fun _ _ ↦ Box.widen h)
      (fun _ _ he ↦ pos_some.mpr (pos_some.mp (cf_box he).pos))
      (fun _ _ he ↦ pos_some.mpr (pos_some.mp (cf_box he).pos))

lemma cf_trim (hp : Box d (some b') i j) (z : Band k S d b) :
    cf i j (trim h z) = cf i j z := cf_resize hp z

lemma Bound.trim {z : Band k S d b} (hz : z.Bound D m) :
    (trim h z).Bound D m := hz.resize

@[simp] lemma trim_paint (z : Jet k S d) :
    trim h (paint b z) = paint b' z :=
  resize_resize (fun _ _ ↦ Box.widen h) z

@[simp] lemma trim_single (c : S → k) :
    trim h (single i j c : Band k S d b) = single i j c :=
  resize_single (fun _ _ ↦ Box.widen h) _

@[simp] lemma trim_cn (c : S → k) : trim h (cn c : Band k S d b) = cn c :=
  trim_single h (i := 0) (j := 0) c

@[simp] lemma trim_mono : trim h (mono i j : Band k S d b) = mono i j :=
  trim_single h (i := i) (j := j) 1

@[simp] lemma trim_x : trim h (x : Band k S d b) = x :=
  trim_single h (i := 1) (j := 0) 1

@[simp] lemma trim_e : trim h (e : Band k S d b) = e :=
  trim_single h (i := 1) (j := -1) 1

@[simp] lemma trim_t : trim h (t i : Band k S d b) = t i :=
  trim_single h (i := 0) (j := i) 1

end Trim

end Jet
end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
