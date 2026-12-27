module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Plateau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Schedule.Schedule


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open Real
open scoped ContDiff

namespace Window

/-- Plateaux of controlled height, location, and minimum fading
scale, for large-time-separation geometry. -/
structure Plate (c D : ℝ) (w : Window) : Prop where
  supp : ∀ t, 0 < w t → t ∈ Set.Icc (-c) (D+c)
  repr : ∃ a b d h : ℝ, exp (-(D+c)) ≤ d ∧ 0 ≤ h ∧ h ≤ c ∧
    ∀ t, w t = h * plateau a b d t

variable {w : Window} {c D : ℝ}

theorem Plate.mono (h : Plate c D w) {c' D' : ℝ}
    (hc : c ≤ c') (hs : D+c ≤ D'+c') : Plate c' D' w := by
  obtain ⟨a,b,d,r,hd,h0,hr,hp⟩ := h.repr
  exact {
    supp := fun t ht => Set.Icc_subset_Icc (neg_le_neg hc) hs (h.supp t ht)
    repr := ⟨a,b,d,r,(exp_le_exp.mpr (neg_le_neg hs)).trans hd,h0,hr.trans hc,hp⟩
  }

theorem Plate.bound (h : Plate c D w) (t) : w t ≤ c := by
  obtain ⟨a,b,d,r,-,h0,hr,hp⟩ := h.repr
  rw [hp]
  exact (mul_le_of_le_one_right h0 (plateau_le_one ..)).trans hr

open Schedule

/-- A fixed universal constant allowing the basic transition. -/
def speed : ℝ := 16777216

lemma speed_pos : 0 < speed := by norm_num [speed]

structure Recipe (M : ℝ) (w : Window) : Prop where
  supp : ∀ t, 0 < w t → |t| ≤ M
  gev : Gev (exp M) (speed * exp (3*M)) w

variable {M : ℝ}

theorem Recipe.mono (h : Recipe M w) {M' : ℝ} (hle : M ≤ M') : Recipe M' w where
  supp t ht := (h.supp _ ht).trans hle
  gev := h.gev.mono (exp_le_exp.mpr hle) (by have := speed_pos; gcongr)

lemma Recipe.height (h : Recipe M w) (t) : w t ≤ exp M :=
  (le_abs_self _).trans (by simpa using h.gev.bound 0 t)

lemma Recipe.zero (M : ℝ) : Recipe M 0 where
  supp _ h := False.elim (lt_irrefl _ h)
  gev := by
    have := speed_pos
    refine ⟨by positivity, by positivity, Window.smooth _, fun n x => ?_⟩
    change |iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) x| ≤ _
    rw [iteratedDeriv_const]
    simp only [ite_self,abs_zero]; positivity

/-- More precise support and height bound, alongside recipe
membership, for windows used in large-time-separation transfers. -/
structure Ctrl (c D : ℝ) (w : Window) : Prop where
  recipe : Recipe (D+c) w
  lower : ∀ t, 0 < w t → -c ≤ t
  bound : ∀ t, w t ≤ c

theorem Ctrl.mono (h : Ctrl c D w) {c' D' : ℝ}
    (hc : c ≤ c') (hs : D+c ≤ D'+c') : Ctrl c' D' w where
  recipe := h.recipe.mono hs
  lower t ht := (neg_le_neg hc).trans (h.lower t ht)
  bound t := (h.bound t).trans hc

lemma Ctrl.supp (h : Ctrl c D w) (t) (hp : 0 < w t) : t ∈ Set.Icc (-c) (D+c) :=
  ⟨h.lower _ hp, (le_abs_self _).trans (h.recipe.supp _ hp)⟩

theorem plateau_gev (hM : 0 ≤ M) (a b : ℝ) {d : ℝ} (hd : exp (-M) ≤ d) :
    Gev 1 (speed * exp (3*M)) (plateau a b d) := by
  have hd' := (exp_pos _).trans_le hd
  have hr : |d⁻¹| ≤ exp (3*M) := by
    rw [abs_of_pos (by positivity), inv_le_comm₀ hd' (exp_pos _), ← exp_neg]
    exact le_trans (exp_le_exp.mpr (by linarith)) hd
  convert (step hr (-(a-d))).mul (step (s := -d⁻¹) (by simpa using hr) (-(b+d))) using 1
  · norm_num
  · unfold speed; ring
  funext x
  rw [plateau_apply hd']
  ring_nf

theorem Plate.ctrl (h : Plate c D w) (hD : 0 ≤ D) : Ctrl c D w := by
  obtain ⟨a,b,d,r,hd,hr,hrc,he⟩ := h.repr
  refine ⟨⟨fun t ht => ?_, ?_⟩, fun t ht => (h.supp t ht).1, h.bound⟩
  · rw [abs_le]
    exact ⟨le_trans (by linarith) (h.supp t ht).1, (h.supp t ht).2⟩
  rw [funext he]
  exact ((plateau_gev (by linarith) a b hd).smul hr).mono (by linarith [add_one_le_exp (D+c)]) le_rfl

theorem Ctrl.cutoff (h : Ctrl c D w) (hD : 0 ≤ D)
    (a b : ℝ) {d : ℝ} (hd : exp (-(D+c)) ≤ d) :
    Ctrl (c+1) D (w * plateau a b d) := by
  have hw t : (w * plateau a b d) t ≤ w t :=
    mul_le_of_le_one_right (w.nonneg _) (plateau_le_one ..)
  have h' : Ctrl (c+1) D w := h.mono (by linarith) (by linarith)
  refine ⟨⟨fun t ht => h'.recipe.supp t (ht.trans_le (hw t)), ?_⟩,
    fun t ht => h'.lower t (ht.trans_le (hw t)), fun t => (hw t).trans (h'.bound _)⟩
  have hc := (w.nonneg 0).trans (h.bound _)
  refine (h.recipe.gev.mul (plateau_gev (by positivity) a b hd)).mono ?_ ?_
  · rw [mul_one]; gcongr; linarith
  have := speed_pos
  rw [← mul_two, show 3*(D+(c+1)) = 3*(D+c)+3 by ring, exp_add, ← mul_assoc]
  gcongr
  linarith [add_one_le_exp 3]

end Window

namespace Aster

variable {ι G : Type}

/-- All the leaf windows of a star are plateaux as specified by
`Window.Plate`. Non-leaf window data is unconstrained. -/
def Plates (c D : ℝ) (A : Aster ι G) : Prop :=
  ∀ i, A.Leaf i → ∀ g, Window.Plate c D (A.wind i g)

/-- All leaf windows satisfy control with given constants. -/
def Ctrl (c D : ℝ) (A : Aster ι G) : Prop :=
  ∀ i, A.Leaf i → ∀ g, Window.Ctrl c D (A.wind i g)

variable {A : Aster ι G} {c D : ℝ}

theorem Plates.ctrl (h : Plates c D A) (hD : 0 ≤ D) : Ctrl c D A :=
  fun i hi g => (h i hi g).ctrl hD

theorem Plates.mono (h : Plates c D A) {c' D' : ℝ}
    (hc : c ≤ c') (hs : D+c ≤ D'+c') : Plates c' D' A :=
  fun i hi g => (h i hi g).mono hc hs

theorem Ctrl.mono (h : Ctrl c D A) {c' D' : ℝ}
    (hc : c ≤ c') (hs : D+c ≤ D'+c') : Ctrl c' D' A :=
  fun i hi g => (h i hi g).mono hc hs

theorem Ctrl.delay [Group G] {B : Aster ι G} (h : Ctrl c D B)
    (hc : 0 ≤ c) (hle : A ≤ B) : Delay (-c) A B := by
  intro x hx
  rcases eq_or_ne A.root B.root with he | he
  · simpa [he]
  have hi : B.Leaf A.root := ⟨hle.1 A.root_mem, he⟩
  refine (h _ hi (x.g A.root * (x.g B.root)⁻¹)).lower _ (lt_trans ?_ (hx.2 _ hi))
  have := hx.1 _ hi.1
  have := hx.1 _ B.root_mem
  positivity

end Aster

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
