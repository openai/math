module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Soft

/-!
Reading the contact test on halfspaces. Intertwinement and uniqueness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable [Fintype I]
open scoped Topology

section

variable {f : Form I} {x : I → ℝ} {a : ℝ}

lemma high_mem_nhds (h : a < f x) : (high f a).carrier ∈ 𝓝 x :=
  ((continuous_form f).continuousAt.eventually (le_mem_nhds h))

lemma low_mem_nhds (h : f x < a) : ((high f a)ᶜ).carrier ∈ 𝓝 x :=
  (((continuous_form f).continuousAt.eventually (gt_mem_nhds h)).mono (fun _ hx => hx.not_ge))

lemma of_closure_high (h : x ∈ closure (high f a).carrier) : a ≤ f x :=
  (closure_minimal (fun _ hx => hx) (isClosed_le continuous_const (continuous_form _))) h

lemma of_closure_low (h : x ∈ closure ((high f a)ᶜ).carrier) : f x ≤ a :=
  (closure_minimal (fun _ hx => (not_le.mp hx).le)
    (isClosed_le (continuous_form _) continuous_const)) h

omit [Fintype I] in
lemma of_closure_low_zero (h : x ∈ closure ((high f a)ᶜ).carrier)
    (hf : f = 0) : f x < a := by
  obtain ⟨_, -, hy⟩ := mem_closure_iff.mp h Set.univ isOpen_univ trivial
  subst f
  exact not_le.mp hy

end

namespace Glass

variable {P Q : Glass I (End X)} {m : End X} {s t : Zone I} {f : Form I} {d : ℝ}

/-- Nonnegative breadth condition: high → high. -/
lemma arrow_high (hp : P.Clipped) (hq : Q.Soft) :
    (∀ a, Q (high f (a+d))ᶜ * m * P (high f a) = 0) ↔
      ∀ x y, P.Contact Q m x y → f x + d ≤ f y := by
  constructor
  · intro h x y k
    by_contra! hc
    obtain ⟨a, ha, he⟩ := exists_between (show f y - d < f x by linarith)
    exact k _ _ (high_mem_nhds he) (low_mem_nhds (sub_lt_iff_lt_add.mp ha)) (h a)
  · intro h a
    by_contra k
    by_cases hf : f = 0
    · obtain ⟨x, hx, y, hy, live⟩ := find_contact hp hq.clipped k
      linarith [of_closure_high hx, of_closure_low_zero hy hf, h x y live]
    · obtain ⟨x, hx, y, hy, live, hy'⟩ := find_contact_left hp hq k hf (a+d)
      exact hy' (by linarith [of_closure_high hx, of_closure_low hy, h x y live])

lemma arrow_low (hp : P.Clipped) (hq : Q.Soft) :
    (∀ a, Q (high f (a+d)) * m * P (high f a)ᶜ = 0) ↔
      ∀ x y, P.Contact Q m x y → f y ≤ f x + d := by
  constructor
  · intro h x y k
    by_contra! hc
    obtain ⟨a, ha, he⟩ := exists_between (show f x < f y - d by linarith)
    exact k _ _ (low_mem_nhds ha) (high_mem_nhds (lt_sub_iff_add_lt.mp he)) (h a)
  · intro h a
    by_contra k
    by_cases hf : f = 0
    · obtain ⟨x, hx, y, hy, live⟩ := find_contact hp hq.clipped k
      linarith [of_closure_low_zero hx hf, of_closure_high hy, h x y live]
    · obtain ⟨x, hx, y, hy, live, hy'⟩ := find_contact_left hp hq k hf (a+d)
      exact hy' (by linarith [of_closure_low hx, of_closure_high hy, h x y live])

omit [Fintype I] [Length C] in
lemma cuts_intertwine :
    m * P s = Q t * m ↔ Q tᶜ * m * P s = 0 ∧ Q t * m * P sᶜ = 0 := by
  rw [Q.compl, sub_mul, one_mul, sub_mul, sub_eq_zero, P.compl, mul_sub, mul_one, sub_eq_zero]
  constructor
  · intro h
    rw [← h, mul_assoc, P.idem]
    exact ⟨rfl, rfl⟩
  · exact fun k => k.1.trans k.2.symm

lemma arrow_exact (hp : P.Clipped) (hq : Q.Soft) :
    (∀ a, m * P (high f a) = Q (high f (a+d)) * m) ↔
      ∀ x y, P.Contact Q m x y → f x + d = f y := by
  simp_rw [cuts_intertwine]
  rw [forall_and, arrow_high hp hq, arrow_low hp hq]
  exact ⟨fun h x y k => (h.1 x y k).antisymm (h.2 _ _ k),
    fun h => ⟨fun x y k => (h x y k).le, fun x y k => (h x y k).ge⟩⟩

lemma arrow_level (hp : P.Clipped) (hq : Q.Soft) :
    (∀ a, m * P (high f a) = Q (high f a) * m) ↔
      ∀ x y, P.Contact Q m x y → f x = f y := by
  simpa using arrow_exact (m := m) (f := f) (d := 0) hp hq

/-- It is enough to intertwine on axes. Uses volume regularity at target. -/
lemma intertwine_ax (hp : P.Clipped) (hq : Q.Soft)
    (h : ∀ i a, m * P (high (ax i) a) = Q (high (ax i) a) * m) :
    ∀ s, m * P s = Q s * m :=
  P.intertwine Q (fun _ =>
    (arrow_level hp hq).mpr (fun x y k =>
      have : x = y := funext (fun i => (arrow_level hp hq).mp (h i) _ _ k)
      congrArg _ this))

attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

lemma Soft.commutes (hp : P.Soft)
    (h : ∀ i a, Commute m (P (high (ax i) a))) (s) : Commute m (P s) :=
  intertwine_ax hp.clipped hp h s

lemma eq_of_ax (hq : Q.Soft) (h : ∀ i a, P (high (ax i) a) = Q (high (ax i) a)) :
    P = Q := by
  have hp := P.clipped_of Q hq.clipped h
  exact Glass.ext (funext (fun s => by
    simpa using intertwine_ax (m := 1) hp hq (by simp [h]) s))

end Glass

namespace Geometry

variable (D : Geometry I X)
variable {u v : Series I X} {s t : Zone I} {a b d e : ℝ} {f g : Form I} {M N : LM I (End X)}

/-- Contact in some input and output cell, for a Laurent matrix. -/
def Contact (M : LM I (End X)) (x y : I → ℝ) : Prop :=
  ∃ i j, (D.glass j).Contact (D.glass i) (M.entry i j) x y

lemma entry_cut_mul (s) (M : LM I (End X)) (i j) :
    (D.cut s * M).entry i j = D.proj i s * M.entry i j :=
  (D.cut_diagonal s).mul_entry ..

lemma entry_mul_cut (M : LM I (End X)) (s) (i j) :
    (M * D.cut s).entry i j = M.entry i j * D.proj j s :=
  (D.cut_diagonal s).entry_mul ..

lemma raises_zero_iff : D.Raises M f d ↔
    ∀ a, D.cut (high f (a+d))ᶜ * M * D.cut (high f a) = 0 := by
  simp only [Raises, mul_assoc, cut_compl, sub_mul, one_mul, sub_eq_zero]
  exact forall_congr' (fun _ => eq_comm)

lemma raises_entry : D.Raises M f d ↔
    ∀ i j a, D.proj i (high f (a+d))ᶜ * M.entry i j * D.proj j (high f a) = 0 := by
  simp only [raises_zero_iff, LM.ext_iff, entry_mul_cut, entry_cut_mul, LM.entry_zero]
  exact ⟨fun h i j a => h a i j, fun h a i j => h i j a⟩

lemma slides_entry : D.Slides M f d ↔
    ∀ i j a, M.entry i j * D.proj j (high f a) = D.proj i (high f (a+d)) * M.entry i j := by
  simp only [Slides, LM.ext_iff, entry_mul_cut, entry_cut_mul]
  exact ⟨fun h i j a => h a i j, fun h a i j => h i j a⟩

lemma level_entry : D.Level M f ↔
    ∀ i j a, M.entry i j * D.proj j (high f a) = D.proj i (high f a) * M.entry i j := by
  simp [← slides_zero_iff, slides_entry]

lemma raises_contact : D.Raises M f d ↔
    ∀ x y, D.Contact M x y → f x + d ≤ f y := by
  rw [raises_entry]
  simp_rw [← D.glass_apply]
  simp only [Glass.arrow_high (D.clipped _) (D.soft _)]
  exact ⟨fun h x y ⟨i,j,k⟩ => h i j x y k,
    fun h i j x y k => h x y ⟨i, j, k⟩⟩

lemma slides_contact : D.Slides M f d ↔
    ∀ x y, D.Contact M x y → f x + d = f y := by
  rw [slides_entry]
  simp_rw [← D.glass_apply]
  simp only [Glass.arrow_exact (D.clipped _) (D.soft _)]
  exact ⟨fun h x y ⟨i,j,k⟩ => h i j x y k,
    fun h i j x y k => h x y ⟨i, j, k⟩⟩

lemma level_contact : D.Level M f ↔
    ∀ x y, D.Contact M x y → f x = f y := by
  simp [← slides_zero_iff, slides_contact]

variable {D} {x y : I → ℝ}

lemma Raises.contact (h : D.Raises M f d) (k : D.Contact M x y) : f x + d ≤ f y :=
  D.raises_contact.mp h x y k

lemma Slides.contact (h : D.Slides M f d) (k : D.Contact M x y) : f x + d = f y :=
  D.slides_contact.mp h x y k

lemma Level.contact (h : D.Level M f) (k : D.Contact M x y) : f x = f y :=
  D.level_contact.mp h x y k

end Geometry
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
