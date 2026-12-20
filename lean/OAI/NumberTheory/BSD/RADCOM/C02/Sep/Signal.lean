module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Triangle
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

/-!
# Adding branches by a signal

Signal between center and transverse site has a soft cost.
Used to add unit columns cheaply at low scores, and to bound
the loss in passing to untagged concatenations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare
open OAI.NumberTheory.HeckeWeil T
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft View)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Real
open QBox
open scoped Classical

variable {I : Type} [Fintype I]

lemma soft_real [Nonempty I] {d : ℝ} (hd : 0 < d) (s : I → ℝ) :
    soft d (fun i => ↑(s i)) = ↑(d * log (∑ i, exp (s i / d))) := by
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft, ite_eq_right hd.ne']
  simp_rw [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_coe, ← div_eq_inv_mul]
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_of_ne_zero (by positivity), OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe]

lemma cloud_dist (x y : Plane) : dist (cloud 1 x) (cloud 1 y) = dist x y := by
  simp [cloud]

variable (f : Fare) [Price.ScoreRules] [WidthRules]

lemma score_diagonal {X : Type} [Finite X] {V : View Site X} (hV : V.Separates)
    {s} (hs : V.Score s) {T : X → ℚ} (x : I → X) (a b : Site)
    (rel : ∀ v i j, V.rel v (x i) (x j) ↔ (v = a ∨ v = b → i = j))
    (cov : ∀ l, T l ≠ 0 → l ∈ Set.range x)
    (col : ∀ i, T (x i) = 1) :
    f.price.score V s T = soft (dist a b) (fun i => ↑(s (x i))) := by
  let W := View.copies {a,b} (id : I → I)
  have hw : W.Separates := fun _ _ h => h a (by simp)
  have ht : W.Score (s ∘ x) := .site a fun _ _ h => congrArg (s ∘ x) (h (by simp))
  rw [Price.score_congr f.price hV hw hs ht (U := fun _ => 1) x id
    (by simp [rel, W, View.rel_copies]) cov (fun _ _ => ⟨_,rfl⟩) (fun _ => rfl) col]
  unfold W
  rw [Price.score_ghz _ (by simp)]
  simp [width_pair]
  congr! 1

variable [Nonempty I] [Law.VolRules]

private abbrev signal (s : I → ℝ) : QBox Unit I where
  C := I
  s := s
  col i _ j := if j = i then 1 else 0

omit [Price.ScoreRules] [WidthRules] [Law.VolRules] in
private lemma full_signal (s : I → ℝ) : (signal s).Full := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact full_iff.mpr fun b hb _ => by simpa [signal] using hb i i

private lemma w_signal (s : I → ℝ) :
    f.w (signal s) = f.h * log (∑ i, exp (s i / f.h)) := by
  rw [w_def, Law.vol_subsingleton _ _ _ ()]
  let g := (signal s).plant f.z
  let V := g.view.map (cloud 1)
  have hv : V.Separates := fun _ _ h => g.sep (fun p => h _ p rfl)
  change f.price.scoreReal V g.s (g.T ()) = _
  unfold Price.scoreReal
  rw [f.score_diagonal hv (g.hs.map _) (fun i : I => (i,i)) (cloud 1 0) (cloud 1 f.z)]
  · rw [cloud_dist, dist_zero_left, soft_real (norm_pos_iff.mpr f.nz)]
    rfl
  · intro v i j
    constructor
    · rintro h (rfl|rfl)
      · exact (h _ rfl).1 rfl
      · exact (h _ rfl).2 rfl
    · rintro h p rfl
      exact ⟨by rintro rfl; exact h (.inl rfl), by rintro rfl; exact h (.inr rfl)⟩
  · rintro ⟨i,j⟩ h
    simp [g, plant, signal] at h
    subst j; exact ⟨i,rfl⟩
  · simp [g, plant, signal]

variable {A E F : Type} [Finite A] [Nonempty A] [Finite E] [Finite F]
variable {x : QBox A E} {y : QBox A F}

/-- Send one of many signals, selecting a transverse map and a shift. -/
lemma w_call (hx : x.Full) (hy : y.Full) (s : I → ℝ)
    (p : I → (E → ℚ) →ₗ[ℚ] (F → ℚ))
    (h : ∀ z : QBox A F, (∀ i, (x.pass (p i)).shift (s i) ≤ z) → y ≤ z) :
    f.w y ≤ f.w x + f.h * log (∑ i, exp (s i / f.h)) := by
  let o := signal s
  let w := (x.prod o).perm (Equiv.prodPUnit _)
  rw [← w_signal, ← w_prod _ hx (full_signal s), ← w_perm _ _ (Equiv.prodPUnit _)]
  let r : (E × I → ℚ) →ₗ[ℚ] (F → ℚ) :=
    ∑ i, (p i).comp (.funLeft ℚ ℚ (fun e => (e,i)))
  refine f.w_pass hy r (h _ fun i => le_of_columns fun c => ?_)
  refine ((w.pass r).column (c,i)).like (fun a j => ?_)
  have hc (k : I) :
      LinearMap.funLeft ℚ ℚ (fun e => (e,k)) (w.col (c,i) a) =
        if k = i then x.col c a else 0 := by
    funext e
    change x.col c a e * (if k = i then 1 else 0) = _
    split <;> simp
  change p i (x.col c a) j = r (w.col (c,i) a) j
  simp only [r, LinearMap.sum_apply, LinearMap.comp_apply, hc]
  simp [apply_ite, ite_apply]

lemma w_tag_le (hx : x.Full) (y : QBox A E) :
    f.w (x.tag y) ≤ f.w (x.concat y) + f.h := by
  refine (f.w_call (hx.concat y) (hx.tag y) (fun _ : Bool => 0)
    (fun i => if i then putR E E else putL E E) ?_).trans ?_
  · intro z hz
    simp only [shift_zero] at hz
    exact concat_le ((pass_mono (le_concat_left x y) _).trans (hz false))
      ((pass_mono (le_concat_right x y) _).trans (hz true))

  · apply add_le_add le_rfl
    conv_rhs => rw [← mul_one f.h]
    apply mul_le_mul_of_nonneg_left _ f.pos.le
    simp
    exact (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

end OAI.NumberTheory.BSD.RADCOM.Sep.Fare

namespace OAI.NumberTheory.BSD.RADCOM.QBox
open scoped Classical

variable {A E : Type} {x y : QBox A E}

/-- Each row is individually lit up: we can make a column
at score 0 with a slice singling it out. -/
def Lit (x : QBox A E) : Prop :=
  ∀ a : A, ∃ v, x.Has v 0 ∧ ∃ i, ∀ b, v b i = if b = a then 1 else 0

lemma Lit.mono (hx : x.Lit) (h : x ≤ y) : y.Lit :=
  fun a => (hx a).imp fun _ hv => ⟨hv.1.mono h, hv.2⟩

lemma Lit.full [Finite A] (hx : x.Lit) : x.Full := by
  let := Fintype.ofFinite A
  refine full_iff.mpr fun b hb a => ?_
  obtain ⟨v,hv,i,h⟩ := hx a
  simpa [h] using hv.sum_zero i (fun c => hb c i)

end OAI.NumberTheory.BSD.RADCOM.QBox

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare
open OAI.NumberTheory.HeckeWeil T Real QBox
open scoped Classical

lemma w_add_units [Price.ScoreRules] [WidthRules] [Law.VolRules] (f : Fare)
    {A E : Type} [Fintype A] [Nonempty A] [Fintype E] {x : QBox A E} (hx : x.Lit) (s : ℝ) :
    f.w (x.concat ((units A E).shift s)) ≤
      f.w x + f.h * ((Fintype.card E : ℝ)^2 * exp (s / f.h)) := by
  let p (i j : E) : (E → ℚ) →ₗ[ℚ] (E → ℚ) :=
    { toFun := fun v k => if k = j then v i else 0
      map_add' := by intros; ext; simp; split <;> simp
      map_smul' := by intros; ext; simp }
  refine (f.w_call hx.full (hx.full.concat _)
    (I := Unit ⊕ E × E) (Sum.elim (fun _ => 0) (fun _ => s))
    (Sum.elim (fun _ => .id) (fun t => p t.1 t.2)) ?_).trans ?_
  · intro z hz
    have : x.shift 0 ≤ z := hz (.inl ())
    rw [shift_zero] at this
    refine concat_le this (le_of_columns ?_)
    rintro ⟨a,j⟩
    obtain ⟨v,hv,i,h⟩ := hx a
    refine (((hv.pass (p i j)).shift s).mono (hz (.inr (i,j)))).like (fun b k => ?_)
    simp [shift, units, delta, p, h, ite_and]
    split_ifs <;> rfl
  · refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ f.pos.le)
    simp [sq]
    exact (log_le_sub_one_of_pos (by positivity)).trans (by simp)

end OAI.NumberTheory.BSD.RADCOM.Sep.Fare
