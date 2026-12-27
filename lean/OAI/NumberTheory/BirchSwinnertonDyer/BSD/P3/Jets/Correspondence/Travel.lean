module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Comparison


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets

namespace Correspondence

variable {L M : Type*} [CompleteLattice L] [CompleteLattice M] (W : Correspondence L M)

/-- A possible pair of flags to add to a test (unlike `flags`, allows
the trivial pair). -/
def Weak (f : ℝ → L) (f' : ℝ → M) : Prop :=
  ∀ {g g'}, W.flags g g' → W.flags (f ⊓ g) (f' ⊓ g')

theorem weak {f f'} (h : W.flags f f') : W.Weak f f' := fun e => W.flags_inf h e

theorem weak_top : W.Weak ⊤ ⊤ := by simp [Weak]

theorem weak_inf {f f' g g'} (h : W.Weak f f') (k : W.Weak g g') :
    W.Weak (f ⊓ g) (f' ⊓ g') := by
  intro _ _ e; rw [inf_assoc, inf_assoc]; exact h (k e)

theorem weak_iInf {ι : Type*} [Finite ι] {f : ι → ℝ → L} {g : ι → ℝ → M}
    (h : ∀ i, W.Weak (f i) (g i)) :
    W.Weak (fun t => ⨅ i, f i t) (fun t => ⨅ i, g i t) := by
  cases isEmpty_or_nonempty ι
  · simp only [iInf_of_empty]; exact W.weak_top
  · intro _ _ e
    have := W.flags_iInf (fun i => h i e)
    simp only [Pi.inf_apply, ← iInf_inf] at this
    exact this

def ContinuousDown (M : Type*) [CompleteLattice M] : Prop :=
  ∀ {ι : Type} [Nonempty ι] (x : M) {f : ι → M}, Directed (· ≥ ·) f →
    x ⊔ (⨅ i, f i) = ⨅ i, x ⊔ f i

theorem path (down : ContinuousDown M) {u : ℝ} (hu : 0 ≤ u)
    {f f' g g' z z' x x' s}
    (hf : W.flags f f') (hg : W.Weak g g') (hz : W.flags z z')
    (hx : W.pair x x') {b : ℝ} (hb : 0 < b) (hend : f (-b) = ⊤)
    (h : ∀ r : ℝ, x ≤ f (-r) ⊔ (g r ⊓ z s)) :
    x' ≤ f' (-u) ⊔ (g' u ⊓ z' s) := by
  have e : z' s = ⨅ t : Set.Iio s, z' t := by rw [iInf_subtype]; exact (W.left hz).2 s
  rw [e, inf_iInf, down]
  · refine le_iInf fun t => ?_
    let a := (s-t.1) / b
    have ha : 0 < a := div_pos (sub_pos.mpr t.2) hb
    have he := W.all_split hf (hg (W.affine hz t.1 a ha)) hx
    have temp : ∀ r, x ≤ f r ⊔ (g (-r) ⊓ z (t.1 + a * -r)) := by
      intro r
      rcases le_total b (-r) with le | le
      · exact le_sup_of_le_left (le_trans (hend.symm ▸ le_top)
          ((W.left hf).1.anti (by linarith)))
      · have hs : t.1 + a * -r ≤ s := by
          have : a*b = s-t.1 := div_mul_cancel₀ _ hb.ne'
          nlinarith
        simpa only [neg_neg] using (h (-r)).trans
          (sup_le_sup le_rfl (inf_le_inf le_rfl ((W.left hz).1.anti hs)))
    specialize he temp (-u)
    rw [neg_neg, Pi.inf_apply] at he
    exact he.trans (sup_le_sup le_rfl (inf_le_inf le_rfl
      ((W.left hz).2.anti (show t.1 ≤ t.1+a*u by nlinarith))))
  · exact fun i j => ⟨max i j, inf_le_inf_left _ ((W.left hz).2.anti (le_max_left ..)),
      inf_le_inf_left _ ((W.left hz).2.anti (le_max_right ..))⟩

theorem perturb (down : ContinuousDown M)
    {I : Type*} [Finite I] {J : I → ℝ → L} {J' : I → ℝ → M}
    {d : I → ℝ} (pos : ∀ i, 0 < d i) (flags : ∀ i, W.flags (J i) (J' i))
    (zero : ∀ i, J i 0 = ⊤)
    {z z' x x' s} (hz : W.flags z z') (hx : W.pair x x') (le : x ≤ z s)
    (S : Set I)
    (h : ∀ t : ℝ, |t| < 1 →
      x ≤ (⨅ i ∈ S, J i (d i * (1+t))) ⊔ ((⨅ i ∉ S, J i (d i * (1-t))) ⊓ z s)) :
    x' ≤ (⨅ i ∈ S, J' i (d i)) ⊔ ((⨅ i ∉ S, J' i (d i)) ⊓ z' s) := by
  rcases Set.eq_empty_or_nonempty S with rfl | hn
  · simp
  have := hn.to_subtype
  let F (A : Set I) t := ⨅ i : A, J i (d i * (1+t))
  let F' (A : Set I) t := ⨅ i : A, J' i (d i * (1+t))
  have roll i : W.flags (fun t => J i (d i * (1+t))) (fun t => J' i (d i * (1+t))) := by
    simpa only [mul_add, mul_one] using W.affine (flags i) (d i) (d i) (pos i)
  have first : W.flags (F S) (F' S) := W.flags_iInf fun i => roll i
  have second : W.Weak (F Sᶜ) (F' Sᶜ) :=
    W.weak_iInf fun i : (Sᶜ : Set I) => W.weak (roll i)
  have ends A {t : ℝ} (ht : t ≤ -1) : F A t = ⊤ := by
    refine top_unique (le_iInf fun i => (zero i).ge.trans ((W.left (flags i)).1.anti ?_))
    exact mul_nonpos_of_nonneg_of_nonpos (pos i).le (by linarith)
  suffices x' ≤ F' S (-0) ⊔ (F' Sᶜ 0 ⊓ z' s) by simpa [F',iInf_subtype] using this
  apply W.path down le_rfl first second hz hx zero_lt_one (ends _ le_rfl)
  intro r
  rcases le_or_gt r (-1) with hr | hr
  · rw [ends _ hr, top_inf_eq]
    exact le.trans le_sup_right
  rcases le_or_gt (-r) (-1) with kr | kr
  · rw [ends _ kr]
    exact le_sup_of_le_left le_top
  simpa [F,iInf_subtype] using h (-r) (by rw [abs_lt]; constructor <;> linarith)

end Correspondence

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets
