module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Scaling

/-!
# Separately homogeneous cost: inequalities follow adjusted widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {P : Type*} [AddCommGroup P] [Fuel P]

/-- Linear on nonnegative widths in each axis, zero at negative. -/
def Axial (t : Weight) (f : Box P → ℝ) : Prop :=
  ∀ B i, ∃ c : ℝ, ∀ z, f (put B i z) = max (t.w i + mass z) 0 * c

theorem Axial.sub {t} {f g : Box P → ℝ} (h : Axial t f) (k : Axial t g) :
    Axial t (fun B => f B - g B) := by
  intro B i
  obtain ⟨c,m⟩ := h B i
  obtain ⟨d,n⟩ := k B i
  exact ⟨c-d,fun z => by dsimp only; rw [m,n,mul_sub]⟩

theorem axial_vol (t : Weight) : Axial t (fun B : Box P => (t.atBox B).vol) := by
  intro B i
  refine ⟨(t.atBox B).coeff {i},fun z => ?_⟩
  dsimp only
  rw [Weight.vol_one _ i,t.atBox_w,put_at,put,t.coeff_cut (by simp)]

variable [Lattice P] [Flowing P]

private theorem slope_le {a b c d : ℝ}
    (h : ∀ r : ℝ, max (a+r) 0 * c ≤ max (b+r) 0 * d) :
    c ≤ d := by
  by_contra! lt
  obtain ⟨r,p⟩ := exists_gt (max (max (-a) (-b)) ((b*d-a*c)/(c-d)))
  rw [max_lt_iff,max_lt_iff,div_lt_iff₀ (sub_pos.mpr lt)] at p
  have l := h r
  rw [max_eq_left (by linarith),max_eq_left (by linarith)] at l
  linarith

theorem Axial.compare {t u} {f g : Box P → ℝ}
    (h : Axial t f) (k : Axial u g) (le : ∀ B, f B ≤ g B)
    {B C} (w : (t.atBox B).w = (u.atBox C).w) :
    f B ≤ g C := by
  have aux (s : Finset ℕ) (B C : Box P) (eq : ∀ i ∈ s, (t.atBox B).w i = (u.atBox C).w i)
      (off : ∀ i, i ∉ s → B i = C i) : f B ≤ g C := by
    induction s using Finset.induction_on generalizing B C with
    | empty =>
      rw [show B = C from Finsupp.ext (fun i => off i (Finset.notMem_empty _))]
      exact le _
    | @insert i s n ih =>
      obtain ⟨c,p⟩ := h B i
      obtain ⟨d,q⟩ := k C i
      have back := p (B i)
      have back' := q (C i)
      rw [put_self rfl,← Weight.atBox_w] at back back'
      rw [back,back',eq i (Finset.mem_insert_self ..)]
      refine mul_le_mul_of_nonneg_left (slope_le (a := t.w i) (b := u.w i) ?_)
        (le_max_right ..)
      intro r
      obtain ⟨z,w⟩ := money_eq (P := P) r
      rw [← w, ← p, ← q]
      apply ih
      · intro j hj
        have ne : i ≠ j := fun e => n (e.symm ▸ hj)
        rw [put,t.w_away ne,put,u.w_away ne]
        exact eq j (Finset.mem_insert_of_mem hj)
      intro j hj
      by_cases e : i = j
      · subst j; rw [put_at,put_at]
      rw [put_away e,put_away e]
      exact off j (by simp [Ne.symm e,hj])
  apply aux (B-C).support B C (fun _ _ => by rw [w])
  intro i hi
  simpa [sub_eq_zero] using hi

/-- Any finite drift is realized by some box. -/
theorem drift_surjective : Function.Surjective (drift : Box P →+ Box ℝ) := by
  classical
  choose f h using money_eq (P := P)
  let g := fun r => f r - f 0
  intro b
  refine ⟨Finsupp.mapRange g (sub_self _) b, Finsupp.ext fun i => ?_⟩
  rw [drift_apply,Finsupp.mapRange_apply]
  simp [g,h]

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
