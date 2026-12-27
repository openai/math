module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Coast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fee
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI

/-!
# Short-edge transport fee

Move from x to y. Even for dual transport, we pay at x.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open P2 Common SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter

def green : Level := (Level.exists_mem iQbar).choose

lemma green_gauss {g : GQ} (h : green.res g = 1) : gaussChar g = 1 := by
  rw [gaussChar_eq_one, mem_gaussSub]
  let z : green := ⟨iQbar,(Level.exists_mem iQbar).choose_spec⟩
  change g z = z
  rw [← Level.coe_res, h]
  rfl

variable {α : Type} {u : α → ℝ} {E : Edge u} {sign : α → Bool}

@[expose] def Edge.Green (E : Edge u) : Prop :=
  ∀ i z, E.s i z ≠ 0 → gaussChar z.g = 1

theorem Edge.Faces.green (h : E.Faces Short.green sign) : E.Green :=
  fun i z hz => green_gauss (h i z hz).1

theorem Edge.Faces.forward (h : E.Faces Short.green sign) (i) {c : ℝ}
    (hc : E.ε i ≤ Real.exp c) :
    if sign i then Forward (E.s i) c c else Forward (E.s i).transpose c c := by
  have he : E.ε i ^ 2 ≤ E.ε i := by nlinarith [E.ε_unit.pos i,E.ε_small i]
  split
  next hs =>
    exact fun z hz => ⟨(E.left.thickness i z).trans (he.trans hc),
      le_add_of_nonneg_right (by simpa [hs] using (h i z hz.ne').2)⟩

  next hs =>
    intro z hz
    rw [Seam.toProfile_transpose,Profile.transpose_apply] at hz
    exact ⟨(E.right.thickness i z).trans (he.trans hc),
      le_add_of_nonneg_right (by simpa [hs] using (h i z⁻¹ (right_ne_zero_of_mul hz.ne')).2)⟩

theorem Edge.span (E : Edge u) (i) : HasSpan (E.s i) (1/4) := by
  intro z t hz ht
  have p := (abs_le.mp (E.left.radius i z hz.ne')).2
  have q := (abs_le.mp (E.left.radius i t ht.ne')).1
  nlinarith [E.ε_unit.pos i,E.ε_small i]

private theorem small_fee (a : Primary) :
    ∃ p : Pole, 0 ≤ p ∧ p.IsPin ∧ apart p Pole.H ∧
    ∀ q, ¬a.obj.GoodAt q →
      (1/4 + a.edgeC q * Real.log q) • Pole.atBase (.finite (ratPlace q)) ≤ p := by
  have h : {q | ¬a.obj.GoodAt q}.Finite := a.eventually_goodAt
  let f q := (1/4 + a.edgeC q * Real.log (q : ℝ)) • Pole.atBase (.finite (ratPlace q))
  have hf q : 0 ≤ f q := by
    have := a.two_le_edgeC q
    have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast q.property.one_le)
    exact smul_nonneg (by bound) (Pole.atBase_nonneg _)
  refine ⟨_, Finset.sum_nonneg (s := h.toFinset) fun q _ => hf q,
    Pole.IsPin.sum fun q _ => (Pole.isPin_atBase _).smul _, ?_,
    fun q hq => Finset.single_le_sum (f := f) (fun q _ => hf q) (h.mem_toFinset.mpr hq)⟩

  rw [Pole.apart_def]; rintro (x|x)
  · by_cases hx : x.base = .infinite ratInf
    · left; simp [f, Pole.sum_apply, Pole.atBase_inl, hx]
    · right; simp [Pole.H,Pole.atBase_inl,hx]
  · right; simp [Pole.H]

theorem tiny.postage (u : α → ℝ) (a : Primary) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ ε in tiny u, ∀ E : Edge u, E.ε = ε → E.Green →
    ∃ p : Ctrl u Pole, 0 ≤ p ∧ (∀ i, apart (p i) Pole.H) ∧
      (∀ i, mass (p i) ≤ t * ε i) ∧ ∀ i, Pays a (E.s i) true (p i) := by
  obtain ⟨q, hq, hpin, happ, h⟩ := small_fee a
  filter_upwards [tiny.mul_le (ExpLin.const u (mass q)) (UnitScale.const u ht)]
  rintro ε hε E rfl hg
  refine ⟨(E.ε * E.ε) • Ctrl.const u q,
    fun i => smul_nonneg (mul_nonneg (E.ε_nonneg i) (E.ε_nonneg i)) hq, ?_, ?_, ?_⟩
  · intro i
    rw [Pole.apart_def]
    intro x
    exact (Pole.apart_def.mp happ x).imp_left fun h => by simp [h]
  · intro i
    simpa [mul_assoc,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_left (hε i) (E.ε_nonneg i)

  · intro i
    change Pays _ _ _ ((_ * _) • q)
    rw [← pow_two]
    refine ⟨1/4, (E.ε i)^2, smul_nonneg (sq_nonneg _) hq,
      hpin.smul _, by norm_num, sq_nonneg _, E.span i, E.left.thickness i, .inl ?_, ?_⟩
    · intro z w hz hw; rw [hg i z hz.ne',hg i w hw.ne']
    · intro p
      by_cases g : a.obj.GoodAt p
      · refine .inl ⟨g,(E.span i).singleWinding ?_⟩
        exact le_trans (by have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2); linarith)
          (Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast p.property.two_le))
      · right
        rw [mul_smul]
        exact smul_le_smul_of_nonneg_left (h p g) (sq_nonneg _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
