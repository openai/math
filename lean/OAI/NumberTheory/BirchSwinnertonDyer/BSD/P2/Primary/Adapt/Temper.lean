module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt.Shear

/-!
# Global saturated flag reduction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt

open Matrix Real
open scoped Classical

variable {I : Type} [DecidableEq I] [Fintype I]
variable {F : Shire}

/-- Global integral matrix; uniform inverse denominator; locally
unimodular on S. -/
structure Robust (S : Finset (FPlace F)) (D : ℕ) (J : Matrix I I Qbar) : Prop where
  over : Defined F.K J
  ne : J.det ≠ 0
  whole (v : AbsPlace) (hv : ¬v.IsArch) : Whole v J
  denominator (v : AbsPlace) (hv : ¬v.IsArch) : Whole v ((D : Qbar) • J⁻¹)
  unit (v : AbsPlace) (t : Target S v) : v.abs J.det = 1

/-- A row fee suffices if there is a profile of affordable width bounding
the given row applied to sup-unit inputs in the preceding kernel. -/
def rowFee (A : Matrix I I Qbar) (key : I → ℕ) (i : I) (b : ℝ) : Prop :=
  ∃ p : Pole, p.IsPin ∧ p.width ≤ b ∧
    ∀ (v : AbsPlace) (c), (∀ j, v.abs (c j) ≤ 1) →
      (∀ j, key j < key i → (A *ᵥ c) j = 0) → v.abs ((A *ᵥ c) i) ≤ exp (p (.inl v))

structure Temper (S : Finset (FPlace F)) (D : ℕ) (R : ℝ)
    (A : Matrix I I Qbar) (key : I → ℕ) (J : Matrix I I Qbar) : Prop
    extends Robust S D J where
  lower : ∃ U, Lower key U ∧ J = U * A
  bound (i j : I) (b : ℝ) (fees : ∀ k, key k ≤ key i → rowFee A key k b)
    (v : AbsPlace) (hv : v.IsArch) :
    v.abs (J i j) ≤ exp (b + R + log (Fintype.card I))


private lemma finite_ratio {S : Finset (FPlace F)} {v : AbsPlace} (hv : ¬v.IsArch)
    {key : I → ℕ} (hk : Function.Injective key)
    {A T W : Matrix I I Qbar} (ht : Settle A key F (F.sub v) T) {r}
    (hw : Shear key r v W) {D : ℕ} (pos : 0 < D)
    {f : I → Qbar} (lo : ∀ i, v.abs D ≤ v.abs (f i)) (hi : ∀ i, v.abs (f i) ≤ 1)
    (un : Target S v → ∀ i, v.abs (f i) = 1) :
    let J := W * (diagonal f * (T * A))
    Whole v J ∧ Whole v ((D:Qbar) • J⁻¹) ∧ (Target S v → v.abs J.det = 1) := by
  have wt := ht.whole
  have dt := ht.det hk hv
  have ww : Whole v W := fun i j ↦ by simpa [Pole.H_inl,hv] using hw.bound i j
  have dw : v.abs W.det = 1 := by simp [hw.low.det hk, hw.diag]
  have p i : 0 < v.abs (f i) := (v.abs.pos (by exact_mod_cast pos.ne')).trans_le (lo i)
  refine ⟨ww.mul (Whole.mul (fun i j ↦ ?_) wt hv) hv, ?_, fun t ↦ ?_⟩
  · rw [diagonal_apply]; split
    · exact hi _
    · simp
  · rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev, ← Matrix.smul_mul, ← Matrix.mul_smul]
    refine ((wt.inv hv dt).mul ?_ hv).mul (ww.inv hv dw) hv
    have e : (diagonal f)⁻¹ = diagonal f⁻¹ := by
      apply inv_eq_right_inv
      ext i j
      by_cases h : i = j <;> simp [h,v.abs.pos_iff.mp (p j),one_apply]
    intro i j
    rw [e,Matrix.smul_apply,smul_eq_mul,diagonal_apply]
    split
    · rw [Pi.inv_apply, ← div_eq_mul_inv,map_div₀,div_le_one (p _)]
      exact lo _
    · simp
  · rw [det_mul,det_mul,map_mul,map_mul,dw,dt,det_diagonal,map_prod]
    simp [un t]


theorem temper (S : Finset (FPlace F)) :
    ∃ D : ℕ, 0 < D ∧ ∃ R : ℝ,
    ∀ {I : Type} [DecidableEq I] [Fintype I] (A : Matrix I I Qbar) (key : I → ℕ),
    Defined F.K A → A.det ≠ 0 → Function.Injective key → ∃ J, Temper S D R A key J := by
  obtain ⟨D,pos,K,cal⟩ := calibrate S
  obtain ⟨r,hr,round⟩ := round F
  refine ⟨D,pos,K + log D + r, ?_⟩
  intro I dec fin A key oa da hk
  obtain ⟨T,ft,ht⟩ := settle key oa da
  choose d gauge using fun i ↦ cal _ (finite_comp ft (fun M ↦ M i i))
    (fun w ↦ (ht w i).mem _) (fun w ↦ (ht w i).ne)
  let f w i := d i / T w i i
  let V w := diagonal (f w) * T w
  have ov w : Defined F.K (V w) := by
    intro i j; unfold V; rw [diagonal_mul]
    exact mul_mem (div_mem (gauge _).mem ((ht w i).mem _)) ((ht w i).mem _)
  have lv w : Lower key (V w) := by
    intro i j e; unfold V; rw [diagonal_mul,(ht w i).low _ e,mul_zero]
  have dv w i : V w i i = d i := by simp [V,f,(ht w i).ne]
  have nd i := (gauge i).ne
  obtain ⟨U,ou,lu,du,h⟩ := glue hr round hk V
    (finite_comp ft (fun M ↦ diagonal (fun i ↦ d i / M i i) * M)) ov lv d dv nd
  let J := U * A
  have e (v : AbsPlace) : ∃ W, Shear key r v W ∧
      J = W * (diagonal (f (F.sub v)) * (T (F.sub v) * A)) := by
    obtain ⟨W,hw,ew⟩ := h v
    exact ⟨W,hw, by unfold J; rw [← ew]; simp [V,mul_assoc]⟩
  have ff (v : AbsPlace) (hv : ¬v.IsArch) :
      Whole v J ∧ Whole v ((D:Qbar) • J⁻¹) ∧ (Target S v → v.abs J.det = 1) := by
    obtain ⟨W,hw,ew⟩ := e v
    rw [ew]
    exact finite_ratio hv hk (ht _) hw pos (fun i ↦ (gauge i).lower v hv)
      (fun i ↦ (gauge i).upper v hv) (fun t i ↦ (gauge i).tight v t)
  refine ⟨J, ⟨ou.mul oa,?_,fun v hv ↦ (ff v hv).1,fun v hv ↦ (ff v hv).2.1,?_⟩,
    ⟨U,lu,rfl⟩,?_⟩
  · simp [J,lu.det hk,du,Finset.prod_eq_zero_iff,nd,da]
  · intro v t
    obtain ⟨w,_,ew⟩ := t
    exact (ff v (Shire.nonarch ew)).2.2 ⟨w,‹_›,ew⟩
  intro i j b fees v hv
  obtain ⟨W,hw,ew⟩ := e v
  have : Nonempty I := ⟨i⟩
  rw [ew,Matrix.mul_apply,exp_add,exp_log (by positivity),mul_comm,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (v.abs.sum_le ..).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rcases lt_or_ge (key i) (key k) with gt | le
  · rw [hw.low _ _ gt, zero_mul,map_zero]; positivity
  obtain ⟨p,hp,bp,g⟩ := fees k le
  have low (w : AbsPlace) : w.abs ((T (F.sub w) k k)⁻¹) ≤ exp (p (.inl w)) := by
    obtain ⟨c,bnd,van,lead⟩ := (ht _ k).pivot w rfl
    rw [← lead]
    exact g w c bnd van
  have bw : v.abs (W i k) ≤ exp r := by simpa [Pole.H_inl,hv] using hw.bound i k
  rw [diagonal_mul,map_mul,map_mul, ← add_assoc b,add_comm _ r,exp_add]
  refine mul_le_mul bw ?_ (mul_nonneg (v.abs.nonneg _) (v.abs.nonneg _)) (exp_nonneg _)
  apply (mul_le_of_le_one_right (v.abs.nonneg _) ((ht _).whole k j)).trans
  exact ((gauge k).bound pos (fun w ↦ (ht w k).ne) p hp low v hv).trans
    (exp_le_exp.mpr (add_le_add bp le_rfl))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt
