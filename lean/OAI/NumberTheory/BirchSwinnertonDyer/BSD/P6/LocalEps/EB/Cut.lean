module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Price

/-!
# Metric estimates on prices

Elementary ultrametric linear algebra. For a pure complex with differentials
of norm bounded by 1 and admitting approximate-isometric lifting, we
construct cheap frames and bound price in terms of representative norms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB

open Module

variable (p : Nat.Primes) {K : Type} [NormedField K] [IsUltrametricDist K]
variable {ι κ : Type}

/-- log base p -/
def lg (x : ℝ) := Real.log x / Real.log (p : ℕ)

lemma lg_mul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    lg p (r*s) = lg p r + lg p s := by
  simp [lg, Real.log_mul hr.ne' hs.ne', add_div]

lemma lg_pow (r : ℝ) (n : ℕ) : lg p (r^n) = n * lg p r := by simp [lg, mul_div_assoc]

lemma lg_one : lg p 1 = 0 := by simp [lg]

section
variable {X : Type} [AddCommGroup X] [Module K X]

def Small (b : Basis ι K X) (r : ℝ) (x : X) : Prop :=
  ∀ i, ‖b.repr x i‖ ≤ r

namespace Small
variable {b : Basis ι K X} {r s : ℝ} {x y : X}

omit [IsUltrametricDist K] in
lemma mono (h : Small b r x) (hrs : r ≤ s) : Small b s x := fun i => (h i).trans hrs

omit [IsUltrametricDist K] in
lemma basis (b : Basis ι K X) (i) : Small b 1 (b i) := by
  classical
  intro j
  rw [Basis.repr_self_apply]
  split <;> simp

lemma add (hx : Small b r x) (hy : Small b r y) : Small b r (x + y) := by
  intro i
  rw [map_add, Finsupp.add_apply]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx i) (hy i))

lemma sub (hx : Small b r x) (hy : Small b r y) : Small b r (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add fun i => by simpa using hy i

lemma sum_smul [Fintype κ] {u : κ → X} {a : κ → K} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : ∀ j, ‖a j‖ ≤ r) (hu : ∀ j, Small b s (u j)) :
    Small b (r*s) (∑ j, a j • u j) := by
  intro i
  change ‖b.coord i _‖ ≤ _
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) (fun j _ => ?_)
  rw [map_smul, smul_eq_mul, norm_mul]
  exact mul_le_mul (ha j) (hu j i) (norm_nonneg _) hr

lemma sum_one [Fintype κ] {u : κ → X} {a : κ → K} (hs : 0 ≤ s)
    (ha : ∀ j, ‖a j‖ ≤ 1) (hu : ∀ j, Small b s (u j)) :
    Small b s (∑ j, a j • u j) :=
  (sum_smul zero_le_one hs ha hu).mono (one_mul _).le

lemma one_sum [Fintype κ] {u : κ → X} {a : κ → K} (hr : 0 ≤ r)
    (ha : ∀ j, ‖a j‖ ≤ r) (hu : ∀ j, Small b 1 (u j)) :
    Small b r (∑ j, a j • u j) :=
  (sum_smul hr zero_le_one ha hu).mono (mul_one _).le

end Small

omit [IsUltrametricDist K] in
lemma det_update [DecidableEq ι] [Fintype ι] (a b : Basis ι K X) (i) (x) :
    a.det (Function.update b i x) = a.det b * b.repr x i := by
  have : a.det.toMultilinearMap.toLinearMap b i = a.det b • b.coord i := by
    refine b.ext (fun j => ?_)
    change a.det (Function.update b i (b j)) = a.det b * b.repr (b j) i
    rw [Basis.repr_self_apply]
    split
    · subst j; simp
    · rename_i h
      rw [mul_zero]
      exact a.det.map_eq_zero_of_eq _ (by simp [h]) h
  exact DFunLike.congr_fun this x

omit [IsUltrametricDist K] in
lemma max_basis [Fintype ι] [Fintype κ] (a : Basis ι K X) (v : κ → X)
    (h : Submodule.span K (Set.range v) = ⊤) :
    ∃ (b : Basis ι K X) (t : ι → κ), (∀ i, v (t i) = b i) ∧ ∀ j, Small b 1 (v j) := by
  classical
  obtain ⟨κ',g,-,hg,hl⟩ := exists_linearIndependent' K v
  let d := Basis.mk hl (hg.trans h).ge
  let e := d.indexEquiv a
  have hd : v ∘ (g ∘ e.symm) = ⇑(d.reindex e) :=
    funext fun _ => by rw [Basis.reindex_apply, Basis.mk_apply]; rfl
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ (fun t : ι → κ => ‖a.det (v ∘ t)‖)
    ⟨g ∘ e.symm, Finset.mem_univ _⟩
  have hp : 0 < ‖a.det (v ∘ t)‖ := lt_of_lt_of_le (by
    rw [hd]
    exact norm_pos_iff.mpr (Basis.isUnit_det ..).ne_zero) (ht (g ∘ e.symm) (Finset.mem_univ _))
  obtain ⟨h₁,h₂⟩ := a.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hp))
  let b := Basis.mk h₁ h₂.ge
  have hb : v ∘ t = ⇑b := funext fun _ => (Basis.mk_apply ..).symm
  refine ⟨b, t, congrFun hb, fun j i => ?_⟩
  have e' : v ∘ Function.update t i j = Function.update b i (v j) := by
    rw [← hb]
    funext k
    by_cases hk : k = i <;> simp [hk]
  have hi := ht (Function.update t i j) (Finset.mem_univ _)
  rw [e', det_update, norm_mul, ← hb] at hi
  exact (mul_le_mul_iff_right₀ hp).mp (by rw [mul_one]; exact hi)


lemma weigh_bound [Fintype ι] [Fintype κ] (a : Basis ι K X) (b : Basis κ K X)
    (r : κ → ℝ) (hr : ∀ j, 0 < r j) (h : ∀ j, Small a (r j) (b j)) :
    -(∑ j, lg p (r j)) ≤ weigh p a b := by
  classical
  let e := a.indexEquiv b
  have hd : ‖a.det (b ∘ e)‖ ≤ ∏ j, r j := by
    rw [Basis.det_apply, Matrix.det_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (Finset.prod_nonneg fun j _ => (hr j).le) (fun σ _ => ?_)
    rw [Units.smul_def]
    refine (IsUltrametricDist.norm_zsmul_le ..).trans ?_
    rw [norm_prod, ← Equiv.prod_comp e r]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h (e i) (σ i))
  have hp : 0 < ‖a.det (b ∘ e)‖ := by
    rw [show b ∘ e = ⇑(b.reindex e.symm) by ext; simp]
    exact norm_pos_iff.mpr (Basis.isUnit_det ..).ne_zero
  rw [weigh_eq p _ _ e, pitch, neg_div, neg_le_neg_iff]
  simp only [lg, div_eq_mul_inv, ← Finset.sum_mul, ← Real.log_prod (fun j _ => (hr j).ne')]
  exact mul_le_mul_of_nonneg_right (Real.log_le_log hp hd) (inv_nonneg.mpr (log_prime_pos p).le)

end

variable {I : Tracks}

structure Trim (m : Music K I) (t : ℝ) : Prop where
  one : 1 ≤ t
  pure : m.C.Pure
  d0 (i) : Small m.b1 1 (m.C.d0 (m.b0 i))
  d1 (i) : Small m.b2 1 (m.C.d1 (m.b1 i))
  lift (i) : ∃ y, m.C.d1 y = m.b2 i ∧ Small m.b1 t y
  lower (x) : Small m.b1 t (m.C.d0 x) → Small m.b0 (t*t) x

def Peaked (m : Music K I) (r : ℝ) (a : Basis ι K m.C.H1) : Prop :=
  ∀ i, ∃ z, m.C.q1 z = a i ∧ Small m.b1 r z.val

namespace Trim

variable {m : Music K I} {t : ℝ} (h : Trim m t)
include h

lemma price_lower [Fintype ι] {a : Basis ι K m.C.H1}
    {r : ℝ} (hr : 0 < r) (ha : Peaked m r a) :
    -(Fintype.card ι * lg p r + Fintype.card I.I2 * lg p t) ≤ m.price p a := by
  choose z hz sz using ha
  choose y hy sy using h.lift
  obtain ⟨d,hu,hb⟩ := m.exists_dress_cols h.pure a z hz m.b2 y hy
  rw [d.price, hu, weigh_self, sub_zero]
  let f : (I.I0 ⊕ ι) ⊕ I.I2 → ℝ := Sum.elim (Sum.elim (fun _ => 1) (fun _ => r)) (fun _ => t)
  have e : ∑ j, lg p (f j) = Fintype.card ι * lg p r + Fintype.card I.I2 * lg p t := by
    simp [Fintype.sum_sum_type, f, lg_one]
  rw [← e]
  refine weigh_bound p _ _ f ?_ ?_
  · rintro ((i|i)|i)
    · exact zero_lt_one
    · exact hr
    · exact zero_lt_one.trans_le h.one
  · rw [hb]
    rintro ((i|i)|i)
    · exact h.d0 _
    · exact sz _
    · exact sy _


lemma cheap [Fintype ι] (a : Basis ι K m.C.H1) :
    ∃ b : Basis ι K m.C.H1, Peaked m t b ∧
        m.price p b ≤ Fintype.card I.I1 * lg p (t*t) := by
  have ht : 0 < t := zero_lt_one.trans_le h.one
  have tt : 1 ≤ t*t := one_le_mul_of_one_le_of_one_le h.one h.one
  choose y hy sy using h.lift
  let l := m.b2.constr K y
  have e : m.C.d1.comp l = LinearMap.id := m.b2.ext fun i => by
    rw [LinearMap.comp_apply, LinearMap.id_apply, Basis.constr_basis, hy]
  have el (x) : l x = ∑ j, m.b2.repr x j • y j := by
    calc
      _ = l (∑ j, m.b2.repr x j • m.b2 j) := by rw [Basis.sum_repr]
      _ = _ := by simp [l]
  let z := (LinearMap.id - l.comp m.C.d1).codRestrict m.C.Z
    (fun x => show m.C.d1 (x - l (m.C.d1 x)) = 0 by rw [map_sub, ← LinearMap.comp_apply, e,
      LinearMap.id_apply, sub_self])
  have zs : Function.Surjective z := fun w =>
    ⟨w.val, Subtype.ext (show w.val - l (m.C.d1 w.val) = _ by
      rw [(w.2 : m.C.d1 w.val = 0), map_zero, sub_zero])⟩
  have sz (i) : Small m.b1 t (z (m.b1 i)).val :=
    ((Small.basis m.b1 i).mono h.one).sub (by
      rw [LinearMap.comp_apply, el]; exact Small.sum_one ht.le (h.d1 i) sy)
  let f := m.C.q1.comp z
  obtain ⟨b,j,hj,sv⟩ := max_basis a (f ∘ m.b1) (by
    rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (m.C.q1_surjective.comp zs))
  let v (i) := z (m.b1 (j i))
  have hv (i) : m.C.q1 (v i) = b i := hj i
  refine ⟨b, fun i => ⟨_, hv i, sz _⟩, ?_⟩
  obtain ⟨d,hu,hb⟩ := m.exists_dress_cols h.pure b v hv m.b2 y hy
  rw [d.price, hu, weigh_self, sub_zero, ← add_le_add_iff_left (weigh p d.b m.b1),
    weigh_trans, weigh_self]
  suffices s : ∀ i, Small d.b (t*t) (m.b1 i) by
    rw [← neg_le_iff_add_nonneg]
    simpa using weigh_bound p d.b m.b1 (fun _ => t*t) (fun _ => mul_pos ht ht) s
  have sc (k) : Small d.b 1 (m.cols v y k) := by rw [← hb]; exact Small.basis _ _
  intro i
  rw [show m.b1 i = (z (m.b1 i)).val + l (m.C.d1 (m.b1 i)) from (sub_add_cancel ..).symm, el]
  refine Small.add ?_ ((Small.one_sum zero_le_one (h.d1 i) (fun k => sc (.inr k))).mono tt)
  let u := z (m.b1 i)
  let a (k) := b.repr (m.C.q1 u) k
  have sa (k) : ‖a k‖ ≤ 1 := sv i k
  have q : m.C.q1 u = m.C.q1 (∑ k, a k • v k) := by
    simp only [map_sum, map_smul, hv, a, Basis.sum_repr]
  obtain ⟨x,hx⟩ := m.C.q1_eq.mp q
  rw [Submodule.coe_sum] at hx
  change m.C.d0 x = u.val - ∑ k, a k • (v k).val at hx
  have sx := h.lower x (by
    rw [hx]; exact (sz i).sub (Small.sum_one ht.le sa fun _ => sz _))
  change Small _ _ u.val
  rw [← eq_sub_iff_add_eq.mp hx, ← m.b0.sum_repr x, map_sum]
  simp only [map_smul]
  exact (Small.one_sum (mul_pos ht ht).le sx (fun k => sc (.inl (.inl k)))).add
    ((Small.one_sum zero_le_one sa (fun k => sc (.inl (.inr k)))).mono tt)

end Trim
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB
