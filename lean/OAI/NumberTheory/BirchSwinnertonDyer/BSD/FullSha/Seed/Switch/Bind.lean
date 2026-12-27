module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Poly

/-!
# Estimates on polynomial substitutions

For archimedean estimates use (upper bounds on the logarithm of) the operator
norm in the sup coefficient norm. Passing to this norm, or evaluating on
the unit polydisk, costs at most log(number of terms). We can afford to round
this up to d⋅n for homogeneous degree d in n variables.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Seed.Switch

open MvPolynomial

variable {ι κ : Type} {d e : ℕ} {f : Poly ι} {v : ι → Poly κ}

lemma hom_bind (hf : f.IsHomogeneous d) (hv : ∀ i, (v i).IsHomogeneous e) :
    (bind₁ v f).IsHomogeneous (e*d) :=
  hf.aeval _ hv

lemma eval_bind (v : ι → Poly κ) (f : Poly ι) (z : κ → Qbar) :
    (bind₁ v f).eval z = f.eval (fun i => (v i).eval z) :=
  eval₂Hom_bind₁ (.id _) z v f

lemma bind_eq (v : ι → Poly κ) (f : Poly ι) :
    bind₁ v f = ∑ m ∈ f.support,
      C (f.coeff m) * ∏ i ∈ m.support, v i ^ m i := rfl

lemma coeff_bound_bind {p} {u : Above p} {R}
    (hf : CoeffBound u R f) (hv : ∀ i, CoeffBound u 1 (v i)) :
    CoeffBound u R (bind₁ v f) := by
  rw [bind_eq]
  apply CoeffBound.sum hf.nonneg
  intro m _
  simpa using (CoeffBound.C (hf m)).mul
    (CoeffBound.prod (s := m.support) fun i _ => (hv i).pow (m i))

def Budget (u : AbsPlace) (A : ℝ) (f : Poly ι) : Prop :=
  ∀ m, u.abs (f.coeff m) ≤ Real.exp A

def Cost (u : AbsPlace) (A : ℝ) (f : Poly ι) : Prop :=
  ∀ ⦃B⦄ ⦃g : Poly ι⦄, Budget u B g → Budget u (A+B) (f*g)

variable {u : AbsPlace} {A B : ℝ}

lemma abs_sum {s : Finset ι} {f : ι → Qbar} (hs : (s.card : ℝ) ≤ Real.exp B)
    (hf : ∀ i ∈ s, u.abs (f i) ≤ Real.exp A) :
    u.abs (∑ i ∈ s, f i) ≤ Real.exp (A+B) := by
  refine (u.abs.sum_le ..).trans ((Finset.sum_le_sum hf).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add, mul_comm]
  gcongr

lemma support_bound [Fintype ι] (hf : f.IsHomogeneous d) :
    (f.support.card : ℝ) ≤ Real.exp (d * (Fintype.card ι : ℝ)) :=
  calc
    _ ≤ ((d : ℝ)+1) ^ Fintype.card ι := by
      exact_mod_cast (card_support_le hf).trans (Index.card_le d)
    _ ≤ _ := by
      rw [mul_comm, Real.exp_nat_mul]
      gcongr
      exact Real.add_one_le_exp _

lemma Budget.one : Budget u 0 (1 : Poly ι) := by
  classical
  intro m
  simp only [coeff_one, Real.exp_zero]
  split <;> simp

lemma Budget.of_small (hf : Small A f) (hu : u.IsArch) : Budget u A f :=
  fun m => (hf m).arch hu

lemma Budget.eval [Fintype ι] (hb : Budget u A f) (hf : f.IsHomogeneous d)
    {z} (hz : ∀ i, u.abs (z i) ≤ 1) :
    u.abs (f.eval z) ≤ Real.exp (A + d * Fintype.card ι) := by
  rw [eval_eq]
  apply abs_sum (support_bound hf)
  intro m _
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_right (u.abs.nonneg _) ?_).trans (hb m)
  apply Finset.prod_le_one₀
  · exact fun _ _ => u.abs.nonneg _
  intro i _
  rw [map_pow]
  exact pow_le_one₀ (u.abs.nonneg _) (hz _)

namespace Cost

lemma toBudget (hf : Cost u A f) : Budget u A f := by
  simpa using hf Budget.one

lemma mono (hf : Cost u A f) (h : A ≤ B) : Cost u B f :=
  fun _ _ hg m => (hf hg m).trans (by gcongr)

lemma sum {s : Finset ι} (hs : (s.card : ℝ) ≤ Real.exp B)
    (hf : ∀ i ∈ s, Cost u A (v i)) :
    Cost u (A+B) (∑ i ∈ s, v i) := by
  intro D g hg m
  rw [Finset.sum_mul, coeff_sum, add_right_comm]
  exact abs_sum hs fun i hi => hf i hi hg m

lemma monomial (m : ι →₀ ℕ) {a} (ha : u.abs a ≤ Real.exp A) :
    Cost u A (monomial m a) := by
  intro D g hg n
  rw [coeff_monomial_mul']
  split
  · rw [map_mul, Real.exp_add]
    exact mul_le_mul ha (hg _) (u.abs.nonneg _) (Real.exp_pos _).le
  rw [map_zero]
  positivity

lemma C {a} (ha : u.abs a ≤ Real.exp A) : Cost u A (C a : Poly ι) :=
  monomial 0 ha

lemma X (i : ι) : Cost u 0 (X i) := monomial _ (by simp)

lemma one : Cost u 0 (1 : Poly ι) := C (a := 1) (by simp)

lemma mul (hf : Cost u A f) {g} (hg : Cost u B g) : Cost u (A+B) (f*g) := by
  intro D h hh
  rw [add_assoc, mul_assoc]
  exact hf (hg hh)

lemma pow (hf : Cost u A f) (n : ℕ) : Cost u (n*A) (f^n) := by
  induction n with
  | zero => simp; exact one
  | succ _ ih => rw [Nat.cast_succ, add_mul, one_mul, pow_succ]; exact ih.mul hf

lemma prod {s : Finset ι} {a : ι → ℝ} (h : ∀ i ∈ s, Cost u (a i) (v i)) :
    Cost u (∑ i ∈ s, a i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact mul (h _ (by simp)) (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma of_budget [Fintype ι] (hb : Budget u A f) (hf : f.IsHomogeneous d) :
    Cost u (A + d * Fintype.card ι) f := by
  rw [f.as_sum]
  exact sum (support_bound hf) fun m _ => monomial m (hb m)

lemma bind [Fintype ι] (hb : Budget u A f) (hf : f.IsHomogeneous d) (hv : ∀ i, Cost u B (v i)) :
    Cost u (A + d * (B + Fintype.card ι)) (bind₁ v f) := by
  rw [bind_eq, mul_add, ← add_assoc]
  apply sum (support_bound hf)
  intro m hm
  apply mul (C (hb m))
  have h : ∑ i ∈ m.support, (m i : ℝ) * B = (d : ℝ) * B := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, ← hom_iff.mp hf m (mem_support_iff.mp hm)]
    rfl
  rw [← h]
  exact prod fun i _ => (hv i).pow _

end Cost

lemma small_of_bounds (ha : ∀ u : AbsPlace, u.IsArch → Budget u A f)
    (hp : ∀ p (u : Above p), CoeffBound u 1 f) :
    Small A f :=
  fun m => House.mk (fun u hu => ha u hu m) fun p v => hp p v m

lemma small_include [Fintype ι] (b : ι → κ) (hs : Small A f) (hf : f.IsHomogeneous d) :
    Small (A + d * Fintype.card ι) (bind₁ (X ∘ b) f) := by
  apply small_of_bounds
  · intro u hu
    have hv : ∀ i, Cost u 0 ((X ∘ b) i) := fun i => Cost.X _
    simpa only [zero_add] using (Cost.bind (.of_small hs hu) hf hv).toBudget
  · intro p u
    exact coeff_bound_bind (hs.coeffBound u) fun i => .X _

lemma bind_smul (hf : f.IsHomogeneous d) (v : ι → Poly κ) (a : Qbar) :
    bind₁ (fun i => C a * v i) f = C (a ^ d) * bind₁ v f := by
  rw [bind_eq, bind_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_pow]
  rw [mul_left_comm, ← hom_iff.mp hf m (mem_support_iff.mp hm)]
  rfl

variable {X : Surface} (L : Laws X)

lemma based_law {E} (he : X.K.toIntermediateField ≤ E)
    {w} (hw : ∀ i, w i ∈ E) (j i) : Based E (L.poly j w i) := by
  intro m
  obtain ⟨c, _, hb, _, hc⟩ := L.coeff j i m
  rw [hc]
  exact (hb.mono he).eval_mem hw

lemma law_bound {p} {v : Above p} {w} (hw : ∀ i, v.abs (w i) ≤ 1) (j i) :
    CoeffBound v 1 (L.poly j w i) := by
  intro m
  obtain ⟨c, _, _, ⟨_, hs⟩, hc⟩ := L.coeff j i m
  rw [hc]
  exact (hs.coeffBound v).eval hw

lemma law_smul (j w) (b : Qbar) :
    L.poly j (b • w) = fun i => C (b ^ L.e) * L.poly j w i := by
  funext i
  ext m
  obtain ⟨c, hh, _, _, hc⟩ := L.coeff j i m
  rw [coeff_C_mul, hc, hc, eval_smul hh]

def LawCost (D : ℝ) : Prop :=
  ∀ v : AbsPlace, v.IsArch → ∀ w, (∀ i, v.abs (w i) ≤ 1) →
    ∀ j i, Cost v D (L.poly j w i)

lemma lawCost : ∃ D, 0 ≤ D ∧ LawCost L D := by
  have h (t : Fin L.n × X.I × Index X.I L.d) :
      ∃ D, ∀ v : AbsPlace, v.IsArch → ∀ w, (∀ i, v.abs (w i) ≤ 1) →
        v.abs ((L.poly t.1 w t.2.1).coeff t.2.2.1) ≤ Real.exp D := by
    obtain ⟨c, hh, _, ⟨_, hs⟩, hc⟩ := L.coeff t.1 t.2.1 t.2.2.1
    exact ⟨_, fun v hv w hw => (hc w).symm ▸ (Budget.of_small hs hv).eval hh hw⟩
  choose D hD using h
  obtain ⟨D', hD'⟩ := (Set.finite_range D).bddAbove
  refine ⟨max D' 0 + L.d * Fintype.card X.I, by positivity, fun v hv w hw j i =>
    .of_budget ?_ (L.hom ..)⟩
  intro m
  by_cases hm : m.degree = L.d
  · exact (hD (j,i,⟨m,hm⟩) v hv w hw).trans
      (Real.exp_le_exp.mpr ((hD' ⟨_,rfl⟩).trans (le_max_left ..)))
  rw [(L.hom ..).coeff_eq_zero hm, map_zero]
  positivity

/-- Pullback by addition law and scalar. -/
def pull (f : Poly X.I) (w : X.I → Qbar) (a : Qbar) (j : Fin L.n) :=
  C a * bind₁ (L.poly j w) f

variable {f : Poly X.I}

lemma hom_pull (hf : f.IsHomogeneous d) (w a j) :
    (pull L f w a j).IsHomogeneous (L.d*d) :=
  (hom_bind hf (L.hom j w)).C_mul a

lemma eval_pull (f : Poly X.I) (z w a j) :
    (pull L f w a j).eval z = a * f.eval (fun i => (L.poly j w i).eval z) := by
  rw [pull, map_mul, eval_C, eval_bind]

lemma based_pull {E} (he : X.K.toIntermediateField ≤ E) (hf : Based E f)
    {w} (hw : ∀ i, w i ∈ E) {a} (ha : a ∈ E) (j) :
    Based E (pull L f w a j) :=
  (Based.monomial ha 0).mul (hf.bind (based_law L he hw j))

lemma pull_smul (hf : f.IsHomogeneous d) (w b a j) :
    pull L f (b • w) a j = pull L f w (a * b ^ (L.e*d)) j := by
  rw [pull, pull, law_smul, bind_smul hf, pow_mul, map_mul, mul_assoc]

lemma eval_zero (hf : f.IsHomogeneous d) (hd : 0 < d) : f.eval 0 = 0 := by
  simpa [hd.ne'] using eval_smul hf 0 0

lemma pull_vanish (hf : f.IsHomogeneous d) (hd : 0 < d)
    {x y : X.Pt} {z w v} (hz : X.Coords x z) (hw : X.Coords y w) (hv : X.Coords (x+y) v)
    {a} (ha : a ≠ 0) :
    (∀ j, (pull L f w a j).eval z = 0) ↔ f.eval v = 0 := by
  simp only [eval_pull, mul_eq_zero, ha, false_or]
  refine ⟨fun h => ?_, fun h j => ?_⟩
  · obtain ⟨j,hj⟩ := L.cover hz hw
    exact (eval_coords_iff hf hj hv).mp (h _)
  · rcases L.law hz hw j with hj | hj
    · rw [hj, eval_zero hf hd]
    · exact (eval_coords_iff hf hv hj).mp h

/-- Scale a tuple of coordinates, in degree n, into an adelic box.
An archimedean dilation of the box is allowed. -/
def Box (y : X.Pt) (w : X.I → Qbar) (a : Qbar) (n : ℕ) (H : ℝ) : Prop :=
  ∀ u : AbsPlace, ∃ w' b, X.Normal u y w' ∧ b • w' = w ∧
    u.abs (a * b ^ n) ≤ Real.exp ((H • Pole.H) (.inl u))

variable {y : X.Pt} {w : X.I → Qbar} {a : Qbar} {n : ℕ} {H D : ℝ}

lemma Box.arch (h : Box y w a n H) (hu : u.IsArch) :
    ∃ w' b, X.Normal u y w' ∧ b • w' = w ∧ u.abs (a * b ^ n) ≤ Real.exp H := by
  simpa [Pole.H_inl, hu] using h u

lemma Box.above (h : Box y w a n H) {p} (v : Above p) :
    ∃ w' b, X.Normal v y w' ∧ b • w' = w ∧ v.abs (a * b ^ n) ≤ 1 := by
  simpa [Pole.H_inl, v.not_isArch] using h v

lemma small_pull (hc : LawCost L D) (hf : f.IsHomogeneous d) (hs : Small A f)
    (hb : Box y w a (L.e*d) H) (j) :
    Small (H + (A + d * (D + X.n))) (pull L f w a j) := by
  apply small_of_bounds
  · intro u hu
    obtain ⟨v,b,hv,rfl,hab⟩ := hb.arch hu
    rw [pull_smul L hf, pull]
    have ha := Cost.bind (.of_small hs hu) hf (hc u hu v hv.small j)
    simpa [Surface.I] using ((Cost.C hab).mul ha).toBudget
  · intro p u
    obtain ⟨v,b,hv,rfl,hab⟩ := hb.above u
    rw [pull_smul L hf, pull]
    simpa only [one_mul] using (CoeffBound.C hab).mul
      (coeff_bound_bind (hs.coeffBound u) (law_bound L hv.small j))

end Seed.Switch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
