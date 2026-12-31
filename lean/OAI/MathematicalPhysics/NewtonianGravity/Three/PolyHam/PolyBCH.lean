module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Points
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Vec

/-!
# Variable length BCH with polynomial Hamiltonians

Same formula as for vector fields, but staying in polynomial Hamiltonians,
where sparsity (§CG) and weight control are available. We include point
semantics and naturality under reindexing. Also degree bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.PolyHam
open Filter MvPolynomial

variable {ι κ E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter ι} {u : Filter κ} {ρ : κ → ι} {S : Set E} {d : ℕ}

/-! ## Fixed length operations -/

section

variable {s : ADom ι E} (π : Tensor s)

theorem pt_pbNest (n : ℕ) (x : Fin n → PolyHam d (AGerm s ℝ)) :
    letI := π.poisson
    ∀ᶠ z in s.filter,
      letI := (π.pt z.1 z.2).poisson
      pt z.1 z.2 (pbNest n x) = pbNest n (fun i => pt z.1 z.2 (x i)) := by
  let := π.poisson
  induction n with
  | zero => exact .of_forall fun _ => map_zero _
  | succ n ih =>
    cases n with
    | zero => exact .of_forall fun _ => rfl
    | succ n =>
      filter_upwards [pt_pb π (x 0) (pbNest _ (Fin.tail x)), ih (Fin.tail x)] with z h e
      let := (π.pt z.1 z.2).poisson
      rw [pbNest_succ (Nat.succ_pos _), h, e, pbNest_succ (Nat.succ_pos _)]
      rfl

theorem pt_pbIter (n : ℕ) (x y : PolyHam d (AGerm s ℝ)) :
    letI := π.poisson
    ∀ᶠ z in s.filter,
      letI := (π.pt z.1 z.2).poisson
      pt z.1 z.2 (pbIter n x y) = pbIter n (pt z.1 z.2 x) (pt z.1 z.2 y) := by
  let := π.poisson
  induction n with
  | zero => exact .of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [pt_pb π x (pbIter n x y), ih] with z h e
    let := (π.pt z.1 z.2).poisson
    rw [pbIter_succ, h, e, pbIter_succ]

private theorem eventually_sum {α : Type} {A : ι → Type} [∀ i, AddCommMonoid (A i)]
    {f g : (i : ι) → α → A i} {s : Finset α}
    (h : ∀ a ∈ s, ∀ᶠ i in l, f i a = g i a) :
    ∀ᶠ i in l, ∑ a ∈ s, f i a = ∑ a ∈ s, g i a :=
  (s.eventually_all.mpr h).mono fun _ hi => Finset.sum_congr rfl hi

theorem pt_pbExp (n : ℕ) (x y : PolyHam d (AGerm s ℝ)) :
    letI := π.poisson
    ∀ᶠ z in s.filter,
      letI := (π.pt z.1 z.2).poisson
      pt z.1 z.2 (pbExp n x y) = pbExp n (pt z.1 z.2 x) (pt z.1 z.2 y) := by
  let := π.poisson
  simp only [pbExp_def, map_sum]
  refine eventually_sum fun i _ => ?_
  exact (pt_pbIter π i x y).mono fun z e => by rw [map_rat_smul, e]

private theorem term_ofFn_aux {R : Type} [CommRing R] [Poisson R] [Module ℚ R]
    {m : ℕ} (n : ℕ) (x : Fin m → R) :
    pbTerm n (List.ofFn x) = ∑ i : Fin n → Fin m, BCH.coeff i • pbNest n (x ∘ i) :=
  BCH.term_ofFn (L := Poisson.AsLie R) n x

theorem pt_pbTerm (n : ℕ) (xs : List (PolyHam d (AGerm s ℝ))) :
    letI := π.poisson
    ∀ᶠ z in s.filter,
      letI := (π.pt z.1 z.2).poisson
      pt z.1 z.2 (pbTerm n xs) = pbTerm n (xs.map (pt z.1 z.2)) := by
  rw [← List.ofFn_get xs]
  simp only [List.map_ofFn, term_ofFn_aux, map_sum]
  refine eventually_sum fun i _ => ?_
  exact (pt_pbNest π n (xs.get ∘ i)).mono fun _ e => by rw [map_rat_smul, e]; rfl

theorem pt_pbTrunc (k : ℕ) (xs : List (PolyHam d (AGerm s ℝ))) :
    letI := π.poisson
    ∀ᶠ z in s.filter,
      letI := (π.pt z.1 z.2).poisson
      pt z.1 z.2 (pbTrunc k xs) = pbTrunc k (xs.map (pt z.1 z.2)) := by
  simp only [pbTrunc_def, map_sum]
  exact eventually_sum fun i _ => pt_pbTerm π i xs

end

section
variable (h : Tendsto ρ u l) (π : Tensor (ADom.local l S))

theorem reidx_pbExp (n : ℕ) (x y : PolyHam d (LGerm l S ℝ)) :
    letI := π.poisson
    letI := (π.reidx h).poisson
    reidx h (pbExp n x y) = pbExp n (x.reidx h) (y.reidx h) :=
  letI := π.poisson
  letI := (π.reidx h).poisson
  BCH.intertwine_cut (D := Poisson.pbLinear x) (Q := Poisson.pbLinear (x.reidx h))
    ((reidxHom h).toLinearMap.restrictScalars ℚ) (reidx_pb h π x) n y

end

/-! ## Variable length -/

section

open BCH (Word wordProj wordProj_tendsto wordCoeff)
open AGerm (const)

variable (π : Tensor (ADom.local l S))

/-- BCH term indexed by a word of length n. -/
def wordTerm (n : ℕ) (m : ι → ℕ)
    (H : PolyHam d (LGerm (widen l (fun i => Fin (m i))) S ℝ)) :
    PolyHam d (LGerm (widen l (Word m n)) S ℝ) :=
  letI := (π.reidx (tendsto_widen_fst (J := Word m n))).poisson
  (const (wordCoeff m n) : LGerm (widen l (Word m n)) S ℝ) •
    pbNest n (fun a => H.reidx (wordProj_tendsto a))

/-- Degree n BCH for a list of varying length m. -/
def vterm (n : ℕ) (m : ι → ℕ)
    (H : PolyHam d (LGerm (widen l (fun i => Fin (m i))) S ℝ)) :
    PolyHam d (LGerm l S ℝ) :=
  aggregate (Word m n) 1 (wordTerm π n m H)

/-- BCH truncation through degree k. -/
def vtrunc (k : ℕ) (m : ι → ℕ)
    (H : PolyHam d (LGerm (widen l (fun i => Fin (m i))) S ℝ)) :
    PolyHam d (LGerm l S ℝ) :=
  ∑ n ∈ Finset.range (k + 1), vterm π n m H

/-- Terms beyond linear in a truncation with k positive. -/
def vhigher (k : ℕ) (m : ι → ℕ)
    (H : PolyHam d (LGerm (widen l (fun i => Fin (m i))) S ℝ)) :=
  vtrunc π k m H - aggregate _ 1 H

theorem const_real_smul {s : ADom ι E} (r : ℝ) (H : PolyHam d (AGerm s ℝ)) :
    (const (fun _ => r) : AGerm s ℝ) • H = r • H := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
  let a := H.coeff m
  exact ((AGerm.const_rep _).mul a.rep_ok).eq' (a.rep_ok.const_smul r)

theorem const_rat_smul {s : ADom ι E} (r : ℚ) (H : PolyHam d (AGerm s ℝ)) :
    (const (fun _ => (r : ℝ)) : AGerm s ℝ) • H = r • H := by
  rw [const_real_smul, Rat.cast_smul_eq_qsmul]

variable (n : ℕ) (m : ι → ℕ)
variable (H : PolyHam d (LGerm (widen l (fun i => Fin (m i))) S ℝ))

theorem pt_wordTerm :
    ∀ᶠ z in (ADom.local (widen l (Word m n)) S).filter,
      letI := (π.pt z.1.1 z.2).poisson
      pt z.1 z.2 (wordTerm π n m H) =
        BCH.coeff z.1.2 • pbNest n (fun a => pt (wordProj m a z.1) z.2 H) := by
  let t := π.reidx (tendsto_widen_fst (J := Word m n))
  let := t.poisson
  let x (a : Fin n) := H.reidx (wordProj_tendsto a)
  unfold wordTerm
  filter_upwards [pt_smul (pbNest n x) (const (wordCoeff m n)),
    AGerm.pt_const (d := ADom.local (widen l (Word m n)) S) (wordCoeff m n),
    pt_pbNest t n x, π.pt_reidx tendsto_widen_fst,
    eventually_all.mpr (fun a : Fin n => pt_reidx (wordProj_tendsto a) H)] with z h e e' t' hx
  rw [t'] at e'
  have hx' : (fun a => pt z.1 z.2 (x a)) = _ := funext hx
  rw [h, e, e', hx']
  exact const_rat_smul _ _

theorem pt_vterm :
    ∀ᶠ z in (ADom.local l S).filter,
      letI := (π.pt z.1 z.2).poisson
      pt z.1 z.2 (vterm π n m H) =
        pbTerm n (List.ofFn fun a => pt ⟨z.1, a⟩ z.2 H) := by
  filter_upwards [pt_aggregate _ 1 (wordTerm π n m H),
    ADom.eventually_local_widen.mp (pt_wordTerm π n m H)] with z h h'
  let := (π.pt z.1 z.2).poisson
  rw [vterm, h, Pi.one_apply, one_smul, term_ofFn_aux]
  exact Finset.sum_congr rfl fun j _ => h' j

theorem pt_vtrunc :
    ∀ᶠ z in (ADom.local l S).filter,
      letI := (π.pt z.1 z.2).poisson
      pt z.1 z.2 (vtrunc π n m H) =
        pbTrunc n (List.ofFn fun a => pt ⟨z.1, a⟩ z.2 H) := by
  simp only [vtrunc, pbTrunc_def, map_sum]
  exact eventually_sum fun i _ => pt_vterm π i m H

theorem vterm_zero : vterm π 0 m H = 0 :=
  pt_ext ((pt_vterm π 0 m H).mono fun z h => by
    let := (π.pt z.1 z.2).poisson
    rw [h, pbTerm_zero, map_zero])

theorem vterm_one : vterm π 1 m H = H.aggregate _ 1 := by
  apply pt_ext
  filter_upwards [pt_vterm π 1 m H, pt_aggregate _ 1 H] with z h h'
  let := (π.pt z.1 z.2).poisson
  rw [h, pbTerm_one, List.sum_ofFn, h', Pi.one_apply, one_smul]

theorem vtrunc_succ :
    vtrunc π (n + 1) m H = vtrunc π n m H + vterm π (n + 1) m H :=
  Finset.sum_range_succ ..

theorem vtrunc_zero : vtrunc π 0 m H = 0 := by
  rw [vtrunc, Finset.sum_range_one, vterm_zero]

theorem vtrunc_one : vtrunc π 1 m H = H.aggregate _ 1 := by
  rw [vtrunc_succ, vtrunc_zero, zero_add, vterm_one]

theorem vhigher_one : vhigher π 1 m H = 0 := by
  rw [vhigher, vtrunc_one, sub_self]

theorem vhigher_succ :
    vhigher π (n + 1) m H = vhigher π n m H + vterm π (n + 1) m H := by
  rw [vhigher, vtrunc_succ, add_sub_right_comm]
  rfl

theorem reidx_vterm (h : Tendsto ρ u l) :
    (vterm π n m H).reidx h =
      vterm (π.reidx h) n (fun i => m (ρ i)) (H.reidx (tendsto_widen_map (J := fun i => Fin (m i)) h)) := by
  apply pt_ext
  filter_upwards [pt_reidx h (vterm π n m H),
    (ADom.tendsto_local_reindex h).eventually (pt_vterm π n m H),
    pt_vterm (π.reidx h) n (fun i => m (ρ i)) (H.reidx (tendsto_widen_map (J := fun i => Fin (m i)) h)),
    π.pt_reidx h,
    ADom.eventually_local_widen.mp (pt_reidx (tendsto_widen_map (J := fun i => Fin (m i)) h) H)]
    with z hz h₁ h₂ ht h'
  rw [hz, h₁, h₂, ht, funext h']

theorem reidx_vtrunc (h : Tendsto ρ u l) :
    (vtrunc π n m H).reidx h =
      vtrunc (π.reidx h) n (fun i => m (ρ i))
        (H.reidx (tendsto_widen_map (J := fun i => Fin (m i)) h)) := by
  induction n with
  | zero => rw [vtrunc_zero, vtrunc_zero, reidx_zero]
  | succ n ih => rw [vtrunc_succ, reidx_add, ih, reidx_vterm, vtrunc_succ]

theorem reidx_vhigher (h : Tendsto ρ u l) :
    (vhigher π n m H).reidx h =
      vhigher (π.reidx h) n (fun i => m (ρ i))
        (H.reidx (tendsto_widen_map (J := fun i => Fin (m i)) h)) := by
  rw [vhigher, reidx_sub, reidx_vtrunc, reidx_aggregate]
  rfl

end

/-! ## Degree bounds -/

variable (π : Tensor (ADom.local l S)) (n : ℕ) (m : ι → ℕ)
variable (H : PolyHam d (LGerm (widen l (fun i => Fin (m i))) S ℝ))

theorem totalDegree_vterm_le : (vterm π n m H).totalDegree ≤ n * H.totalDegree := by
  unfold vterm wordTerm
  let := (π.reidx (tendsto_widen_fst (J := BCH.Word m n))).poisson
  exact (totalDegree_aggregate_le ..).trans ((totalDegree_smul_le ..).trans
    (totalDegree_pbNest_le fun _ => totalDegree_reidx_le ..))

theorem totalDegree_vtrunc_le : (vtrunc π n m H).totalDegree ≤ n * H.totalDegree :=
  totalDegree_finsetSum_le fun j hj =>
    (totalDegree_vterm_le π j m H).trans
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

end OAI.MathematicalPhysics.NewtonianGravity.Three.PolyHam
