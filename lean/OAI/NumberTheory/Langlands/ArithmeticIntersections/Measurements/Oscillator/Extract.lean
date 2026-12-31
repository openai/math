module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Stamp

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal MvPolynomial

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

/-- Multi-index supported on a set of variables. -/
def On (x : Ix) (S : Set Var) : Prop := (x.support : Set Var) ⊆ S

lemma On.mono {x : Ix} {S T : Set Var} (h : On x S) (hle : S ⊆ T) : On x T := h.trans hle

lemma on_iff {x : Ix} {S : Set Var} : On x S ↔ ∀ o ∉ S, x o = 0 := by
  simp [On, Set.subset_def, Finsupp.mem_support_iff]
  exact forall_congr' fun _ ↦ not_imp_comm

lemma On.zero {x : Ix} {S : Set Var} (h : On x S) {o : Var} (ho : o ∉ S) :
    x o = 0 := on_iff.mp h o ho

@[simp] lemma on_zero (S : Set Var) : On 0 S := by simp [on_iff]

lemma On.eq_zero {x : Ix} (h : On x ∅) : x = 0 := Finsupp.ext fun _ ↦ h.zero (by simp)

namespace Frame

variable (f : Frame s) (S : Finset Var) (n : Var → ℕ) (i : s.ι) (a : f.Indices S n i)

lemma foot_apply (o : Var) :
    f.foot S n i a o = if h : o ∈ S then (a ⟨o,h⟩).val else 0 := rfl

@[simp] lemma foot_slot (o : S) : f.foot S n i a o = (a o).val := dite_eq_left o.2

lemma foot_on : On (f.foot S n i a) S :=
  on_iff.mpr fun _ ho ↦ dite_eq_right ho

end Frame

variable {P Q : Poly p Var} {S T : Set Var} {x y x' y' : Ix}

/-- Coefficient factorization for disjoint sets of variables. -/
lemma Uses.coeff_mul (hp : Uses P S) (hq : Uses Q T) (hd : Disjoint S T)
    (hx : On x S) (hy : On y T) :
    (P * Q).coeff (x+y) = P.coeff x * Q.coeff y := by
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single_of_mem (x,y) (by simp)]
  rintro ⟨a,b⟩ hab hne
  change P.coeff a * Q.coeff b = 0
  by_contra hn
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  have ha' : On a S := hp.support (mem_support_iff.mpr ha)
  have hb' : On b T := hq.support (mem_support_iff.mpr hb)
  have he : a + b = x + y := Finset.mem_antidiagonal.mp hab
  have hax : a = x := by
    ext o
    by_cases ho : o ∈ S
    · have ht := Set.disjoint_left.mp hd ho
      simpa [hb'.zero ht,hy.zero ht] using DFunLike.congr_fun he o
    · rw [ha'.zero ho,hx.zero ho]
  subst a
  exact hne (Prod.ext rfl (add_left_cancel he))

namespace Osc

variable (M : Osc p L) (l : L)

lemma rowIx_apply (o : Var) :
    M.rowIx y x o = if (M.port o).rowFirst then x o else y o := by
  cases h : (M.port o).rowFirst <;> simp [rowIx,h]

lemma powerIx_apply (o : Var) :
    M.powerIx y x o = if (M.port o).rowFirst then y o else x o := rowIx_apply ..

lemma rowIx_on (hy : On y S) (hx : On x S) : On (M.rowIx y x) S :=
  on_iff.mpr fun _ ho ↦ by rw [rowIx_apply,hy.zero ho,hx.zero ho,ite_self]

lemma powerIx_on (hy : On y S) (hx : On x S) : On (M.powerIx y x) S :=
  M.rowIx_on hx hy

lemma rowIx_add : M.rowIx (y+y') (x+x') = M.rowIx y x + M.rowIx y' x' := by
  ext o; simp only [Finsupp.add_apply,rowIx_apply]; split <;> rfl

lemma powerIx_add : M.powerIx (y+y') (x+x') = M.powerIx y x + M.powerIx y' x' :=
  rowIx_add ..

@[simp] lemma rowIx_zero : M.rowIx 0 0 = 0 := by ext; simp [rowIx_apply]

@[simp] lemma powerIx_zero : M.powerIx 0 0 = 0 := rowIx_zero ..

lemma ex_apply :
    M.ex l x y P = (P * M.powers l y).coeff x := rfl

lemma extract_apply :
    M.extract l y x P = M.ex l (M.rowIx y x) (M.powerIx y x) P := rfl

lemma powers_add : M.powers l (x+y) = M.powers l x * M.powers l y :=
  Finsupp.prod_add_index' (by simp) (by simp [pow_add])

@[simp] lemma powers_zero : M.powers l 0 = 1 := by simp [powers]

@[simp] lemma powers_single {o : Var} {n : ℕ} :
    M.powers l (Finsupp.single o n) = M.power o l ^ n := by simp [powers]

lemma extract_zero : M.extract l 0 0 P = P.coeff 0 := by
  simp [extract_apply, ex_apply]

lemma pull_extract {L' : Type} (f : L' → L) (l' : L') :
    (M.pull f).extract l' = M.extract (f l') := rfl

lemma shift_extract (t : ℝ) :
    (M.shift t).extract l = M.extract l := by
  have hf (o : Var) : ((M.shift t).port o).rowFirst = (M.port o).rowFirst := by
    by_cases ho : o ∈ M.dom
    · rw [shift_port _ ho,Port.shift_rowFirst]
    · rw [port_outside (M := M.shift t) ho, port_outside ho]
  have he : (M.shift t).rowIx = M.rowIx := by ext; simp [rowIx_apply,hf]
  funext y x
  simp only [extract,powerIx,he]
  rfl

variable {M} {M' : Osc p L}

lemma Valid.uses_powers (h : M.Valid) (hy : On y M.dom) : Uses (M.powers l y) M.dom :=
  uses_prod fun _ ho ↦
    ((uses_X.mpr (hy ho)).add h.lower.delta_dom).pow _

lemma Sub.rowIx (h : M.Sub M') (hy : On y M.dom) (hx : On x M.dom) :
    M'.rowIx y x = M.rowIx y x := by
  ext o
  by_cases ho : o ∈ M.dom
  · simp only [Osc.rowIx_apply,h.port _ ho]
  · rw [(M'.rowIx_on hy hx).zero ho, (M.rowIx_on hy hx).zero ho]

lemma Sub.powerIx (h : M.Sub M') (hy : On y M.dom) (hx : On x M.dom) :
    M'.powerIx y x = M.powerIx y x := h.rowIx hx hy

lemma Sub.powers (h : M.Sub M') (hy : On y M.dom) :
    M'.powers l y = M.powers l y :=
  Finsupp.prod_congr fun _ ho ↦ by rw [h.power (hy ho)]

lemma extract_union
    (hm : M.Valid) (hm' : M'.Valid) (hd : Disjoint M.dom M'.dom)
    (hp : Uses P M.dom) (hq : Uses Q M'.dom)
    (hy : On y M.dom) (hx : On x M.dom) (hy' : On y' M'.dom) (hx' : On x' M'.dom) :
    (M.union M').extract l (y+y') (x+x') (P*Q) =
      M.extract l y x P * M'.extract l y' x' Q := by
  have hl : M.Sub (M.union M') := sub_union_left
  have hr := (compat_of_disjoint hd).sub_union_right
  simp only [extract_apply, ex_apply]
  rw [rowIx_add,powerIx_add, hl.rowIx hy hx, hl.powerIx hy hx,
    hr.rowIx hy' hx', hr.powerIx hy' hx', powers_add,
    hl.powers _ (M.powerIx_on hy hx), hr.powers _ (M'.powerIx_on hy' hx'),
    mul_mul_mul_comm]
  exact (hp.mul (hm.uses_powers _ (M.powerIx_on hy hx))).coeff_mul
    (hq.mul (hm'.uses_powers _ (M'.powerIx_on hy' hx')))
    (Finset.disjoint_coe.mpr hd) (M.rowIx_on hy hx) (M'.rowIx_on hy' hx')

variable (M) (e : Equiv.Perm Var)

lemma rename_rowIx :
    (M.rename e).rowIx (y.mapDomain e) (x.mapDomain e) =
      (M.rowIx y x).mapDomain e := by
  ext o
  obtain ⟨o,rfl⟩ := e.surjective o
  simp only [Finsupp.mapDomain_apply_of_injective e.injective,rowIx_apply,rename_port,Equiv.symm_apply_apply]

lemma rename_powerIx :
    (M.rename e).powerIx (y.mapDomain e) (x.mapDomain e) =
      (M.powerIx y x).mapDomain e :=
  rename_rowIx ..

lemma rename_powers :
    (M.rename e).powers l (y.mapDomain e) =
      MvPolynomial.rename e (M.powers l y) := by
  rw [powers,powers,Finsupp.prod_mapDomain_index_inj e.injective,map_finsuppProd]
  simp

lemma rename_ex :
    (M.rename e).ex l (x.mapDomain e) (y.mapDomain e) (MvPolynomial.rename e P) =
      M.ex l x y P := by
  rw [ex_apply,rename_powers,← map_mul,coeff_rename_mapDomain _ e.injective,ex_apply]

lemma rename_extract :
    (M.rename e).extract l (y.mapDomain e) (x.mapDomain e) (MvPolynomial.rename e P) =
      M.extract l y x P := by
  rw [extract_apply,rename_rowIx,rename_powerIx,rename_ex,extract_apply]

end Osc
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
