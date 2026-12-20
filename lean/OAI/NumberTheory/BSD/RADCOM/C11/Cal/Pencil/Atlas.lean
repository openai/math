module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Select
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Theta
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Twist

/-!
# Atlas used in the pencil construction

For each match take J of degree 2 in the coordinate sum (or difference).
After processing all coordinates, clean up the diagonals by a twist,
to obtain precisely the desired mixed costs. The signs chosen by the game
are absorbed in the probe; hence we really have the exact costs required.

The twist depends only on right-side signs, and its trace is independent
of lane. Hence it is a UniformTwist.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL

open C11EC AG Energy
variable {I Λ : Type} [Fintype I] [DecidableEq I]

namespace Pencil

def strip (v : Λ → I → ℤ) : Atlas I Λ where
  L l := (2 • theta).pull (row 0 (v l))
  T l := 2 • outer (v l)
  isMat l := by
    rw [Line.pull_nsmul]
    exact (IsMat.row ..).nsmul _

private lemma strip_block (v : Λ → I → ℤ) (l : Λ) :
    (strip v).cost l () = SymMat.sq (fun i => v l i) + SymMat.sq (fun i => v l i) := by
  ext
  simp [strip, Atlas.cost_block, Atlas.l_mat, outer, two_smul, SymMat.mat_sq, Matrix.vecMulVec_apply]

lemma strip_dot (v : Λ → I → ℤ) (l : Λ) (x) :
    ((1 : Beta).sq x).dot ((strip v).cost l) =
      2 * ((fun i => (v l i : ℝ)) ⬝ᵥ x)^2 := by
  rw [Beta.sq_dot, Form.quad, Form.bilin_eq, strip_block]
  simp [SymMat.ev_sq, two_mul, pow_two]

def axis (k : Λ → I) : Atlas I Λ :=
  strip (fun l => Pi.single (k l) 1)

lemma axis_dot (k : Λ → I) (l) (x) :
    ((1 : Beta).sq x).dot ((axis k).cost l) = 2 * (x (k l))^2 := by
  rw [axis, strip_dot]
  have : (fun i => (((Pi.single (k l) 1 : I → ℤ) i : ℤ) : ℝ)) = Pi.single (k l) 1 := by
    ext
    simp [Pi.single_apply]
  simp [this]

lemma axis_local {k k' : Λ → I} {l l'} (h : k l = k' l') :
    (axis k).L l = (axis k').L l' ∧ (axis k).cost l = (axis k').cost l' := by
  constructor
  · simp [axis, strip, h]
  · ext
    simp [axis, strip, Atlas.cost_block, Atlas.l_mat, h]

variable (π : Λ → Equiv.Perm I) (o : Bool)

def root (i : I) (l : Λ) : I × Bool → ℤ :=
  Pi.single (i,false) 1 + Pi.single (π l i,true) (direction o)

lemma rowT_root (i l x) :
    rowT 0 (root π o i l) x = x (i,false) + direction o • x (π l i,true) := by
  simp [rowT, root, Pi.single_apply, add_smul, ite_smul, Finset.sum_add_distrib]

def J (i : I) : Atlas (I × Bool) Λ :=
  strip (root π o i)

lemma J_dot (i l x) :
    ((1 : Beta).sq x).dot ((J π o i).cost l) =
      2 * (x (i,false) + direction o * x (π l i,true))^2 := by
  simp [J, strip_dot, root, dotProduct, Pi.single_apply, add_mul, ite_mul, Finset.sum_add_distrib]

def path (s : Finset I) (t : I → Bool) : Atlas (I × Bool) Λ :=
  ∑ i ∈ sᶜ, sign (t i) • J π o i

lemma path_univ (t) : path π o Finset.univ t = 0 := by simp [path]

lemma path_erase {s : Finset I} {i} (hi : i ∈ s) (t b) :
    path π o (s.erase i) (Function.update t i b) =
      sign b • J π o i + path π o s t :=
  sum_update (fun i a => sign a • J π o i) hi t b

variable (t : I → Bool)

def diagonal : Atlas (I × Bool) Λ :=
  ∑ i, sign (t i) • (axis (fun _ => (i,false)) + axis (fun l => (π l i,true)))

def paint : Atlas (I × Bool) Λ :=
  path π o ∅ t - diagonal π t

lemma paint_dot (l x) :
    ((1 : Beta).sq x).dot ((paint π o t).cost l) =
      ∑ i, 4 * ((sign (t i) : ℝ) * x (i,false)) *
        ((direction o : ℝ) * x (π l i,true)) := by
  simp only [paint, path, diagonal, Finset.compl_empty, Atlas.sub_cost, Atlas.sum_cost,
    map_sub, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Atlas.zsmul_cost, Atlas.zsmul_cost, map_zsmul, map_zsmul,
    Atlas.add_cost, map_add, J_dot, axis_dot, axis_dot]
  cases o <;> simp [direction] <;> ring

def marks (j : I) : Set Λ := {l | tag π t j l = false}

private def read (l : Λ) := (Atlas.LHom (I := I) l).prod (Atlas.costHom l)

private lemma read_axis {k k' : Λ → I} {l l'} (h : k l = k' l') :
    read l (axis k) = read l' (axis k') :=
  Prod.ext (axis_local h).1 (axis_local h).2

private lemma diagonal_local (l l') (h : ∀ j, l ∈ marks π t j ↔ l' ∈ marks π t j) :
    read l (diagonal π t) = read l' (diagonal π t) := by
  simp only [diagonal, smul_add, map_sum, map_add, map_zsmul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun i _ => congrArg _ (read_axis rfl)
  let e := (π l).trans (π l').symm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have htag : t i = t (e i) := by
    have k : t i = false ↔ t (e i) = false := by
      simpa [marks, tag, e] using h (π l i)
    grind
  rw [htag]
  exact congrArg _ (read_axis (by simp [e]))

variable (I) in
def sigma : ℝ := (Real.sqrt (Fintype.card I))⁻¹

variable (I) in
def scale : ℝ := Real.sqrt (sigma I / 4)

omit [DecidableEq I] in
lemma sigma_nonneg : 0 ≤ sigma I := by unfold sigma; positivity

omit [DecidableEq I] in
lemma scale_sq : scale I ^ 2 = sigma I / 4 :=
  Real.sq_sqrt (div_nonneg sigma_nonneg (by norm_num))

omit [DecidableEq I] in
lemma sigma_le : (Fintype.card I : ℝ) * sigma I ^ 2 ≤ 1 := by
  rw [sigma, inv_pow, Real.sq_sqrt (by positivity)]
  by_cases h : (Fintype.card I : ℝ) = 0
  · simp [h]
  · exact (mul_inv_cancel₀ h).le

def vector : PairVec I →ₗ[ℝ] (I × Bool → ℝ) where
  toFun z
    | (i,false) => scale I * (sign (t i) * z.1 i)
    | (i,true) => scale I * (direction o * z.2 i)
  map_add' _ _ := by ext ⟨_,_ | _⟩ <;> simp [mul_add]
  map_smul' _ _ := by ext ⟨_,_ | _⟩ <;> simp <;> ring

def create : Scheme I Λ where
  atlas := paint π o t
  vector := vector o t

omit [DecidableEq I] in
private lemma sign_mul (a : Bool) (x : ℝ) :
    sign a * (scale I * (sign a * x)) = scale I * x := by
  cases a <;> simp [sign]

omit [DecidableEq I] in
private lemma dir_mul (a : Bool) (x : ℝ) :
    direction a * (scale I * (direction a * x)) = scale I * x := by
  cases a <;> simp [direction]

lemma create_hits : (create π o t).Hits π where
  value l z := by
    change ((1 : Beta).sq (vector o t z)).dot ((paint π o t).cost l) = _
    rw [paint_dot, PermCharge.slope, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [vector, LinearMap.coe_mk, AddHom.coe_mk, sign_mul, dir_mul]
    change _ = _ * sigma I
    linear_combination (4 * z.1 i * z.2 (π l i)) * (scale_sq (I := I))
  rational := by
    have h (a : ℝ) : Dense {x | ∃ q : ℚ, (q : ℝ) = a * x} := by
      by_cases hz : a = 0
      · exact dense_univ.mono fun x _ => ⟨0, by simp [hz]⟩
      · change Dense ((Homeomorph.smulOfNeZero (α := ℝ) a hz) ⁻¹'
          Set.range (fun q : ℚ => (q : ℝ)))
        exact Dense.preimage Rat.denseRange_cast (Homeomorph.smulOfNeZero a hz).isOpenMap
    refine (dense_pi Set.univ (fun i _ => h (scale I * sign (t i)))).mono ?_
    rintro x hx ⟨i,_|_⟩
    · obtain ⟨q,hq⟩ := hx i (Set.mem_univ _)
      exact ⟨q, hq.trans (mul_assoc ..)⟩
    · exact ⟨0, by simp [create, vector]⟩

variable (I) in
def audit : DForm (I × Bool) :=
  ∑ j : I × Bool, (sigma I / 4) • (1 : Beta).sq (Pi.single j 1)

lemma audit_nonneg : 0 ≤ audit I :=
  Finset.sum_nonneg fun _ _ => smul_nonneg
    (div_nonneg sigma_nonneg (by norm_num)) (Beta.sq_nonneg _ _)

lemma audit_axis (k : Λ → I × Bool) (l) :
    (audit I).dot ((axis k).cost l) = sigma I / 2 := by
  simp [audit, map_sum, axis_dot, Pi.single_apply]
  ring

private lemma sq_smul (a : ℝ) (x : I → ℝ) :
    (1 : Beta).sq (a • x) = a^2 • (1 : Beta).sq x := by
  simp only [Beta.sq, Form.sq, map_smul, LinearMap.smul_apply, smul_smul, pow_two]

lemma create_tr : (create π o t).tr = audit I := by
  simp only [Scheme.tr, Scheme.test, create, audit, Fintype.sum_prod_type,
    Fintype.sum_bool, Finset.sum_add_distrib]
  rw [add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_) <;>
    intro i _
  · have e : vector o t (0, Pi.single i 1) =
        (scale I * direction o) • Pi.single (i,true) 1 := by
      ext ⟨j,_|_⟩ <;> simp [vector, Pi.single_apply]
    rw [e, sq_smul, mul_pow, scale_sq]
    cases o <;> simp [direction]
  · have e : vector o t (Pi.single i 1, 0) =
        (scale I * sign (t i)) • Pi.single (i,false) 1 := by
      ext ⟨j,_|_⟩ <;> by_cases h : j = i <;> simp [vector, h]
    rw [e, sq_smul, mul_pow, scale_sq]
    cases t i <;> simp [sign]

lemma twist :
    Grid.UniformTwist (path π o ∅ t) (paint π o t) (audit I)
      (-(bias (sigma I) ∅ t)) (marks π t) where
  depends l l' h := by
    have e := diagonal_local π t l l' h
    simp only [paint, Atlas.sub_L, Atlas.sub_cost, sub_sub_cancel_left, neg_inj]
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  scalar l := by
    simp [paint, diagonal, Atlas.sum_cost, Atlas.zsmul_cost, bias, map_sum, audit_axis]
    exact Finset.sum_congr rfl fun _ _ => by ring

end Pencil
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
