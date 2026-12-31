module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Local
public import OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Terms
import Mathlib.Analysis.Calculus.VectorField

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

noncomputable section

open Filter Finset

variable {ι E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {d : ADom ι E}

namespace AGerm

/-- Vector field bracket. -/
@[no_expose] def vb : AGerm d E →ₗ[ℝ] AGerm d E →ₗ[ℝ] AGerm d E :=
  dirL - dirL.flip

theorem vb_apply (X Y : AGerm d E) :
    vb X Y = X.dir Y - Y.dir X := by unfold vb; rfl

theorem Rep.vb {X Y : AGerm d E} {v w} (h : X.Rep v) (k : Y.Rep w) :
    (vb X Y).Rep (fun i x => fderiv ℝ (v i) x (w i x) - fderiv ℝ (w i) x (v i x)) :=
  (h.dir k).sub (k.dir h)

theorem dir_vb (f : AGerm d F) (X Y : AGerm d E) :
    f.dir (vb X Y) = (f.dir X).dir Y - (f.dir Y).dir X := by
  have hf := f.rep_ok
  have hx := X.rep_ok
  have hy := Y.rep_ok
  refine (hf.dir (hx.vb hy)).eq (((hf.dir hx).dir hy).sub ((hf.dir hy).dir hx)) ?_
  filter_upwards [f.analytic_rep, X.analytic_rep, Y.analytic_rep] with z h hx hy
  exact VectorField.fderiv_apply_lieBracket h.contDiffAt le_rfl
    hx.differentiableAt hy.differentiableAt

theorem vb_leibniz (X Y Z : AGerm d E) :
    vb X (vb Y Z) = vb (vb X Y) Z + vb Y (vb X Z) := by
  rw [vb_apply X (vb Y Z), vb_apply (vb X Y), vb_apply Y (vb X Z)]
  rw [dir_vb, dir_vb, dir_vb]
  have h (x y z : AGerm d E) :
      (vb x y).dir z = (x.dir y).dir z - (y.dir x).dir z :=
    map_sub (dirL.flip z) (x.dir y) (y.dir x)
  rw [h, h, h]
  abel

@[simp] theorem vb_self (X : AGerm d E) : vb X X = 0 := sub_self _

/-- Vector field germs viewed as a Lie algebra. -/
def Vec (d : ADom ι E) := AGerm d E

abbrev toVec (X : AGerm d E) : Vec d := X
abbrev Vec.germ (X : Vec d) : AGerm d E := X

instance : LieRing (Vec d) where
  toAddCommGroup := show AddCommGroup (AGerm d E) from inferInstance
  bracket X Y := (vb X.germ Y.germ).toVec
  add_lie X Y Z := vb.map_add₂ X.germ Y.germ Z.germ
  lie_add X Y Z := map_add (vb X.germ) Y.germ Z.germ
  lie_self X := vb_self X.germ
  leibniz_lie X Y Z := vb_leibniz X.germ Y.germ Z.germ

instance : LieAlgebra ℝ (Vec d) where
  toModule := show Module ℝ (AGerm d E) from inferInstance
  lie_smul t X Y := map_smul (vb X.germ) t Y.germ

instance : LieAlgebra ℚ (Vec d) where
  toModule := Module.compHom _ (algebraMap ℚ ℝ)
  lie_smul t X Y := map_smul (vb X.germ) (t : ℝ) Y.germ

end AGerm

namespace BCH

open AGerm

/-- Repeated vector field bracket. -/
def vecIter (n : ℕ) (X Y : AGerm d E) : AGerm d E :=
  ((LieAlgebra.ad ℚ _ X.toVec ^ n) Y.toVec).germ

theorem vecIter_succ (n : ℕ) (X Y : AGerm d E) :
    vecIter (n + 1) X Y = vb X (vecIter n X Y) := by
  unfold vecIter
  rw [pow_succ']
  rfl

/-- Truncated exponential of the adjoint. -/
def vecExp (k : ℕ) (X Y : AGerm d E) : AGerm d E :=
  (cut k (LieAlgebra.ad ℚ _ X.toVec) Y.toVec).germ

theorem vecExp_def (k : ℕ) (X Y : AGerm d E) :
    vecExp k X Y = ∑ n ∈ range k, (n.factorial : ℝ)⁻¹ • vecIter n X Y := by
  change ∑ n ∈ range k, (((n.factorial : ℚ)⁻¹ : ℚ) : ℝ) • vecIter n X Y = _
  simp

/-- Right-nested bracket of vector fields. -/
def vecNest (n : ℕ) (X : Fin n → AGerm d E) : AGerm d E :=
  nest (L := Vec d) n X

/-- Degree-`n` BCH term in vector fields. -/
def vecTerm (n : ℕ) (xs : List (AGerm d E)) : AGerm d E :=
  term (L := Vec d) n xs

/-- BCH through degree `k` in vector fields. -/
def vecTrunc (k : ℕ) (xs : List (AGerm d E)) : AGerm d E :=
  ∑ n ∈ range (k + 1), vecTerm n xs

@[simp] theorem vecNest_zero (X : Fin 0 → AGerm d E) : vecNest 0 X = 0 := rfl

@[simp] theorem vecNest_one (X : Fin 1 → AGerm d E) : vecNest 1 X = X 0 := rfl

theorem vecNest_succ {n : ℕ} (hn : 0 < n) (X : Fin (n + 1) → AGerm d E) :
    vecNest (n + 1) X = vb (X 0) (vecNest n (Fin.tail X)) :=
  nest_succ (L := Vec d) hn X

theorem vecTerm_eq (n : ℕ) (xs : List (AGerm d E)) :
    vecTerm n xs = ∑ i : Fin n → Fin xs.length, (coeff i : ℝ) • vecNest n (xs.get ∘ i) :=
  rfl

theorem vecTerm_ofFn {m : ℕ} (n : ℕ) (X : Fin m → AGerm d E) :
    vecTerm n (List.ofFn X) = ∑ i : Fin n → Fin m, (coeff i : ℝ) • vecNest n (X ∘ i) :=
  term_ofFn (L := Vec d) n X

/-! ## Varying length -/

/-- Word over the `i`th alphabet `Fin (m i)`. -/
abbrev Word (m : ι → ℕ) (n : ℕ) (i : ι) := Fin n → Fin (m i)

/-- Extract a letter. -/
def wordProj (m : ι → ℕ) {n : ℕ} (a : Fin n) : (Σ i, Word m n i) → Σ i, Fin (m i) :=
  fun w => ⟨w.1, w.2 a⟩

/-- BCH table on words. -/
def wordCoeff (m : ι → ℕ) (n : ℕ) : (Σ i, Word m n i) → ℝ :=
  fun w => coeff w.2

variable {l : Filter ι} {S : Set E}

open Asymptotics in
theorem wordCoeff_bdd {m : ι → ℕ} (n : ℕ) :
    wordCoeff m n =O[widen l (Word m n)] (fun _ => (1 : ℝ)) := by
  obtain ⟨c, hc⟩ := (Set.finite_range fun s => ‖(BCH.table n s : ℝ)‖).bddAbove
  refine isBigO_of_le' (c := c) _ fun i => ?_
  rw [norm_one, mul_one, wordCoeff, BCH.coeff_table]
  exact hc (Set.mem_range_self _)

theorem wordProj_tendsto {m : ι → ℕ} {n : ℕ} (a : Fin n) :
    Tendsto (wordProj m a) (widen l (Word m n)) (widen l (fun i => Fin (m i))) :=
  tendsto_widen_iff.mpr tendsto_widen_fst

/-- BCH term of degree `n`, with a varying number of vector fields. -/
def vterm (n : ℕ) (m : ι → ℕ) (X : LGerm (widen l (fun i => Fin (m i))) S E) :
    LGerm l S E :=
  aggregate (Word m n) 1
    ((AGerm.const (wordCoeff m n) : LGerm (widen l (Word m n)) S ℝ) •
      vecNest n (fun a => X.reidx (wordProj_tendsto a)))

/-- BCH through degree `k`, with a varying number of vector fields. -/
def vtrunc (k : ℕ) (m : ι → ℕ) (X : LGerm (widen l (fun i => Fin (m i))) S E) :
    LGerm l S E :=
  ∑ n ∈ range (k + 1), vterm n m X

/-! ## Pointwise semantics -/

/-- Nest on actual (not germ) vector fields. -/
def fieldNest : (n : ℕ) → (Fin n → E → E) → E → E
  | 0, _ => fun _ => 0
  | 1, v => v 0
  | n + 2, v =>
      let w := fieldNest (n + 1) (Fin.tail v)
      fun x => fderiv ℝ (v 0) x (w x) - fderiv ℝ w x (v 0 x)

/-- Term on actual vector fields. -/
def fieldTerm (n : ℕ) {m : ℕ} (v : Fin m → E → E) (x : E) : E :=
  ∑ j : Fin n → Fin m, (coeff j : ℝ) • fieldNest n (v ∘ j) x

/-- Truncation on actual vector fields. -/
def fieldTrunc (k : ℕ) {m : ℕ} (v : Fin m → E → E) (x : E) : E :=
  ∑ n ∈ range (k + 1), fieldTerm n v x

theorem vecNest_rep (n : ℕ) {X : Fin n → AGerm d E} {v : Fin n → ι → E → E}
    (h : ∀ j, (X j).Rep (v j)) :
    (vecNest n X).Rep (fun i => fieldNest n (fun j => v j i)) := by
  induction n with
  | zero => exact zero_rep
  | succ n ih =>
    cases n with
    | zero => exact h 0
    | succ n =>
      rw [vecNest_succ (Nat.succ_pos _)]
      simp only [fieldNest]
      exact (h 0).vb (ih (v := Fin.tail v) fun j => h j.succ)

theorem vecTerm_rep (n : ℕ) {m : ℕ} {X : Fin m → AGerm d E}
    {v : Fin m → ι → E → E} (h : ∀ j, (X j).Rep (v j)) :
    (vecTerm n (List.ofFn X)).Rep (fun i => fieldTerm n (fun j => v j i)) := by
  rw [vecTerm_ofFn]
  exact sum_rep fun j _ => (vecNest_rep n (v := v ∘ j) fun a => h (j a)).const_smul _

theorem vecTrunc_rep (k : ℕ) {m : ℕ} {X : Fin m → AGerm d E}
    {v : Fin m → ι → E → E} (h : ∀ j, (X j).Rep (v j)) :
    (vecTrunc k (List.ofFn X)).Rep (fun i => fieldTrunc k (fun j => v j i)) :=
  sum_rep fun _ _ => vecTerm_rep _ h

theorem vterm_rep (n : ℕ) {m : ι → ℕ} {X : LGerm (widen l (fun i => Fin (m i))) S E}
    {v} (h : X.Rep v) :
    (vterm n m X).Rep (fun i => fieldTerm n (fun j => v ⟨i, j⟩)) := by
  have hn := vecNest_rep n (fun a => h.reidx (wordProj_tendsto a))
  have hb := (const_rep (wordCoeff m n)).smul hn
  exact (hb.aggregate _ 1).congr (.of_forall fun _ => one_smul ℝ _)

theorem vtrunc_rep (k : ℕ) {m : ι → ℕ} {X : LGerm (widen l (fun i => Fin (m i))) S E}
    {v} (h : X.Rep v) :
    (vtrunc k m X).Rep (fun i => fieldTrunc k (fun j => v ⟨i, j⟩)) :=
  sum_rep fun _ _ => vterm_rep _ h

end BCH
end
end OAI.MathematicalPhysics.NewtonianGravity.Three
