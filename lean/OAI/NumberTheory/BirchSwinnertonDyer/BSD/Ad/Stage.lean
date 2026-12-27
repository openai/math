module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Rack.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Analytic

/-! Sparse matrix actions and score faces. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Flat H H.Row Filter Topology
open scoped Classical

open scoped _root_.Matrix Kronecker
variable {I J K L A B C D : Type} {lam : ℝ}
variable {s : Finset Base} {p q : Base}
variable {R : Rack I} {S : Rack J}

namespace Price

variable (P : Price Base lam)

/-- A separated column operation, with spectator left box. -/
theorem right_ker (d : Box Base) {b c : Box Base} [Fintype b.I]
    (k : Ker c b ℂ) (X : Matrix d.I b.I ℂ) :
    P (Ten.choi d c (X * k.matrix)) ≤
    P (Ten.choi d b X) + fee lam k.matrix.opNorm := by
  let := Fintype.ofFinite d.I
  let y (x : d.I × b.I) := X x.1 x.2
  let l := (Ker.id d ℂ).prod k.transpose
  have e : l.act y = (fun x => (X * k.matrix) x.1 x.2) := by
    funext x
    change ∑ᶠ z : d.I × b.I, X z.1 z.2 *
      ((Ker.id d ℂ).val z.1 x.1 * k.val x.2 z.2) = _
    simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type_right,
      Ker.id,Ker.delta_val,Matrix.mul_apply,Ker.matrix]
  unfold Ten.choi
  rw [← e]
  refine (P.act_bound l y).trans (add_le_add le_rfl (fee_mono P.pos.le ?_))
  rw [Ker.opNorm_prod, Ker.transpose_matrix,Matrix.opNorm_transpose]
  exact mul_le_of_le_one_left k.matrix.opNorm_nonneg Ker.opNorm_id

end Price

/-- Sparse matrix as a tensor. -/
abbrev Rack.scene [Zero K] (R : Rack I) (S : Rack J)
    (m : Matrix I J K) : Ten Base K :=
  (R.prod S).plot (fun x => m x.1 x.2)

theorem Rack.scene_eq [Zero K] (R : Rack I) (S : Rack J)
    (m : Matrix I J K) :
    R.scene S m = Ten.choi R.box S.box (R.seat S m) := rfl

theorem Rack.tensor_scene [Zero K] [Finite D] (R : Rack I) (m : Matrix D I K) (p) :
    R.tensor m p = (Rack.leg p D).scene R m :=
  Rack.tensor_eq_plot ..

namespace Price

variable (P : Price Base lam)

theorem transpose_scene (R : Rack I) (S : Rack J) (m : Matrix I J ℂ) :
    P (S.scene R mᵀ) = P (R.scene S m) := by
  rw [Rack.scene_eq,← Rack.transpose_seat,P.choi_transpose]
  rfl

/-- Sparse column operation. -/
theorem right_pass [Fintype I] (T : Rack L) {m : Matrix I J ℂ} {r}
    (h : R.Pass S m r) (X : Matrix L I ℂ) :
    P (T.scene S (X * m)) ≤ P (T.scene R X) + fee lam r := by
  let := Fintype.ofFinite R.box.I
  obtain ⟨k,hk,e⟩ := h
  rw [Rack.scene_eq,← hk.seat_mul]
  exact (P.right_ker _ k _).trans (add_le_add le_rfl (fee_mono P.pos.le e))

theorem left_pass [Fintype I] (T : Rack L) {m : Matrix J I ℂ} {r}
    (h : R.Pass S mᵀ r) (X : Matrix I L ℂ) :
    P (S.scene T (m * X)) ≤ P (R.scene T X) + fee lam r := by
  rw [← P.transpose_scene, Matrix.transpose_mul,← P.transpose_scene R]
  exact P.right_pass _ h _

theorem right_leg [Fintype I] [Finite J] (q) (T : Rack L)
    (m : Matrix I J ℂ) (X : Matrix L I ℂ) :
    P (T.scene (.leg q J) (X * m)) ≤ P (T.scene (.leg q I) X) + fee lam m.opNorm :=
  P.right_pass T (.at_point (p:=q)
    (Rack.leg_on _ (by simp)) (Rack.leg_on _ (by simp)) _) X

theorem left_leg [Fintype I] [Finite J] (q) (T : Rack L)
    (m : Matrix J I ℂ) (X : Matrix I L ℂ) :
    P ((Rack.leg q J).scene T (m * X)) ≤
      P ((Rack.leg q I).scene T X) + fee lam m.opNorm := by
  rw [← P.transpose_scene, Matrix.transpose_mul,
    ← P.transpose_scene (Rack.leg q I), ← Matrix.opNorm_transpose m]
  exact P.right_leg ..

theorem matrix_tensor [Fintype I] [Finite J] (q) (T : Rack L)
    (m : Matrix J I ℂ) (X : Matrix I L ℂ) :
    P (T.tensor (m * X) q) ≤ P (T.tensor X q) + fee lam m.opNorm := by
  simp only [Rack.tensor_scene]
  exact P.left_leg ..

theorem isometry_tensor [Fintype I] [Fintype J] [DecidableEq I] (q) (T : Rack L)
    {m : Matrix J I ℂ} (h : mᴴ * m = 1) (X : Matrix I L ℂ) :
    P (T.tensor (m * X) q) = P (T.tensor X q) := by
  have fee' := fee_nonpos P.pos.le (Matrix.opNorm_le_one_of_iso h)
  apply le_antisymm
  · exact (P.matrix_tensor ..).trans (add_le_of_nonpos_right fee')
  · have := P.matrix_tensor q T mᴴ (m * X)
    rw [← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.opNorm_conjTranspose] at this
    exact this.trans (add_le_of_nonpos_right fee')

namespace Inherits

variable {P} [Field K] {H : TF Base K} {σ : K →+* ℂ}

/-- A ground-defined sparse operator. -/
theorem right_sparse [Fintype I] [Finite J]
    (h : P.Inherits H σ) (ht : H.Triv) (T : Rack L)
    (R : Rack I) (S : Rack J)
    (m : Matrix I J K) (X : Matrix L I ℂ) :
    P (T.scene S (X * m.map σ)) ≤
    P (T.scene R X) + H (R.scene S m) + fee lam (m.map σ).opNorm := by
  let := Fintype.ofFinite R.box.I
  have e := h.vecMul_prod ht T.box R.box S.box (R.seat S m) (T.seat R X)
  rw [Rack.seat_map, ← Rack.seat_mul, Rack.opNorm_seat] at e
  exact e

theorem right_sum [Fintype I]
    (h : P.Inherits H σ) (ht : H.Triv) (hd : DenseRange σ)
    (T : Rack L) (hR : R.On s) (hS : S.On s)
    [Fintype D] {m : D → Matrix I J ℂ} {r : D → ℝ} (hm : ∀ d, R.Pass S (m d) (r d))
    (X : Matrix L I ℂ) :
    P (T.scene S (X * ∑ d, m d)) ≤
    P (T.scene R X) + ↑(H.width s * Real.log (Nat.card D)) + fee lam (∑ d, r d) := by
  let := Fintype.ofFinite R.box.I
  choose k hk hb using hm
  have hl : R.Lifts S (∑ d, m d) (∑ d, (k d).matrix) := by
    generalize (Finset.univ : Finset D) = t
    induction t using Finset.induction with
    | empty => simpa using Rack.lifts_zero R S
    | @insert d t e ih =>
      rw [Finset.sum_insert e,Finset.sum_insert e]
      exact (hk d).add ih
  rw [Rack.scene_eq, ← hl.seat_mul]
  exact (h.vecMul_prod_sum ht hd T.box _ _ hR hS k _).trans
    (add_le_add le_rfl (fee_mono P.pos.le
      ((Matrix.opNorm_sum_le ..).trans (Finset.sum_le_sum fun d _ => hb d))))

end Inherits
end Price

/-! Accessible scores and cutting faces. -/

namespace Rack

/-- Scores realized by summing local scores. -/
def Reads (R : Rack I) (f : I → ℝ) : Prop :=
  ∃ v, R.box.fmt.ASep v ∧ ∀ i, v (R.code i) = f i

/-- A quantity determined by one leg admits an actual local score. -/
theorem local_score (p : Base) (f : I → K) (d : K)
    (h : ∀ i j, R.same p i j → f i = f j) :
    ∃ v, R.box.fmt.Local p v ∧ (∀ i, v (R.code i) = f i) ∧
    ∀ a, v a = d ∨ v a ∈ Set.range f := by
  let g i := R.box.fmt.coord p (R.code i)
  have through : Function.FactorsThrough f g := fun _ _ e => h _ _ (R.box.fmt.coord_eq.mp e)
  refine ⟨Function.extend g f (fun _ => d) ∘ R.box.fmt.coord p,
    fun _ _ e => congrArg (Function.extend g f (fun _ => d)) (R.box.fmt.coord_eq.mpr e),
    through.extend_apply _, ?_⟩
  intro a
  simp only [Function.comp_apply]
  by_cases e : R.box.fmt.coord p a ∈ Set.range g
  · obtain ⟨i,hi⟩ := e
    right
    rw [← hi,through.extend_apply]
    exact ⟨_,rfl⟩
  exact Or.inl (Function.extend_apply' _ _ _ e)

theorem Reads.of_local {f} (p) (h : ∀ i j, R.same p i j → f i = f j) :
    R.Reads f := by
  obtain ⟨v,hv,e,-⟩ := local_score p f 0 h
  exact ⟨v,hv.asep,e⟩

theorem Reads.add {f g} (hf : R.Reads f) (hg : R.Reads g) :
    R.Reads (fun i => f i + g i) := by
  obtain ⟨v,hv,e⟩ := hf
  obtain ⟨w,hw,e'⟩ := hg
  exact ⟨_, hv.add hw,fun i => by rw [e,e']⟩

end Rack

namespace Price
variable (P : Price Base lam)

theorem le_coe_real (x) : P x ≤ ↑(P.real x) := by
  unfold real
  cases P x <;> simp

theorem face_box {b : Box Base} {v : b.I → ℝ} (hv : b.fmt.ASep v)
    {x y : b.I → ℂ}
    (on : ∀ i, x i ≠ 0 → v i ≤ 0)
    (face : ∀ i, y i = if v i = 0 then x i else 0) :
    P (b.tensor y) ≤ P (b.tensor x) := by
  by_cases hx : x = 0
  · have hy : y = 0 := funext (fun i => by rw [face,hx]; simp)
    rw [hy,hx]
  let z (t : ℝ) i := (Real.exp (t*v i) : ℂ) * x i
  have hz : Tendsto z atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    rw [face i]
    dsimp only [z]
    by_cases e : x i = 0
    · simp [e]
    rcases (on i e).eq_or_lt with h|h
    · simp [h]
    rw [_root_.ite_eq_right h.ne]
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg h)).ofReal.mul_const (x i)
  apply le_of_tendsto (tendsto_tensor (p := fun _ => P) tendsto_const_nhds hz)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [← P.coe_real (t:= b.tensor x) hx]
  apply le_trans (b := ↑(P.real (b.tensor (z t))))
  · exact P.le_coe_real _
  · have H := P.score_le (u:=fun i => t*v i) (v:=0) (by
      intro s i j
      simp only [Pi.sub_apply,Pi.zero_apply,sub_zero]
      rw [← mul_add, hv, mul_add]) (fun i h => mul_nonpos_of_nonneg_of_nonpos ht (on i h))
    simpa [z] using H

theorem face_plot {f : I → ℝ} (hf : R.Reads f) {x y}
    (on : ∀ i, x i ≠ 0 → f i ≤ 0)
    (face : ∀ i, y i = if f i = 0 then x i else 0) :
    P (R.plot y) ≤ P (R.plot x) := by
  obtain ⟨v,hv,e⟩ := hf
  apply P.face_box hv
  · intro a ha
    obtain ⟨i,rfl,hi⟩ := R.pack_nonzero _ ha
    rw [e]
    exact on i hi
  · intro a
    by_cases ha : a ∈ Set.range R.code
    · obtain ⟨i,rfl⟩ := ha
      simp only [Rack.pack_code,e]
      exact face i
    · simp [R.pack_of_not x ha,R.pack_of_not y ha]

theorem triangular [Finite A] [Finite B]
    (R : Rack I) (S : Rack J) (M : Matrix A I ℂ) (N : Matrix B J ℂ)
    (Y : Matrix A J ℂ) (q) :
    P ((R.sum S).tensor (Matrix.fromBlocks M 0 0 N) q) ≤
    P ((R.sum S).tensor (Matrix.fromBlocks M Y 0 N) q) := by
  let T := (Rack.leg q (A ⊕ B)).prod (R.sum S)
  let f : A ⊕ B → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  let g : I ⊕ J → ℝ := Sum.elim (fun _ => 0) (fun _ => -1)
  have hf : T.Reads (fun z => f z.1) :=
    .of_local q fun _ _ e => congrArg f (e.1 rfl)
  have hg : T.Reads (fun z => g z.2) := by
    apply Rack.Reads.of_local 0
    rintro ⟨_,i|j⟩ ⟨_,i'|j'⟩ e <;> first | rfl | simp [T] at e
  simp only [Rack.tensor_eq_plot]
  apply P.face_plot (hf.add hg)
  · rintro ⟨a|b,i|j⟩ h <;> norm_num [f,g] at *
  · rintro ⟨a|b,i|j⟩ <;> norm_num [f,g]

end Price
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
