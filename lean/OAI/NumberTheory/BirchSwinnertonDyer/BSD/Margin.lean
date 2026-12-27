module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pivot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistControl

/-!
# Family margins; BoxMat bounds

`hw.tab k : I → Ctrl u ℝ` for a controlled family of words,
`hw.margin` for a valid word in a model plan.

`hc.mult s : Ctrl u ℝ` is s·exp(c). `Slate c w` is a one-sided bound by
such a multiple.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {α β : Type} {u c : α → ℝ} {v : β → ℝ}

def Bound.Lin.mult (hc : Lin u c) : ℝ →+o Ctrl u ℝ where
  toFun s := ⟨_, (ExpLin.const _ s).mul hc.exp⟩
  map_zero' := Ctrl.ext (funext fun _ => zero_mul _)
  map_add' _ _ := Ctrl.ext (funext fun _ => add_mul ..)
  monotone' _ _ h _ := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

@[simp] lemma Bound.Lin.mult_apply (hc : Lin u c) (s) (i) :
    hc.mult s i = s * Real.exp (c i) := rfl

lemma Bound.Lin.mult_reindex (hc : Lin u c) (s) (r : β → α) (hr : Lin v (u ∘ r)) :
    Ctrl.reindex r hr (hc.mult s) = ((hc.comp r).mono hr).mult s := rfl

namespace P4

def Slate (c : α → ℝ) (w : Ctrl u ℝ) : Prop :=
  ∃ s : ℝ, ∀ i, w i ≤ s * Real.exp (c i)

namespace Slate

variable {w z : Ctrl u ℝ}

lemma of_nonpos (h : w ≤ 0) : Slate c w := ⟨0, fun _ => (h _).trans (zero_mul _).ge⟩

lemma zero : Slate c (0 : Ctrl u ℝ) := of_nonpos le_rfl

lemma mult (hc : Lin u c) (s) : Slate c (hc.mult s) := ⟨_, fun _ => le_rfl⟩

lemma of_le (h : Slate c z) (hw : w ≤ z) : Slate c w :=
  let ⟨_, h⟩ := h
  ⟨_, fun _ => (hw _).trans (h _)⟩

lemma bound (h : Slate c w) : ∃ s : ℝ, 0 ≤ s ∧ ∀ i, w i ≤ s * Real.exp (c i) :=
  let ⟨s, h⟩ := h
  ⟨|s|,abs_nonneg _, fun _ => (h _).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)⟩

lemma fits (h : Slate c w) (hc : Lin u c) : ∃ s : ℝ, 0 ≤ s ∧ w ≤ hc.mult s :=
  h.bound

lemma mono {d : α → ℝ} (h : Slate c w) (hd : ∀ i, c i ≤ d i) : Slate d w :=
  let ⟨_, hs,h⟩ := h.bound
  ⟨_, fun _ => (h _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hd _)) hs)⟩

lemma shift {d : α → ℝ} (h : Slate c w) (K : ℝ) (hd : ∀ i, c i ≤ d i + K) : Slate d w :=
  let ⟨s,h⟩ := h.mono hd
  ⟨s * Real.exp K, fun _ => (h _).trans (by
    dsimp only
    rw [add_comm _ K, Real.exp_add, ← mul_assoc])⟩

lemma add (h : Slate c w) (h' : Slate c z) : Slate c (w+z) :=
  let ⟨_,h⟩ := h
  let ⟨_,h'⟩ := h'
  ⟨_, fun _ => (add_le_add (h _) (h' _)).trans (add_mul ..).ge⟩

lemma sup (h : Slate c w) (h' : Slate c z) : Slate c (w ⊔ z) :=
  let ⟨_,h⟩ := h
  let ⟨_,h'⟩ := h'
  ⟨_, fun _ => (max_le_max (h _) (h' _)).trans (max_mul_of_nonneg _ _ (Real.exp_pos _).le).ge⟩

lemma reindex (h : Slate c w) (r : β → α) (hr : Lin v (u ∘ r)) :
    Slate (c ∘ r) (Ctrl.reindex r hr w) :=
  let ⟨_,h⟩ := h
  ⟨_, fun _ => h _⟩

end Slate

open Log

variable {I J K : Type} {w z : α → Wrd I}

namespace WrdCtrl

variable (hw : WrdCtrl u w) (k : Letter → ℝ)

@[instance_reducible]
def tab (h : WrdCtrl u w) (k : Letter → ℝ) (x : I) : Ctrl u ℝ :=
  ⟨_, h.margin k (fun _ => x)⟩

@[simp] lemma tab_apply (x i) : hw.tab k x i = (w i).margin k x := rfl

lemma tab_short (h : ∀ i, (w i).length = 0) : hw.tab k = 0 :=
  funext fun _ => Ctrl.ext (funext fun i => (w i).margin_of_notMem k _ (by
    rw [((w i).axes_empty_iff_short).mpr (h i)]
    exact Set.notMem_empty _))

lemma tab_nonneg (hk : 0 ≤ k) : 0 ≤ hw.tab k :=
  fun _ _ => WW.margin_nonneg _ _ hk

lemma tab_mono {k k' : Letter → ℝ} (h : k ≤ k') : hw.tab k ≤ hw.tab k' :=
  fun _ _ => WW.margin_mono _ _ (fun _ _ _ => h _)

lemma tab_perm (hz : WrdCtrl u z) (h : ∀ i, (w i).atoms.Perm (z i).atoms) :
    hw.tab k = hz.tab k :=
  funext fun _ => Ctrl.ext (funext fun _ => WW.margin_perm _ (h _))

lemma tab_erase_le (p) (h : 0 ≤ k) : (hw.erase p).tab k ≤ hw.tab k :=
  fun _ _ => WW.margin_erase_le _ _ h

lemma tab_scale {x} (h : ∀ i, (w i).Ceiling x (c i)) : Slate c (hw.tab k x) :=
  let ⟨_,_,e⟩ := hw.margin_le k
  ⟨_, fun _ => (le_abs_self _).trans (e _ _ _ (h _))⟩

lemma tab_reindex (r : β → α) (hr : Lin v (u ∘ r)) :
    ((hw.comp r).mono hr).tab k = Ctrl.reindex r hr ∘ hw.tab k := rfl

lemma tab_mul (hz : WrdCtrl u z) : (hw.mul hz).tab k = hw.tab k + hz.tab k := rfl

lemma tab_ins [DecidableEq I] (hc : Lin u c) (a : Letter) (x y : I) :
    (ins a (fun _ => x) hc).tab k y = if x = y then hc.mult (k a) else 0 := by
  apply Ctrl.ext
  split <;> ext <;> simp [*]

lemma tab_reaxis (f : I ↪ J) (x) : (hw.reaxis fun _ => f).tab k (f x) = hw.tab k x :=
  Ctrl.ext (funext fun _ => WW.margin_reaxis _ _ _ f.injective)

lemma tab_off {f : I ↪ J} {y} (hy : y ∉ Set.range f) :
    (hw.reaxis fun _ => f).tab k y = 0 :=
  Ctrl.ext (funext fun _ => WW.margin_of_notMem _ _ _ (by
    rw [WW.axes_reaxis]; exact fun h => hy (Set.image_subset_range _ _ h)))

variable {z : α → Wrd J} (hz : WrdCtrl u z)
    (f : I ↪ K) (g : J ↪ K)

lemma tab_stack (hd : Disjoint (Set.range f) (Set.range g)) :
    let m := ((hw.reaxis fun _ => f).mul (hz.reaxis fun _ => g)).tab k
    m ∘ f = hw.tab k ∧ m ∘ g = hz.tab k ∧
      (∀ x, x ∉ Set.range f → x ∉ Set.range g → m x = 0) := by
  rw [tab_mul (hw.reaxis fun _ => f) k (hz.reaxis fun _ => g)]
  refine ⟨funext fun x => ?_, funext fun x => ?_, fun x hx hx' => ?_⟩
  · rw [Function.comp_apply,Pi.add_apply,tab_reaxis hw,tab_off hz _ (Set.disjoint_left.mp hd
      (Set.mem_range_self x)),add_zero]
  · rw [Function.comp_apply,Pi.add_apply,tab_reaxis hz,tab_off hw _ (Set.disjoint_right.mp hd
      (Set.mem_range_self x)),zero_add]
  · rw [Pi.add_apply,tab_off hw _ hx, tab_off hz _ hx', add_zero]

end WrdCtrl

namespace ModelPlan

variable {M : ModelPlan} {n : ℕ∞} {b : Budget α} {B : α → AxBlock ℝ I}

abbrev Valid.margin (h : M.Valid b B w) : I → Ctrl b.u ℝ :=
  h.ctrl.tab M.cost

abbrev OK.margin (h : M.OK n b B w) : I → Ctrl b.u ℝ :=
  h.valid.margin

lemma Valid.margin_nonneg (h : M.Valid b B w) : 0 ≤ h.margin :=
  h.ctrl.tab_nonneg M.cost M.cost_nonneg

lemma OK.margin_nonneg (h : M.OK n b B w) : 0 ≤ h.margin :=
  h.valid.margin_nonneg

lemma Valid.margin_mul (h : M.Valid b B w) (k : M.Valid b B z) :
    (h.mul k).margin = h.margin + k.margin := rfl

lemma Valid.margin_ins_mul [DecidableEq I] (a : Letter) (x : I) {c : α → ℝ} (hc : Lin b.u c)
    (h : M.Valid b B (fun i => Wrd.ins a x (c i) * w i)) (k : M.Valid b B w)
    (y : I) :
    h.margin y = (if x = y then hc.mult (M.cost a) else 0) + k.margin y :=
  congrArg (· + k.margin y) (WrdCtrl.tab_ins M.cost hc a x y)

end ModelPlan
end P4
end BSD

/-!
# Uniformly bounded matrices
-/


namespace BSD.P4

open scoped _root_.Matrix Kronecker

variable {α β : Type*}

def BoxMat {m n : α → Type} (A : ∀ i, Matrix (m i) (n i) ℤ) : Prop :=
  ∃ C : ℤ, ∀ i a b, |A i a b| ≤ C

namespace BoxMat

variable {m n l : α → Type} {A B : ∀ i, Matrix (m i) (n i) ℤ}

lemma reindex (r : β → α) (h : BoxMat A) : BoxMat (fun i => A (r i)) :=
  h.imp fun _ h _ => h _

lemma bound (h : BoxMat A) : ∃ C : ℤ, 0 ≤ C ∧ ∀ i a b, |A i a b| ≤ C :=
  let ⟨C,h⟩ := h
  ⟨|C|,abs_nonneg _,fun _ _ _ => (h _ _ _).trans (le_abs_self _)⟩

lemma submatrix {m' n' : α → Type} (h : BoxMat A)
    (f : ∀ i, m' i → m i) (g : ∀ i, n' i → n i) :
    BoxMat (fun i => (A i).submatrix (f i) (g i)) :=
  h.imp fun _ h _ _ _ => h _ _ _

lemma transpose (h : BoxMat A) : BoxMat (fun i => (A i)ᵀ) :=
  h.imp fun _ h _ _ _ => h _ _ _

lemma zero : BoxMat (fun i => (0 : Matrix (m i) (n i) ℤ)) :=
  ⟨0,by simp⟩

lemma neg (h : BoxMat A) : BoxMat (fun i => -A i) :=
  h.imp fun _ h _ _ _ => by dsimp only; rw [Matrix.neg_apply,abs_neg]; exact h _ _ _

lemma add (h : BoxMat A) (k : BoxMat B) : BoxMat (fun i => A i + B i) :=
  let ⟨_,h⟩ := h
  let ⟨_,k⟩ := k
  ⟨_, fun _ _ _ => (abs_add_le ..).trans (add_le_add (h ..) (k ..))⟩

lemma one [∀ i, DecidableEq (m i)] :
    BoxMat (fun i => (1 : Matrix (m i) (m i) ℤ)) :=
  ⟨1, fun _ _ _ => by dsimp only; rw [Matrix.one_apply]; split <;> simp⟩

lemma kron {m' n' : α → Type} {B : ∀ i, Matrix (m' i) (n' i) ℤ}
    (h : BoxMat A) (k : BoxMat B) : BoxMat (fun i => A i ⊗ₖ B i) := by
  obtain ⟨C,hC,h⟩ := h.bound
  obtain ⟨D,k⟩ := k
  refine ⟨C*D,fun i a b => ?_⟩
  dsimp only
  rw [Matrix.kroneckerMap_apply, abs_mul]
  exact mul_le_mul (h ..) (k ..) (abs_nonneg _) hC

lemma finite [Finite α] [∀ i, Finite (m i)] [∀ i, Finite (n i)]
    (A : ∀ i, Matrix (m i) (n i) ℤ) : BoxMat A :=
  let ⟨_,h⟩ := (Set.finite_range (fun x : Σ i, m i × n i => |A x.1 x.2.1 x.2.2|)).bddAbove
  ⟨_, fun i a b => h ⟨⟨i,a,b⟩,rfl⟩⟩

lemma const {m n : Type} [Finite m] [Finite n] (A : Matrix m n ℤ) :
    BoxMat (fun _ : α => A) :=
  (finite (fun _ : Unit => A)).reindex (fun _ => ())

lemma weave {L : Type} {w z : α → WW L} (e : ∀ i, WW.Weave (w i) (z i)) :
    BoxMat (fun i => (e i).mat) :=
  ⟨_, fun _ _ _ => WW.Weave.abs_mat_le ..⟩

lemma mul {B : ∀ i, Matrix (n i) (l i) ℤ} [∀ i, Fintype (n i)] {N : ℕ}
    (h : BoxMat A) (k : BoxMat B) (hn : ∀ i, Fintype.card (n i) ≤ N) :
    BoxMat (fun i => A i * B i) := by
  obtain ⟨C,hC,h⟩ := h.bound
  obtain ⟨D,hD,k⟩ := k.bound
  refine ⟨N * (C * D), fun i a b => ?_⟩
  dsimp only
  rw [Matrix.mul_apply]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine (Finset.sum_le_sum (g := fun _ => C * D) (fun _ _ => ?_)).trans ?_
  · rw [abs_mul]
    exact mul_le_mul (h ..) (k ..) (abs_nonneg _) hC
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hn i)) (mul_nonneg hC hD)

end BoxMat

namespace WrdCtrl

variable {I : Type} {u : α → ℝ} {w : α → Wrd I}

lemma card_le (h : WrdCtrl u w) : ∃ N : ℕ, ∀ i, Fintype.card (w i).ι ≤ N := by
  obtain ⟨N,hN⟩ := (h.shapes.image (fun s : Shape => Fintype.card s)).bddAbove
  exact ⟨N, fun i => hN ⟨_,⟨i,rfl⟩,rfl⟩⟩

lemma columns (h : WrdCtrl u w) :
    ∃ N : ℕ, ∃ P : Fin N → ∀ i, Matrix (w i).ι Unit ℤ,
      (∀ j, BoxMat (P j)) ∧ ∀ i, ∑ j, P j i * (P j i)ᵀ = 1 := by
  obtain ⟨N,hN⟩ := h.card_le
  let e (i) : (w i).ι ↪ Fin N :=
    ((Fintype.equivFin _).toEmbedding).trans (Fin.castLEEmb (hN i))
  refine ⟨N,fun j i => Matrix.of (fun a _ => if e i a = j then 1 else 0), ?_, ?_⟩
  · exact fun _ => ⟨1,fun _ _ _ => by dsimp only; rw [Matrix.of_apply]; split <;> simp⟩
  · intro i
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply,(e i).injective.eq_iff]

end WrdCtrl

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
