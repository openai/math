module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOSymbol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact

/-!
# Operator order calculus

Elementary calculus of `OrdOp`: the all-shifts Sobolev estimate. It composes
with adding orders. We can reason via matrix coefficients, given some
(weaker) mapping properties a priori; use this e.g. to implement the adjoint
formalism despite equality only on data fitting some Sobolev weight.

We also give some symbolic consequences of `QTAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ} {I J K : Type}
variable {b : Budget} {m l s t : ℝ}

/-- Scalar version of `OrdOp`. -/
def OrdC (b : Budget) (m : ℝ) (T : Hy (Op (Λ n) (Λ n))) : Prop :=
  ∀ s : ℝ, ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (Bd (sob (s + m)) (sob s) T C)

/-! ## Basic order algebra

We also supply scalar variants below. -/

namespace OrdOp

variable {T S : Hy (FOp n I J)}

theorem bd (h : OrdOp b m T) (s) : OBd b (vsob (s+m)) (vsob s) T 1 :=
  let ⟨C, hb, h⟩ := h s; ⟨C, h, hb⟩

theorem of_bd (h : ∀ s, OBd b (vsob (s+m)) (vsob s) T 1) : OrdOp b m T :=
  fun s => let ⟨C, h, hb⟩ := h s; ⟨C, hb, h⟩

theorem bd_le (h : OrdOp b m T) (hle : s + m ≤ t) : OBd b (vsob t) (vsob s) T 1 :=
  (h.bd s).wmono_ev (.of_forall (vsob_mono hle)) (.of_forall le_rfl)

theorem bd_in (h : OrdOp b m T) (t) : OBd b (vsob t) (vsob (t-m)) T 1 :=
  h.bd_le (sub_add_cancel _ _).le

theorem mono_order (h : OrdOp b m T) (hle : m ≤ l) : OrdOp b l T :=
  .of_bd fun s => h.bd_le (by gcongr)

theorem cong_order (h : OrdOp b m T) (he : m = l) : OrdOp b l T := he ▸ h

theorem mono_budget (h : OrdOp b m T) {b' : Budget} (hb : b ≤ b') : OrdOp b' m T :=
  .of_bd fun s => (h.bd s).mono hb

theorem congr (h : OrdOp b m T) (he : Ev (T = S)) : OrdOp b m S :=
  .of_bd fun s => (h.bd s).congr he

theorem zero : OrdOp b m (0 : Hy (FOp n I J)) := .of_bd fun _ => .zero

theorem add (h : OrdOp b m T) (g : OrdOp b m S) : OrdOp b m (T + S) :=
  .of_bd fun s => (h.bd s).add (g.bd s)

theorem neg (h : OrdOp b m T) : OrdOp b m (-T) :=
  .of_bd fun s => (h.bd s).neg

theorem sub (h : OrdOp b m T) (g : OrdOp b m S) : OrdOp b m (T - S) :=
  .of_bd fun s => (h.bd s).sub (g.bd s)

theorem sub_trans {U : Hy (FOp n I J)} (h : OrdOp b m (T - S)) (g : OrdOp b m (S - U)) :
    OrdOp b m (T - U) := by simpa using h.add g

theorem sub_symm (h : OrdOp b m (T - S)) : OrdOp b m (S - T) := by simpa using h.neg

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → FOp n I J)}
    (h : ∀ i ∈ s, OrdOp b m (f i)) : OrdOp b m (∑ i ∈ s, f i) :=
  .of_bd fun t => .sum fun i hi => (h i hi).bd t

theorem smul (h : OrdOp b m T) {r : Hy ℂ} (hr : ‖r‖ ≲[b] 1) : OrdOp b m (r • T) :=
  .of_bd fun s => by simpa using (h.bd s).smul hr

theorem rsmul (h : OrdOp b m T) {r : Hy ℝ} (hr : r ≲[b] 1) : OrdOp b m (r • T) :=
  .of_bd fun s => by simpa using (h.bd s).rsmul hr

theorem id : OrdOp b 0 (LinearMap.id : Hy (FOp n I I)) :=
  .of_bd fun s => .of_ball (.of_forall (by rw [add_zero]; exact .id))

theorem comp {U : Hy (FOp n J K)} (h : OrdOp b m U) (g : OrdOp b l T) :
    OrdOp b (m+l) (U ∘ₗ T) :=
  .of_bd fun s => by simpa [add_assoc] using (h.bd s).comp (g.bd (s + m))

theorem comp_sub_comp {U V : Hy (FOp n J K)} {m' l' e : ℝ}
    (hu : OrdOp b m U) (gs : OrdOp b l S)
    (hd : OrdOp b m' (U - V)) (gd : OrdOp b l' (T - S))
    (h₁ : m + l' ≤ e) (h₂ : m' + l ≤ e) :
    OrdOp b e ((U ∘ₗ T) - (V ∘ₗ S)) := by
  have h := (hu.comp gd).mono_order h₁
  have g := (hd.comp gs).mono_order h₂
  simp only [LinearMap.comp_sub] at h
  simp only [LinearMap.sub_comp] at g
  exact h.sub_trans g

end OrdOp

namespace OrdC

variable {T S : Hy (Op (Λ n) (Λ n))}

theorem bd (h : OrdC b m T) (s) : OBd b (sob (s+m)) (sob s) T 1 :=
  let ⟨C, hb, h⟩ := h s; ⟨C, h, hb⟩

theorem of_bd (h : ∀ s, OBd b (sob (s+m)) (sob s) T 1) : OrdC b m T :=
  fun s => let ⟨C, h, hb⟩ := h s; ⟨C, hb, h⟩

theorem bd_le (h : OrdC b m T) (hle : s + m ≤ t) : OBd b (sob t) (sob s) T 1 :=
  (h.bd s).wmono_ev (.of_forall (sob_mono hle)) (.of_forall le_rfl)

theorem bd_in (h : OrdC b m T) (t) : OBd b (sob t) (sob (t-m)) T 1 :=
  h.bd_le (sub_add_cancel _ _).le

theorem mono_order (h : OrdC b m T) (hle : m ≤ l) : OrdC b l T :=
  .of_bd fun s => h.bd_le (by gcongr)

theorem cong_order (h : OrdC b m T) (he : m = l) : OrdC b l T := he ▸ h

theorem mono_budget (h : OrdC b m T) {b' : Budget} (hb : b ≤ b') : OrdC b' m T :=
  .of_bd fun s => (h.bd s).mono hb

theorem congr (h : OrdC b m T) (he : Ev (T = S)) : OrdC b m S :=
  .of_bd fun s => (h.bd s).congr he

theorem zero : OrdC b m (0 : Hy (Op (Λ n) (Λ n))) := .of_bd fun _ => .zero

theorem add (h : OrdC b m T) (g : OrdC b m S) : OrdC b m (T + S) :=
  .of_bd fun s => (h.bd s).add (g.bd s)

theorem neg (h : OrdC b m T) : OrdC b m (-T) :=
  .of_bd fun s => (h.bd s).neg

theorem sub (h : OrdC b m T) (g : OrdC b m S) : OrdC b m (T - S) :=
  .of_bd fun s => (h.bd s).sub (g.bd s)

theorem sub_trans {U : Hy (Op (Λ n) (Λ n))} (h : OrdC b m (T - S)) (g : OrdC b m (S - U)) :
    OrdC b m (T - U) := by simpa using h.add g

theorem sub_symm (h : OrdC b m (T - S)) : OrdC b m (S - T) := by simpa using h.neg

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → Op (Λ n) (Λ n))}
    (h : ∀ i ∈ s, OrdC b m (f i)) : OrdC b m (∑ i ∈ s, f i) :=
  .of_bd fun t => .sum fun i hi => (h i hi).bd t

theorem smul (h : OrdC b m T) {r : Hy ℂ} (hr : ‖r‖ ≲[b] 1) : OrdC b m (r • T) :=
  .of_bd fun s => by simpa using (h.bd s).smul hr

theorem rsmul (h : OrdC b m T) {r : Hy ℝ} (hr : r ≲[b] 1) : OrdC b m (r • T) :=
  .of_bd fun s => by simpa using (h.bd s).rsmul hr

theorem id : OrdC b 0 (LinearMap.id : Hy (Op (Λ n) (Λ n))) :=
  .of_bd fun s => .of_ball (.of_forall (by rw [add_zero]; exact .id))

theorem comp {U : Hy (Op (Λ n) (Λ n))} (h : OrdC b m U) (g : OrdC b l T) :
    OrdC b (m+l) (U ∘ₗ T) :=
  .of_bd fun s => by simpa [add_assoc] using (h.bd s).comp (g.bd (s + m))

theorem comp_sub_comp {U V : Hy (Op (Λ n) (Λ n))} {m' l' e : ℝ}
    (hu : OrdC b m U) (gs : OrdC b l S)
    (hd : OrdC b m' (U - V)) (gd : OrdC b l' (T - S))
    (h₁ : m + l' ≤ e) (h₂ : m' + l ≤ e) :
    OrdC b e ((U ∘ₗ T) - (V ∘ₗ S)) := by
  have h := (hu.comp gd).mono_order h₁
  have g := (hd.comp gs).mono_order h₂
  simp only [LinearMap.comp_sub] at h
  simp only [LinearMap.sub_comp] at g
  exact h.sub_trans g

end OrdC

/-! ## Blocks and entries -/

section
variable {T : Hy (FOp n I J)}

theorem OrdOp.entry (h : OrdOp b m T) (j : Hy J) (i : Hy I) :
    OrdC b m (Micro.entry T j i) :=
  .of_bd fun s => (h.bd s).entry j i

variable [Fintype I] [Fintype J]

theorem OrdOp.of_entry (h : ∀ (j : J) (i : I), OrdC b m (Micro.entry T j i)) : OrdOp b m T :=
  .of_bd fun s => .of_entry fun j i => (h j i).bd s

theorem OrdOp.block {U : Hy (J → I → Op (Λ n) (Λ n))}
    (h : ∀ (j : J) (i : I), OrdC b m (U j i)) : OrdOp b m (block U) :=
  .of_entry fun j i => (h j i).congr (.of_forall (by intro; rw [entry_block]))

end

section
variable {A B : Type}
variable {T : Hy (FOp n (I × A) (J × B))}

theorem OrdOp.bentry (h : OrdOp b m T) (j : Hy J) (i : Hy I) :
    OrdOp b m (Micro.bentry T j i) :=
  .of_bd fun s => (h.bd s).bentry j i

variable [Fintype I] [Fintype J]

theorem OrdOp.of_bentry (h : ∀ (j : J) (i : I), OrdOp b m (Micro.bentry T j i)) : OrdOp b m T :=
  .of_bd fun s => .of_bentry fun j i => (h j i).bd s

theorem OrdOp.bblock {U : Hy (J → I → FOp n A B)}
    (h : ∀ (j : J) (i : I), OrdOp b m (U j i)) : OrdOp b m (bblock U) :=
  .of_bentry fun j i => (h j i).congr (.of_forall (by intro; rw [bentry_bblock]))

end

/-! ## Coefficient bound and multipliers -/

theorem OrdOp.mat_le {T : Hy (FOp n I J)} (h : OrdOp b m T)
    (s) (j : Hy (Λ n × J)) (i : Hy (Λ n × I)) :
    vsob s j * ‖mat T j i‖ ≲[b] vsob (s+m) i := by
  simpa only [one_mul] using (h.bd s).mat_le j i

theorem OrdOp.diag {d : Hy (Arr (Λ n × I))}
    (h : ∀ i : Hy (Λ n × I), ‖d i‖ ≲[b] vsob m i) :
    OrdOp b m (diagOp d) := by
  refine .of_bd fun s => rBd_diagOp fun i => ?_
  simp only [one_mul, vsob_add, Wt.mul_apply]
  exact .mul .rfl (h i)

theorem OrdOp.weight : OrdOp b m (weightOp (vsob m) : Hy (FOp n I I)) :=
  .of_bd fun s => .of_ball (.of_forall (by rw [vsob_add]; exact bd_weightOp _ _))

theorem OrdOp.diff (i : Fin n) : OrdOp b 1 (vdiffOp i : Hy (FOp n I I)) :=
  .of_bd fun s => .of_ball (.of_forall (bd_vdiffOp_sob s i))

theorem OrdOp.proj (p : Hy (Set (Λ n × I))) : OrdOp b 0 (projOp p) :=
  .of_bd fun s => .of_ball (.of_forall (by rw [add_zero]; exact bd_projOp ..))

theorem OrdC.mat_le {T : Hy (Op (Λ n) (Λ n))} (h : OrdC b m T)
    (s) (j : Hy (Λ n)) (i : Hy (Λ n)) :
    sob s j * ‖mat T j i‖ ≲[b] sob (s+m) i := by
  simpa only [one_mul] using (h.bd s).mat_le j i

theorem OrdC.diag {d : Hy (Arr (Λ n))}
    (h : ∀ i : Hy (Λ n), ‖d i‖ ≲[b] sob m i) :
    OrdC b m (diagOp d) := by
  refine .of_bd fun s => rBd_diagOp fun i => ?_
  simp only [one_mul, sob_add, Wt.mul_apply]
  exact .mul .rfl (h i)

theorem OrdC.weight : OrdC b m (weightOp (sob m) : Hy (Op (Λ n) (Λ n))) :=
  .of_bd fun s => .of_ball (.of_forall (by rw [sob_add]; exact bd_weightOp _ _))

theorem OrdC.diff (i : Fin n) : OrdC b 1 (diffOp i : Hy (Op (Λ n) (Λ n))) :=
  .of_bd fun s => .of_ball (.of_forall (bd_diffOp_sob s i))

theorem OrdC.proj (p : Hy (Set (Λ n))) : OrdC b 0 (projOp p) :=
  .of_bd fun s => .of_ball (.of_forall (by rw [add_zero]; exact bd_projOp ..))

theorem OrdOp.mmul [Fintype I] [Fintype J] {a : Hy (Λ n → Matrix J I ℂ)}
    (h : ∀ i : Hy (Λ n), ‖a i‖ ≲[b] sob m i) : OrdOp b m (mmulOp a) := by
  refine .of_entry fun j i => ?_
  simp only [entry_mmulOp]
  exact .diag fun k => Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (Matrix.norm_entry_le_entrywise_sup_norm _))) (h k)

/-! ## Symbolic consequences -/

variable {ρ δ : ℝ}

theorem QTGood.exists_slack (good : QTGood ρ δ) :
    ∃ ρ' δ' : ℝ, ρ' < ρ ∧ δ < δ' ∧ QTGood ρ' δ' := by
  obtain ⟨ρ', hs, hr⟩ := exists_between good.lt
  obtain ⟨δ', hl, h⟩ := exists_between hs
  exact ⟨ρ', δ', hr, hl, good.nonneg.trans hl.le, h, hr.le.trans good.le⟩

theorem QTGood.exists_deep (good : QTGood ρ δ) (m e : ℝ) (N : ℕ) :
    ∃ M ≥ N, m - M * (ρ - δ) ≤ e := by
  obtain ⟨K, h⟩ := exists_nat_gt ((m-e) / (ρ-δ))
  refine ⟨max N K, le_max_left .., sub_le_comm.mp
    ((div_le_iff₀ (sub_pos.mpr good.lt)).mp (h.le.trans ?_))⟩
  exact_mod_cast le_max_right N K

namespace SymOn

variable [Fintype I] [Fintype J] [Fintype K]
variable {a : Hy (MSym n J K)} {c : Hy (MSym n I J)}

theorem mix_sum (ha : Symb b ρ δ m a) (hc : Symb b ρ δ l c)
    (good : QTGood ρ δ) (σ) (N M : ℕ) :
    Symb b ρ δ (m + l - N * (ρ - δ)) (∑ j ∈ Finset.Ico N M, Micro.mixTerm σ j a c) := by
  refine .sum fun j hj => (ha.mixTerm hc σ j).mono_order ?_
  exact sub_le_sub_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Ico.mp hj).1)
      (sub_nonneg.mpr good.lt.le)) _

variable [QTAPI]

theorem qt_order (ha : Symb b ρ δ m a) (good : QTGood ρ δ) (t : ℝ) :
    OrdOp b m (qt t a) := QTAPI.qt_order ha good t

theorem qt_high (ha : Symb b ρ δ m a) (h : HighBd b l a) (good : QTGood ρ δ) (t : ℝ) :
    OrdOp b l (qt t a) := by
  obtain ⟨_, _, hr, hd, good'⟩ := good.exists_slack
  exact (QTAPI.improve ha good h hr hd).qt_order good' t

/-- Composition expansion where only the first `N` terms are exhibited.
The operator error can be pushed arbitrarily deep by including a correction
`d` at the next order. -/
theorem qt_asymp (ha : Symb b ρ δ m a) (hc : Symb b ρ δ l c)
    (good : QTGood ρ δ) (r t h) (N : ℕ) (e : ℝ) :
    ∃ d : Hy (MSym n I K), Symb b ρ δ (m + l - N * (ρ - δ)) d ∧
      OrdOp b e ((qt r a ∘ₗ qt t c) -
        qt h ((∑ j ∈ Finset.range N, Micro.mixTerm (.comp r t h) j a c) + d)) := by
  obtain ⟨M, hM, hle⟩ := good.exists_deep (m+l) e N
  refine ⟨_, ha.mix_sum hc good (.comp r t h) N M, ?_⟩
  simp only [Finset.sum_range_add_sum_Ico _ hM]
  exact (QTAPI.qt_comp ha hc good r t h M).mono_order hle

theorem qt_asymp0 (ha : Symb b ρ δ m a) (hc : Symb b ρ δ l c)
    (good : QTGood ρ δ) (r t h e) :
    ∃ d : Hy (MSym n I K), Symb b ρ δ (m + l) d ∧
      OrdOp b e ((qt r a ∘ₗ qt t c) - qt h d) := by
  simpa using ha.qt_asymp hc good r t h 0 e

theorem qt_asymp1 (ha : Symb b ρ δ m a) (hc : Symb b ρ δ l c)
    (good : QTGood ρ δ) (r t h e) :
    ∃ d : Hy (MSym n I K), Symb b ρ δ (m + l - (ρ - δ)) d ∧
      OrdOp b e ((qt r a ∘ₗ qt t c) - qt h ((fun z => a z * c z) + d)) := by
  simpa only [Nat.cast_one, one_mul, Finset.sum_range_one, mixTerm_zero]
    using ha.qt_asymp hc good r t h 1 e

theorem weyl_asymp2 (ha : Symb b ρ δ m a) (hc : Symb b ρ δ l c)
    (good : QTGood ρ δ) (e) :
    ∃ d : Hy (MSym n I K), Symb b ρ δ (m + l - 2 * (ρ - δ)) d ∧
      OrdOp b e ((weyl a ∘ₗ weyl c) - weyl ((fun z => a z * c z)
        + (2 * Complex.I)⁻¹ • Micro.pbracket a c + d)) := by
  simpa only [Nat.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, mixTerm_zero, mixTerm_one_weyl]
    using ha.qt_asymp hc good (1/2) (1/2) (1/2) 2 e

theorem qt_comp1 (ha : Symb b ρ δ m a) (hc : Symb b ρ δ l c)
    (good : QTGood ρ δ) (r t h) :
    OrdOp b (m + l - (ρ - δ)) ((qt r a ∘ₗ qt t c) - qt h (fun z => a z * c z)) := by
  simpa only [Nat.cast_one, one_mul, Finset.sum_range_one, mixTerm_zero]
    using QTAPI.qt_comp ha hc good r t h 1

theorem weyl_comp2 (ha : Symb b ρ δ m a) (hc : Symb b ρ δ l c)
    (good : QTGood ρ δ) :
    OrdOp b (m + l - 2 * (ρ - δ)) ((weyl a ∘ₗ weyl c) - weyl ((fun z => a z * c z)
        + (2 * Complex.I)⁻¹ • Micro.pbracket a c)) := by
  simpa only [Nat.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, mixTerm_zero, mixTerm_one_weyl]
    using QTAPI.qt_comp ha hc good (1/2) (1/2) (1/2) 2

end SymOn

/-! ## Scalar symbols -/

def boxC (a : PS n → ℂ) : MSym n Unit Unit :=
  fun z => Matrix.of fun _ _ => a z

def mixTermC (σ : Mix) (j : ℕ) (a c : PS n → ℂ) : PS n → ℂ :=
  fun z => mixTerm σ j (boxC a) (boxC c) z () ()

def pbracketC (a c : PS n → ℂ) (z : PS n) : ℂ :=
  ∑ i, (pξ i a z * px i c z - px i a z * pξ i c z)

private theorem fd_boxC (a : PS n → ℂ) (z v i j) :
    fderiv ℝ (boxC a) z v i j = fderiv ℝ a z v := by
  let L : ℂ ≃L[ℝ] Matrix Unit Unit ℂ :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun w => Matrix.of fun _ _ => w
        invFun := fun A => A () ()
        left_inv := fun _ => rfl
        right_inv := fun _ => by ext; rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  change fderiv ℝ (L ∘ a) z v i j = _
  rw [L.comp_fderiv]
  rfl

theorem px_boxC (i) (a : PS n → ℂ) : px i (boxC a) = boxC (px i a) := by
  ext; exact fd_boxC ..

theorem pξ_boxC (i) (a : PS n → ℂ) : pξ i (boxC a) = boxC (pξ i a) := by
  ext; exact fd_boxC ..

theorem pbracket_boxC (a c : PS n → ℂ) :
    pbracket (boxC a) (boxC c) = boxC (pbracketC a c) := by
  ext
  simp only [pbracket, px_boxC, pξ_boxC]
  simp [boxC, pbracketC, Matrix.sum_apply, Matrix.mul_apply]

theorem mixTermC_zero (σ) (a c : PS n → ℂ) : mixTermC σ 0 a c = a * c := by
  funext z
  simp [mixTermC, mixTerm_zero, Matrix.mul_apply, boxC]

theorem mixTermC_one_weyl (a c : PS n → ℂ) :
    mixTermC (.comp (1/2) (1/2) (1/2)) 1 a c =
      (2 * Complex.I)⁻¹ • pbracketC a c := by
  funext z
  rw [mixTermC, mixTerm_one_weyl, pbracket_boxC]
  rfl

theorem pzs_boxC (t) (a : PS n → ℂ) : pzs t (boxC a) = boxC (pzs t a) := by
  induction t with
  | nil => rfl
  | cons d t ih =>
    rw [pzs, pzs, ih]
    cases d
    · exact px_boxC ..
    · exact pξ_boxC ..

theorem mixTermC_eq (σ) (j) (a c : PS n → ℂ) (z) :
    mixTermC σ j a c z = (j.factorial : ℂ)⁻¹ *
      ∑ t : MixTrace n j, t.coeff σ * (pzs t.left a z * pzs t.right c z) := by
  rw [mixTermC, mixTerm_eq]
  simp only [pzs_boxC]
  simp [Matrix.sum_apply, Matrix.mul_apply, boxC]

variable {a c : Hy (PS n → ℂ)}

theorem SymOn.to_boxC {P D k} (ha : SymOn b P D ρ δ m k a) :
    SymOn b P D ρ δ m k (boxC a) :=
  .matrix fun _ _ => ha

theorem HighBd.to_boxC (ha : HighBd b m a) : HighBd b m (boxC a) :=
  .matrix fun _ _ => ha

theorem SymOn.mixC (ha : Symb b ρ δ m a) (hc : Symb b ρ δ l c) (σ) (j : ℕ) :
    Symb b ρ δ (m + l - j * (ρ - δ)) (mixTermC σ j a c) :=
  (ha.to_boxC.mixTerm hc.to_boxC σ j).entry () ()

namespace SymOn

variable [QTAPI]

theorem qtC_order (ha : Symb b ρ δ m a) (good : QTGood ρ δ) (t : ℝ) :
    OrdC b m (qtC t a) :=
  ((ha.to_boxC.qt_order good t).entry () ()).congr (.of_forall (entry_qt ..))

theorem qtC_high (ha : Symb b ρ δ m a) (h : HighBd b l a) (good : QTGood ρ δ) (t : ℝ) :
    OrdC b l (qtC t a) :=
  ((ha.to_boxC.qt_high h.to_boxC good t).entry () ()).congr (.of_forall (entry_qt ..))

theorem qtC_comp (ha : Symb b ρ δ m a) (hc : Symb b ρ δ l c)
    (good : QTGood ρ δ) (r t h) (N : ℕ) :
    OrdC b (m + l - N * (ρ - δ))
      ((qtC r a ∘ₗ qtC t c) - qtC h (∑ j ∈ Finset.range N, mixTermC (.comp r t h) j a c)) := by
  refine ((QTAPI.qt_comp ha.to_boxC hc.to_boxC good r t h N).entry () ()).congr ?_
  refine .of_forall ?_
  intro i
  rw [entry_sub, entry_comp, Fintype.sum_unique, entry_qt, entry_qt, entry_qt]
  refine congrArg _ (congrArg _ (funext fun z => ?_))
  simp [Finset.sum_apply, Matrix.sum_apply, mixTermC]

theorem qtC_comp1 (ha : Symb b ρ δ m a) (hc : Symb b ρ δ l c)
    (good : QTGood ρ δ) (r t h) :
    OrdC b (m + l - (ρ - δ)) ((qtC r a ∘ₗ qtC t c) - qtC h (a * c)) := by
  simpa only [Nat.cast_one, one_mul, Finset.sum_range_one, mixTermC_zero]
    using ha.qtC_comp hc good r t h 1

theorem weylC_comp2 (ha : Symb b ρ δ m a) (hc : Symb b ρ δ l c)
    (good : QTGood ρ δ) :
    OrdC b (m + l - 2 * (ρ - δ)) ((weylC a ∘ₗ weylC c) - weylC ((a * c)
        + (2 * Complex.I)⁻¹ • pbracketC a c)) := by
  simpa only [Nat.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, mixTermC_zero, mixTermC_one_weyl]
    using ha.qtC_comp hc good (1/2) (1/2) (1/2) 2

theorem mollC_symbol (ha : RawSym b ρ δ m 0 a) {ρ' δ' : ℝ}
    (good : QTGood ρ' δ') (N : ℕ) :
    Symb b ρ' δ' m (mollC ρ' δ' N a) :=
  (QTAPI.moll_symbol ha.to_boxC good N).entry () ()

theorem mollC_error {ρ' δ' ε : ℝ} {M N : ℕ} (ha : HighJet b ρ δ m N a)
    (good : QTGood ρ' δ') (hρ : ρ' + ε ≤ ρ) (hδ : δ + ε ≤ δ') (hM : N ≤ M) :
    HighBd b (m - N * ε) (mollC ρ' δ' M a - a) :=
  (QTAPI.moll_error ha.to_boxC good hρ hδ hM).entry () ()

omit [QTAPI] in
private theorem boxC_form (a : PS n → ℂ) (z) (v : Unit → ℂ) :
    max 0 (star v ⬝ᵥ boxC a z *ᵥ v).re =
      max 0 (a z).re * ‖v ()‖ ^ 2 := by
  rw [dotProduct, Fintype.sum_unique, Matrix.mulVec, dotProduct, Fintype.sum_unique]
  change max 0 (conj (v ()) * (a z * v ())).re = _
  rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow,
    max_mul_of_nonneg _ _ (sq_nonneg _), Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul]

theorem gardingC (ha : Symb b ρ δ m a) (good : QTGood ρ δ)
    {r : ℝ} (hr : m - (ρ - δ) ≤ r)
    (upper : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → max 0 (a z).re ≲[b] brk z.2 ^ r) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (∀ u, Fits (sob (m/2)) u →
      ∀ R, Ball (sob (r/2)) u R → (pair u (weylC a u)).re ≤ C * R ^ 2) := by
  obtain ⟨C, hb, hc⟩ := QTAPI.garding ha.to_boxC good hr (fun z hz v => by
    simp only [boxC_form]
    exact (upper z hz).mul (.of_le (.of_forall (sq_nonneg _))
      (.of_forall (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v ()) 2))))
  have h := (ha.to_boxC.qt_order good (1/2)).bd_le
    (show -(m/2) + m ≤ m/2 by linarith)
  refine ⟨C, hb, ?_⟩
  filter_upwards [hc, h.maps] with i hc hm u hu R hr
  specialize hc _ (hu.inj ()) R (hr.inj ())
  have hz : Fits (vsob (-(m/2))) (weyl (boxC a) (inj () u)) := hm.ap (hu.inj ())
  have hx : Fits (vsob (-(m/2)))⁻¹ (inj () u) := by
    rw [← vsob_neg, neg_neg]
    exact hu.inj ()
  rw [hx.pair_sum_pr hz, Fintype.sum_unique, pr_inj_self] at hc
  change (pair u (Micro.entry (qt (1/2) (boxC a)) () () u)).re ≤ _ at hc
  rw [entry_qt] at hc
  exact hc

end SymOn

/-! ## Frequency multipliers -/

section

theorem qtC_freq (t) (a : V n → ℂ) :
    qtC t (fun z => a z.2) = diagOp (fun k => a (freq k)) := by
  rw [qtC_eq, ← scalarK_diag]
  congr 1
  funext k l
  dsimp only
  simp only [analyze_const, unit_apply, sub_eq_zero]
  split
  · subst l; rw [qtCenter_diag, one_mul, mul_one]
  · rw [zero_mul, mul_zero]

theorem qt_freq [Fintype I] (t) (a : V n → Matrix J I ℂ) :
    qt t (fun z => a z.2) = mmulOp (fun k => a (freq k)) := by
  apply entry_ext
  intro j i
  rw [entry_qt, entry_mmulOp]
  exact qtC_freq t (fun ξ => a ξ j i)

theorem qt_one [Fintype I] [DecidableEq I] (t) :
    qt t (1 : MSym n I I) = LinearMap.id :=
  (qt_freq t (fun _ => 1)).trans mmulOp_one

section
variable [Fintype I] [DecidableEq I]

theorem qt_diag (t) (a : V n → ℂ) :
    qt t (fun z => a z.2 • (1 : Matrix I I ℂ)) =
      diagOp (fun p => a (freq p.1)) := by
  rw [qt_freq t (fun ξ => a ξ • (1 : Matrix I I ℂ))]
  refine LinearMap.ext fun u => vecAt_ext fun k => ?_
  rw [vecAt_mmulOp, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

theorem qt_weight (t m) :
    qt t (fun z => brk z.2 ^ m • (1 : Matrix I I ℂ)) =
      weightOp (vsob (n := n) m) :=
  qt_diag t (fun ξ => ((brk ξ ^ m : ℝ) : ℂ))

theorem qt_diff (t) (i : Fin n) :
    qt t (fun z => (Complex.I * z.2 i) • (1 : Matrix I I ℂ)) =
      vdiffOp i :=
  qt_diag t (fun ξ => Complex.I * ξ i)

end
end

/-! ## Requantization -/

section

variable [Fintype I] [Fintype J]

/-- Contracted mixed derivative, for the first change-of-quantization term. -/
def crossD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : PS n → E) (z) :=
  ∑ i, px i (pξ i a) z

theorem mixTerm_one_const [DecidableEq I] (σ) (a : MSym n I J) :
    mixTerm σ 1 a 1 = (σ.s / Complex.I) • crossD a := by
  have hx (i : Fin n) (v : Matrix I I ℂ) : px i (fun _ => v) = 0 :=
    funext fun z => by unfold px; rw [fderiv_const_apply]; rfl
  have hy (i : Fin n) (v : Matrix I I ℂ) : pξ i (fun _ => v) = 0 :=
    funext fun z => by unfold pξ; rw [fderiv_const_apply]; rfl
  have hx0 (i : Fin n) : px i (0 : MSym n I I) = 0 := hx i 0
  change mixTerm σ 1 a (fun _ => 1) = _
  funext z
  rw [mixTerm_one, mixD, Pi.smul_apply, crossD, Finset.smul_sum]
  simp only [hx, hy, hx0, Pi.zero_apply, Matrix.mul_one, Matrix.mul_zero, smul_zero,
    add_zero]

namespace SymOn

variable {a : Hy (MSym n I J)}

theorem crossD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Hy (PS n → E)}
    {P D} (ha : SymOn b P D ρ δ m ⊤ a) :
    SymOn b P D ρ δ (m - (ρ - δ)) ⊤ (crossD a) :=
  .sum_apply fun i _ => ((ha.pξ i).px i).cong_order (by abel)

theorem matrix_one [DecidableEq I] {P D k} :
    SymOn b P D ρ δ 0 k (1 : Hy (MSym n I I)) :=
  .const 1

variable [QTAPI]

theorem qt_change_asymp (ha : Symb b ρ δ m a) (good : QTGood ρ δ)
    (r t e) :
    ∃ d : Hy (MSym n I J), Symb b ρ δ (m - (ρ - δ)) d ∧
      OrdOp b e (qt r a - qt t (a + d)) := by
  classical
  simpa only [qt_one, add_zero, Pi.one_apply, Matrix.mul_one, LinearMap.comp_id]
    using ha.qt_asymp1 matrix_one good r t t e

theorem qt_change (ha : Symb b ρ δ m a) (good : QTGood ρ δ) (r t) :
    OrdOp b (m - (ρ - δ)) (qt r a - qt t a) := by
  classical
  simpa only [qt_one, add_zero, Pi.one_apply, Matrix.mul_one, LinearMap.comp_id]
    using ha.qt_comp1 matrix_one good r t t

theorem qt_change_asymp2 (ha : Symb b ρ δ m a) (good : QTGood ρ δ)
    (r t e : ℝ) :
    ∃ d : Hy (MSym n I J), Symb b ρ δ (m - 2 * (ρ - δ)) d ∧
      OrdOp b e (qt r a - qt t (a + (((r - t : ℝ) : ℂ) / Complex.I) • Micro.crossD a + d)) := by
  classical
  simpa only [Nat.cast_ofNat, qt_one, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, add_zero, mixTerm_zero, mixTerm_one_const, Mix.comp,
    Pi.one_apply, Matrix.mul_one, LinearMap.comp_id]
    using ha.qt_asymp matrix_one good r t t 2 e

theorem qt_change2 (ha : Symb b ρ δ m a) (good : QTGood ρ δ)
    (r t : ℝ) :
    OrdOp b (m - 2 * (ρ - δ))
      (qt r a - qt t (a + (((r - t : ℝ) : ℂ) / Complex.I) • Micro.crossD a)) := by
  classical
  simpa only [Nat.cast_ofNat, qt_one, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, add_zero, mixTerm_zero, mixTerm_one_const, Mix.comp,
    Pi.one_apply, Matrix.mul_one, LinearMap.comp_id]
    using QTAPI.qt_comp ha matrix_one good r t t 2

end SymOn
end

namespace SymOn

variable [QTAPI]

theorem qtC_change (ha : Symb b ρ δ m a) (good : QTGood ρ δ) (r t) :
    OrdC b (m - (ρ - δ)) (qtC r a - qtC t a) := by
  simpa only [entry_sub, entry_qt, boxC, Matrix.of_apply] using
    (ha.to_boxC.qt_change good r t).entry () ()

theorem qtC_change2 (ha : Symb b ρ δ m a) (good : QTGood ρ δ)
    (r t : ℝ) :
    OrdC b (m - 2 * (ρ - δ))
      (qtC r a - qtC t (a + (((r - t : ℝ) : ℂ) / Complex.I) • Micro.crossD a)) := by
  refine ((ha.to_boxC.qt_change2 good r t).entry () ()).congr ?_
  refine .of_forall ?_
  intro
  rw [entry_sub, entry_qt, entry_qt]
  refine congrArg _ (congrArg _ (funext fun z => ?_))
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, Micro.crossD,
    pξ_boxC, px_boxC, Matrix.sum_apply]
  rfl

end SymOn

/-! ## Sobolev tests and adjoints -/

namespace OrdOp

variable {T S : Hy (FOp n I J)}

theorem congr_fits (h : OrdOp b m T)
    (he : ∀ s, Ev (∀ x, Fits (vsob s) x → T x = S x)) :
    OrdOp b m S :=
  .of_bd fun t => (h.bd t).mapBd ((he _).mono fun e _ h => h.congr e)

theorem diff_fits (he : ∀ s, Ev (∀ x, Fits (vsob s) x → T x = S x)) :
    OrdOp b m (T - S) :=
  zero.congr_fits fun s => (he s).mono fun e x hx => (sub_eq_zero.mpr (e x hx)).symm

theorem byRows (h : OrdOp b m T) (s) : Ev (ByRows (vsob s) T) :=
  (h.bd_in s).maps.mono Maps.byRows

theorem of_test (hr : ∀ s, Ev (ByRows (vsob s) T))
    (h : ∀ s, RTestBd b.Bound (vsob (s+m)) (vsob s) T 1) :
    OrdOp b m T :=
  .of_bd fun s => (h s).bd (hr _)

theorem eq_of_mat (h : OrdOp b m T) (hr : ∀ s, Ev (ByRows (vsob s) S))
    (he : Ev (mat T = mat S)) (s) :
    Ev (∀ x, Fits (vsob s) x → T x = S x) := by
  filter_upwards [(h.bd_in s).maps, hr s, he] with i g r e x
  exact g.eq_of_mat r (by rw [e]; intros; rfl)

theorem congr_mat (h : OrdOp b m T) (hr : ∀ s, Ev (ByRows (vsob s) S))
    (he : Ev (mat T = mat S)) :
    OrdOp b m S :=
  h.congr_fits (h.eq_of_mat hr he)

theorem bd_dual (h : OrdOp b m T) (hst : m ≤ s + t) :
    OBd b (vsob s) (vsob t)⁻¹ T 1 := by
  simp only [← vsob_neg]
  exact h.bd_le (by linarith)

theorem adj (h : OrdOp b m T) : OrdOp b m (Micro.adj T) := by
  refine .of_bd fun s => ?_
  simpa only [inv_inv, ← vsob_neg, neg_neg] using
    (h.bd_dual (show m ≤ -s + (s+m) by simp)).adj

theorem pair_adj (h : OrdOp b m T) (hst : m ≤ s + t) :
    Ev (∀ x y, Fits (vsob s) x → Fits (vsob t) y →
      pair x (Micro.adj T y) = pair (T x) y) :=
  (h.bd_dual hst).maps.mono fun g _ _ hx hy => g.pair_adj hx (by rwa [inv_inv])

variable [Fintype I] [Fintype J] {f : Hy (MSym n I J)}

theorem adj_qt (h : OrdOp b m (qt t f)) (s) :
    Ev (∀ x, Fits (vsob s) x → Micro.adj (qt t f) x = qt (1-t) (fun z => (f z)ᴴ) x) :=
  h.adj.eq_of_mat (fun _ => .of_forall (fun [_] => (produces_qt _ _).byRows))
    (.of_forall (mat_adjoint_qt ..)) s

theorem adj_sub_qt (h : OrdOp b m (T - qt t f)) (hf : OrdOp b l (qt t f)) :
    OrdOp b m (Micro.adj T - qt (1-t) (fun z => (f z)ᴴ)) := by
  have h' := h.adj
  simp only [adj_sub] at h'
  exact h'.sub_trans (diff_fits hf.adj_qt)

end OrdOp

theorem mat_adjoint_qtC (t : ℝ) (f : PS n → ℂ) :
    mat (adj (qtC t f)) = mat (qtC (1-t) (fun z => conj (f z))) := by
  funext i j
  have h := congrFun (congrFun (mat_adjoint_qt t (boxC f)) (i, ())) (j, ())
  rw [mat_adj, ← mat_entry, ← mat_entry, entry_qt, entry_qt] at h
  rw [mat_adj]
  exact h

namespace OrdC

variable {T S : Hy (Op (Λ n) (Λ n))}

theorem congr_fits (h : OrdC b m T)
    (he : ∀ s, Ev (∀ x, Fits (sob s) x → T x = S x)) :
    OrdC b m S :=
  .of_bd fun t => (h.bd t).mapBd ((he _).mono fun e _ h => h.congr e)

theorem diff_fits (he : ∀ s, Ev (∀ x, Fits (sob s) x → T x = S x)) :
    OrdC b m (T - S) :=
  zero.congr_fits fun s => (he s).mono fun e x hx => (sub_eq_zero.mpr (e x hx)).symm

theorem byRows (h : OrdC b m T) (s) : Ev (ByRows (sob s) T) :=
  (h.bd_in s).maps.mono Maps.byRows

theorem of_test (hr : ∀ s, Ev (ByRows (sob s) T))
    (h : ∀ s, RTestBd b.Bound (sob (s+m)) (sob s) T 1) :
    OrdC b m T :=
  .of_bd fun s => (h s).bd (hr _)

theorem eq_of_mat (h : OrdC b m T) (hr : ∀ s, Ev (ByRows (sob s) S))
    (he : Ev (mat T = mat S)) (s) :
    Ev (∀ x, Fits (sob s) x → T x = S x) := by
  filter_upwards [(h.bd_in s).maps, hr s, he] with i g r e x
  exact g.eq_of_mat r (by rw [e]; intros; rfl)

theorem congr_mat (h : OrdC b m T) (hr : ∀ s, Ev (ByRows (sob s) S))
    (he : Ev (mat T = mat S)) :
    OrdC b m S :=
  h.congr_fits (h.eq_of_mat hr he)

theorem bd_dual (h : OrdC b m T) (hst : m ≤ s + t) :
    OBd b (sob s) (sob t)⁻¹ T 1 := by
  simp only [← sob_neg]
  exact h.bd_le (by linarith)

theorem adj (h : OrdC b m T) : OrdC b m (Micro.adj T) := by
  refine .of_bd fun s => ?_
  simpa only [inv_inv, ← sob_neg, neg_neg] using
    (h.bd_dual (show m ≤ -s + (s+m) by simp)).adj

theorem pair_adj (h : OrdC b m T) (hst : m ≤ s + t) :
    Ev (∀ x y, Fits (sob s) x → Fits (sob t) y →
      pair x (Micro.adj T y) = pair (T x) y) :=
  (h.bd_dual hst).maps.mono fun g _ _ hx hy => g.pair_adj hx (by rwa [inv_inv])

variable {f : Hy (PS n → ℂ)}

theorem adj_qtC (h : OrdC b m (qtC t f)) (s) :
    Ev (∀ x, Fits (sob s) x → Micro.adj (qtC t f) x = qtC (1-t) (fun z => conj (f z)) x) :=
  h.adj.eq_of_mat (fun _ => .of_forall (fun [_] => (produces_qtC _ _).byRows))
    (.of_forall (mat_adjoint_qtC ..)) s

theorem adj_sub_qtC (h : OrdC b m (T - qtC t f)) (hf : OrdC b l (qtC t f)) :
    OrdC b m (Micro.adj T - qtC (1-t) (fun z => conj (f z))) := by
  have h' := h.adj
  simp only [adj_sub] at h'
  exact h'.sub_trans (diff_fits hf.adj_qtC)

end OrdC

/-! ## Gårding with operator perturbations -/

/-- Upper form bound on the space given by `w`, by a budget-bounded
multiple of the squared `z` norm. -/
def FormUpper (b : Budget) (w z : Hy (Wt I)) (T : Hy (Op I I)) :=
  ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (∀ u, Fits w u →
    ∀ R, Ball z u R → (pair u (T u)).re ≤ C * R ^ 2)

namespace FormUpper

variable {w z : Hy (Wt I)} {T S : Hy (Op I I)}

theorem add (h : FormUpper b w z T) (g : FormUpper b w z S) :
    FormUpper b w z (T + S) := by
  obtain ⟨C, hb, h⟩ := h
  obtain ⟨D, gb, g⟩ := g
  refine ⟨_, hb.add gb, ?_⟩
  filter_upwards [h, g] with i h g u hu R hr
  rw [LinearMap.add_apply, pair_add_right, Complex.add_re, add_mul]
  exact add_le_add (h u hu R hr) (g u hu R hr)

theorem of_bd (h : OBd b z z⁻¹ T 1) : FormUpper b w z T := by
  obtain ⟨C, h, hb⟩ := h
  refine ⟨C, hb, ?_⟩
  filter_upwards [h] with i h u hu R hr
  have hr' : Ball z⁻¹⁻¹ u R := by rwa [inv_inv]
  rw [sq, mul_left_comm]
  exact (Complex.re_le_norm _).trans (hr'.pair_le (h.ap hr))

theorem perturb (h : FormUpper b w z T) (h' : OBd b z z⁻¹ (S - T) 1) :
    FormUpper b w z S := by
  simpa using (of_bd h').add h

theorem ap (h : FormUpper b w z T) {u : Hy (Arr I)} (hu : Ev (Fits w u))
    {R : Hy ℝ} (hr : OBall b z u R) :
    max 0 (pair u (T u)).re ≲[b] R ^ 2 := by
  obtain ⟨C, hb, h⟩ := h
  obtain ⟨r, h₀, h₁⟩ := hr
  simp only [sq]
  refine Budget.Bound.trans ?_ (hb.mul_left (h₁.mul h₁))
  -- C may be negative; use absolute value
  refine .of_abs_le ?_
  filter_upwards [h, hu, h₀] with i h hu h₀
  rw [abs_of_nonneg (le_max_left _ _), ← sq]
  exact max_le (abs_nonneg _) ((h u hu r h₀).trans (le_abs_self _))

end FormUpper

theorem SymOn.garding_perturb [QTAPI] [Fintype I]
    {T : Hy (FOp n I I)} {f : Hy (MSym n I I)}
    (ha : Symb b ρ δ m f) (good : QTGood ρ δ) (hl : m - (ρ - δ) ≤ l)
    (upper : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → ∀ v : Hy (I → ℂ),
      max 0 (star v ⬝ᵥ (f z *ᵥ v)).re ≲[b] brk z.2 ^ l * ‖v‖ ^ 2)
    (he : OrdOp b l (T - qt t f)) :
    FormUpper b (vsob (m/2)) (vsob (l/2)) T := by
  refine FormUpper.perturb (QTAPI.garding ha good hl upper) ?_
  exact (he.sub_trans ((ha.qt_change good t (1/2)).mono_order hl)).bd_dual (by linarith)

/-! ## Fixed smooth coefficients -/

open scoped ContDiff

theorem symb_position_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V n → E} (hp : TPer f) (hc : ContDiff ℝ ∞ f) :
    Symb b 1 0 0 (fun z => f z.1) := by
  refine .position le_rfl (fun _ => .of_forall hp) ?_
  intro x j _
  let k : Hy (Λ n) := (exists_grid_Icc 0 x).choose
  have hx : Ev (grid k + x ∈ Set.Icc 0 (0+1)) :=
    .of_forall (by intro; rw [add_comm (grid k)]; exact (exists_grid_Icc 0 x).choose_spec)
  exact ((AllJetAt.of_compact (b := b) isCompact_Icc (fun _ _ => hc.contDiffAt) hx).comp_add_left
      (grid k)).congr (.of_forall (.of_forall fun y => by dsimp only; rw [add_comm, hp])) j

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
