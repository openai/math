module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Fourier
public import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
p-adic approximations in the weight filtration; multiplication
preserving slope of approximation cost.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open Filter Topology
open scoped Real Manifold
open Function.Periodic (qParam)

open PowerSeries (coeff)
namespace Det

open scoped PowerSeries

abbrev PS (p : Nat.Primes) := ℚ_[p]⟦X⟧

variable {p : Nat.Primes}

def scale (p : Nat.Primes) : ℝ := ‖(p.val : ℚ_[p])‖

theorem scale_pos (p) : 0 < scale p :=
  norm_pos_iff.mpr (by exact_mod_cast p.property.ne_zero)

theorem scale_le (p) : scale p ≤ 1 := by
  rw [scale,Padic.norm_p]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast p.property.one_lt.le)

def Small (r : ℕ) (w : PS p) := ∀ n, ‖coeff n w‖ ≤ scale p ^ r

namespace Small

variable {r s : ℕ} {w w' : PS p}

theorem mono (hw : Small r w) (h : s ≤ r) : Small s w :=
  fun n => (hw n).trans (pow_le_pow_of_le_one (scale_pos p).le (scale_le p) h)

theorem zero : Small r (0 : PS p) := by
  intro n; rw [map_zero,norm_zero]; exact pow_nonneg (scale_pos _).le _

theorem sum_bound {ι : Type*} (t : Finset ι) (w : ι → ℚ_[p]) {B : ℝ}
    (h : 0 ≤ B) (hw : ∀ i ∈ t, ‖w i‖ ≤ B) :
    ‖∑ i ∈ t, w i‖ ≤ B :=
  Finset.sum_induction _ (fun x => ‖x‖ ≤ B)
    (fun _ _ x y => (Padic.nonarchimedean ..).trans (max_le x y)) (by simpa) hw

theorem add (hw : Small r w) (hw' : Small r w') : Small r (w+w') := by
  intro n
  rw [map_add]
  exact (Padic.nonarchimedean ..).trans (max_le (hw n) (hw' n))

theorem sub (hw : Small r w) (hw' : Small r w') : Small r (w-w') := by
  rw [sub_eq_add_neg]
  refine hw.add fun n => ?_
  rw [map_neg,norm_neg]; exact hw' n

theorem mul (hw : Small r w) (hw' : Small s w') : Small (r+s) (w*w') := by
  intro n
  rw [PowerSeries.coeff_mul]
  have := scale_pos p
  apply sum_bound _ _ (by positivity)
  intro i _
  rw [norm_mul,pow_add]
  exact mul_le_mul (hw _) (hw' _) (norm_nonneg _) (by positivity)

theorem integral (p : Nat.Primes) (F : ZS) : Small 0 (changeTo ℚ_[p] F) := by
  intro n; rw [coeff_change,pow_zero]; exact Padic.norm_int_le_one _

end Small

/-- In the weight filtration. -/
def Weighted (σ : ℚ_[p] →+* ℂ) (N k : ℕ) (w : PS p) : Prop :=
  ∃ f ∈ V N k, Expansion (PowerSeries.map σ w) f

variable {σ : ℚ_[p] →+* ℂ} {N k l : ℕ}

namespace Weighted

variable {w v : PS p}

theorem zero : Weighted σ N k 0 :=
  ⟨0,Submodule.zero_mem _,by rw [map_zero]; exact .zero⟩

theorem mono (h : Weighted σ N k w) (t : k ≤ l) : Weighted σ N l w := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨_,V.mono t hf,e⟩

theorem add (h : Weighted σ N k w) (h' : Weighted σ N k v) :
    Weighted σ N k (w+v) := by
  obtain ⟨_,hf,e⟩ := h
  obtain ⟨_,hg,d⟩ := h'
  exact ⟨_,Submodule.add_mem _ hf hg,by rw [map_add]; exact e.add d⟩

theorem sub (h : Weighted σ N k w) (h' : Weighted σ N k v) :
    Weighted σ N k (w-v) := by
  obtain ⟨_,hf,e⟩ := h
  obtain ⟨_,hg,d⟩ := h'
  exact ⟨_,Submodule.sub_mem _ hf hg,by rw [map_sub]; exact e.sub d⟩

theorem mul (h : Weighted σ N k w) (h' : Weighted σ N l v) :
    Weighted σ N (k+l) (w*v) := by
  obtain ⟨_,hf,e⟩ := h
  obtain ⟨_,hg,d⟩ := h'
  exact ⟨_,V.mul hf hg,by rw [map_mul]; exact e.mul d⟩

end Weighted

def Approx (σ : ℚ_[p] →+* ℂ) (N D k : ℕ) (F : ZS) : Prop :=
  ∀ r, ∃ w, Weighted σ N (k+D*r) w ∧ Small (r+1) (changeTo ℚ_[p] F - w)

namespace Approx

variable {D : ℕ} {F G : ZS}

theorem mono (h : Approx σ N D k F) (t : k ≤ l) : Approx σ N D l F := by
  intro r
  obtain ⟨w,hw,e⟩ := h r
  exact ⟨w,hw.mono (by omega),e⟩

theorem mul (h : Approx σ N D k F) (h' : Approx σ N D l G) :
    Approx σ N D (k+l) (F*G) := by
  intro r
  let f := changeTo ℚ_[p] F
  let g := changeTo ℚ_[p] G
  suffices aux : ∀ j ≤ r+1, ∀ w, Weighted σ N (k+D*j) w → Small j (f-w) →
      ∃ v, Weighted σ N (k+l+D*r) v ∧ Small (r+1) ((f-w)*g-v) by
    simpa only [map_mul,sub_zero] using
      aux 0 (by omega) 0 .zero (by rw [sub_zero]; exact .integral _ _)
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    intro w _ e
    exact ⟨0,.zero,by rw [sub_zero]; exact e.mul (.integral _ _)⟩
  | of_succ j hj ih =>
    intro w hw e
    obtain ⟨x,hx,ex⟩ := h j
    obtain ⟨y,hy,ey⟩ := h' (r-j)
    change Small _ (f-x) at ex
    change Small _ (g-y) at ey
    obtain ⟨v,hv,ev⟩ := ih x (hx.mono (by gcongr; omega)) ex
    refine ⟨v+(x-w)*y, hv.add (((hx.sub hw).mul hy).mono ?_), ?_⟩
    · rw [add_add_add_comm, ← mul_add]; gcongr; omega
    · have d : Small j (x-w) := by
        rw [show x-w = (f-w) - (f-x) by abel]
        exact e.sub (ex.mono (by omega))
      rw [show (f-w)*g - (v+(x-w)*y) = ((f-x)*g-v) + (x-w)*(g-y) by ring]
      exact ev.add ((d.mul ey).mono (by omega))

theorem exactSeries {g} (h : Expansion (changeTo ℂ F) g) (hg : g ∈ V N k) :
    Approx σ N D k F := by
  intro r
  refine ⟨changeTo ℚ_[p] F, ⟨g,V.mono (by omega) hg,?_⟩, by rw [sub_self]; exact .zero⟩
  have e : PowerSeries.map σ (changeTo ℚ_[p] F) = changeTo ℂ F := by
    ext; rw [PowerSeries.coeff_map,coeff_change,coeff_change,map_intCast]
  rwa [e]

theorem one : Approx σ N D k 1 :=
  exactSeries (by rw [map_one]; exact .one) V.one

theorem pow (h : Approx σ N D k F) (n : ℕ) : Approx σ N D (k*n) (F^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

end Approx

/-- Dimension bound transferred to any coefficients of a family:
the number of weighted rows in an invertible matrix. -/
theorem weighted_rows [NeZero N] {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ_[p]) (ha : A.det ≠ 0) (s : ι → ℕ) (t : Finset ι)
    (h : ∀ i ∈ t, ∃ w, Weighted σ N k w ∧ ∀ j, A i j = coeff (s j) w) :
    t.card ≤ Dim.rate N * (k+1)^3 := by
  let B := σ.mapMatrix A
  have hb : B.det ≠ 0 := by
    unfold B; rw [← RingHom.map_det]; exact (map_ne_zero σ).mpr ha
  have l : LinearIndependent ℂ (fun i : t => B i) :=
    (Matrix.linearIndependent_rows_of_det_ne_zero hb).comp _ Subtype.val_injective
  choose w hw e using fun i : t => h i.val i.property
  choose g hg x using hw
  obtain ⟨inst,d⟩ := Dim.quasi N k
  suffices h' : LinearIndependent ℂ (fun i => (⟨g i,hg i⟩ : V N k)) by
    simpa using h'.fintype_card_le_finrank.trans d
  apply LinearIndependent.of_comp (V N k).subtype
  rw [Fintype.linearIndependent_iff] at l ⊢
  intro b z
  have q := (Expansion.sum (s:=Finset.univ) (fun i _ => (x i).smul (b i))).zero_iff.mpr z
  apply l
  funext j
  have u (i : t) : coeff (s j) (PowerSeries.map σ (w i)) = B i j := by
    rw [PowerSeries.coeff_map, ← e]
    rfl
  simpa only [map_sum,map_smul,map_zero,u,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
    using congrArg (coeff (s j)) q

/-! ## p-adic determinant bound -/

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem det_bound {B : ℝ} (hB : 0 ≤ B) (t : Finset ι)
    (A : Matrix ι ι ℚ_[p]) (h : ∀ i j, ‖A i j‖ ≤ if i ∈ t then B else 1) :
    ‖A.det‖ ≤ B^t.card := by
  rw [← det_transpose,det_apply]
  apply Small.sum_bound _ _ (by positivity)
  intro u _
  simp only [transpose_apply]
  rw [norm_units_zsmul,norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h i (u i))).trans ?_
  rw [Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_const]

private theorem det_padic [NeZero N] (hk : 2 * (Dim.rate N * (k+1)^3) ≤ Fintype.card ι)
    (r : ℕ) (w : ι → PS p) (hw : ∀ i, Weighted σ N k (w i))
    (s : ι → ℕ) (A : Matrix ι ι ℚ_[p])
    (ha : ∀ i j, ‖A i j‖ ≤ 1)
    (he : ∀ i j, ‖A i j - coeff (s j) (w i)‖ ≤ scale p ^ (2*r)) :
    ‖A.det‖ ≤ scale p ^ (r*Fintype.card ι) := by
  let v := fun i j => coeff (s j) (w i)
  let e := A.row - v
  have eq : A.det = ∑ t : Finset ι, (of (t.piecewise e v)).det := by
    have l := detRowAlternating.toMultilinearMap.map_add_univ e v
    rw [show e+v=A.row from sub_add_cancel ..] at l
    exact l
  have sp := (scale_pos p).le
  rw [eq]
  apply Small.sum_bound _ _ (by positivity)
  intro t _
  rcases eq_or_ne (of (t.piecewise e v)).det 0 with z|ne
  · rw [z,norm_zero]; positivity
  have low := weighted_rows (σ:=σ) (N:=N) (k:=k) _ ne s tᶜ (by
    intro i hi
    refine ⟨_,hw i,fun j => ?_⟩
    rw [of_apply,Finset.piecewise_eq_of_notMem _ _ _ (Finset.mem_compl.mp hi)])
  have many : Fintype.card ι ≤ 2*t.card := by
    rw [Finset.card_compl] at low
    omega
  refine (det_bound (pow_nonneg sp (2*r)) t _ ?_).trans ?_
  · intro i j
    rw [of_apply]
    split
    · rw [Finset.piecewise_eq_of_mem _ _ _ ‹_›]
      exact he i j
    · rw [Finset.piecewise_eq_of_notMem _ _ _ ‹_›]
      rw [show v i j = A i j + -(e i j) by simp [e,row]]
      refine (Padic.nonarchimedean ..).trans (max_le (ha i j) ?_)
      rw [norm_neg]
      exact (he i j).trans (pow_le_one₀ sp (scale_le p))
  · rw [← pow_mul,mul_comm 2,mul_assoc]
    exact pow_le_pow_of_le_one sp (scale_le p) (Nat.mul_le_mul_left _ many)

theorem divisible [NeZero N] {D r : ℕ} (F : ι → ZS)
    (h : ∀ i, Approx σ N D k (F i))
    (hk : 2 * (Dim.rate N * (k+D*(2*r)+1)^3) ≤ Fintype.card ι)
    (s : ι → ℕ) :
    (p.val:ℤ) ^ (r*Fintype.card ι) ∣ (of fun i j => coeff (s j) (F i)).det := by
  choose w hw e using fun i => h i (2*r)
  let φ := Int.castRingHom ℚ_[p]
  rw [← Padic.norm_int_le_pow_iff_dvd,_root_.zpow_neg,zpow_natCast, ← inv_pow, ← Padic.norm_p]
  change ‖φ (det _)‖ ≤ _
  rw [φ.map_det]
  refine det_padic hk r w hw s _ (fun _ _ => Padic.norm_int_le_one _) ?_
  intro i j
  have t := (e i).mono (Nat.le_succ _) (s j)
  rw [map_sub,coeff_change] at t
  exact t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Det
