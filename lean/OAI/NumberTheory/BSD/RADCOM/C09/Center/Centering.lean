module

public import OAI.NumberTheory.BSD.RADCOM.C09.Center.BaseLaw

/-!
# Centering filters
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C09
open Filter
open scoped Quaternion Topology

variable {α β ι κ : Type} {a : ℕ}

@[fun_prop] lemma continuous_widths (a : ℕ) :
    Continuous (widths a : HMat ι → ι → ℝ) :=
  continuous_pi fun i => continuous_const.mul (HMat.continuous_diagonal i)

variable [Finite ι]

@[fun_prop] lemma continuous_wdiag (a : ℕ) :
    Continuous (wdiag a : (ι → ℝ) → HMat ι) :=
  HMat.continuous_diag.comp (continuous_pi fun i => (continuous_apply i).div_const _)

lemma wdiag_atOne (a : ℕ) (i : ι) (s : ℝ) :
    wdiag a (atOne i s) = (s / a) • (QMat.unitCol i).cov := by
  classical
  apply HMat.ext_apply
  intro j k
  simp [QMat.col_mul_row_apply, QMat.unitCol_apply, QMat.unitRow_apply, wdiag_apply]
  by_cases hj : j = i
  · subst j; by_cases hk : i = k <;>
      simp [hk, eq_comm (a := k), ← Quaternion.coe_mul_eq_smul]
  · simp [hj]

variable {l : Filter α} {r : ι → ℕ} {A : α → Edges ι Packet} {k : α → ι → ℝ} {D : HMat ι}

namespace Centering

lemma δ (h : Centering a l r A k D) (i j : ι) :
    Tendsto (fun n => (A n i j).δ) l (𝓝 0) :=
  ((Edges.tendsto_err_iff ..).mp h.err).1 i j

lemma comass (h : Centering a l r A k D) {i j : ι} (hij : r i ≤ r j) :
    Tendsto (fun n => (A n i j).comass) l (𝓝 0) :=
  ((Edges.tendsto_err_iff ..).mp h.err).2 i j hij

lemma q (h : Centering a l r A k D) {i j : ι} (hij : i ≠ j) :
    Tendsto (fun n => (A n i j).q) l (𝓝 (D j i)) := by
  simpa [Ne.symm hij] using HMat.tendsto_iff_apply.mp h.coeff j i

lemma diagonal (h : Centering a l r A k D) (i : ι) :
    Tendsto (fun n => ((k n i / a : ℝ) : ℍ)) l (𝓝 (D i i)) := by
  simpa only [Edges.coeff_diag] using HMat.tendsto_iff_apply.mp h.coeff i i

lemma tendsto_widths (h : Centering a l r A k D) (ha : 0 < a) :
    Tendsto k l (𝓝 (widths a D)) := by
  simpa only [Function.comp_def, Edges.widths_coeff _ ha] using
    ((continuous_widths a).tendsto D).comp h.coeff

lemma of_entries'
    (hk : ∀ i, Tendsto (fun n => ((k n i / a : ℝ) : ℍ)) l (𝓝 (D i i)))
    (hq : ∀ i j, i ≠ j → Tendsto (fun n => (A n i j).q) l (𝓝 (D j i)))
    (he : ∀ i j, Tendsto (fun n => (A n i j).δ) l (𝓝 0))
    (hm : ∀ i j, r i ≤ r j → Tendsto (fun n => (A n i j).comass) l (𝓝 0)) :
    Centering a l r A k D := by
  refine ⟨(Edges.tendsto_err_iff ..).mpr ⟨he, hm⟩, HMat.tendsto_iff_apply.mpr fun i j => ?_⟩
  by_cases hij : i = j
  · subst j; simpa only [Edges.coeff_diag] using hk i
  · simpa only [Edges.coeff_of_ne _ _ _ hij] using hq j i (Ne.symm hij)

lemma of_entries (ha : 0 < a) (hk : Tendsto k l (𝓝 (widths a D)))
    (hq : ∀ i j, i ≠ j → Tendsto (fun n => (A n i j).q) l (𝓝 (D j i)))
    (he : ∀ i j, Tendsto (fun n => (A n i j).δ) l (𝓝 0))
    (hm : ∀ i j, r i ≤ r j → Tendsto (fun n => (A n i j).comass) l (𝓝 0)) :
    Centering a l r A k D := by
  refine of_entries' (fun i => ?_) hq he hm
  rw [← coe_widths_div ha]
  exact (Quaternion.continuous_coe.tendsto _).comp
    ((tendsto_pi_nhds.mp hk i).div_const _)

lemma comp (h : Centering a l r A k D) {m : Filter β} {f : β → α} (hf : Tendsto f m l) :
    Centering a m r (fun n => A (f n)) (fun n => k (f n)) D :=
  ⟨h.err.comp hf, h.coeff.comp hf⟩

lemma finer (h : Centering a l r A k D) {s : ι → ℕ}
    (hs : ∀ i j, s i ≤ s j → r i ≤ r j) :
    Centering a l s A k D :=
  ⟨(Edges.tendsto_err_iff ..).mpr ⟨h.δ, fun i j hij => h.comass (hs i j hij)⟩, h.coeff⟩

lemma zero_edges {w : ι → ℝ} (hk : Tendsto k l (𝓝 w)) :
    Centering a l r 0 k (wdiag a w) := by
  constructor
  · simp [tendsto_const_nhds]
  · simpa only [Function.comp_def, Pi.zero_apply, Edges.coeff_zero] using
      ((continuous_wdiag a).tendsto w).comp hk

lemma add (h : Centering a l r A k D) {A' k' D'}
    (h' : Centering a l r A' k' D') :
    Centering a l r (fun n => A n + A' n) (fun n => k n + k' n) (D+D') := by
  constructor
  · simpa only [Edges.err_add, add_zero] using h.err.add h'.err
  · simpa only [Edges.coeff_add] using h.coeff.add h'.coeff

lemma shift (h : Centering a l r A k D) {e : α → ι → ℝ} {d}
    (he : Tendsto e l (𝓝 d)) :
    Centering a l r A (fun n => k n + e n) (D + wdiag a d) := by
  simpa using h.add (zero_edges he)

lemma shift_const (h : Centering a l r A k D) (d : ι → ℝ) :
    Centering a l r A (fun n => k n + d) (D + wdiag a d) :=
  h.shift tendsto_const_nhds

lemma submatrix [Finite κ] (h : Centering a l r A k D) (f : κ → ι) (hf : f.Injective) :
    Centering a l (r ∘ f) (fun n => (A n).submatrix f) (fun n => k n ∘ f) (D.select f) :=
  of_entries'
    (fun i => by simpa using h.diagonal (f i))
    (fun i j hij => by simpa using h.q (hf.ne hij))
    (fun i j => h.δ (f i) (f j))
    (fun _ _ hij => h.comass hij)

lemma erase (h : Centering a l r A k D) (i : ι) :
    Centering a l (verase r i) (fun n => (A n).erase i)
      (fun n => verase (k n) i) (D.select Subtype.val) :=
  h.submatrix _ Subtype.val_injective

section
variable [Finite κ] {s : κ → ℕ} {B : α → Edges κ Packet} {w : α → κ → ℝ} {E : HMat κ}

lemma block (h : Centering a l r A k D) (h' : Centering a l s B w E)
    (x : QMat ι κ) {p : α → ι → κ → Packet}
    (hq : ∀ i j, Tendsto (fun n => star (p n i j).q) l (𝓝 (x i j)))
    (he : ∀ i j, Tendsto (fun n => (p n i j).δ) l (𝓝 0))
    (hl : ∀ i j, r i ≤ s j → Tendsto (fun n => (p n i j).comass) l (𝓝 0))
    (hr : ∀ i j, s j ≤ r i → Tendsto (fun n => (p n i j).mass) l (𝓝 0)) :
    Centering a l (Sum.elim r s) (fun n => (A n).block (B n) (p n))
      (fun n => Sum.elim (k n) (w n)) (D.block x E) := by
  apply of_entries'
  · rintro (i|i)
    · exact h.diagonal i
    · exact h'.diagonal i
  · rintro (i|i) (j|j) hij
    · exact h.q (fun e => hij (congrArg _ e))
    · simpa using (hq i j).star
    · simpa using hq j i
    · exact h'.q (fun e => hij (congrArg _ e))
  · rintro (i|i) (j|j)
    · exact h.δ i j
    · exact he i j
    · simpa using he j i
    · exact h'.δ i j
  · rintro (i|i) (j|j) hij
    · exact h.comass (i := i) (j := j) hij
    · exact hl i j hij
    · simpa using hr j i hij
    · exact h'.comass (i := i) (j := j) hij

lemma block_zero (h : Centering a l r A k D) (h' : Centering a l s B w E) :
    Centering a l (Sum.elim r s) (fun n => (A n).block (B n) 0)
      (fun n => Sum.elim (k n) (w n)) (D.block 0 E) := by
  apply h.block h' 0 (p := fun _ => 0) <;> simp [tendsto_const_nhds]

end

lemma aug (h : Centering a l r A k D) (R : ℕ) (x : QCol ι) {T : α → ℝ} {t : ℝ}
    (hT : Tendsto T l (𝓝 t)) {p : α → ι → Packet}
    (hq : ∀ i, Tendsto (fun n => star (p n i).q) l (𝓝 (x i ())))
    (he : ∀ i, Tendsto (fun n => (p n i).δ) l (𝓝 0))
    (hl : ∀ i, r i ≤ R → Tendsto (fun n => (p n i).comass) l (𝓝 0))
    (hr : ∀ i, R ≤ r i → Tendsto (fun n => (p n i).mass) l (𝓝 0)) :
    Centering a l (vaug r R) (fun n => (A n).aug (p n))
      (fun n => vaug (k n) (T n)) (D.aug x (t/a)) := by
  have hw : Centering a l (fun _ : Unit => R) 0 (fun n _ => T n)
      (.scalar (t/a)) := by
    have heq : HMat.scalar (t/a) = wdiag a (fun _ => t) := by
      apply HMat.ext_apply; rintro ⟨⟩ ⟨⟩; simp
    rw [heq]
    exact zero_edges (tendsto_pi_nhds.mpr fun _ => hT)
  exact h.block hw x (p := fun n i _ => p n i)
    (fun i _ => hq i) (fun i _ => he i) (fun i _ => hl i) (fun i _ => hr i)

end Centering

lemma centering_iff (ha : 0 < a) :
    Centering a l r A k D ↔
      Tendsto k l (𝓝 (widths a D)) ∧
      (∀ i j, i ≠ j → Tendsto (fun n => (A n i j).q) l (𝓝 (D j i))) ∧
      (∀ i j, Tendsto (fun n => (A n i j).δ) l (𝓝 0)) ∧
      (∀ i j, r i ≤ r j → Tendsto (fun n => (A n i j).comass) l (𝓝 0)) :=
  ⟨fun h => ⟨h.tendsto_widths ha, fun _ _ => h.q, h.δ, fun _ _ => h.comass⟩,
    fun ⟨hk,hq,he,hm⟩ => .of_entries ha hk hq he hm⟩

lemma exists_higher_rank (r : ι → ℕ) : ∃ s, ∀ i, r i < s := by
  let := Fintype.ofFinite ι
  exact ⟨Finset.univ.sup r + 1, fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_univ i))⟩

lemma exists_finer_rank (r : ι → ℕ) :
    ∃ s : ι → ℕ, s.Injective ∧ ∀ i j, s i ≤ s j → r i ≤ r j := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let s (i : ι) := r i * n + (e i).val
  have lt {i j} (h : r i < r j) : s i < s j :=
    calc
      s i < r i * n + n := Nat.add_lt_add_left (e i).isLt _
      _ = (r i + 1) * n := (Nat.succ_mul _ _).symm
      _ ≤ r j * n := Nat.mul_le_mul_right _ h
      _ ≤ s j := Nat.le_add_right ..
  have le (i j) (h : s i ≤ s j) : r i ≤ r j :=
    le_of_not_gt fun h' => h.not_gt (lt h')
  refine ⟨s, fun i j h => ?_, le⟩
  have heq := (le _ _ h.le).antisymm (le _ _ h.ge)
  unfold s at h
  rw [heq] at h
  exact e.injective (Fin.ext (Nat.add_left_cancel h))

lemma exists_injective_rank (ι : Type) [Finite ι] : ∃ r : ι → ℕ, r.Injective :=
  let ⟨r, hr, _⟩ := exists_finer_rank (0 : ι → ℕ)
  ⟨r, hr⟩

lemma Centering.exists_injective (h : Centering a l r A k D) :
    ∃ s : ι → ℕ, s.Injective ∧ Centering a l s A k D :=
  let ⟨s, hs, hs'⟩ := exists_finer_rank r
  ⟨s, hs, h.finer hs'⟩

end OAI.NumberTheory.BSD.RADCOM.C09
