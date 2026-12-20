module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.HullDefs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Domain

/-! Domains above a sufficiently large diagonal width. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open HMat Filter Topology

variable {s : Finset ℕ} {p q : HMat ℕ → Prop} {A B : HMat ℕ}

lemma dpSet_subset : dpSet s p ⊆ dpHull s p :=
  fun _ h => h.1.mem_dpHull h.2

lemma dpHull_subset : dpHull s p ⊆ pdDom s :=
  (pd_domain s).hull_subset fun _ h => h.1.toPD

lemma pd_of_mem_dpHull (ha : A ∈ dpHull s p) : A.PD s :=
  dpHull_subset ha

lemma dpHull_mono (h : ∀ ⦃A : HMat ℕ⦄, A.DP s → p A → q A) :
    dpHull s p ⊆ dpHull s q :=
  hull_mono _ fun _ ha => ⟨ha.1, h ha.1 ha.2⟩

lemma dpHull_true (s : Finset ℕ) : dpHull s (fun _ => True) = pdDom s := by
  rw [dpHull, ← hull_dpDom]
  congr 1
  ext
  rw [mem_dpSet, mem_dpDom, and_true]

namespace PDOpen

lemma holds (hp : PDOpen s p) (ha : A ∈ dpHull s p) : p A := by
  obtain ⟨B, hb, hle⟩ := ha.2
  exact hp.upper hb.1.toPD hb.2 (pd_of_mem_dpHull ha) hle

lemma mem_dpHull_iff (hp : PDOpen s p) (ha : A.DP s) :
    A ∈ dpHull s p ↔ p A :=
  ⟨hp.holds, fun h => ha.mem_dpHull h⟩

lemma exists_lt (hp : PDOpen s p) (ha : A.PD s) (h : p A) :
    ∃ r : ℚ, 0 < r ∧ r < 1 ∧ p (r • A) := by
  have lim : Tendsto (fun r : ℚ => (r : ℝ)) (𝓝[<] 1) (𝓝 1) := by
    have hc : Continuous (fun r : ℚ => (r : ℝ)) := by fun_prop
    simpa [ContinuousWithinAt] using
      (hc.continuousAt.continuousWithinAt (s := Set.Iio 1) (x := 1))
  have ex : ∀ᶠ r : ℚ in 𝓝[<] 1, 0 < r ∧ r < 1 ∧ p (r • A) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one' ℚ)),
      self_mem_nhdsWithin, lim.eventually (hp.scale ha h)] with r h₁ h₂ hr
    exact ⟨h₁, h₂, (Rat.cast_smul_eq_qsmul ℝ r A) ▸ hr⟩
  exact ex.exists

lemma lower (hp : PDOpen s p) (ha : A.PD s) (h : p A) :
    ∃ r : ℚ, 0 < r ∧ (A - r • diagId s).PD s ∧ p (A - r • diagId s) := by
  obtain ⟨t, ht, ht', htA⟩ := hp.exists_lt ha h
  obtain ⟨r, hr, hr'⟩ := (ha.rat_smul (sub_pos.mpr ht')).exists_rat_pos_lower
  have hle : t • A ≤ A - r • diagId s := by
    rw [le_sub_comm]
    rwa [sub_smul, one_smul] at hr'
  have hx := ha.rat_smul ht
  have hy := hx.of_le (ha.width.sub ((Width.diagId s).rat_smul r)) hle
  exact ⟨r, hr, hy, hp.upper hx htA hy hle⟩

lemma grid (hp : PDOpen s p) : Grid s (dpSet s p) where
  width h := h.1.width
  lower h := by
    obtain ⟨r, hr, ha, h'⟩ := hp.lower h.1.toPD h.2
    exact ⟨r, hr,
      ⟨ha, h.1.diag.sub ((Diagonal.diagId _).rat_smul _)⟩, h'⟩
  step h hi _ hr := by
    have ha := h.1.step hi hr
    exact ⟨ha, hp.upper h.1.toPD h.2 ha.toPD
      (le_add_of_nonneg_right (smul_nonneg hr (diagId_nonneg _)))⟩

lemma domain (hp : PDOpen s p) : Domain s (dpHull s p) :=
  hp.grid.hull

lemma const (P : Prop) : PDOpen s (fun _ => P) where
  upper _ h _ _ := h
  scale _ h := Eventually.of_forall fun _ => h

lemma and (hp : PDOpen s p) (hq : PDOpen s q) : PDOpen s (fun A => p A ∧ q A) where
  upper ha h hb hl := ⟨hp.upper ha h.1 hb hl, hq.upper ha h.2 hb hl⟩
  scale ha h := (hp.scale ha h.1).and (hq.scale ha h.2)

lemma forall_mem {ι : Type*} {I : Set ι} {P : ι → HMat ℕ → Prop}
    (hI : I.Finite) (hp : ∀ i ∈ I, PDOpen s (P i)) :
    PDOpen s (fun A => ∀ i ∈ I, P i A) where
  upper ha h hb hl i hi := (hp i hi).upper ha (h i hi) hb hl
  scale ha h := hI.eventually_all.mpr fun i hi => (hp i hi).scale ha (h i hi)

lemma forall_finset {ι : Type*} {I : Finset ι} {P : ι → HMat ℕ → Prop}
    (hp : ∀ i ∈ I, PDOpen s (P i)) :
    PDOpen s (fun A => ∀ i ∈ I, P i A) :=
  forall_mem I.finite_toSet hp

lemma lt_diag (i : ℕ) (a : ℝ) : PDOpen s (fun A => a < A.diagonal i) where
  upper _ h _ hl := h.trans_le (diagonal_mono hl i)
  scale {A} _ h := by
    have hc : Continuous (fun t : ℝ => (t • A).diagonal i) := by
      simp_rw [diagonal_smul]
      fun_prop
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    simpa

end PDOpen

end OAI.NumberTheory.BSD.RADCOM.Pen
