module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.CategoryTheory.Filtered.Basic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P3.Germ

/-- A closed disk; point disks are allowed. -/
@[ext]
structure Disk where
  c : ℂ
  r : ℝ
  nonneg : 0 ≤ r

namespace Disk

instance : PartialOrder Disk where
  le B D := dist B.c D.c + B.r ≤ D.r
  le_refl B := by simp
  le_trans B D E h g := by linarith [dist_triangle B.c D.c E.c]
  le_antisymm B D h g := by
    rw [dist_comm] at g
    have hn : 0 ≤ dist B.c D.c := dist_nonneg
    exact Disk.ext (dist_eq_zero.mp (by linarith)) (by linarith)

variable {B D E : Disk}

lemma le_iff : B ≤ D ↔ dist B.c D.c + B.r ≤ D.r := Iff.rfl

def set (B : Disk) : Set ℂ := Metric.closedBall B.c B.r

lemma mem {x : ℂ} : x ∈ B.set ↔ dist x B.c ≤ B.r := Metric.mem_closedBall

lemma center_mem (B : Disk) : B.c ∈ B.set := mem.mpr (by simpa using B.nonneg)
lemma compact (B : Disk) : IsCompact B.set := isCompact_closedBall ..

private lemma furthest (B : Disk) (z : ℂ) :
    ∃ x ∈ B.set, dist x z = dist B.c z + B.r := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ B.c - z = dist B.c z • u := by
    rw [dist_eq_norm]
    by_cases h : B.c - z = 0
    · exact ⟨1, by simp [h]⟩
    · exact ⟨‖B.c-z‖⁻¹ • (B.c-z), by simp [h]⟩
  refine ⟨B.c + B.r • u, mem.mpr ?_, ?_⟩
  · rw [dist_eq_norm]
    simp [hu, abs_of_nonneg B.nonneg]
  · rw [dist_eq_norm, add_sub_right_comm, he, ← add_smul, norm_smul,
      hu, mul_one, Real.norm_of_nonneg (add_nonneg dist_nonneg B.nonneg)]

lemma le_iff_subset : B ≤ D ↔ B.set ⊆ D.set := by
  rw [le_iff]
  constructor
  · intro h x hx
    rw [mem] at hx ⊢
    linarith [dist_triangle x B.c D.c]
  · intro h
    obtain ⟨x,hx,e⟩ := furthest B D.c
    rw [← e]
    exact mem.mp (h hx)

lemma subset_ball_iff (z : ℂ) (a : ℝ) :
    B.set ⊆ Metric.ball z a ↔ dist B.c z + B.r < a := by
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := furthest B z
    rw [← e]
    exact Metric.mem_ball.mp (h hx)
  · intro h x hx
    rw [mem] at hx
    rw [Metric.mem_ball]
    linarith [dist_triangle x B.c z]

/-- Lies in the corresponding open ball. -/
def Inside (B D : Disk) : Prop := dist B.c D.c + B.r < D.r

lemma Inside.le (h : B.Inside D) : B ≤ D := le_iff.mpr (le_of_lt h)

lemma Inside.trans_le (h : B.Inside D) (g : D ≤ E) : B.Inside E := by
  rw [le_iff] at g
  unfold Inside at *
  linarith [dist_triangle B.c D.c E.c]

lemma Inside.mono_left (g : D.Inside E) (h : B ≤ D) : B.Inside E := by
  rw [le_iff] at h
  unfold Inside at *
  linarith [dist_triangle B.c D.c E.c]

lemma Inside.pos (h : B.Inside D) : 0 < D.r := lt_of_le_of_lt
  (add_nonneg dist_nonneg B.nonneg) h

@[simps] def point (c : ℂ) : Disk where
  c := c
  r := 0
  nonneg := le_rfl

@[simp] lemma point_le (c : ℂ) : point c ≤ B ↔ c ∈ B.set := by simp [le_iff, mem]

end Disk

/-- A chart (positive-radius disk and a positive integer precision multiplier). -/
structure Idx where
  disk : Disk
  pos : 0 < disk.r
  k : ℕ
  k_pos : 0 < k

namespace Idx

/-- An enlarged chart for `B`. The quantitative slack should ensure that
on restriction a representative need only be known modulo terms of order
`k N + 1`, for accuracy `exp(-N)`. -/
def Over (P : Idx) (B : Disk) : Prop :=
  dist B.c P.disk.c + B.r < P.disk.r * Real.exp (-(1 / P.k))

variable {B D : Disk} {P Q R : Idx}

lemma Over.mono (h : P.Over D) (g : B ≤ D) : P.Over B := by
  rw [Disk.le_iff] at g
  unfold Over at *
  linarith [dist_triangle B.c D.c P.disk.c]

lemma Over.inside (h : P.Over B) : B.Inside P.disk := by
  refine lt_of_lt_of_le h (mul_le_of_le_one_right P.disk.nonneg ?_)
  rw [Real.exp_le_one_iff, neg_nonpos]
  positivity

lemma not_over (P : Idx) : ¬ P.Over P.disk := by
  intro h
  simpa [Disk.Inside] using h.inside

/-- Strict transition. -/
def Steps (P Q : Idx) : Prop := P.Over Q.disk ∧ P.k ≤ Q.k

lemma Steps.trans (h : P.Steps Q) (g : Q.Steps R) : P.Steps R :=
  ⟨h.1.mono g.1.inside.le, h.2.trans g.2⟩

instance : PartialOrder Idx where
  le P Q := P = Q ∨ P.Steps Q
  le_refl _ := .inl rfl
  le_trans _ _ _ := by
    rintro (rfl|h) g
    · exact g
    rcases g with rfl|g
    · exact .inr h
    exact .inr (h.trans g)
  le_antisymm _ _ := by
    rintro (rfl|h) g
    · rfl
    rcases g with rfl|g
    · rfl
    exact (not_over _ (h.trans g).1).elim

lemma le_iff : P ≤ Q ↔ P = Q ∨ P.Steps Q := Iff.rfl

lemma Steps.le (h : P.Steps Q) : P ≤ Q := le_iff.mpr (.inr h)

lemma disk_le (h : P ≤ Q) : Q.disk ≤ P.disk := by
  rcases le_iff.mp h with rfl|h
  · exact le_rfl
  exact h.1.inside.le

lemma k_le (h : P ≤ Q) : P.k ≤ Q.k := by
  rcases le_iff.mp h with rfl|h
  · exact le_rfl
  exact h.2

open Filter Topology

lemma exists_disk (h : B.Inside D) (k : ℕ) :
    ∃ P : Idx, P.Over B ∧ P.disk = D ∧ k ≤ P.k := by
  have ht : Tendsto (fun n : ℕ => D.r * Real.exp (-(1 / (n : ℝ)))) atTop (𝓝 D.r) := by
    simpa using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.rexp.const_mul D.r)
  obtain ⟨n,hk,hp,hn⟩ := ((eventually_ge_atTop k).and
    ((eventually_gt_atTop 0).and (ht.eventually (lt_mem_nhds h)))).exists
  exact ⟨⟨D, h.pos, n, hp⟩, hn, rfl, hk⟩

lemma exists_concentric (h : P.Over B) :
    ∃ Q : Idx, Q.Over B ∧ P.Steps Q ∧ Q.disk.c = P.disk.c := by
  obtain ⟨a,ha,ha'⟩ := exists_between h
  let D : Disk := ⟨P.disk.c, a, (add_nonneg dist_nonneg B.nonneg).trans ha.le⟩
  obtain ⟨Q,hQ,e,k⟩ := exists_disk (show B.Inside D from ha) P.k
  have h' : P.Over Q.disk := by simpa [e, Over, D] using ha'
  exact ⟨Q,hQ,⟨h',k⟩,by rw [e]⟩

lemma exists_near (B : Disk) {a : ℝ} (ha : B.r < a) (k : ℕ) :
    ∃ P : Idx, P.Over B ∧ P.disk.c = B.c ∧ P.disk.r = a ∧ k ≤ P.k := by
  let D : Disk := ⟨B.c,a,B.nonneg.trans ha.le⟩
  obtain ⟨P,h,e,hk⟩ := exists_disk (show B.Inside D by simpa [Disk.Inside, D]) k
  exact ⟨P,h,by rw [e],by rw [e],hk⟩

/-- Precision-dependent jet length. -/
abbrev n (P : Idx) (N : ℕ) : ℕ := P.k * N + 1

lemma n_le (h : P ≤ Q) (N : ℕ) : P.n N ≤ Q.n N :=
  Nat.succ_le_succ (Nat.mul_le_mul_right _ (k_le h))

end Idx

/-- Charts computing germs on `B`. -/
abbrev Charts (B : Disk) := {P : Idx // P.Over B}

namespace Charts

open Filter Topology

/-- Cofinal sequence of concentric enlarged charts (monotonicity not needed). -/
lemma exists_cofinal (B : Disk) :
    ∃ S : ℕ → Charts B,
      (∀ n, (S n).val.disk.c = B.c) ∧
      Tendsto (fun n => (S n).val.disk.r) atTop (𝓝 B.r) ∧
      (∀ P : Idx, P.Over B → ∀ᶠ n in atTop, P.Steps (S n).val) := by
  choose s hs hc hr hk using fun n : ℕ => Idx.exists_near B
    (lt_add_of_pos_right _ (show (0 : ℝ) < 1 / (n+1) by positivity)) n
  have ht : Tendsto (fun n => (s n).disk.r) atTop (𝓝 B.r) := by
    simp only [hr]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add B.r
  refine ⟨fun n => ⟨s n,hs n⟩, hc, ht, fun P hP => ?_⟩
  filter_upwards [(ht.const_add (dist B.c P.disk.c)).eventually (gt_mem_nhds hP),
    eventually_ge_atTop P.k] with n hn h
  exact ⟨by simpa [Idx.Over, hc] using hn,h.trans (hk n)⟩

instance (B : Disk) : Nonempty (Charts B) :=
  (exists_cofinal B).elim fun S _ => ⟨S 0⟩

instance (B : Disk) : IsDirectedOrder (Charts B) := by
  obtain ⟨S,-,-,h⟩ := exists_cofinal B
  constructor
  intro P Q
  obtain ⟨n,hp,hq⟩ := ((h _ P.property).and (h _ Q.property)).exists
  exact ⟨S n,hp.le,hq.le⟩

end Charts

lemma Idx.Over.some {ι : Type*} [Nonempty ι] {B : Disk} {D : ι → Disk} {P : Idx}
    (h : P.Over B) (hd : Directed (· ≥ ·) D) (he : (⋂ i, (D i).set) ⊆ B.set) :
    ∃ i, P.Over (D i) := by
  let U := Metric.ball P.disk.c (P.disk.r * Real.exp (-(1 / P.k)))
  have hu : B.set ⊆ U := (Disk.subset_ball_iff ..).mpr h
  by_contra! hn
  have ne i : ((D i).set \ U).Nonempty := Set.sdiff_nonempty.mpr
    (fun hi => hn i ((Disk.subset_ball_iff ..).mp hi))
  have hc i : IsCompact ((D i).set \ U) := (D i).compact.diff Metric.isOpen_ball
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    _ (by
      intro i j
      obtain ⟨k,hi,hj⟩ := hd i j
      exact ⟨k, fun _ h => ⟨Disk.le_iff_subset.mp hi h.1,h.2⟩,
        fun _ h => ⟨Disk.le_iff_subset.mp hj h.1,h.2⟩⟩)
    ne hc (fun i => (hc i).isClosed)
  rw [Set.mem_iInter] at hx
  exact (hx (Classical.arbitrary _)).2 (hu (he (Set.mem_iInter.mpr fun i => (hx i).1)))

end BSD.P3.Germ

end
end OAI.NumberTheory.BirchSwinnertonDyer
