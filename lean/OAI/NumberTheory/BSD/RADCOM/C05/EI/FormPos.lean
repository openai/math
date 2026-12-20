module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Q
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymPos

/-!
# Positivity, norm, duality of block forms

* Positive-cone algebra; rank-one decomposition and induction.
* Norm/order bounds, compact intervals, PD softness and coercivity.
* Dot for duality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Energy

variable {B : Blocks} {v : Dims B}

namespace Form

theorem dot_nonneg {A C : Form v} (h : 0 ≤ A) (h' : 0 ≤ C) : 0 ≤ A.dot C :=
  Finset.sum_nonneg fun i _ => SymMat.dot_nonneg (nonneg_iff.mp h i) (nonneg_iff.mp h' i)

theorem monotone_dot {A : Form v} (h : 0 ≤ A) : Monotone (A.dot) :=
  fun _ _ h' => sub_nonneg.mp (by rw [← map_sub]; exact dot_nonneg h (sub_nonneg.mpr h'))

theorem dot_le_dot {A C X : Form v} (h : A ≤ C) (hx : 0 ≤ X) :
    A.dot X ≤ C.dot X := by
  rw [dot_comm, dot_comm C]
  exact monotone_dot hx h

theorem nonneg_iff_dot {A : Form v} : 0 ≤ A ↔ ∀ X : Form v, 0 ≤ X → 0 ≤ X.dot A := by
  refine ⟨fun h _ hx => dot_nonneg hx h, fun h => nonneg_iff_ev.mpr fun i x => ?_⟩
  rw [← sq_dot]
  exact h _ (sq_nonneg _ _)

theorem nonneg_iff_probe {A : Form v} :
    0 ≤ A ↔ ∀ p : Probe v, 0 ≤ p.sq.dot A := by
  refine ⟨fun h p => dot_nonneg p.sq_nonneg h, fun h => nonneg_iff_ev.mpr fun i x => ?_⟩
  rw [← sq_dot]
  exact h ⟨i, x⟩

theorem le_iff_probe {A C : Form v} :
    A ≤ C ↔ ∀ p : Probe v, p.sq.dot A ≤ p.sq.dot C := by
  rw [← sub_nonneg, nonneg_iff_probe]
  simp only [map_sub, sub_nonneg]

theorem ext_probe {A C : Form v} (h : ∀ p : Probe v, p.sq.dot A = p.sq.dot C) : A = C :=
  le_antisymm (le_iff_probe.mpr fun p => (h p).le) (le_iff_probe.mpr fun p => (h p).ge)

theorem sum_single (A : Form v) : ∑ i, single v i (A i) = A := by
  apply ext
  intro i
  rw [sum_apply, Finset.sum_eq_single i, single_same]
  · exact fun j _ h => single_of_ne h.symm _
  · simp

theorem exists_sum_sq {A : Form v} (h : 0 ≤ A) :
    ∃ x : (i : B) → v i → v i → ℝ, A = ∑ i, ∑ j, sq v i (x i j) := by
  choose x hx using fun i => SymMat.exists_sum_sq (nonneg_iff.mp h i)
  refine ⟨x, ?_⟩
  conv_lhs => rw [← sum_single A]
  exact Finset.sum_congr rfl fun i _ => by rw [hx i, map_sum]; simp only [sq_eq]

theorem exists_sum_probe {A : Form v} (h : 0 ≤ A) :
    ∃ p : (Σ i, v i) → Probe v, A = ∑ j, (p j).sq := by
  obtain ⟨x, hx⟩ := exists_sum_sq h
  refine ⟨fun j => ⟨j.1, x j.1 j.2⟩, ?_⟩
  rw [Fintype.sum_sigma]; exact hx

@[simp] theorem sq_zero (v : Dims B) (i : B) : sq v i 0 = 0 := by rw [sq, map_zero]

theorem exists_sq_probe_zero (v : Dims B) : ∃ p : Probe v, p.sq = 0 :=
  let i : B := Classical.ofNonempty
  ⟨⟨i,0⟩, sq_zero v i⟩

@[elab_as_elim]
theorem psd_induction {motive : ∀ A : Form v, 0 ≤ A → Prop}
    (A : Form v) (h : 0 ≤ A)
    (probe : ∀ p : Probe v, motive p.sq p.sq_nonneg)
    (add : ∀ (X Y : Form v) (hx : 0 ≤ X) (hy : 0 ≤ Y),
      motive X hx → motive Y hy → motive (X+Y) (add_nonneg hx hy)) :
    motive A h := by
  let P := fun X => ∃ h : 0 ≤ X, motive X h
  have pp (p : Probe v) : P p.sq := ⟨_, probe p⟩
  have hzero : P 0 := by
    obtain ⟨p, hp⟩ := exists_sq_probe_zero v
    exact hp ▸ pp p
  have hsum : P A := by
    obtain ⟨p, rfl⟩ := exists_sum_probe h
    apply Finset.sum_induction _ P _ hzero (fun j _ => pp (p j))
    rintro X Y ⟨hx, mx⟩ ⟨hy, my⟩
    exact ⟨_, add X Y hx hy mx my⟩
  exact hsum.choose_spec

theorem le_norm_one (A : Form v) : A ≤ ‖A‖ • (1 : Form v) :=
  le_iff.mpr fun i =>
    ((A i).le_norm_one).trans (smul_le_smul_of_nonneg_right (norm_apply_le _ _) zero_le_one)

theorem exists_sub (A : Form v) :
    ∃ X Y : Form v, 0 ≤ X ∧ 0 ≤ Y ∧ A = X - Y :=
  ⟨_, _, smul_nonneg (norm_nonneg _) zero_le_one, sub_nonneg.mpr (le_norm_one A), by abel⟩

theorem induction {motive : Form v → Prop}
    (A : Form v) (probe : ∀ p : Probe v, motive p.sq)
    (add : ∀ X Y, motive X → motive Y → motive (X+Y))
    (neg : ∀ X, motive X → motive (-X)) : motive A := by
  have pos (X : Form v) (hx : 0 ≤ X) : motive X := by
    induction X, hx using psd_induction with
    | probe p => exact probe p
    | add X Y _ _ mx my => exact add X Y mx my
  obtain ⟨X,Y,hx,hy,rfl⟩ := exists_sub A
  rw [sub_eq_add_neg]
  exact add _ _ (pos X hx) (neg _ (pos Y hy))

theorem dot_injective : Function.Injective (dot (v := v)) := by
  intro A C h
  exact ext_probe fun p => by rw [dot_comm, h, dot_comm]

theorem dot_surjective : Function.Surjective (dot (v := v)) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp dot_injective

def dotEquiv : Form v ≃ₗ[ℝ] (Form v →ₗ[ℝ] ℝ) :=
  LinearEquiv.ofBijective dot ⟨dot_injective, dot_surjective⟩

@[simp] theorem dotEquiv_apply (A : Form v) : dotEquiv A = A.dot := rfl
@[simp] theorem dot_dotEquiv_symm (f : Form v →ₗ[ℝ] ℝ) :
    (dotEquiv.symm f).dot = f := dotEquiv.apply_symm_apply f

theorem norm_le_iff {A : Form v} {r : ℝ} (hr : 0 ≤ r) :
    ‖A‖ ≤ r ↔ ∀ i, ‖A i‖ ≤ r := pi_norm_le_iff_of_nonneg hr

theorem norm_le_of_sandwich {A C : Form v} (l : -C ≤ A) (u : A ≤ C) :
    ‖A‖ ≤ ‖C‖ :=
  (norm_le_iff (norm_nonneg _)).mpr fun i =>
    (SymMat.norm_le_of_sandwich (le_iff.mp l i) (le_iff.mp u i)).trans (C.norm_apply_le i)

theorem norm_mono {A C : Form v} (h : 0 ≤ A) (h' : A ≤ C) : ‖A‖ ≤ ‖C‖ :=
  norm_le_of_sandwich ((neg_nonpos.mpr (h.trans h')).trans h) h'

instance : CompactIccSpace (Form v) where
  isCompact_Icc {A C} :=
    (isCompact_closedBall A ‖C-A‖).of_isClosed_subset isClosed_Icc
      fun _ h => Metric.mem_closedBall.mpr <| by
        rw [dist_eq_norm]
        exact norm_mono (sub_nonneg.mpr h.1) (sub_le_sub h.2 le_rfl)

@[simp] theorem norm_single (i : B) (X : SymMat (v i)) :
    ‖single v i X‖ = ‖X‖ := by
  apply le_antisymm
  · rw [norm_le_iff (norm_nonneg _)]
    intro j
    by_cases h : j = i
    · subst j; rw [single_same]
    · rw [single_of_ne h, norm_zero]
      exact norm_nonneg _
  · simpa only [single_same] using (single v i X).norm_apply_le i

theorem norm_sq (i : B) (x : v i → ℝ) :
    ‖sq v i x‖ = x ⬝ᵥ x := by rw [sq_eq, norm_single, SymMat.norm_sq]

theorem norm_sq_eq_dot (i : B) (x : v i → ℝ) :
    ‖sq v i x‖ = (sq v i x).dot 1 := by
  rw [norm_sq, sq_dot, ev_eq, one_apply, SymMat.ev_one]

theorem norm_le_dot_one {A : Form v} (h : 0 ≤ A) : ‖A‖ ≤ A.dot 1 := by
  induction A, h using psd_induction with
  | probe p => exact (norm_sq_eq_dot _ _).le
  | add X Y _ _ hx hy =>
    rw [map_add, LinearMap.add_apply]
    exact (norm_add_le _ _).trans (add_le_add hx hy)

theorem abs_dot_le_of_nonneg {X : Form v} (hx : 0 ≤ X) (A : Form v) :
    |X.dot A| ≤ ‖A‖ * X.dot 1 := by
  have h₁ := monotone_dot hx (le_norm_one A)
  have h₂ := monotone_dot hx (le_norm_one (-A))
  rw [map_smul, smul_eq_mul] at h₁
  rw [map_neg, map_smul, norm_neg, smul_eq_mul] at h₂
  exact abs_le'.mpr ⟨h₁, h₂⟩

theorem abs_dot_le (X A : Form v) :
    |X.dot A| ≤ Fintype.card B.idx * (‖X‖ * ‖A‖) := by
  rw [dot_eq]
  calc
    _ ≤ ∑ i, |(X i).dot (A i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : B, ‖X‖ * ‖A‖ := Finset.sum_le_sum fun i _ =>
      (SymMat.abs_dot_le _ _).trans <| mul_le_mul (norm_apply_le _ _) (norm_apply_le _ _)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp

variable {A C : Form v}

theorem PD.smul (h : A.PD) {c : ℝ} (hc : 0 < c) : (c • A).PD :=
  fun i => (h i).smul hc

theorem PD.add (h : A.PD) (h' : 0 ≤ C) : (A+C).PD :=
  h.mono (le_add_of_nonneg_right h')

theorem PD.add' (h : A.PD) (h' : 0 ≤ C) : (C+A).PD :=
  h.mono (le_add_of_nonneg_left h')

/-- Positive margin from the boundary. -/
theorem PD.boundary (h : A.PD) : ∃ ε : ℝ, 0 < ε ∧ ε • (1 : Form v) ≤ A := by
  choose ε he hb using fun i => (h i).boundary
  exact ⟨Finset.univ.inf' Finset.univ_nonempty ε,
    (Finset.lt_inf'_iff _).mpr (fun i _ => he i),
    le_iff.mpr fun i =>
      (smul_le_smul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i))
        zero_le_one).trans (hb i)⟩

theorem pd_iff : A.PD ↔ ∃ ε : ℝ, 0 < ε ∧ ε • (1 : Form v) ≤ A :=
  ⟨PD.boundary, fun ⟨_,he,h⟩ => (pd_one.smul he).mono h⟩

theorem PD.exists_smul_sub (h : A.PD) :
    ∃ ε : ℝ, 0 < ε ∧ (A - ε • (1 : Form v)).PD := by
  obtain ⟨ε,he,h⟩ := h.boundary
  refine ⟨ε/2, half_pos he, (pd_one.smul (half_pos he)).mono ?_⟩
  rwa [le_sub_iff_add_le, ← add_smul, add_halves]

theorem isOpen_pd : IsOpen {X : Form v | X.PD} := by
  apply Metric.isOpen_iff.mpr
  intro A h
  obtain ⟨ε,he,h⟩ := PD.exists_smul_sub h
  refine ⟨ε,he, fun X hx => h.mono (sub_le_comm.mp ?_)⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hx
  exact (le_norm_one _).trans (smul_le_smul_of_nonneg_right hx.le zero_le_one)

theorem PD.coercive (h : A.PD) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : Form v, 0 ≤ X → ‖X‖ ≤ K * A.dot X := by
  obtain ⟨ε,he,h⟩ := h.boundary
  refine ⟨ε⁻¹, by positivity, fun X hx => (norm_le_dot_one hx).trans ?_⟩
  rw [dot_comm A, le_inv_mul_iff₀ he, ← smul_eq_mul, ← map_smul]
  exact monotone_dot hx h

theorem PD.dot_pos (h : A.PD) (hc : 0 < C) : 0 < A.dot C := by
  obtain ⟨K,hk,h⟩ := h.coercive
  exact pos_of_mul_pos_right ((norm_pos_iff.mpr hc.ne').trans_le (h C hc.le)) hk.le

theorem PD.eq_of_le_of_dot (h : A.PD) {X Y : Form v} (hl : X ≤ Y)
    (hr : A.dot Y ≤ A.dot X) : X = Y := by
  by_contra hne
  have hp := h.dot_pos (sub_pos.mpr (lt_of_le_of_ne hl hne))
  rw [map_sub, sub_pos] at hp
  exact hp.not_ge hr

theorem PD.exists_le_smul (h : A.PD) (X : Form v) :
    ∃ c : ℝ, 0 < c ∧ X ≤ c • A := by
  obtain ⟨ε,he,h⟩ := h.boundary
  refine ⟨(‖X‖+1)/ε, by positivity, (le_norm_one X).trans ?_⟩
  refine le_trans ?_ (smul_le_smul_of_nonneg_left h (by positivity))
  rw [smul_smul, div_mul_cancel₀ _ he.ne']
  exact smul_le_smul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) zero_le_one

/-- Below an order bound, truncating by one PD evaluation gives a compact cap. -/
theorem PD.compact_cap (h : A.PD) (X : Form v) (r : ℝ) :
    IsCompact {M : Form v | M ≤ X ∧ r ≤ A.dot M} := by
  obtain ⟨K,hk,h⟩ := h.coercive
  apply (isCompact_closedBall X (K * (A.dot X - r))).of_isClosed_subset
  · exact isClosed_Iic.inter
      (isClosed_le continuous_const A.dot.continuous_of_finiteDimensional)
  · rintro M ⟨h₁,h₂⟩
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    refine (h _ (sub_nonneg.mpr h₁)).trans ?_
    rw [map_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl h₂) hk.le

section Continuity

variable {S : Type*} [TopologicalSpace S]

@[fun_prop]
theorem continuous_dot {a b : S → Form v} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun s => (a s).dot (b s) :=
  ((cont₂ Form.dot).continuous.comp ha).clm_apply hb

@[fun_prop]
theorem continuous_xy {i : B} {x y : S → v i → ℝ}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous fun s => Form.xy v i (x s) (y s) :=
  ((cont₂ (Form.xy v i)).continuous.comp hx).clm_apply hy

@[fun_prop]
theorem continuous_sq (v : Dims B) (i : B) : Continuous (Form.sq v i) :=
  continuous_xy continuous_id continuous_id

@[fun_prop]
theorem continuous_ev {a : S → Form v} {i : B} {x y : S → v i → ℝ}
    (ha : Continuous a) (hx : Continuous x) (hy : Continuous y) :
    Continuous fun s => (a s).ev i (x s) (y s) := by
  simp only [← Form.dot_xy]
  exact continuous_dot ha (continuous_xy hx hy)

@[fun_prop]
theorem continuous_block {a : S → Form v} (ha : Continuous a) (i : B) :
    Continuous fun s => a s i :=
  (Form.proj v i).continuous_of_finiteDimensional.comp ha

end Continuity

open Filter Topology
variable {S : Type*} {l : Filter S} {a b : S → Form v}

theorem tendsto_dot (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 C)) :
    Tendsto (fun s => (a s).dot (b s)) l (𝓝 (A.dot C)) := by
  let g : Form v × Form v → ℝ := fun x => x.1.dot x.2
  have hg : Continuous g := continuous_dot continuous_fst continuous_snd
  have h : Tendsto (fun s => (a s,b s)) l (𝓝 (A,C)) := ha.prodMk_nhds hb
  have t := (hg.tendsto (A,C)).comp h
  exact t

theorem tendsto_nhds_iff_probe :
    Tendsto a l (𝓝 A) ↔
      ∀ p : Probe v, Tendsto (fun s => p.sq.dot (a s)) l (𝓝 (p.sq.dot A)) := by
  let g : Form v →ₗ[ℝ] Probe v → ℝ := LinearMap.pi fun p => p.sq.dot
  have hi : Function.Injective g := fun _ _ h => ext_probe (congrFun h)
  exact (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr hi)).isEmbedding.tendsto_nhds_iff.trans tendsto_pi_nhds

end Form

namespace Euler

theorem ext_probe {e f : Euler v}
    (h : ∀ p q : Probe v, e p.sq q.sq = f p.sq q.sq) : e = f := by
  apply ContinuousLinearMap.ext; intro X
  induction X using Form.induction with
  | add _ _ ha hb => rw [map_add, map_add, ha, hb]
  | neg _ ha => rw [map_neg, map_neg, ha]
  | probe p =>
    apply ContinuousLinearMap.ext; intro Y
    induction Y using Form.induction with
    | add _ _ ha hb => rw [map_add, map_add, ha, hb]
    | neg _ ha => rw [map_neg, map_neg, ha]
    | probe q => exact h p q

open Filter Topology

theorem tendsto_nhds_iff_probe {S : Type*} {l : Filter S} {f : S → Euler v} {e : Euler v} :
    Tendsto f l (𝓝 e) ↔
      ∀ p q : Probe v, Tendsto (fun s => f s p.sq q.sq) l (𝓝 (e p.sq q.sq)) := by
  let g : Euler v →ₗ[ℝ] Probe v → Probe v → ℝ := {
    toFun := fun e p q => e p.sq q.sq
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hi : Function.Injective g := fun _ _ h => ext_probe (fun p => congrFun (congrFun h p))
  exact (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr hi)).isEmbedding.tendsto_nhds_iff.trans <|
      tendsto_pi_nhds.trans <| forall_congr' fun _ => tendsto_pi_nhds

theorem isSymm_iff_probe {e : Euler v} :
    e.IsSymm ↔ ∀ p q : Probe v, e p.sq q.sq = e q.sq p.sq := by
  refine ⟨fun h _ _ => h _ _, fun h X Y => ?_⟩
  have he : e = e.flip := ext_probe h
  conv_lhs => rw [he]
  rfl

end Euler
end OAI.NumberTheory.BSD.RADCOM.Energy
