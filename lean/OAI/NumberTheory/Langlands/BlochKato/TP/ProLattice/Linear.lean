module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLatticeCloud

/-! # Passing Lipschitz estimates to tangents -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ProLattice

variable {E : Point}
variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]

variable (A : ProLattice E X) (B : ProLattice E Y) (T : TanShift E)

variable {A B} {f : X →ₗ[E.R] Y}

lemma Bound.raw {K c : ℝ} (h : A.Bound B f K c) (hK : 0 < K) {r : ℝ} (hr : 0 < r) :
    T.target.h (A.raw T r) (T.extend f ⁻¹' B.raw T (K*r)) ≤ .ofReal c := by
  have eq : T.set (fun i => f ⁻¹' B.ball (K*r * scale i)) =
      T.extend f ⁻¹' B.raw T (K*r) :=
    T.set_preimage (Eventually.of_forall fun _ => E.equivar_linearMap f) _
  rw [← eq]
  apply T.le_cost (A.raw_stable₀ hr) ((B.raw_stable₀ (mul_pos hK hr)).mono
    (fun _ h => h.preimage (E.equivar_linearMap f)))
  filter_upwards [eventually_scale hr 1] with i hi
  rw [mul_assoc]
  exact h _ hi

lemma Lip.tiny_le (h : A.Lip B f) :
    A.tiny T ≤ (B.tiny T).comap (T.extend f) := by
  intro x hx
  refine (B.tiny_raw_iff T).mpr ?_
  intro r hr
  have target := (A.full T).stone.preimage (B.full T).stone
    (T.target.equivar_linearMap (T.extend f)) (B.raw_compact T hr)
  refine (A.full T).stone.reflect target ?_ (show x ∈ (A.tiny T : Set _) from hx)
  apply eq_zero_of_small
  intro ε hε
  obtain ⟨K,hK,b⟩ := h ε hε
  have br := b.raw T (by positivity) (r := r/K) (by positivity)
  rw [mul_div_cancel₀ _ (by positivity)] at br
  refine (T.target.h_mono ?_ Subset.rfl).trans br
  exact fun _ hy => (A.tiny_raw_iff T).mp hy _ (by positivity)

lemma Lip.map_proj (h : A.Lip B f) (x) :
    A.map B T f (A.proj T x) = B.proj T (T.extend f x) :=
  A.map_proj_of_le B T f (h.tiny_le T) x

lemma Lip.map_lat (h : A.Lip B f) (x) :
    A.map B T f (A.lat T x) = B.lat T (T.extend f x) := by
  simp only [lat,LinearMap.comp_apply,h.map_proj]
  congr 1
  rw [T.extend_eq_iff]
  filter_upwards [rep_weight T x,T.rep_extend f x,rep_weight T (T.extend f x)]
    with ω a b c
  rw [a,c,b,map_nsmul]

lemma Bound.disk {K c : ℝ} (h : A.Bound B f K c) (hK : 0 < K) (l : A.Lip B f)
    {L : ℝ} (big : (B.C:ℝ)^2 * K * (A.C:ℝ)^4 ≤ L) {r : ℝ} (hr : 0 ≤ r) :
    T.target.h (A.disk T r) (A.map B T f ⁻¹' B.disk T (L*r)) ≤ .ofReal c := by
  rcases eq_or_lt_of_le hr with eq|hr
  · subst r
    refine le_trans ((A.disk_compact T 0).stable.h_subset ?_).le zero_le
    rw [mul_zero,disk_eq_zero,disk_eq_zero]
    simp
  have hp := A.C_one
  have hr' : 0 < (A.C:ℝ)^4*r := by positivity
  have e := T.target.equivar_linearMap (A.proj T)
  rw [ProLattice.disk, ← e.h_preimage]
  refine (T.target.h_mono (A.tight_raw T hr) ?_).trans (h.raw T hK hr')
  intro x hx
  rw [mem_preimage,mem_preimage,l.map_proj]
  refine B.disk_mono T (mul_le_mul_of_nonneg_right big hr.le) ?_
  rw [B.proj_mem_disk,mul_assoc,mul_assoc]
  exact B.raw_tight T (by positivity) hx

lemma lip_of_bound_zero {K : ℝ} (hK : 1 ≤ K) (h : A.Bound B f K 0) : A.Lip B f :=
  fun _ hc => ⟨_,hK,fun r hr => (h r hr).trans (ENNReal.ofReal_le_ofReal hc.le)⟩

lemma lip_of_modulus {W : ℝ}
    (h : ∀ H : ℝ, 2 ≤ H → ∃ K : ℝ, 1 ≤ K ∧ A.Bound B f K (W/H)) :
    A.Lip B f := by
  intro c hc
  obtain ⟨K,hK,b⟩ := h (max 2 (W/c)) (le_max_left ..)
  refine ⟨_,hK,fun r hr => (b r hr).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [div_le_iff₀ (by positivity),mul_comm, ← div_le_iff₀ hc]
  exact le_max_right ..

lemma Bound.cloud {K c : ℝ} (h : A.Bound B f K c) (hK : 0 < K) (l : A.Lip B f)
    {L : ℝ} (big : (B.C:ℝ)^2 * K * (A.C:ℝ)^4 ≤ L) (r : ℝ) (hr : 0 ≤ r) :
    T.target.h ((A.cloud T).ball r.toNNReal)
      (A.map B T f ⁻¹' (B.cloud T).ball (L*r).toNNReal) ≤ .ofReal c := by
  have hl : 0 ≤ L := le_trans (by positivity) big
  rw [cloud_ball _ T hr,cloud_ball _ T (mul_nonneg hl hr)]
  exact h.disk T hK l big hr

end ProLattice
end OAI.NumberTheory.Langlands.BlochKato.TP
