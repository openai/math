module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Bound
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Density
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Ops

/-!
# Growth bounds

Algebra and degree bounds at regular lattice points with quantitative
growth hypothesis `EBound`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L : Type*} [RankLat L] {c k : ℝ}

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
  [One V] {d e : Deg L V} {x : F L} {U : L}

namespace EBound
variable (h : d.EBound c)
include h

lemma growth : d.Growth := ⟨c,h.bound⟩

lemma fd_le [CompleteSpace V] [OrderClosedTopology V] (hx : d.Adm x) :
    d.fd x ≤ (c * size x) • (1 : V) := by
  obtain ⟨y,hy,hyx,hyf⟩ := h.approx hx
  exact le_of_tendsto_of_tendsto' hyf
    ((hyx.size.const_mul c).smul tendsto_const_nhds) (fun n => h.bound _ (hy _))

section
variable [CompleteSpace V]

lemma deg_le (hr : d.Reg U) :
    d.deg U ≤ (c * √(len U)) • (1 : V) := by
  rw [← h.fd_indic, ← size_indic]
  exact h.bound _ (h.finReg_indic hr)

lemma sub_deg_top_le (hr : d.Reg U) :
    d.deg U - d.deg ⊤ ≤ (c * √(dist U ⊤)) • (1 : V) := by
  have hf := h.bound _ ((h.finReg_indic hr).shift (-1))
  rw [h.fd_shift (h.adm_indic hr), h.fd_indic, neg_one_smul, ← sub_eq_add_neg,
    size, dist_shift_left, neg_neg] at hf
  rw [← dist_sq_indic, Real.sqrt_sq dist_nonneg, indic_top]
  exact hf
end

lemma add [IsOrderedAddMonoid V] (he : e.EBound k) : (d + e).EBound (c+k) := by
  refine ⟨h.toEBase.add he.toEBase, add_nonneg h.nonneg he.nonneg, fun x hx => ?_⟩
  obtain ⟨hd',he'⟩ := finReg_add.mp hx
  rw [fd_add (h.adm hd') (he.adm he'), add_mul, add_smul]
  exact add_le_add (h.bound x hd') (he.bound x he')

lemma smul [PosSMulMono ℝ V] (hk : 0 ≤ k) : (k • d).EBound (k*c) := by
  refine ⟨h.toEBase.smul hk, mul_nonneg hk h.nonneg, fun x hx => ?_⟩
  rw [fd_smul, mul_assoc, mul_smul]
  exact smul_le_smul_of_nonneg_left (h.bound x hx) hk

omit h in
lemma zero : (0 : Deg L V).EBound 0 := by
  exact ⟨.zero, le_rfl, by simp⟩

lemma map [CompleteSpace V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PartialOrder W] [One W]
    [CompleteSpace W] [PosSMulMono ℝ W]
    (g : V →L[ℝ] W) (hg : Monotone g) (hk : 0 ≤ k) (ho : g 1 ≤ k • (1 : W)) :
    (d.map g).EBound (c*k) := by
  refine ⟨h.toEBase.map g (map_zero g) (map_add g) hg, mul_nonneg h.nonneg hk,
    fun x hx => ?_⟩
  rw [(h.adm (finReg_map _ |>.mp hx)).fd_map]
  refine le_trans (hg (h.bound x hx)) ?_
  rw [map_smul, mul_right_comm c k, mul_smul _ k]
  exact smul_le_smul_of_nonneg_left ho (mul_nonneg h.nonneg (size_nonneg _))

variable [ZeroLEOneClass V] [SMulPosMono ℝ V]

lemma mono (hle : c ≤ k) : d.EBound k :=
  ⟨h.toEBase, h.nonneg.trans hle, fun x hx =>
    (h.bound x hx).trans (smul_le_smul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (size_nonneg _)) zero_le_one)⟩

lemma deg_le_uniform [CompleteSpace V] (hr : d.Reg U) :
    d.deg U ≤ (c * √(total L)) • (1 : V) := by
  refine (h.deg_le hr).trans (smul_le_smul_of_nonneg_right ?_ zero_le_one)
  rw [← size_indic]
  exact mul_le_mul_of_nonneg_left (size_indic_le _) h.nonneg

variable [IsOrderedAddMonoid V] [CompleteSpace V] {ι : Type*} [Fintype ι]

lemma charges_of_norm (hV : ∀ v : V, v ≤ ‖v‖ • (1 : V))
    (f : ι → F L) {a : ι → V} (ha : ∀ i, 0 ≤ a i) :
    (d.charges f a).EBound (c + ∑ i, ‖a i‖ * size (f i)) := by
  refine ⟨h.toEBase.charges f ha, add_nonneg h.nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (norm_nonneg _) (size_nonneg _)), fun x hx => ?_⟩
  rw [add_mul, add_smul]
  refine le_trans ?_ (add_le_add (h.bound x hx) le_rfl)
  rw [← sub_le_iff_le_add']
  refine (hV _).trans (smul_le_smul_of_nonneg_right ?_ zero_le_one)
  rw [← dist_eq_norm]
  exact (h.adm hx).dist_fd_charge_sum_le f a

end EBound

lemma EBase.bound_of_growth [ZeroLEOneClass V] [SMulPosMono ℝ V]
    (h : d.EBase) (hg : d.Growth) : ∃ c, d.EBound c := by
  obtain ⟨k,hk⟩ := hg
  exact ⟨_, h, le_max_left 0 k, fun x hx =>
    (hk x hx).trans (smul_le_smul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (size_nonneg _)) zero_le_one)⟩

end

variable {d : Deg L ℝ}

lemma EFin.bound (h : d.EFin) : d.EBound d.sigma :=
  ⟨h.toEBase, d.sigma_nonneg, fun x hx => by simpa using h.fd_le (h.adm hx)⟩

namespace EBound
variable (h : d.EBound c)
include h

lemma eFin : d.EFin := ⟨h.toEBase, h.growth.small⟩

lemma sigma_le : d.sigma ≤ c :=
  (h.eFin.sigma_le_iff h.nonneg).mpr (fun x hx => by simpa using h.bound x hx)

lemma size_opt_le : size d.opt ≤ c := h.eFin.size_opt.le.trans h.sigma_le

lemma s_le : d.s ≤ c^2 / 2 := by
  have ha := pow_le_pow_left₀ d.sigma_nonneg h.sigma_le 2
  rw [h.sigma_sq] at ha
  linarith only [ha]

variable {ι : Type*} [Fintype ι]

lemma charges_real (f : ι → F L) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (d.charges f a).EBound (c + ∑ i, a i * size (f i)) := by
  simpa [abs_of_nonneg, ha] using
    h.charges_of_norm (fun x => by simpa using le_abs_self x) f ha

end EBound

end OAI.NumberTheory.BSD.RADCOM.Deg
