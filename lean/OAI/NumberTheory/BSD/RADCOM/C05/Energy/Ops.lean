module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Shadow
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops

/-!
# Algebra and convexity of scalar energy

Scalar degrees with addition and real scaling. `a • d` scales degrees
and leaves the domain unchanged even for zero scalar, as in
`OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops`. Energy scales quadratically for nonnegative
scalars (including infinite energy, zero times it interpreted as zero).
Its convexity inequality holds even with non-common domains, since the
sum uses only the intersection for regular cuts.

`energy_euler_of_error` removes a quadratic error in an Euler inequality
by convexity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L : Type*} [RankLat L] {x : F L} {a b : ℝ}

section

variable {V : Type*} {d : Deg L V}

@[simp] lemma finReg_smul [SMul ℝ V] : (a • d).FinReg x ↔ d.FinReg x := .rfl

lemma EBase.smul [AddCommMonoid V] [Module ℝ V] [PartialOrder V] [PosSMulMono ℝ V]
    (h : d.EBase) (ha : 0 ≤ a) : (a • d).EBase :=
  ⟨h.toLaw.smul ha, h.top⟩

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma slab_smul (d : Deg L V) (a : ℝ) (x : F L) :
    (a • d).slab x = fun t => a • d.slab x t := by
  funext t
  simp only [slab, deg_smul, smul_sub, smul_ite, smul_zero]

lemma Adm.smul (hx : d.Adm x) (a : ℝ) : (a • d).Adm x :=
  ⟨hx.ae, by rw [slab_smul]; exact hx.integrable.smul a⟩

lemma adm_smul (ha : a ≠ 0) : (a • d).Adm x ↔ d.Adm x :=
  ⟨fun hx => by simpa [smul_smul, ha] using hx.smul (a⁻¹), fun hx => hx.smul _⟩

lemma fd_smul (d : Deg L V) (a : ℝ) (x : F L) : (a • d).fd x = a • d.fd x := by
  rw [fd, slab_smul, integral_smul]
  rfl

end

variable {d e : Deg L ℝ}

namespace EFin
variable (h : d.EFin)
include h

lemma growth_add (k : e.EFin) (hx : (d + e).FinReg x) :
    (d + e).fd x ≤ (d.sigma + e.sigma) * size x := by
  obtain ⟨hd,he⟩ := finReg_add.mp hx
  rw [fd_add (h.adm hd) (k.adm he), add_mul]
  exact add_le_add (h.fd_le (h.adm hd)) (k.fd_le (k.adm he))

lemma add (k : e.EFin) : (d + e).EFin :=
  (h.toEBase.add k.toEBase).eFin_of_growth (fun _ => h.growth_add k)

lemma sigma_add_le (k : e.EFin) : (d + e).sigma ≤ d.sigma + e.sigma :=
  ((h.add k).sigma_le_iff (add_nonneg d.sigma_nonneg e.sigma_nonneg)).mpr
    (fun _ => h.growth_add k)

private lemma growth_smul (ha : 0 ≤ a) (hx : (a • d).FinReg x) :
    (a • d).fd x ≤ a * d.sigma * size x := by
  rw [fd_smul, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.fd_le (h.adm hx)) ha

lemma smul (ha : 0 ≤ a) : (a • d).EFin :=
  (h.toEBase.smul ha).eFin_of_growth (fun _ => h.growth_smul ha)

private lemma sigma_smul_le (ha : 0 ≤ a) : (a • d).sigma ≤ a * d.sigma :=
  ((h.smul ha).sigma_le_iff (mul_nonneg ha d.sigma_nonneg)).mpr (fun _ => h.growth_smul ha)

lemma sigma_smul (ha : 0 ≤ a) : (a • d).sigma = a * d.sigma := by
  refine (h.sigma_smul_le ha).antisymm ?_
  rcases ha.eq_or_lt with ha0|hap
  · rw [← ha0, zero_mul]
    exact sigma_nonneg _
  · have hi := (h.smul ha).sigma_smul_le (inv_nonneg.mpr ha)
    rwa [← mul_smul, inv_mul_cancel₀ hap.ne', one_smul, le_inv_mul_iff₀ hap] at hi

lemma opt_smul (ha : 0 ≤ a) : (a • d).opt = dil a d.opt := by
  refine (h.smul ha).opt_eq_of_support ?_ ?_
  · rw [size_dil ha, h.size_opt, h.sigma_smul ha]
  · intro x hx
    rw [fd_smul, smul_eq_mul, pair_dil_left ha]
    exact mul_le_mul_of_nonneg_left (h.support (h.adm hx)) ha

lemma s_smul (ha : 0 ≤ a) : (a • d).s = a^2 * d.s := by
  have hs := (h.smul ha).sigma_sq
  rw [h.sigma_smul ha, mul_pow, h.sigma_sq] at hs
  linarith only [hs]

end EFin

lemma EGood.add (h : d.EGood) (k : e.EGood) : (d + e).EGood :=
  ⟨h.toEFin.add k.toEFin, (h.full.add k.full).closed⟩

lemma EGood.smul (h : d.EGood) (ha : 0 < a) : (a • d).EGood :=
  ⟨h.toEFin.smul ha.le, (h.full.smul ha).closed⟩

namespace EBase
variable (h : d.EBase)
include h

lemma energy_zero_of_nonpos (hx : ∀ x, d.FinReg x → d.fd x ≤ 0) : d.energy = 0 := by
  refine le_antisymm ?_ h.energy_nonneg
  simpa only [EReal.coe_zero] using energy_le_coe_iff.mpr
    (fun x hfin => show d.obj x ≤ 0 from sub_nonpos.mpr ((hx x hfin).trans (by positivity)))

lemma small_smul_iff (ha : 0 < a) : (a • d).Small ↔ d.Small := by
  refine ⟨fun hs => ?_, fun hs => (EFin.smul ⟨h, hs⟩ ha.le).small⟩
  have hf : (a • d).EFin := ⟨h.smul ha.le, hs⟩
  have hi := (hf.smul (inv_nonneg.mpr ha.le)).small
  rwa [← mul_smul, inv_mul_cancel₀ ha.ne', one_smul] at hi

lemma energy_smul (ha : 0 ≤ a) :
    (a • d).energy = ((a^2 : ℝ) : EReal) * d.energy := by
  by_cases hs : d.Small
  · have hf : d.EFin := ⟨h, hs⟩
    rw [← hf.coe_s, ← (hf.smul ha).coe_s, hf.s_smul ha, EReal.coe_mul]
  rcases ha.eq_or_lt with ha0|hap
  · rw [← ha0, zero_pow (by decide : 2 ≠ 0), EReal.coe_zero, zero_mul]
    exact (h.smul le_rfl).energy_zero_of_nonpos (by simp [fd_smul])
  · have hs' := (h.small_smul_iff hap).not.mpr hs
    rw [Small, not_ne_iff] at hs hs'
    rw [hs, hs', EReal.coe_mul_top_of_pos (pow_pos hap _)]

end EBase

@[simp] lemma energy_zero : (0 : Deg L ℝ).energy = 0 :=
  EBase.zero.energy_zero_of_nonpos (by simp)

@[simp] lemma s_zero : (0 : Deg L ℝ).s = 0 := by simp [s]

@[simp] lemma sigma_zero : (0 : Deg L ℝ).sigma = 0 := by simp [sigma]

lemma EGood.zero : (0 : Deg L ℝ).EGood :=
  ⟨⟨.zero, by rw [Small, energy_zero]; simp⟩, Good.zero.closed⟩

@[simp] lemma opt_zero : (0 : Deg L ℝ).opt = 0 :=
  dist_eq_zero.mp (EGood.zero.size_opt.trans sigma_zero)

/-- Convexity bound using just simple flags. -/
lemma energy_convex_bound {g : Deg L ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (h : ∀ x, g.FinReg x → d.FinReg x ∧ e.FinReg x ∧
      g.fd x ≤ a * d.fd x + b * e.fd x) :
    g.energy ≤ (a : EReal) * d.energy + (b : EReal) * e.energy := by
  refine energy_le_iff.mpr fun x hx => ?_
  obtain ⟨hd,he,hle⟩ := h x hx
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left hd.obj_le_energy (EReal.coe_nonneg.mpr ha))
    (mul_le_mul_of_nonneg_left he.obj_le_energy (EReal.coe_nonneg.mpr hb)))
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  unfold obj
  linarith only [hle, congrArg (fun r => r * size x ^ 2) hab]

lemma EBase.energy_convex (h : d.EBase) (k : e.EBase)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    (a • d + b • e).energy ≤ (a : EReal) * d.energy + (b : EReal) * e.energy := by
  refine energy_convex_bound ha hb hab (fun x hx => ?_)
  obtain ⟨hd,he⟩ := finReg_add.mp hx
  refine ⟨hd,he,?_⟩
  rw [fd_add ((h.smul ha).adm hd) ((k.smul hb).adm he), fd_smul, fd_smul]
  exact le_rfl

lemma EFin.s_convex (h : d.EFin) (k : e.EFin)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    (a • d + b • e).s ≤ a * d.s + b * e.s := by
  rw [← EReal.coe_le_coe_iff, ((h.smul ha).add (k.smul hb)).coe_s, EReal.coe_add,
    EReal.coe_mul, EReal.coe_mul, h.coe_s, k.coe_s]
  exact h.energy_convex k.toEBase ha hb hab

lemma real_euler_of_error {x y : ℝ} {b : ℝ} (C : ℝ)
    (h : ∀ t ∈ Ioc (0:ℝ) 1, x + (t*b - t^2*C) ≤ (1-t)*x + t*y) :
    x + b ≤ y := by
  have ht : Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht' : Tendsto (fun t => x + b - t * C) (𝓝[>] (0:ℝ)) (𝓝 (x+b)) := by
    simpa using (ht.mul_const C).const_sub (x+b)
  refine le_of_tendsto ht' ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
  apply le_of_mul_le_mul_left _ ht.1
  linarith only [h t ht]

lemma ereal_euler_of_error {x y : EReal} {b : ℝ} (C : ℝ)
    (h : ∀ t ∈ Ioc (0:ℝ) 1,
      x + ((t*b - t^2*C : ℝ) : EReal) ≤ ((1-t : ℝ) : EReal) * x + (t : EReal) * y) :
    x + (b : EReal) ≤ y := by
  have he := h 1 ⟨zero_lt_one, le_rfl⟩
  rw [sub_self, EReal.coe_zero, EReal.coe_one, zero_mul, one_mul y, zero_add] at he
  induction x with
  | bot => simp
  | top => rwa [EReal.top_add_coe] at he ⊢
  | coe x =>
    induction y with
    | top => exact le_top
    | bot =>
      rw [← EReal.coe_add] at he
      exact (not_le_of_gt (EReal.bot_lt_coe _) he).elim
    | coe y =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      refine real_euler_of_error C (fun t ht => ?_)
      rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add _ (t*y),
        EReal.coe_mul (1-t), EReal.coe_mul t y]
      exact h t ht

/-- Euler inequality by removing a quadratic error along a segment.
Only an affine bound on regular simple flags is required. -/
lemma energy_euler_of_error {b : ℝ} (C : ℝ)
    (h : ∀ t ∈ Ioc (0:ℝ) 1, ∃ g : Deg L ℝ,
      (∀ x, g.FinReg x → d.FinReg x ∧ e.FinReg x ∧
        g.fd x ≤ (1-t) * d.fd x + t * e.fd x) ∧
      d.energy + ((t*b - t^2*C : ℝ) : EReal) ≤ g.energy) :
    d.energy + (b : EReal) ≤ e.energy := by
  refine ereal_euler_of_error C (fun t ht => ?_)
  obtain ⟨g,hg,hb⟩ := h t ht
  exact hb.trans (energy_convex_bound (sub_nonneg.mpr ht.2) ht.1.le
    (sub_add_cancel _ _) hg)

lemma obj_add_smul (hd : d.Adm x) (he : e.Adm x) (t : ℝ) :
    (d + t • e).obj x = d.obj x + t * e.fd x := by
  rw [obj, obj, fd_add hd (he.smul t), fd_smul, smul_eq_mul]
  ring

namespace EFin

variable (h : d.EFin) (k : e.EFin)
include h k

private lemma direction_aux (b : ℝ)
    (hdir : ∀ t : ℝ, 0 < t → d.s + t*b ≤ (d+t•e).s) :
    ∃ C, ∀ t ∈ Ioo (0:ℝ) 1, ∃ x,
      (d.FinReg x ∧ e.FinReg x) ∧ d.s + t * (b-t) ≤ d.obj x + t * e.fd x ∧
        e.fd x ∈ Icc (b-1) C := by
  let C := (d + (2:ℝ) • e).s - d.s + |b| + 1
  refine ⟨max C 0, fun t ht => ?_⟩
  have hlt : d.s + t * (b-t) < (d+t•e).s := by
    refine lt_of_lt_of_le ?_ (hdir t ht.1)
    linarith only [sq_pos_of_pos ht.1]
  obtain ⟨x,hx,hx'⟩ := (h.add (k.smul ht.1.le)).exists_gt hlt
  obtain ⟨hd,he⟩ := finReg_add.mp hx
  replace he := finReg_smul.mp he
  rw [obj_add_smul (h.adm hd) (k.adm he)] at hx'
  refine ⟨x, ⟨hd,he⟩, hx'.le, ?_, ?_⟩
  · have lo : b-t ≤ e.fd x := by
      apply le_of_mul_le_mul_left _ ht.1
      linarith only [h.obj_le_fin hd, hx']
    exact le_trans (sub_le_sub le_rfl ht.2.le) lo
  · by_cases hn : e.fd x ≤ 0
    · exact hn.trans (le_max_right _ _)
    apply le_trans _ (le_max_left _ _)
    have hub := (h.add (k.smul (show (0:ℝ) ≤ 2 by norm_num))).obj_le_fin
      (finReg_add.mpr ⟨hd,he⟩)
    rw [obj_add_smul (h.adm hd) (k.adm he)] at hub
    have hlo : -(t * (b-t)) ≤ |b| + 1 := by
      rw [← mul_neg]
      exact (mul_le_mul_of_nonneg_left (show -(b-t) ≤ |b|+1 by
        linarith only [neg_abs_le b, ht.2]) ht.1.le).trans
          (mul_le_of_le_one_left (by positivity) ht.2.le)
    dsimp [C]
    linarith only [hub, hx', hlo, mul_pos (sub_pos.mpr ht.2) (not_le.mp hn)]

lemma direction_iff (b : ℝ) :
    (∀ t : ℝ, 0 < t → d.s + t*b ≤ (d+t•e).s) ↔
    ∃ x : ℕ → F L, (∀ n, d.FinReg (x n) ∧ e.FinReg (x n)) ∧
      Tendsto (fun n => d.obj (x n)) atTop (𝓝 d.s) ∧
      ∃ r ≥ b, Tendsto (fun n => e.fd (x n)) atTop (𝓝 r) := by
  constructor
  · intro hdir
    obtain ⟨C,hC⟩ := h.direction_aux k b hdir
    obtain ⟨t,-,ht,ht'⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ) < 1 from zero_lt_one)
    choose x hx hxl hxe using fun n => hC (t n) (ht n)
    obtain ⟨r,-,φ,hφ,he⟩ := isCompact_Icc.tendsto_subseq hxe
    have htφ := ht'.comp hφ.tendsto_atTop
    have hb : Tendsto (fun n => b - t (φ n)) atTop (𝓝 b) := by
      simpa [Function.comp_def] using htφ.const_sub b
    refine ⟨x ∘ φ, fun n => hx _, ?_, r, ?_, he⟩
    · have hlo : Tendsto (fun n => d.s + t (φ n) * (b - t (φ n)) -
          t (φ n) * e.fd (x (φ n))) atTop (𝓝 d.s) := by
        simpa [Function.comp_def] using ((htφ.mul hb).const_add d.s).sub (htφ.mul he)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
        (fun n => sub_le_iff_le_add.mpr (hxl _)) (fun n => h.obj_le_fin (hx _).1)
    · refine le_of_tendsto_of_tendsto' hb he (fun n => ?_)
      apply le_of_mul_le_mul_left _ (ht (φ n)).1
      exact le_of_add_le_add_left ((hxl _).trans
        (add_le_add (h.obj_le_fin (hx _).1) le_rfl))
  · rintro ⟨x,hx,hd,r,hr,he⟩ t ht
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr ht.le))
      (le_of_tendsto' (hd.add (he.const_mul t)) (fun n => ?_))
    have hlo := (h.add (k.smul ht.le)).obj_le_fin
      (finReg_add.mpr ⟨(hx n).1,(hx n).2⟩)
    rwa [obj_add_smul (h.adm (hx n).1) (k.adm (hx n).2)] at hlo

end EFin

end OAI.NumberTheory.BSD.RADCOM.Deg
