module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Seed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Box
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Shell estimates, basic calculus for Kerr density

Here the norms indexed `C` are uniform classical norms of some fixed order;
`H` uses square energies and staggered orders (see `energy`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed

set_option autoImplicit false

noncomputable section
public section

open scoped Extensions.Matrix

sb_fix_matrix
open scoped FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise
open Filter Topology MeasureTheory Ultra Set PDE
open scoped ContDiff

/-! ## Scales and shells -/

theorem R_pos (n) : 0 < R n := by unfold R; positivity

theorem τ_pos (n) : 0 < τ n := inv_pos.mpr (Real.sqrt_pos.mpr (R_pos n))

theorem τ_sq (n) : τ n ^ 2 = (R n)⁻¹ := by
  rw [τ, inv_pow, Real.sq_sqrt (R_pos n).le]

theorem tends_R : Tendsto R atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

theorem tends_τ : Tendsto τ atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tends_R)

theorem Huge.τ_small {n : Hy ℕ} (hn : Huge n) : τ n ≺ 1 :=
  near_zero_iff.mp (tends_τ.comp hn)

theorem Huge.τ_pow {n : Hy ℕ} (hn : Huge n) {k l : ℕ} (h : k < l) : τ n ^ l ≺ τ n ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  have hz : τ n ^ (d+1) ≺ 1 :=
    near_zero_iff.mp (by
      simpa using! ((tends_τ.comp hn).pow (d+1)))
  simpa only [mul_one, ← pow_add, Nat.add_assoc] using
    (Bound.refl (τ n ^ k)).mul_strict hz (.of_forall fun [_] => pow_ne_zero _ (τ_pos _).ne')

theorem isOpen_ringSet (a b) : IsOpen (ringSet a b) :=
  isOpen_Ioo.preimage continuous_rad

theorem isOpen_neck : IsOpen neck := isOpen_ringSet _ _
theorem isOpen_shell : IsOpen shell := isOpen_ringSet _ _
theorem isOpen_band : IsOpen band := isOpen_ringSet _ _
theorem isOpen_exterior : IsOpen exterior := isOpen_Ioi.preimage continuous_rad

theorem bounded_ringSet (a b) : Bornology.IsBounded (ringSet a b) :=
  (Metric.isBounded_ball (x := (0 : V 3)) (r := b)).subset fun x hx => by
    simpa only [Metric.mem_ball, dist_zero_right] using (norm_le_rad x).trans_lt hx.2

theorem neck_band : neck ⊆ band := fun _ h => ⟨h.1, h.2.trans (by norm_num)⟩
theorem band_shell : band ⊆ shell := fun _ h => ⟨h.1.trans' (by norm_num), h.2.trans (by norm_num)⟩
theorem shell_exterior : shell ⊆ exterior := fun _ h => h.1.trans' (by norm_num)
theorem band_exterior : band ⊆ exterior := band_shell.trans shell_exterior
theorem neck_shell : neck ⊆ shell := neck_band.trans band_shell
theorem neck_exterior : neck ⊆ exterior := neck_shell.trans shell_exterior

/-! ## C -/

variable {j k : ℕ} {s s' : Set (V 3)} {d e : Hy Data} {t r : Hy ℝ}

theorem SmallC.big (h : SmallC j s d t) : BigC j s d t :=
  let ⟨_, h1, h2⟩ := h
  ⟨_, h1.bound, h2⟩

theorem BigC.small (h : BigC j s d t) (h' : t ≺ r) : SmallC j s d r :=
  let ⟨_, h1, h2⟩ := h
  ⟨_, h1.trans_strict h', h2⟩

namespace SmallC

theorem mono (h : SmallC j s d t) (h' : t ≲ r) : SmallC j s d r :=
  let ⟨_, h1, h2⟩ := h
  ⟨_, h1.trans_bound h', h2⟩

theorem add (h : SmallC j s d t) (g : SmallC j s e t) : SmallC j s (d+e) t :=
  let ⟨_, h1, h2⟩ := h
  let ⟨_, g1, g2⟩ := g
  ⟨_, h1.add g1, (h2.and g2).mono fun p => p.1.add p.2⟩

theorem neg (h : SmallC j s d t) : SmallC j s (-d) t :=
  let ⟨_, h1, h2⟩ := h
  ⟨_, h1, h2.mono fun p => p.neg⟩

theorem sub (h : SmallC j s d t) (g : SmallC j s e t) : SmallC j s (d-e) t := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem lower (h : SmallC j s d t) (hk : k ≤ j) : SmallC k s d t :=
  let ⟨_, h1, h2⟩ := h
  ⟨_, h1, h2.mono fun p => p.lower hk⟩

theorem restrict (h : SmallC j s d t) (hs : s' ⊆ s) : SmallC j s' d t :=
  let ⟨_, h1, h2⟩ := h
  ⟨_, h1, h2.mono fun p => p.restrict hs⟩

theorem congr (h : SmallC j s d t) (hs : IsOpen s) (he : Ev (EqOn e d s)) : SmallC j s e t :=
  let ⟨_, h1, h2⟩ := h
  ⟨_, h1, (h2.and he).mono fun p => p.1.congr hs p.2⟩

theorem jet (h : SmallC j s d t) {x : Hy (V 3)} (hx : Ev (x ∈ s)) : jnorm j d x ≺ t :=
  let ⟨_, h1, h2⟩ := h
  (Bound.of_le (x := jnorm j d x) (.of_forall fun [_] => jnorm_nonneg ..)
    ((h2.and hx).mono fun p => p.1.bound _ p.2)).trans_strict h1

end SmallC

namespace BigC

theorem mono (h : BigC j s d t) (h' : t ≲ r) : BigC j s d r :=
  let ⟨_, h1, h2⟩ := h
  ⟨_, h1.trans h', h2⟩

theorem add (h : BigC j s d t) (g : BigC j s e t) : BigC j s (d+e) t :=
  let ⟨_, h1, h2⟩ := h
  let ⟨_, g1, g2⟩ := g
  ⟨_, h1.add g1, (h2.and g2).mono fun p => p.1.add p.2⟩

theorem neg (h : BigC j s d t) : BigC j s (-d) t :=
  let ⟨_, h1, h2⟩ := h
  ⟨_, h1, h2.mono fun p => p.neg⟩

theorem sub (h : BigC j s d t) (g : BigC j s e t) : BigC j s (d-e) t := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem lower (h : BigC j s d t) (hk : k ≤ j) : BigC k s d t :=
  let ⟨_, h1, h2⟩ := h
  ⟨_, h1, h2.mono fun p => p.lower hk⟩

theorem restrict (h : BigC j s d t) (hs : s' ⊆ s) : BigC j s' d t :=
  let ⟨_, h1, h2⟩ := h
  ⟨_, h1, h2.mono fun p => p.restrict hs⟩

theorem congr (h : BigC j s d t) (hs : IsOpen s) (he : Ev (EqOn e d s)) : BigC j s e t :=
  let ⟨_, h1, h2⟩ := h
  ⟨_, h1, (h2.and he).mono fun p => p.1.congr hs p.2⟩

theorem jet (h : BigC j s d t) {x : Hy (V 3)} (hx : Ev (x ∈ s)) : jnorm j d x ≲ t :=
  let ⟨_, h1, h2⟩ := h
  (Bound.of_le (x := jnorm j d x) (.of_forall fun [_] => jnorm_nonneg ..)
    ((h2.and hx).mono fun p => p.1.bound _ p.2)).trans h1

end BigC

/-! ## H -/

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
open scoped NNReal

local notation "dens" => WideNorm.energy
local notation "nn" => ENNReal.ofReal

private theorem sq_le {G : Type} [NormedAddCommGroup G] (x y : G) :
    ‖x+y‖ₑ ^ 2 ≤ 2 * (‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2) := by
  change (↑‖x+y‖₊ : ENNReal) ^ 2 ≤ 2 * ((↑‖x‖₊ : ENNReal) ^ 2 + (↑‖y‖₊ : ENNReal)^2)
  exact_mod_cast (pow_le_pow_left' (nnnorm_add_le x y) 2).trans add_sq_le

private theorem dens_add {f g : V 3 → F} {x} (hf : ContDiffAt ℝ j f x)
    (hg : ContDiffAt ℝ j g x) :
    dens j (f + g) x ≤ 2 * (dens j f x + dens j g x) := by
  unfold WideNorm.energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h : (i : ℕ∞ω) ≤ j := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [iteratedFDeriv_add_apply (hf.of_le h) (hg.of_le h)]
  exact sq_le _ _

private theorem dens_int_add {f g : V 3 → F} (hs : IsOpen s)
    (hf : ContDiffOn ℝ j f s) (hg : ContDiffOn ℝ j g s) :
    (∫⁻ x in s, dens j (f+g) x) ≤
      2 * ((∫⁻ x in s, dens j f x) + ∫⁻ x in s, dens j g x) := by
  have h : ContinuousOn (dens j f) s :=
    Box.continuousOn_energy (fun _ hx => hf.contDiffAt (hs.mem_nhds hx))
  rw [← lintegral_add_left' (h.aemeasurable hs.measurableSet),
    ← lintegral_const_mul' 2 _ (by norm_num)]
  exact lintegral_mono_ae ((ae_restrict_mem hs.measurableSet).mono fun x hx =>
    dens_add (hf.contDiffAt (hs.mem_nhds hx)) (hg.contDiffAt (hs.mem_nhds hx)))

theorem energy_add {v w : Data} (hs : IsOpen s)
    (hv : ContDiffOn ℝ j v s) (hw : ContDiffOn ℝ j w s) :
    energy j s (v+w) ≤ 2 * (energy j s v + energy j s w) := by
  unfold energy
  rw [add_add_add_comm, mul_add]
  have h : ((j-1 : ℕ) : ℕ∞ω) ≤ j := Nat.cast_le.mpr (Nat.sub_le ..)
  exact add_le_add (dens_int_add hs hv.fst hw.fst)
    (dens_int_add hs (hv.snd.of_le h) (hw.snd.of_le h))

private theorem dens_neg (f : V 3 → F) :
    dens j (-f) = dens j f := by
  funext x
  simp only [WideNorm.energy, iteratedFDeriv_neg_apply, enorm_neg]

theorem energy_neg (v : Data) :
    energy j s (-v) = energy j s v := by
  change (∫⁻ x in s, dens j (-v.h) x) + (∫⁻ x in s, dens (j-1) (-v.k) x) = _
  simp only [dens_neg, energy]

theorem energy_mono (j) (v) (hs : s' ⊆ s) :
    energy j s' v ≤ energy j s v :=
  add_le_add (lintegral_mono_set hs) (lintegral_mono_set hs)

private theorem dens_eq {f g : V 3 → F} {x} (h : f =ᶠ[𝓝 x] g) :
    dens j f x = dens j g x := by
  unfold WideNorm.energy
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [(h.iteratedFDeriv ℝ i).eq_of_nhds]

theorem energy_congr {v w : Data} (hs : MeasurableSet s) (h : ∀ x ∈ s, v =ᶠ[𝓝 x] w) :
    energy j s v = energy j s w := by
  unfold energy
  refine congrArg₂ (· + ·) ?_ ?_
  · exact lintegral_congr_ae ((ae_restrict_mem hs).mono fun x hx =>
      dens_eq ((h x hx).mono fun _ hh => congrArg Prod.fst hh))
  · exact lintegral_congr_ae ((ae_restrict_mem hs).mono fun x hx =>
      dens_eq ((h x hx).mono fun _ hh => congrArg Prod.snd hh))

theorem energy_union_le (j) (s s') (v) :
    energy j (s ∪ s') v ≤ energy j s v + energy j s' v := by
  unfold energy
  rw [add_add_add_comm]
  exact add_le_add (lintegral_union_le ..) (lintegral_union_le ..)

private theorem dens_upper {f : V 3 → F} {x b} (h : jnorm k f x ≤ b) (hle : k ≤ j) :
    dens k f x ≤ ((j : ENNReal) + 1) * nn b ^ 2 := calc
  _ ≤ ∑ _ ∈ Finset.range (k+1), nn b ^ 2 := by
    refine Finset.sum_le_sum fun i hi => pow_le_pow_left' ?_ _
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (jnorm_le_iff.mp h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  _ ≤ _ := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    gcongr
    exact_mod_cast (Nat.succ_le_succ hle)

private theorem jnorm_witness (f : V 3 → F) (x) (k) :
    ∃ i ≤ k, jnorm k f x ≤ ‖iteratedFDeriv ℝ i f x‖ := by
  obtain ⟨i, hi, h⟩ := Finset.exists_max_image (Finset.range (k+1))
    (fun i => ‖iteratedFDeriv ℝ i f x‖) (by simp)
  exact ⟨_, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), jnorm_le_iff.mpr fun i hi =>
    h _ (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))⟩

private theorem dens_lower (f : V 3 → F) (x) (k) :
    nn (jnorm k f x) ^ 2 ≤ dens k f x := by
  obtain ⟨i, hi, h⟩ := jnorm_witness f x k
  refine le_trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal h) _) ?_
  rw [ofReal_norm]
  exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f x‖ₑ^2) (fun _ _ => bot_le)
    (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))

private theorem dens_int_smul {φ : V 3 → ℝ} {f : V 3 → F} {b} (hle : k ≤ j)
    (hs : IsOpen s) (h : CBall j s φ b)
    (hf : ContDiffOn ℝ k f s) :
    (∫⁻ x in s, dens k (φ • f) x) ≤
      ((j : ENNReal) + 1) * nn (2 ^ j * b) ^ 2 * (∫⁻ x in s, dens k f x) := by
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  have hn := jnorm_nonneg k φ x
  have hle' : jnorm k (φ • f) x ≤ 2 ^ j * b * jnorm k f x := calc
    _ ≤ _ := jnorm_smul ((h.lower hle).contDiffAt x hx) (hf.contDiffAt (hs.mem_nhds hx))
    _ ≤ _ := by
      have := jnorm_nonneg k f x
      gcongr
      · norm_num
      · exact (h.lower hle).bound x hx
  refine le_trans (dens_upper hle' hle) ?_
  rw [ENNReal.ofReal_mul (by have := h.nonneg; positivity),
    mul_pow, ← mul_assoc]
  exact mul_le_mul' le_rfl (dens_lower ..)

theorem energy_smul {φ : V 3 → ℝ} {v : Data} {b}
    (hs : IsOpen s) (h : CBall j s φ b)
    (hv : ContDiffOn ℝ j v s) :
    energy j s (φ • v) ≤ ((j : ENNReal) + 1) * nn (2 ^ j * b) ^ 2 * energy j s v := by
  unfold energy
  rw [mul_add]
  exact add_le_add (dens_int_smul le_rfl hs h hv.fst)
    (dens_int_smul (Nat.sub_le ..) hs h (hv.snd.of_le (Nat.cast_le.mpr (Nat.sub_le ..))))

theorem energy_of_cBall {v : Data} {b} (hs : MeasurableSet s) (h : CBall j s v b) :
    energy j s v ≤ (2 * ((j : ENNReal) + 1) * volume s) * nn b ^ 2 := by
  have h1 (x) (hx : x ∈ s) : max (jnorm j v.h x) (jnorm j v.k x) ≤ b :=
    (jnorm_prod (h.contDiffAt x hx)).ge.trans (h.bound x hx)
  let C := ((j : ENNReal) + 1) * nn b ^ 2
  have hd : ∀ᵐ x ∂volume.restrict s, dens j v.h x ≤ C ∧ dens (j-1) v.k x ≤ C :=
    (ae_restrict_mem hs).mono fun x hx =>
      let ⟨l, r⟩ := max_le_iff.mp (h1 x hx)
      ⟨dens_upper l le_rfl,
        dens_upper ((jnorm_mono (Nat.sub_le ..)).trans r) (Nat.sub_le ..)⟩
  rcases eventually_and.mp hd with ⟨hh, hk⟩
  refine le_trans
    (add_le_add (lintegral_mono_ae hh) (lintegral_mono_ae hk)) ?_
  rw [setLIntegral_const]
  unfold C
  exact le_of_eq (by ring)

end

/-! ## Square valued estimates -/

local notation "nn" => ENNReal.ofReal

namespace TinySq

variable {x y : Hy ENNReal}

theorem sq {b : Hy ℝ} (hb : b ≺ t) : TinySq (nn b ^ 2) t :=
  ⟨_, hb, .of_forall fun [_] => le_rfl⟩

theorem smaller (h : TinySq y t) (hxy : Ev (x ≤ y)) : TinySq x t :=
  let ⟨_, hb, h⟩ := h
  ⟨_, hb, (hxy.and h).mono fun p => p.1.trans p.2⟩

theorem const_mul (h : TinySq x t) {C : ENNReal} (hC : C ≠ ⊤) : TinySq (C * x) t := by
  let k := √(C.toReal)
  have hk : nn k ^ 2 = C := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hC]
  obtain ⟨b, hb, h⟩ := h
  have hz : k*b ≺ t := by
    simpa only [one_mul] using (Bound.const k).mul_strict hb (.of_forall fun [_] => one_ne_zero)
  refine ⟨_, hz, ?_⟩
  filter_upwards [h] with i hi
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow, hk]
  gcongr

theorem add (hx : TinySq x t) (hy : TinySq y t) : TinySq (x+y) t := by
  have h : Ev (x ≤ y) ∨ Ev (y ≤ x) :=
    Ultrafilter.eventually_or.mp (.of_forall fun _ => le_total _ _)
  rcases h with h | h
  · exact (hy.const_mul (C := 2) (by norm_num)).smaller (h.mono fun hi => by rw [two_mul]; gcongr)
  · exact (hx.const_mul (C := 2) (by norm_num)).smaller (h.mono fun hi => by rw [two_mul]; gcongr)

theorem exists_nonneg (hx : TinySq x t) :
    ∃ b : Hy ℝ, b ≺ t ∧ Ev (0 ≤ b ∧ x ≤ nn b ^ 2) := by
  obtain ⟨b, hb, h⟩ := hx
  refine ⟨|b|, (abs_same b).1.trans_strict hb, ?_⟩
  filter_upwards [h] with _ hi
  exact ⟨abs_nonneg _, hi.trans (pow_le_pow_left'
    (ENNReal.ofReal_le_ofReal (le_abs_self _)) _)⟩

end TinySq

theorem SmallC.smallH (h : SmallC j s d t) (hs : MeasurableSet s)
    (hb : Bornology.IsBounded s) : SmallH j s d t := by
  obtain ⟨_, h1, h2⟩ := h
  refine ⟨h2.mono (fun hi => hi.contDiffOn), ?_⟩
  have : volume s ≠ ⊤ := hb.measure_lt_top.ne
  exact ((TinySq.sq h1).const_mul (C := 2 * ((j : ENNReal) + 1) * volume s) (by finiteness)).smaller
    (h2.mono fun hi => energy_of_cBall hs hi)

namespace SmallH

theorem mono (h : SmallH j s d t) (h' : t ≲ r) : SmallH j s d r :=
  let ⟨_, h1, h2⟩ := h.tiny
  ⟨h.cd, _, h1.trans_bound h', h2⟩

theorem add (h : SmallH j s d t) (g : SmallH j s e t) (hs : IsOpen s) :
    SmallH j s (d+e) t :=
  ⟨(h.cd.and g.cd).mono (fun p => p.1.add p.2),
   ((h.tiny.add g.tiny).const_mul (C := 2) (by norm_num)).smaller
     ((h.cd.and g.cd).mono fun p => energy_add hs p.1 p.2)⟩

theorem neg (h : SmallH j s d t) : SmallH j s (-d) t :=
  ⟨h.cd.mono (fun p => p.neg), by simpa only [energy_neg] using h.tiny⟩

theorem sub (h : SmallH j s d t) (g : SmallH j s e t) (hs : IsOpen s) :
    SmallH j s (d-e) t := by
  simpa only [sub_eq_add_neg] using h.add g.neg hs

theorem cut (h : SmallH j s d t) {φ : V 3 → ℝ} {b} (hs : IsOpen s)
    (hc : CBall j s φ b) :
    SmallH j s (φ • d) t :=
  ⟨h.cd.mono (fun p => hc.contDiffOn.smul p),
   (h.tiny.const_mul (C := ((j : ENNReal) + 1) * nn (2 ^ j * b) ^ 2) (by finiteness)).smaller
     (h.cd.mono fun p => energy_smul hs hc p)⟩

theorem restrict (h : SmallH j s d t) (hs : s' ⊆ s) : SmallH j s' d t :=
  ⟨h.cd.mono (fun p => p.mono hs), h.tiny.smaller (.of_forall fun [_] => energy_mono j _ hs)⟩

theorem congr (h : SmallH j s d t) (hs : IsOpen s) (he : Ev (EqOn e d s)) :
    SmallH j s e t :=
  ⟨(h.cd.and he).mono (fun p => p.1.congr p.2),
   h.tiny.smaller (he.mono fun hi =>
     (energy_congr hs.measurableSet (fun _ hx => hi.eventuallyEq_of_mem (hs.mem_nhds hx))).le)⟩

theorem union (h : SmallH j s d t) (g : SmallH j s' d t) (hs : IsOpen s) (hs' : IsOpen s') :
    SmallH j (s ∪ s') d t := by
  refine ⟨?_, (h.tiny.add g.tiny).smaller (.of_forall fun [_] => energy_union_le ..)⟩
  filter_upwards [h.cd, g.cd] with _ h g
  rintro x (hx | hx)
  · exact (h.contDiffAt (hs.mem_nhds hx)).contDiffWithinAt
  · exact (g.contDiffAt (hs'.mem_nhds hx)).contDiffWithinAt

end SmallH

/-! ## Interior Sobolev embedding -/

section Embed

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] def factor (δ : ℝ) : ℝ := (2 * (1 + δ⁻¹)) ^ 3

theorem box {f : V 3 → F} (hs : IsOpen s)
    (hf : ContDiffOn ℝ j f s)
    {x δ} (hδ : 0 < δ) (hx : Metric.closedBall x δ ⊆ s)
    (hk : k + 3 ≤ j) :
    nn (jnorm k f x) ^ 2 ≤ nn (factor δ) * ∫⁻ y in s, WideNorm.energy j f y := by
  obtain ⟨i, hi, h⟩ := jnorm_witness f x k
  let b : V 3 := fun i => x i + δ
  have hsub : Icc x b ⊆ s := by
    refine subset_trans ?_ hx
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg hδ.le).mpr fun l => ?_
    have : y l ≤ x l + δ := hy.2 l
    rw [Pi.sub_apply, Real.norm_of_nonneg (sub_nonneg.mpr (hy.1 l))]
    linarith
  refine le_trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal h) _) ?_
  rw [ofReal_norm]
  refine (Box.bound hδ (by intro i; dsimp [b]; linarith)
      (fun _ hy => hf.contDiffAt (hs.mem_nhds (hsub hy)))
      (left_mem_Icc.mpr (by intro i; dsimp [b]; linarith))
      ((Nat.add_le_add_right hi 3).trans hk)).trans ?_
  rw [factor, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_inv_of_pos hδ,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  exact mul_le_mul' le_rfl (lintegral_mono_set hsub)

theorem box_pair {v : Data} (hs : IsOpen s) (hv : ContDiffOn ℝ j v s)
    {x δ} (hδ : 0 < δ) (hx : Metric.closedBall x δ ⊆ s)
    (hk : k + 4 ≤ j) :
    nn (jnorm k v x) ^ 2 ≤ nn (factor δ) * energy j s v := by
  rw [jnorm_prod ((hv.contDiffAt (hs.mem_nhds (hx (Metric.mem_closedBall_self hδ.le)))).of_le
    (Nat.cast_le.mpr (by omega)))]
  rcases max_choice (jnorm k (fun x => (v x).1) x) (jnorm k (fun x => (v x).2) x) with h|h <;> rw [h]
  · exact (box hs hv.fst hδ hx (k := k) (by omega)).trans
      (mul_le_mul' le_rfl le_self_add)
  · exact (box hs (hv.snd.of_le (Nat.cast_le.mpr (Nat.sub_le j 1)))
      hδ hx (k := k) (by omega)).trans (mul_le_mul' le_rfl le_add_self)

theorem embed (hs : IsOpen s) {δ} (hδ : 0 < δ)
    (hx : ∀ x ∈ s', Metric.closedBall x δ ⊆ s)
    (hk : k + 4 ≤ j) :
    ∃ C : ℝ, ∀ (v : Data), ContDiffOn ℝ j v s →
      ∀ (b : ℝ), 0 ≤ b → energy j s v ≤ nn b ^ 2 →
        CBall k s' v (C * b) := by
  have hn : 0 ≤ factor δ := by unfold factor; positivity
  refine ⟨√(factor δ), fun v hv b hb he => ?_⟩
  have cd (x) (hm : x ∈ s') : ContDiffAt ℝ k v x :=
    (hv.contDiffAt (hs.mem_nhds (hx _ hm (Metric.mem_closedBall_self hδ.le)))).of_le
      (Nat.cast_le.mpr (by omega))
  refine ⟨by positivity, cd, fun x hm => ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rw [← ENNReal.pow_le_pow_left_iff (n := 2) (by decide)]
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hn]
  exact (box_pair hs hv hδ (hx _ hm) hk).trans (mul_le_mul' le_rfl he)

theorem SmallH.embed (h : SmallH j s d t) (hs : IsOpen s)
    {δ} (hδ : 0 < δ) (hx : ∀ x ∈ s', Metric.closedBall x δ ⊆ s)
    (hk : k + 4 ≤ j) :
    SmallC k s' d t := by
  obtain ⟨C, hC⟩ := Reseed.embed hs hδ hx hk
  obtain ⟨b, hb, he⟩ := h.tiny.exists_nonneg
  have hz : C*b ≺ t := by
    simpa only [one_mul] using (Bound.const C).mul_strict hb (.of_forall fun [_] => one_ne_zero)
  exact ⟨_, hz, (h.cd.and he).mono fun p => hC _ p.1 _ p.2.1 p.2.2⟩

theorem SmallH.ring {a b : ℝ} (h : SmallH j (ringSet a b) d t)
    {a' b' : ℝ} (ha : a < a') (hb : b' < b)
    (hk : k + 4 ≤ j) :
    SmallC k (ringSet a' b') d t := by
  let δ := min ((a'-a)/2) ((b-b')/2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  apply h.embed (isOpen_ringSet ..) hδ _ hk
  rintro x ⟨hx, hx'⟩ y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hg : rad (y-x) ≤ 2 * δ :=
    (rad_le _).trans (mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num)) hy (norm_nonneg _) (by norm_num))
  obtain ⟨_, _⟩ := abs_le.mp ((abs_rad_sub_rad_le y x).trans hg)
  have : δ ≤ (a'-a)/2 := min_le_left _ _
  have : δ ≤ (b-b')/2 := min_le_right _ _
  constructor <;> linarith

end Embed

/-! ## Vacuum data on shells -/

section

variable {v w : Data} {x : V 3}

lemma vacAt_res (hx : v.ValidAt x) :
    v.VacAt x ↔ Constraint.Res 0 v x = 0 := by
  rw [ADS.Patch.res_zero_at _ hx, mul_zero]
  exact ⟨fun h => ⟨h.ham, h.mom⟩, fun h => ⟨hx, h.1, h.2⟩⟩

theorem Vac.mono (h : Vac s v) (h' : s' ⊆ s) : Vac s' v :=
  fun x hx => h x (h' hx)

theorem Vac.good (h : Vac s v) : ADS.Patch.Good s v :=
  ⟨fun x hx => (h x hx).1.contDiffWithinAt, fun x hx => (h x hx).2.toValidAt⟩

theorem Vac.res (h : Vac s v) (hx : x ∈ s) : Constraint.Res 0 v x = 0 :=
  (vacAt_res (h.good.valid x hx)).mp (h x hx).2

theorem Vac.congr_nhds [SecondAPI] (h : Vac s v) (he : ∀ x ∈ s, w =ᶠ[𝓝 x] v) : Vac s w :=
  fun x hx => ⟨(h x hx).1.congr_of_eventuallyEq (he x hx), (h x hx).2.congr (he x hx)⟩

theorem Vac.congr [SecondAPI] (h : Vac s v) (hs : IsOpen s) (he : EqOn w v s) : Vac s w :=
  h.congr_nhds fun _ hx => he.eventuallyEq_of_mem (hs.mem_nhds hx)

theorem vac_univ : Vac univ v ↔ v.SmoothVac :=
  ⟨fun h => ⟨contDiff_iff_contDiffAt.mpr fun x => (h x trivial).1,
               fun x => (h x trivial).2⟩,
    fun h x _ => ⟨h.cd.contDiffAt, h.vac x⟩⟩

end

/-! ## Smooth radial cutoffs -/

section

variable {a b : ℝ}

/-- A smooth step between two radii. -/
structure Step (a b : ℝ) (φ : ℝ → ℝ) : Prop where
  pos : 0 < a
  lt : a < b
  smooth : ContDiff ℝ ∞ φ
  zero {r : ℝ} : r ≤ a → φ r = 0
  one {r : ℝ} : b ≤ r → φ r = 1
  monotone : Monotone φ

theorem step_ramp (ha : 0 < a) (hab : a < b) : Step a b (ramp a b) := by
  have h := sub_pos.mpr hab
  refine ⟨ha, hab, Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _),
    fun hr => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) h.le),
    fun hr => Real.smoothTransition.one_of_one_le
      ((one_le_div h).mpr (by gcongr)), ?_⟩
  intro u v huv
  exact Real.smoothTransition.monotone (by gcongr)

theorem step_ok : Step 0.8 0.9 step := step_ramp (by norm_num) (by norm_num)

namespace Step

variable {φ : ℝ → ℝ}

theorem nonneg (h : Step a b φ) (r) : 0 ≤ φ r :=
  calc 0 = φ (min a r) := (h.zero (min_le_left ..)).symm
       _ ≤ _ := h.monotone (min_le_right ..)

theorem le_one (h : Step a b φ) (r) : φ r ≤ 1 :=
  calc _ ≤ φ (max b r) := h.monotone (le_max_right ..)
       _ = 1 := h.one (le_max_left ..)

theorem radial (h : Step a b φ) : ContDiff ℝ ∞ (fun x : V 3 => φ (rad x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    have hr : rad (0 : V 3) < a := by simpa using h.pos
    exact (continuous_rad.continuousAt.eventually (gt_mem_nhds hr)).mono
      fun _ hx => h.zero (le_of_lt hx)
  · exact h.smooth.contDiffAt.comp x (contDiffAt_rad hx)

theorem deriv_support {r : ℝ} (h : Step a b φ) (hr : deriv φ r ≠ 0) : r ∈ Icc a b := by
  constructor
  · by_contra! hf
    have hz : φ =ᶠ[𝓝 r] fun _ => 0 :=
      (ge_mem_nhds hf).mono fun _ hx => h.zero hx
    exact hr (hz.deriv_eq.trans (deriv_const ..))
  · by_contra! hf
    have hz : φ =ᶠ[𝓝 r] fun _ => 1 :=
      (le_mem_nhds hf).mono fun _ hx => h.one hx
    exact hr (hz.deriv_eq.trans (deriv_const ..))

theorem cont_deriv (h : Step a b φ) : Continuous (deriv φ) :=
  h.smooth.continuous_deriv (by decide)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integrable {g : V 3 → F} (h : Step a b φ)
    (hg : ∀ x, rad x ∈ Icc a b → ContinuousAt g x) :
    Integrable (fun x => deriv φ (rad x) • g x) := by
  have hz : Function.support (fun x => deriv φ (rad x) • g x) ⊆ rad ⁻¹' Icc a b :=
    fun x hx => h.deriv_support fun he => hx (by simp only [he, zero_smul])
  refine Continuous.integrable_of_hasCompactSupport ?_
    (HasCompactSupport.of_support_subset_isCompact (isCompact_rad_le b) (fun x hx => (hz hx).2))
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : rad x ∈ Icc a b
  · exact (h.cont_deriv.comp continuous_rad).continuousAt.smul (hg _ hx)
  · refine continuousAt_const.congr (f := fun _ => 0) ?_
    exact (continuous_rad.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds hx)).mono
      fun y hy => (not_not.mp (mt (@hz y) hy)).symm

end Step

end

/-! ## Moment and flux integrands -/

open scoped Matrix

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {k : ℕ∞ω}

theorem contDiffAt_cross {f g : E → V 3} (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => f y ⨯₃ g y) x :=
  let c : V 3 →L[ℝ] V 3 →L[ℝ] V 3 := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp crossProduct)
  (c.contDiff.contDiffAt.comp _ hf).clm_apply hg

theorem contDiffAt_test {f : E → V 3} {u : E → Mono}
    (hf : ContDiffAt ℝ k f x) (hu : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun y => test (f y) (u y)) x :=
  hu.prodMk ((hu.fst.smul hf).prodMk (contDiffAt_cross hf hu.snd))

theorem contDiffAt_trace {f : E → Mat 3 3} (hf : ContDiffAt ℝ k f x) :
    ContDiffAt ℝ k (fun y => (f y).trace) x :=
  let t : Mat 3 3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap _ ℝ ℝ)
  t.contDiff.contDiffAt.comp _ hf

end

theorem continuous_test : Continuous (Function.uncurry test) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (contDiffAt_test (k := 0) contDiffAt_fst contDiffAt_snd).continuousAt

section
open SmoothBranching.Extensions

variable {v : Data} {x : V 3} {l : ℕ∞ω}

theorem contDiffAt_H (h : ContDiffAt ℝ l v x) : ContDiffAt ℝ l (H v) x :=
  ((contDiffAt_trace h.fst).smul contDiffAt_const).sub h.fst

theorem contDiffAt_K (h : ContDiffAt ℝ l v x) : ContDiffAt ℝ l (K v) x :=
  h.snd.sub ((contDiffAt_trace h.snd).smul contDiffAt_const)

theorem contDiffAt_boundary (h : ContDiffAt ℝ (l+1) v x) (hx : x ≠ 0) :
    ContDiffAt ℝ l (boundary v) x := by
  have ν : ContDiffAt ℝ l dir x := contDiffAt_dir hx
  have hH := contDiffAt_H h
  have hK := contDiffAt_K (h.of_le (show l ≤ _ from le_self_add))
  have he : ContDiffAt ℝ l (fun y => ∑ i, ∑ j, pd i (H v) y i j * dir y j) x :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((hH.pd i le_rfl).matrix_elem i j).mul (contDiffAt_pi.mp ν j)
  have hp := hK.matrix_mulVec ν
  exact (he.prodMk hp).prodMk
    (((he.smul contDiffAt_id).sub ((hH.of_le le_self_add).matrix_mulVec ν)).prodMk
      (contDiffAt_cross contDiffAt_id hp))

end

theorem mem_neck_of_rad {x : V 3} (hx : rad x ∈ Icc 0.8 0.9) : x ∈ neck :=
  ⟨lt_of_lt_of_le (by norm_num) hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩

theorem integrable_flux {v : Data} (h : ContDiffOn ℝ 1 v neck) :
    Integrable (fun x => deriv step (rad x) • boundary v x) :=
  step_ok.integrable fun _ hx =>
    (contDiffAt_boundary (l := 0)
      (by simpa using h.contDiffAt (isOpen_neck.mem_nhds (mem_neck_of_rad hx)))
      (fun he => by rw [he, rad_zero] at hx; norm_num at hx)).continuousAt

theorem test_zero (x : V 3) : test x 0 = 0 := by
  simp [test]

theorem test_add (x : V 3) (u v : Mono) :
    test x (u + v) = test x u + test x v := by
  simp [test, add_smul]

theorem test_smul (x : V 3) (c : ℝ) (u : Mono) :
    test x (c • u) = c • test x u := by
  simp [test, mul_smul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed
