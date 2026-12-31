module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.EvalDefinition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.SyntheticAxisAndKernel
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Memory
public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Closed
import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Set Filter Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Lens

/-- Sub-cell longitude increment (besides the grid offset). -/
def subcell (j : Lens) (s : Single) (a : Hyper ℕ) (τ : 𝓡) :=
  j.rho s a * (s.len a)⁻¹ * τ

/-- Level phases contributed by the grid offset. -/
def gridPhase (s : Single) (a : Hyper ℕ) (z : 𝓡) (t : Hyper ℕ) :=
  s.len (min t a) * z

/-- Geometric prefactor with grid counting measure normalized. -/
def factor (j : Lens) (s : Single) :=
  j.d ^ 2 / s.size j.b ^ 3

/-- Hyperfinite grid averaging on the circle. -/
def grid {X : Type} {X₀} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (n : Hyper ℕ) (f : 𝓡 → X) : X :=
  n.colNat⁻¹ • n.range.sum (fun k => f (k.colNat / n.colNat))

end Lens

namespace Memory

/-- Mask scalar applied at a depth. -/
def showLevel (μ : Mask) (a : Hyper ℕ) : 𝓡 := by
  classical
  exact if (Asymptotic.Hyper.hides μ) a then 0 else 1

variable (M : Memory)

def nearLens (i : Hyper ℕ) := Lens.near (M.P.R * M.s.wid i)

section

variable (μ : Mask) (v : Visit) (bro obs src sub0 : Bool)
variable (j : Lens) (f : AsymptoticVector3 → AsymptoticVector3) (p : AsymptoticVector3)

/-- Difference of source values (only subtracting in compensated shells). -/
def sample (j : Lens) (sub0 : Bool)
    (f : AsymptoticVector3 → AsymptoticVector3) (p : AsymptoticVector3)
    (s : 𝓡) (h : AsymptoticVector2) : AsymptoticVector3 :=
  f (p + mk3 (j.r • h) s) - if sub0 then f p else 0

/-- Integrand of a ray. -/
def pixel (τ z : 𝓡) (h : AsymptoticVector2) : AsymptoticVector3 :=
  M.kernel μ (v.atZ M.s (p 2)) bro obs src j (Lens.gridPhase M.s v.depth z)
    (hor p) h τ *ᵥ sample j sub0 f p (z + j.subcell M.s v.depth τ) h

/-- Integrate in the horizontal offset. -/
def ray (τ z : 𝓡) : AsymptoticVector3 :=
  spaceIntegral (M.pixel μ v bro obs src sub0 j f p τ z)

def cycle (τ : 𝓡) : AsymptoticVector3 :=
  Lens.grid (M.s.m.ipow j.b) (M.ray μ v bro obs src sub0 j f p τ)

/-- Contribution of one shell. -/
def shell : AsymptoticVector3 :=
  j.factor M.s • intervalIntegral (-(M.P.span bro)) (M.P.span bro)
    (M.cycle μ v bro obs src sub0 j f p)

/-- Summand sequence of far contribution. -/
def farSeq (k : Hyper ℕ) : AsymptoticVector3 :=
  showLevel μ (k + 1) • M.shell μ v false obs obs false (Lens.far M.P (k + 1)) f p

/-- Summand sequence of near contribution, beginning at `start`. -/
def nearSeq (start k : Hyper ℕ) : AsymptoticVector3 :=
  M.shell μ v false obs obs sub0 (M.nearLens (start + k)) f p

end

section

variable (μ : Mask) (v : Visit) (f : Bool → AsymptoticVector3 → AsymptoticVector3)
  (obs : Bool) (p : AsymptoticVector3)

def broad : AsymptoticVector3 :=
  ∑ src : Bool, M.shell μ v true obs src false (Lens.broad M.P v.depth) (f src) p

def far : AsymptoticVector3 :=
  v.depth.range.sum (M.farSeq μ v obs (f obs) p)

def near (sub0 : Bool) (start count : Hyper ℕ) : AsymptoticVector3 :=
  count.range.sum (M.nearSeq μ v obs sub0 (f obs) p start)

end

variable (stride : Hyper ℕ)

/-- Truncated shell projection. -/
def part (μ : Mask) (v : Visit) (n : ℕ) (f : Bool → AsymptoticVector3 → AsymptoticVector3)
    (obs : Bool) (p : AsymptoticVector3) : AsymptoticVector3 :=
  f obs p +
  M.broad μ v f obs p +
  M.far μ v f obs p +
  M.near μ v f obs p false 0 stride +
  M.near μ v f obs p true stride (n * stride)

/-- Projection channel. -/
def project (μ : Mask) (v : Visit) (f : Bool → AsymptoticVector3 → AsymptoticVector3)
    (obs : Bool) (p : AsymptoticVector3) : AsymptoticVector3 :=
  limUnder atTop (fun n => M.part stride μ v n f obs p)

/-- Scene obtained by addressing a masked visit. -/
def scene (base : 𝓡) (μ : Mask) (v : Visit) : Scene where
  A := M.A base μ v
  B := M.B base μ v
  h := M.h base v.depth
  P := M.project stride μ v
  gate := showLevel μ v.depth

/-- Admissible stride for near shells. -/
structure Steps : Prop where
  fits : M.s.fits stride
  small : ‖M.s.wid stride‖ < 1

theorem exists_steps : ∃ stride, M.Steps stride := by
  obtain ⟨stride, fit, small⟩ := M.s.exists_stride
  exact ⟨stride, fit, small⟩

end Memory

/-! ## Elementary lens, grid and mask lemmas -/

open scoped Asymptotic.Hyper

variable {P : Profile} {bro : Bool}

namespace Profile.Good

theorem span_pos (h : P.Good) (bro) : 0 < P.span bro := by
  cases bro
  · exact h.box_pos
  · exact inv_pos.mpr (mul_pos zero_lt_two h.U_pos)

theorem norm_span (h : P.Good) (bro) : ‖P.span bro‖ = 1 := by
  cases bro
  · exact h.box_norm
  · change ‖(2 * P.U)⁻¹‖ = _
    rw [norm_inv, norm_mul, h.U_norm, norm_ofNat_col, mul_one, inv_one]

theorem norm_diam_span (h : P.Good) (bro) :
    ‖P.span bro - -P.span bro‖ = 1 := by
  rw [sub_neg_eq_add, ← two_mul, norm_mul, h.norm_span, norm_ofNat_col, mul_one]

theorem norm_le_of_mem_span (h : P.Good) {τ} (ht : τ ∈ uIcc (-P.span bro) (P.span bro)) :
    ‖τ‖ ≤ 1 := by
  rw [uIcc_of_le (neg_le_self (h.span_pos bro).le)] at ht
  exact (norm_le_norm_of_abs_le_abs ((abs_le.mpr ht).trans (le_abs_self _))).trans
    (h.norm_span bro).le

end Profile.Good

variable {s : Single} {a b : Hyper ℕ} {M : Memory}
variable {I : Type} {I₀} [Model I I₀] {S : Set I}

namespace Lens

theorem broad_fits (P a) : (broad P a).Fits P true a :=
  ⟨le_rfl, zero_le_one, le_rfl, fun _ => rfl, .inr (.inl rfl), fun _ => rfl⟩

theorem far_fits (P) (le : b ≤ a) : (far P b).Fits P false a :=
  ⟨le, zero_le_one, le_rfl, fun _ => rfl, .inr (.inr rfl), by simp⟩

theorem near_fits (P a) {r} (hn : 0 ≤ r) (hl : r ≤ 1) :
    (near r).Fits P false a :=
  ⟨zero_le, hn, hl, fun h => (lt_irrefl _ h).elim, .inl rfl, by simp⟩

namespace Fits

variable {j : Lens} (hj : j.Fits P bro a)

include hj

theorem fit (ha : s.fits a) : s.fits j.b := ha.mono hj.le

theorem d_pos (h : P.Good) : 0 < j.d := by
  rcases hj.d_mem with h' | h' | h'
  · rw [h']; exact zero_lt_one
  · rw [h']; exact inv_pos.mpr h.U_pos
  · rw [mem_singleton_iff] at h'
    rw [h']
    exact inv_pos.mpr h.R_pos

theorem d_norm (h : P.Good) : ‖j.d‖ = 1 := by
  rcases hj.d_mem with h' | h' | h'
  · rw [h', norm_one]
  · rw [h', norm_inv, h.U_norm, inv_one]
  · rw [mem_singleton_iff.mp h', norm_inv, h.R_norm, inv_one]

theorem r_le : ‖j.r‖ ≤ 1 :=
  (norm_mono hj.nonneg hj.le_one).trans norm_one.le

theorem rho_pos (h : P.Good) (ha : s.fits a) (hr : 0 < j.r) : 0 < j.rho s a :=
  mul_pos (mul_pos hr (inv_pos.mpr (hj.d_pos h))) (s.wid_pos (ha.sub _))

theorem rho_le (h : P.Good) (s : Single) : ‖j.rho s a‖ ≤ ‖j.r‖ := by
  rw [rho, norm_mul, norm_mul, norm_inv, hj.d_norm h, inv_one, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (s.norm_wid_le _)

theorem subcell_le (h : P.Good) (ha : s.fits a) {τ} (ht : ‖τ‖ ≤ 1) :
    ‖j.subcell s a τ‖ ≤ ‖j.r‖ := by
  rw [subcell, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ht).trans (le_trans ?_ (hj.rho_le h s))
  rw [norm_mul, norm_inv]
  exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ (s.norm_len_ge ha))

theorem norm_factor (h : P.Good) (ha : s.fits a) : ‖j.factor s‖ = 1 := by
  rw [factor, norm_div, norm_pow, norm_pow, hj.d_norm h, s.norm_size (hj.fit ha),
    one_pow, one_pow, div_one]

end Fits

theorem ni_broad (P) : NearlyInternal (broad P) :=
  NearlyInternalOn.id.prod (.const _)

theorem ni_far (P) : NearlyInternal (far P) :=
  NearlyInternalOn.id.prod (.const _)

theorem ni_near : NearlyInternal near :=
  (NearlyInternalOn.const _).prod (NearlyInternalOn.id.prod (.const _))

theorem ni_rho (s : Single) {j : I → Lens} (hj : NearlyInternalOn j S) {a} (ha : NearlyInternalOn a S)
    (hd : ∀ i ∈ S, (j i).d ≠ 0) :
    NearlyInternalOn (fun i => (j i).rho s (a i)) S := by
  have hb : NearlyInternalOn (fun i => a i - (j i).b) S := by
    ni_hyper
    · exact ha
    · exact hj.fst
  exact (hj.snd.fst.mul (hj.snd.snd.inv hd)).mul
    (s.ni_wid.after hb)

theorem ni_subcell {j : I → Lens} (hj : NearlyInternalOn j S) {a} (ha : NearlyInternalOn a S)
    (fit : ∀ i ∈ S, s.fits (a i)) (hd : ∀ i ∈ S, (j i).d ≠ 0)
    {τ} (ht : NearlyInternalOn τ S) :
    NearlyInternalOn (fun i => (j i).subcell s (a i) (τ i)) S :=
  ((ni_rho s hj ha hd).mul ((s.ni_len.comp ha (fun i hi => fit i hi)).inv
    (fun i hi => (s.len_pos (fit i hi)).ne'))).mul ht

theorem ni_factor {j : I → Lens} (hj : NearlyInternalOn j S) (fit : ∀ i ∈ S, s.fits (j i).b) :
    NearlyInternalOn (fun i => (j i).factor s) S :=
  (hj.snd.snd.pow _).div ((s.ni_size.comp hj.fst (fun i hi => fit i hi)).pow _)
    (fun i hi => pow_ne_zero _ (s.size_pos (fit i hi)).ne')

theorem ni_gridPhase {a} (ha : NearlyInternalOn a S) (fit : ∀ i ∈ S, s.fits (a i))
    {z} (hz : NearlyInternalOn z S) {t} (ht : NearlyInternalOn t S) :
    NearlyInternalOn (fun i => gridPhase s (a i) (z i) (t i)) S := by
  have hm : NearlyInternalOn (fun i => min (t i) (a i)) S := by
    ni_hyper
    · exact ht
    · exact ha
  exact (s.ni_len.comp hm (fun i hi => (fit i hi).mono (min_le_right _ _))).mul hz

/-! ## Grid averaging -/

variable {X : Type} {X₀} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {n : Hyper ℕ}

theorem ni_gridNodes (hn : n.Poly) :
    NearlyInternalOn (fun k => k.colNat / n.colNat) n.range.carrier := by
  simp_rw [div_eq_mul_inv]
  exact (NearlyInternalOn.colNat NearlyInternalOn.id fun k hk => hn.mono
    (Hyper.mem_range.mp hk).le).mul (.const _)

variable [ModelVectorSpace X X₀]

theorem norm_grid {f : 𝓡 → X} (hn : n.Poly) (ne : n.colNat ≠ 0) (hf : NearlyInternal f)
    {A} (hb : ∀ k : Hyper ℕ, k < n → ‖f (k.colNat / n.colNat)‖ ≤ A) :
    ‖grid n f‖ ≤ A := by
  have h := Hyper.norm_sum_le hn.card_range (hf.after (ni_gridNodes hn))
    (fun k hk => hb k (Hyper.mem_range.mp hk))
  rw [Hyper.card_range] at h
  rw [grid, norm_smul, norm_inv]
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr ne)).mpr h

theorem grid_one (f : 𝓡 → X) : grid 1 f = f 0 := by
  rw [grid, Hyper.colNat_one, inv_one, one_smul]
  rw [Hyper.sum_range_one, Hyper.colNat_zero, div_one]

theorem ni_grid {n : I → Hyper ℕ} (hn : NearlyInternalOn n S) (hp : ∀ i ∈ S, (n i).Poly)
    (ne : ∀ i ∈ S, (n i).colNat ≠ 0)
    {f : I → 𝓡 → X} (hf : NearlyInternalOn (Function.uncurry f) (S ×ˢ univ)) :
    NearlyInternalOn (fun i => grid (n i) (f i)) S := by
  refine ((NearlyInternalOn.colNat hn hp).inv ne).smul
    (NearlyInternalOn.hyperSum_var (by ni_hyper; exact hn) (fun i hi => (hp i hi).card_range) ?_)
  have hnodes : NearlyInternalOn (fun p : I × Hyper ℕ => p.2.colNat / (n p.1).colNat)
      {p | p.1 ∈ S ∧ p.2 ∈ (n p.1).range} :=
    (NearlyInternalOn.colNat NearlyInternalOn.id.snd
      (fun p h => (hp p.1 h.1).mono (Hyper.mem_range.mp h.2).le)).div
      ((NearlyInternalOn.colNat hn hp).comp NearlyInternalOn.id.fst (fun _ h => h.1))
        (fun p h => ne p.1 h.1)
  exact hf.comp (NearlyInternalOn.id.fst.prod hnodes) (fun _ h => ⟨h.1, mem_univ _⟩)

end Lens

namespace Memory

theorem nearLens_pos (hM : M.Good) (hb : M.s.fits b) :
    0 < (M.nearLens b).r :=
  mul_pos hM.profile.R_pos (M.s.wid_pos hb)

theorem nearLens_fits (hM : M.Good) (b a) :
    (M.nearLens b).Fits M.P false a :=
  Lens.near_fits _ _ (mul_nonneg hM.profile.R_pos.le (M.s.wid_nonneg b))
    (ProductBound.le_one hM.profile.R_le (M.s.wid_nonneg b) (M.s.wid_le b))

theorem ni_nearLens (M : Memory) : NearlyInternal M.nearLens :=
  Lens.ni_near.after ((NearlyInternalOn.const _).mul M.s.ni_wid)

variable {μ : Mask}

theorem showLevel_hide (h : (Asymptotic.Hyper.hides μ) a) : showLevel μ a = 0 := by
  rw [showLevel, ite_eq_left h]

theorem showLevel_show (h : ¬ (Asymptotic.Hyper.hides μ) a) : showLevel μ a = 1 := by
  rw [showLevel, ite_eq_right h]

theorem showLevel_clear (a) : showLevel Mask.clear a = 1 :=
  showLevel_show (Mask.not_hides_clear a)

theorem norm_showLevel_le (μ a) : ‖showLevel μ a‖ ≤ 1 := by
  unfold showLevel
  split
  · rw [norm_zero]; exact zero_le_one
  · exact norm_one.le

theorem ni_showLevel {μ : I → Mask} (hm : NearlyInternalOn μ S) {a} (ha : NearlyInternalOn a S) :
    NearlyInternalOn (fun i => showLevel (μ i) (a i)) S := by
  classical
  have hc : NearlyInternalOn (fun i => Asymptotic.Hyper.hides (μ i) (a i)) S :=
    NearlyInternalOn.cut_eq (NearlyInternalOn.happ hm ha) (.const _)
  exact hc.ni_ite .mv (.const _) (.const _)

end Memory

theorem Visit.turn_atZ (v : Visit) (δ) (s : Single) (z) :
    (v.turn δ).atZ s z = (v.atZ s z).turn δ := by
  simp [Visit.atZ, Visit.turn, add_right_comm]

namespace Visit.Family

theorem const {v : Visit} (hv : NearlyInternal v.angle) : Family (fun _ => v) S :=
  ⟨.const _, hv.after NearlyInternalOn.id.snd, .const _⟩

theorem comp {J : Type} {J₀} [Model J J₀] {T : Set J}
    {v} (hv : Family v S) {g : J → I} (hg : NearlyInternalOn g T) (hm : MapsTo g T S) :
    Family (fun j => v (g j)) T :=
  ⟨hv.depth.comp hg hm,
   hv.angle.comp ((hg.comp NearlyInternalOn.id.fst (fun _ h => h.1)).prod NearlyInternalOn.id.snd)
     (fun _ h => ⟨hm h.1, mem_univ _⟩),
   hv.time.comp hg hm⟩

end Visit.Family
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
