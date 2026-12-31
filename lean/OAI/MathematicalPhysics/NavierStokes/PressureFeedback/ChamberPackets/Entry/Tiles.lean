module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Moves
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Lens
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.PacketAlgebra
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Furnace.Grid
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FlatCoordinates
import OAI.Analysis.VectorCalculus.RayIntegrals

/-!
# Tiling the spectrum

Part of spectral transfer at entry (Paper III RN.d3).
Glue waves on unit horizontal cylinders into packets.
Here:

* `stamp`: a small fixed grid tile with the core cutoff applied;
* pixel QC of phases under a slope test;
* `Tone`: a single wave on a tile. Aligned injection into
  angular modes (angular frequency is given as part of the tone);
  `Tuned` requires tiny slopes on the relevant tile.

Alignment test and packet synthesis in `Spectrum`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Entry

open VortexLayer Set Function Filter
open scoped FastNormed FastVector FastPacket ContDiff RealInnerProductSpace Real
open Furnace.Grid

variable {p : CostBounds} {c : Camera p} {l : Lens}

/-! ## Tiles

Pull a fixed partition in the horizontal plane back along the affine
part of the sample; this localizes the true sample too (since its
horizontal packet displacement is small).
-/

/-- Mask and tile, centered at `a` (split labels). -/
def stamp (l : Lens) (c : Camera p) (a : R2) (x : R3) : ℝ :=
  c.C.cut 155 x *
    (cell (16 * l.origin x 0 - 16 * a 0) * cell (16 * l.origin x 1 - 16 * a 1))

lemma mask_level : (155 : ℝ) ∈ levels := ⟨by norm_num, by norm_num⟩

lemma stamp_bound (hc : c.Ok) (a x) : |stamp l c a x| ≤ 1 := by
  have h := hc.C.mem mask_level x
  rw [stamp, abs_mul, abs_mul, abs_of_nonneg h.1]
  exact ProductBound.le_one h.2
    (by positivity) (ProductBound.le_one (cell_ok.le _) (abs_nonneg _) (cell_ok.le _))

section
variable [p.Ready]

lemma mask_supp (hc : c.Ok) :
    support (c.C.cut 155) ⊆ c.C 160 :=
  hc.C.support mask_level (p.tick_room (by norm_num))

lemma stamp_active (hc : c.Ok) {a x} (h : stamp l c a x ≠ 0) :
    x ∈ c.C 160 ∧ dist (l.origin x) a ≤ 1 / 4 := by
  obtain ⟨hm, hc'⟩ := mul_ne_zero_iff.mp h
  obtain ⟨h₀, h₁⟩ := mul_ne_zero_iff.mp hc'
  refine ⟨mask_supp hc hm, ?_⟩
  rw [dist_eq_norm]
  refine (norm_le_dim_mul (1 / 16) ?_).trans (by norm_num)
  intro i
  have hd : cell (16 * l.origin x i - 16 * a i) ≠ 0 := by fin_cases i <;> assumption
  have h := cell_small hd
  rw [← mul_sub, abs_mul] at h
  change |l.origin x i - a i| ≤ _
  norm_num at h; linarith

lemma stamp_partition (hc : c.Ok) (hl : l.Frame c) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → R2),
      (Fintype.card ι : ℝ) ≤ p.a 862 ∧ ∀ x, ∑ i, stamp l c (a i) x = c.C.cut 155 x := by
  obtain ⟨N, r, hN, cover⟩ := centersOn (M := 16) (by norm_num) 0 (p.a 861) (by spend [])
  refine ⟨Fin N × Fin N, inferInstance, fun i => !₂[r i.1, r i.2], ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    spend [hN, Nat.cast_nonneg (α := ℝ) N]
  intro x
  simp_rw [stamp, ← Finset.mul_sum]
  by_cases hm : c.C.cut 155 x = 0
  · rw [hm, zero_mul]
  have hx := (hl.size x (hc.C.mono (by norm_num) (mask_supp hc hm))).2.1
  have h j : ∑ i, cell (16 * l.origin x j - 16 * r i) = 1 := by
    simp_rw [← mul_sub]
    exact cover _ (by rw [sub_zero]; exact (PiLp.norm_apply_le _ j).trans hx)
  simp [-Finset.univ_eq_empty, Fintype.sum_prod_type, ← Finset.mul_sum, h]

end

/-! ## The phase calculus

Work at one pixel. This avoids Hölder accounting in all the high-order QC
operations; to glue later we just sacrifice a little fixed order.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Gen → World}
  {A : ℝ} {x : R3}

/-- QC test at a point; strings of generator directions on field plus angles. -/
abbrev Pixel (p : CostBounds) (g : Gen → World) (x : R3) (f : World → E) (A : ℝ) :=
  QC p 400 p.T g f {x} univ A

private lemma pixel_base {f : R3 → E} (h : JetBoundAt 400 1 p.V⁻¹ f x A) :
    EOn p 400 f {x} A := by
  refine ⟨by rintro _ rfl; exact h, ?_⟩
  rintro _ _ rfl _ rfl
  simp_rw [sub_self]
  have ha := h.nonneg
  exact JetBoundAt.zero.weaken (by positivity)

abbrev coor {n : ℕ} (j : Fin n) : V n →L[ℝ] ℝ := EuclideanSpace.proj j

lemma coor_norm {n : ℕ} (j : Fin n) : ‖coor j‖ ≤ 1 := norm_euc_proj_le _

lemma pixel_vertical (u : Fin c.lanes) {f : ℝ → E} (sf : ContDiff ℝ ∞ f)
    (hf : JetBoundAt 400 1 p.V⁻¹ (fun y : R3 => f (y 2)) x A) :
    Pixel p (c.gen u) x (fun v => f (v.1 2)) A :=
  QC.of_spatial (coor 2) (Camera.gen_vertical u) sf (pixel_base hf)

/-- A phase varying very little along generators (measured in pixel QC). -/
structure Slow (p : CostBounds) (g : Gen → World) (x : R3) (θ : World → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  high (b : Ang) : jetSeminorm 400 1 p.V⁻¹ (slice θ b) x ≤ (p.a 700.01)⁻¹
  rate (j) : Pixel p g x (gdir (g j) θ) (p.a 700.02)⁻¹

section
variable [p.Ready]

/-- Iterate by peeling one generator since its hit on θ supplies a tiny factor. -/
lemma Slow.compose {θ : World → ℝ} (h : Slow p g x θ) {n : ℕ} (hn : n ≤ p.T)
    {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f)
    (hf : ∀ y, JetBoundAt (400 + n) 1 (p.a 700.01)⁻¹ f y A) :
    QC p 400 n g (f ∘ θ) {x} univ A := by
  induction n using Nat.strong_induction_on generalizing f A with
  | h n ih =>
    apply QC.of_gdir (hf 0).nonneg (sf.comp h.smooth)
    · intro b _
      apply pixel_base
      exact ((hf _).order (by omega)).comp'
        ((smooth_slice h.smooth b).of_le (nat_le_infty _)).contDiffAt (h.high b)
    intro m hm j
    have e : gdir (g j) (f ∘ θ) = fun v => gdir (g j) θ v • (gdir 1 f ∘ θ) v := by
      funext v
      rw [comp_apply, gdir, gdir, gdir,
        fderiv_comp _ (sf.differentiable (by simp) _) (h.smooth.differentiable (by simp) _),
        ContinuousLinearMap.comp_apply, ← map_smul, smul_eq_mul, mul_one]
    rw [e]
    have mp : m ≤ p.T := by omega
    have hv := ih m hm mp (smooth_gdir 1 sf)
      (fun y => ((hf y).order (by omega)).dir (by spend []) _)
    apply (((h.rate j).depth mp).smul hv).weaken
    simp only [max_self, Real.rpow_one, norm_one, Nat.cast_add, Nat.cast_ofNat]
    spend [show (m : ℝ) ≤ p.T from Nat.cast_le.mpr mp, (hf 0).nonneg]

lemma Slow.cos {θ : World → ℝ} (h : Slow p g x θ) :
    Pixel p g x (Real.cos ∘ θ) 3 :=
  h.compose le_rfl Real.contDiff_cos (fun _ => jetAt_cos.shrink (by spend []))

lemma Slow.cell {θ : World → ℝ} (h : Slow p g x θ) :
    Pixel p g x (cell ∘ θ) 72 :=
  h.compose le_rfl cell_ok.smooth
    (fun y => ((cell_ok.jet _ y trivial).lower 1).shrink (by push_cast; spend []))

end

/-- Glue pixel bounds, sacrificing some of the fixed order to get Hölder too.
Support formulation to apply this directly to masked functions.
Any successful pixel test already includes smoothness. -/
lemma ultra_pixels [p.Ready] {f : World → E} {s}
    (ha : 0 ≤ A) (hs : IsClosed s) (hf : Lives f s)
    (hp : ∀ x ∈ s, ∀ z, x ∈ strip p z → Pixel p (c.gen (c.lane z)) x f A) :
    Ultra c 390 f (392 * A) := by
  have off (v : World) (hv : v.1 ∉ s) : f =ᶠ[nhds v] 0 :=
    (continuous_fst.continuousAt.eventually (hs.isOpen_compl.mem_nhds hv)).mono
      fun y hy => hf _ hy y.2
  have sf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun v => by
    by_cases hv : v.1 ∈ s
    · exact (hp _ hv _ (mem_strip_center p.V_pos _)).smooth.contDiffAt
    exact contDiffAt_const.congr_of_eventuallyEq (off v hv)
  refine fun z => ⟨by positivity, sf, fun l hl b hb => ?_⟩
  rw [mul_left_comm, show (392 : ℝ) = (390 : ℕ) + (2 : ℝ) by norm_num]
  apply JetBoundOn.holder _ (convex_strip ..) ⟨by norm_num, by norm_num⟩ (by spend [])
  intro x hx
  have q : Pixel p (c.gen (c.lane z)) x f A := by
    by_cases h : x ∈ s
    · exact hp x h z hx
    exact (QC.zero.weaken ha).congr sf (by rintro y rfl a _; exact off _ h)
  exact ((q.bound l hl b hb).jetOn x rfl).order (by decide)

/-! ### Horizontal phases -/

variable (l) (F : R2 →L[ℝ] ℝ) (M : Ang →L[ℝ] ℝ)

def θ (α : ℝ) (v : World) : ℝ := F (l.origin v.1) + (M v.2 + α)
def slope (w : World) (z : ℝ) : ℝ := F (l.L z (hor w.1)) + M w.2

variable {l}

lemma origin_smooth (h : l.Frame c) : ContDiff ℝ ∞ l.origin :=
  ((h.L.comp (coor 2).contDiff).clm_apply hor.contDiff).add (h.a.comp (coor 2).contDiff)

lemma θ_smooth (h : l.Frame c) (α) : ContDiff ℝ ∞ (θ l F M α) :=
  (F.contDiff.comp ((origin_smooth h).comp contDiff_fst)).add
    ((M.contDiff.comp contDiff_snd).add contDiff_const)

section
variable [p.Ready]

/-- A moderate cost for spatial jets on the frame scale gives a tiny
cost on the pixel scale for the homogeneous jets — allowing arbitrary
constant offsets (the angular part on a slice). -/
private lemma tiny_high {f : R3 → ℝ}
    (hf : JetBoundAt 400 1 (p.V ^ (-0.2 : ℝ)) f x A)
    (a : ℝ) (h : A ≤ p.V ^ (0.3 : ℝ)) :
    jetSeminorm 400 1 p.V⁻¹ (fun y => f y + a) x ≤ (p.a 710)⁻¹ := by
  rw [jetSeminorm_add_const hf.smooth]
  exact (hf.taper (by spend []) (by spend [])).trans (by spend [h])

private lemma gen_hor (u : Fin c.lanes) (j) : ‖hor (c.gen u j).1‖ ≤ p.rx :=
  (norm_hor_le _).trans (c.gen_horiz u j)

/-- Slope criterion: along a generator (horizontal or angular), a
phase of this form has a rate depending only on height. Hence the
`Pixel` test on this rate boils down to just spatial jets, the only
delicate one being the value (assumed). -/
lemma slow (h : l.Frame c) (hx : x ∈ c.C 200) (hF : ‖F‖ ≤ p.a 864)
    (u : Fin c.lanes)
    (hw : ∀ j, |slope l F M (c.gen u j) (x 2)| ≤ (p.a 700.03)⁻¹)
    (α) :
    Slow p (c.gen u) x (θ l F M α) := by
  have hh := h.tall x hx
  have hz : ‖coor (2 : Fin 3)‖ * p.V ^ (-0.2 : ℝ) ≤ p.V ^ (-0.2 : ℝ) := by
    spend [coor_norm (2 : Fin 3)]
  have hl := JetBoundAt.precomp (coor 2) (z := x) hh.1 hz
  refine ⟨θ_smooth F M h _, fun b => ?_, fun j => ?_⟩
  · have ha := JetBoundAt.precomp (coor 2) (z := x) hh.2 hz
    have hj := ((hl.clm_apply (.clm hor)).add ha).map F
    exact (tiny_high hj (M b + α) (by
      spend [hF, (h.size _ hx).1, norm_hor_le x, norm_hor_le_one])).trans (by spend [])
  -- For the rate, identify the generator derivative exactly
  -- by affinity along that line.
  let w := c.gen u j
  have e : gdir w (θ l F M α) = fun v => slope l F M w (v.1 2) := by
    funext v
    apply (((θ_smooth F M h α).differentiable (by simp) v).hasFDerivAt.hasLineDerivAt w).unique
    refine (hasDerivAt_add_smul (0 : ℝ) (θ l F M α v) _).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    simp [θ, Lens.origin, slope, show w.1 2 = 0 from Camera.gen_vertical u j]; ring
  rw [e]
  have sm : ContDiff ℝ ∞ (slope l F M w) :=
    (F.contDiff.comp (h.L.clm_apply contDiff_const)).add contDiff_const
  apply pixel_vertical u sm
  refine ⟨((sm.comp (coor 2).contDiff).of_le (nat_le_infty _)).contDiffAt, ?_⟩
  have hj := (hl.clm_apply (.const (hor w.1))).map F
  rw [jetNorm_eq]
  exact (add_le_add (hw j)
    (tiny_high hj (M w.2) (by spend [hF, gen_hor u j]))).trans (by spend [])

/-- Tile transitions use the slope criterion, with no need for phase
cancellation: these transitions themselves operate on low base frequencies. -/
lemma pixel_stamp (hc : c.Ok) (h : l.Frame c) (hx : x ∈ c.C 200)
    {z} (hz : x ∈ strip p z) (a : R2) :
    Pixel p (c.gen (c.lane z)) x (fun v => stamp l c a v.1) (p.a 817) := by
  let u := c.lane z
  have hs (j : Fin 2) :
      Pixel p (c.gen u) x (fun v => cell (16 * l.origin v.1 j - 16 * a j)) 72 := by
    let F := (16 : ℝ) • coor j
    have hF : ‖F‖ ≤ 16 := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (coor_norm _) (by positivity)).trans (by norm_num)
    have hw (i) : |slope l F 0 (c.gen u i) (x 2)| ≤ (p.a 700.03)⁻¹ := by
      rw [slope, zero_apply, add_zero]
      apply (F.le_opNorm _).trans
      apply (mul_le_mul_of_nonneg_right hF (norm_nonneg _)).trans
      spend [(l.L (x 2)).le_opNorm (hor (c.gen u i).1), gen_hor u i, h.lip _ hx]
    have s := slow F 0 h hx (hF.trans (by spend [])) u hw (-(16 * a j))
    simpa only [Function.comp_def, θ, zero_apply, zero_add, sub_eq_add_neg] using! s.cell
  have m := (hc.C.ultra mask_level z).subset (singleton_subset_iff.mpr hz) Subset.rfl
  exact (m.smul ((hs 0).smul (hs 1))).weaken (by spend [])

end

/-! ## A tone on a tile -/

/-- A tone over one tile, with angular multi-index. -/
structure Tone where
  a : R2
  ξ : R2
  n : AngIdx → ℤ

namespace Tone

variable (q : Tone)

def freq := innerSL ℝ q.ξ

lemma freq_eq (x) : q.freq x = ⟪q.ξ, x⟫ := rfl

def ang : Ang →L[ℝ] ℝ :=
  (2 * π) • ∑ i, (q.n i : ℝ) • ContinuousLinearMap.proj i

lemma ang_eq (b) : q.ang b = 2 * π * ∑ i, (q.n i : ℝ) * b i := by
  simp [ang]

lemma ang_single (j t) : q.ang (Pi.single j t) = 2 * π * ((q.n j : ℝ) * t) := by
  simp [ang_eq, Pi.single_apply]

def m : ℕ := (q.n probe).natAbs

/-- Oscillatory packet before inserting displacement. -/
def osc (l : Lens) (c : Camera p) (α : ℝ) (v : World) : ℝ :=
  stamp l c q.a v.1 * Real.cos (θ l q.freq q.ang α v)

lemma cyclic (α) : Cyclic (q.osc l c α) := by
  rintro x b b' h
  choose d hd using h
  let D : ℤ := ∑ i, q.n i * d i
  have e : q.ang b = q.ang b' + D * (2 * π) := by
    simp only [ang_eq, hd, mul_add, Finset.sum_add_distrib]
    unfold D
    push_cast
    ring
  simp [osc, θ, e, add_right_comm _ ((D : ℝ) * (2 * π)) α, ← add_assoc]

lemma even (α s v) :
    q.osc l c α (probeShift s v) + q.osc l c α (probeShift (-s) v) =
      2 * cosine q.m s * q.osc l c α v := by
  let r := 2 * π * ((q.n probe : ℝ) * s)
  have e : cosine q.m s = Real.cos r := by
    simp only [cosine, m, Nat.cast_natAbs, Int.cast_abs, r]
    cases le_total 0 (q.n probe : ℝ) with
    | inl h => rw [abs_of_nonneg h]; congr 1; ring
    | inr h => rw [abs_of_nonpos h, ← Real.cos_neg]; congr 1; ring
  rw [e]
  have d (t) :
      θ l q.freq q.ang α (probeShift t v) =
      θ l q.freq q.ang α v + 2 * π * ((q.n probe : ℝ) * t) := by
    simp [θ, probeShift, ang_single]; ring
  unfold osc
  rw [d, d, mul_neg, mul_neg, ← sub_eq_add_neg]
  rw [Real.cos_add, Real.cos_sub]
  simp only [probeShift, r]; ring

lemma wave {α} (h : Continuous (q.osc l c α)) : Waveform q.m (q.osc l c α) := by
  apply (mode_self_iff q.m h (q.cyclic _)).mp
  rw [mode_eq_of_even q.m h (q.cyclic _) (q.even _), ite_eq_left rfl]

/-- Closed region needed for tuning, horizontally inside the tile cylinder
even after inserting displacement. -/
def footprint (l : Lens) (c : Camera p) :=
  c.C 160 ∩ {x | dist (l.origin x) q.a ≤ 1 / 4}

/-- Slope condition throughout the footprint. -/
structure Tuned (l : Lens) (c : Camera p) : Prop where
  size : ‖q.freq‖ ≤ p.a 861.1
  lane : ∀ x ∈ q.footprint l c,
    (x ∉ c.W 100 → q.ang = 0) ∧
    ∀ z, x ∈ strip p z → ∀ j,
      |slope l q.freq q.ang (c.gen (c.lane z) j) (x 2)| ≤ (p.a 700.03)⁻¹

variable [p.Ready]

lemma lives (hc : c.Ok) (α) : Lives (q.osc l c α) (q.footprint l c) := by
  intro x hx b
  have e : stamp l c q.a x = 0 := by_contra fun h => hx (stamp_active hc h)
  simp [osc, e]

variable {q}

lemma Tuned.zone (h : q.Tuned l c) (hc : c.Ok) (α) : Zoned (q.osc l c α) (c.W 100) := by
  intro x hx b b'
  by_cases e : stamp l c q.a x = 0
  · simp [osc, e]
  · simp [osc, θ, (h.lane _ (stamp_active hc e)).1 hx]

/-- A single tuned wave meets the ultra-high QC budget. The probe mode
itself is exact (`wave`), so packet pricing reduces to this. -/
lemma Tuned.ultra (h : q.Tuned l c) (hc : c.Ok) (hl : l.Frame c) (α) :
    Ultra c 390 (q.osc l c α) (p.a 819) := by
  have hs : IsClosed (q.footprint l c) := (hc.C.closed _).inter
    (isClosed_le ((origin_smooth hl).continuous.dist continuous_const) continuous_const)
  refine (ultra_pixels (A := p.a 818) (by spend []) hs (q.lives hc _) ?_).weaken (by spend [])
  intro x hx z hz
  have hu : x ∈ c.C 200 := hc.C.mono (by norm_num) hx.1
  have f := slow q.freq q.ang hl hu (by spend [h.size]) _ ((h.lane _ hx).2 z hz) α
  exact ((pixel_stamp hc hl hu hz q.a).smul f.cos).weaken (by spend [])

end Tone
end PressureFeedback.ChamberPackets.Entry

end

end OAI.MathematicalPhysics.NavierStokes
