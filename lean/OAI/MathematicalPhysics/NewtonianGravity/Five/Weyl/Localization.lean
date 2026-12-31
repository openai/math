module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Weyl.Op
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Lens

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Weyl

open MeasureTheory Filter Function Set Asymptotics
open scoped ContDiff Real RealInnerProductSpace ComplexConjugate Topology FastNormed FastWave

set_option maxSynthPendingDepth 3

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ## Near the diagonal -/

section
/-- Kernel for a compact amplitude in output, input, momentum order. -/
def nearKernel (g : E × E × E → ℂ) (h : ℝ) (z : E × E) : ℂ :=
  osc h (z.1-z.2) (fun p => g (z.1, z.2, p))

lemma rapid_near {g : E × E × E → ℂ} (hg : Nice g) :
    Rapid (fun (_ : Unit) h => nearKernel g h) :=
  rapid_osc (hg.comp (p := fun z : (E × E) × E => (z.1.1, z.1.2, z.2)) (by cd)
    (fun z => ((z.1, z.2.1), z.2.2)) (by fun_prop) (fun _ => rfl))
    (fun _ z => z) (by intro; cd)

variable {a : E × E → ℂ}

/-- Weyl operators may be replaced to any order by a kernel with a compact
double amplitude supported close to the phase support at both endpoints. -/
lemma exists_near (ha : Nice a) {O : Set (E × E)} (ho : IsOpen O) (hi : tsupport a ⊆ O) :
    ∃ g : E × E × E → ℂ, Nice g ∧
      (∀ x y p, (x, y, p) ∈ tsupport g → (x, p) ∈ O ∧ (y, p) ∈ O) ∧
      ∀ N : ℕ, ∃ C : ℝ, ∀ h, 0 < h →
        ‖kernelOp (nearKernel g h) - Op h a‖ ≤ C * h^N := by
  obtain ⟨c, hc, H⟩ := exists_margin ha.compact ho hi
  let m := fun z : E × E × E => ((mid z.1 z.2.1, z.2.2), z.1-z.2.1)
  let g := fun z => c (m z).2 * a (m z).1
  have dm : ContDiff ℝ ∞ m := by unfold m mid; cd
  let s := fun z : (E × E) × E => endpoints (0, z.1.1, z.2)
  have hg : Nice g := by
    refine (ha.sep hc.nice).comp dm (fun z => ((s z).2.1, (s z).2.2, z.1.2))
      (by unfold s endpoints; fun_prop) ?_
    rintro ⟨x, y, p⟩
    rw [show s (m (x, y, p)) = _ from endpoints_center (0, x, y)]
  have hs : tsupport g ⊆ m ⁻¹' (tsupport a ×ˢ tsupport c) := by
    refine closure_minimal ?_ (((isClosed_tsupport _).prod (isClosed_tsupport _)).preimage
      dm.continuous)
    intro z (hz : c (m z).2 * a (m z).1 ≠ 0)
    exact ⟨subset_tsupport a (right_ne_zero_of_mul hz), subset_tsupport c (left_ne_zero_of_mul hz)⟩
  refine ⟨g, hg, fun x y p hz => H x y p (hs hz).1 (hs hz).2, fun N => ?_⟩
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp hc.one
  have eq (_ : Unit) (h x y) (hxy : ‖x-y‖ < r) : nearKernel g h (x, y) = kernel h a (x, y) := by
    have h1 := he (show dist (x-y) 0 < r by rwa [dist_zero_right])
    simp only [nearKernel, kernel, g, m, h1, one_mul]
  obtain ⟨C, _, hb⟩ := (rapid_near hg).norm_sub (rapid_kernel ha) hr eq N
  exact ⟨C, hb ()⟩

/-! ### Asymptotic bounds and spatial cutoff removal -/

public section

variable {ι : Type} {l : Filter ι} {h : ι → ℝ}

lemma boundO {X : Type} [Norm X] {f : ι → X} {M : ℝ} (hf : ∀ᶠ i in l, ‖f i‖ ≤ M) :
    f =O[l] (fun _ => (1 : ℝ)) :=
  (isBigO_one_iff ℝ).mpr ⟨M, hf⟩

lemma powO {X : Type} [Norm X] {f : ι → X} {M : ℝ} {N : ℕ} (hh : ∀ᶠ i in l, 0 < h i)
    (hf : ∀ᶠ i in l, ‖f i‖ ≤ M * h i ^ N) : f =O[l] (fun i => h i ^ N) :=
  isBigO_iff.mpr ⟨M, (hh.and hf).mono fun i hi => by
    rw [Real.norm_of_nonneg (pow_nonneg hi.1.le N)]; exact hi.2⟩

section Comp
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ Z]
  {F : ι → Y →L[ℂ] Z} {G : ι → X →L[ℂ] Y} {k : ι → ℝ}

private lemma compO (hf : F =O[l] h) (hg : G =O[l] k) :
    (fun i => F i ∘L G i) =O[l] (fun i => h i * k i) :=
  IsBigO.trans (isBigO_of_le l fun i => ((F i).opNorm_comp_le (G i)).trans (Real.le_norm_self _))
    (hf.norm_left.mul hg.norm_left)

lemma preO (hf : F =O[l] h) (hg : G =O[l] (fun _ => (1 : ℝ))) :
    (fun i => F i ∘L G i) =O[l] h :=
  (compO hf hg).congr_right fun _ => mul_one _

lemma postO (hf : F =O[l] (fun _ => (1 : ℝ))) (hg : G =O[l] h) :
    (fun i => F i ∘L G i) =O[l] h :=
  (compO hf hg).congr_right fun _ => one_mul _

end Comp

lemma constO {X : Type} [Norm X] (x : X) :
    (fun _ => x) =O[l] (fun _ => (1 : ℝ)) :=
  boundO (.of_forall fun _ => le_refl _)

lemma opO (ha : Nice a) (hh : ∀ᶠ i in l, 0 < h i) :
    (fun i => Op (h i) a) =O[l] (fun _ => (1 : ℝ)) := by
  obtain ⟨_, h⟩ := norm_Op ha
  exact boundO (hh.mono fun i hi => h _ hi)

lemma localO (ha : Nice a) (hh : ∀ᶠ i in l, 0 < h i) (χ : E → ℝ) :
    (fun i => OpLocal (h i) a χ) =O[l] (fun _ => (1 : ℝ)) :=
  preO (constO _) (preO (opO ha hh) (constO _))

lemma local_sub (ha : Nice a) {χ : E → ℝ} (hx : Nice χ)
    (he : ∀ z ∈ tsupport a, ∀ᶠ x in 𝓝 z.1, χ x = 1)
    (hh : ∀ᶠ i in l, 0 < h i) (N : ℕ) :
    (fun i => OpLocal (h i) a χ - Op (h i) a) =O[l] (fun i => h i ^ N) := by
  obtain ⟨g, hg, hs, H⟩ := exists_near ha (O := Prod.fst ⁻¹' interior {x | χ x = 1})
    (isOpen_interior.preimage continuous_fst) (fun z hz => mem_interior_iff_mem_nhds.mpr (he z hz))
  obtain ⟨_, hC⟩ := H N
  let m := fun x => (χ x : ℂ)
  have hi : MemLp m ⊤ := hx.multLp
  have heq t (ht : 0 < t) :
      mult m ∘L kernelOp (nearKernel g t) ∘L mult m = kernelOp (nearKernel g t) := by
    refine kernelOp_cut ((rapid_near hg).isKernel () ht) hi (fun x y hxy => ?_)
    obtain ⟨p, hp⟩ := osc_ne hxy
    obtain ⟨hx', hy'⟩ := hs x y p (subset_tsupport g hp)
    have h1 (z) (hz : z ∈ interior {x | χ x = 1}) : m z = 1 :=
      Complex.ofReal_eq_one.mpr (interior_subset (s := {x | χ x = 1}) hz)
    exact ⟨h1 _ hx', h1 _ hy'⟩
  have ho : (fun i => kernelOp (nearKernel g (h i)) - Op (h i) a) =O[l] (fun i => h i ^ N) :=
    powO hh (hh.mono fun i hi => hC _ hi)
  have hm := constO (l := l) (mult m)
  refine ((postO hm (preO ho.symm hm)).add ho).congr' ?_ .rfl
  filter_upwards [hh] with i hi
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, heq _ hi, sub_add_sub_cancel]
  rfl

end
end

/-! ## Compact amplitudes in the lens packet representation

At bounded times, the packet transform of an oscillatory kernel is negligible
away from the projected support of the amplitude (in operator norm).

Write `(x,P)` for packet center and `y,y',p` for output, input, and momentum
variables of the kernel. Substituting `y = x + ρY` with `ρ = δ(1+t)`,
`δ = h^(1/3)`, `ω = h/ρ`, `σ = ±1`, we must bound integrals

`∫ exp(i/ω (⟨p-P,Y⟩ - σδ‖Y‖²/2)) a(Y) dY`.

If `p-P` is bounded away from zero, integration by parts against the linear
character pays a factor of `δ` each time: differentiating the quadratic
phase costs only `O(δ/ω)`. We obtain such a gap (even relative to the
size of `(x,P)`) away from projected support by compactness of the packet.
-/

open Lens

/-- The lens packet transform. -/
@[expose] public def packets (s : Side) (f : Profile E) (h t : ℝ) :
    Wave E →L[ℂ] Wave (E × E) :=
  Packet.transform h (f.win s h t)

namespace Localization

open Quadratic Metric

/-! ### Separation of momenta -/

variable {g : E × E × E → ℂ} {O : Set (E × E)}

def InBox (g : E × E × E → ℂ) (R : ℝ) : Prop :=
  ∀ y y' p, g (y, y', p) ≠ 0 → ‖y‖ ≤ R ∧ ‖y'‖ ≤ R ∧ ‖p‖ ≤ R

section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E]

lemma box (hg : HasCompactSupport g) : ∃ R, 1 ≤ R ∧ InBox g R := by
  obtain ⟨R, hR, h⟩ := hg.isCompact.isBounded.subset_closedBall_lt 1 0
  refine ⟨R, hR.le, fun y y' p hn => ?_⟩
  have ht := h (subset_tsupport g (show (y, y', p) ∈ Function.support g from hn))
  simpa only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] using ht

lemma separate (hg : HasCompactSupport g) (ho : IsOpen O)
    (hs : ∀ z ∈ tsupport g, (z.1, z.2.2) ∈ O) :
    ∃ r, 0 < r ∧ ∃ B, 0 ≤ B ∧
      ∀ z, z ∉ O → ∀ y y' p, g (y, y', p) ≠ 0 → dist y z.1 ≤ r →
        1 + ‖z‖ ≤ B * ‖p - z.2‖ := by
  have hc := hg.isCompact.image (continuous_fst.prodMk continuous_snd.snd)
  obtain ⟨r, hr, h⟩ := hc.exists_cthickening_subset_open ho (image_subset_iff.mpr hs)
  obtain ⟨R, hR, hb⟩ := box hg
  have hC : 0 ≤ 1 + R := add_nonneg zero_le_one (zero_le_one.trans hR)
  refine ⟨r, hr, (1 + R) / r + 1, by positivity, ?_⟩
  intro z hz y y' p hn hy
  have hd : r < dist (y, p) z := by
    rw [dist_comm]
    exact lt_of_not_ge fun hd => hz (h (mem_cthickening_of_dist_le z (y, p) r _
      ⟨(y, y', p), subset_tsupport g hn, rfl⟩ hd))
  rw [Prod.dist_eq] at hd
  have hp : r < dist p z.2 := (lt_max_iff.mp hd).resolve_left (not_lt_of_ge hy)
  have hu : ‖z‖ ≤ R + dist p z.2 := by
    rw [← dist_zero_left]
    refine (dist_triangle _ (y, p) _).trans (add_le_add ?_ ?_)
    · rw [dist_zero_left, Prod.norm_def]
      exact max_le (hb _ _ _ hn).1 (hb _ _ _ hn).2.2
    · rw [Prod.dist_eq]
      exact max_le (hy.trans hp.le) le_rfl
  refine (add_le_add le_rfl hu).trans ?_
  rw [← add_assoc, add_mul, one_mul, ← dist_eq_norm]
  exact add_le_add ((div_mul_cancel₀ (1+R) hr.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left hp.le (div_nonneg hC hr.le))) le_rfl

end

def amplitude (f : Profile E) (g : E × E × E → ℂ) (u : ℝ × E × E × E) (Y : E) : ℂ :=
  conj (f.val Y) * g (u.2.1 + u.1 • Y, u.2.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma amplitude_smooth (f : Profile E) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (Function.uncurry (amplitude f g)) := by
  unfold amplitude uncurry
  have hf : ContDiff ℝ ∞ (f.val : E → ℂ) := f.val.smooth'
  cd [hg, hf]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma amplitude_nonzero {f : Profile E} {u Y} (ha : amplitude f g u Y ≠ 0) :
    ‖Y‖ ≤ 1 ∧ g (u.2.1 + u.1 • Y, u.2.2) ≠ 0 := by
  unfold amplitude at ha
  exact ⟨le_of_not_gt (fun h => ha (by rw [f.property Y h, map_zero, zero_mul])),
    right_ne_zero_of_mul ha⟩

/-- Convert decay in the difference of momenta to decay in the (unbounded)
packet center `z`; if the amplitude contributes at all, its parameters
lie in a fixed compact set K and the gap applies. -/
lemma off_bound (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (ho : IsOpen O)
    (hs : ∀ z ∈ tsupport g, (z.1, z.2.2) ∈ O) (f : Profile E) (σ : ℝ) (k : ℕ) :
    ∃ r, 0 < r ∧ ∃ C, 0 ≤ C ∧
      ∀ ρ ∈ Icc 0 r, ∀ δ w, 0 < w → w ≤ δ →
        ∀ z, z ∉ O → ∀ y' p,
          (1 + ‖z‖) ^ k * ‖chirped σ δ w (p - z.2) (amplitude f g (ρ, z.1, y', p))‖ ≤
            C * δ ^ k := by
  obtain ⟨r, hr, B, hB, gap⟩ := separate hc ho hs
  let j (u : (ℝ × E) × E × E × E) := (u.1.1, u.2.1 - u.1.1 • u.1.2, u.2.2)
  have hj : Continuous j :=
    continuous_fst.fst.prodMk ((continuous_snd.fst.sub
      (continuous_fst.fst.smul continuous_fst.snd)).prodMk continuous_snd.snd)
  let K := j '' ((Icc 0 r ×ˢ closedBall 0 1) ×ˢ tsupport g)
  have hK : IsCompact K :=
    ((isCompact_Icc.prod (isCompact_closedBall _ _)).prod hc.isCompact).image hj
  obtain ⟨C, hC, bd⟩ := chirped_bound hK (isCompact_closedBall 0 1) σ k (amplitude_smooth f hg)
    (fun _ _ ha => by rw [mem_closedBall, dist_zero_right]; exact (amplitude_nonzero ha).1)
  refine ⟨r, hr, B ^ k * C, by positivity, ?_⟩
  intro ρ hρ δ w hw hδ z hz y' p
  by_cases h : ∀ Y, amplitude f g (ρ, z.1, y', p) Y = 0
  · simp only [chirped, h, mul_zero, integral_zero, norm_zero]
    have := hw.trans_le hδ
    positivity
  obtain ⟨Y, ha⟩ := not_forall.mp h
  obtain ⟨hY, hn⟩ := amplitude_nonzero ha
  let y := z.1 + ρ • Y
  have hm : (ρ, z.1, y', p) ∈ K := by
    have : Y ∈ closedBall 0 1 := by rwa [mem_closedBall, dist_zero_right]
    exact ⟨((ρ, Y), y, y', p), ⟨⟨hρ, this⟩, subset_tsupport g hn⟩, by simp [j, y]⟩
  have hd : dist y z.1 ≤ r := by
    rw [dist_eq_norm]
    unfold y
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.1]
    exact (mul_le_of_le_one_right hρ.1 hY).trans hρ.2
  have hδ' := hw.trans_le hδ
  have hk : (1 + ‖z‖) / δ ≤ B * (1 + ‖p-z.2‖ / δ) := by
    rw [mul_add, mul_one, ← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (gap z hz y y' p hn hd) hδ'.le).trans
      (le_add_of_nonneg_left hB)
  rw [← div_le_iff₀ (pow_pos hδ' k), ← div_mul_eq_mul_div, ← div_pow]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hk _) (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (bd _ hm δ w hw hδ _) (pow_nonneg hB _)

/-! ### Estimate by rows -/

open Packet

def row (h : ℝ) (w : Wave E) (K : E × E → ℂ) (z : E × E) (y' : E) :=
  (fourierScale E h : ℂ) * ∫ y, conj (packet h w z y) * K (y, y')

open scoped InnerProductSpace in
lemma amp_rows {K : E × E → ℂ} (hk : IsKernel K) (h : ℝ) (w : Wave E) (z : E × E) :
    ∃ u : Wave E, (u =ᵐ[volume] fun y' => conj (row h w K z y')) ∧
      ∀ v, amp h w (kernelOp K v) z = ⟪u, v⟫_ℂ := by
  let φ := packet h w z
  let ψ := kernelOp (adj K) φ
  let c := (fourierScale E h : ℂ)
  refine ⟨conj c • ψ, ?_, fun v => ?_⟩
  · filter_upwards [Lp.coeFn_smul (conj c) ψ, hk.adj.ae φ] with y' hs hy
    rw [hs, Pi.smul_apply, hy, row, map_mul, ← integral_conj]
    simp only [adj, map_mul, starRingEnd_self_apply, Prod.swap_prod_mk, φ]
    simp_rw [mul_comm (conj (K _))]
    rfl
  · rw [amp, hk.inner, inner_smul_left, starRingEnd_self_apply]

lemma row_norm {u : Wave E} {f : E → ℂ} (hu : u =ᵐ[volume] fun x => conj (f x))
    {B : Set E} (hb : IsCompact B) (hs : support f ⊆ B) {M : ℝ} (bd : ∀ x, ‖f x‖ ≤ M) :
    ‖u‖ ≤ M * √(volume.real B) := by
  have hM := (norm_nonneg _).trans (bd 0)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [u.norm_sq_of_ae hu, mul_pow, Real.sq_sqrt measureReal_nonneg]
  simp only [RCLike.norm_conj]
  refine le_trans (Real.le_norm_self _) (norm_integral_le_volume hb ?_ ?_)
  · exact fun x hx => hs (fun h => hx (by simp [h]))
  · intro x _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (bd x) _

/-- Estimate packet amplitudes by the kernel row. To get rapid decay,
we switch integrals: integrate in the rescaled output variable `Y` first. -/
lemma amp_le {K : E × E → ℂ} (hk : IsKernel K) {h : ℝ} {w : Wave E} {z : E × E}
    {c : ℂ} {F : E × E × E → ℂ}
    (he : ∀ y', row h w K z y' = c * ∫ Y, ∫ p, F (Y, y', p))
    (hf : Continuous F) {B : Set E} (hb : IsCompact B)
    (hs : ∀ Y y' p, F (Y, y', p) ≠ 0 → Y ∈ B ∧ y' ∈ B ∧ p ∈ B)
    {C : ℝ} (bd : ∀ y' p, ‖∫ Y, F (Y, y', p)‖ ≤ C)
    (v : Wave E) (hv : ‖v‖ ≤ 1) :
    ‖amp h w (kernelOp K v) z‖ ≤ ‖c‖ * (C * volume.real B) * √(volume.real B) := by
  have hsupp : support (row h w K z) ⊆ B := by
    intro y' (hy : row h w K z y' ≠ 0)
    rw [he] at hy
    obtain ⟨Y, hY⟩ := integral_ne (right_ne_zero_of_mul hy)
    obtain ⟨p, hp⟩ := integral_ne hY
    exact (hs _ _ _ hp).2.1
  have bound y' : ‖row h w K z y'‖ ≤ ‖c‖ * (C * volume.real B) := by
    rw [he, integral_integral_swap, norm_mul]
    · refine mul_le_mul_of_nonneg_left
        (norm_integral_le_volume hb ?_ (fun p _ => bd y' p)) (norm_nonneg _)
      intro p hp
      obtain ⟨Y, hY⟩ := integral_ne hp
      exact (hs _ _ _ hY).2.2
    · exact (hf.comp (continuous_fst.prodMk
        (continuous_const.prodMk continuous_snd))).integrable_of_hasCompactSupport
          (.of_support_subset_isCompact (hb.prod hb)
            (fun _ h => ⟨(hs _ _ _ h).1, (hs _ _ _ h).2.2⟩))
  obtain ⟨u, hu, e⟩ := amp_rows hk h w z
  rw [e v]
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (row_norm hu hb hsupp bound))

/-! ### Row computation -/

local notation "d" => Module.finrank ℝ E

variable {s : Side} {f : Profile E} {h t : ℝ}

def integrand (f : Profile E) (g : E × E × E → ℂ) (s : Side) (h t : ℝ)
    (z : E × E) (u : E × E × E) : ℂ :=
  let Y := u.1
  let p := u.2.2
  let ρ := radius h t
  cisH h ⟪z.1 - u.2.1, p⟫ * (cisH (h/ρ) ⟪p-z.2, Y⟫ *
    (quad (s.time 1) (delta h) (h/ρ) Y * amplitude f g (ρ, z.1, u.2) Y))

section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma cont_integrand (hg : ContDiff ℝ ∞ g) (z : E × E) :
    Continuous (integrand f g s h t z) := by
  unfold integrand
  dsimp only
  refine ContDiff.continuous (𝕜 := ℝ) (n := ∞) ?_
  cd [smooth_cisH h, smooth_cisH (h / radius h t),
    smooth_quad (E := E) (s.time 1) (delta h) (h / radius h t), amplitude_smooth f hg]

lemma supp_integrand {R : ℝ} (hR : 1 ≤ R) (hb : InBox g R) (z : E × E) (Y y' p : E)
    (hn : integrand f g s h t z (Y, y', p) ≠ 0) :
    Y ∈ closedBall 0 R ∧ y' ∈ closedBall 0 R ∧ p ∈ closedBall 0 R := by
  dsimp only [integrand] at hn
  obtain ⟨hY, hn⟩ := amplitude_nonzero
    (right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hn)))
  simp only [mem_closedBall, dist_zero_right]
  exact ⟨hY.trans hR, (hb _ _ _ hn).2⟩

lemma quad_chirp (s : Side) (hh : 0 < h) (ht : 0 ≤ t) (y : E) :
    quad (s.time 1) (delta h) (h / radius h t) ((radius h t)⁻¹ • y) =
      conj (chirp s h t y) := by
  have hT := add_pos_of_pos_of_nonneg zero_lt_one ht
  have hδ := delta_pos hh
  rw [quad, chirp, ← cisH_neg, norm_smul, radius,
    Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hδ.le hT.le))]
  unfold cisH
  congr 3
  field_simp

lemma phase (x P y y' p : E) {ρ h : ℝ} (hr : 0 < ρ) :
    cisH h (-⟪P, y⟫) * cisH h ⟪x+y-y', p⟫ =
      cisH h ⟪x-y', p⟫ * cisH (h/ρ) ⟪p-P, ρ⁻¹ • y⟫ := by
  have he : cisH (h/ρ) ⟪p-P, ρ⁻¹ • y⟫ = cisH h ⟪p-P, y⟫ := by
    rw [real_inner_smul_right]
    unfold cisH
    rw [div_div_eq_mul_div, mul_comm ρ⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  rw [he, ← cisH_add, ← cisH_add, add_sub_right_comm, inner_add_left,
    inner_sub_left p P, real_inner_comm y p]
  congr 1
  abel

end

variable (E) in
def factor (h t : ℝ) :=
  fourierScale E h * ((Weyl.factor E h * dilateScale E (radius h t)) * radius h t ^ d)

/-- The kernel row after rescaling. -/
lemma formula (hh : 0 < h) (ht : 0 ≤ t) (s : Side) (f : Profile E) (z : E × E) (y' : E) :
    row h (f.win s h t) (nearKernel g h) z y' =
      (factor E h t : ℂ) * ∫ Y, ∫ p, integrand f g s h t z (Y, y', p) := by
  obtain ⟨x, P⟩ := z
  have hr := radius_pos hh (add_pos_of_pos_of_nonneg zero_lt_one ht)
  rw [row, factor, Complex.ofReal_mul, mul_assoc]
  congr 1
  rw [← integral_add_left_eq_self _ x, Complex.ofReal_mul, mul_assoc,
    ← @Complex.real_smul (radius h t ^ d),
    ← volume.integral_comp_inv_smul_of_nonneg _ hr.le, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hw : f.win s h t =ᵐ[volume] _ := window_rep_eq s hr f.val
  filter_upwards [(measurePreserving_add_left volume x).quasiMeasurePreserving.ae
    (packet_rep _ _ x P hw)] with y hy
  rw [hy, add_sub_cancel_left, nearKernel, osc, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only [integrand, amplitude]
  rw [quad_chirp s hh ht, smul_inv_smul₀ hr.ne', map_mul, map_mul, map_mul,
    Complex.conj_ofReal, ← cisH_neg, Complex.ofReal_mul]
  rw [← mul_assoc (cisH h ⟪x-y', p⟫) (cisH _ _), ← phase x P y y' p hr]
  ac_rfl

section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (E)

lemma dilate_le {x r : ℝ} (hx : x ∈ Ioc 0 1) (hr : x ≤ r) :
    ‖dilateScale E r‖ * x ^ d ≤ 1 := by
  have hpos := hx.1.trans_le hr
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow, Real.norm_eq_abs, sq_abs, dilateScale_sq hpos, one_pow,
    inv_mul_le_one₀ (pow_pos hpos _), pow_right_comm]
  have hx' : x ^ 2 ≤ x := by rw [sq]; exact mul_le_of_le_one_right hx.1.le hx.2
  exact pow_le_pow_left₀ (sq_nonneg _) (hx'.trans hr) _

lemma factor_le (hh : h ∈ Ioc 0 1) (hr : radius h t ∈ Ioc 0 1) :
    ‖factor E h t‖ * h ^ (d+d) ≤ 1 := by
  have hi : h ≤ 2 * π * h :=
    le_mul_of_one_le_left hh.1.le (one_le_mul_of_one_le_of_one_le one_le_two
      (one_le_two.trans Real.two_le_pi))
  rw [factor, norm_mul, norm_mul, norm_mul,
    Real.norm_of_nonneg (pow_nonneg hr.1.le _), pow_add]
  calc
    _ = (‖fourierScale E h‖ * h ^ d) * (h ^ d * ‖Weyl.factor E h‖) *
        (‖dilateScale E (radius h t)‖ * radius h t ^ d) := by ac_rfl
    _ ≤ 1 := (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _))
      ((mul_le_of_le_one_left (mul_nonneg (pow_nonneg hh.1.le _) (norm_nonneg _))
      (dilate_le E hh hi)).trans (factor_norm hh.1))).trans (dilate_le E hr le_rfl)

end

/-! ### Rapid decay and operator norm -/

def tail (k : ℕ) (z : E × E) : ℝ := ((1 + ‖z‖)^k)⁻¹

lemma tail_mem {k : ℕ} (hk : Module.finrank ℝ (E × E) < k * 2) :
    MemLp (tail (E := E) k) 2 := by
  have : (volume : Measure (E × E)).IsAddHaarMeasure :=
    inferInstanceAs (Measure.IsAddHaarMeasure (volume.prod volume : Measure (E × E)))
  have hm : Measurable (tail (E := E) k) :=
    (((measurable_const.add measurable_norm).pow_const k).inv)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ((integrable_one_add_norm (r := ((k * 2 : ℕ) : ℝ)) ?_).congr (.of_forall fun z => ?_))
  · exact_mod_cast hk
  · dsimp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_mul, tail, inv_pow]

lemma amp_tail (hg : Nice g) (ho : IsOpen O)
    (hs : ∀ z ∈ tsupport g, (z.1, z.2.2) ∈ O) (f : Profile E) (s : Side) (k : ℕ) :
    ∃ r, 0 < r ∧ ∃ C, 0 ≤ C ∧ ∀ h ∈ Ioc 0 1, ∀ t, 0 ≤ t → radius h t ≤ r →
      ∀ v, ‖v‖ ≤ 1 → ∀ z, z ∉ O →
        ‖amp h (f.win s h t) (kernelOp (nearKernel g h) v) z‖ ≤
          C * (‖factor E h t‖ * delta h ^ k) * tail k z := by
  obtain ⟨r, hr, C, hC, hb⟩ := off_bound hg.smooth hg.compact ho hs f (s.time 1) k
  obtain ⟨R, hR, boxR⟩ := box hg.compact
  let V := volume.real (closedBall (0 : E) R)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨r, hr, C * (√V * V), by positivity, ?_⟩
  intro h hh t ht hρ v hv z hz
  have hδ := delta_pos hh.1
  have hp := radius_pos hh.1 (add_pos_of_pos_of_nonneg zero_lt_one ht)
  have hw : h / radius h t ≤ delta h := by rw [div_eq_mul_inv]; exact scale_profile hh ht
  have bd (y' p) : ‖∫ Y, integrand f g s h t z (Y, y', p)‖ ≤
      C * delta h ^ k * tail k z := by
    dsimp only [integrand]
    rw [integral_const_mul, norm_mul, norm_cisH, one_mul, tail, ← div_eq_mul_inv,
      le_div_iff₀' (by positivity)]
    exact hb _ ⟨hp.le, hρ⟩ _ _ (div_pos hh.1 hp) hw z hz y' p
  refine (amp_le ((rapid_near hg).isKernel () hh.1) (formula hh.1 ht s f z)
    (cont_integrand hg.smooth z) (isCompact_closedBall 0 R)
    (supp_integrand hR boxR z) bd v hv).trans ?_
  rw [Complex.norm_real]
  unfold V
  exact le_of_eq (by ac_rfl)

lemma op_tail (ho : IsOpen O) (hh : 0 < h) (A : Wave E →L[ℂ] Wave E)
    {k : ℕ} (hm : MemLp (tail (E := E) k) 2) {C : ℝ} (hC : 0 ≤ C) (w : Wave E)
    (hb : ∀ v : Wave E, ‖v‖ ≤ 1 → ∀ z, z ∉ O → ‖amp h w (A v) z‖ ≤ C * tail k z) :
    ‖onSet Oᶜ ∘L transform h w ∘L A‖ ≤ C * ‖hm.toLp _‖ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  change ‖onSet Oᶜ (transform h w (A v))‖ ≤ _
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hm.coeFn_toLp, onSet_ae ho.measurableSet.compl (transform h w (A v)),
    transform_ae hh w (A v)] with z h1 h2 h3
  rw [h2, h1]
  by_cases hz : z ∈ Oᶜ
  · rw [indicator_of_mem hz, h3,
      Real.norm_of_nonneg (show 0 ≤ tail k z by unfold tail; positivity)]
    exact hb v hv.le z hz
  · rw [indicator_of_notMem hz, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma decay (hh : h ∈ Ioc 0 1) (hr : radius h t ∈ Ioc 0 1)
    {k n : ℕ} (hk : 3 * (d+d+n) ≤ k) :
    ‖factor E h t‖ * delta h ^ k ≤ h ^ n := by
  have hδ := delta_pos hh.1
  have h1 : delta h ≤ 1 := Real.rpow_le_one hh.1.le hh.2 (by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ.le h1 hk) (norm_nonneg _)).trans ?_
  rw [pow_mul, delta_cube hh.1, pow_add, ← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg hh.1.le _) (factor_le E hh hr)

end Localization

/-! ## Localization -/

open OAI.MathematicalPhysics.NewtonianGravity.Five.Weyl.Localization ContinuousLinearMap

variable {ι : Type} {l : Filter ι} {h T : ι → ℝ}
    {a : E × E → ℂ} {O : Set (E × E)}

lemma localize_near {g : E × E × E → ℂ} (hg : Nice g) (ho : IsOpen O)
    (hs : ∀ z ∈ tsupport g, (z.1, z.2.2) ∈ O)
    (hh : Tendsto h l (𝓝[>] 0)) (hT : ∃ K, ∀ᶠ i in l, T i ∈ Icc 0 K)
    (s : Side) (f : Profile E) (n : ℕ) :
    (fun i => onSet Oᶜ ∘L packets s f (h i) (T i) ∘L
      kernelOp (nearKernel g (h i))) =O[l] (fun i => h i ^ n) := by
  obtain ⟨B, hT⟩ := hT
  let k := 3 * (Module.finrank ℝ E + Module.finrank ℝ E + n) +
    Module.finrank ℝ (E × E) + 1
  have hm : MemLp (tail (E := E) k) 2 := tail_mem (by unfold k; omega)
  obtain ⟨r, hr, C, hC, bd⟩ := amp_tail hg ho hs f s k
  have hsmall : ∀ᶠ i in l, radius (h i) B ≤ min 1 r :=
    ((delta_tendsto.comp hh).mul_const (1+B)).eventually
      (eventually_le_nhds (by rw [zero_mul]; exact lt_min zero_lt_one hr))
  refine isBigO_iff.mpr ⟨C * ‖hm.toLp _‖, ?_⟩
  filter_upwards [hh.eventually (Ioc_mem_nhdsGT zero_lt_one), hT, hsmall]
    with i hhi ht hsmall
  have hδ := delta_pos hhi.1
  have hρ : radius (h i) (T i) ≤ min 1 r := le_trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht.2) hδ.le) hsmall
  have hρ' : 0 < radius (h i) (T i) :=
    mul_pos hδ (add_pos_of_pos_of_nonneg zero_lt_one ht.1)
  obtain ⟨h1, h2⟩ := le_min_iff.mp hρ
  refine (op_tail ho hhi.1 _ hm (by positivity) _
    (fun v hv => bd _ hhi _ ht.1 h2 v hv)).trans ?_
  rw [Real.norm_of_nonneg (pow_nonneg hhi.1.le _), mul_right_comm _ ‖hm.toLp _‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (decay hhi ⟨hρ', h1⟩ (by unfold k; omega)) hC) (norm_nonneg _)

public lemma packetsO (s : Side) (p : Profile E) (h T : ι → ℝ) :
    (fun i => packets s p (h i) (T i)) =O[l] (fun _ => (1 : ℝ)) := by
  apply boundO (M := ‖p.val.toLp 2 volume‖)
  refine .of_forall fun i => opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [packets, Packet.norm_transform, Profile.norm_win]

open scoped InnerProductSpace in
public lemma packets_inner (s : Side) (h T : ℝ) (v w : Wave E) :
    ⟪packets s (basic E) h T v, packets s (basic E) h T w⟫_ℂ = ⟪v, w⟫_ℂ := by
  have norm (v : Wave E) : ‖packets s (basic E) h T v‖ = ‖v‖ := by
    rw [packets, Packet.norm_transform, basic_win, norm_lensWin, one_mul]
  let L : Wave E →ₗᵢ[ℂ] Wave (E × E) :=
    ⟨(packets s (basic E) h T).toLinearMap, norm⟩
  exact L.inner_map_map v w

/-- Packet localization of the Weyl operator. -/
public lemma localize
    (ha : Nice a) (ho : IsOpen O) (hi : tsupport a ⊆ O)
    (hh : Tendsto h l (𝓝[>] 0)) (hT : ∃ K, ∀ᶠ i in l, T i ∈ Icc 0 K)
    (s : Side) (p : Profile E) (n : ℕ) :
    (fun i => onSet Oᶜ ∘L packets s p (h i) (T i) ∘L Op (h i) a) =O[l]
      (fun i => h i ^ n) := by
  obtain ⟨g, hg, hsub, d⟩ := exists_near ha ho hi
  let A r := kernelOp (nearKernel g r)
  have hA : (fun i => onSet Oᶜ ∘L packets s p (h i) (T i) ∘L A (h i)) =O[l] (fun i => h i ^ n) :=
    localize_near hg ho (fun _ hz => (hsub _ _ _ hz).1) hh hT s p n
  obtain ⟨_, e⟩ := d n
  have hp : ∀ᶠ i in l, 0 < h i := hh.eventually self_mem_nhdsWithin
  have hd : (fun i => A (h i) - Op (h i) a) =O[l] (fun i => h i ^ n) :=
    powO hp (hp.mono fun i hi => e _ hi)
  refine (hA.sub (postO (constO (onSet Oᶜ)) (postO (packetsO s p h T) hd))).congr_left fun i => ?_
  rw [comp_sub, comp_sub, sub_sub_cancel]

end OAI.MathematicalPhysics.NewtonianGravity.Five.Weyl
