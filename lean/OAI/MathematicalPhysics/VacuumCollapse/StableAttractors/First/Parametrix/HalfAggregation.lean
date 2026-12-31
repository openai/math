module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix.HalfLocalLR
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix.HalfLocalRL
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatVertAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Summing shells, chunks and patches of the parametrix

One pass at the high-frequency right solution ([V] D1.4).
For a singleton input band with exponent satisfying `BandOk`:

* `pass_cost`: desired price gain.
* `pass_L`: no loss, when applied after L (local linearized operator).
* `bounce_cost`: the right defect gains too.

From the local calculations, tracking both price and band.
In particular, L after a portion of the solution has small-cost difference
from a model contribution: the patch input shell-filtered, then multiplied
by the chunk's partition weight, then assembled. These model terms sum to
the identity up to tiny errors.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix

set_option autoImplicit false

open scoped Dominance

open Beam Roll Semi Stat
open Torus hiding Slow D
open scoped Accelerate
set_option synthInstance.maxSize 512 -- large Pi normed spaces

attribute [local instance] Run.curr

variable [Run]

/-! ### Shell levels -/

lemma span_mag : N.Mag 3 (DSS.level span) := (N.dyadic_index (d := 3) (by norm_num)).1

lemma card_range : N.Bd 0 (Nat.cast (R := ℝ) range.card) := by
  simp only [range, Nat.card_Ico, Nat.add_sub_cancel]
  exact (N.dyadic_index (d := 3) (by norm_num)).2

lemma range_wave {k : ℋ ℕ} (hk : Ev (k ∈ range)) :
    ∃ p, WaveLen (waveLength k) p := by
  obtain ⟨p, hn, _, hp⟩ := Scale.dyadic_le span_mag (j := k)
    (hk.mono fun hk => Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)
  refine ⟨p, ?_, hp.inv, hn⟩
  evt []
  unfold waveLength
  positivity

/-! ### Torus reconstruction -/

omit [Run] in
def mesh (n : ℕ) (y : X 4) : ℂ :=
  ↑(dome (waveLength n • y) - dome y)

omit [Run] in
lemma mesh_sum (n : ℕ) (y : X 4) :
    ∑ k ∈ Finset.Ico 1 (n+1), (domeRing (waveLength k • y) : ℂ) = mesh n y := by
  induction n with
  | zero => simp [mesh, waveLength]
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih, mesh, mesh, domeRing, smul_smul,
      show 2 * waveLength (n+1) = waveLength n by unfold waveLength; rw [pow_succ]; field_simp]
    push_cast; ring

omit [Run] in
lemma blob_sum {f : X 4 → ℂ} (hf : Continuous f) (n : ℕ) (x) :
    ∑ k ∈ Finset.Ico 1 (n+1), blob (waveLength k) f x =
      syn ((fun i => mesh n (lat i)) * fc f) x := by
  have ho k : Semi.Open (waveLength k) (spanBox (waveLength k))
      (fun p => (domeRing p.2 : ℂ)) := by
    refine open_grid (by unfold waveLength; positivity) fun y hy x => Complex.ofReal_eq_zero.mpr ?_
    exact not_ne_iff.mp fun hn => hy.not_ge (domeRing_loc hn).2
  simp only [blob, op_multiplier (c := fun y => (domeRing y : ℂ)) (ho _) hf, syn, Pi.mul_apply]
  rw [← Summable.tsum_finsetSum]
  · exact tsum_congr fun i => by rw [← mesh_sum, Finset.sum_mul, Finset.mul_sum]
  intro k _
  refine summable_of_ne_finset_zero (s := spanBox (waveLength k)) ?_
  intro i hi
  exact mul_eq_zero_of_right _ (mul_eq_zero_of_left (ho k i hi x) _)

structure BandOk (a : ℝ) : Prop where
  pos : 0 < a
  le : a ≤ 2

lemma blob_reproduce {a} (ha : BandOk a) {f : ℋ (X 4 → ℂ)} (hf : N.BandT a a f)
    (x : ℋ (X 4)) :
    N.Negl (∑ k ∈ range, blob (waveLength k) f x - f x) := by
  refine (hf.reproduce (fun i => mesh span (lat i)) 0 ?_ ?_ x).congr ?_
  · intro i
    have h (y : ℋ (X 4)) : N.Bd 0 (dome y) :=
      Scale.Bd.zero_iff.mpr (dome_sym y).val
    simp only [Real.rpow_zero, div_one, mesh, Complex.ofReal_sub]
    dominance only [h (lat i), h (waveLength span • lat i)]
  · intro i hl hb
    unfold wt at hl hb
    have hd : Ev (2 ≤ ‖lat i‖) := by
      dominance only [hl, ha.pos, Ev.all (br_le_norm (lat i)), Ev.all (norm_le_br (lat i))]
    have hm : Ev (‖waveLength span • lat i‖ ≤ 1) := by
      have hm : N.Mag (-3) (waveLength span) := span_mag.inv
      dominance only [hb, ha.le, Ev.all (norm_le_br (lat i)), hm]
    have h : Ev (mesh span (lat i) - 1 = 0) := by
      evt [hd, hm]
      rw [mesh, dome_zero hd, dome_one hm]
      norm_num
    dominance only [h]
  · evt [hf.reg.contDiff 0] with h
    rw [range, blob_sum h.continuous]

section
variable {s : Studio} {m : Mode} {a b e : ℝ}

lemma price_pi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type} [Fintype κ]
    {f : ℋ (s.Fields (κ → E))}
    (h : ∀ l, PriceT N a b m e (fun t i j x => f t i j x l)) :
    PriceT N a b m e f := by
  classical
  apply (fixed_sum fun l => (h l).clm (.single ℝ (fun _ => E) l)).congr
  evt []
  funext t i j x l
  simp [Finset.sum_apply, Pi.single_apply]

lemma blob_cost {p : ℝ} {ε : ℋ ℝ} (he : WaveLen ε p)
    {f : ℋ (s.Fields ℂ)} (hf : PriceT N a b m e f) :
    PriceT N (max p a) (min p b) m e (fun t i j => blob ε (f t i j)) := by
  obtain ⟨h₁, h₂⟩ := op_box he ((film_shell.clm Complex.ofRealCLM).boxed he) hf
  exact h₁.inter h₂

lemma blob_sum_cost (ha : BandOk a)
    {f : ℋ (s.Fields ℂ)} (hf : PriceT N a a m e f) (d : ℝ) :
    PriceT N a a m d
      (fun t i j x => ∑ k ∈ range, blob (waveLength k) (f t i j) x - f t i j x) := by
  have h : PriceT N a a m (0+e) (fun t i j x => ∑ k ∈ range, blob (waveLength k) (f t i j) x) := by
    refine PriceT.finsetSum (u := fun k t i j => blob (waveLength k) (f t i j)) card_range ?_
    intro k hk
    obtain ⟨p, hp⟩ := range_wave hk
    exact (blob_cost hp hf).band_mono (le_max_right ..) (min_le_right ..)
  rw [zero_add] at h
  exact (h.sub hf).negl_refreq s.few s.few' (fun t i j x => blob_reproduce ha (hf.band t i j) x)

variable {f : ℋ (s.Fields (Mat 4))}

lemma leaf_cost {p : ℝ} {ε : ℋ ℝ} (he : WaveLen ε p)
    (hf : PriceT N a b m e f) :
    PriceT N (max p a) (min p b) m e (fun t i j => leaf ε (f t i j)) :=
  price_pi fun k => price_pi fun l =>
    (blob_cost he (((hf.clm (.proj k)).clm (.proj l)).clm Complex.ofRealCLM)).clm Complex.reCLM

/-- The dyadic sum of (entrywise) shell multipliers recovers
input to negligible, hence with price error as good as we like. -/
lemma leaf_sum_cost (ha : BandOk a) (hf : PriceT N a a m e f) (d : ℝ) :
    PriceT N a a m d
      (fun t i j x => ∑ k ∈ range, leaf (waveLength k) (f t i j) x - f t i j x) := by
  refine price_pi fun k => price_pi fun l =>
    ((blob_sum_cost ha (((hf.clm (.proj k)).clm (.proj l)).clm Complex.ofRealCLM) d).clm
      Complex.reCLM).congr ?_
  evt []
  funext t i j x
  simp [leaf, Finset.sum_apply, Complex.re_sum]

end

/-! ### Local-to-global packet transfer -/

omit [Run] in
lemma view_per [Trial] {n : ℕ} {f : Met} (h : DSS.Per n f) (i : ℤ) :
    view 1 (i+n) f = view 1 i f := by
  simp [view, zoom, h.patch_periodic i]

omit [Run] in
/-- Apply a local operator in each patch with the patched metric; assemble. -/
def plant [Trial] (g : Met) (n : ℕ) (op : Met → Met → Met) (f : Met) :=
  assemble n fun i => op (DSS.patch i g) (view 1 i f)

variable {s : Studio} {m : Mode} {a b e : ℝ}
  {f : ℋ (s.Fields (Mat 4))} {c : ℋ Cell}

lemma price_twice {f : ℋ (s.Fields CX)} (h : PriceT N a b m e f) :
    PriceT N a b m e (fun t i k => twice (f t i k)) :=
  h.clm double

lemma plant_cost (n) (op : ℋ (Met → Met → Met)) (hc : Background c)
    (hf : Price a b m e f) {u v d : ℝ} {m' : Mode}
    (h : ∀ l : ℋ ℤ, PriceT N u v m' d
      (fun t i k => op (DSS.patch l c.g) (view 1 l (f t i k)))) :
    Price u v m' d (fun t i k => plant c.g n op (f t i k)) := by
  apply Price.assemble
  · intro l
    apply (h l).congr
    evt [(h l).tone.cper] with hp
    funext t i k x
    exact (per_cell (hp ..).2 _).symm
  · simp only [Ev.forall_dep]
    intro t i k l
    evt [(hf.packet t i k).echo, hc.inputs.per_g] with he hg
    exact congrArg₂ op (hg.patch_periodic l) (view_per he l)

/-! ### A single shell -/

omit [Run] in
lemma portion_eq [Trial] (j g ε f) :
    portion j g ε f = ε^2 • plant g 1 (fun h => both j h ε) f := by
  simp only [portion, LinearMap.smul_apply, LinearMap.comp_apply, plant]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  simp only [LinearMap.pi_apply, LinearMap.comp_apply]

omit [Run] in
lemma portion_alt [Trial] (j g ε f) :
    portion j g ε f = plant g 1 (fun h v => both j h ε (ε^2 • v)) f := by
  rw [portion_eq, plant, plant, ← map_smul]
  refine congrArg _ (funext fun i => ?_)
  simp only [Pi.smul_apply, map_smul]

/-- Modes of source and target prices. -/
def Allow (m m' : Mode) :=
  (m ≠ .sup ∧ m = m') ∨ (m = .slab ∧ m' = .slice)

section
variable {p : ℝ} {ε : ℋ ℝ} (he : WaveLen ε p) (j : Chunk)
  (hc : Background c) (hf : Price a b m e f)
include he hc hf

omit hf in
lemma local_bill (l : ℋ ℤ) : Bill p ε (DSS.patch l c.g) :=
  ⟨he, (hc.patch l).climate⟩

omit he hc in
lemma stereo_price (n) (l : ℋ ℤ) :
    PriceT N a b m e (fun t i k => stereo (view n l (f t i k))) :=
  (hf.view n l).clm Path.promote

lemma plant_both {m'} (hm : Allow m m') :
    Price p p m' (p+e) (fun t i k => plant c.g 1 (fun h => both j h ε) (f t i k)) := by
  refine plant_cost _ _ hc hf fun l => ?_
  rcases hm with ⟨hn, rfl⟩ | ⟨rfl, rfl⟩
  · exact price_twice ((local_bill he hc l).half_pay j hn (stereo_price hf 1 l))
  · exact price_twice ((local_bill he hc l).half_slice j (stereo_price hf 1 l))

lemma portion_out (hp : p ∉ Set.Icc a b) (u v m' d) :
    Price u v m' d (fun t i k => portion j c.g ε (f t i k)) := by
  simp only [portion_eq]
  rw [← zero_add d]
  refine Price.smul (plant_cost _ _ hc hf fun l => ?_)
    (show N.Bd 0 (ε^2) by dominance only [he.mag, he.exponent])
  exact price_twice ((local_bill he hc l).half_outside j (stereo_price hf 1 l) hp)

lemma portion_cost {m'} (hm : Allow m m') :
    Price a b m' (e-a) (fun t i k => portion j c.g ε (f t i k)) := by
  by_cases hp : p ∈ Set.Icc a b
  swap
  · exact portion_out he j hc hf hp ..
  simp only [portion_eq]
  exact ((plant_both he j hc hf hm).smul
    (show N.Bd (-2*p) (ε^2) by dominance only [he.mag])).mono hp.1 hp.2 (by linarith only [hp.1])

end

/-! ### Left cost -/

section
variable {p : ℝ} {ε : ℋ ℝ} (he : WaveLen ε p) (j : Chunk)
  (hc : Background c) (hf : Price a a m e f) (hm : m ≠ .sup)
include he hc hf hm

lemma portion_L :
    Price a a m e (fun t i k => portion j c.g ε (Tay.Lop c.g c.g (f t i k))) := by
  have hl := hf.Lop hc s.few s.few'
  rcases ne_or_eq p a with h | h
  · exact portion_out he j hc hl (by simpa using h) ..
  subst p
  simp only [portion_alt]
  refine plant_cost _ _ hc hl fun l => ?_
  have hv := stereo_price hf 2 l
  have hr := (local_bill he hc l).localRL j hm (hv.band_mono he.exponent le_rfl)
  simp only [both, LinearMap.comp_apply]
  apply price_twice
  refine hr.congr (fields_eq fun t i k => ?_)
  evt [view_draw 1 2 (by decide) (by decide), (hf.packet t i k).reg.cAt 2,
    (hf.packet t i k).Lop_eq c.g c.g, (hv.band t i k).reg.contDiff 2, he.pos]
    with hd hf hl hv hp
  rw [hl, ← map_smul (view 1 l)]
  exact congrArg _ (hd l c.g _ (by simpa using hf) (by simpa using hv) ε hp.ne').symm

/-! ### Local right error -/

omit he hc hf hm [Run] in
/-- Model target for L after one portion. -/
def model [Trial] (g : Met) (ε : ℝ) (j : Chunk) :=
  plant g 2 (fun _ => ideal ε j)

omit hm in
lemma model_cost :
    Price (max p a) (min p a) m e (fun t i k => model c.g ε j (f t i k)) := by
  refine plant_cost _ _ hc hf fun l => ?_
  rw [← zero_add e]
  exact (paper_ribbon j).tap (leaf_cost he (hf.view 1 l))

lemma portion_error :
    Price a a m (e-a) (fun t i k =>
      Tay.Lop c.g c.g (portion j c.g ε (f t i k)) - model c.g ε j (f t i k)) := by
  have hv := model_cost he j hc hf
  rcases ne_or_eq p a with h | h
  · have hp := portion_out he j hc hf (by simpa using h) a a m (e-3*a)
    have hd := hp.Lop hc s.few s.few'
    rw [show e - 3 * a + 2 * a = e - a by ring] at hd
    exact hd.sub (hv.void s.few s.few' (min_lt_max.mpr h))
  subst p
  have hm' : Allow m m := .inl ⟨hm, rfl⟩
  rw [min_self, max_self] at hv
  refine ⟨fun t i k => (((portion_cost he j hc hf hm').packet t i k).Lop hc).sub
    (hv.packet t i k), ?_⟩
  -- It remains to check the expense. Use assembly and the local right error.
  have hl := plant_cost 2
    (fun g y => deposit g ε (half j g ε (stereo y)) - ideal ε j y)
    hc hf (fun l => (local_bill he hc l).localLR j hm
      ((hf.view 1 l).band_mono he.exponent le_rfl))
  refine (hl.congr ?_).tone
  refine fields_eq fun t i k => ?_
  -- Transfer L through assembly, using smoothness of the local output.
  have hcd : Ev (∀ l : ℤ, ContDiff ℝ 2
      (half j (DSS.patch l c.g) ε (stereo (view 1 l (f t i k))))) := by
    refine Ev.forall_iff.mpr fun l => ?_
    simpa using (((local_bill he hc l).half_pay j hm
      (stereo_price hf 1 l)).band t i k).reg.contDiff 2
  evt [hcd, deposit_assembly, he.pos, ((plant_both he j hc hf hm').packet t i k).Lop_eq c.g c.g]
    with hcd hd he hp
  rw [portion_eq, map_smul, hp]
  have hh := hd c.g _ hcd ε he.ne'
  refine Eq.trans ?_ (congrArg₂ (· - ·) hh.symm rfl)
  unfold model plant
  rw [← map_sub]
  rfl

end

/-! ### The center targets -/

omit [Run] in
/-- Model target summed over shells (idealized, ignoring tiny errors). -/
def focus [Trial] (j : Chunk) (f : Met) :=
  assemble 2 (fun l x => tile (paper j) x • view 1 l f x)

lemma model_sum (ha : BandOk a) (hc : Background c) (hf : Price a a m e f) (j d) :
    Price a a m d (fun t i k =>
      ∑ l ∈ range, model c.g (waveLength l) j (f t i k) - focus j (f t i k)) := by
  let op : ℋ (Met → Met → Met) := fun _ y x =>
    tile (paper j) x • (∑ l ∈ range, leaf (waveLength l) y x - y x)
  rw [← zero_add d]
  refine (plant_cost 2 op hc hf (fun l =>
    (paper_ribbon j).tap (leaf_sum_cost ha (hf.view 1 l) d))).congr ?_
  evt []
  funext t i k
  unfold model focus plant
  rw [← map_sum, ← map_sub]
  congr 1
  funext
  simp [op, ideal, Finset.sum_apply, smul_sub, Finset.smul_sum]

lemma focus_sum : Ev (∀ f : Met, f 0 = 0 → ∑ j ∈ chunks, focus j f = f) := by
  evt [zone_spec 2, zone_region 2, zone_region 1, hub_region, mem_patches]
    with hz h₂ h₁ hr hp
  intro f hf
  funext x
  have he (i j) :
      zone 2 (atPatch i x) • tile (paper j) (atPatch i x) • view 1 i f (atPatch i x) =
        paper j (atPatch i x) • f x := by
    have ht : paper j (atPatch i x) ≠ 0 → Region (atPatch i x) :=
      fun h => hr _ (paper_hub _ (subset_tsupport _ h))
    by_cases hb : zone 2 (atPatch i x) = 0
    · have hu : paper j (atPatch i x) = 0 := by
        by_contra hn
        exact one_ne_zero ((h₂ _ (ht hn)).symm.trans hb)
      simp [hb, hu]
    have hc := mem_cube_of_lt ((hz.2.1 _ (subset_tsupport _ hb)).norm_le.trans_lt room_lt)
    rw [tile_eq _ hc]
    by_cases hn : paper j (atPatch i x) = 0
    · simp [hn]
    change _ • _ • tile (zoom 1 i f) _ = _
    rw [h₂ _ (ht hn), one_smul, tile_eq _ hc]
    simp [zoom, h₁ _ (ht hn), DSS.patch, atPatch_eq]
  simp only [focus, Finset.sum_apply, assemble, LinearMap.coe_mk, AddHom.coe_mk, he]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, paper_sum]
  by_cases hx : x = 0
  · simp [hx, hf]
  suffices hh : ∑ i ∈ patches x, source (atPatch i x) = 1 by rw [hh, one_smul]
  rw [← tsum_eq_sum (L := SummationFilter.unconditional _)]
  · rw [← DSS.sum_patch_χ_sq hx, ← (Equiv.neg ℤ).tsum_eq]
    simp [source, atPatch, DSS.patch, pun_back]
  · intro i hi
    by_contra hn
    have hl := (hr _ (source_hub (subset_tsupport _ hn))).large
    exact hi (hp x x ⟨by linarith only [len_nonneg x], by linarith only [len_nonneg x]⟩ _ hl)

/-! ### Summing estimates -/

lemma chunk_sum {u : ℋ (Chunk → s.Fields (Mat 4))}
    (h : ∀ j : Chunk, Price a b m e (u j)) :
    Price a b m e (fun t i k => ∑ j ∈ chunks, u j t i k) := by
  simp only [sum_chunks]
  exact (h _).add ((h _).add (h _))

lemma sweep {u : ℋ (Chunk → ℝ → s.Fields (Mat 4))}
    (h : ∀ (j : Chunk) {p} (ε : ℋ ℝ), WaveLen ε p → Price a b m e (u j ε)) :
    Price a b m e (fun t i k => ∑ j ∈ chunks, ∑ l ∈ range, u j (waveLength l) t i k) := by
  refine chunk_sum (u := fun j t i k => ∑ l ∈ range, u j (waveLength l) t i k) fun j => ?_
  rw [← zero_add e]
  refine (Price.finsetSum (u := fun l => u j (waveLength l)) card_range ?_).congr ?_
  · intro l hl
    obtain ⟨_, hp⟩ := range_wave hl
    exact h j _ hp
  · evt []
    funext t i k x
    rw [Finset.sum_apply]

lemma pass_cost (hc : Background c) (hf : Price a b m e f) {m'} (hm : Allow m m') :
    Price a b m' (e-a) (fun t i k => pass c.g (f t i k)) := by
  simp only [pass, LinearMap.sum_apply]
  exact sweep (u := fun j ε t i k => portion j c.g ε (f t i k))
    (fun j {_} _ he => portion_cost he j hc hf hm)

lemma pass_L (hc : Background c) (hf : Price a a m e f) (hm : m ≠ .sup) :
    Price a a m e (fun t i k => pass c.g (Tay.Lop c.g c.g (f t i k))) := by
  simp only [pass, LinearMap.sum_apply]
  exact sweep (u := fun j ε t i k => portion j c.g ε (Tay.Lop c.g c.g (f t i k)))
    (fun j {_} _ he => portion_L he j hc hf hm)

lemma bounce_cost (hc : Background c) (ha : BandOk a) (hf : Price a a m e f) (hm : m ≠ .sup) :
    Price a a m (e-a) (fun t i k => bounce c.g (f t i k)) := by
  let u : ℋ (Chunk → ℝ → s.Fields (Mat 4)) :=
    fun j ε t i k => Tay.Lop c.g c.g (portion j c.g ε (f t i k)) - model c.g ε j (f t i k)
  let v : ℋ (Chunk → s.Fields (Mat 4)) := fun j t i k =>
    ∑ l ∈ range, model c.g (waveLength l) j (f t i k) - focus j (f t i k)
  have hu := sweep (u := u) (fun j {_} _ he => portion_error he j hc hf hm)
  have hv := chunk_sum (u := v) (fun j => model_sum ha hc hf j (e-a))
  refine (hu.add hv).neg.congr (fields_eq fun t i k => ?_)
  evt [focus_sum, (hf.packet t i k).zero] with he hz
  change -((∑ _ ∈ chunks, _) + (∑ _ ∈ chunks, _)) =
    f t i k - Tay.Lop c.g c.g (pass c.g (f t i k))
  simp [u, v, pass, LinearMap.sum_apply, Finset.sum_sub_distrib, he _ hz]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix
