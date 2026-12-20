module
public import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Defs
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Filter MeasureTheory
open scoped Classical Topology

/-- Finite positive-weight quadrature rule. -/
structure Quad (Ω : Samples) where
  I : Type
  [fin : Fintype I]
  pt : I → Ω
  wt : I → ℝ
  pos : ∀ i, 0 < wt i
  sum_one : ∑ i, wt i = 1

attribute [instance] Quad.fin

namespace Quad

variable {Ω : Samples}

def avg (q : Quad Ω) (f : Ω → ℝ) : ℝ :=
  ∑ i, q.wt i * f (q.pt i)

/-- Independent power. Use the classical equality instance on `C`. -/
@[instance_reducible] def pi (q : Quad Ω) (C : Type) [Fintype C] :
    Quad (Ω.power C) where
  I := C → q.I
  pt t c := q.pt (t c)
  wt t := ∏ c, q.wt (t c)
  pos t := Finset.prod_pos fun _ _ => q.pos _
  sum_one := (Fintype.prod_sum (fun _ : C => q.wt)).symm.trans (by simp [q.sum_one])

lemma pi_pt (q : Quad Ω) (C : Type) [Fintype C] (t : C → q.I) :
    (q.pi C).pt t = q.pt ∘ t := rfl

lemma pi_wt (q : Quad Ω) (C : Type) [Fintype C] (t : C → q.I) :
    (q.pi C).wt t = ∏ c, q.wt (t c) := rfl

lemma pi_avg (q : Quad Ω) (C : Type) [Fintype C] [DecidableEq C]
    (f : (C → Ω) → ℝ) :
    (q.pi C).avg f = ∑ t : C → q.I, (∏ c, q.wt (t c)) * f (q.pt ∘ t) := by
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

/-- Mesh certificate via a continuous partition (literally subordinate;
sum possibly deficient on a null set). -/
def Mesh (q : Quad Ω) (r : ℝ) : Prop :=
  ∃ u : q.I → Ω → ℝ,
    (∀ i, Continuous (u i)) ∧
    (∀ i ω, 0 ≤ u i ω) ∧
    (∀ ω, ∑ i, u i ω ≤ 1) ∧
    (∀ i, ∫ ω, u i ω ∂Ω.μ = q.wt i) ∧
    ∀ i ω, u i ω ≠ 0 → dist (q.pt i) ω ≤ r

lemma Mesh.pi {q : Quad Ω} {r : ℝ} (hq : q.Mesh r) (hr : 0 ≤ r)
    (C : Type) [Fintype C] : (q.pi C).Mesh r := by
  obtain ⟨u, hc, hn, hs, hw, h⟩ := hq
  refine ⟨fun t ω => ∏ c, u (t c) (ω c), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t => continuous_finsetProd _ fun c _ => (hc _).comp (continuous_apply c)
  · exact fun _ _ => Finset.prod_nonneg fun _ _ => hn ..
  · intro ω
    exact (Fintype.prod_sum (fun c i => u i (ω c))).symm.trans_le
      (Finset.prod_le_one₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hn ..)
        (fun _ _ => hs _))
  · intro t
    exact (integral_fintype_prod_eq_prod (fun c => u (t c))).trans
      (Finset.prod_congr rfl fun _ _ => hw _)
  · exact fun t ω hnz => (dist_pi_le_iff hr).mpr fun c =>
      h _ _ (Finset.prod_ne_zero_iff.mp hnz c (Finset.mem_univ _))

private theorem int {f : Ω → ℝ} (h : Continuous f) : Integrable f Ω.μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma Mesh.bound {q : Quad Ω} {r : ℝ} (hq : q.Mesh r)
    {f g : Ω → ℝ} (hg : Continuous g) {ε : ℝ}
    (hfg : ∀ ω' ω, dist ω' ω ≤ r → dist (f ω') (g ω) ≤ ε) :
    dist (q.avg f) (∫ ω, g ω ∂Ω.μ) ≤ ε := by
  obtain ⟨u, hc, hn, hs, hw, h⟩ := hq
  have ha : (fun ω => 1 - ∑ i, u i ω) =ᵐ[Ω.μ] 0 := by
    have hsum := int (continuous_finsetSum Finset.univ fun i _ => hc i)
    apply (integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.mpr (hs ω))
      ((integrable_const _).sub hsum)).mp
    rw [integral_sub (integrable_const _) hsum,
        integral_finsetSum _ (fun i _ => int (hc i))]
    simp [hw, q.sum_one]
  let k ω := ∑ i, u i ω * f (q.pt i)
  have hc' (i) : Integrable (fun ω => u i ω * f (q.pt i)) Ω.μ :=
    int ((hc i).mul (continuous_const (y := f (q.pt i))))
  have hk : Integrable k Ω.μ := integrable_finsetSum _ (fun i _ => hc' i)
  have he : ∫ ω, k ω ∂Ω.μ = q.avg f := by
    simp only [k, integral_finsetSum _ (fun i _ => hc' i), integral_mul_const, hw, avg]
  rw [← he, dist_eq_norm, ← integral_sub hk (int hg)]
  apply le_trans (norm_integral_le_of_norm_le_const (C := ε) ?_) (by simp)
  filter_upwards [ha] with ω hω
  have hu : ∑ i, u i ω = 1 := (sub_eq_zero.mp hω).symm
  calc
    ‖k ω - g ω‖ = ‖∑ i, u i ω * (f (q.pt i) - g ω)‖ := by
      simp only [k, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hu, one_mul]
    _ ≤ ∑ i, u i ω * ε := (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ => by
      by_cases he : u i ω = 0
      · simp [he]
      rw [norm_mul, Real.norm_of_nonneg (hn ..), ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hfg _ _ (h _ _ he)) (hn ..)
    _ = ε := by rw [← Finset.sum_mul, hu, one_mul]

lemma exists_mesh (Ω : Samples) {r : ℝ} (hr : 0 < r) :
    ∃ q : Quad Ω, q.Mesh r := by
  obtain ⟨T, -, hfin, hcover⟩ :=
    (isCompact_univ (X := Ω)).finite_cover_balls hr
  let := hfin.fintype
  let f (i : T) (ω : Ω) := max 0 (r - dist ω i)
  have hpos (ω) : 0 < ∑ i, f i ω := by
    obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ ω))
    exact Finset.sum_pos' (fun _ _ => le_max_left ..)
      ⟨⟨i, hi⟩, Finset.mem_univ _, (sub_pos.mpr (Metric.mem_ball.mp h)).trans_le (le_max_right ..)⟩
  let u i ω := f i ω / ∑ j, f j ω
  have hf (i) : Continuous (f i) :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hc (i) : Continuous (u i) :=
    (hf i).div (continuous_finsetSum _ fun j _ => hf j) (fun ω => (hpos ω).ne')
  have hn (i ω) : 0 ≤ u i ω := div_nonneg (le_max_left ..) (hpos _).le
  have hs (ω) : ∑ i, u i ω = 1 := by simp only [u, ← Finset.sum_div, div_self (hpos ω).ne']
  let w i := ∫ ω, u i ω ∂Ω.μ
  have hw : ∑ i, w i = 1 := by
    unfold w
    rw [← integral_finsetSum _ (fun i _ => int (hc i))]
    simp [hs]
  let p i := 0 < w i
  have hw0 : ∑ i : {i // ¬ p i}, w i = 0 :=
    Finset.sum_eq_zero fun i _ => le_antisymm (not_lt.mp i.property) (integral_nonneg (hn i))
  have hw' := (Fintype.sum_subtype_add_sum_subtype p w).trans hw
  rw [hw0, add_zero] at hw'
  let q : Quad Ω :=
    { I := Subtype p, pt := fun i => i.val, wt := fun i => w i,
      pos := fun i => i.property, sum_one := hw' }
  refine ⟨q, fun i => u i, fun _ => hc _, fun _ => hn _, ?_, fun _ => rfl, ?_⟩
  · intro ω
    exact LE.le.trans_eq (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hn _ ω))
      ((Fintype.sum_subtype_add_sum_subtype p (u · ω)).trans (hs ω))
  · intro i ω h
    by_contra! he
    have h0 : f i ω = 0 := max_eq_left (sub_nonpos.mpr (he.le.trans_eq (dist_comm ..)))
    exact h (by simp [u, h0])

/-- Split each occurrence into n copies. -/
@[instance_reducible] def split (q : Quad Ω) (n : ℕ) (hn : 0 < n) : Quad Ω where
  I := q.I × Fin n
  pt p := q.pt p.1
  wt p := q.wt p.1 / n
  pos p := div_pos (q.pos _) (by positivity)
  sum_one := by
    have h (x : ℝ) : (n : ℝ) * (x / n) = x := mul_div_cancel₀ _ (by positivity)
    simp [Fintype.sum_prod_type, h, q.sum_one]

lemma Mesh.split {q : Quad Ω} {r : ℝ} (hq : q.Mesh r) (n : ℕ) (hn : 0 < n) :
    (q.split n hn).Mesh r := by
  obtain ⟨u, hc, hu, hs, hw, h⟩ := hq
  refine ⟨fun i ω => u i.1 ω / n, fun i => (hc i.1).div_const _,
    fun _ _ => div_nonneg (hu ..) (by positivity), ?_, ?_, ?_⟩
  · intro ω
    change ∑ i : q.I × Fin n, u i.1 ω / n ≤ 1
    have hc' (x : ℝ) : (n : ℝ) * (x / n) = x := mul_div_cancel₀ _ (by positivity)
    simpa [Fintype.sum_prod_type, hc'] using hs ω
  · intro i
    rw [integral_div, hw]
    rfl
  · intro i ω hi
    exact h _ _ (fun he => hi (by simp only [he, zero_div]))

lemma exists_quad (Ω : Samples) (δ : Ω → ℝ) (k : ℕ) :
    ∃ q : Quad Ω, q.Mesh (1 / (k + 1)) ∧
      ((∀ ω, 0 < δ ω) → ∀ i, q.wt i < δ (q.pt i)) := by
  obtain ⟨q, hq⟩ := exists_mesh Ω (r := 1 / (k + 1)) (by positivity)
  by_cases h : ∀ ω, 0 < δ ω
  · have he : ∀ᶠ n : ℕ in atTop, ∀ i, q.wt i / n < δ (q.pt i) :=
      eventually_all.mpr fun i =>
        (tendsto_const_div_atTop_nhds_zero_nat _).eventually (gt_mem_nhds (h _))
    obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop 0).and he).exists
    exact ⟨q.split n hn, hq.split n hn, fun _ i => hn' i.1⟩
  · exact ⟨q, hq, fun h' => (h h').elim⟩

variable {ι Z : Type*} [TopologicalSpace Z]

/-- Joint continuity suffices for varying parameter and shrinking mesh. -/
lemma tendsto_avg {q : ι → Quad Ω} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l (𝓝 0)) (hq : ∀ i, (q i).Mesh (r i))
    {z : ι → Z} {x : Z} (hz : Tendsto z l (𝓝 x))
    {f : Z → Ω → ℝ} (hf : Continuous (Function.uncurry f)) :
    Tendsto (fun i => (q i).avg (f (z i))) l (𝓝 (∫ ω, f x ω ∂Ω.μ)) := by
  have hc : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B : Set ((Z × ℝ) × Ω.carrier × Ω) :=
    {p | dist p.2.1 p.2.2 ≤ p.1.2} ∩ {p | ε / 2 ≤ dist (f p.1.1 p.2.1) (f x p.2.2)}
  have hb : IsClosed B :=
    (isClosed_le ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd))
      (continuous_snd.comp continuous_fst)).inter <|
    isClosed_le continuous_const <|
      (hf.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))).dist
        (hc.comp (continuous_snd.comp continuous_snd))
  have hn : (Prod.fst '' B)ᶜ ∈ 𝓝 (x, (0:ℝ)) := by
    apply (isClosedMap_fst_of_compactSpace _ hb).isOpen_compl.mem_nhds
    rintro ⟨⟨y, a, b⟩, ⟨hab, hd⟩, e⟩
    change y = _ at e
    subst y
    have : a = b := dist_le_zero.mp hab
    subst b
    exact (half_pos hε).not_ge (hd.trans_eq (dist_self _))
  filter_upwards [(hz.prodMk_nhds hr).eventually hn] with i hi
  apply lt_of_le_of_lt ((hq i).bound hc (ε := ε / 2) ?_) (half_lt_self hε)
  intro a b hab
  exact le_of_not_gt fun h => hi ⟨((z i, r i), a, b), ⟨hab, h.le⟩, rfl⟩

end Quad

namespace Samples

/-- The finite positive-weight quadrature rule. -/
def quad (Ω : Samples) (δ : Ω → ℝ) (k : ℕ) : Quad Ω :=
  (Quad.exists_quad Ω δ k).choose

lemma mesh_quad (Ω : Samples) (δ : Ω → ℝ) (k : ℕ) :
    (Ω.quad δ k).Mesh (1 / (k + 1)) :=
  (Quad.exists_quad Ω δ k).choose_spec.1

lemma quad_lt (Ω : Samples) (δ : Ω → ℝ) (k : ℕ) (h : ∀ ω, 0 < δ ω) (i) :
    (Ω.quad δ k).wt i < δ ((Ω.quad δ k).pt i) :=
  (Quad.exists_quad Ω δ k).choose_spec.2 h i

variable {ι Z : Type*} [TopologicalSpace Z] {C : Type} [Fintype C]

lemma tendsto_quad (Ω : Samples) (δ : Ω → ℝ)
    {l : Filter ι} {k : ι → ℕ} (hk : Tendsto k l atTop)
    {z : ι → Z} {x : Z} (hz : Tendsto z l (𝓝 x))
    {f : Z → (C → Ω) → ℝ} (hf : Continuous (Function.uncurry f)) :
    Tendsto (fun i => ((Ω.quad δ (k i)).pi C).avg (f (z i))) l
      (𝓝 (∫ ω, f x ω ∂(Ω.power C).μ)) :=
  Quad.tendsto_avg (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk)
    (fun _ => (mesh_quad Ω δ _).pi (by positivity) C) hz hf

end Samples

end OAI.NumberTheory.BSD.RADCOM.C10
