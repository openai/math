module

public import OAI.NumberTheory.Langlands.Profile.Weight
public import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mix
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Drop
public import OAI.NumberTheory.Langlands.Profile.Rectangle

/-!
# Eroding a profile
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open Filter TimeGroup
open scoped NNReal _root_.Topology
variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] (f : Profile K)

def erode (t : ℝ≥0) : Profile K :=
  ⟨fun x => max (f x - t) 0,
    f.isSignal.map (show Continuous (fun y : ℝ => max (y - t) 0) by fun_prop) (by simp),
    fun _ => le_max_right _ _⟩

lemma erode_le (t : ℝ≥0) : erode f t ≤ f :=
  fun x => max_le (sub_le_self _ t.coe_nonneg) (f.nonneg x)

variable [Group K] {q : LieQuotient K} {f}

lemma bound_erode {A H L} (h : Bound q A H L f) (t : ℝ≥0) :
    Bound q A H L (erode f t) :=
  ⟨⟨h.height_nonneg,h.one_le_lip,fun x => (erode_le f t x).trans (h.height x),
    fun x y X e => by
      refine (abs_max_sub_max_le_abs ..).trans ?_
      rw [sub_sub_sub_cancel_right]
      exact h.lip x y X e⟩,
    h.one_le, fun x hx => h.region x (hx.trans_le (erode_le f t x))⟩

lemma gentle_erode (h : GentleAt q f) (t : ℝ≥0) : GentleAt q (erode f t) := by
  obtain ⟨_,_,_,h⟩ := h
  exact (bound_erode h t).gentleAt

section
variable [IsTopologicalGroup K]

/-- A small right piece fits behind an eroded left piece,
uniformly in location along that piece. -/
lemma erode_rect (hf : Continuous f) {t : ℝ≥0} (ht : 0 < t) :
    ∃ U ∈ 𝓝 (1 : TimeGroup K), ∃ c > 0, ∀ g : Profile K,
      Function.support g ⊆ U → (∀ y, g y ≤ c) → f.Rect (erode f t) g := by
  let W := {p : TimeGroup K × TimeGroup K × ℝ |
    f p.1 - t + p.2.2 / scale (p.1 * p.2.1⁻¹) < f (p.1 * p.2.1⁻¹)}
  have hw : IsOpen W := isOpen_lt
    (((hf.comp continuous_fst).sub continuous_const).add
      ((continuous_snd.comp continuous_snd).div (by fun_prop) (fun _ => (scale_pos _).ne')))
    (by fun_prop)
  obtain ⟨_,V,_,hv,ha,hb,h⟩ := generalized_tube_lemma
    f.hasCompactSupport (isCompact_singleton (x := (1,0))) hw (by
      rintro ⟨x,_⟩ ⟨_,rfl⟩
      simpa [W] using ht)
  obtain ⟨U,hu,B,hB,hV⟩ := mem_nhds_prod_iff.mp (hv.mem_nhds (hb rfl))
  obtain ⟨c,hc,hcB⟩ := nonempty_of_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hB)
    : Set.Ioi 0 ∩ B ∈ 𝓝[>] 0)
  refine ⟨U,hu,c,hc,?_⟩
  intro g hs hc x y hx hy

  have hx' : x ∈ tsupport f := subset_tsupport _ (hx.trans_le (erode_le f t x)).ne'
  have he : f x - t + c / scale (x * y⁻¹) < f _ :=
    @h (x,y,c) ⟨ha hx', hV ⟨hs hy.ne',hcB⟩⟩
  refine le_trans (add_le_add ?_ (div_le_div_of_nonneg_right (hc y) (scale_pos _).le)) he.le
  exact max_le le_rfl ((lt_max_iff.mp hx).resolve_right (lt_irrefl _)).le

variable [CompactSpace K] [BorelSpace K]
open _root_.MeasureTheory

lemma mass_erode (f : Profile K) :
    Tendsto (fun t => (erode f t).mass) (𝓝[>] 0) (𝓝 f.mass) := by
  refine Profile.continuous_mass.continuousAt.tendsto.comp
    (Profile.tendsto_of_dominated f ?_ (Eventually.of_forall (erode_le f)))
  filter_upwards with x
  have h := ((tendsto_const_nhds (x := f x)).sub
    ((NNReal.continuous_coe.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))).max
    (tendsto_const_nhds (x := 0))
  rw [NNReal.coe_zero,sub_zero,max_eq_left (f.nonneg_apply x)] at h
  exact h

variable [SecondCountableTopology K] [T2Space K]

lemma drop_erode (h : GentleAt q f) (t : ℝ≥0) : drop q (erode f t) = erode (drop q f) t := by
  ext x
  obtain ⟨x,rfl⟩ := proj_surj q x
  rw [(gentle_erode h t).onLevel.drop_apply]
  exact congrArg (fun a : ℝ => max (a - t) 0) (h.onLevel.drop_apply x).symm
end

variable [GalCompact K] [Stabilizers K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  (R : Rates K) [R.Valid]

lemma area_erode (h : GentleAt q f) (x y : ℝ) :
    Tendsto (fun t => R.area (erode f t) x y) (𝓝[>] 0) (𝓝 (R.area f x y)) := by
  obtain ⟨A,H,L,h⟩ := h
  obtain ⟨C,_,hv⟩ := Rates.Valid.variation (R := R) q A H L
  have b := ((tendsto_const_nhds (x := f.mass)).sub (mass_erode f)).const_mul C
  rw [sub_self,mul_zero] at b
  have e : Tendsto (fun t => R.energy (erode f t)) (𝓝[>] 0) (𝓝 (R.energy f)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) b)
    rw [dist_comm,Real.dist_eq]
    exact (le_add_of_nonneg_right (sub_nonneg.mpr
      (Profile.moment_le_moment (erode_le f t)))).trans (hv _ _ (bound_erode h t) h (erode_le f t))
  have m : Tendsto (fun t => (erode f t).moment) (𝓝[>] 0) (𝓝 f.moment) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) b)
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg
      (sub_nonneg.mpr (Profile.moment_le_moment (erode_le f t)))]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans
      (hv _ _ (bound_erode h t) h (erode_le f t))
  exact ((m.const_mul x).add ((mass_erode f).const_mul y)).add (e.sub ((mass_erode f).mul m))

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
