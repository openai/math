module

public import OAI.NumberTheory.BSD.C11.C.Inputs.API
public import OAI.NumberTheory.BSD.C11.C.Lift.QShift
public import OAI.NumberTheory.BSD.C11.C.Lift.MDS
public import OAI.NumberTheory.BSD.AG.Rel.FormCalc
public import OAI.NumberTheory.BSD.Prob.Label.Proj
import OAI.NumberTheory.BSD.Prob.Label.Stage
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.C11.C.Curve.Loom

/-!
# Centering on matched path codes

Abstract degree argument. The measure on a graded-limit code has
density given by the adjusted twist degree. Hence its charge integral
vanishes on transverse probes, trapping between neutral centered
degree and the raw positive cone. This gives degree zero there.
We use this twice:
* on a single-row path, using MDS;
* on a general path, after framing, using event actions.

Also reassembly: the matched codes themselves, for high twists, have
centered degree zero on transverse probes.

The gauge/grade data is treated abstractly; see further files for
the specialization to tags and the Print hypotheses.
-/

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter MeasureTheory
open scoped Matrix

namespace OAI.NumberTheory.BSD

private lemma density {ℓ α E : Type*} [Countable ℓ] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ ν : Measure α} (f : α → E)
    (s : ℓ → Set α) (hs : ∀ l, MeasurableSet (s l))
    (ha : ∀ᵐ x ∂μ, x ∈ ⋃ l, s l) (hac : ν ≪ μ)
    {r : α → ℝ} (hr : Measurable r)
    (hl : ∀ l, ∃ d : ℝ, 0 ≤ d ∧ (∀ x ∈ s l, r x = d) ∧
      ∀ t, t ⊆ s l → MeasurableSet t → ν t = ENNReal.ofReal d * μ t) :
    ∫ x, f x ∂ν = ∫ x, r x • f x ∂μ := by
  have he : ν = μ.withDensity (fun x => ENNReal.ofReal (r x)) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (hac.ae_le ha),
      ← Measure.restrict_eq_self_of_ae_mem ((withDensity_absolutelyContinuous μ _).ae_le ha)]
    refine Measure.restrict_iUnion_congr.mpr ?_
    intro l
    obtain ⟨d,_,h,h'⟩ := hl l
    ext t ht
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
      h' _ Set.inter_subset_right (ht.inter (hs l)), withDensity_apply _ (ht.inter (hs l)),
      ← setLIntegral_const]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (ht.inter (hs l))] with x hx
    rw [h x hx.2]
  rw [he, integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  obtain ⟨l,hlx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨d,hd,h,_⟩ := hl l
  rw [h x hlx, ENNReal.toReal_ofReal hd]

namespace Label

variable {C : Stage} [C.Full] {W : C.Obj} {α : Type*} [MeasurableSpace α]

lemma ink_proj_pi {A : Type} [Finite A] {X : A → C.Obj}
    (x : ∀ i, Label (X i).Cut α) (s : Set α) :
    (pi x).proj s = Hom.piMap (fun i => (x i).proj s) := by
  apply Hom.ext
  intro v
  funext i
  exact DFunLike.congr_fun ((intertwines_eval x i).square s) v

lemma ink_preserves_map_proj {x : Label W.Cut α} {u : W.Cut}
    (h : x.Preserves u) (s : Set α) : (x.proj s).map u = u ⊓ x.ev s :=
  ((x.cell s).map_proj u).trans (h s).image_eq

lemma diag_cover (x : Label W.Cut α) {ℓ : Type*} [Finite ℓ]
    (s : ℓ → Set α) (hs : ∀ l, MeasurableSet (s l)) (hd : Diag (fun l => x.proj (s l))) :
    ∀ᵐ b ∂x.mass, b ∈ ⋃ l, s l := by
  let t := (⋃ l, s l)ᶜ
  have ht : x.proj t = 0 := by
    let := Fintype.ofFinite ℓ
    rw [← mul_one (x.proj t), ← hd.sum, finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_eq_zero (fun l _ => ?_)
    rw [← x.proj_inter (hs l),
      show t ∩ s l = ∅ from Set.eq_empty_iff_forall_notMem.mpr (fun _ h => h.1 (Set.mem_iUnion.mpr ⟨_,h.2⟩))]
    simp
  change x.mass t = 0
  rw [← x.ofReal_len_ev, ← x.range_proj, ht, Hom.range_zero]
  simp

end Label

lemma Degree.Neutral.proj_zero {C : Stage} [C.Full] {W : C.Obj} {D : Degree W.Cut}
    (h : D.Neutral) {p : Cell W.Cut} (hp : D.Splits p) {u : W.Cut}
    (hu : D.extd u = 0) : D.extd (p.proj.map u) = 0 := by
  have hr : D.reg u := D.extd_ne_bot.mp (by rw [hu]; exact WithBot.coe_ne_bot)
  have hz : D.d u = 0 := WithBot.coe_eq_coe.mp ((D.extd_eq hr).symm.trans hu)
  rw [Cell.map_proj, D.extd_eq (hp.reg_image hr)]
  apply WithBot.coe_eq_coe.mpr
  exact le_antisymm (h.nonpos _) (hz.ge.trans ((hp.d_le hr).trans
    (add_le_of_nonpos_right (h.nonpos _))))

namespace C11.Gauge

open AG AuxGeom
open scoped AuxFast

variable {ι ℓ : Type} [Fintype ι] {C : Stage} [C.Full] {W : C.Obj}
  {C₀ : ℕ → Stage} {W₀ : ∀ n, (C₀ n).Obj}
  {α : Type} [MeasurableSpace α]

/-- Ingredients over a matched gauge: degree data and a label, with
colors and slopes available as observables. -/
public structure Ink (G : Gauge W ι) (g : GrLim W₀ W) (G₀ : ∀ n, Gauge (W₀ n) ι)
    (O : Offset ι ℓ) (e : ℓ → W.End) (D E : QColumn ι W) (x : Label W.Cut α)
    (f : α → QHerm ι) (r : (ι → ℤ) → α → ℝ) (s : ℓ → Set α) : Prop where
  exact : G.F.Exact
  diag : Diag e
  acts : ∀ l, G.Acts (e l)
  valid : O.Valid
  neutral : D.Neutral
  shift : D.Uncenters E x f
  cone (t w) {H d} {A : Finset Tors} : Deg H d → 0 < d → d < A.card →
    (E.copies A).reg (g.code G₀ t w H A) ∧ 0 ≤ (E.copies A).d (g.code G₀ t w H A)
  meas l : MeasurableSet (s l)
  proj l : x.proj (s l) = e l
  meas_r w : Measurable (r w)
  slope l w : ∀ b ∈ s l, r w b = O.slope l w

namespace Ink

variable {G : Gauge W ι} {g : GrLim W₀ W} {G₀ : ∀ n, Gauge (W₀ n) ι}
    {O : Offset ι ℓ} {e : ℓ → W.End} {D E : QColumn ι W} {x : Label W.Cut α}
    {f : α → QHerm ι} {r : (ι → ℤ) → α → ℝ} {s : ℓ → Set α}
    (h : G.Ink g G₀ O e D E x f r s)
    {w : ι → ℤ} {z : QCol ι}

/-- Charge moment condition for the output direction at a probe. -/
@[expose] public def Vanishes (x : Label W.Cut α) (f : α → QHerm ι)
    (q : α → ℝ) (z : QCol ι) : Prop :=
  ∀ a : ℝ, (∫ b, (a + q b) • f b ∂x.mass).eval z = 0

include h

section Match

variable {t : ι → Tors} {A : Finset Tors} {H : Line M.sp} {d : ℤ}
  (ha : G.Agree g G₀ O e t w H A) (hd : O.Positive w d)
  (hH : Deg H d) (hA : O.Large w d A)

local notation "Y" => g.code G₀ t w H A
local notation "y" => Label.pi (fun _ : A => x)

include hd hH hA

lemma preserves : (y).Preserves Y :=
  (h.shift.copies A).symm.preserves (h.cone t w hH hd.1 hA.1).1

include ha

variable [GaugeAPI] [AG.Curve.CubeAPI]
  (hm : (∀ l, G.MDS t w (H + O.on l t w) (d + O.slope l w)) ∨ ∀ u, G.Acts (x.proj u))
include hm

lemma density_cell (l : ℓ) (u : Set α) (hu : u ⊆ s l) (hmeas : MeasurableSet u) :
    (y).massOn Y u = ENNReal.ofReal ((d + O.slope l w : ℤ) : ℝ) * x.mass u := by
  have hp := h.preserves (t := t) hd hH hA
  rw [hp.massOn_apply, ← Label.ink_preserves_map_proj hp,
    ← x.ofReal_len_ev, ← x.range_proj, mul_comm, ← ENNReal.ofReal_mul (len_nonneg _)]
  have he : x.proj u * e l = x.proj u := by
    rw [← h.proj l, ← x.proj_inter (h.meas l), Set.inter_eq_self_of_subset_left hu]
  have he' : e l * x.proj u = x.proj u := by
    rw [← h.proj l, ← x.proj_inter hmeas, Set.inter_eq_self_of_subset_right hu]
  have hs : ((y).proj u).map Y ≤ Y := by rw [Label.ink_preserves_map_proj hp]; exact inf_le_left
  rw [Label.ink_proj_pi] at hs ⊢
  congr 1
  rcases hm with hm|hm
  · exact ha.len_map_of_stable (h.acts l) he he' hs (hm l) (hd.2 l).le (hA.2 l).le
  · exact ha.len_map_of_acts h.exact he (hm u)
      (hH.add (h.valid l t w)).deg' (hd.2 l) (hA.2 l)

variable [Finite ℓ]

lemma charge_eq :
    (∫ b, f b ∂((y).massOn Y)) = ∫ b, (d + r w b) • f b ∂x.mass := by
  have hc : ∀ᵐ b ∂x.mass, b ∈ ⋃ l, s l :=
    x.diag_cover s h.meas (by simpa only [h.proj] using h.diag)
  have hac : (y).massOn Y ≪ x.mass := by
    apply ((y).massOn_ac Y).trans
    rw [Label.mass_pi, Finset.sum_const]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  refine density f s h.meas hc hac (measurable_const.add (h.meas_r w)) (fun l => ?_)
  refine ⟨_,?_,?_,h.density_cell ha hd hH hA hm l⟩
  · exact_mod_cast (hd.2 l).le
  · intro b hb
    rw [h.slope l w b hb, Int.cast_add]

lemma zeros (hv : Vanishes x f (r w) z) :
    ((D.copies A).probe z).extd Y = 0 ∧ ((E.copies A).probe z).extd Y = 0 := by
  obtain ⟨he,hpos⟩ := h.cone t w hH hd.1 hA.1
  have hd' := ((h.shift.copies A).reg_iff Y).mp he
  rw [Degree.extd_eq _ hd', Degree.extd_eq _ he, QDegree.d_probe, QDegree.d_probe]
  have heq := congrArg (fun m => QHerm.eval m z) ((h.shift.copies A).d hd')
  rw [QHerm.eval_add, h.charge_eq ha hd hH hA hm, hv, add_zero] at heq
  have ht := le_antisymm (heq.le.trans ((h.neutral.copies A).nonpos Y z)) (hpos z)
  rw [← heq, ht, QHerm.eval_zero]
  exact ⟨rfl,rfl⟩

end Match

lemma spray_zero {A : Finset Tors} {u : (C.copies A W).Cut}
    (hu : ((D.copies A).probe z).extd u = 0) (l : ℓ) :
    ((D.copies A).probe z).extd ((Weave.spray A (e l)).map u) = 0 := by
  have he : Weave.spray A (e l) = (Label.pi (fun _ : A => x)).proj (s l) := by
    simp only [Weave.spray, Label.ink_proj_pi, h.proj]
  rw [he]
  exact ((h.neutral.copies A).probe z).proj_zero (((h.shift.copies A).probe z).central _).splits hu

variable [GaugeAPI] [AG.Curve.CubeAPI] [Finite ℓ]
  (hw : G.Matches g G₀ O e w)
include hw

/-- Raw degree zero on transverse graded-limit codes when the tag acts. -/
public lemma high_zero (hx : ∀ u, G.Acts (x.proj u)) :
    ∀ᶠ d in atTop, O.Positive w d → ∀ t H, Deg H d → ∀ A, O.Large w d A →
      ∀ y, Vanishes x f (r w) y →
        ((E.copies A).probe y).extd (g.code G₀ t w H A) = 0 :=
  hw.mono fun _ hd pos t H hH A hA _ hv =>
    (h.zeros (hd t H hH A hA) pos hH hA (.inr hx) hv).2

variable (hv : Vanishes x f (r w) z) (hm : G.HighMDS w)
include hv hm

lemma high_ctr :
    ∀ᶠ d in atTop, ∀ t H, Deg H d → ∀ A, O.Large w d A →
      ((D.copies A).probe z).extd (g.code G₀ t w H A) = 0 := by
  have hm' : ∀ᶠ d in atTop, ∀ l t H, Deg H (d + O.slope l w) →
      G.MDS t w H (d + O.slope l w) :=
    eventually_all.mpr fun l => (tendsto_atTop_add_const_right _ _ tendsto_id).eventually hm
  filter_upwards [hw, hm', O.eventually_positive w] with d hd hm' pos
  intro t H hH A hA
  exact (h.zeros (hd t H hH A hA) pos hH hA (.inl fun l => hm' l t _
    (hH.add (h.valid l t w))) hv).1

lemma reassemble_cell (l : ℓ) :
    ∀ᶠ d in atTop, ∀ t H, Deg H d → ∀ᶠ A : Finset Tors in atTop,
      ((D.copies A).probe z).extd ((Weave.spray A (e l)).map (G.code t w H A)) = 0 := by
  have ht : Tendsto (fun d => d - O.slope l w) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [ht.eventually hw, ht.eventually (h.high_ctr hw hv hm)]
    with d hd hctr t H hH
  have hc (m : ℤ) : ∀ᶠ A : Finset Tors in atTop, m < A.card :=
    (tendsto_natCast_atTop_atTop.comp tendsto_card_atTop_atTop).eventually (eventually_gt_atTop m)
  have hA : ∀ᶠ A in atTop, O.Large w (d - O.slope l w) A :=
    (hc _).and (eventually_all.mpr fun _ => hc _)
  filter_upwards [hA] with A hA
  have hd' := hH.sub (h.valid l t w)
  have he := hd t _ hd' A hA l
  rw [sub_add_cancel] at he
  unfold Weave.spray
  rw [← he]
  exact h.spray_zero (hctr t _ hd' A hA) l

/-- Degree zero on matched high codes from transverse vanishing. -/
public lemma reassemble :
    ∀ᶠ d in atTop, ∀ t H, Deg H d → ∀ᶠ A : Finset Tors in atTop,
      ((D.copies A).probe z).extd (G.code t w H A) = 0 := by
  filter_upwards [eventually_all.mpr (h.reassemble_cell hw hv hm)] with d hd t H hH
  filter_upwards [eventually_all.mpr (fun l => hd l t H hH)] with A hA
  let := Fintype.ofFinite ℓ
  rw [← Ortho.iSup_map (Weave.diag_spray h.diag A).sum_univ
    (fun l => (h.acts l).code_stable t w H A)]
  exact ((h.neutral.copies A).probe z).extd_zero_iSup hA

end Ink
end C11.Gauge
end OAI.NumberTheory.BSD
