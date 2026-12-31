module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter.Place
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter.Site.Tune

/-!
# Existence of priced places

Apply the machine at a site, convert finite gaps to heights.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter

open Probability.Langlands

open Section Fam MeasureTheory Topology
open Filter hiding map_sup map_inf
open scoped ENNReal

variable {D : DivSys} {F : Fam D}


section
variable {α : Type} [Lattice α] (g : Gap α)

def level (o x : α) := (g x o).toReal - (g o x).toReal

variable (fin : ∀ x y, g x y ≠ ⊤)
include fin

lemma level_sub (o) {x y} (h : y ≤ x) : level g o x - level g o y = (g x y).toReal := by
  let t := x ⊔ o
  have ox : o ≤ t := le_sup_right
  have via (z) (hz : z ≤ t) :
      level g o z = (g t o).toReal - (g t z).toReal := by
    rw [level, ← g.add (sup_le hz ox) le_sup_right,
      ← g.add (sup_le hz ox) le_sup_left, ENNReal.toReal_add (fin _ _) (fin _ _),
      ENNReal.toReal_add (fin _ _) (fin _ _), g.sup, sup_comm z o, g.sup]
    ring
  rw [via x le_sup_left, via y (h.trans le_sup_left),
    ← g.add (show x ≤ t from le_sup_left) h, ENNReal.toReal_add (fin _ _) (fin _ _)]
  ring

lemma level_mono (o) : Monotone (level g o) :=
  fun _ _ h => sub_nonneg.mp (ENNReal.toReal_nonneg.trans (level_sub g fin o h).ge)

lemma level_mod (o x y) :
    level g o (x ⊔ y) + level g o (x ⊓ y) = level g o x + level g o y := by
  have e : level g o (x ⊔ y) - level g o y = level g o x - level g o (x ⊓ y) := by
    rw [level_sub g fin _ le_sup_right, level_sub g fin _ inf_le_left, g.sup, g.inf]
  linarith

end

variable [F.Sound] [BasicAPI] [OrdinaryAPI] [AxisAPI]
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {i : Bool}

lemma Site.locate (s : Site D i μ) [Machine.API] [PointLift.API.{0}]
    [MeasurableSpace.CountablyGenerated Ω] [NeZero μ] :
    ∃ g : Ω → Place F, Priced (fun _ => True) i μ s.read g ∧ ∀ z, (g z).val s.bar = s.τ z := by
  obtain ⟨L⟩ := PointLift.nonempty s.ν
  obtain ⟨S,h⟩ := Machine.reads (s.instrument F) L
  let v z := Site.magnify _ (s.pos z).le (s.lens L z)
  let g z := ((S z).scale (ENNReal.ofReal (s.τ z))).gap
  have formula z M N :
      g z M N = ENNReal.ofReal (s.τ z) * (S z).gap M N :=
    (Sensor.scale_gap ..).trans (mul_comm ..)
  have probe z M {d} (hd : 0 ≤ d) {x} (hx : F.Actual x) :
      g z (peek M x d) M = ENNReal.ofReal (v z d * rk x) := by
    rw [formula, s.caught h z M hx hd, ← ENNReal.ofReal_mul (s.pos z).le]
    rw [Site.magnify_apply, mul_assoc]
  have fin z M N : g z M N ≠ ⊤ := by
    obtain ⟨d,hd,k⟩ := cap M N
    refine ((Gap.mono_left _ k).trans_lt ?_).ne
    rw [← peek_top _ hd, probe _ _ hd F.actual_top]
    exact ENNReal.ofReal_lt_top
  have meas M N : AEMeasurable (fun z => g z M N) μ := by
    simp_rw [formula]
    exact (s.meas _).ennreal_ofReal.aemeasurable.mul (s.measurable_back (h.meas ..))
  have cost M N : ∫⁻ z, g z M N ∂μ ≤ (root F i).gap M N := by
    simp_rw [formula]
    exact (s.weight (h.meas ..)).symm.trans_le (h.cost ..)
  have int M N := integrable_toReal_of_lintegral_ne_top (meas M N)
    (((cost M N).trans_lt (lt_top_iff_ne_top.mpr (root_ne F i M N))).ne)
  let r (z) : Place F := {
    val := v z
    ht := level (g z) F.free
    origin := sub_self _
    mono := level_mono _ (fin z) _
    mod_add := level_mod _ (fin z) _
    response M _ hd _ hx := by
      rw [← sub_eq_iff_eq_add', level_sub _ (fin z) _ (le_peek ..), probe _ _ hd hx,
        ENNReal.toReal_ofReal (mul_nonneg ((v z).nonneg hd) (rk_nonneg _))]
  }
  refine ⟨r, ⟨?_,?_,?_,fun M => (int M _).sub (int _ M), ?_⟩, fun z => ?_⟩
  · intro d
    filter_upwards [s.ae_lens L d] with z hz
    change v z d = _
    rw [Site.magnify_apply, hz, s.scale]
  · intro z σ _ M
    have k {M N} : g z (σ.model M) (σ.model N) = g z M N := by
      rw [formula, formula, (h.sym (root_sym F i σ) z).inv]
    change level (g z) _ _ = level (g z) _ _
    unfold level
    conv => lhs; rw [← σ.model_free, k, k]
  · intro z M N le e
    change level (g z) _ _ = level (g z) _ _
    have zero : (root F i).gap N M = 0 := by rw [root_charges _ _ le, e]; simp
    rw [eq_comm, ← sub_eq_zero, level_sub _ (fin z) _ le, formula, h.zero zero]
    simp
  · intro M N le
    change (∫ z, level (g z) _ _ - level (g z) _ _ ∂μ) ≤ _
    simp_rw [fun z => level_sub _ (fin z) F.free le]
    rw [integral_toReal (meas N M) (.of_forall fun z =>
      lt_top_iff_ne_top.mpr (fin z _ _)), F.ax.charges_sub le, ← root_gap]
    exact ENNReal.toReal_mono (root_ne F i N M) (cost ..)
  · change v z _ = _
    rw [Site.magnify_apply, s.bar_lens, mul_one]

end OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter
