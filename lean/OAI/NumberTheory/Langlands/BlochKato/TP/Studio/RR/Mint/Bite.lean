module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Jaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Geometry
import OAI.NumberTheory.Langlands.BlochKato.TP.GentleOps
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Geometry: eroding a positive anchor in width and height.
Core ingredients for the probe (jaw) and diagonal guard arguments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open Set Filter Topology TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- Nonnegative, continuous anchor. -/
structure Mint (X : Anchor K) : Prop where
  nn : 0 ≤ X
  cont : Continuous X

namespace Mint
variable {X : Anchor K}

theorem zero : Mint (0 : Anchor K) := ⟨le_rfl, continuous_const⟩

theorem times (h : Mint X) {r : ℝ} (hr : 0 ≤ r) : Mint (r • X) :=
  ⟨fun x => mul_nonneg hr (h.nn x), continuous_const.mul h.cont⟩

theorem right (h : Mint X) (z : TimeGroup K) : Mint (X.right z) :=
  ⟨fun x => h.nn (x * z⁻¹), h.cont.comp (continuous_id.mul continuous_const)⟩

theorem cost (h : Mint X) : 0 ≤ Anchor.width X := Anchor.width_nonneg h.nn

theorem thin (h : Mint X) {w} (hw : 0 ≤ w) (le : w ≤ Anchor.width X) :
    ∃ Y, Mint Y ∧ Y ≤ X ∧ Anchor.width Y = w := by
  rcases hw.eq_or_lt with hw|hw
  · exact ⟨0, .zero, h.nn, by simp [← hw]⟩
  have hx := hw.trans_le le
  refine ⟨(w / _) • X, h.times (div_nonneg hw.le hx.le), fun x => ?_, ?_⟩
  · exact mul_le_of_le_one_left (h.nn x) ((div_le_one hx).mpr le)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx.ne']

open _root_.MeasureTheory

/-- Thin strictly below on the part used. -/
theorem erode (h : Mint X) {w} (hw : 0 ≤ w) (lt : w < Anchor.width X) :
    ∃ Y, Mint Y ∧ Anchor.width Y = w ∧ IsCompact (tsupport Y.toFun) ∧
      ∀ x ∈ tsupport Y.toFun, Y x < X x := by
  let t (n : ℕ) := (1:ℝ) / (n+1)
  have ht n : 0 < t n := by unfold t; positivity
  let Z (n : ℕ) : Anchor K := X.map (fun z => max (z - t n) 0) (by fun_prop)
    (max_eq_right (sub_nonpos.mpr (ht n).le))
  have hz n : Mint (Z n) :=
    ⟨fun x => le_max_right (X x - t n) _, (h.cont.sub continuous_const).max continuous_const⟩
  have ht' : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lim : Tendsto (fun n => Anchor.width (Z n)) atTop (𝓝 (Anchor.width X)) := by
    apply tendsto_integral_of_dominated_convergence X (fun n => (Z n).integrable.aestronglyMeasurable)
      X.integrable
    · refine fun n => .of_forall fun x => ?_
      have hn : 0 ≤ (Z n) x := (hz n).nn x
      rw [Real.norm_of_nonneg hn]
      exact max_le (sub_le_self _ (ht n).le) (h.nn x)
    · refine .of_forall fun x => ?_
      have hx : 0 ≤ X x := h.nn x
      simpa [hx, Z] using ((tendsto_const_nhds (x := X x)).sub ht').max (tendsto_const_nhds (x := 0))
  obtain ⟨n, hn⟩ := (lim.eventually (lt_mem_nhds lt)).exists
  obtain ⟨Y, hy, le, eq⟩ := (hz n).thin hw (le_of_lt hn)
  refine ⟨Y, hy, eq, Y.hasCompactSupport, fun x hx => ?_⟩
  have incl : tsupport Y.toFun ⊆ {y | Y y ≤ X y - t n} :=
    closure_minimal (fun y hne => by
      have l : Y y ≤ max (X y - t n) 0 := le y
      exact (le_max_iff.mp l).resolve_right (fun he => hne (he.antisymm (hy.nn y))))
      (isClosed_le hy.cont (h.cont.sub continuous_const))
  exact lt_of_le_of_lt (incl hx) (sub_lt_self _ (ht n))

private theorem tube (h : Mint X) {w} (hw : 0 ≤ w) (lt : w < Anchor.width X) :
    ∃ Y, Mint Y ∧ Anchor.width Y = w ∧ ∃ U ∈ 𝓝 (1 : TimeGroup K), ∃ d : ℝ, 0 < d ∧
      ∀ a ∈ U, ∀ y, 0 < Y y →
        Y y + d / scale (y * a⁻¹) ≤ X (y * a⁻¹) ∧
        d + Y y / scale a ≤ X (a * y) := by
  obtain ⟨Y, hy, eq, cy, strict⟩ := h.erode hw lt
  let S : Set ((TimeGroup K × ℝ) × TimeGroup K) :=
    {z | Y z.2 + z.1.2 / scale (z.2 * z.1.1⁻¹) < X (z.2 * z.1.1⁻¹)} ∩
    {z | z.1.2 + Y z.2 / scale z.1.1 < X (z.1.1 * z.2)}
  have st : {(1,0)} ×ˢ tsupport Y.toFun ⊆ S := by
    rintro ⟨_, y⟩ ⟨rfl, hy⟩
    simpa [S] using strict _ hy
  have op : IsOpen S :=
    (isOpen_lt ((hy.cont.comp continuous_snd).add (continuous_fst.snd.div
      (continuous_scale.comp (continuous_snd.mul continuous_fst.fst.inv))
      (fun _ => (scale_pos _).ne'))) (h.cont.comp (continuous_snd.mul continuous_fst.fst.inv))).inter
      (isOpen_lt (continuous_fst.snd.add ((hy.cont.comp continuous_snd).div
        (continuous_scale.comp continuous_fst.fst) (fun _ => (scale_pos _).ne')))
        (h.cont.comp (continuous_fst.fst.mul continuous_snd)))
  obtain ⟨W, Z, wo, _, w1, yz, sub⟩ := generalized_tube_lemma isCompact_singleton cy op st
  have wn := wo.mem_nhds (w1 (mem_singleton _))
  rw [nhds_prod_eq] at wn
  obtain ⟨U, hu, I, hi, sub'⟩ := mem_prod_iff.mp wn
  obtain ⟨d, hd, di⟩ : ∃ d, 0 < d ∧ d ∈ I :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds hi)) :
      (∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioi 0 ∧ d ∈ I)).exists
  refine ⟨Y, hy, eq, U, hu, d, hd, fun a ha y hy => ?_⟩
  have mem : ((a,d),y) ∈ S := sub ⟨sub' ⟨ha, di⟩, yz (subset_tsupport _ hy.ne')⟩
  exact ⟨le_of_lt mem.1, le_of_lt mem.2⟩

theorem jaw (h : Mint X) {w} (hw : 0 ≤ w) (lt : w = 0 ∨ w < Anchor.width X) :
    ∃ U ∈ 𝓝 (1 : TimeGroup K), ∃ d : ℝ, 0 < d ∧ ∃ Y,
      Mint Y ∧ Anchor.width Y = w ∧ Y ≤ X ∧
      ∀ z A, Nip U d z A → SumRect X (Anchor.right Y z) A := by
  rcases lt with rfl | lt
  · refine ⟨univ, univ_mem, 1, one_pos, 0, zero, map_zero _, h.nn, ?_⟩
    intro z A _ y a hy
    exact (lt_irrefl (0:ℝ) hy).elim
  obtain ⟨Y, hy, eq, U, hu, d, hd, ok⟩ := h.tube hw lt
  refine ⟨U, hu, d, hd, Y, hy, eq, fun y => ?_, ?_⟩
  · by_cases hy : 0 < Y y
    · have := (ok 1 (mem_of_mem_nhds hu) y hy).2
      rw [scale_one, div_one, one_mul] at this
      exact (le_add_of_nonneg_left hd.le).trans this
    exact (not_lt.mp hy).trans (h.nn y)
  intro z A hg y a hy ha
  have b := (ok _ (hg.near _ ha) (y * z⁻¹) hy).1
  rw [show _ * (a * z⁻¹)⁻¹ = y * a⁻¹ by simp [mul_assoc]] at b
  refine (add_le_add le_rfl ?_).trans b
  exact div_le_div_of_nonneg_right (hg.le _) (scale_pos _).le

theorem erode_cover (h : Mint X) {w} (hw : 0 ≤ w) (lt : w < Anchor.width X) :
    ∃ Y, Mint Y ∧ Anchor.width Y = w ∧ Y ≤ X ∧
      ∃ U ∈ 𝓝 (1 : TimeGroup K), ∃ d : ℝ, 0 < d ∧
      ∀ a ∈ U, ∀ y, 0 < Y y → max d (Y y / scale a) ≤ X (a * y) := by
  obtain ⟨Y, hy, eq, U, hu, d, hd, ok⟩ := h.tube hw lt
  have m : ∀ a ∈ U, ∀ y, 0 < Y y → max d (Y y / scale a) ≤ X (a * y) :=
    fun a ha y hy => (max_le (le_add_of_nonneg_right (div_nonneg hy.le (scale_pos _).le))
      (le_add_of_nonneg_left hd.le)).trans (ok a ha y hy).2
  refine ⟨Y, hy, eq, fun y => ?_, U, hu, d, hd, m⟩
  by_cases hy : 0 < Y y
  · simpa using (le_max_right _ _).trans (m 1 (mem_of_mem_nhds hu) y hy)
  exact (not_lt.mp hy).trans (h.nn y)

theorem of_gentle {f : Profile K} (h : Gentle f) :
    ∃ X, Mint X ∧ Anchor.width X = f.mass ∧ (∀ x, X x = f x) := by
  have j : f.Jordan := .of_forall (fun _ => h.continuous.continuousAt)
  exact ⟨Anchor.ofProfile f j h.choose_spec.onLevel.cylindrical, ⟨f.nonneg, h.continuous⟩,
    rfl, fun _ => rfl⟩

end Mint

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
