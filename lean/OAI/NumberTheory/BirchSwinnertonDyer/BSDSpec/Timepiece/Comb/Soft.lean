module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Glass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
A glass with a volume law can trim tests away from hyperplanes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open OAI.NumberTheory.BirchSwinnertonDyer
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable [Fintype I]
open scoped Topology ENNReal

lemma continuous_form (f : Form I) : Continuous f :=
  f.continuous_of_finiteDimensional

lemma measurable_zone (s : Zone I) : MeasurableSet s.carrier := by
  rcases s with ⟨s, hs⟩
  change MeasurableSet s
  induction hs with
  | empty => exact .empty
  | high f a => exact measurableSet_le measurable_const (continuous_form f).measurable
  | compl _ ih => exact ih.compl
  | union _ _ i j => exact i.union j

lemma volume_zone_lt {s : Zone I} (hs : s.Bdd) : volume s.carrier < ∞ :=
  (measure_mono subset_closure).trans_lt (Glass.compact hs).measure_lt_top

lemma hyperplane_zero {f : Form I} (hf : f ≠ 0) (a : ℝ) :
    volume {x | f x = a} = 0 := by
  let S : AffineSubspace ℝ (I → ℝ) :=
    ⟨{x | f x = a}, by
      intro c x y z hx hy hz
      change f (c • (x-y) + z) = a
      simp only [_root_.Set.mem_ofPred_eq] at hx hy hz
      simp [hx, hy, hz]⟩
  apply volume.addHaar_affineSubspace S
  intro he
  have h (x) : f x = a := show x ∈ S from he.symm ▸ AffineSubspace.mem_top _ _ _
  exact hf (LinearMap.ext (fun x => (h x).trans ((h 0).symm.trans (map_zero f))))

namespace Glass

/-- Volume law within a bounded zone. -/
def Soft (P : Glass I (End X)) : Prop :=
  ∃ b : Zone I, b.Bdd ∧ P b = 1 ∧
    ∃ d : ℝ, ∀ s, rk (P s).coeHom = d * vol (s ⊓ b)

variable {P Q : Glass I (End X)} {f : Form I}

lemma Soft.clipped (h : P.Soft) : P.Clipped :=
  let ⟨_, hb, h1, _⟩ := h; ⟨_, hb, h1⟩

/-- Trim away a small slab, with arbitrarily small rank loss. -/
lemma Soft.trim (h : P.Soft) (hf : f ≠ 0) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ s, rk (P s).coeHom < r ∧ ∀ x ∈ closure (sᶜ).carrier, f x ≠ a := by
  obtain ⟨b, hb, -, d, hd⟩ := h
  obtain ⟨e, anti, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let s n := slab f (a - e n) (a + e n)
  let t n := (s n ⊓ b).carrier
  have l := tendsto_measure_iInter_atTop (μ := volume) (s := t)
    (fun n => (measurable_zone _).nullMeasurableSet)
    (by
      intro i j hij x hx
      exact ⟨mem_slab.mpr (Set.Ico_subset_Ico (by linarith [anti.antitone hij])
        (by linarith [anti.antitone hij]) (mem_slab.mp hx.1)), hx.2⟩)
    ⟨0, (volume_zone_lt (hb.mono inf_le_right)).ne⟩
  have zero : volume (⋂ n, t n) = 0 := by
    apply measure_mono_null _ (hyperplane_zero hf a)
    intro x hx
    have : |f x - a| ≤ 0 := ge_of_tendsto' lim (fun n => by
      obtain ⟨hl, hu⟩ := mem_slab.mp (Set.mem_iInter.mp hx n).1
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  rw [zero] at l
  have l' := ((ENNReal.tendsto_toReal (by simp)).comp l).const_mul d
  rw [ENNReal.toReal_zero, mul_zero] at l'
  obtain ⟨n, hn⟩ := (l'.eventually_lt_const hr).exists
  refine ⟨s n, (hd _).trans_lt hn, ?_⟩
  intro x hx he
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hx
    (f ⁻¹' Set.Ioo (a - e n) (a + e n)) (isOpen_Ioo.preimage (continuous_form _))
    (Set.mem_preimage.mpr (by rw [he]; exact ⟨by linarith [pos n], by linarith [pos n]⟩))
  exact hy' (mem_slab.mpr ⟨hy.1.le, hy.2⟩)

variable {m : End X} {s t : Zone I}

/-- When extracting a contact pair, we may avoid a target hyperplane. -/
lemma find_contact_left (hp : P.Clipped) (hq : Q.Soft)
    (h : Q t * m * P s ≠ 0) (hf : f ≠ 0) (a : ℝ) :
    ∃ x ∈ closure s.carrier, ∃ y ∈ closure t.carrier, P.Contact Q m x y ∧ f y ≠ a := by
  let n := Q t * m * P s
  obtain ⟨u, hu, hu'⟩ := hq.trim hf a (r := rk n.coeHom) ((rk_pos _).mpr h)
  have live : Q (uᶜ ⊓ t) * m * P s ≠ 0 := by
    rw [Q.inf, mul_assoc (Q uᶜ), mul_assoc (Q uᶜ)]
    change Q uᶜ * n ≠ 0
    rw [Q.compl, sub_mul, one_mul]
    intro he
    have le : rk (Q u * n).coeHom ≤ rk (Q u).coeHom := rk_comp_le_right _ _
    rw [← sub_eq_zero.mp he] at le
    exact hu.not_ge le
  obtain ⟨x, hx, y, hy, k⟩ := find_contact hp hq.clipped live
  exact ⟨x, hx, y, closure_mono (show uᶜ ⊓ t ≤ t from inf_le_right) hy, k,
    hu' y (closure_mono (show uᶜ ⊓ t ≤ uᶜ from inf_le_left) hy)⟩

/-- A nonzero arrow sees a contact away from a source hyperplane. -/
lemma exists_contact_right (hp : P.Soft) (hq : Q.Clipped) (h : m ≠ 0)
    (hf : f ≠ 0) (a : ℝ) :
    ∃ x y, P.Contact Q m x y ∧ f x ≠ a := by
  obtain ⟨u, hu, hu'⟩ := hp.trim hf a (r := rk m.coeHom) ((rk_pos _).mpr h)
  have live : Q ⊤ * m * P uᶜ ≠ 0 := by
    rw [Q.top, one_mul, P.compl, mul_sub, mul_one]
    intro he
    have le : rk (m * P u).coeHom ≤ rk (P u).coeHom := rk_comp_le_left _ _
    rw [← sub_eq_zero.mp he] at le
    exact hu.not_ge le
  obtain ⟨x, hx, y, -, k⟩ := find_contact hp.clipped hq live
  exact ⟨x, y, k, hu' x hx⟩

end Glass

namespace Geometry

variable (D : Geometry I X)

lemma soft (m) : (D.glass m).Soft :=
  ⟨_, bdd_cell D.c m, by simp [glass_apply], D.density, D.rk_proj m⟩

lemma cut_zero_of_volume {s} (h : volume (s : Zone I).carrier = 0) : D.cut s = 0 := by
  have z (m) : D.proj m s = 0 := by
    apply (rk_eq_zero (End.coeHom (D.proj m s))).mp
    rw [D.rk_proj, vol, measureReal_def, measure_mono_null (fun _ hx => hx.1) h]
    simp
  rw [D.cut_eq, show (fun m => D.proj m s) = 0 from funext z, map_zero]

lemma cut_congr_ae {s t} (h : ∀ᵐ x ∂volume, x ∈ (s : Zone I) ↔ x ∈ (t : Zone I)) :
    D.cut s = D.cut t := by
  have k (a b : Zone I) (e : ∀ᵐ x ∂volume, x ∈ a → x ∈ b) :
      D.cut a = D.cut (a ⊓ b) := by
    have z : D.cut (a ⊓ bᶜ) = 0 := D.cut_zero_of_volume
      (measure_mono_null (by intro x hx k; exact hx.2 (k hx.1)) (ae_iff.mp e))
    rw [D.cut_inf, D.cut_compl, mul_sub, mul_one, ← D.cut_inf] at z
    exact sub_eq_zero.mp z
  exact (k s t (h.mono (fun _ => Iff.mp))).trans
    ((congrArg D.cut (inf_comm ..)).trans (k t s (h.mono (fun _ => Iff.mpr))).symm)

lemma cut_high_neg {f : Form I} (hf : f ≠ 0) (a : ℝ) :
    D.cut (high (-f) (-a)) = D.cut (high f a)ᶜ :=
  D.cut_congr_ae (by
    have h : ∀ᵐ x ∂volume, f x ≠ a := by simpa [ae_iff] using hyperplane_zero hf a
    filter_upwards [h] with x hx
    simpa using (hx.le_iff_lt))

lemma ne {f : Form I} (hf : f ≠ 0) (a u) : ∀ᶠ x in D.supp u, f x ≠ a := by
  have h : ∀ᶠ x in D.supp u, x ∉ high f a ⊓ high (-f) (-a) := by
    rw [D.outside, D.cut_inf, D.cut_high_neg hf, ← D.cut_inf]
    simp
  exact h.mono (fun x hx he => hx (by simp [he]))

lemma ne_ax (i : I) (a u) : ∀ᶠ x in D.supp u, x i ≠ a := D.ne (ax_ne_zero i) a u

end Geometry
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
