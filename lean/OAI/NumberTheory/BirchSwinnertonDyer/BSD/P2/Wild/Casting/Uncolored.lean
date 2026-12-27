module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Recolor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Quadratic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.GlassBell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.GlassSun

/-!
# Displacements at nonzero times
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise

variable {F L : Level} {C : Casting} {ω : Sample}

/-- The coefficients on the uncolored time axis work at all glass tests. -/
structure Axis (C : Casting) (ω : Sample) (a : Place ℚ → ℝ) : Prop extends C.Scene ω where
  nn (u) : 0 ≤ a u
  clear {F : Level} (w : Place F) : Glass w → C.Clear ω w (a (w.below ℚ))
  sky (F p) : Splits F p → C.xi F ω (shadow F (.finite p)) = 0

variable {w : Place F}

lemma Glass.detect (g : Glass w) : Detect w := by
  cases w
  · exact g.detect_finite
  · exact detect_arch _

lemma Law.clears (h : C.Law) (g : Glass w) : C.Clears w := by
  cases w
  · exact g.clears_finite h
  · exact h.sun _ g

lemma Law.coherent (h : C.Law) (u : Place ℚ) :
    ∃ c, UnitPaid C.P c ∧ ∀ᵐ ω ∂C.P, ∀ (F : Level) (w : Place F),
      Glass w → w.below ℚ = u → C.Clear ω w (c ω) := by
  obtain ⟨L,x,g,rfl⟩ := some_test u
  obtain ⟨c,hc,v⟩ := h.clears g
  use c,hc
  simp only [ae_all_iff,eventually_imp_distrib_left]
  intro F w gw we
  obtain ⟨b,hb,v'⟩ := h.clears gw
  filter_upwards [v,v',h.scene] with ω cl cl' S
  rwa [cl.unique g g.detect cl' gw S we (hc.nonneg _) (hb.nonneg _)]

lemma no_shadow {p} (eq : w.below ℚ = .finite p) (split : Splits F p)
    {μ : Measure F.Time} (sup : ∀ᵐ x ∂μ, x.g • w = w) (u) :
    μ (shadow F u) = 0 :=
  measure_mono_null (fun x m h => m.2 (split _ eq x.g h)) (ae_iff.mp sup)

lemma sky (C : Casting) (F p) (h : Splits F p) :
    ∀ᵐ ω ∂C.P, C.xi F ω (shadow F (.finite p)) = 0 := by
  have k (w : Place F) : gamma F w (shadow F (.finite p)) = 0 := by
    by_cases eq : w.below ℚ = .finite p
    · exact no_shadow eq h (ae_gamma_smul ..) _
    exact measure_mono_null inter_subset_left (gamma_wrong _ eq)
  have paid := C.paid_xi (shadow_meas F (.finite p))
  apply (lintegral_eq_zero_iff' paid.meas).mp
  simp [paid.mean,gammaTotal_apply,k]

theorem Law.axis (h : C.Law) :
    ∃ a : Place ℚ → Sample → ℝ, (∀ u, UnitPaid C.P (a u)) ∧
      ∀ᵐ ω ∂C.P, C.Axis ω (fun u => a u ω) := by
  choose a ha s using h.coherent
  use a,ha
  filter_upwards [h.scene,ae_all_iff.mpr s,
    ae_all_iff.mpr fun F => ae_all_iff.mpr fun p => ae_all_iff.mpr (C.sky F p)]
    with ω S k d
  exact ⟨S,fun u => (ha u).nonneg ω, fun w g => k _ _ w g rfl,d⟩

namespace Axis
variable {a : Place ℚ → ℝ} (A : C.Axis ω a) {u : Place ℚ}
include A

lemma value (F : Level) {s} (hs : MeasurableSet s) (sub : s ⊆ window u) :
    C.xi F ω (box F s) = ENNReal.ofReal (a u) * gammaTotal F (box F s) := by
  obtain ⟨L,x,g,rfl⟩ := some_test u
  exact (A.clear x g).axis g A.toScene F hs sub

lemma off (F : Level) (h : a u = 0) : C.xi F ω (box F (window u)) = 0 := by
  rw [A.value F (window_meas u) Subset.rfl,h,ENNReal.ofReal_zero,zero_mul]

lemma eclipse (g : Glass w) (e : w.below ℚ = u) (z : C.xi F ω (shadow F u) = 0) :
    a u = 0 := by
  subst u
  obtain ⟨s,-,sub,pos⟩ := g.detect
  rw [Agree.apply (A.clear w g) (t := shadow F _) inter_subset_left,Measure.smul_apply,
    smul_eq_mul,mul_eq_zero] at z
  rcases z with z|z
  · exact (ENNReal.ofReal_eq_zero.mp z).antisymm (A.nn _)
  · exact (pos (measure_mono_null (inter_subset_inter_left _ (box_mono sub)) z)).elim

lemma separate (lit : C.Lit ω w) (ne : w.below ℚ ≠ u) : a u = 0 := by
  cases w with
  | finite v =>
    obtain ⟨L,x,g,e,sp⟩ := split_test (v.below ℚ) u ne
    obtain ⟨y,k,b,-⟩ := lit.atLevel L
    exact A.eclipse g e (no_shadow b sp (A.support _ _ k) _)
  | infinite v =>
    cases u with
    | infinite _ => exact (ne (congrArg Place.infinite (Subsingleton.elim ..))).elim
    | finite p =>
      obtain ⟨L,x,g,e⟩ := some_test (.finite p)
      obtain ⟨M,-,-,-,sp⟩ := split_test p _ ne.symm
      apply A.eclipse g e
      rw [A.shadow_eq lit L, ← A.shadow_eq lit M]
      exact A.sky M p sp

lemma complete (lit : C.Lit ω w) (cl : C.Clear ω w (a (w.below ℚ))) :
    Agree (C.xi F ω) (ENNReal.ofReal (a (w.below ℚ)) • gamma F w) (box F {0}ᶜ) := by
  apply (A.inverts F).assemble (.gamma_smul _ _)
  intro u
  by_cases e : w.below ℚ = u
  · subst u; exact cl
  · exact Agree.of_null (A.off _ (A.separate lit e)) (by simp [gamma_wrong _ e])

end Axis

/-- Alignment of coefficients with literal durations even on the residual event. -/
structure TrueAxis (C : Casting) (ω : Sample) (a : Place ℚ → ℝ) : Prop extends C.Axis ω a where
  aligned {F : Level} (w : Place F) : Glass w → C.e F w ω = a (w.below ℚ)

theorem Law.trueAxis (h : C.Law) :
    ∀ᵐ ω ∂C.P, ∃ a, C.TrueAxis ω a := by
  obtain ⟨a,ha,s⟩ := h.axis
  have eq (F : Level) (w : Place F) (g : Glass w) :
      ∀ᵐ ω ∂C.P, C.e F w ω = a (w.below ℚ) ω :=
    h.press_one g.mass (ha _) (s.mono fun _ A lit =>
      onLine_of_nonzero _ _ _ (A.complete lit (A.clear w g)))
  filter_upwards [s,ae_all_iff.mpr fun F => ae_all_iff.mpr fun w => ae_all_iff.mpr (eq F w)]
    with ω A p
  exact ⟨_,A,p _⟩

namespace TrueAxis
variable {a : Place ℚ → ℝ} (A : C.TrueAxis ω a)
include A

lemma zero_residual (res : ω ∈ C.residual) (u) : a u = 0 := by
  obtain ⟨L,x,g,rfl⟩ := some_test u
  rw [← A.aligned x g,dark res]

lemma dark_nz (res : ω ∈ C.residual) (F : Level) : C.xi F ω (box F {0}ᶜ) = 0 := by
  have z : Inverts (0 : Measure F.Time) := by simp [Inverts]
  have k := (A.inverts F).assemble z (fun u =>
    Agree.of_null (A.off _ (A.zero_residual res u)) (by simp))
  exact (k.apply Subset.rfl).trans (by simp)

/-- Uncolored displacement law off time 0. -/
lemma uncolored (lit : C.Lit ω w) {s : Set ℝ} (hs : MeasurableSet s) (ne : 0 ∉ s) :
    C.xi F ω (box F s) = ENNReal.ofReal (C.e F w ω) * gamma F w (box F s) := by
  obtain ⟨L,v,g,e⟩ := some_test (w.below ℚ)
  have f : F ≤ F ⊔ L := le_sup_left
  have l : L ≤ F ⊔ L := le_sup_right
  obtain ⟨x,k,rfl⟩ := lit.lift f
  have b : Level.below l x = v :=
    g.unique (by rw [e, Level.below_base, Level.below_base])
  subst v
  have aL := A.complete (k.below l) (A.clear _ g)
  rw [← A.aligned _ g, k.e_below] at aL
  have hL := aL.apply (box_mono (subset_compl_singleton_iff.mpr ne))
  rw [Measure.smul_apply, smul_eq_mul, ← A.project l _ (box_meas hs) ne,
    ← gamma_preimage_restr _ x l (box_meas hs) ne, pull_box] at hL
  rw [k.e_below, ← A.project f _ (box_meas hs) ne,
    ← gamma_preimage_restr _ x f (box_meas hs) ne, pull_box]
  exact hL

/-- At infinity even colors are recovered now. -/
lemma dawn {v : IPlace F} (lit : C.Lit ω (.infinite v)) :
    Agree (C.xi F ω) (ENNReal.ofReal (C.e F (.infinite v) ω) • gamma F (.infinite v))
      (box F {0}ᶜ) := by
  obtain ⟨L,_|y,g,e⟩ := some_test ((Place.infinite v).below ℚ)
  · cases e
  obtain ⟨z,-,b,d⟩ := lit.atLevel L
  rw [← d,g.unique (b.trans e.symm), A.aligned _ g,e]
  apply A.complete lit
  rw [← e]
  exact A.recolor_clear lit (A.clear _ g)

end TrueAxis

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
