module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Scope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page.Exact

/-!
# Aperture profiles at passive surroundings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Page Filter
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime] {N L M X : Type} [Finite X]
variable {a : Apt N} {t : ℝ} {r : Reading p X}

section
variable [ProfileAPI] {g : Book N → Set L → Prop} {S : Spectrum p g} {x : L → X}

lemma recover {q : Plane} (hq : q ≠ 0) (hr : r.Valid) (hx : Bits g (0,t) x) :
    S.profile a t x r q =
      ⨆ d : Patch, ⨆ (_ : S.Accepts a t x r d.depth), d.val q := by
  refine le_antisymm ?_ (iSup₂_le fun _ h => h.2 q hq)
  refine le_of_forall_lt_imp_le_of_dense fun z hz => ?_
  obtain ⟨b,hb,hz,hb'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hz
  obtain ⟨c,hc,h⟩ := exists_chart hq (S.profile_lsc a t x hr q _ hb')
  let d : Patch := ⟨c,b,hb⟩
  refine le_iSup₂_of_le d ((d.accepts ..).mpr ⟨hx,fun _ g => (h g).le⟩) ?_
  rw [Patch.val,d.on hc]; exact hz.le

end

def Lens (w : Window p N) (L : Type) := ∀ n, Scope (w.c n).D.data L

namespace Lens

variable {w : Window p N} (v : Lens w L) [Finite L] [Finite M]

def state : w.State L := fun n => (v n).state

def focus (f : L → M) : Lens w M := fun n => (v n).focus f

lemma gap_focus (f : L → M) (z : w.State M) :
    w.gap (v.focus f).state z = w.gap v.state (w.pull f z) := by
  simp only [Window.gap,State.gapLim,state,focus,Window.pull,Scope.gap_focus]


theorem free_focus (f : L → M) (z : w.State M) :
    w.Free (v.focus f).state z ↔ w.Free v.state (w.pull f z) := by
  change w.gap _ _ = 0 ↔ w.gap _ _ = 0
  rw [v.gap_focus]

/-- Exact interpretation of aperture freeness. -/
theorem free_iff (z : w.State L) :
    w.Free v.state z ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in w.U, (v n).Budget (z n).val ε := by
  rw [Window.Free,State.free_iff, tendsto_order]
  refine ⟨fun h ε hε => (h.2 _ (ENNReal.ofReal_pos.mpr hε)).mono fun n g =>
    ((v n).state_budget hε.le).mpr g.le, fun h =>
    ⟨fun a ha => (ha.not_ge zero_le).elim, fun a ha => ?_⟩⟩
  obtain ⟨ε,hε,hε',hεa⟩ := ENNReal.lt_iff_exists_real_btwn.mp ha
  exact (h ε (ENNReal.ofReal_pos.mp hε')).mono fun n g =>
    (((v n).state_budget hε).mp g).trans_lt hεa

theorem held_focus (f : L → M) (u : M → X) (b) :
    w.Held (v.focus f).state b u ↔ w.Held v.state b (u ∘ f) := by
  rw [w.held_iff,w.held_iff,free_focus,w.pull_record]


variable [Nonempty L] [Nonempty M] [Nontrivial N] [VerticalSystem]
variable [VerticalSystem.Law] [DigitLaws] [ProfileAPI]

/-- Off-zero profile does not depend on alphabet aperture. -/
theorem profile_focus (f : L → M) (u : M → X) (hr : r.Valid)
    (hx : w.Held v.state (0,t) (u ∘ f)) {q} (hq : q ≠ 0) :
    (w.spectrum (v.focus f).state).profile a t u r q =
      (w.spectrum v.state).profile a t (u ∘ f) r q := by
  rw [recover hq hr ((v.held_focus ..).mpr hx), recover hq hr hx]
  simp_rw [← window_perfect _ _ hr, v.free_focus,w.pull_comp]

end Lens

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
