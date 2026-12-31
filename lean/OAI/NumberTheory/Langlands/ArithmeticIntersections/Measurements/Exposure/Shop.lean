module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Till
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Lens
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ResidentDefs

/-!
# Price-only interpretation of residence
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical Oscillator Filter

variable {p : ℕ} [Fact p.Prime] {N L M : Type} [Finite L] [Finite M]
variable {c : LocalScene p N}

/-- Price sockets allow all residents. -/
def Shop (c : LocalScene p N) (A : Scope c.D.data L) : Prop :=
  ∀ z, Resident c z → A.OpenTo z.val

namespace Shop

variable {A : Scope c.D.data L}

theorem of_kit (h : ∀ K, K.Good → Printed c K → A.OpenTo (bill c K .one)) :
    Shop c A := by
  intro z r
  refine Scope.openTo_approx fun d hd => ?_
  obtain ⟨K,t,k⟩ := r d hd
  exact ⟨_,(h K k.good k.printed).shift t, k.upper, k.lower⟩

end Shop

namespace Lens

variable {w : Window p N} (v : Lens w L)

def Shops : Prop := ∀ n, Shop (w.c n) (v n)

/-- Cash aperture. -/
def till : w.State L := fun n => (v n).till

/-- Price only: infinitesimal cost on every context. -/
def Pays (x : (n : ℕ) → Probe (w.c n).D.data L) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in w.U, (v n).Costs (x n) ε

theorem pays_focus (f : L → M) (x) :
    (v.focus f).Pays x ↔ v.Pays (fun n => (x n).pull f) := by
  simp [Pays, focus, Scope.focus_costs]

variable {v} {z : w.State L}

theorem pays_of_free (hz : w.Free v.till z) : v.Pays (fun n => (z n).val) := by
  rw [Window.Free, State.free_iff, tendsto_order] at hz
  intro ε hε
  filter_upwards [hz.2 _ (ENNReal.ofReal_pos.mpr hε)] with n h
  exact (v n).costs_of_le ((Probe.gap_le_ofReal_iff hε.le).mp h.le)

theorem free_iff_pays (hz : ∀ n, (v n).OpenTo (z n).val) :
    w.Free v.till z ↔ v.Pays (fun n => (z n).val) := by
  refine ⟨pays_of_free, fun h => ?_⟩
  rw [Window.Free, State.free_iff, tendsto_order]
  refine ⟨fun a ha => (ha.not_ge zero_le).elim, fun a ha => ?_⟩
  obtain ⟨ε,hε,hε',hεa⟩ := ENNReal.lt_iff_exists_real_btwn.mp ha
  filter_upwards [h ε (ENNReal.ofReal_pos.mp hε')] with n g
  exact (((v n).toll (hz n) hε).mpr g).trans_lt hεa

theorem Shops.free (h : v.Shops) (hz : ∀ n, Resident (w.c n) (z n)) :
    w.Free v.till z ↔ v.Pays (fun n => (z n).val) :=
  free_iff_pays (fun n => h n _ (hz n))

end Lens
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
