module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Rigging.Pilot
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Clutch

/-!
# Synchronizing the two pilots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch


open LatticeModifications Sweep ArithmeticGeometry.Langlands.Slot UpperHalfPlane

lemma tighter_fits {m : Meter} {v w : Watch} (h : v.Fits m) (le : w.r ≤ v.r) :
    w.Fits m :=
  fun a b => h (a.trans le) (b.trans (mul_le_mul_of_nonneg_left le (by norm_num)))

lemma cofit {m n : Meter} (x : m.OK) (y : n.OK) :
    ∃ w : Watch, w.Fits m ∧ w.Fits n := by
  obtain ⟨v, hv⟩ := Meter.watch x
  obtain ⟨w, hw⟩ := Meter.watch y
  rcases le_total v.r w.r with h|h
  · exact ⟨v, hv, tighter_fits hw h⟩
  · exact ⟨w, tighter_fits hv h, hw⟩

-- Same proof as Rigging.OK.ready (copied and parameterized to take
-- any fitting watch).
lemma pilots [Probe.PricingAPI] {r : Rigging} (ok : r.OK)
    (G : Grid) (size : ℕ) {w : Watch} (hw : w.Fits r.meter) :
    ∃ k, r.Pilots ⟨G,r.meter,w,k,size⟩ := by
  choose k one ask using fun n => ok.2 (G.label (n+1))
    (w.spot G.d (G.label (n+1))) |(G.label n : ℝ)|
  refine ⟨k,⟨ok.1,hw,one⟩,rfl,?_⟩
  intro n η hη
  obtain ⟨ε,p,t⟩ := ask n η hη
  obtain ⟨v,a,h⟩ := Meter.small_box ok.1 (margin_pos n)
    ((margin_le n).trans (by norm_num)) I.im_pos
  refine ⟨min ε (min w.r v), ?_, ?_⟩
  · have := w.pos
    positivity
  intro X Y c σ ξ live ha he hx l range
  rw [le_min_iff, le_min_iff] at ha he
  refine ⟨⟨range, ⟨ha.2.1,?_⟩, h ha.2.2 (by rw [abs_zero]; exact a.le) le_rfl, l⟩, ?_⟩
  · exact (sub_le_iff_le_add'.mp he.2.1)
  · have po : 0 ≤ c.offset := sub_nonneg.mpr (by exact_mod_cast live.ty)
    exact live.promise _ _ _ _ _ _ t ha.1
      (by rw [abs_of_nonneg po]; exact he.1) (hx.trans (min_le_left ..))

/-- Port seen at either end of a piloted step. Only the watch needs
to be synchronized across pilots. -/
def port (X : Inn) (G : Grid) (w : Watch) (n : ℕ) : Port X.slot :=
  X.port ⟨G,⟨1,1⟩,w,fun _ => 1,0⟩ n

lemma port_eq (X : Inn) (r : Schedule) (n : ℕ) :
    port X r.G r.w n = X.port r n := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
