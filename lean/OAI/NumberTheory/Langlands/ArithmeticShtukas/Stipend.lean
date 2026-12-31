module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Register
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Race
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Fee
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Contact

/-!
# Year charge summary

The stipend to be entered on an Era auction receipt for an x,y lot.
Also its calculation as a sum of slot lengths in absolute colors.
All Windrose receipts use aperture `1`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Aero Supply PIT

variable {F : Type} [Field F] [NumberField F] {g : Config F}

namespace Swatch

abbrev optics (x : Swatch g) (t : Qty) := x.Length (x.shape.pack t)

lemma optics_apply (x : Swatch g) (t : Qty) (i) :
    x.optics t i = ∑ j ∈ x.shape, (t j : ℝ) * g.clock.len (x.color j) i :=
  x.shape.sum_attach (fun j => (t j : ℝ) * g.clock.len (x.color j) i)

lemma optics_mono {x y : Swatch g} {t : Qty} (l : x ≤ y) (h : x.shape.supports t) :
    y.optics t = x.optics t := by
  funext i
  rw [optics_apply,optics_apply,← Finset.sum_subset l.1]
  · exact Finset.sum_congr rfl fun j hj => by rw [l.2 j hj]
  · intro j _ hj
    rw [h _ hj, Rat.cast_zero,zero_mul]

lemma optics_add (x : Swatch g) (t u : Qty) :
    x.optics (t+u) = x.optics t + x.optics u := by
  funext i
  simp only [Pi.add_apply,optics_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

end Swatch

namespace Windrose

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {q p : Pole g K} {M : Type}

abbrev stipend (area : M → ℝ) (b : Spark g) (a : Pilot q p) (w : Coord g) (t : Qty) (ω : M) :=
  area ω * g.clock.fee w.xy.shape (pigment a.v w)
    (g.clock.speed (pigment a.v w b.hub)) ((1 : ℚ) : ℝ) (fun i => t i)

variable {b : Spark g} {a : Pilot q p} {w : Coord g} {x y : Qty} {area : M → ℝ}

lemma stipend_abs (l : lot b a w) (ω : M) :
    stipend area b a w x ω =
      area ω * g.clock.ctRR a.v.r (speed (a.box b)) (w.xy.optics x) 1 := by
  unfold stipend
  rw [Rat.cast_one,ClockData.fee_eq_ctRR,← add_neg_cancel a.v.r]
  congr 1
  refine g.clock.ctRR_add_shift _ _ _ ?_ (g.clock.polar_shift _ (fun i : w.xy.shape => w.color i) _)
  have k : w.color b.hub = (a.box b).center := l.center_left
  unfold pigment
  rw [k]
  exact g.clock.speed_shift _ _

lemma stipend_law {Ω} {s : Droit} (l : lot b a w) (v : area Ω = s.vol)
    (hx : w.x.shape.supports x) (hy : w.y.shape.supports y) :
    stipend area b a w (x+y) Ω =
      Meeting.mass s a.v (a.box b) (w.x.optics x + w.y.optics y) := by
  rw [stipend_abs l,v,Swatch.optics_add,Swatch.optics_mono w.left hx,Swatch.optics_mono w.right hy]

lemma stipend_mono {w'} (l : lot b a w) (l' : lot b a w') (le : w ≤ w')
    (hx : w.xy.shape.supports x) :
    stipend area b a w x = stipend area b a w' x := by
  funext ω
  rw [stipend_abs l,stipend_abs l',Swatch.optics_mono (Coord.xy_mono le) hx]

end Windrose
end OAI.NumberTheory.Langlands.ArithmeticShtukas
