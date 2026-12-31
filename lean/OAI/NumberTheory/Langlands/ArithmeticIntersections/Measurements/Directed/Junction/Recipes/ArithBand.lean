module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Band.Overlap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Copy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.ArithCaps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Slicer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Arithmetic junctions from slope window rules
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open scoped Ac ENNReal
open MeasureTheory Set Arith

structure Recipes (R : Arith) [Compatible R] [Truncates R] : Prop where
  hn (X : R.Bundle) t : X.fiber (R.trunc t X.obj) = X.hn.ge t
  rank_window (X : R.Bundle) {a b} (h : a ≤ b) :
    R.rk (Band.zone X.obj a b) = X.slope.real (Ico a b)
  mass (X : R.Bundle) : X.slope univ = ENNReal.ofReal X.rank
  bounds (X : R.Bundle) (a b : ℝ) :
    X.SlopesIn a b ↔ SlopeGE a X.obj ∧ SlopeLE b X.obj
  band (X : R.Bundle) (a b : ℝ) :
    X.SlopesIn a b ↔ ∀ᵐ x ∂(X.slope), x ∈ Icc a b
  gap (W : R.Bundle) {s} (h : W.SlopesIn (-s) s) (o : Bool) :
    Band.Gap (carry W.obj o) (carry W.obj (!o)) s
  point (a) : ∃ X : R.Bundle, X.slope = Measure.dirac a
  pair (X Y : R.Bundle) : ∃ Z : R.Bundle, Z.slope = X.slope + Y.slope
  rank_total {I : Type} [Fintype I] (X : I → R.B) :
    Bundle.rank (bipro X) = ∑ i, Bundle.rank (X i)

namespace Recipes

variable {R : Arith} [Compatible R] [Truncates R] (z : Recipes R)

omit [Compatible R] [Truncates R] in
theorem slopeLE {X : R.C} {b} (h : ∀ c > b, SlopeLT c X) : SlopeLE b X := by
  intro Y f hf
  have hc : Continuous (fun c => R.net c Y) := by unfold net; fun_prop
  apply le_of_tendsto (hc.continuousAt.mono_left
    (nhdsWithin_le_nhds (s := Ioi b)))
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (h c hc).le hf

set_option backward.isDefEq.respectTransparency.types false in
include z in
theorem fan (a : ℝ) : Copy.Fan R.gen (fun X => (Bundle.hn X).ge a) := by
  intro X Y f
  simp_rw [← z.hn]
  rw [show R.gen.map f = Bundle.map X Y (R.obj.map f) from rfl, ← Bundle.fiber_push]
  exact Bundle.monotone_fiber Y (Mor.sends_iff_push.mp (R.sends_trunc _ a))

omit [Compatible R] in
theorem fan' (a : ℝ) : Copy.Fan R.obj (fun X => R.trunc a (Bundle.obj X)) :=
  fun _ _ _ => Mor.sends_iff_push.mp (R.sends_trunc _ a)

section

variable {I : Type} [Fintype I]

include z

theorem total_slopes {a b} (X : I → R.B)
    (h : ∀ i, Bundle.SlopesIn (X i) a b) : Bundle.SlopesIn (bipro X) a b := by
  have hh := fun i => (z.bounds ..).mp (h i)
  erw [z.bounds]
  refine ⟨(R.trunc_eq_top_iff ..).mp (top_unique ?_), slopeLE fun c hc =>
    (R.trunc_eq_bot_iff ..).mp (bot_unique ?_)⟩
  · exact Copy.fan_top.le (fan' a) X fun i =>
      ((R.trunc_eq_top_iff ..).mpr (hh i).1).ge
  · exact (fan' c).le Copy.fan_bot X fun i =>
      ((R.trunc_eq_bot_iff ..).mpr ((hh i).2.lt hc)).le

theorem bounded_repeat (I : Type) [Fintype I] (X : R.B) (h : Bundle.BoundedSlopes X) :
    Bundle.BoundedSlopes (bipro (fun _ : I => X)) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,z.total_slopes _ (fun _ => h)⟩

theorem strict_repeat {A J B : R.B} {p : Mor A J} {i : Mor J B}
    (h : Strict (R := R) A J B p i) :
    Strict (R := R) (bipro (fun _ : I => A)) (bipro (fun _ : I => J))
      (bipro (fun _ : I => B)) (bipro.map (fun _ => p)) (bipro.map (fun _ => i)) := by
  exact {
    boundedA := z.bounded_repeat I _ h.boundedA
    boundedJ := z.bounded_repeat I _ h.boundedJ
    boundedB := z.bounded_repeat I _ h.boundedB
    epic := Copy.epic (F := R.obj) (fun _ : I => p) (fun _ => h.epic)
    satMono := Copy.sat (G := R.obj) (fun _ : I => i) (fun _ => h.satMono)
    push a := (z.fan a).push (fun _ : I => p) (fun _ => h.push a)
    pull a := (z.fan a).pull (fun _ : I => i) (fun _ => h.pull a)
  }

end

include z in
theorem law : (arithCaps R).Law where
  tensor X Y := R.rank_tensor _ _
  total := z.rank_total
  mono {X r s} h hrs := by
    have h' := (z.bounds X (-r) r).mp h
    exact (z.bounds ..).mpr ⟨h'.1.anti (neg_le_neg hrs), h'.2.mono hrs⟩
  tight_copies I _ h := z.total_slopes _ (fun _ => h)
  good {b} I _ h := by
    obtain ⟨J,p,i,hs,hq,hr⟩ := h
    refine ⟨(copies I J).obj, _, _, z.strict_repeat hs, ?_, ?_⟩
    · change bipro.map (fun _ : I => b.q) = _
      rw [hq]
      exact Copy.map_seq (fun _ => p) (fun _ => i)
    · change Bundle.rank (bipro (fun _ : I => b.U)) / 2 ≤
        Bundle.rank (bipro (fun _ : I => J))
      rw [z.rank_total, z.rank_total, Finset.sum_div]
      exact Finset.sum_le_sum fun _ _ => hr

open Band

set_option backward.isDefEq.respectTransparency.types false in
def window (X : R.B) (a b : ℝ) : Slice X :=
  letI := (zone_low (Bundle.obj X) a b).isBundle
  {
    top := Bundle.of (head (Bundle.obj X) a)
    obj := Bundle.of (zone (Bundle.obj X) a b)
    i := (R.trunc a (Bundle.obj X)).incl
    p := (span (Bundle.obj X) a b).proj
  }

set_option backward.isDefEq.respectTransparency.types false in
omit [Compatible R] in
theorem clean (X W : R.B) (a b : ℝ) : (window X a b).Clean W := by
  have hx := R.exact_right (Bundle.obj W)
  have hi := (hx (R.trunc a (Bundle.obj X)).short).monic
  have hp := (hx (span (Bundle.obj X) a b).short).epic
  constructor
  · intro T f g e
    exact hi.cancel.mp (show R.obj.map f ≫ₐ _ = R.obj.map g ≫ₐ _ from e)
  · intro T f g e
    exact hp.cancel.mp (show _ ≫ₐ R.obj.map f = _ ≫ₐ R.obj.map g from e)

set_option backward.isDefEq.respectTransparency.types false in
include z in
theorem allows (X Y W : R.B) {s} (hw : Bundle.SlopesIn W (-s) s) (a b : ℝ) (o : Bool) :
    Slice.Allows W o (window X a b) (window Y (a-s) (b-s)) := by
  intro f
  have exact_carry : ∀ o, (carry (Bundle.obj W) o).Exact := by
    rintro (_|_)
    · exact R.exact_right _
    · exact fun _ _ _ _ _ h => h
  cases o
  · exact desc (X := Bundle.obj X) (Y := Bundle.obj Y)
      (exact_carry _) (exact_carry _) (z.gap W hw false) a b f
  · exact desc (X := Bundle.obj X) (Y := Bundle.obj Y)
      (exact_carry _) (exact_carry _) (z.gap W hw true) a b f

include z in
theorem window_bounds (X : R.B) (a b) :
    Bundle.SlopesIn (window X a b).obj a b :=
  (z.bounds ..).mpr ⟨zone_high (Bundle.obj X) a b, (zone_low (Bundle.obj X) a b).le⟩

include z in
theorem shift (X : R.B) {a b c d} (ca : c ≤ a) (ad : a ≤ d) (db : d ≤ b)
    (hm : Bundle.rank (window X a b).obj / 2 ≤ (Bundle.slope X).real (Ico a d)) :
    ∃ q, (window X a b).Shift (window X c d) q ∧ (arithCaps R).good q := by
  let A : R.Bundle := (window X a b).obj
  let B : R.Bundle := (window X c d).obj
  let U := R.trunc a B.obj
  let J := Bundle.of U.obj
  obtain ⟨h,p,hi,hp,he,hpush⟩ := overlap (Bundle.obj X) ca db
  have hj : J.SlopesIn a d := (z.bounds ..).mpr
    ⟨R.trunc_ge a B.obj, ((z.bounds B ..).mp (z.window_bounds X c d)).2.sub U.incl_monic⟩
  have st : Strict A J B p U.incl := {
    boundedA := (z.window_bounds X a b).boundedSlopes
    boundedJ := hj.boundedSlopes
    boundedB := (z.window_bounds X c d).boundedSlopes
    epic := he
    satMono := by
      refine ⟨U.incl_monic, ?_⟩
      rw [Sb.range_incl]
      exact (R.trunc_lt a B.obj).isBundle
    push t := by
      erw [← z.hn, ← z.hn, ← Bundle.fiber_push]
      exact congrArg J.fiber (hpush t)
    pull t := by
      rw [← z.hn, ← z.hn, ← Bundle.fiber_pull]
      exact congrArg J.fiber (pull_high B.obj a t)
  }
  refine ⟨_, ⟨h,hi,hp⟩, J, p, U.incl, st, rfl, hm.trans ?_⟩
  rw [← z.rank_window X ad, ← rank_overlap _ ca ad]
  exact le_refl _

include z in
theorem templates : HasTemplates (arithCaps R) := by
  refine Slicer.hasTemplates _ fun W s hs hw => ⟨{
    μ := Bundle.slope
    finite X := inferInstance
    tensor X := Compatible.convolution X W
    band := (z.band ..).mp hw.tight
    mass := z.mass W
    point := z.point
    pair := z.pair
    slice := fun X a => window X a (a+4*s)
    clean := fun X a => clean X W _ _
    rank := fun X a => z.rank_window X (by linarith)
    tight := ?_
    allows := ?_
    overlap := ?_
  }⟩
  · intro X a h h'
    exact (z.bounds ..).mpr
      ⟨(zone_high (Bundle.obj X) _ _).anti (by linarith),
        (zone_low (Bundle.obj X) _ _).le.mono (by linarith)⟩
  · intro X Y a o
    rw [show a-s+4*s = a+4*s-s by ring]
    exact z.allows X Y W hw.tight a _ o
  · intro X hm
    rw [show -2*s + 4*s = 2*s by ring]
    exact z.shift X (by linarith) (by linarith) (by linarith) hm

end Recipes

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction
