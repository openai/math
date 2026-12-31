module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Ribbon
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Rails
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Rail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Read
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Tilt

/-!
Riding a ribbon with bids for posted prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {X Y Z : Raw p Ls} {r : Ribbon}
variable {d b τ : ℝ} {F G : Plane → ℝ}

/-- A raw signal literally supported in the ribbon at baseline d. -/
abbrev Rides (w : World D) (X : Raw p Ls) (r : Ribbon) (d : ℝ) :=
  w.Rails X r.l r.u d

/-- The profile dominates F everywhere. -/
def Posted (M : Model D.rawData) (a : Apt N) (w : World D) (X : Raw p Ls)
    (F : Plane → ℝ) : Prop :=
  ∀ q, ↑(F q) ≤ level a (M.val w 0 X) q

lemma Posted.mono (h : Posted M a w X F) (k : G ≤ F) : Posted M a w X G :=
  fun q => (WithTop.coe_le_coe.mpr (k q)).trans (h q)

lemma Posted.max (h : Posted M a w X F) (k : Posted M a w X G) :
    Posted M a w X (fun q => max (F q) (G q)) := by
  intro q; rw [WithTop.coe_max]; exact max_le (h q) (k q)

lemma Posted.stock (h : Posted M a w X F) (C : Cell Plane) :
    Stock a (M.val w 0 X) C F := .of_forall fun q _ => h q

lemma Across.on [SpectrumLaw M] {s t} {x : M.A w s} {y : M.A w t} (h : Across a x y) {C}
    (hx : (M.cuts w s a).On C x) : (M.cuts w t a).On C y :=
  on_iff.mpr ((on_iff.mp hx).mono fun q k hq => by rw [← level_tilt h.symm, k hq, top_add])

variable [Engine] [Nontrivial N] [Good M]

lemma Posted.extend (h : Posted M a w X F) (hv : w ≤ v) (hx : w.Live 0 X) :
    Posted M a v X F := by
  rw [Posted,← Good.map_val hv hx]
  exact fun q => (h q).trans (level_map ..)

lemma posted_const_iff :
    Posted M a w X (fun _ => d) ↔ Grade (M.val w 0 X) d :=
  ⟨fun h => (grade_iff a).mpr (.of_forall h),fun g => level_base g a⟩

lemma posted_read_iff (hx : w.Compact X) (f : Price) :
    Posted M a w X (eval f) ↔ w.Read (a.site f.1) X f.2 := by
  have h : a.atTime 0 f.1 = a.site f.1 := by simp [Apt.atTime,Apt.site]
  rw [← h]; exact (read_iff_level (M := M) hx ..).symm

namespace Rides
variable (M a)

lemma on_zero (hx : Rides w X r d) : (M.cuts w 0 a).On r.cell (M.val w 0 X) :=
  (Good.on_left hx.left _ r.l_ne).inf (Good.on_right hx.right _ r.u_ne)

lemma on (hx : Rides w X r d) (t) : (M.cuts w t a).On r.cell (M.val w t X) :=
  (across _ (Good.rel_val hx.compact ..)).on (hx.on_zero ..)

lemma post (hx : Rides w X r d) : Posted M a w X (fun _ => d) :=
  posted_const_iff.mpr ((grade_val (hx.live _) d).mpr hx.val)

variable {M a}

lemma posted (hx : Rides w X r d) (hc : Continuous F)
    (h : Stock a (M.val w 0 X) r.cell F) : Posted M a w X F := by
  have h' : ∀ᶠ q in field, q ∈ r.cell → ↑(F q) ≤ level a (M.val w 0 X) q :=
    field_iff.mpr ⟨h,fun e => (r.nc e).elim⟩
  intro q
  refine field_bound (Cell.mem_top _) hc.continuousAt ?_
  filter_upwards [h',on_iff.mp (hx.on_zero M a)] with z k l _
  by_cases hz : z ∈ r.cell
  · exact k hz
  · rw [l hz]; exact le_top

end Rides

lemma rides_of_on (hx : w.Compact X)
    (ho : (M.cuts w 0 a).On r.cell (M.val w 0 X))
    (hg : Grade (M.val w 0 X) d) : Rides w X r d := by
  have k (t c) (h : ∀ q ∈ r.cell, (t-0)*q.im ≤ (t-0)*c) :
      w.Val t X (d-(t-0)*c) := by
    refine (grade_val (M := M) (Data.Compact.live hx _) _).mp ?_
    have g := across a (Good.rel_val (M := M) hx 0 t)
    rw [← (g.on ho).proj_eq]
    exact tail_grade g hg fun q hq => sub_le_sub_left (h q hq) _
  exact ⟨fun _ ht => k _ _ fun _ hq =>
    mul_le_mul_of_nonpos_left (r.mem.mp hq).1.le (sub_nonpos.mpr ht),
    fun _ ht => k _ _ fun _ hq =>
    mul_le_mul_of_nonneg_left (r.mem.mp hq).2.le (sub_nonneg.mpr ht)⟩

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
