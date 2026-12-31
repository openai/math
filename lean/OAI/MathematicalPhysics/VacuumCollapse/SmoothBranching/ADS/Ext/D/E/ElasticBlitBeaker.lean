module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticBlitRail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealSession
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Integer rails

One common type of rail is an integer interval. Here we record how to put
the slow tag criterion on this interval. The key features are its length's exact
logarithmic price and unbounded ratio to the mesh: these give many interpolation
points separated on that scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

variable [Zoom]

structure Flows (k : J.Zed) (r : ℝ) : Prop where
  large (n : ℕ) : n ≤ k
  price : Price (-r) k.val
  low : Low (-r) k.val

variable {k : J.Zed} {r : ℝ}

namespace Flows

theorem real_le (h : Flows k r) (a : ℝ) : K.real a ≤ k.val := by
  obtain ⟨n, hn⟩ := exists_nat_ge a
  refine (K.real_strictMono.monotone hn).trans ?_
  simpa only [map_natCast, J.Zed.val_natCast] using J.Zed.val_le.mpr (h.large n)

theorem nonneg (h : Flows k r) : 0 ≤ k.val := by simpa using h.real_le 0

theorem sep (h : Flows k r) {x y : ℝ} (hxy : x < y) :
    Low (-r) ((K.real y * k.val).floor - (K.real x * k.val).floor) := by
  let s := (y - x)/2
  have hs : 0 < s := half_pos (sub_pos.mpr hxy)
  have hs' : 0 < K.real s := by simpa using K.real_strictMono hs
  have hh : 1 ≤ K.real s * k.val := by
    have q := mul_le_mul_of_nonneg_left (h.real_le s⁻¹) hs'.le
    simpa [← map_mul, hs.ne'] using q
  have t := (ExactPrice.real hs.ne').low.mul h.low
  rw [zero_add] at t
  apply t.of_abs_le
  rw [abs_of_nonneg ((zero_le_one).trans hh)]
  refine le_trans ?_ (le_abs_self _)
  have eql : K.real s + K.real s = K.real y - K.real x := by
    rw [← map_add, ← map_sub, add_halves]
  have q := congrArg (· * k.val) eql
  linarith only [q, hh, K.lt_floor_add_one (K.real y*k.val), K.floor_le (K.real x*k.val)]

def rail (h : Flows k r) : Rail where
  set := {t | IntK t ∧ |t| ≤ k.val}
  wage := r
  bound ht := h.price.of_abs_le (ht.2.trans (le_abs_self _))
  dense := by
    let e := orderIsoIooNegOneOne ℝ
    refine ⟨fun x => (K.real (e x) * k.val).floor, fun x => ⟨.floor _, abs_le.mpr ?_⟩, ?_⟩
    · constructor
      · refine k.int.neg.le_floor_iff.mpr ?_
        simpa using mul_le_mul_of_nonneg_right (K.real_strictMono (e x).2.1).le h.nonneg
      · refine (K.floor_le _).trans ?_
        simpa using mul_le_mul_of_nonneg_right (K.real_strictMono (e x).2.2).le h.nonneg
    intro x y hxy
    rcases lt_or_gt_of_ne hxy with l|l
    · simpa using (h.sep (show (e x).1 < (e y).1 from e.strictMono l)).neg
    · exact h.sep (e.strictMono l)

theorem tag (h : Flows k r) (z : k.set) : z.val.val ∈ h.rail.set :=
  ⟨z.val.int, by rw [← J.Zed.val_abs, J.Zed.val_le]; exact z.property⟩

theorem exists_tag (h : Flows k r) {t} (ht : t ∈ h.rail.set) :
    ∃ z : k.set, z.val.val = t :=
  ⟨⟨⟨t, ht.1⟩, J.Zed.mem_set.mpr (by rw [← J.Zed.val_le, J.Zed.val_abs]; exact ht.2)⟩, rfl⟩

theorem bridge (h : Flows k r) (f : K → KC) :
    h.rail.ok f ↔ Delicious (fun z : k.set => f z.val.val) := by
  constructor <;> intro a q <;> obtain ⟨P, p⟩ := a q
  · exact ⟨P, fun z _ => p _ (h.tag z)⟩
  · exact ⟨P, fun _ ht => by obtain ⟨z, rfl⟩ := h.exists_tag ht; exact p _ trivial⟩

theorem reindex (h : Flows k r) :
    ∃ back : K → k.set, ∀ z : k.set, back z.val.val = z := by
  obtain ⟨_, mem, _⟩ := h.rail.dense
  obtain ⟨z, _⟩ := h.exists_tag (mem 0)
  have : Nonempty k.set := ⟨z⟩
  exact Function.Injective.hasLeftInverse
    (show Function.Injective (fun z : k.set => z.val.val) from
      J.Zed.val_injective.comp Subtype.val_injective)

end Flows

namespace Delicious

variable [RailTheory]

theorem limit (h : Flows k r) {f : ℕ → k.set → KC} {g : k.set → KC}
    (a : ∀ n, Delicious (f n)) (b : ∀ z, Convs (fun n => f n z) (g z)) :
    Delicious g := by
  obtain ⟨e, he⟩ := h.reindex
  have l := Rail.ok.limit (r := h.rail) (f := fun n t => f n (e t)) (g := fun t => g (e t))
    (fun n => by rw [h.bridge]; simp_rw [he]; exact a n) (fun _ _ => b _)
  simpa only [h.bridge, he] using l

theorem inv (h : Flows k r) {f : k.set → KC}
    (a : Delicious f) (c : KC) (b : ∀ z, High 0 (c * f z - 1)) :
    Delicious (fun z => (f z)⁻¹) := by
  obtain ⟨e, he⟩ := h.reindex
  have l := Rail.ok.inv (r := h.rail) (f := fun t => f (e t))
    (by rw [h.bridge]; simp_rw [he]; exact a) c (fun _ _ => b _)
  simpa only [h.bridge, he] using l

variable {α R : Type} [Reps α R] {μ : MeasureZ α} {f : k.set → α → KC}

theorem integral (h : Flows k r) [μ.Local] [μ.Exhaust]
    (a : ∀ x ∈ μ.set, Delicious (fun z => f z x)) (b : ∀ z, IntegrableZ (f z) μ) :
    Delicious (fun z => ∫ᶻ x, f z x ∂μ) := by
  obtain ⟨e, he⟩ := h.reindex
  have l := Rail.ok.integral (r := h.rail) (f := fun t => f (e t))
    (fun x hx => by rw [h.bridge]; simp_rw [he]; exact a x hx) (fun _ _ => b _)
  simpa only [h.bridge, he] using l

theorem integral_finite (h : Flows k r) [μ.Finite]
    (a : ∀ x ∈ μ.set, Delicious (fun z => f z x)) (b : ∀ z, LiftsOn (f z) μ.set) :
    Delicious (fun z => ∫ᶻ x, f z x ∂μ) :=
  integral h a (fun z => (b z).integrableZ)

end Delicious

theorem flows_floor_mon (hr : 0 < r) : Flows (J.Zed.floor (mon (-r))) r := by
  have d : High (-r) (mon (-r) - (mon (-r)).floor) := by
    refine Price.high (Price.one.of_abs_le ?_) (neg_neg_of_pos hr)
    rw [abs_one, abs_of_nonneg (sub_nonneg.mpr (K.floor_le _))]
    exact sub_le_iff_le_add'.mpr (K.lt_floor_add_one _).le
  constructor
  · intro n
    rw [J.Zed.le_floor, J.Zed.val_natCast]
    exact (le_abs_self _).trans ((Price.natCast n).high (neg_neg_of_pos hr)).abs_lt_mon.le
  · simpa using (Price.mon _).sub d.price
  · simpa using (ExactPrice.mon _).low.sub d

theorem Place.Book.flows_cup [Request] [Design] [Forecast]
    (b : Place.Book) (hf : 0 < b.f) : Flows b.cup (b.i 2) := by
  have h : (1 : ℝ) < b.page.ratio := by exact_mod_cast b.page.one_lt_ratio
  exact flows_floor_mon (mul_pos hf
    (div_pos (pow_pos (Real.log_pos h) _) (lt_trans one_pos h)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
