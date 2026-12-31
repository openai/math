module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Stripe

/-!
# Triangle kernels

Area formula and two descriptions modulo zero loss:
as the join of boundary monomials, or the meet of boundary rectangles.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse.Film

open Section Filter
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

variable {g : Gap F} {p : Nat.Primes} {x : F} {r : ℝ}

variable {y : F} {s t : ℝ}
open Topology

lemma area_of_tests (f : Film g p x r) (hs : 0 < s) (ht : 0 ≤ t)
    (term : ∀ {a b}, 0 ≤ a → 0 ≤ b → a + s*b = t →
      g (F.monoCut p a b x) y = 0)
    (rect : ∀ {a b}, 0 ≤ a → 0 ≤ b → a + s*b = t →
      g y (F.rect p a b x) = 0) :
    g x y = ENNReal.ofReal (r * t^2 / (2*s)) := by
  have h : s * (t/s) = t := mul_div_cancel₀ _ hs.ne'
  have hb := div_nonneg ht hs.le
  rw [stripe_tail g p x y hb, term le_rfl hb (by simp [h]), add_zero,
    f.trapezoid s t le_rfl hb]
  · rw [zero_add,h]; congr 1
    ring
  intro v hv hv'
  have hw : 0 ≤ t - s*v :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hv' hs.le).trans_eq h)
  exact ⟨hw,term hw hv (sub_add_cancel ..),rect hw hv (sub_add_cancel ..)⟩

lemma triangle (f : Film g p x r) (hs : 0 < s) (ht : 0 ≤ t) :
    g x (F.triangle p s t x) = ENNReal.ofReal (r * t^2 / (2*s)) :=
  f.area_of_tests hs ht (fun ha hb e =>
    g.zero (F.monoCut_le_triangle p s ha hb e.ge _)) (fun _ _ e =>
    g.zero (F.triangle_le_rect p s hs.le e.le _))

/-- Triangle is a join even modulo zero loss. -/
lemma triangle_le (f : Film g p x r) (hs : 0 < s) (ht : 0 ≤ t)
    (h : ∀ {a b}, 0 ≤ a → 0 ≤ b → a + s*b = t →
      g (F.monoCut p a b x) y = 0) :
    g (F.triangle p s t x) y = 0 := by
  refine (ENNReal.add_right_inj (a := ENNReal.ofReal (r * t^2 / (2*s)))
    ENNReal.ofReal_ne_top).mp ?_
  conv_lhs =>
    rw [← f.triangle hs ht, ← g.inf (F.triangle p s t x), g.add (F.triangle_le ..) inf_le_left]
  rw [add_zero]
  exact f.area_of_tests hs ht (fun ha hb e => g.inf_zero.mpr
    ⟨g.zero (F.monoCut_le_triangle p s ha hb e.ge _),h ha hb e⟩) (fun _ _ e =>
    g.zero (inf_le_left.trans (F.triangle_le_rect p s hs.le e.le _)))

/-- Rectangle tests imply triangle contact at depth t. -/
lemma of_rect (f : Film g p x r) (hs : 0 < s) (le : y ≤ x)
    (h : ∀ {a b}, 0 ≤ a → 0 ≤ b → a + s*b < t →
      g y (F.rect p a b x) = 0) :
    g y (F.triangle p s t x) = 0 := by
  rcases le_or_gt t 0 with ht|ht
  · rw [F.triangle_nonpos p s ht]; exact g.zero le
  have lower : ENNReal.ofReal (r * t^2 / (2*s)) ≤ g x (y ⊔ F.triangle p s t x) := by
    have cont : Continuous (fun u : ℝ => ENNReal.ofReal (r * u^2 / (2*s))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    refine le_of_tendsto ((cont.tendsto t).mono_left (nhdsWithin_le_nhds (s := Set.Iio t))) ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (le_mem_nhds ht)] with u hut hu
    refine le_trans ?_ (g.anti_right (sup_le_sup le_rfl (F.triangle_anti p s (le_of_lt hut) x)))
    refine (f.area_of_tests hs hu (fun ha hb e =>
      g.zero ((F.monoCut_le_triangle p s ha hb e.ge x).trans le_sup_right)) (fun ha hb e =>
      g.sup_zero.mpr ⟨h ha hb (e.trans_lt hut),
        g.zero (F.triangle_le_rect p s hs.le e.le _)⟩)).ge
  refine le_zero_iff.mp ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    ((add_le_add lower le_rfl).trans ?_))
  rw [← g.split' le, f.triangle hs ht.le, add_zero]

/-- Extend contact at the starting object to its triangles. -/
lemma contact (f : Film g p x r) (hs : 0 < s) {d}
    (h : g x (F.triangle p s d y) = 0) (t : ℝ) :
    g (F.triangle p s t x) (F.triangle p s (t+d) y) = 0 := by
  rcases le_total t 0 with ht|ht
  · rw [F.triangle_nonpos p s ht]
    exact g.zero_trans h (g.zero (F.triangle_anti p s (add_le_of_nonpos_left ht) _))
  refine f.triangle_le hs ht fun {a b} ha hb e => ?_
  refine g.zero_trans ((f.cut a b _ _).trans h) (g.zero ?_)
  rw [add_comm, ← e]
  exact (F.rolls_triangle p s y).step d ha hb

/-- Gain against an intrinsic triangle is superadditive.
Split into two shifted pieces and a rectangle: all losses must
balance as their total equals the triangle area. -/
lemma gain_add (f : Film g p x r) (hs : 0 < s) {L}
    (h : F.Rolls p s L) (hle : ∀ t, L t ≤ x) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    g (L a) (F.triangle p s a x) + g (L b) (F.triangle p s b x) ≤
      g (L (a+b)) (F.triangle p s (a+b) x) := by
  let H t := F.triangle p s t x
  let Z t := L t ⊔ H t
  have hz : F.Rolls p s Z := h.sup (F.rolls_triangle p s x)
  have hu := div_nonneg ha hs.le
  let R := F.rect p b (a/s) x
  have area :
      g x R + (g x (H a) + g x (H b)) = g x (H (a+b)) := by
    have := f.nonneg
    unfold H R
    rw [f.rect hb hu, f.triangle hs ha, f.triangle hs hb,
      f.triangle hs (add_nonneg ha hb),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have sub :
      g x (Z (a+b)) ≤ g x R + (g x (Z a) + g x (Z b)) := by
    refine (g.triangle _ R _).trans (add_le_add le_rfl ((g.sup_left ..).trans
      (add_le_add ?_ ?_)))
    · rw [← f.cut b 0 x (Z a)]
      exact g.anti_right (by simpa using hz.step a hb (show 0 ≤ (0:ℝ) from le_rfl))
    · rw [← f.cut 0 (a/s) x (Z b)]
      exact g.anti_right (by simpa [mul_div_cancel₀ _ hs.ne', add_comm] using hz.step b le_rfl hu)
  have fin : g x (Z (a+b)) ≠ ⊤ := by
    refine ((g.anti_right (show H (a+b) ≤ Z (a+b) from le_sup_right)).trans_lt ?_).ne
    unfold H; rw [f.triangle hs (add_nonneg ha hb)]; exact ENNReal.ofReal_lt_top
  have eq t : g x (Z t) + g (L t) (F.triangle p s t x) = g x (H t) :=
    (g.split' (hle t) _).symm
  refine (ENNReal.add_le_add_iff_left fin).mp ((add_le_add sub le_rfl).trans_eq ?_)
  rw [add_assoc, add_add_add_comm (g x (Z a)), eq, eq, eq, area]

end OAI.NumberTheory.Langlands.BlochKato.Transverse.Film
