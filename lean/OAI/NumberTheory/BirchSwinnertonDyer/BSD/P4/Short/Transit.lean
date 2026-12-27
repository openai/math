module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Hang

/-!
# Return-trip width checks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Plus

variable {α I : Type} {u v : α → ℝ} [Fintype I]

/-- Width conditions on a residual twist D that let us use
a second short edge E. Here e is an upper bound for the width
test at y of the carrier; t is the width there.

We compare D to the **vacated** twist: width w instead
of t on y, while the carrier moves to z.
-/
structure Transit (v : α → ℝ) (E : Edge u) (D : Tw u (Plus I)) (m : Profile u I)
    (e t : Ctrl u ℝ) : Prop where
  width : D.width new = t
  gap : e + 3*E.ε ≤ t
  room : ∃ c, Air v D c ∧ append m (t-E.ε*E.w) ≤ c

def vacate (E : Edge u) (D : Tw u (Plus I)) (t : Ctrl u ℝ) : Tw u (Plus I) :=
  D - heft u new (t-E.w)

namespace Transit
variable {D : Tw u (Plus I)} {E : Edge u} {m : Profile u I} {e t : Ctrl u ℝ}
variable (h : Transit v E D m e t)
include h

omit h [Fintype I] in
theorem small [Fintype I] {D : Tw u (Plus I)} {E : Edge u} {m : Profile u I}
    {e t : Ctrl u ℝ} (h : Transit v E D m e t) : Small v t :=
  let ⟨_,ha,_⟩ := h.room
  h.width ▸ ha.width new

theorem vacate_width : (vacate E D t).width new = E.w := by
  simp [vacate,h.width]

omit h [Fintype I] in
theorem surplus [Fintype I] {D : Tw u (Plus I)} {E : Edge u} {m : Profile u I}
    {e t : Ctrl u ℝ} (h : Transit v E D m e t) :
    e + E.ε + E.ε ≤ t-E.ε*E.w := by
  have h₁ : E.w ≤ 1 := E.w_small.trans fun i =>
    (E.ε_small i).trans (by norm_num)
  have h₂ : E.ε*E.w ≤ E.ε := (mul_le_mul_of_nonneg_left h₁ E.ε_nonneg).trans (mul_one _).le
  rw [le_sub_iff_add_le]
  exact (add_le_add le_rfl h₂).trans ((by ring : e + E.ε + E.ε + E.ε = e + 3*E.ε).trans_le h.gap)

theorem gate : Gate v E new D (append m e) := by
  obtain ⟨c,hc,hle⟩ := h.room
  have hz := h.surplus.trans (hle new)
  refine ⟨⟨_,hc,?_,hz⟩⟩
  intro i
  cases i using Plus.cases with
  | old i => exact hle (old i)
  | new =>
    exact ((le_add_of_nonneg_right E.ε_nonneg).trans
      (le_add_of_nonneg_right E.ε_nonneg)).trans hz

theorem vacate_room :
    ∃ c, Air v (vacate E D t) c ∧ append m (E.w-E.ε*E.w) ≤ c := by
  obtain ⟨c,hc,hle⟩ := h.room
  refine ⟨_, hc.sub_rect rfl (temper_heft (h.small.sub (E.w_mild v)) _), fun i => ?_⟩
  cases i using Plus.cases with
  | old i => simpa using hle (old i)
  | new =>
    rw [append_new, Pi.sub_apply, width_heft_self]
    refine le_trans ?_ (sub_le_sub (hle new) le_rfl)
    rw [append_new]
    exact (by abel : E.w-E.ε*E.w = (t-E.ε*E.w)-(t-E.w)).le


theorem vacate_vacant :
    Vacant v (ends new) E (hang (vacate E D t) t) (append (append m 0) e) := by
  obtain ⟨c,hc,hle⟩ := h.vacate_room
  refine Vacant.mk₀ (hc.hang h.small) (by simp)
    (by simpa using h.vacate_width) (by simpa using hle new)
    (h.surplus.trans (sub_le_self _ (mul_nonneg E.ε_nonneg E.w_nonneg))) ?_
  intro i hi
  cases i using Plus.cases with
  | new => simp [Ends.set] at hi
  | old i =>
    cases i using Plus.cases with
    | new => simp [Ends.set] at hi
    | old i => exact hle (old i)

theorem wide : D.WideWith (append m e) :=
  h.gate.wide

theorem vacate_wide : (vacate E D t).WideWith (append m 0) :=
  ((hang.wide_iff ..).mp h.vacate_vacant.hot.room.wide).1

theorem reach (he : 0 ≤ e) : E.w ≤ t :=
  E.w_small.trans (((le_add_of_nonneg_left he).trans (le_add_of_nonneg_right E.ε_nonneg)).trans
    (h.surplus.trans (sub_le_self _ (mul_nonneg E.ε_nonneg E.w_nonneg))))

end Transit


/-- Put an adjusted seam on the extra axis, giving a residual twist.
Here t₀ is the y-width before adding the seam; t is the actual width there. -/
theorem Transit.residual {E : Edge u} (x : I) {D : Tw u I} {m c : Profile u I}
    {t₀ t e : Ctrl u ℝ} {s : Ctrl u Seam} {a b}
    (hc : Air v D c)
    (ht₀ : Small v t₀) (ht : t = t₀ + mass (rev s)) (he : e + 3*E.ε ≤ t)
    (hs : Ticket v s a b)
    (hb : b ≤ E.ε*E.w)
    (hx : m x ≤ c x + mass s - a)
    (ho : ∀ i, i ≠ x → m i ≤ c i) :
    Transit v E (hang D t₀ + Twist.pair (old x) new s) m e t := by
  classical
  refine ⟨by simp [ht], he,
    _,(hc.hang ht₀).edge (old_ne_new x) hs (by simp),?_⟩
  intro i
  cases i using Plus.cases with
  | old i =>
    by_cases h : i=x
    · subst i; simpa
    · simpa [h] using ho _ h
  | new => simpa [← ht] using sub_le_sub_left hb t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
