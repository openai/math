module

public import OAI.NumberTheory.Langlands.EN.Em.Direct

/-!
# Padding and tags

P7 wave-entropy `Wflag:prop:EN3-tag`.

* `EmPaddingTheorem`: Combining the grades in flag coordinates
  gives an emitter provided the grades are temperature-separated,
  the quotient hotter. The sandwich properties we include describe
  this emitter relative to others on either side of the threshold.
* Padding: quotient with an anchor at a lower bound, or kernel with
  an anchor at an upper bound. These are special cases. In fact they
  are exactly operations we already have, `inverse` and `forward`.
* The common instance (taking one grade hottest and the other coldest)
  gives the tag (`badge`) in a bounded interval. Grading is realized by
  meeting or joining with it.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open ALab

/-- Padding theorem.
If the grades are separated, they combine to a split emitter `w`.
It dominates all emitters with upper cap at the separating threshold
and sufficiently low kernel grade, and similarly on the other side. -/
class EmPaddingTheorem : Prop extends EmErrorTheorem where
  sandwich {K : LabelKit} {G : Geo K} [Control G] [Split G]
    {A L Q} (p : Flag A L Q)
    {q : Em G Q} {k : Em G A} {t : ℝ}
    (hq : Em.c G Q t ≤ q) (hk : k ≤ Em.c G A t) :
    ∃ w : Em G L,
      push p.coord w.state = q.state ⊗ₑ k.state ∧
      (∀ x, x ≤ Em.c G L t → x.ker p ≤ k → x ≤ w) ∧
      (∀ x, Em.c G L t ≤ x → q ≤ x.quot p → w ≤ x)

namespace Em

variable {K : LabelKit} {G : Geo K} {A L Q : ALab K}
variable (p : Flag A L Q) {x : Em G L} {q : Em G Q} {k : Em G A} {a b : ℝ}

section Core

variable [EmCore G]

theorem eq_of_le_of_grades {y : Em G L} (h : x ≤ y)
    (hq : y.quot p ≤ x.quot p) (hk : y.ker p ≤ x.ker p) : x = y := by
  apply eq_of_le_of_rk_ge h
  rw [← y.rk_quot_add_ker p, ← x.rk_quot_add_ker p]
  exact add_le_add (rk_mono hq) (rk_mono hk)

theorem c_le_quot (hx : c G L a ≤ x) : c G Q a ≤ x.quot p :=
  (quot_c ..).symm.le.trans (quot_mono p hx)
theorem quot_le_c (hx : x ≤ c G L b) : x.quot p ≤ c G Q b :=
  (quot_mono p hx).trans (quot_c ..).le
theorem c_le_ker (hx : c G L a ≤ x) : c G A a ≤ x.ker p :=
  (ker_c ..).symm.le.trans (ker_mono p hx)
theorem ker_le_c (hx : x ≤ c G L b) : x.ker p ≤ c G A b :=
  (ker_mono p hx).trans (ker_c ..).le

theorem ker_sup (x y : Em G L) : (x ⊔ y).ker p = x.ker p ⊔ y.ker p := by
  apply eq_of_forall_ge_iff
  intro z
  rw [sup_le_iff, ker_le, ker_le, ker_le, emit_sup]

end Core

variable [Control G] [Split G]

section Error
variable [EmErrorTheorem]

/-- Adjoint characterization of quotient padding. -/
theorem inverse_p_le :
    q.inverse p.p a ≤ x ↔ c G L a ≤ x ∧ q ≤ x.quot p := by
  rw [inverse_le, le_quot]

/-- Adjoint characterization of kernel padding. -/
theorem le_forward_i :
    x ≤ k.forward p.i b ↔ x ≤ c G L b ∧ x.ker p ≤ k := by
  rw [le_forward, ker_le]

theorem quot_inf (x y : Em G L) : (x ⊓ y).quot p = x.quot p ⊓ y.quot p := by
  obtain ⟨a, -, -, h, -⟩ := (x ⊓ y).bounded
  refine le_antisymm (le_inf (quot_mono p inf_le_left) (quot_mono p inf_le_right)) ?_
  apply (and_iff_right h).mp
  rw [← inverse_p_le, le_inf_iff, inverse_p_le, inverse_p_le]
  exact ⟨⟨h.trans inf_le_left, inf_le_left⟩, ⟨h.trans inf_le_right, inf_le_right⟩⟩

/-- The tag in the interval from `a` to `b`. -/
def badge (a b : ℝ) : Em G L :=
  (c G Q b).inverse p.p a

end Error

variable [EmPaddingTheorem]

theorem coord_inverse (hq : c G Q a ≤ q) :
    push p.coord (q.inverse p.p a).state = q.state ⊗ₑ anchor G _ a := by
  obtain ⟨w, hw, lo, hi⟩ := EmPaddingTheorem.sandwich p hq le_rfl
  have e : q.inverse p.p a = w := by
    apply le_antisymm
    · exact (inverse_p_le p).mpr
        ⟨lo _ le_rfl (ker_c ..).le, (quot_ker_of_push p w _ _ hw).1.ge⟩
    · exact (inverse_p_le p).mp le_rfl |>.elim (hi _)
  rw [e]
  exact hw

theorem coord_forward (hk : k ≤ c G A b) :
    push p.coord (k.forward p.i b).state = anchor G _ b ⊗ₑ k.state := by
  obtain ⟨w, hw, lo, hi⟩ := EmPaddingTheorem.sandwich p le_rfl hk
  have e : w = k.forward p.i b := by
    apply le_antisymm
    · exact (le_forward_i p).mpr
        ⟨hi _ le_rfl (quot_c ..).ge, (quot_ker_of_push p w _ _ hw).2.le⟩
    · exact (le_forward_i p).mp le_rfl |>.elim (lo _)
  rw [← e]
  exact hw

theorem quot_inverse (hq : c G Q a ≤ q) : (q.inverse p.p a).quot p = q :=
  (quot_ker_of_push p _ q (c G A a) (coord_inverse p hq)).1

theorem ker_inverse (hq : c G Q a ≤ q) : (q.inverse p.p a).ker p = c G A a :=
  (quot_ker_of_push p _ q (c G A a) (coord_inverse p hq)).2

theorem quot_forward (hk : k ≤ c G A b) : (k.forward p.i b).quot p = c G Q b :=
  (quot_ker_of_push p _ (c G Q b) k (coord_forward p hk)).1

theorem ker_forward (hk : k ≤ c G A b) : (k.forward p.i b).ker p = k :=
  (quot_ker_of_push p _ (c G Q b) k (coord_forward p hk)).2

/-! ### Meets, joins, and grades -/

theorem inf_inverse (hx : c G L a ≤ x) (hq : c G Q a ≤ q) :
    x ⊓ q.inverse p.p a = (x.quot p ⊓ q).inverse p.p a := by
  have h := le_inf (c_le_quot p hx) hq
  symm
  apply eq_of_le_of_grades p
  · rw [inverse_p_le, quot_inf, quot_inverse p hq]
    exact ⟨le_inf hx (le_inverse ..), le_rfl⟩
  · rw [quot_inf, quot_inverse p hq, quot_inverse p h]
  · rw [ker_inverse p h]
    exact (ker_mono p inf_le_right).trans (ker_inverse p hq).le

theorem sup_forward (hx : x ≤ c G L b) (hk : k ≤ c G A b) :
    x ⊔ k.forward p.i b = (x.ker p ⊔ k).forward p.i b := by
  have h := sup_le (ker_le_c p hx) hk
  apply eq_of_le_of_grades p
  · rw [le_forward_i, ker_sup, ker_forward p hk]
    exact ⟨sup_le hx (forward_le ..), le_rfl⟩
  · rw [quot_forward p h]
    exact (quot_forward p hk).ge.trans (quot_mono p le_sup_right)
  · rw [ker_sup, ker_forward p hk, ker_forward p h]

theorem ker_sup_inverse (hx : c G L a ≤ x) (hq : c G Q a ≤ q) :
    (x ⊔ q.inverse p.p a).ker p = x.ker p := by
  rw [ker_sup, ker_inverse p hq, sup_eq_left.mpr (c_le_ker p hx)]

theorem quot_sup_inverse (hx : c G L a ≤ x) (hq : c G Q a ≤ q) :
    (x ⊔ q.inverse p.p a).quot p = x.quot p ⊔ q := by
  have h := le_inf (c_le_quot p hx) hq
  symm
  apply eq_of_le_of_rk_ge
  · exact sup_le (quot_mono p le_sup_left) ((quot_inverse p hq).ge.trans
      (quot_mono p le_sup_right))
  · have add := rk_sup_add_rk_inf x (q.inverse p.p a)
    rw [inf_inverse p hx hq, ← rk_quot_add_ker p, ker_sup_inverse p hx hq,
      ← x.rk_quot_add_ker p,
      ← rk_quot_add_ker p (q.inverse ..), quot_inverse p hq, ker_inverse p hq,
      ← rk_quot_add_ker p ((x.quot p ⊓ q).inverse ..), quot_inverse p h,
      ker_inverse p h] at add
    linarith [rk_sup_add_rk_inf (x.quot p) q]

theorem quot_inf_forward (hx : x ≤ c G L b) (hk : k ≤ c G A b) :
    (x ⊓ k.forward p.i b).quot p = x.quot p := by
  rw [quot_inf, quot_forward p hk, inf_eq_left.mpr (quot_le_c p hx)]

theorem ker_inf_forward (hx : x ≤ c G L b) (hk : k ≤ c G A b) :
    (x ⊓ k.forward p.i b).ker p = x.ker p ⊓ k := by
  have h := sup_le (ker_le_c p hx) hk
  apply eq_of_le_of_rk_ge
  · exact le_inf (ker_mono p inf_le_left) ((ker_mono p inf_le_right).trans
      (ker_forward p hk).le)
  · have add := rk_sup_add_rk_inf x (k.forward p.i b)
    rw [sup_forward p hx hk, ← rk_quot_add_ker p (x ⊓ _), quot_inf_forward p hx hk,
      ← x.rk_quot_add_ker p,
      ← rk_quot_add_ker p (k.forward ..), quot_forward p hk, ker_forward p hk,
      ← rk_quot_add_ker p ((x.ker p ⊔ k).forward ..), quot_forward p h,
      ker_forward p h] at add
    linarith [rk_sup_add_rk_inf (x.ker p) k]

/-- Joining with a padded hotter quotient produces a split state. -/
theorem coord_sup_inverse (h : a ≤ b) (hx : c G L a ≤ x) (hx' : x ≤ c G L b)
    (hq : c G Q b ≤ q) :
    push p.coord (x ⊔ q.inverse p.p a).state = q.state ⊗ₑ (x.ker p).state := by
  obtain ⟨w, hw, lo, -⟩ := EmPaddingTheorem.sandwich p hq (ker_le_c p hx')
  have ⟨u, v⟩ := quot_ker_of_push p w _ _ hw
  have xw : x ≤ w := lo _ hx' le_rfl
  have ha := (c_le_c G Q h).trans hq
  have e : x ⊔ q.inverse p.p a = w := by
    apply eq_of_le_of_grades p
    · exact sup_le xw ((inverse_p_le p).mpr ⟨hx.trans xw, u.ge⟩)
    · rw [u, quot_sup_inverse p hx ha]
      exact le_sup_right
    · rw [v, ker_sup_inverse p hx ha]
  rw [e]
  exact hw

/-! ### Tag -/

theorem coord_badge (h : a ≤ b) :
    push p.coord (badge (G := G) p a b).state = anchor G _ b ⊗ₑ anchor G _ a :=
  coord_inverse p (c_le_c G Q h)

theorem badge_eq_forward (h : a ≤ b) : badge p a b = (c G A a).forward p.i b := by
  apply ext
  rw [← push_symm_push p.coord (badge p a b).state, coord_badge p h,
    ← push_symm_push p.coord ((c G A a).forward ..).state, coord_forward p (c_le_c G A h)]
  rfl

theorem inf_badge (h : a ≤ b) (hx : c G L a ≤ x) (hx' : x ≤ c G L b) :
    x ⊓ badge p a b = (x.quot p).inverse p.p a := by
  rw [badge, inf_inverse p hx (c_le_c G Q h), inf_eq_left.mpr (quot_le_c p hx')]

theorem sup_badge (h : a ≤ b) (hx : c G L a ≤ x) (hx' : x ≤ c G L b) :
    x ⊔ badge p a b = (x.ker p).forward p.i b := by
  rw [badge_eq_forward p h, sup_forward p hx' (c_le_c G A h),
    sup_eq_left.mpr (c_le_ker p hx)]

theorem state_badge_zero (hb : 0 ≤ b) :
    (badge p 0 b).state = readLine G p.piece b := by
  rw [← push_symm_push p.coord (badge p 0 b).state, coord_badge p hb]
  simp only [anchor, warm_zero]
  rfl

end Em
end OAI.NumberTheory.Langlands.EN
