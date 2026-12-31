module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Secant

/-!
# Integrate mixed differences (elementary Darboux form)
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter ArithmeticIntersections.Toric
namespace Mate
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
  {b : BaseGeo X} (m : Mate b)

open Filter _root_.Topology

/-- Last active horizontal depth (or vertical depth, in charge units). -/
def limit (i : Strip) := min (m.A i) m.h.w

variable {i a : Strip} {x y c t : ℝ}

lemma limit_pos (hi : i ≤ b.freq) : 0 < m.limit i := lt_min (m.A_pos hi) m.h.pos

/-- Cost minus starting age ≤ x implies increment ≤ c
times scaled mass increment, on every age interval. -/
private def Bound (i : Strip) (x c : ℝ) : Prop :=
  ∀ (a : Strip), 0 ≤ a.lo → ∀ t, t - i.hi*a.lo ≤ x →
    m.increment i a t ≤ c * m.scaled i a

lemma increment_before (hi : i ≤ b.freq) (lt : t - i.hi*a.lo ≤ 0) :
    m.increment i a t ≤ 0 := by
  refine sub_nonpos.mpr (rk_mono (m.freeze_le (fun u hu P y z h => ?_)))
  by_cases hn : m.tile i u P.s y z = ⊥
  · rw [hn]; exact bot_le
  refine m.freeze_tile ⟨hu.1, ?_⟩ P h
  apply le_of_mul_le_mul_left _ (b.pos_hi hi)
  linarith only [lt,h,(m.rect_pos hn).2,mul_pos (b.pos_hi hi) (m.rect_pos hn).1]

private lemma mono_bound (hi : i ≤ b.freq) (h : m.Bound i x c) {d} (le : c ≤ d) :
    m.Bound i x d :=
  fun a ha t ht => (h a ha t ht).trans (mul_le_mul_of_nonneg_right le (m.scaled_nn hi _))

private lemma pass (f : ℝ → ℝ) (cts : Continuous f) (h : ∀ ε > 0, m.Bound i x (f ε)) :
    m.Bound i x (f 0) := by
  intro a ha t ht
  exact ge_of_tendsto (((cts.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const _)
    ((eventually_mem_nhdsWithin (s:=Set.Ioi 0)).mono (fun ε g => h ε g a ha t ht))

lemma increment_add (i a : Strip) (t) :
    m.increment i a t = m.increment i a.left t + m.increment i a.right t := by
  simp [increment]

private lemma scaled_add (i a : Strip) :
    m.scaled i a = m.scaled i a.left + m.scaled i a.right := by
  simp [scaled,BaseGeo.mass]; ring

private lemma small (hi : i ≤ b.freq) {δ : ℝ} (g : 0 < δ)
    (sm : ∀ (a : Strip), 0 ≤ a.lo → ∀ t, t - i.hi*a.lo ≤ x → a.width < δ →
      m.increment i a t ≤ c * m.scaled i a) :
    m.Bound i x c := by
  intro a ha t ht
  refine a.bisect g (fun j _ => m.increment i j t ≤ c * m.scaled i j) ?_ ?_
  · exact fun j le => sm j (ha.trans le.1) t ((sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_left le.1 (b.pos_hi hi).le)).trans ht)
  · intro j _ l r
    rw [m.increment_add, m.scaled_add, mul_add]
    exact add_le_add l r

private lemma advance (k : m.Sharp) (hi : i ≤ b.freq) (h : m.Bound i x c)
    (gx : 0 ≤ x) (xy : x ≤ y) (hy : y ≤ m.limit i) :
    m.Bound i y (c + (m.extent i-2*x)*(y-x)) := by
  let f := fun ε => c + (m.extent i - 2*x + 3*ε)*(y-max 0 (x-ε))
  rw [show c + (m.extent i-2*x)*(y-x) = f 0 from by simp [f,gx]]
  refine m.pass f (by unfold f; fun_prop) (fun ε g => ?_)
  obtain ⟨yv,yh⟩ := le_min_iff.mp hy
  let z := max 0 (x-ε)
  let r := m.extent i - 2*x + 3*ε
  have zx : z ≤ x := max_le gx (sub_le_self _ g.le)
  have gr : 0 < r := by unfold r extent; linarith only [g,yv,yh,xy]
  have high : m.extent i - 2*z < r := by
    have : x-ε ≤ z := le_max_right ..
    unfold r; linarith only [this,g]
  refine m.small hi (div_pos g (b.pos_hi hi)) (fun a ha t ht hw => ?_)
  rcases le_or_gt t (i.hi*a.lo+x) with le|lt
  · exact (m.mono_bound hi h (d:=f ε) (le_add_of_nonneg_right
      (mul_nonneg gr.le (sub_nonneg.mpr (zx.trans xy))))) a ha t (by linarith only [le])
  have low : z = 0 ∨ i.hi*a.hi + z < i.hi*a.lo+x := by
    rcases max_choice 0 (x-ε) with l|e
    · exact Or.inl l
    right
    rw [show z = _ from e]
    unfold Strip.width at hw
    linarith only [(lt_div_iff₀ (b.pos_hi hi)).mp hw]
  change _ ≤ (c+r*(y-z))*_
  rw [add_mul]
  exact (m.secant k hi ha lt (le_max_left ..) low (by gcongr) ht yh gr high).trans
    (add_le_add (h _ ha _ (by simp)) le_rfl)

private lemma integrate (k : m.Sharp) (hi : i ≤ b.freq)
    (gx : 0 ≤ x) (hx : x ≤ m.limit i) :
    m.Bound i x ((m.extent i-x)*x) := by
  let f := fun ε y => (m.extent i-y+ε)*y
  rw [show (m.extent i-x)*x = f 0 x from by simp [f]]
  refine m.pass (fun ε => f ε x) (by unfold f; fun_prop) fun ε g => ?_
  let p := fun y => m.Bound i y (f ε y)
  have p₀ : p 0 := fun _ _ _ h => (m.increment_before hi h).trans (by simp [f])
  refine Strip.bisect ⟨_,_,gx⟩ g (fun j _ => p j.lo → p j.hi) ?_
    (fun _ _ l r h => r (l h)) p₀
  intro j hj w h
  refine m.mono_bound hi (m.advance k hi h hj.1 j.ok (hj.2.trans hx)) ?_
  have := mul_nonneg (sub_nonneg.mpr w.le) j.width_nn
  unfold Strip.width at this
  unfold f
  linarith only [this]

/-- Factor in the Single density. -/
def fraction (i : Strip) (x) := (m.extent i-x)*x / (m.A i * m.h.w)

lemma fraction_limit (hi : i ≤ b.freq) : m.fraction i (m.limit i) = 1 := by
  refine (div_eq_one_iff_eq (mul_pos (m.A_pos hi) m.h.pos).ne').mpr ?_
  unfold limit extent
  rcases min_choice (m.A i) m.h.w with e|e <;> rw [e] <;> ring

lemma upper (k : m.Sharp) (hi : i ≤ b.freq) (ha : 0 ≤ a.lo)
    (hx : x ∈ Set.Icc 0 (m.limit i)) (ht : t - i.hi*a.lo ≤ x) :
    m.increment i a t ≤ (i.hi/i.lo)*(m.fraction i x * b.mass i a) := by
  refine (m.integrate k hi hx.1 hx.2 a ha t ht).trans (le_of_eq ?_)
  unfold fraction scaled A
  field_simp [(b.pos_hi hi).ne']

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate
