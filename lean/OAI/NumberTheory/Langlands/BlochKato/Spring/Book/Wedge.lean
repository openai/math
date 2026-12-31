module

public import OAI.NumberTheory.Langlands.BlochKato.Spring.Cross
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.Surplus

/-!
# Opening the wedge: the budget for both edges at once
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spring

open _root_.Filter Topology
open scoped NNReal ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Book

variable (T : Book L)

/-- Test under prices `u`,`v`. -/
def Under (X : Score2 L) (u v : ℝ) : Prop :=
  ∀ p, X ∈ (T.B p).potential.dom ∧ p.a*u + p.b*v ≤ (T.B p).potential X

/-- Edge envelope accessible by tests. -/
structure Access : Prop where
  hor (X) {t r : ℝ} (ht : 0 < t)
    (hr : ∀ Y u v, T.Under Y u v → t*u - dist X Y ^ 2 / 2 ≤ r) :
    t * T.h.potential.M t X ≤ r
  ver (X) {t r : ℝ} (ht : 0 < t)
    (hr : ∀ Y u v, T.Under Y u v → t*v - dist X Y ^ 2 / 2 ≤ r) :
    t * T.v.potential.M t X ≤ r

end Book

namespace Book.Strong

variable {T : Book L} (h : T.Strong)
include h
variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

private lemma wedge (X) (s : Weight) {t : ℝ} (ht : 0 < t)
    {p q} (w : 0 < det p q)
    (ea : t * s.a = p.a + q.a) (eb : t * s.b = p.b + q.b)
    {Y Z u v u' v'} (hy : T.Under Y u v) (hz : T.Under Z u' v') :
    (p.a*u + p.b*v - dist X Y ^ 2 / 2) +
      (q.a*u' + q.b*v' - dist X Z ^ 2 / 2) +
      det p q * T.c ⊥ ⊤ ≤ t * (T.B s).potential.M t X := by
  let W := (T.B q).potential.prox 1 Y
  have m : T.Priced W := h.priced_prox q zero_lt_one Y
  have split : t * (T.B s).potential W =
      (T.B p).potential W + (T.B q).potential W := by
    rw [m.val, m.val, m.val,mul_add, ← mul_assoc, ← mul_assoc t, ea, eb]
    ring
  have d := CAT0.squared_diagonals X Y W Z
  rw [dist_comm Z X] at d
  have e := DegreePair.weighted_gap _ ht X (m.mem s)
  rw [mul_sub,split] at e
  linear_combination (hy p).2 + (hz q).2 +
    h.gain w (hy p).1 + (T.B q).potential.gap' zero_lt_one Y (hz q).1 / 2 +
    d / 2 + e + sq_nonneg (dist ((T.B s).potential.prox t X) W) / 2

private lemma open_wedge (X) (s : Weight) {t : ℝ} (ht : 0 < t)
    {Y Z u v u' v'} (hy : T.Under Y u v) (hz : T.Under Z u' v') :
    (t*s.a*u - dist X Y ^ 2 / 2) +
      (t*s.b*v' - dist X Z ^ 2 / 2) +
      t^2 * (s.a * s.b * T.c ⊥ ⊤) ≤ t * (T.B s).potential.M t X := by
  let a := t * s.a
  let b := t * s.b
  have ha : 0 < a := mul_pos ht s.ha
  have hb : 0 < b := mul_pos ht s.hb
  let f (r : ℝ) :=
    (a * (1-r)*u + b*r*v - dist X Y ^ 2 / 2) +
    (a*r*u' + b*(1-r)*v' - dist X Z ^ 2 / 2) +
    (a*b*(1-2*r)) * T.c ⊥ ⊤
  suffices f 0 ≤ t * (T.B s).potential.M t X by
    convert this using 1
    dsimp [f,a,b]
    ring
  refine le_of_tendsto (f := f)
    ((show Continuous f by unfold f; fun_prop).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with r hr
  have hr0 := hr.1
  have hr1 : 0 < 1-r := by linarith [hr.2]
  let p : Weight := ⟨_,_,mul_pos ha hr1,mul_pos hb hr0⟩
  let q : Weight := ⟨_,_,mul_pos ha hr0,mul_pos hb hr1⟩
  have eq : a*b*(1-2*r) = det p q := by dsimp [det,p,q]; ring
  have w : 0 < det p q := eq ▸ mul_pos (mul_pos ha hb) (by linarith [hr.2])
  dsimp only [f]
  rw [eq]
  exact h.wedge X s ht w (by dsimp [p,q,a]; ring) (by dsimp [p,q,b]; ring) hy hz

lemma lower (r : T.Access) (X) (s : Weight) {t : ℝ} (ht : 0 < t) :
    s.a * T.h.potential.M (t*s.a) X + s.b * T.v.potential.M (t*s.b) X +
      t * (s.a * s.b * T.c ⊥ ⊤) ≤ (T.B s).potential.M t X := by
  rw [← mul_le_mul_iff_right₀ ht,mul_add,mul_add, ← mul_assoc, ← mul_assoc t s.b,
    ← mul_assoc t t, ← sq, ← le_sub_iff_add_le, ← le_sub_iff_add_le]
  refine r.hor X (mul_pos ht s.ha) ?_
  intro Y u v hy
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  refine r.ver X (mul_pos ht s.hb) ?_
  intro Z u' v' hz
  rw [le_sub_iff_add_le',le_sub_iff_add_le]
  exact h.open_wedge X s ht hy hz

lemma upper (p : Weight) {t : ℝ} (ht : 0 < t) (X) :
    (T.B p).potential.M t X ≤ ((T.h.pairWith T.v).mix p.a p.b).M t X := by
  have e := h.priced_prox p ht X
  have g := ((T.h.pairWith T.v).mix p.a p.b).le_M ht X ⟨e.hor,e.ver⟩
  rw [DegreePair.mix_apply _ p.ha p.hb] at g
  rw [Concave.M_eq _ ht, e.val p]
  exact g

lemma same (r : T.Access) (p) :
    (T.B p).potential.Same ((T.h.pairWith T.v).mix p.a p.b) := by
  refine DegreePair.sandwich p.ha p.hb (-(p.a * p.b * T.c ⊥ ⊤)) ?_ ?_
  · intro s t hs ht X
    exact le_trans (h.upper p (by have := p.ha; have := p.hb; positivity) X)
      ((T.h.pairWith T.v).upper p.ha p.hb hs ht X)
  · intro t ht X
    rw [mul_neg,sub_neg_eq_add]
    exact h.lower r X p ht

theorem reserve (r : T.Access) : (T.h.pairWith T.v).HasReserve (T.c ⊥ ⊤) := by
  intro a b ha hb X
  have g := h.lower r X ⟨_,_,ha,hb⟩ zero_lt_one
  rw [(h.same r _).M, one_mul, one_mul, one_mul] at g
  exact le_sub_iff_add_le'.mpr (le_sub_iff_add_le'.mpr (by rw [← add_assoc]; exact g))

theorem identify (r : T.Access) (p) : T.B p = T.mix p := by
  have e := (h.same r p).trans (h.mix p)
  have a := (T.B p).pf (h.bl p)
  have b := (T.mix p).pf (h.mixl p)
  ext x
  by_cases hx : Score2.ind x ∈ (T.B p).potential.dom
  · have gx := e.2 hx
    have hy := e.1 ▸ hx
    rw [a.ind_val,b.ind_val] at gx
    rw [← EReal.coe_toReal ((T.B p).ne_top x) ((a.ind_mem x).mp hx),
      ← EReal.coe_toReal ((T.mix p).ne_top x) ((b.ind_mem x).mp hy), gx]
  · have hy := e.1 ▸ hx
    rw [a.ind_mem,not_ne_iff] at hx
    rw [b.ind_mem,not_ne_iff] at hy
    rw [hx,hy]

end Book.Strong

end OAI.NumberTheory.Langlands.BlochKato.Spring
