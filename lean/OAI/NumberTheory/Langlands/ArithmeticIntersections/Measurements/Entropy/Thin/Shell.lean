module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Copy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Slab

/-!
# Horizontal geometry for N

Use slab u=1; log saves a single ℓ per shell. The bins
are axial, so verify that their tags work for this slab.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Thin
open PF Desk NumberField Filter
open scoped Topology
open Real (log)

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace Request
variable (r : Request)

def bandH (q : Plane) := r.a < q.re ∧ q.re < r.b
def insideBin (i : r.idx) := (r.bin i).c.wedge (r.bin i).s
def insideWedge (q : Plane) := ∃ s, q ∈ Pole.wedge s (r.wedge s)
def level (t : ℝ) (q : Plane) := t * r.depth q
def bandV (i : r.idx) := inside (r.bin i).s (r.a/(r.bin i).c.h) (r.b/(r.bin i).c.l)

variable {r} {q : Plane}

lemma level_in (t) (hq : r.bandH q) : r.level t q = ⟪t • r.v,q⟫ := by
  unfold bandH at hq
  rw [level,depth,ite_eq_left hq,real_inner_smul_left]


lemma level_out (t) (hq : ¬ r.bandH q) : r.level t q = 0 := by
  unfold bandH at hq
  rw [level,depth,ite_eq_right hq,mul_zero]

lemma level_le (t) (q) : r.level t q ≤ ⟪t • r.v,q⟫⁺ := by
  by_cases b : r.bandH q
  · rw [level_in _ b]; exact le_posPart _
  · rw [level_out _ b]; exact posPart_nonneg _

lemma one_re (q : Plane) : ⟪(1 : Plane),q⟫ = q.re := by simp

namespace Valid
variable {E} (h : r.Valid E) {i j : r.idx}
include h

lemma cheap (t) : Cheap (r.level t) := by
  let S : Set Plane := {q | r.bandH q}
  have op : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have sub : S ⊆ slab 1 r.a r.b := fun q hq => by
    simp only [slab,Set.mem_ofPred_eq,one_re,abs_of_pos (h.a_pos.trans hq.1)]
    exact hq
  have eq : r.level t = S.indicator fun q => ⟪t • r.v,q⟫ := by
    ext q; by_cases g : q ∈ S
    · rw [level_in _ g,Set.indicator_of_mem g]
    · rw [level_out _ g,Set.indicator_of_notMem g]
  rw [eq]
  refine ⟨(IsDepth.of_continuous (by fun_prop)).indicator op,
    Integrable.pos_part ((integrable_indicator_iff op.measurableSet).mpr ?_)⟩
  exact (integrableOn_inner_slab one_ne_zero h.a_pos _).mono_set sub

lemma bin_wedge (g : q ∈ r.insideBin i) : r.insideWedge q :=
  ⟨_,g.1,h.sub i g.2⟩


lemma bandH_slab (g : r.insideWedge q) (sq : q ∈ slab 1 r.a r.b) : r.bandH q := by
  obtain ⟨s,hq⟩ := g
  have : 0 < q.re := (div_pos_iff_of_pos_right hq.1).mp (h.pos s hq.2)
  simp only [slab,Set.mem_ofPred_eq,one_re,abs_of_pos this] at sq
  exact sq

lemma apart_bin (ne : i ≠ j) : Disjoint (r.insideBin i) (r.insideBin j) := by
  refine Set.disjoint_left.mpr fun q hi hj => ?_
  have same : (r.bin i).s = (r.bin j).s := by
    have l := hi.1
    have m := hj.1
    revert l m
    cases (r.bin i).s <;> cases (r.bin j).s <;> simp [Pole.v] <;>
      intro h <;> linarith
  exact Set.disjoint_left.mp (h.apart _ _ ne same) hi.2 (by rw [same]; exact hj.2)

lemma bandV_in (g : q ∈ r.insideBin i) (b : r.bandH q) : q ∈ r.bandV i := by
  have l := zero_lt_one.trans_le (h.valid i).one_le
  refine ⟨g.1,(div_lt_iff₀' (l.trans (r.bin i).c.lt)).mpr
    (b.1.trans ((div_lt_iff₀ g.1).mp g.2.2)),
    (lt_div_iff₀' l).mpr (((lt_div_iff₀ g.1).mp g.2.1).trans b.2)⟩


lemma shell (p : Nat.Primes) : r.b ≤ p.val * r.a := by
  have hl := h.width
  rw [Real.log_le_log_iff (div_pos (h.a_pos.trans h.lt) h.a_pos) (by norm_num)] at hl
  exact (div_le_iff₀ h.a_pos).mp (hl.trans (by exact_mod_cast p.prop.two_le))

end Valid

/-- Debit wedge on both sides of the axis. -/
def ink (r : Request) (q : Plane) := ∑ s : Pole, pen s (r.wedge s) r.v q

/-- Debit from displacement r.v to asking speed. -/
def lag (r : Request) (i : r.idx) (q : Plane) :=
  let b := r.bin i
  ENNReal.ofReal b.A * pen b.s b.slopes b.s.axis q - pen b.s b.slopes r.v q

def rod (r : Request) (i : r.idx) :=
  (r.bin i).A * (r.bin i).c.arch - omega (r.bin i).s (r.bin i).slopes r.v

lemma pay_ink (hq : r.insideWedge q) : ENNReal.ofReal ⟪r.v,q⟫ ≤ r.ink q := by
  obtain ⟨s,hq⟩ := hq
  rw [← pen_on r.v hq]
  exact Finset.single_le_sum (f := fun s => pen s (r.wedge s) r.v q)
    (fun _ _ => zero_le) (Finset.mem_univ s)

namespace Valid
variable {E} (h : r.Valid E)
include h

lemma debit_ink : Debit 1 r.ink (∑ s : Pole, omega s (r.wedge s) r.v) :=
  .sum _ fun s _ => debit_pen (h.measurable s)
    (fun _ hx => by rw [one_re]; exact h.pos _ hx) _


lemma debit_lag (i) : Debit 1 (r.lag i) (r.rod i) := by
  let b := r.bin i
  have d v := debit_pen (o := b.s) (S := b.slopes) (u := 1) measurableSet_Ioo
    (fun _ hx => by rw [one_re]; exact h.pos _ (h.sub i hx)) v
  unfold rod
  rw [← omega_axis b.s]
  refine ((d _).mul (h.valid i).speed.le).sub (d _) (fun q => ?_)
  by_cases hq : q ∈ b.s.wedge b.slopes
  · dsimp only
    rw [pen_on _ hq,pen_on _ hq, b.s.inner_axis, ← ENNReal.ofReal_mul (h.valid i).speed.le,
      mul_comm _ (b.s.v q)]
    apply ENNReal.ofReal_le_ofReal
    conv_lhs => rw [← b.s.at_slice hq.1.ne',real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left ((h.valid i).bound _ hq.2) hq.1.le
  · rw [pen_off _ hq]; exact zero_le

lemma pay_lag {i : r.idx} {t : ℝ} (ht : 0 ≤ t) (hq : q ∈ r.insideBin i) :
    ENNReal.ofReal ⟪(t * (r.bin i).A) • (r.bin i).s.axis,q⟫ ≤
      ENNReal.ofReal t * r.lag i q + ENNReal.ofReal ⟪t • r.v,q⟫ := by
  rw [lag,Bin.slopes]
  rw [pen_on _ hq, pen_on _ hq, real_inner_smul_left, real_inner_smul_left,
    mul_assoc, ENNReal.ofReal_mul ht, ENNReal.ofReal_mul (h.valid i).speed.le,
    ENNReal.ofReal_mul ht, ← mul_add]
  exact mul_le_mul' le_rfl le_tsub_add

end Valid

end Request


lemma Signal.shadow {r : Request} {X : Type} (x : Signal r X) :
    ∀ᵐ q ∂Λ Plane, ¬ r.insideWedge q → ∃ v ∈ x.w, ⟪r.v,q⟫ ≤ ⟪v,q⟫ := by
  have pick : ∀ᵐ q ∂Λ Plane, ∃ s : Pole, 0 < s.v q := by
    filter_upwards [avoid_v .plus 0] with q hq
    rcases lt_or_gt_of_ne hq with n | p
    · exact ⟨.minus,by simpa [Pole.v] using n⟩
    · exact ⟨.plus,p⟩
  filter_upwards [pick] with q hq off
  obtain ⟨s,hs⟩ := hq
  let z := q.re / s.v q
  obtain ⟨v,vw,max⟩ := x.w.exists_max_image (fun v => ⟪v,s.slice z⟫) ⟨_,x.origin⟩
  let : Nonempty (x.w : Type) := ⟨⟨_,vw⟩⟩
  refine ⟨_,vw,?_⟩
  rw [← s.at_slice hs.ne',real_inner_smul_right,real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left ((x.off s z (fun hx => off ⟨s,hs,hx⟩)).trans
    (ciSup_le fun i => max _ i.prop)) hs.le


namespace Grid
variable {g : Grid} {A B : Type*} {m n : ℕ} {y z : A → 𝓞 g.F}

lemma Box.comp (h : g.Box y m) (f : B → A) : g.Box (y ∘ f) m :=
  fun j => (h j).imp fun _ a b => a (f b)

lemma Box.weaken (h : g.Box y m) (k : m ≤ n) : g.Box y n :=
  fun j => (h j).imp fun _ a b => ⟨(a b).1,(a b).2.trans_le (by gcongr)⟩

lemma Box.add (h : g.Box y m) (k : g.Box z n) : g.Box (y+z) (m+n) := by
  intro j
  obtain ⟨c,hc⟩ := h j
  obtain ⟨d,hd⟩ := k j
  refine ⟨c+d, fun i => ?_⟩
  rw [Pi.add_apply,map_add,Finsupp.add_apply,Nat.cast_add,add_add_add_comm]
  exact ⟨add_le_add (hc i).1 (hd i).1,add_lt_add (hc i).2 (hd i).2⟩

lemma Box.neg (h : g.Box y m) : g.Box (-y) m := by
  intro j
  obtain ⟨c,hc⟩ := h j
  refine ⟨1 - (c+m), fun i => ?_⟩
  rw [Pi.neg_apply,map_neg,Finsupp.neg_apply]
  obtain ⟨a,b⟩ := hc i
  constructor <;> omega


lemma box_const (a : 𝓞 g.F) (hn : 0 < n) : g.Box (fun _ : A => a) n :=
  fun _ => ⟨_, fun _ => ⟨le_rfl, lt_add_of_pos_right _ (by positivity)⟩⟩

lemma Box.gather (h : g.Box y m) {I : Type*} [Finite I]
    {f : I → A → 𝓞 g.F} (hf : ∀ i, g.Box (f i) m) :
    g.Box (y + ∑ᶠ i, f i) ((1 + Nat.card I) * m) := by
  classical
  have go (s : Finset I) : g.Box (y + ∑ i ∈ s, f i) ((1 + s.card)*m) := by
    induction s using Finset.induction_on with
    | empty => simpa
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,add_comm (f i), ← add_assoc,
        Finset.card_insert_of_notMem hi, ← add_assoc, add_mul _ 1, one_mul]
      exact ih.add (hf i)
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  exact go _

end Grid

end Thin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
