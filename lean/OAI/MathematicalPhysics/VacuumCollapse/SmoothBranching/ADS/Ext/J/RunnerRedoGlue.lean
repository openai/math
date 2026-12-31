module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldLaws

/-!
# Extending joint liftability through zero data

Used at glider station slots (ADS jbelt), where the applicability of
an inverse varies by carrier.

The method: in families of profiles with common support bound, we
can detect not only nonzero data but also smallness (in the strict
price sense). Hence liftability where the data are nonzero combines
with decay to imply global liftability. So one can invoke inversion
and check all its hypotheses only at labels where the data do not
vanish.

* `Glue.extend`: with profile and scalar slot sources together
* `Glue.extend_profile`: with profile source only
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

public section
noncomputable section

section
namespace Glue
open ZoomCalc Set

variable [Zoom]
variable {A R : Type} [Reps A R] {s : Set A}

variable {P : A → Prop} {V : ℝ → A → Prop}

/-- Detect the strict epigraph of a glued function. -/
private theorem graph {g : A → K} {y : A × K → K}
    (hp : DetectOn s P) (hv : ∀ n, DetectOn s (V n))
    (cover : ∀ n, ∀ t ∈ s, P t ∨ V n t)
    (lift : LiftsOn g {t ∈ s | P t})
    (high : ∀ n, ∀ t ∈ s, V n t → High n (g t))
    (hy : LiftsOn y (s ×ˢ univ)) :
    DetectOn (s ×ˢ univ) (fun z => g z.1 < y z) := by
  let Q (z : A × K) := (P z.1 ∧ g z.1 < y z) ∨ (∃ n : ℕ, V n z.1 ∧ mon n < y z)
  have hd : DetectOn (s ×ˢ univ) Q := by
    refine DetectOn.or ?_ (DetectOn.exists_countable fun n => ?_)
    · refine (hp.comp (.fst .id) (fun _ h => h.1)).and_then ?_
      exact DetectOn.lt (lift.comp (.fst .id) (fun _ h => ⟨h.1.1, h.2⟩))
        (hy.mono fun _ h => h.1)
    · exact ((hv n).comp (.fst .id) (fun _ h => h.1)).and (.lt (.const _) hy)
  apply hd.congr
  intro z hz
  constructor
  · rintro (h | ⟨n, h, k⟩)
    · exact h.2
    · exact ((le_abs_self _).trans_lt (high n _ hz.1 h).abs_lt_mon).trans k
  · intro k
    by_cases h : P z.1
    · exact Or.inl ⟨h, k⟩
    have small (n : ℝ) := (cover n _ hz.1).resolve_left h
    have : g z.1 = 0 := zero_of_price (fun p => (high p _ hz.1 (small p)).price)
    rw [this] at k
    obtain ⟨p, hp⟩ := exists_mon_lt k
    obtain ⟨n, hn⟩ := exists_nat_gt p
    exact Or.inr ⟨n, small n, (mon_strictAnti hn).trans hp⟩

variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B]
         [Cart B] [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

/-- Glue by decay to zero through a singular set. `P` marks the (detectable)
good region; the `V n` are detectable neighborhoods of its complement (in `s`). -/
theorem of_decay {g : A → B}
    (hp : DetectOn s P) (hv : ∀ n, DetectOn s (V n))
    (cover : ∀ n, ∀ t ∈ s, P t ∨ V n t)
    (lift : LiftsOn g {t ∈ s | P t})
    (small : ∀ n, ∀ t ∈ s, V n t → High n (g t)) :
    LiftsOn g s := by
  rw [LiftsOn.coord_iff]
  intro i
  have h (n : ℝ) (t : A) (ht : t ∈ s) (v : V n t) : High n (Cart.coord (g t) i) := by
    obtain ⟨_, hq, p⟩ := small n t ht v
    exact (Cart.price_iff.mp p i).high hq
  have hl := lift.coord.apply i
  rw [liftsOn_iff_graph]
  constructor
  · refine (graph hp hv cover hl.neg (fun n t ht v => (h n t ht v).neg)
      (.neg (.snd .id))).congr (fun _ _ => neg_lt_neg_iff)
  · exact graph hp hv cover hl h (.snd .id)

/-! ## Profiles -/

/-- Family with bounded support in normal coordinate. -/
structure ShortRows (r : ℝ) (f : A → MF) (s : Set A) : Prop where
  lifts : LiftsOn (Function.uncurry f) (s ×ˢ univ)
  flo (t : A) : t ∈ s → ∃ l, Flo l (f t)
  bound (t : A) : t ∈ s → ∀ X, f t X ≠ 0 → Price r (X 2)

namespace ShortRows

variable {r : ℝ} {f : A → MF} (hf : ShortRows r f s)
include hf

private def ends (r : ℝ) := Icc (-mon (r - 1)) (mon (r - 1))

private theorem liftSec :
    LiftsOn (fun z => f z.1.1 (section4 z.1.2 z.2)) ((s ×ˢ ends r) ×ˢ Icc 0 (2 * K.pi)) :=
  hf.lifts.comp
    (.pair (.fst (.fst .id)) (liftsOn_section (.snd (.fst .id)) (.snd .id)))
    (fun _ h => ⟨h.1.1, trivial⟩)

private theorem mem {t} (ht : t ∈ s) {X} (ne : f t X ≠ 0) : X 2 ∈ ends r :=
  abs_le.mp (((hf.bound _ ht _ ne).high (sub_one_lt _)).abs_lt_mon.le)

/-- Detectably small on every section; hence on every translate too.
No uniformity of the strict price over `X` asserted or needed. -/
theorem detect_small (p : ℝ) : DetectOn s (fun t => ∀ X, High p (f t X)) := by
  refine (DetectOn.high hf.liftSec p).forall_Icc.forall_Icc.congr ?_
  intro t ht
  constructor
  · intro h X
    by_cases e : f t X = 0
    · rw [e]; exact .zero
    obtain ⟨u, hu, k, hk, w⟩ := exists_section X
    obtain ⟨l, hf'⟩ := hf.flo _ ht
    obtain ⟨q, hq, h'⟩ := h _ (hf.mem ht e) u hu
    rw [← w, hf' _ _ _ _ hk, ph]
    exact ((Price.phase _).smul h').high (by rwa [zero_add])
  · exact fun h _ _ _ _ => h _

/-- Also detect nonvanishing. -/
theorem detect_ne : DetectOn s (fun t => f t ≠ 0) := by
  refine (DetectOn.ne hf.liftSec (.const 0)).exists_Icc.exists_Icc.congr ?_
  intro t ht
  constructor
  · rintro ⟨_, -, _, -, e⟩ h
    exact e (congrFun h _)
  · intro h
    obtain ⟨X, e⟩ := Function.ne_iff.mp h
    obtain ⟨u, hu, k, hk, w⟩ := exists_section X
    obtain ⟨l, hf'⟩ := hf.flo _ ht
    refine ⟨_, hf.mem ht e, u, hu, ?_⟩
    intro he
    change f t (section4 (X 2) u) = 0 at he
    apply e
    rw [← w, hf' _ _ _ _ hk, he, smul_zero]
    rfl

end ShortRows

variable {r : ℝ} {f : A → MF} {g : A → B}

/-- Joint gluing lemma, allowing a scalar source in addition to the field.
Typically one parameter in `A` is a spacetime point at which the output
is to be evaluated, ignored by `f` and `a`. -/
theorem extend {a : A → KC}
    (hf : ShortRows r f s) (ha : LiftsOn a s)
    (away : LiftsOn g {t ∈ s | f t ≠ 0 ∨ a t ≠ 0})
    (loss : ℝ)
    (cost : ∀ t ∈ s, ∀ p, Price p (f t) → Price p (a t) → Price (p - loss) (g t)) :
    LiftsOn g s := by
  let q (n : ℝ) := n + loss + 1
  refine of_decay (hf.detect_ne.or (.ne ha (.const 0)))
    (fun n => (hf.detect_small (q n)).and (.high ha (q n))) ?_ away ?_
  · intro n t _
    by_cases h : f t = 0 ∧ a t = 0
    · right
      rw [h.1, h.2]
      exact ⟨fun _ => .zero, .zero⟩
    · exact Or.inl (not_and_or.mp h)
  · intro n t ht h
    exact (cost t ht (q n) (fun X => (h.1 X).price) h.2.price).high
      (by dsimp [q]; linarith only)

/-- Joint gluing lemma with a profile source. -/
theorem extend_profile
    (hf : ShortRows r f s)
    (away : LiftsOn g {t ∈ s | f t ≠ 0})
    (loss : ℝ)
    (cost : ∀ t ∈ s, ∀ p, Price p (f t) → Price (p - loss) (g t)) :
    LiftsOn g s :=
  extend hf (.const 0) (by simpa using away) loss (fun t ht p h _ => cost t ht p h)

variable {X T : Type} [Reps X T]

theorem ShortRows.fst (hf : ShortRows r f s) :
    ShortRows r (fun z : A × X => f z.1) (s ×ˢ univ) where
  lifts := hf.lifts.comp (.pair (.fst (.fst .id)) (.snd .id))
    (fun _ h => ⟨h.1.1, h.2⟩)
  flo _ h := hf.flo _ h.1
  bound _ h := hf.bound _ h.1

/-- Joint gluing with an extra passive coordinate, allowing e.g.
output a spacetime field or a field-times-scalar pair. -/
theorem extend_rows {a : A → KC} {h : A → X → B}
    (hf : ShortRows r f s) (ha : LiftsOn a s)
    (away : LiftsOn (Function.uncurry h) ({t ∈ s | f t ≠ 0 ∨ a t ≠ 0} ×ˢ univ))
    (loss : ℝ)
    (cost : ∀ t ∈ s, ∀ p, Price p (f t) → Price p (a t) → Price (p - loss) (h t)) :
    LiftsOn (Function.uncurry h) (s ×ˢ univ) :=
  extend hf.fst (ha.comp (.fst .id) (fun _ h => h.1))
    (away.mono (fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩)) loss
    (fun z hz p h h' => (cost z.1 hz.1 p h h').apply z.2)

end Glue
end

namespace Rest

open ZoomCalc Set Classical

variable [Zoom] {G : Rest}

/-- Variant of joint answer lift for family data, with the pass and
label conditions needed only with nonzero data. -/
theorem SlotLaw.liftsOn_answer_tame
    (law : G.SlotLaw) {A R : Type} [Reps A R] {s U : Set A}
    {l : A → Label} {Y f : A → MF} {a : A → KC}
    {S : A → MF → Prop} {r w c : ℝ}
    (usable : ∀ t ∈ s, f t ≠ 0 ∨ a t ≠ 0 → t ∈ U)
    (box : ∀ t ∈ s ∩ U, Boxed r w (S t))
    (pass : ∀ t ∈ s ∩ U, G.Pass (l t) (Y t) (S t) c)
    (ll : LiftsOn l (s ∩ U))
    (yl : LiftsOn (Function.uncurry Y) ((s ∩ U) ×ˢ univ))
    (fl : LiftsOn (Function.uncurry f) (s ×ˢ univ))
    (al : LiftsOn a s)
    (hf : ∀ t ∈ s ∩ U, S t (f t)) (sf : ∀ t ∈ s ∩ U, SymF (f t))
    (ha : ∀ t ∈ s ∩ U, Y t = 0 → a t = 0) :
    let h t := if f t = 0 ∧ a t = 0 then 0 else G.answer (Y t) (f t) (a t)
    LiftsOn (Function.uncurry fun t => (h t).1) (s ×ˢ univ) ∧
      LiftsOn (fun t => (h t).2) s := by
  intro h
  obtain ⟨ll', yl'⟩ := law.liftsOn_answer box pass ll yl
    (fl.mono (prod_mono inter_subset_left Subset.rfl)) (al.mono inter_subset_left) hf sf ha
  have rows : Glue.ShortRows r f s := {
    lifts := fl
    flo := by
      intro t ht
      refine ⟨l t, ?_⟩
      by_cases e : f t = 0
      · rw [e]
        intro x y z k hk
        rw [Pi.zero_apply, Pi.zero_apply, smul_zero]
      have ok : t ∈ s ∩ U := ⟨ht, usable _ ht (.inl e)⟩
      exact ((pass _ ok).solves (hf _ ok) (sf _ ok) (ha _ ok)).source.flo
    bound := by
      intro t ht X ne
      have ok : t ∈ s ∩ U := ⟨ht, usable _ ht (.inl (fun e => ne (congrFun e X)))⟩
      exact (box _ ok).support (hf _ ok) X ne
  }
  have cost t (ht : t ∈ s) p (fp : Price p (f t)) (ap : Price p (a t)) :
      Price (p - c) (h t) := by
    unfold h; split
    · exact .zero
    · rename_i e
      have ok : t ∈ s ∩ U := ⟨ht, usable _ ht (not_and_or.mp e)⟩
      exact (pass _ ok).price (hf _ ok) (sf _ ok) (ha _ ok) fp ap
  have sub : {t ∈ s | f t ≠ 0 ∨ a t ≠ 0} ⊆ s ∩ U :=
    fun t ht => ⟨ht.1, usable _ ht.1 ht.2⟩
  refine ⟨Glue.extend_rows rows al ?_ c (fun t ht p fp ap => (cost t ht p fp ap).1),
    Glue.extend rows al ?_ c (fun t ht p fp ap => (cost t ht p fp ap).2)⟩
  · refine (ll'.mono (prod_mono sub Subset.rfl)).congr ?_
    intro x hx
    simp only [Function.uncurry, h, ite_eq_right (not_and_or.mpr hx.1.2)]
  · refine (yl'.mono sub).congr ?_
    intro x hx
    simp only [h, ite_eq_right (not_and_or.mpr hx.2)]

end Rest

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
