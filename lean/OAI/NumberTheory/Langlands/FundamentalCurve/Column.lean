module

public import OAI.NumberTheory.Langlands.AbelConcrete
public import OAI.NumberTheory.Langlands.AcBasic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
import OAI.NumberTheory.Langlands.SbFactor
import Mathlib.Tactic.Linarith

/-!
# Columns

A family indexed by width with radix arrows for width increases. If it has
regular two-radix squares, then arrows into this family that commute with
radices are uniquely determined at all widths from high widths, and extend
automatically.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac
open Set

/-- Family with radices. -/
structure Column (C : Ac) where
  obj : ℝ → C
  rad (p : Nat.Primes) (u w : ℝ) : Mor (obj u) (obj w)

namespace Column

variable {C : Ac} (A B : Column C)

instance : CoeFun (Column C) (fun _ => ℝ → C) := ⟨obj⟩

/-- Commuting monoid structure above some width. Apply with `s` upward closed. -/
structure Laws (P : Set Nat.Primes) (s : Set ℝ) : Prop where
  self {p w} : p ∈ P → w ∈ s → A.rad p w w = aid _
  trans {p u v w} : p ∈ P → u ∈ s → u ≤ v → v ≤ w →
    A.rad p u v ≫ₐ A.rad p v w = A.rad p u w
  comm {p q u v v' w} : p ∈ P → q ∈ P → u ∈ s →
    u ≤ v → u ≤ v' → v - u = w - v' →
    A.rad p u v ≫ₐ A.rad q v w = A.rad q u v' ≫ₐ A.rad p v' w

/-- Regular columns (pullback property of two-prime squares suffices for extension). -/
structure Regular [Abel C] (P : Set Nat.Primes) (s : Set ℝ) : Prop extends A.Laws P s where
  monic {p u w} : p ∈ P → u ∈ s → u ≤ w → (A.rad p u w).Monic
  square {p q u v v' w} : p ∈ P → q ∈ P → p ≠ q → u ∈ s →
    u ≤ v → u ≤ v' → v - u = w - v' →
    ExactA (bip.lift (A.rad p u v) (A.rad q u v'))
      (bip.desc (A.rad q v w) (- A.rad p v' w))

/-- Family commuting with radices. -/
structure Natural (P : Set Nat.Primes) (s : Set ℝ) (f : ∀ w, Mor (A w) (B w)) : Prop where
  rad {p u v} : p ∈ P → u ∈ s → u ≤ v → f u ≫ₐ B.rad p u v = A.rad p u v ≫ₐ f v

variable {A B} {P : Set Nat.Primes} {s t : Set ℝ}
  {f g : ∀ w, Mor (A w) (B w)}

theorem Natural.seq {E : Column C} {h : ∀ w, Mor (B w) (E w)}
    (hf : A.Natural B P s f) (hh : B.Natural E P s h) :
    A.Natural E P s (fun w => f w ≫ₐ h w) where
  rad hp hu l := by
    rw [Mor.seq_assoc, hh.rad hp hu l, ← Mor.seq_assoc, hf.rad hp hu l, Mor.seq_assoc]

theorem Natural.mono {Q : Set Nat.Primes} (hf : A.Natural B P s f) (hq : Q ⊆ P) (ht : t ⊆ s) :
    A.Natural B Q t f where
  rad hp hu := hf.rad (hq hp) (ht hu)

variable [Abel C] {p q : Nat.Primes} {u v : ℝ}

theorem Regular.unique (hb : B.Regular P s)
    (hf : A.Natural B P s f) (hg : A.Natural B P s g)
    (hp : p ∈ P) (hu : u ∈ s) (l : u ≤ v) (h : f v = g v) : f u = g u := by
  apply (hb.monic hp hu l).cancel.mp
  rw [hf.rad hp hu l, hg.rad hp hu l, h]

theorem Regular.pull (hb : B.Regular P s) (hp : p ∈ P) (hq : q ∈ P) (d : p ≠ q)
    (hu : u ∈ s) (l : u ≤ v) {X : C} (a b : Mor X (B v))
    (h : a ≫ₐ B.rad q v (v + v - u) = b ≫ₐ B.rad p v (v + v - u)) :
    ∃ c, c ≫ₐ B.rad p u v = a ∧ c ≫ₐ B.rad q u v = b := by
  have e := hb.square hp hq d hu l l (w := v+v-u) (by linarith)
  have m : (bip.lift (B.rad p u v) (B.rad q u v)).Monic := by
    apply Mor.Monic.of_seq (g := bip.fst)
    rw [bip.lift_fst]
    exact hb.monic hp hu l
  have ⟨c,hc⟩ : ∃ c, c ≫ₐ bip.lift (B.rad p u v) (B.rad q u v) = bip.lift a b :=
    ⟨_,e.lift_seq m _ (by simp [bip.lift_desc,h])⟩
  exact ⟨c, by simpa using congrArg (· ≫ₐ bip.fst) hc, by simpa using congrArg (· ≫ₐ bip.snd) hc⟩

private theorem exists_at (ha : A.Laws P s) (hb : B.Regular P s)
    (hp : p ∈ P) (hq : q ∈ P) (d : p ≠ q)
    (sub : t ⊆ s) (hf : A.Natural B P t f)
    (hu : u ∈ s) (l : u ≤ v) (hv : v ∈ t) :
    ∃ a, ∀ r ∈ P, ∀ w ∈ t, u ≤ w →
      a ≫ₐ B.rad r u w = A.rad r u w ≫ₐ f w := by
  have sq (r z : Nat.Primes) (hr : r ∈ P) (hz : z ∈ P) (w : ℝ) (hw : w ∈ t) (m : u ≤ w) :
      (A.rad r u v ≫ₐ f v) ≫ₐ B.rad z v (v+w-u) =
      (A.rad z u w ≫ₐ f w) ≫ₐ B.rad r w (v+w-u) := by
    rw [Mor.seq_assoc, hf.rad hz hv (by linarith), ← Mor.seq_assoc,
      ha.comm hr hz hu l m (by linarith), Mor.seq_assoc, Mor.seq_assoc,
      hf.rad hr hw (by linarith)]
  obtain ⟨a,e,_⟩ := hb.pull hp hq d hu l _ _ (sq p q hp hq v hv l)
  refine ⟨a, fun r hr w hw m => (hb.monic hp (sub hw) (w := v+w-u) (by linarith)).cancel.mp ?_⟩
  rw [Mor.seq_assoc, ← hb.comm hp hr hu l m (by linarith), ← Mor.seq_assoc, e, sq p r hp hr w hw m]

/-- Extend an arrow of columns from a cofinal set of widths. -/
theorem Regular.extend (hb : B.Regular P s) (ha : A.Laws P s)
    (up : ∀ ⦃x y⦄, x ∈ s → x ≤ y → y ∈ s)
    (hp : p ∈ P) (hq : q ∈ P) (d : p ≠ q)
    (sub : t ⊆ s) (cof : ∀ u ∈ s, ∃ w ∈ t, u ≤ w) (hf : A.Natural B P t f) :
    ∃ g, A.Natural B P s g ∧ ∀ u ∈ t, g u = f u := by
  have e (u : ℝ) :
      ∃ a : Mor (A u) (B u), u ∈ s → ∀ r ∈ P, ∀ w ∈ t, u ≤ w →
        a ≫ₐ B.rad r u w = A.rad r u w ≫ₐ f w := by
    by_cases hu : u ∈ s
    · obtain ⟨v,hv,l⟩ := cof u hu
      obtain ⟨a,h⟩ := exists_at ha hb hp hq d sub hf hu l hv
      exact ⟨a, fun _ => h⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose g hg using e
  refine ⟨g, ⟨?_⟩, ?_⟩
  · intro r u v hr hu l
    obtain ⟨w,hw,m⟩ := cof v (up hu l)
    apply (hb.monic hr (up hu l) m).cancel.mp
    rw [Mor.seq_assoc, hb.trans hr hu l m, Mor.seq_assoc,
      hg u hu r hr w hw (l.trans m), hg v (up hu l) r hr w hw m, ← Mor.seq_assoc,
      ha.trans hr hu l m]
  · intro u h
    simpa [hb.self hp (sub h), ha.self hp (sub h)] using hg u (sub h) p hp u h le_rfl

theorem Natural.isIso (h : A.Natural B P s f)
    (ha : A.Regular P s) (hb : B.Regular P s)
    (hp : p ∈ P) (hq : q ∈ P) (d : p ≠ q)
    (hu : u ∈ s) (l : u ≤ v) (hv : v ∈ s) (hf : (f v).IsIso)
    (m : (f (v+v-u)).Monic) :
    (f u).IsIso := by
  let z r := B.rad r u v ≫ₐ hf.iso.inv
  have e r : z r ≫ₐ f v = B.rad r u v := by
    change (_ ≫ₐ hf.iso.inv) ≫ₐ hf.iso.hom = _
    rw [Mor.seq_assoc, hf.iso.inv_hom, Mor.seq_aid]
  have hz : z p ≫ₐ A.rad q v (v+v-u) = z q ≫ₐ A.rad p v (v+v-u) := by
    apply m.cancel.mp
    rw [Mor.seq_assoc, Mor.seq_assoc (z q), ← h.rad hq hv (by linarith), ← h.rad hp hv (by linarith),
      ← Mor.seq_assoc, e, ← Mor.seq_assoc, e, hb.comm hp hq hu l l (by linarith)]
  obtain ⟨a,j,_⟩ := ha.pull hp hq d hu l _ _ hz
  have k : a ≫ₐ f u = aid _ := by
    apply (hb.monic hp hu l).cancel.mp
    rw [Mor.seq_assoc, h.rad hp hu l, ← Mor.seq_assoc, j, e, Mor.aid_seq]
  have mf : (f u).Monic := by
    apply Mor.Monic.of_seq (g := B.rad p u v)
    rw [h.rad hp hu l]
    exact (ha.monic hp hu l).seq hf.monic
  exact ⟨a, mf.cancel.mp (by rw [Mor.seq_assoc, k, Mor.seq_aid, Mor.aid_seq]), k⟩

end Column
end OAI.NumberTheory.Langlands.FundamentalCurve
