module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tables
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Loc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Provider
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pool

/-!
# Fixed-width stations for the assembly

Stations solve the candidate problem locally, on objects
obtained by pins in one ambient tape.
The Følner argument will then give a single tape per width.

For convenience in transferring period tests we unroll
the local demands into three kinds.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat

structure Tariff where
  r : Option Level → ℝ
  fee : ℝ → Pole → ℝ

inductive Price (t : Tariff) (w : ℝ) : Pole → ℝ → Prop
  | fee {A} (ha : 0 ≤ A) : Price t w A (t.fee w A)
  | pin {A} (ha : 0 ≤ A) (hp : A.IsPin) : Price t w A 0
  | box {B : FreqBox} {i : Tint} (hw : B.μ ≤ w) : Price t w (B.pole i) (B.bound i t.r w)

inductive Span (w : ℝ) : Sector → Pole → Pole → Prop
  | test {p B} {ι : Type} {s : Finset ι} {t C f}
      (test : PeriodTest p B s t C f)
      (hs : s.Nonempty) (act : B.Active p w) :
      Span w (.whole p) (B.pole t) (s.sup' hs (fun i => (C i).pole (f i)))

inductive Direct (w : ℝ) : Sector → ℝ → Pole → Pole → Prop
  | cross {a : Route} {i : ℤ} {B C : FreqBox}
      (unram : a.Unram)
      (band : (B.trans (i * logPeriod a.prime)).band = C.band)
      (lt : B.h < C.h)
      (act : C.Active a.prime w) :
      Direct w a.sec (B.crossDur a.prime C) (C.pole (a.turn i)) (B.pole a.tint)
  | digit {a : Route} {x t s : ℝ}
      (ht : 0 < t) (lt : t < s) (hw : s ≤ w) :
      Direct w a.sec (Real.exp x * (s - t)) (s • a.target.pole) (t • a.pool x)

variable {ι : Type} {P : ι → Pencil} {t : Tariff}

abbrev Goal (P : ι → Pencil) := ℝ → Term (Marker P) → ℝ → ℝ

section
variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]

/-- All requirements at one width (without detection). -/
structure Deal (g : Goal P) (t : Tariff) (w : ℝ) (L : LocTests X) (S : Table P X) :
    Prop where
  models : S.Models g w
  price {A c} (h : Price t w A c) : L.costLe (S.cut A) c
  jet (i x a) : L.costLe (S.jet i x a) 0
  span {v A B} (h : Span w v A B) : L.span v (S.cut 0) (S.cut A) (S.cut B)
  direct {v d A B} (h : Direct w v d A B) : L.le v d (S.cut A) (S.cut B)

end

/-- A common station serving after any pin. -/
structure Station (g : Goal P) (t : Tariff) (W : ℝ) where
  A : Arith.{0}
  [sh : Shifts A]
  provider : Provider A
  T : A.C
  [neutral : Neutral T]
  S : Table P (Cut T)
  clone : ∃ d : Clone.Desk (Gauss.TensorCat.of A.G), d.Covers (A.η.obj T) S.Marked
  serve {Q : Pole} (hq : 0 ≤ Q) (hp : Q.IsPin) :
    Deal g t (W-Q.width) (cutTests T) (S.prior Q)

attribute [instance] Station.sh Station.neutral

variable {A B : Pole} {v : Sector} {w c d : ℝ}

lemma Price.nn (h : Price t w A c) : 0 ≤ A := by
  cases h
  · assumption
  · assumption
  · exact FreqBox.pole_nonneg _ _

lemma Span.nn (h : Span w v A B) : 0 ≤ A ∧ 0 ≤ B := by
  cases h with
  | test test hs act =>
    refine ⟨FreqBox.pole_nonneg _ _, ?_⟩
    obtain ⟨i,hi⟩ := hs
    exact (Finset.le_sup' _ hi).trans' (FreqBox.pole_nonneg _ _)

lemma Direct.nn (h : Direct w v d A B) : 0 ≤ A ∧ 0 ≤ B := by
  cases h with
  | cross => exact ⟨FreqBox.pole_nonneg _ _, FreqBox.pole_nonneg _ _⟩
  | @digit a x _ _ ht lt =>
    exact ⟨smul_nonneg (ht.trans lt).le (Sector.pole_nonneg _),
      smul_nonneg ht.le (a.pool_nonneg x)⟩

lemma inf_sup' {M X : Type*} [SemilatticeSup M] [SemilatticeInf X]
    (p : M → Prop) (f : M → X)
    (hsup : ∀ {x y}, p x → p y → p (x ⊔ y) ∧ f (x ⊔ y) = f x ⊓ f y)
    {J : Type*} {s : Finset J} (hs : s.Nonempty) (g : J → M) (hg : ∀ i ∈ s, p (g i)) :
    p (s.sup' hs g) ∧ f (s.sup' hs g) = s.inf' hs (fun i => f (g i)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hg
  | cons i s hi h ih =>
    have h' := ih (fun j hj => hg j (Finset.mem_cons_of_mem hj))
    rw [Finset.sup'_cons h,Finset.inf'_cons h,← h'.2]
    exact hsup (hg i (Finset.mem_cons_self ..)) h'.1

lemma Deal.period {g : Goal P} {X : Type*}
    [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
    {S : Table P X} {L} (h : Deal g t w L S) :
    Period t.r Set.univ w L S.cut where
  cost _ _ hw _ := h.price (.box hw)
  cross _ _ _ _ u _ b lt act := h.direct (.cross u b lt act)
  digit _ _ {_ _} _ ht lt hw := h.direct (.digit ht lt hw)
  span {_ _ _ _ _ C f} test hs act _ := by
    have e := inf_sup' (0 ≤ ·) S.cut
      (fun ha hb => ⟨ha.trans le_sup_left,h.models.sup ha hb⟩)
      hs (fun i => (C i).pole (f i)) (fun _ _ => FreqBox.pole_nonneg _ _)
    rw [← e.2]
    exact h.span (.test test hs act)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly
