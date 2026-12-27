module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Pattern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Info
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Capacity


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

open BSD

namespace BSDSpec.Skylark.Patterns
open Probe Stone Pattern

variable {S : Type} {P : Probe} {B : P.Stone}

/-- Algebra system. -/
structure Fields (S : Type) [SemilatticeInf S] (B : P.Stone) where
  alg : S → B.Privacy
  mono : Monotone alg

namespace Fields

variable {m : Stage} [SemilatticeInf S] (F : Fields S B) (U V : Pattern S m)
variable {X Y : P.C}

/-- Solution label for pattern `U`. -/
def solution (x : B.L X U.Letter) : Prop :=
  ∀ t ∈ U.tests, (F.alg t.reader).read (x.map t.f)

theorem solution_const (a : U.Letter) : F.solution U (X := X) (.const _ a) :=
  fun _ _ _ _ _ => rfl

@[simp]
theorem solution_prod (x : B.L X (prod U V).Letter) :
    F.solution (prod U V) x ↔
      F.solution U (x.map Prod.fst) ∧ F.solution V (x.map Prod.snd) := by
  simp only [solution, Pattern.prod, List.forall_mem_append, List.forall_mem_map]
  rfl

@[simp]
theorem solution_twice (s t : S) (x : B.L X Bool) :
    F.solution (twice (m := m) s t) x ↔ (F.alg s ⊓ F.alg t).read x := by
  simp only [solution, twice, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, Privacy.read_inf]
  rfl

variable {F U V} {x : B.L X U.Letter}

theorem solution.pull (h : F.solution U x) (a : Y ⟶ X) :
    F.solution U (B.pull a x) :=
  fun t ht => (h t ht).pull a

variable (F) [OrderBot S]

abbrev quiet : B.Privacy := F.alg ⊥

@[simp]
theorem solution_fiber (a : U ⟶ V) (x : B.L X U.Letter) :
    F.solution (fiber a) x ↔ F.quiet.read (x.map a) ∧ F.solution U x := by
  simp only [solution, fiber, List.forall_mem_cons]

def gain (U : Pattern S m) : ℝ≥0∞ :=
  F.quiet.amount (fun _ x => F.solution U x)

theorem gain_le {r : ℝ≥0∞}
    (h : ∀ ⦃X⦄ (x : B.L X U.Letter), F.solution U x → F.quiet.price x ≤ r) :
    F.gain U ≤ r :=
  F.quiet.amount_le h

theorem price_le_gain (hx : F.solution U x) :
    F.quiet.price x ≤ F.gain U :=
  F.quiet.price_le_amount hx

theorem gain_twice (s t : S) :
    F.gain (twice (m := m) s t) = (F.alg s ⊓ F.alg t).info F.quiet Bool :=
  congrArg F.quiet.amount (funext fun _ => funext fun x => propext (F.solution_twice s t x))

theorem gain_prod (U V : Pattern S m) : F.gain (U.prod V) = F.gain U + F.gain V := by
  have eq := F.quiet.amount_pair (fun _ x => F.solution U x) (fun _ x => F.solution V x)
    ⟨P.k.term,_,F.solution_const U Classical.ofNonempty⟩
    ⟨P.k.term,_,F.solution_const V Classical.ofNonempty⟩
    (fun _ _ a _ hx => hx.pull a) (fun _ _ a _ hx => hx.pull a)
  refine Eq.trans ?_ eq
  exact congrArg F.quiet.amount (funext fun _ => funext fun x => propext (F.solution_prod U V x))

theorem gain_single (a : Code) (s : S) :
    F.gain (single (m := m) a s) = (F.alg s).info F.quiet a.Ty := by
  refine congrArg F.quiet.amount (funext fun _ => funext fun x => propext ?_)
  simp only [solution, single, List.forall_mem_singleton]
  rfl

def Calibrated (v : S → ℝ) : Prop :=
  ∀ s t, (F.alg s ⊓ F.alg t).Width F.quiet (v (s ⊓ t))

variable {F} {v : S → ℝ}

theorem Calibrated.width (h : F.Calibrated v) (s) : (F.alg s).Width F.quiet (v s) := by
  simpa using h s s

/-- Calibrated algebras preserve meets. -/
theorem Calibrated.inf
    (h : F.Calibrated v) (s t : S) :
    F.alg (s ⊓ t) = F.alg s ⊓ F.alg t :=
  (h.width (s ⊓ t)).eq_of_le (h s t) (F.mono bot_le)
    (le_inf (F.mono inf_le_left) (F.mono inf_le_right))


theorem solution.entails (hx : F.solution U x) (h : F.Calibrated v)
    {s : S} {a : Code} {f : U.Letter → a.Ty} (he : U.Entails s a f) :
    (F.alg s).read (x.map f) := by
  induction he with
  | test ht => exact hx _ ht
  | joint _ _ _ _ det ih =>
    exact fun _ _ k => det _ _ fun i => ih i _ _ k
  | mono _ hl ih => exact ih.mono (F.mono hl)
  | inf _ _ _ i j => rw [h.inf,Privacy.read_inf]; exact ⟨i,j⟩

theorem solution.read (hx : F.solution U x) (h : F.Calibrated v) {s : S} (hs : U.Full s) :
    (F.alg s).read x :=
  fun _ _ k => hs fun _ _ he => hx.entails h he _ _ k

theorem solution.map (hx : F.solution U x) (h : F.Calibrated v) (a : U ⟶ V) :
    F.solution V (x.map a) :=
  fun _ ht => hx.entails h ((Entails.test ht).comp a)

theorem Calibrated.gain_fiber (h : F.Calibrated v) (a : U ⟶ V) : F.gain U ≤ F.gain V + F.gain (fiber a) := by
  refine F.gain_le fun X x hx =>
    le_trans ?_ (add_le_add (F.price_le_gain (hx.map h a)) le_rfl)
  refine F.quiet.price_bind x _ fun b hb =>
    F.price_le_gain ((F.solution_fiber a (B.pull b x)).mpr ⟨hb,hx.pull b⟩)

theorem Calibrated.gain_bound (h : F.Calibrated v) {U : Pattern S} {s} (hs : U.Full s) :
    F.gain U ≤ ENNReal.ofReal (v s * Real.log (Nat.card U.Letter)) :=
  F.gain_le fun _ _ hx =>
    (Privacy.price_le_info _ _ (hx.read h hs)).trans ((h.width s).info_eq _).le

variable [IsDirectedOrder S]

theorem Calibrated.finite (h : F.Calibrated v) (U : Pattern S) : F.gain U ≠ ⊤ := by
  obtain ⟨s,hs⟩ := U.exists_full
  exact ((h.gain_bound hs).trans_lt ENNReal.ofReal_lt_top).ne

theorem Calibrated.law (h : F.Calibrated v) :
    Law v (fun U => (F.gain U).toReal) where
  nonneg _ := ENNReal.toReal_nonneg
  quiet {U} hq := by
    have he : F.gain U = 0 := nonpos_iff_eq_zero.mp
      (F.gain_le fun _ _ hx => (hx.read h hq).price_eq_zero.le)
    rw [he, ENNReal.toReal_zero]
  prod U V := by rw [F.gain_prod, ENNReal.toReal_add (h.finite _) (h.finite _)]
  fiber a := by
    rw [← ENNReal.toReal_add (h.finite _) (h.finite _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h.finite _,h.finite _⟩) (h.gain_fiber a)
  single a s := by
    have hone : 1 ≤ Nat.card a.Ty := Nat.card_pos
    rw [F.gain_single, (h.width s).info_eq, ENNReal.toReal_ofReal
      (mul_nonneg (h.width s).nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hone)))]

end Fields

end BSDSpec.Skylark.Patterns

end OAI.NumberTheory.BirchSwinnertonDyer
