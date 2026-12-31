module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.BookLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips.Pile
import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi

/-!
# Joint convexity with additional summand scores

Paper 1, `measurements:D:prices`(6), on the tagged description (`boosted_eq`
identifies the literal price). Linear expansion also for use in product formula.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips

open scoped Ac NNReal
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C] {H : Type} [Zero H] {good : C → Prop}

/-- As `Config`, with additional *shifts* on wire blocks (minus the
manuscript "additional score" on outputs). -/
abbrev Flex (A B : Bank) (S L : Type) :=
  Config A.pos B.pos S L × A.Weights × B.Weights

variable {A B : Bank} {S L N : Type}

namespace Flex

variable (z : Flex A B S L)

abbrev core := z.1
abbrev inp := z.2.1
abbrev out := z.2.2

abbrev Runs (x : A.pos → C) (y : B.pos → C)
    (f : L → Mor (A.shape.eval x) (B.shape.eval y)) (z : Flex A B S L) :=
  z.core.Runs (A.ports x 0) (B.ports y 0) f

abbrev slots (A B : Bank) (S : Type) := S ⊕ A.pos ⊕ B.pos

def arena (A B : Bank) (F : Format S L) : Format (slots A B S) (Bank.Rows A B L) :=
  (A.sites (fun i => .inr (.inl i))).prod
    ((F.map Sum.inl).prod (B.sites fun j => .inr (.inr j)))

def home (A B : Bank) (o : Apt N) (g : S → Apt N) : slots A B S → Apt N :=
  Sum.elim g (fun _ => o)

def expand : Flex A B S L →ₗ[ℝ]
    Config A.pos B.pos (slots A B S) (Bank.Rows A B L) where
  toFun z :=
    (z.core.tin, z.core.tout,
      Sum.elim z.core.coord
        (Sum.elim (fun i => ⟨0, z.core.tin i⟩) (fun j => ⟨0, z.core.tout j⟩)),
      A.charge B z.inp z.out z.core.score)
  map_add' z w := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext ?_) (funext ?_)))
    · rintro (_ | (_|_))
      · rfl
      all_goals apply Complex.ext <;> simp [Config.tin,Config.tout,core]
    · intro i
      change A.charge B (z.inp + w.inp) (z.out + w.out) (z.core.score + w.core.score) i =
        A.charge B z.inp z.out z.core.score i + A.charge B w.inp w.out w.core.score i
      simp only [Bank.charge,Bank.score, Pi.add_apply, Finset.sum_add_distrib]
      abel
  map_smul' c z := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext ?_) (funext ?_)))
    · rintro (_ | (_|_))
      · rfl
      all_goals apply Complex.ext <;> simp [Config.tin,Config.tout,core]
    · intro i
      change A.charge B (c • z.inp) (c • z.out) (c • z.core.score) i =
        c * A.charge B z.inp z.out z.core.score i
      simp [Bank.charge,Bank.score, smul_eq_mul, Finset.mul_sum, mul_add]

theorem sites_score {P : Type} (r : A.pos → P) (s) :
    (A.sites r).LocalSum (A.score s) := by
  unfold Bank.score Bank.sites pins
  simp only [← finsum_eq_sum_of_fintype]
  exact .pi fun _ => .single ..

theorem scores {F : Format S L} (h : F.LocalSum z.core.score) :
    (arena A B F).LocalSum (expand z).score :=
  (sites_score _ z.inp).prod ((h.map _).prod (sites_score _ z.out).neg)

theorem format (F : Format S L) (o : Apt N) (g : S → Apt N) :
    (expand z).format (arena A B F) (home A B o g) =
      (A.pinsAt _ z.core.tin).prod ((z.core.format F g).prod (B.pinsAt _ z.core.tout)) := by
  ext site i j
  simp [arena,home,Config.format,Bank.pinsAt,Bank.sites,pins_eq,expand,Config.coord]
  have ht t : o.site ⟨0,t⟩ = site ↔ site = (0,t) := by simp [Apt.site,eq_comm]
  simp only [ht]
  exact and_left_comm

variable {x : A.pos → C} {y : B.pos → C}
variable {f : L → Mor (A.shape.eval x) (B.shape.eval y)}

theorem runs (a : Mask A x) (b : Mask B y) (h : z.Runs x y f) :
    (expand z).Runs (A.ports x 0) (B.ports y 0) (stamp a b f) :=
  fun i => (Directed.Runs.shape (fun j => a j (i.1 j)) 1 1 (le_refl z.core.tin)).seq
    ((h i.2.1).seq (Directed.Runs.shape (fun j => b j (i.2.2 j)) 1 1 (le_refl z.core.tout)))

variable [Finite L]

def pay (p : Price C (RayStar N)) (a : Mask A x) (b : Mask B y)
    (F : Format S L) (g : S → Apt N) (f : L → Mor (A.shape.eval x) (B.shape.eval y))
    (z : Flex A B S L) :=
  boosted p a b z.core.tin z.core.tout z.inp z.out (z.core.format F g) z.core.score f

theorem pay_eq (p : Price C (RayStar N)) (a : Mask A x) (b : Mask B y)
    (F : Format S L) (o : Apt N) (g : S → Apt N)
    (f : L → Mor (A.shape.eval x) (B.shape.eval y)) :
    pay p a b F g f z =
      p.placed (A.ports x 0) (B.ports y 0) (arena A B F)
        (home A B o g) (stamp a b f) (expand z) := by
  unfold Price.placed
  rw [format]
  rfl

/-- No conditions on masks: geometric convexity only needs that each wire's
block labels can be pinned at its site. To interpret as summand shifts, take
direct-summand masks and use `boosted_eq`. -/
theorem joint {p : Price C (RayStar N)} [Nontrivial N] (hp : p.BookLaw good)
    (a : Mask A x) (b : Mask B y) (gx : ∀ i, good (x i)) (gy : ∀ i, good (y i))
    (F : Format S L) (g : S → Apt N)
    {ι : Type} [Finite ι] (w : ι → ℝ) (v : ι → Flex A B S L)
    (hw : ∀ i, 0 ≤ w i) (h1 : (∑ᶠ i, w i) = 1) (hz : z = ∑ᶠ i, w i • v i)
    (hs : ∀ i, F.LocalSum (v i).core.score)
    (hv : ∀ i, (v i).Runs x y f) (hr : z.Runs x y f) :
    pay p a b F g f z ≤
      ∑ᶠ i, (↑(w i) : WithBot ℝ) * pay p a b F g f (v i) := by
  obtain ⟨c,d,h⟩ := exists_pair_ne N
  simp_rw [pay_eq _ _ _ _ _ ⟨c,d,h⟩]
  refine hp.joint (A := A.ports x 0) (B := B.ports y 0) gx gy _ _ _
    w (fun i => expand (v i)) (expand z) hw h1 ?_ (fun i => scores _ (hs i))
    (fun i => runs _ _ _ (hv i)) (runs _ _ _ hr)
  let := Fintype.ofFinite ι
  simp [hz,finsum_eq_sum_of_fintype]

end Flex

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips
