module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Normal
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Prime

/-!
# Reconstructing Picard classes from divisors
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]

namespace WeilDiv

/-- A Picard class represented by a divisor. -/
def Represents (D : X.WeilDiv) (c : X.Pic) : Prop :=
  ∃ (L : X.Line) (m : X.functionField), m ≠ 0 ∧ L.divisor m = D ∧ X.pic L = c

lemma represents_zero : Represents (0 : X.WeilDiv) 0 :=
  ⟨1, 1, one_ne_zero, LineBundle.divisor_one, rfl⟩

variable {D E : X.WeilDiv} {c d : X.Pic}

lemma Represents.add (h : Represents D c) (g : Represents E d) : Represents (D+E) (c+d) := by
  obtain ⟨L,m,hm,rfl,rfl⟩ := h
  obtain ⟨K,n,hn,rfl,rfl⟩ := g
  exact ⟨L*K,m*n,mul_ne_zero hm hn,LineBundle.divisor_mul hm hn,rfl⟩

lemma Represents.sub (h : Represents D c) (g : Represents E d) : Represents (D-E) (c-d) := by
  obtain ⟨L,m,hm,rfl,rfl⟩ := h
  obtain ⟨K,n,hn,rfl,rfl⟩ := g
  exact ⟨L/K,m/n,div_ne_zero hm hn,LineBundle.divisor_div hm hn,rfl⟩

omit [AlgebraicGeometry.IsNoetherian X] [IsIntegral X] in
lemma inductionOn {P : X.WeilDiv → Prop} (D : X.WeilDiv) (zero : P 0)
    (sub : ∀ D E, P D → P E → P (D-E))
    (prime : ∀ p, P (Finsupp.single p 1)) : P D := by
  have add (D E) (h : P D) (g : P E) : P (D+E) := by
    simpa using sub _ _ h (sub _ _ zero g)
  induction D using Finsupp.induction_linear with
  | zero => exact zero
  | add => exact add _ _ ‹_› ‹_›
  | single p n =>
    induction n using Int.induction_on with
    | zero => simpa
    | succ n ih => rw [Finsupp.single_add]; exact add _ _ ih (prime p)
    | pred n ih => rw [Finsupp.single_sub]; exact sub _ _ ih (prime p)

lemma represents_of_cutsPrime {L : X.Line} {s : X.Raw} {p : X.PrimeDiv}
    (h : L.CutsPrime s p) : Represents (Finsupp.single p 1) (X.pic L) :=
  ⟨L,_,h.nonzero,h.divisor,rfl⟩

variable (reg : ∀ x, IsRegularLocalRing (X.Os x))
include reg

lemma Represents.unique (h : Represents D c) (g : Represents D d) : c = d := by
  obtain ⟨L,m,hm,rfl,rfl⟩ := h
  obtain ⟨K,n,hn,e,rfl⟩ := g
  apply X.pic_eq.mpr (LineBundle.isomorphic_of_divisor _ hm hn e.symm)
  intro x
  have := IsRegularLocalRing.uniqueFactorizationMonoid (X.Os x)
  infer_instance

lemma exists_represents (D : X.WeilDiv) : ∃ c, Represents D c := by
  induction D using inductionOn with
  | zero => exact ⟨_,represents_zero⟩
  | sub D E hd he =>
    obtain ⟨_,h⟩ := hd
    obtain ⟨_,g⟩ := he
    exact ⟨_,h.sub g⟩
  | prime p =>
    obtain ⟨_,_,h⟩ := LineBundle.exists_cutsPrime reg p
    exact ⟨_,represents_of_cutsPrime h⟩

def toPic : X.WeilDiv →+ X.Pic where
  toFun D := (exists_represents reg D).choose
  map_zero' := (exists_represents reg 0).choose_spec.unique reg represents_zero
  map_add' D E := (exists_represents reg (D+E)).choose_spec.unique reg
    ((exists_represents reg D).choose_spec.add (exists_represents reg E).choose_spec)

lemma represents_toPic (D : X.WeilDiv) : Represents D (toPic reg D) :=
  (exists_represents reg D).choose_spec

lemma toPic_of_cutsPrime {L : X.Line} {s : X.Raw} {p : X.PrimeDiv}
    (h : L.CutsPrime s p) : toPic reg (Finsupp.single p 1) = X.pic L :=
  (represents_toPic reg _).unique reg (represents_of_cutsPrime h)

lemma toPic_divisor (L : X.Line) {m : X.functionField} (hm : m ≠ 0) :
    toPic reg (L.divisor m) = X.pic L :=
  (represents_toPic reg _).unique reg ⟨L,m,hm,rfl,rfl⟩

lemma toPic_surjective : Function.Surjective (toPic reg) := by
  intro c
  obtain ⟨L,rfl⟩ := X.pic_surjective c
  exact ⟨_,toPic_divisor reg L one_ne_zero⟩

end WeilDiv

end AlgebraicGeometry.Scheme
