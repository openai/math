module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent.Grid
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Step.Turn

/-!
# Relay Čech calculations through the Laurent grid

Nonaugmented cells are identified with grid L/R by an additive relation:
it suffices to check face-compatibility. For the root, supply also one
criterion anchoring constants.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Step

open Laurent.Grid

variable {K : Type} [Field K] {D p : ℕ}

/-- Presentation of Čech cells. -/
structure Relay (K : Type) [Field K] (D p : ℕ) (M : ℕ → Ab) where
  fits {i} : Table K D (i+1) → M i → Prop
  zero {i} : fits (i:=i) 0 0
  add {i x y a b} : fits (i:=i) x a → fits y b → fits (x+y) (a+b)
  neg {i x a} : fits (i:=i) x a → fits (-x) (-a)
  lift {i} (a : M i) : ∃ x ∈ L p, fits x a
  read {i} (x : Table K D (i+1)) : x ∈ L p → ∃ a, fits x a
  test {i x a} : x ∈ L p → fits (i:=i) x a → (a = 0 ↔ x ∈ R p)

namespace Relay

variable {M : ℕ → Ab} (r : Relay K D p M) {i : ℕ}

lemma sub {x y a b} (h : r.fits (i:=i) x a) (g : r.fits y b) : r.fits (x-y) (a-b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact r.add h (r.neg g)

lemma sign {x a} (h : r.fits (i:=i) x a) (n : ℕ) : r.fits (sgn n • x) (sgn n • a) := by
  induction n with
  | zero => simpa
  | succ n ih => simpa using r.neg ih

lemma boundary {x : Table K D (i+1)} (b : ℕ → M (i+1))
    (h : ∀ t, r.fits ((grid K D).map (.δ (i+1) t) x) (b t)) :
    r.fits (alt x) (∑ t ∈ Finset.range (i+2), sgn t • b t) := by
  rw [alt,CoAb.alt_apply]
  generalize Finset.range (i+2) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact r.zero
  | @insert t s ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht]; exact r.add (r.sign (h t) _) ih

def Compatible (d : ∀ {i}, M i → M (i+1)) : Prop :=
  ∀ {i} (x : Table K D (i+1)) (a), r.fits x a → r.fits (alt x) (d a)

variable {d : ∀ {i}, M i → M (i+1)}

lemma lift_cycle (h : p < D) (c : r.Compatible d) (a : M i) (z : d a = 0) :
    ∃ y ∈ L p, r.fits (alt y) a := by
  obtain ⟨x,l,f⟩ := r.lift a
  have m := (r.test (alt_mem l) (c x a f)).mp z
  obtain ⟨y,t,u⟩ := fill_mod h l m
  obtain ⟨b,g⟩ := r.read _ (alt_mem t)
  have eq := (r.test (sub_mem l (alt_mem t)) (r.sub f g)).mpr u
  exact ⟨_,t,(sub_eq_zero.mp eq).symm ▸ g⟩

lemma uniq {x a b} (f : r.fits (i:=i) x a) (g : r.fits x b) : a = b := by
  have z := r.sub f g
  rw [sub_self] at z
  exact sub_eq_zero.mp ((r.test (zero_mem _) z).mpr (zero_mem _))

lemma fill (h : p < D) (c : r.Compatible d) (a : M (i+1)) (z : d a = 0) :
    ∃ b, d b = a := by
  obtain ⟨y,l,f⟩ := r.lift_cycle h c a z
  obtain ⟨b,g⟩ := r.read _ l
  exact ⟨b,r.uniq (c _ _ g) f⟩

end Relay

open CategoryTheory

variable {X : Spc} (u : X ⟶ spec K) (P : Family X)

abbrev Rise (D p) :=
  Relay K D (p+1) (fun i => .of (doubleCell u P p i))

abbrev Soil (D) := Relay K D 0 (cell u P 0)

variable {u P}

lemma Rise.clears (r : Rise u P D p) (h : p+1 < D) (z : (Gm X).Cocycle P)
    (g : ∀ {i} (α : Δ (i+1) (i+2)) x a, r.fits x a →
      r.fits ((grid K D).map α x) (turn z α a)) : Clears u z p := by
  have c : r.Compatible (fun a => diff u z a) := by
    intro i x a f
    have := r.boundary _ (fun t => g (.δ _ t) x a f)
    erw [← diff_formula] at this
    exact this
  refine ⟨?_,fun a => r.fill h c a⟩
  intro a z
  obtain ⟨x,l,f⟩ := r.lift_cycle h c a z
  refine (r.test (alt_mem l) f).mpr (alt_mem ?_)
  intro w
  have e : support w = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (by rintro _ ⟨i,_⟩; exact i.elim0)
  have t : x w ∈ Laurent.log K (support w) (p+1) := l w
  change x w ∈ Laurent.rel K (support w) (p+1)
  rwa [e,Laurent.Reads.rel_empty_succ,← e]

lemma Soil.root (r : Soil u P D) (h : 0 < D)
    (g : ∀ {i} (α : Δ (i+1) (i+2)) x a, r.fits x a →
      r.fits ((grid K D).map α x) (face α a))
    (pin : ∀ x : Table K D 0, x ∈ L 0 → ∃ t, r.fits (alt x) (seed u P t))
    (inj : Function.Injective (seed u P)) : Root u P := by
  have c : r.Compatible (fun a => δ a) := by
    intro i x a f
    change r.fits _ (δ a)
    rw [δ_formula]
    exact r.boundary _ (fun t => g _ x a f)
  refine ⟨inj,?_,fun a => r.fill h c a⟩
  intro a z
  obtain ⟨x,l,f⟩ := r.lift_cycle h c a z
  obtain ⟨t,k⟩ := pin x l
  exact ⟨t,r.uniq k f⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Step
