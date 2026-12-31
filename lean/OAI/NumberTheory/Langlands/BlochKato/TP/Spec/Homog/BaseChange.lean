module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog.Tilt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog.Degree

/-!
# Homogenization at bounded degree

Output uses only nonnegative exponents. We compare in Laurent polynomials.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog

open AddMonoidAlgebra

variable {ι A T S : Type} [Fintype ι] [Ring A]

def allOnes (a : ℕ) : All ι := fun _ => a

/-- Clear actual polynomials. -/
def actual (a : ℕ) (p : AddMonoidAlgebra A (ι → ℤ)) : AddMonoidAlgebra A (Pos ι) :=
  mapDomain (exp a 0) p

/-- Clear formal polynomials, accounting for replacement of atoms by
their level h numerators. -/
def letterIdx (j : T → S) (h a : ℕ) (x : Idx (ι → ℤ) T) : Idx (Pos ι) S :=
  (exp a (x.2.toMul.toList.length * h) x.1, .ofMul (FreeMonoid.map j x.2.toMul))

def formal (j : T → S) (h a : ℕ) (p : Poly (ι → ℤ) T) : Poly (Pos ι) S :=
  mapDomain (letterIdx j h a) p

abbrev invert := mapDomainRingHom A (up (ι := ι))
abbrev pullRatio := mapDomainRingHom A (ratio (ι := ι))

theorem actual_eq {a : ℕ} {p : AddMonoidAlgebra A (ι → ℤ)}
    (e : ∀ x ∈ p.coeff.support, Exact a 0 x) :
    invert (actual a p) = single (allOnes a) 1 * pullRatio p :=
  map_lift _ _ _ _ _ fun x hx => funext fun i => by simpa [up,allOnes] using e x hx i

abbrev tiltRatio (j : T → S) (h : ℕ) := tilt (ratio (ι := ι)) j (-(allOnes h))

def Clear (h a : ℕ) (p : Poly (ι → ℤ) T) : Prop :=
  ∀ x ∈ p.coeff.support, Exact a (x.2.toMul.toList.length * h) x.1

theorem formal_eq (j : T → S) {h a : ℕ} {p : Poly (ι → ℤ) T} (e : Clear h a p) :
    extend up (formal j h a p) = X (allOnes a) * tiltRatio j h p := by
  refine map_lift p (letterIdx j h a) (idx up) (changeIdx _ j _) (_,0) ?_
  intro x hx
  refine Prod.ext (funext fun i => ?_) ?_
  · simp [idx,letterIdx,changeIdx, up, allOnes, e x hx i, sub_eq_add_neg, add_assoc]
  · exact (zero_add _).symm

def Covers (a : T → AddMonoidAlgebra A (ι → ℤ)) (j : T → S) (h : ℕ)
    (b : S → AddMonoidAlgebra A (Pos ι)) : Prop :=
  ∀ t, invert (b (j t)) = single (allOnes h) 1 * pullRatio (a t)

omit [Fintype ι] in
theorem invert_inj : Function.Injective (invert (A := A) (ι := ι)) :=
  mapDomain_injective up_inj

theorem Covers.eval {a : T → AddMonoidAlgebra A (ι → ℤ)} {j : T → S} {h : ℕ}
    {b : S → AddMonoidAlgebra A (Pos ι)} (hc : Covers a j h b)
    {n : ℕ} {p : Poly (ι → ℤ) T} (e : Clear h n p) :
    invert (plug b (formal j h n p)) =
      single (allOnes n) 1 * pullRatio (plug a p) := by
  let b' (s : S) := invert (b s)
  have ht (t) : single (-allOnes h) 1 * b' (j t) = pullRatio (a t) := by
    unfold b'
    rw [hc t, ← mul_assoc, single_mul_single, one_mul, neg_add_cancel]
    exact one_mul _
  have g : plug b' (tiltRatio j h p) = pullRatio (plug a p) :=
    plug_tilt _ _ _ _ _ ht p
  have g' : plug b' (extend up (formal j h n p)) = _ := plug_extend up b (formal j h n p)
  rw [formal_eq j e, map_mul, plug_X,g] at g'
  exact g'.symm

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog
