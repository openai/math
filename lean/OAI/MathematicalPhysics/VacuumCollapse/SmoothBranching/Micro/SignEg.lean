module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignQuant

/-!
# Symbolic flux and energy for evolutions

Basic Egorov calculation. Typically use
`variable [QuantAPI] [EgAPI]`.

* `SingleGen b p l G` : G (the generator at one time) has Weyl symbol
  `genSym p l` (`−i p + l`, principal term skew scalar). Symbol
  hypotheses include classical (no-loss) bounds at high frequency through
  three derivatives of p, two of l. As with `Quant`, optional final
  `full` flag. No homogeneity required.
* `MultiGen` : several branches, symbol block-diagonal. Remainder
  operator need not be block-diagonal.

For either predicate:

* `.ord` : order 1. `.skew` : bounded symmetric part estimate at
  every level.
* `.flux`, `.inter` : calculus of observables (resp. intertwiners).
  Specifically: along `y' = Gy`, the derivative of `⟨y, A y⟩` is
  `⟨y, (A' + energyFlux G A) y⟩`.
  Given a symbol to sufficient accuracy for A, the energy flux operator's
  symbol is `hamFlux`. Similarly for `(A y)' − H(A y)`.
  Variants `.flux_loss`, `.inter_loss` allow (small) symbolic losses
  on the input observable.
* `.shift` : conjugation by Sobolev weights.
* `.neg`, `.adj`, `.dual`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix RealArith

open Ultra Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Generators -/

section

variable {n : ℕ} {I J P : Type}

def liftSob (s : ℝ) (A : FOp n I J) : FOp n I J :=
  weightOp (vsob s) ∘ₗ A ∘ₗ weightOp (vsob (-s))

def energyFlux (G A : Op I I) : Op I I :=
  A ∘ₗ G + adj G ∘ₗ A

def interFlux (G : Op I I) (H : Op J J) (A : Op I J) : Op I J :=
  A ∘ₗ G - H ∘ₗ A

/-- Criterion for energy estimates (without symbols). -/
structure SkewGen (b : Budget) (G : Hy (FOp n I I)) : Prop where
  ord : OrdOp b 1 G
  energy (s : ℝ) : ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (0 ≤ C ∧ ∀ u, Fits (vsob (s+1)) u →
    |(wpair (vsob s) u (G u)).re| ≤ C * (wpair (vsob s) u u).re)

variable [Fintype I] [Fintype J]

def hamFlux (p : PS n → ℝ) (l a : MSym n I I) : MSym n I I :=
  fun z => hamApply p a z + a z * l z + (l z)ᴴ * a z

def hamInter (p : PS n → ℝ) (l : MSym n I I) (k : MSym n J J) (a : MSym n I J) :
    MSym n I J :=
  fun z => hamApply p a z + a z * l z - k z * a z

variable [DecidableEq I]

def oscSym (p : PS n → ℝ) : MSym n I I :=
  fun z => (-Complex.I * p z) • 1

def genSym (p : PS n → ℝ) (l : MSym n I I) : MSym n I I := oscSym p + l

structure SingleGen (b : Budget) (p : Hy (PS n → ℝ)) (l : Hy (MSym n I I))
    (G : Hy (FOp n I I)) (full : Bool := false) : Prop where
  jp : HighJet b 1 0 1 3 p
  jl : HighJet b 1 0 0 2 l
  quant : Quant b 1 (198/100) (genSym p l) G full

structure MultiGen [Fintype P] (b : Budget) (p : Hy (P → PS n → ℝ))
    (l : Hy (P → MSym n I I)) (G : Hy (FOp n (P × I) (P × I))) (full : Bool := false) :
    Prop where
  jp (i : P) : HighJet b 1 0 1 3 (p i)
  jl (i : P) : HighJet b 1 0 0 2 (l i)
  quant : Quant b 1 (198/100) (sdiag fun i => genSym (p i) (l i)) G full

end

class EgBaseAPI : Prop where
  skewGen_of_quant {n : ℕ} {I : Type} [Fintype I] {b : Budget} {full : Bool}
      {a : Hy (MSym n I I)} {G : Hy (FOp n I I)}
      (h : Quant b 1 1 a G full)
      (ja : HighJet b 1 0 1 2 a)
      (hs : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → Ev ((a z)ᴴ = -a z)) :
    SkewGen b G

  skewGen_of_osc {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {full : Bool} {p : Hy (PS n → ℝ)} {G : Hy (FOp n I I)}
      (h : Quant b 1 1 (oscSym p) G full) (jp : HighJet b 1 0 1 3 p) :
    SkewGen b G

  skewGen_of_multi {n : ℕ} {I P : Type} [Fintype I] [Fintype P] [DecidableEq I]
      {b : Budget} {full : Bool} {p : Hy (P → PS n → ℝ)} {G : Hy (FOp n (P × I) (P × I))}
      (h : Quant b 1 1 (sdiag fun i => oscSym (p i)) G full)
      (jp : ∀ i, HighJet b 1 0 1 3 (p i)) :
    SkewGen b G

export EgBaseAPI (skewGen_of_quant skewGen_of_osc skewGen_of_multi)

/-! ## Flux calculus -/

class SingleGenAPI : Prop where

  principal {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {full : Bool} {p : Hy (PS n → ℝ)}
      {l : Hy (MSym n I I)} {G : Hy (FOp n I I)}
      (h : SingleGen b p l G full) :
    Quant b 1 1 (oscSym p) G full

  mono {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {full : Bool} {p : Hy (PS n → ℝ)}
      {l : Hy (MSym n I I)} {G : Hy (FOp n I I)}
      (h : SingleGen b p l G full) {b' : Budget} (hb : b ≤ b') :
    SingleGen b' p l G full

  neg {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {full : Bool} {p : Hy (PS n → ℝ)}
      {l : Hy (MSym n I I)} {G : Hy (FOp n I I)}
      (h : SingleGen b p l G full) :
    SingleGen b (-p) (-l) (-G) full

  dual {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {full : Bool} {p : Hy (PS n → ℝ)}
      {l : Hy (MSym n I I)} {G : Hy (FOp n I I)}
      (h : SingleGen b p l G full) :
    SingleGen b p (-(fun z => (l z)ᴴ)) (-adj G) full

  shift {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {b : Budget} {full : Bool} {p : Hy (PS n → ℝ)}
      {l : Hy (MSym n I I)} {G : Hy (FOp n I I)}
      (h : SingleGen b p l G full) (s : ℝ) :
    SingleGen b p (sobShift s p l) (liftSob s G) full

  inter {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {J : Type} [Fintype J] [DecidableEq J]
      {b : Budget} {full : Bool} {p : Hy (PS n → ℝ)}
      {l : Hy (MSym n I I)} {G : Hy (FOp n I I)}
      {k : Hy (MSym n J J)} {H : Hy (FOp n J J)}
      {a : Hy (MSym n I J)} {A : Hy (FOp n I J)}
      (h : SingleGen b p l G full) (hh : SingleGen b p k H full)
      {m : ℝ} (ha : Quant b m (198/100) a A full)
      (ja : HighJet b 1 0 m 2 a) :
    Quant b m (98/100) (hamInter p l k a)
      (interFlux G H A) full

  inter_loss {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {J : Type} [Fintype J] [DecidableEq J]
      {b : Budget} {full : Bool} {p : Hy (PS n → ℝ)}
      {l : Hy (MSym n I I)} {G : Hy (FOp n I I)}
      {k : Hy (MSym n J J)} {H : Hy (FOp n J J)}
      {a : Hy (MSym n I J)} {A : Hy (FOp n I J)}
      (h : SingleGen b p l G full) (hh : SingleGen b p k H full)
      {m : ℝ} (ha : Quant b m (198/100) a A full)
      (ja : HighJet b (199/200) (1/200) m 2 a) :
    Quant b (m+1/100) (99/100)
      (hamInter p l k a)
      (interFlux G H A) full

namespace SingleGen
export SingleGenAPI (principal mono neg dual shift inter inter_loss)
end SingleGen

class MultiGenAPI : Prop where

  principal {n : ℕ} {I P : Type} [Fintype I] [Fintype P] [DecidableEq I]
      {b : Budget} {full : Bool} {p : Hy (P → PS n → ℝ)}
      {l : Hy (P → MSym n I I)} {G : Hy (FOp n (P × I) (P × I))}
      (h : MultiGen b p l G full) :
    Quant b 1 1 (sdiag fun i => oscSym (p i)) G full

  mono {n : ℕ} {I P : Type} [Fintype I] [Fintype P] [DecidableEq I]
      {b : Budget} {full : Bool} {p : Hy (P → PS n → ℝ)}
      {l : Hy (P → MSym n I I)} {G : Hy (FOp n (P × I) (P × I))}
      (h : MultiGen b p l G full) {b' : Budget} (hb : b ≤ b') :
    MultiGen b' p l G full

  neg {n : ℕ} {I P : Type} [Fintype I] [Fintype P] [DecidableEq I]
      {b : Budget} {full : Bool} {p : Hy (P → PS n → ℝ)}
      {l : Hy (P → MSym n I I)} {G : Hy (FOp n (P × I) (P × I))}
      (h : MultiGen b p l G full) :
    MultiGen b (-p) (-l) (-G) full

  dual {n : ℕ} {I P : Type} [Fintype I] [Fintype P] [DecidableEq I]
      {b : Budget} {full : Bool} {p : Hy (P → PS n → ℝ)}
      {l : Hy (P → MSym n I I)} {G : Hy (FOp n (P × I) (P × I))}
      (h : MultiGen b p l G full) :
    MultiGen b p (-(fun i z => (l i z)ᴴ)) (-adj G) full

  shift {n : ℕ} {I P : Type} [Fintype I] [Fintype P] [DecidableEq I]
      {b : Budget} {full : Bool} {p : Hy (P → PS n → ℝ)}
      {l : Hy (P → MSym n I I)} {G : Hy (FOp n (P × I) (P × I))}
      (h : MultiGen b p l G full) (s : ℝ) :
    MultiGen b p (fun i => sobShift s (p i) (l i)) (liftSob s G) full

  inter {n : ℕ} {I P : Type} [Fintype I] [Fintype P] [DecidableEq I]
      {J : Type} [Fintype J] [DecidableEq J]
      {b : Budget} {full : Bool} {p : Hy (P → PS n → ℝ)}
      {l : Hy (P → MSym n I I)} {G : Hy (FOp n (P × I) (P × I))}
      {k : Hy (P → MSym n J J)} {H : Hy (FOp n (P × J) (P × J))}
      {a : Hy (P → MSym n I J)} {A : Hy (FOp n (P × I) (P × J))}
      (h : MultiGen b p l G full) (hh : MultiGen b p k H full)
      {m : ℝ} (ha : Quant b m (198/100) (sdiag a) A full)
      (ja : ∀ i, HighJet b 1 0 m 2 (a i)) :
    Quant b m (98/100) (sdiag fun i => hamInter (p i) (l i) (k i) (a i))
      (interFlux G H A) full

  inter_loss {n : ℕ} {I P : Type} [Fintype I] [Fintype P] [DecidableEq I]
      {J : Type} [Fintype J] [DecidableEq J]
      {b : Budget} {full : Bool} {p : Hy (P → PS n → ℝ)}
      {l : Hy (P → MSym n I I)} {G : Hy (FOp n (P × I) (P × I))}
      {k : Hy (P → MSym n J J)} {H : Hy (FOp n (P × J) (P × J))}
      {a : Hy (P → MSym n I J)} {A : Hy (FOp n (P × I) (P × J))}
      (h : MultiGen b p l G full) (hh : MultiGen b p k H full)
      {m : ℝ} (ha : Quant b m (198/100) (sdiag a) A full)
      (ja : ∀ i, HighJet b (199/200) (1/200) m 2 (a i)) :
    Quant b (m+1/100) (99/100)
      (sdiag fun i => hamInter (p i) (l i) (k i) (a i))
      (interFlux G H A) full

namespace MultiGen
export MultiGenAPI (principal mono neg dual shift inter inter_loss)
end MultiGen

class EgAPI : Prop where
  base : EgBaseAPI
  single : SingleGenAPI
  multi : MultiGenAPI

attribute [instance] EgAPI.base EgAPI.single EgAPI.multi

section

variable {n : ℕ} {I J : Type}

lemma energyFlux_eq_interFlux (G A : Op I I) :
    energyFlux G A = interFlux G (-adj G) A := by
  simp [energyFlux, interFlux]

lemma hamFlux_eq_hamInter [Fintype I] (p : PS n → ℝ) (l a : MSym n I I) :
    hamFlux p l a = hamInter p l (fun z => -(l z)ᴴ) a := by
  funext z
  simp [hamFlux, hamInter]

end

/-! ## More methods -/

namespace SingleGen

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {b : Budget} {full : Bool} {p : Hy (PS n → ℝ)}
variable {l : Hy (MSym n I I)} {G : Hy (FOp n I I)}

lemma lite (h : SingleGen b p l G full) : SingleGen b p l G :=
  ⟨h.jp, h.jl, h.quant.lite⟩

lemma asFull (h : SingleGen b p l G true) (full : Bool) : SingleGen b p l G full :=
  ⟨h.jp, h.jl, h.quant.asFull full⟩

section

variable [QuantBaseAPI] {H : Hy (FOp n I I)}

lemma ord (h : SingleGen b p l G full) : OrdOp b 1 G :=
  h.quant.ord

lemma perturb (h : SingleGen b p l G full) {m : ℝ} (hh : OrdOp b m (H - G))
    (hm : m ≤ 1 - 198/100 := by rarith) :
    SingleGen b p l H :=
  ⟨h.jp, h.jl, h.quant.perturb hh hm⟩

lemma congr (h : SingleGen b p l G full) (e : Ev (G = H)) : SingleGen b p l H full :=
  ⟨h.jp, h.jl, h.quant.congrOp e⟩

end

variable [SingleGenAPI]

lemma skew [EgBaseAPI] (h : SingleGen b p l G full) : SkewGen b G :=
  skewGen_of_osc h.principal h.jp

lemma adj (h : SingleGen b p l G full) :
    SingleGen b (-p) (fun z => (l z)ᴴ) (adj G) full := by
  simpa only [neg_neg] using h.dual.neg

variable {a : Hy (MSym n I I)} {A : Hy (FOp n I I)}
variable {m : ℝ}

lemma flux (h : SingleGen b p l G full)
    (ha : Quant b m (198/100) a A full)
    (ja : HighJet b 1 0 m 2 a) :
    Quant b m (98/100) (hamFlux p l a)
      (energyFlux G A) full := by
  simp only [energyFlux_eq_interFlux, hamFlux_eq_hamInter]
  exact h.inter h.dual ha ja

lemma flux_loss (h : SingleGen b p l G full)
    (ha : Quant b m (198/100) a A full)
    (ja : HighJet b (199/200) (1/200) m 2 a) :
    Quant b (m+1/100) (99/100)
      (hamFlux p l a)
      (energyFlux G A) full := by
  simp only [energyFlux_eq_interFlux, hamFlux_eq_hamInter]
  exact h.inter_loss h.dual ha ja

end SingleGen

namespace MultiGen

variable {n : ℕ} {I P : Type} [Fintype I] [Fintype P] [DecidableEq I]
variable {b : Budget} {full : Bool} {p : Hy (P → PS n → ℝ)}
variable {l : Hy (P → MSym n I I)} {G : Hy (FOp n (P × I) (P × I))}

lemma lite (h : MultiGen b p l G full) : MultiGen b p l G :=
  ⟨h.jp, h.jl, h.quant.lite⟩

lemma asFull (h : MultiGen b p l G true) (full : Bool) : MultiGen b p l G full :=
  ⟨h.jp, h.jl, h.quant.asFull full⟩

section

variable [QuantBaseAPI] {H : Hy (FOp n (P × I) (P × I))}

lemma ord (h : MultiGen b p l G full) : OrdOp b 1 G :=
  h.quant.ord

lemma perturb (h : MultiGen b p l G full) {m : ℝ} (hh : OrdOp b m (H - G))
    (hm : m ≤ 1 - 198/100 := by rarith) :
    MultiGen b p l H :=
  ⟨h.jp, h.jl, h.quant.perturb hh hm⟩

lemma congr (h : MultiGen b p l G full) (e : Ev (G = H)) : MultiGen b p l H full :=
  ⟨h.jp, h.jl, h.quant.congrOp e⟩

end

variable [MultiGenAPI]

lemma skew [EgBaseAPI] (h : MultiGen b p l G full) : SkewGen b G :=
  skewGen_of_multi h.principal h.jp

lemma adj (h : MultiGen b p l G full) :
    MultiGen b (-p) (fun i z => (l i z)ᴴ) (adj G) full := by
  simpa only [neg_neg] using h.dual.neg

variable {a : Hy (P → MSym n I I)} {A : Hy (FOp n (P × I) (P × I))}
variable {m : ℝ}

lemma flux (h : MultiGen b p l G full)
    (ha : Quant b m (198/100) (sdiag a) A full)
    (ja : ∀ i, HighJet b 1 0 m 2 (a i)) :
    Quant b m (98/100) (sdiag fun i => hamFlux (p i) (l i) (a i))
      (energyFlux G A) full := by
  simp only [energyFlux_eq_interFlux, hamFlux_eq_hamInter]
  exact h.inter h.dual ha ja

lemma flux_loss (h : MultiGen b p l G full)
    (ha : Quant b m (198/100) (sdiag a) A full)
    (ja : ∀ i, HighJet b (199/200) (1/200) m 2 (a i)) :
    Quant b (m+1/100) (99/100)
      (sdiag fun i => hamFlux (p i) (l i) (a i))
      (energyFlux G A) full := by
  simp only [energyFlux_eq_interFlux, hamFlux_eq_hamInter]
  exact h.inter_loss h.dual ha ja

end MultiGen

/-! ## Splitting and combining branches -/

namespace MultiGen

variable {n : ℕ} {I P : Type} [Fintype I] [Fintype P] [DecidableEq I]
variable {b : Budget} {full : Bool} {p : Hy (P → PS n → ℝ)}
variable {l : Hy (P → MSym n I I)} {G : Hy (FOp n (P × I) (P × I))}
variable [QuantMoreAPI]

lemma single (h : MultiGen b p l G full) (i : P) :
    SingleGen b (p i) (l i) (bentry G i i) full :=
  ⟨h.jp i, h.jl i, by simpa only [sentry_sdiag] using h.quant.bentry i i⟩

lemma off (h : MultiGen b p l G full) {i j : P} (hne : i ≠ j) :
    Quant b 1 (198/100) 0 (bentry G i j) full := by
  simpa only [sentry_sdiag_ne _ hne] using h.quant.bentry i j

lemma ofBlocks (diag : ∀ i, SingleGen b (p i) (l i) (bentry G i i) full)
    (other : ∀ i j, i ≠ j → Quant b 1 (198/100) 0 (bentry G i j) full) :
    MultiGen b p l G full := by
  refine ⟨fun i => (diag i).jp, fun i => (diag i).jl, Quant.ofBlocks fun i j => ?_⟩
  by_cases he : i = j
  · subst j
    simpa only [sentry_sdiag] using (diag i).quant
  · simpa only [sentry_sdiag_ne _ he] using other i j he

variable [QuantBaseAPI]

lemma off_ord (h : MultiGen b p l G full) {i j : P} (hne : i ≠ j) :
    OrdOp b (-98/100) (bentry G i j) := by
  rw [show (-98:ℝ)/100 = 1 - 198/100 by rarith]
  exact (h.off hne).ordZero

lemma off_ps (h : MultiGen b p l G true) {i j : P} (hne : i ≠ j) :
    Ps b (-98/100) (bentry G i j) :=
  (h.off hne).psZero.order

lemma diag {H : Hy (P → FOp n I I)}
    (h : ∀ i, SingleGen b (p i) (l i) (H i) full) :
    MultiGen b p l (bdiag H) full :=
  ⟨fun i => (h i).jp, fun i => (h i).jl, Quant.bdiag fun i => (h i).quant⟩

lemma strip (h : MultiGen b p l G full) :
    MultiGen b p l (bdiag fun i => bentry G i i) full :=
  diag h.single

end MultiGen

/-! ## Shortcuts for block-diagonal observable symbols -/

section

variable {n : ℕ} {P I J K : Type}

lemma mdiag_zero : mdiag (fun _ : P => (0 : Matrix J I ℂ)) = 0 := by
  classical
  unfold mdiag
  simp only [ite_self]
  rfl

lemma mdiag_neg (a : P → Matrix J I ℂ) : mdiag (-a) = -mdiag a := by
  simpa only [neg_one_smul] using mdiag_smul (-1) a

lemma sdiag_apply (a : P → MSym n I J) (z) :
    sdiag a z = mdiag (fun i => a i z) := rfl

lemma sdiag_zero : sdiag (fun _ : P => (0 : MSym n I J)) = 0 :=
  funext fun _ => mdiag_zero

lemma sdiag_neg (a : P → MSym n I J) :
    -sdiag a = sdiag (fun i => -a i) :=
  funext fun _ => (mdiag_neg _).symm

lemma sdiag_add (a c : P → MSym n I J) :
    sdiag a + sdiag c = sdiag (fun i => a i + c i) :=
  funext fun _ => (mdiag_add _ _).symm

lemma sdiag_sub (a c : P → MSym n I J) :
    sdiag a - sdiag c = sdiag (fun i => a i - c i) := by
  simp only [sub_eq_add_neg, sdiag_neg, sdiag_add]

lemma sdiag_star (a : P → MSym n I J) (z) :
    (sdiag a z)ᴴ = sdiag (fun i z => (a i z)ᴴ) z :=
  mdiag_star (fun i => a i z)

lemma sdiag_mul [Fintype P] [Fintype J] (a : P → MSym n J K) (c : P → MSym n I J) (z) :
    sdiag a z * sdiag c z = sdiag (fun i z => a i z * c i z) z :=
  mdiag_mul (fun i => a i z) (fun i => c i z)

lemma sdiag_smul (c : ℂ) (a : P → MSym n I J) :
    c • sdiag a = sdiag (fun i => c • a i) :=
  funext fun _ => (mdiag_smul _ _).symm

variable [Fintype I] [Fintype J] [Fintype K] [Fintype P]
variable {b : Budget} {full : Bool} {m g : ℝ}

namespace Quant

variable {a c : Hy (P → MSym n I J)} {A C : Hy (FOp n (P × I) (P × J))}

section

variable [QuantBaseAPI]

lemma add_diag (ha : Quant b m g (sdiag a) A full) (hc : Quant b m g (sdiag c) C full) :
    Quant b m g (sdiag fun i => a i + c i) (A + C) full := by
  simpa only [sdiag_add] using ha.add hc

lemma sub_diag (ha : Quant b m g (sdiag a) A full) (hc : Quant b m g (sdiag c) C full) :
    Quant b m g (sdiag fun i => a i - c i) (A - C) full := by
  simpa only [sdiag_sub] using ha.sub hc

lemma neg_diag (ha : Quant b m g (sdiag a) A full) :
    Quant b m g (sdiag fun i => -a i) (-A) full := by
  simpa only [sdiag_neg] using ha.neg

lemma smul_diag (ha : Quant b m g (sdiag a) A full) {s : Hy ℂ} (hs : ‖s‖ ≲[b] 1) :
    Quant b m g (sdiag fun i => s • a i) (s • A) full := by
  simpa only [sdiag_smul] using ha.smul hs

end

section

variable [QuantInputAPI] [QuantBaseAPI] [QuantMoreAPI] [DecidableEq I]

lemma id_diag (hg : 0 ≤ g := by rarith) :
    Quant b 0 g (sdiag fun _ _ => 1) (LinearMap.id (M := FSeq n (P × I))) true :=
  Quant.bdiag (A := fun _ => LinearMap.id) (fun _ => Quant.id hg) hg

lemma weight_diag (m : ℝ) (hg : 0 ≤ g := by rarith) :
    Quant b m g (sdiag fun _ z => (brk z.2 ^ m) • 1)
      (weightOp (vsob (n := n) (I := P × I) m)) true :=
  Quant.bdiag (A := fun _ => weightOp (vsob m)) (fun _ => Quant.weight m hg) hg

lemma weightRad_diag (m : ℝ) :
    Quant b m 2 (sdiag fun _ z => freqRad m z • 1)
      (weightOp (vsob (n := n) (I := P × I) m)) true :=
  Quant.bdiag (A := fun _ => weightOp (vsob m)) (fun _ => Quant.weightRad m)

end

section

variable [QuantCompAPI]

lemma adj_diag (ha : Quant b m g (sdiag a) A full) :
    Quant b m g (sdiag fun i z => (a i z)ᴴ) (Micro.adj A) full := by
  simpa only [sdiag_star] using ha.adj

lemma comp_diag {l : ℝ}
    {d : Hy (P → MSym n J K)} {D : Hy (FOp n (P × J) (P × K))}
    (hd : Quant b l g (sdiag d) D full) (ha : Quant b m g (sdiag a) A full)
    (hg : g ≤ 99/100 := by rarith) :
    Quant b (l+m) g (sdiag fun i z => d i z * a i z) (D ∘ₗ A) full := by
  simpa only [sdiag_mul] using hd.comp ha hg

end

end Quant

end

/-! ## Blockwise Gårding tests -/

section

variable {P I J : Type} [Fintype P] [Fintype I]

lemma mdiag_mulVec (A : P → Matrix J I ℂ) (v : P × I → ℂ) (p : P) (j : J) :
    (mdiag A *ᵥ v) (p,j) = (A p *ᵥ (fun i => v (p,i))) j := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  change ∑ q, ∑ i, mbent (mdiag A) p q j i * v (q,i) = _
  rw [Finset.sum_eq_single p]
  · rw [mbent_mdiag]
  · intro q _ hn
    simp [mbent_mdiag_ne _ hn.symm]
  · simp

lemma mdiag_form (A : P → Matrix I I ℂ) (v : P × I → ℂ) :
    star v ⬝ᵥ (mdiag A *ᵥ v) =
      ∑ p, star (fun i => v (p,i)) ⬝ᵥ (A p *ᵥ (fun i => v (p,i))) := by
  simp only [dotProduct, Fintype.sum_prod_type, mdiag_mulVec]
  rfl

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [hr : GRel R b]
include hr

omit [Fintype P] in
private lemma max_up_sum {s : Finset P} {f : Hy (P → ℝ)} {y : Hy ℝ}
    (h : ∀ p, R (max 0 (f p)) y) :
    R (max 0 (∑ p ∈ s, f p)) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, max_self]
    exact GRel.zero
  | @insert p s hn ih =>
    simp only [Finset.sum_insert hn]
    refine GRel.pre (b.of_bound (.of_le (.of_forall (le_max_left _ _)) ?_)) (GRel.add (h p) ih)
    exact .of_forall (max_le
      (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

lemma mdiag_upper {A : Hy (P → Matrix I I ℂ)} {c : Hy ℝ}
    (h : ∀ p, ∀ v : Hy (I → ℂ),
      R (max 0 (star v ⬝ᵥ (A p *ᵥ v)).re) (c * ‖v‖^2))
    (v : Hy (P × I → ℂ)) :
    R (max 0 (star v ⬝ᵥ (mdiag A *ᵥ v)).re) (c * ‖v‖^2) := by
  simp only [mdiag_form, Complex.re_sum]
  refine max_up_sum fun p =>
    GRel.post (h p (fun i => v (p,i))) ((Budget.Bound.refl c).mul (b.of_bound ?_))
  refine .of_le (.of_forall (sq_nonneg _)) (.of_forall ?_)
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm v (p,i)) _

end

section

variable {P I : Type} [Fintype P] [Fintype I] {n : ℕ}
variable {b b₀ : Budget} {m g s : ℝ} {full : Bool}
variable {a : Hy (P → MSym n I I)} {A : Hy (FOp n (P × I) (P × I))}

lemma Quant.weak_upper_diag [QuantTestAPI]
    (ha : Quant b m g (sdiag a) A full) (hb : b₀ ≤ b)
    {x : Hy (FSeq n (P × I))} (hw : WeakSeq b s x) (hx : OBall b₀ (vsob s) x 1)
    (hf : Ev (Fits (vsob (m/2)) x))
    (upper : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → ∀ i, ∀ v : Hy (I → ℂ),
      max 0 (star v ⬝ᵥ (a i z *ᵥ v)).re ≺₀[b₀] brk z.2 ^ (2*s) * ‖v‖ ^ 2)
    (hg : m - g < 2*s := by rarith) (hm : m - 99/100 < 2*s := by rarith) :
    max 0 (pair x (A x)).re ≺[b₀] 1 :=
  ha.weak_upper hb hw hx hf (fun z hz => mdiag_upper (upper z hz)) hg hm

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
