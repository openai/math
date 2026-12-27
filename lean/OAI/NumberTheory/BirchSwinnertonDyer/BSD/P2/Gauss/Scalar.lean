module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Format
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Real


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss

open scoped Classical

/-- Three rays sharing an origin. -/
def Tripod : Type := Option (Fin 3 × Set.Ioi (0 : ℝ))

namespace Tripod

instance : Zero Tripod := ⟨none⟩

def rad (t : Tripod) : ℝ :=
  match t with
  | none => 0
  | some (_,r) => r

def ray (i : Fin 3) (x : ℝ) : Tripod :=
  if h : 0 < x then some (i, ⟨x,h⟩) else 0

@[simp] theorem ray_zero (i : Fin 3) : ray i 0 = 0 := by simp [ray]

end Tripod

abbrev Point (d : Type) := ℝ × (d → Tripod)
abbrev Plane (d : Type) := ℝ × (d → ℝ)

structure Page (d : Type) where
  pos : d → Fin 3
  neg : d → Fin 3
  ne (i : d) : pos i ≠ neg i

variable {d : Type}

def e : Point d := (1,0)

def Page.place (p : Page d) (x : Plane d) : Point d :=
  (x.1, fun i =>
    if 0 ≤ x.2 i then Tripod.ray (p.pos i) (x.2 i)
    else Tripod.ray (p.neg i) (-x.2 i))

@[simp]
theorem Page.place_axis (p : Page d) (a : ℝ) :
    p.place (a,0) = (a,0) := by simp [place]; rfl

def pointNorm [Fintype d] (x : Point d) : ℝ :=
  Real.sqrt (x.1^2 + ∑ i, (x.2 i).rad^2)

/-- The normalized Gaussian mean-width diversity on an apartment.
`Plane d` carries its ordinary Euclidean coordinates here. -/
@[no_expose]
def width [Fintype d] (s : Finset (Plane d)) : ℝ :=
  open MeasureTheory ProbabilityTheory in
  if h : s.Nonempty then
    let μ := gaussianReal 0 1
    Real.sqrt (2 * Real.pi) *
      ∫ g : Plane d,
        (s.sup' h fun x => g.1*x.1 + ∑ i, g.2 i*x.2 i)
          ∂(μ.prod (Measure.pi fun _ => μ))
  else 0

/-- A scalar value assignment. -/
abbrev SVal (d : Type) : Type 1 :=
  ⦃I : Type⦄ → Format (Point d) I → (I → ℚ) → ℝ

open Format

/-- Legs for input (at `e`) and output (at 0). -/
abbrev ends (n m : Type) [Finite n] [Finite m] :
    Format (Point d) (n × m) := (leg e n).prod (leg 0 m)

/-- Core algebraic laws. -/
structure Scalar (p : SVal d) : Prop where
  zero {I} (F : Format (Point d) I) : p F 0 = 0
  one_le {I} (F : Format (Point d) I) (a : I → ℚ) : a ≠ 0 → 1 ≤ p F a
  mul {I J} (F : Format (Point d) I) (G : Format (Point d) J) (a b) :
    p (F.prod G) (fun ij => a ij.1 * b ij.2) = p F a * p G b

  restrict {I J} [Fintype I] (F : Format (Point d) I) (G : Format (Point d) J)
      (a : I → ℚ) (K : J × I → ℚ) :
    (G.prod F).Sep K → p G (fun j => ∑ i, K (j,i) * a i) ≤ p F a
  diag (n : Type) [Fintype n] [DecidableEq n] :
    p (ends n n) (fun ij => if ij.1 = ij.2 then 1 else 0) = Fintype.card n

/-- Weighted log-sum-exp law (here written in multiplicative units).
For width `w=0` use maximum. -/
def combine (w : ℝ) {J : Type} [Fintype J] [Nonempty J] (v : J → ℝ) : ℝ :=
  if 0 < w then (∑ j, (v j)^w⁻¹) ^ w
  else Finset.univ.sup' Finset.univ_nonempty v

/-- Direct sum of arrays with one leg per point. -/
def blockSum {L J : Type} [Fintype J] {ι : J → L → Type}
    (A : (j : J) → (∀ l, ι j l) → ℚ)
    (v : ∀ l, (Σ j, ι j l)) : ℚ :=
  ∑ j : J,
    if h : ∀ l, (v l).1 = j then A j (fun l => h l ▸ (v l).2) else 0

def tagCost [Fintype d] (s : Finset (Point d)) : ℝ :=
  (2 : ℝ) ^ (max 1 (∑ x ∈ s, pointNorm x))

/-- Swap the endpoints by a base reflection-translation. -/
def mirror (x : Point d) : Point d := (1 - x.1, x.2)

@[simp] theorem mirror_zero : mirror (0 : Point d) = e := by simp [mirror,e]
@[simp] theorem mirror_e : mirror (e : Point d) = 0 := by simp [mirror,e]

structure Geometric [Fintype d] (p : SVal d) : Prop extends Scalar p where
  add (s : Finset (Point d)) {I} (F : Format (Point d) I) (h : F.On s) (u v : I → ℚ) :
    p F (u + v) ≤ tagCost s * max (p F u) (p F v)
  width_nonneg (s : Finset (Plane d)) : 0 ≤ width s
  width_pair (x y : Plane d) :
    width {x, y} = Real.sqrt ((x.1 - y.1)^2 + ∑ i, (x.2 i - y.2 i)^2)
  homogeneity (P : Page d) (t : ℝ) (ht : 0 < t)
      {I} (F : Format (Plane d) I) (u : I → ℚ) :
    p (F.map (fun x => P.place (t • x))) u = (p (F.map P.place) u) ^ t

  page_law (P : Page d) (s : Finset (Plane d)) (hs : s.Nonempty)
      {J : Type} [Fintype J] [Nonempty J] {ι : J → s → Type} [∀ j x, Finite (ι j x)]
      (A : (j : J) → (∀ x, ι j x) → ℚ) :
    p (pi (fun x : s => P.place x)) (blockSum A) =
      combine (width s) (fun j => p (pi (fun x : s => P.place x)) (A j))

namespace Scalar

variable {p : SVal d}
variable (hp : Scalar p)
include hp
variable {I J : Type} {F : Format (Point d) I} {G : Format (Point d) J}

theorem nonneg (F : Format (Point d) I) (a : I → ℚ) : 0 ≤ p F a := by
  by_cases h : a = 0
  · rw [h, hp.zero]
  · exact zero_le_one.trans (hp.one_le _ _ h)

theorem pos (F : Format (Point d) I) {a : I → ℚ} (ha : a ≠ 0) : 0 < p F a :=
  zero_lt_one.trans_le (hp.one_le _ _ ha)

/-- Reindexing by a pointwise map cannot increase value. -/
theorem comp_le (a : J → ℚ) (f : I → J) (hf : F.Morph G f) :
    p F (fun i => a (f i)) ≤ p G a := by
  have := G.finite
  let := Fintype.ofFinite J
  let K (ij : I × J) : ℚ := if f ij.1 = ij.2 then 1 else 0
  have h : (F.prod G).Sep K :=
    Sep.eq_test (G := G) _ _ (fun h => hf h.1) (fun h => h.2)
  have e := hp.restrict G F a K h
  simpa [K] using e

/-- Invariance under pointwise relabeling. -/
theorem reindex (a : J → ℚ) (f : I ≃ J)
    (hf : ∀ {x i i'}, F.agrees x i i' ↔ G.agrees x (f i) (f i')) :
    p F (fun i => a (f i)) = p G a := by
  apply le_antisymm
  · exact hp.comp_le a f (fun h => hf.mp h)
  · have h : G.Morph F f.symm := by
      intro x j j' e
      apply hf.mpr
      simpa using e
    simpa using hp.comp_le (fun i => a (f i)) f.symm h

theorem reindex_of_eq {a : I → ℚ} {b : J → ℚ} (f : I ≃ J)
    (hf : ∀ {x i i'}, F.agrees x i i' ↔ G.agrees x (f i) (f i'))
    (h : ∀ i, a i = b (f i)) : p F a = p G b := by
  rw [funext h]
  exact hp.reindex b f hf

/-- Multiplying by a local scalar array does not increase value. -/
theorem scale_le (a : I → ℚ) {q : I → ℚ} (h : F.Sep q) :
    p F (fun i => q i * a i) ≤ p F a := by
  have := F.finite
  let := Fintype.ofFinite I
  have K : (F.prod F).Sep
      (fun ii => q ii.1 * if ii.1 = ii.2 then 1 else 0) :=
    (h.comp (F := F.prod F) Prod.fst (fun e => e.1)).mul (Sep.eq_test (G := F)
      _ _ (fun e => e.1) (fun e => e.2))
  simpa using hp.restrict F F a _ K

theorem sep_le {q : I → ℚ} (h : F.Sep q) : p F q ≤ 1 := by
  have hq := hp.scale_le (fun _ => 1) h
  simp only [mul_one] at hq
  apply hq.trans
  let G : Format (Point d) _ := ends Unit Unit
  let b (i : Unit × Unit) : ℚ := if i.1 = i.2 then 1 else 0
  have hfg : F.Morph G (fun _ => ((),())) := fun _ => G.refl _ _
  calc p F (fun _ => 1)
      = p F (fun _ => b ((),())) := by simp [b]
    _ ≤ p G b := hp.comp_le _ _ hfg
    _ = 1 := (hp.diag Unit).trans (by simp)

theorem sep_eq {q : I → ℚ} (h : F.Sep q) (hq : q ≠ 0) : p F q = 1 :=
  le_antisymm (hp.sep_le h) (hp.one_le _ _ hq)

/-- Scalar one. -/
theorem one [Nonempty I] (F : Format (Point d) I) :
    p F (fun _ => 1) = 1 := hp.sep_eq .one one_ne_zero

end Scalar

/-- Scalar functional before endpoint reversal. -/
def reversed (p : SVal d) : SVal d :=
  fun _ F => p (F.map mirror)

theorem reversed_involutive (p : SVal d) : @reversed _ (reversed p) = p := by
  funext I F u
  unfold reversed
  have h (x : Point d) : mirror (mirror x) = x := by simp [mirror]
  have : (F.map mirror).map mirror = F := by
    ext x i j
    constructor
    · intro a
      exact a _ (h x) x rfl
    · rintro a _ rfl _ rfl
      rwa [h] at a
  rw [this]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss
