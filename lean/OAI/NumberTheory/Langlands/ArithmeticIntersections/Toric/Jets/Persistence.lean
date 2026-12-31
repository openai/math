module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.ExactGeometry
public import OAI.NumberTheory.Langlands.GField.Restrict

/-!
# Persistence in coarser sectors

Supplements `ExactGeometry`. `sp` preserves all the stated interpolation
joins and intersections whenever separation is witnessed throughout the
sector. No containment hypothesis on the sites. Likewise triangle cuts
and contact inclusions. Finite lists of sites are defined together over
some number field.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets

variable {F : LField}

/-- Throughout the sector, pairwise distinct reductions. -/
def Separated (v : FinPlace F) (s : Finset Site) : Prop :=
  ∃ (K : LField) (e : F ≤ K), (∀ P ∈ s, P.Over K) ∧
    ∀ w : FinPlace K, w.restrict (LField.incl e) = v →
      (s : Set Site).Pairwise (fun P Q => Site.dist w P Q = 1)

/-- Throughout the sector, fixed (finite positive) contact
`l * logPrime v.p`. -/
def CloseBy (v : FinPlace F) (P Q : Site) (l : ℝ) : Prop :=
  1 ≤ l ∧ ∃ (K : LField) (e : F ≤ K), P.Over K ∧ Q.Over K ∧
    ∀ w : FinPlace K, w.restrict (LField.incl e) = v →
      Site.contact w P Q = l * logPrime v.p

variable {B : Base} [B.Valid] {L : ℝ} (J : Jets B L)

structure Persistent (v : FinPlace F) (x y : ℝ) (a : Shape) (I : Box L) (w : ℝ) :
    Prop where
  interpolation (i) (s : Finset Site) (d : Site → ℝ) (A) :
    J.Part A → Separated v s →
    (∑ P ∈ s, a.frac i (d P)) ≤ 1 →
    J.sp v x y (A ⊔ s.sup (fun P => J.pkt a I w i P (d P))) =
      J.sp v x y A ⊔ s.sup (fun P => J.sp v x y (J.pkt a I w i P (d P)))
  intersections (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ) (A) :
    J.Part A →
    J.sp v x y (A ⊔ J.rect a I w s P d) =
      s.inf fun i => J.sp v x y A ⊔ J.sp v x y (J.pkt a I w i (P i) (d i))
  restrict (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ) (A) :
    J.Part A →
    J.sp v x y (A ⊓ J.rect a I w s P d) =
      J.sp v x y A ⊓ J.sp v x y (J.rect a I w s P d)
  quotient (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ) (A) :
    J.Part A →
    J.sp v x y (A ⊔ J.rect a I w s P d) =
      J.sp v x y A ⊔ J.sp v x y (J.rect a I w s P d)
  triangles (i P t) {k} :
    0 < k →
    J.sp v x y (J.triangle a I w i P k t) =
      ⨆ h ∈ Set.Ioc 0 I.age, ⨆ d, ⨆ (_ : h + k * d < t),
        J.sp v x y (J.age a I w h) ⊓ J.sp v x y (J.pkt a I w i P d)
  change1 (i t) {δ P Q l} :
    CloseBy v P Q l →
    y - x ≤ δ * I.band.lower * logPrime v.p →
    J.sp v x y (J.triangle a I w i P l t) ≤
      J.sp v x y (J.triangle a I w i Q l (t+δ))
  change2 (i t) {δ P Q l} :
    CloseBy v P Q l →
    y - x ≤ δ * I.band.lower * (l * logPrime v.p) →
    J.sp v x y (J.triangle a I w i P 1 t) ≤
      J.sp v x y (J.triangle a I w i Q 1 (t+δ))
  packet (i d d') {P Q l} :
    CloseBy v P Q l →
    y - x ≤ I.band.lower * ((d'-d) * (l * logPrime v.p) - I.age * logPrime v.p) →
    J.sp v x y (J.pkt a I w i P d) ≤ J.sp v x y (J.pkt a I w i Q d')

structure Persistence : Prop where
  sites (F : LField) (s : Finset Site) : ∃ K ≥ F, ∀ P ∈ s, P.Over K
  sectors {B : Base} [B.Valid] {L} (J : Jets B L) :
    J.Laws → ∀ {F : LField} (v : FinPlace F) {x y} (a I w),
      5 ≤ v.p.val → x ≤ y → J.Persistent v x y a I w

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets
