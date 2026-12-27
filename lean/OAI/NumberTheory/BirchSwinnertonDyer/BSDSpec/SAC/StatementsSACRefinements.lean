module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACRiemannRoch

/-!
# Additional properties of divisor complexes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

variable (w : Weights)

def decayNorm (s : Seam) (k : ℕ) : ℝ :=
  sSup (insert 0 {r | ∃ l ≤ k, ∃ σ t,
    Real.exp (1/4 * |t|) *
      |iteratedDeriv l (fun u => Real.exp (u/2) * s.val (u,σ)) t| = r})

/-- Allowance for a seam. The two disjoint effective switches
each split into effective representatives of s and −s modulo
null seams. a, b are the two masses of their sum. -/
def Allowance (s : Seam) (a b : ℝ) : Prop :=
  ∃ p q : Bool → Seam,
    (∀ i, 0 ≤ p i ∧ 0 ≤ q i ∧ w.energy (p i - s) = 0 ∧ w.energy (q i + s) = 0) ∧
    let x := p false + q false
    let y := p true + q true
    (∀ z, x.val z * y.val z = 0) ∧
    w.μ (x+y) = a ∧ w.ν (x+y) = b

def HasThresholds : Prop :=
  (∀ s, w.energy s = 0 → Allowance w s 0 0) ∧
  ∀ F : Level, ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ s p, Presents F.K.val p s → ∃ a b, Allowance w s a b ∧ max a b ≤ C * decayNorm s k


def unary {n} (i : Fin n) (A : Pole) : Divisor n :=
  rect (fun j => if i = j then A else 0)

lemma unary_nonneg {n} (i : Fin n) {A : Pole} (h : 0 ≤ A) : 0 ≤ unary i A :=
  ⟨fun j => show 0 ≤ if i = j then A else 0 from by split; assumption; rfl, le_refl _⟩

open CategoryTheory Limits

variable {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
  [(Ind.yoneda (C := C)).PreservesZeroMorphisms]

/-- Lower sections by a unary drop on axis i. -/
def lowerSections (R : Cohomology C) {n} (D : Divisor n) (i : Fin n) (x : Test) :=
  imageSubobject (sectionsMap R (sub_le_self D (unary_nonneg i x.drop.nonneg)))

def Imposing (R : Cohomology C) : Prop :=
  ∀ {n} (B : Fin n → Pole) {s t : Edge n → Seam} (h : s ≤ t),
    (∀ e, w.energy (t e) = 0) →
    ∀ X : Subobject (sections R (B,t)),
      X ≤ imageSubobject (sectionsMap R (show (B,s) ≤ (B,t) from ⟨le_rfl,h⟩)) ↔
      ∀ e x y, margin (t e - s e) x y →
        X ≤ lowerSections R (B,t) e.val.1 x ⊔ lowerSections R (B,t) e.val.2 y

/-- Extra properties. Inertia gives the large positive/negative width
concentration on two axes as soon as they reach ± the two entries of
any allowance. For Čech recovery the CRT property gives the usual
quasi-isomorphism (to the two-term model taking differences). -/
structure Refinements (R : Cohomology C) : Prop where
  mono {n} {D E : Divisor n} (h : D ≤ E) : Mono (sectionsMap R h)
  impose : Imposing w R
  inertia {n} (D : Divisor n) (U : Finset (Fin n))
    (a : Fin n → Fin n → ℝ)
    (diagonal : ∀ i, a i i = 0)
    (ok : ∀ i ∈ U, ∀ j ∈ U, ∀ h : i < j, Allowance w (D.2 ⟨(i,j),h⟩) (a i j) (a j i))
    (k : ℤ) :
    ((∀ i ∈ U, width w D i ≤ -(∑ j ∈ U, a i j)) → k < U.card →
      IsZero (R.H D k)) ∧
    ((∀ i ∈ U, ∑ j ∈ U, a i j ≤ width w D i) → (n : ℤ) - U.card < k →
      IsZero (R.H D k))
  crt {n} (D : Divisor n) (i : Fin n) {A B : Pole} (a : 0 ≤ A) (b : 0 ≤ B)
    (apart : ∀ l, A.val l * B.val l = 0) :
    (doubleSlot R D (unary_nonneg i a) (unary_nonneg i b)).Acyclic

/-! ## One-axis slot values -/

attribute [local instance 2000] Preorder.smallCategory

variable [MonoidalCategory C] [Length C] (W : Pole ⥤ C)

def slot {B x} (a : Auxiliary w B x) :=
  cokernel (inc W (sub_le_self (B + a.e) x.nonneg))

open ENNReal (ofReal) in
def LocalValues : Prop :=
  ∀ (B : Pole) {I : Type} (x : I → Drop),
    (Pairwise fun i j => Disjoint (x i).cell.set (x j).cell.set) →
    ∀ a : ∀ i, Auxiliary w B (x i),
      let u := ∑' i, ofReal (w.width (x i).pole)
      let Y i := slot w W (a i)
      (HasProduct Y ↔ u < ⊤) ∧
      ∀ [HasProduct Y],
        ofReal (len (∏ᶜ Y)) = u ∧
        (u ≤ ofReal (w.width B) → Epi (Pi.lift (f := Y) fun i => evaluate w W (a i)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
