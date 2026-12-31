module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Fix

/-!
# Positive germs at the common end

The analogue of Ear on the **other** side of the common
end (so radius tending to zero, not infinity). Here we work
just in the germ: radius with strictly positive valuation.
We allow growth and decay powers.

The main result is `remedies`. For a source in the flat
stationary linearized Einstein equation on a germ, with
divergence and leading (corner) term controlled, we solve up
to an error at that same price, with zero correction to the
corner. This uses the indicial solver term by term. It is a
building block for solving the actual positive germs in both
the outer and the short center problems (ADS qpre), where
there is slight perturbation including time dependence.

-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip

set_option autoImplicit false

noncomputable section

open ZoomCalc AxK
open scoped Matrix

open Ext

section

variable [Zoom] {E R : Type}

def budSet : Set (KV 4) := {x | 0 < srad x ∧ High 0 (srad x)}

def BudPrice [SMul K E] [Prices E] (k : ℤ) (q : ℝ) (f : KV 4 → E) : Prop :=
  ∀ x ∈ budSet, Price q (srad x ^ (-k) • f x)

variable [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Reps E R]

def Bud.ray (k : ℤ) (f : KV 4 → E) (n : KS2) (r : K) : E :=
  r ^ (-k) • f (ktx 0 (r • n.1))

/-- Order at least k. Spatial annular regularity with cost p,
radial Laurent-log expansion in normalized coordinates. -/
structure Bud (p : ℝ) (k : ℤ) (f : KV 4 → E) : Prop where
  lifts : LiftsOn f budSet
  hol : ∀ x ∈ budSet, Hol f (discAF p x)
  sta : ∀ x ∈ budSet, StationaryAt f x
  bounded : ∃ q, BudPrice k q f
  neck : ∀ n, Neck.End (Bud.ray k f n)

/-- Leading term, defined for every strictly positive radius. -/
def Bud.root (k : ℤ) (f : KV 4 → E) : KV 4 → E :=
  Note.make k (fun n => Neck.coeff 0 (Bud.ray k f n) 0)

/-- Tensor germ. -/
structure BudTen (p : ℝ) (k : ℤ) (f : SS.Ten) : Prop extends Bud p k f where
  symm : ∀ x ∈ budSet, (f x).IsSymm
  even : ∀ x ∈ budSet, EvenAt f x

/-- Flat stationary solver strictly above the corner degree.
Input and output are the unweighted fields. -/
structure Remedies (p : ℝ) (S : SS.Ten → SS.Ten) : Prop where
  good {f} : BudTen p (-2) f → BudTen p 0 (S f)
  corner {f} : BudTen p (-2) f → Set.EqOn (Bud.root 0 (S f)) 0 punctured
  price {f q} : BudTen p (-2) f → BudPrice (-2) q f → BudPrice 0 q (S f)
  error {f e} : BudTen p (-2) f →
    BudPrice (-3) e (EE.Spot.divDen level f) →
    InTune (-2) e (Bud.root (-2) f) →
    BudPrice (-2) e (chop level (S f) - f)

  congr {f g} : BudTen p (-2) f → Set.EqOn f g budSet → S f = S g
  add {f g} : BudTen p (-2) f → BudTen p (-2) g → S (f + g) = S f + S g
  smul {f} : BudTen p (-2) f → ∀ c : K, S (c • f) = c • S f

  lifts : ∀page X, ∀ {U : Set X} {f : X → SS.Ten} {q},
    (∀ u ∈ U, BudTen p (-2) (f u)) → (∀ u ∈ U, BudPrice (-2) q (f u)) →
    LiftsOn (Function.uncurry f) (U ×ˢ budSet) →
    LiftsOn (fun v => S (f v.1) v.2) (U ×ˢ budSet)

  arc {f : K → SS.Ten} {q} :
    (∀ t ∈ delta, BudTen p (-2) (f t)) → (∀ t ∈ delta, BudPrice (-2) q (f t)) →
    (∀ x ∈ budSet, Arc (fun t => f t x)) →
    ∀ x ∈ budSet, Arc (fun t => S (f t) x)

def remedy : SS.Ten → SS.Ten :=
  Classical.epsilon (fun S => ∀ p, 0 ≤ p → Remedies p S)

end

class GermTheory : Prop where
  remedies : ∀ [Zoom] {p}, 0 ≤ p → Remedies p remedy

  -- Algebra
  congr : ∀ [Zoom], ∀note E, ∀ {p k} {f g : KV 4 → E},
    Bud p k f → 0 ≤ p → Set.EqOn f g budSet → Bud p k g

  zero : ∀ [Zoom], ∀note E, ∀ {p k}, Bud p k (fun _ => (0 : E))

  add : ∀ [Zoom], ∀note E, ∀ {p k} {f g : KV 4 → E},
    Bud p k f → Bud p k g → Bud p k (fun x => f x + g x)

  linear : ∀ [Zoom], ∀note E, ∀note F, ∀ {p k} {f : KV 4 → E},
    Bud p k f → ∀ L : E →ₗ[K] F, Bud p k (fun x => L (f x))

  smul : ∀ [Zoom], ∀note E, ∀ {p k l} {f : KV 4 → K} {g : KV 4 → E},
    Bud p k f → Bud p l g → Bud p (k+l) (fun x => f x • g x)

  mono : ∀ [Zoom], ∀note E, ∀ {p k p' k'} {f : KV 4 → E},
    Bud p k f → p ≤ p' → k' ≤ k → Bud p' k' f

  D : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E},
    Bud p k f → 0 ≤ p → ∀ i, Bud p (k-1) (Cal.D i f)

  price_D : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E} {q},
    Bud p k f → 0 ≤ p → BudPrice k q f → ∀ i, BudPrice (k-1) (q-p) (Cal.D i f)

  holAt : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E},
    Bud p k f → ∀ x ∈ budSet, HolAt f x

  hol_scale : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E},
    Bud p k f → ∀ x ∈ budSet, Hol (fun c : K => f (c • x)) (disc 0 1)

  scale : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E} {a : K},
    Bud p k f → 0 ≤ p → 0 < a → Price 0 a → Bud p k (fun x => f (a • x))

  comp_action : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E} {Q : KMat 3 3},
    Bud p k f → 0 ≤ p → Qᵀ * Q = 1 → Bud p k (fun x => f (action Q x))

  of_approx : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E},
    0 ≤ p → (∀ q, ∃ g, Bud p k g ∧ BudPrice k q (f-g)) → Bud p k f

  of_scale : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E} {q},
    0 ≤ p → BudPrice k q f →
    (∀ ε : ℝ, 0 < ε → Bud p k (fun x => f (mon ε • x))) → Bud p k f

  dif : ∀ [Zoom], ∀note E, ∀ {X : Type} [AddCommGroup X] [Module K X]
      {p k} {f : X → KV 4 → E} {u v : X} {q},
    0 ≤ p → (∀ t ∈ delta, Bud p k (f (u + t • v))) →
    (∀ t ∈ delta, BudPrice k q (f (u + t • v))) →
    (∀ x ∈ budSet, Arc (fun t => f (u + t • v) x)) →
    Bud p k (fun x => difZ (fun y => f y x) u v)

  integral : ∀ [Zoom], ∀note E, ∀page X, ∀ {p k} {μ : MeasureZ X} [μ.Finite]
      {f : X → KV 4 → E} {q},
    0 ≤ p → (∀ u ∈ μ.set, Bud p k (f u)) →
    LiftsOn (Function.uncurry f) (μ.set ×ˢ budSet) →
    (∀ u ∈ μ.set, BudPrice k q (f u)) →
    Bud p k (fun x => ∫ᶻ u, f u x ∂μ)

  -- Corner
  of_note : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E}, Note p k f → Bud p k f

  note_root : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E},
    Bud p k f → 0 ≤ p → Note p k (Bud.root k f)

  price_root : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E} {q},
    Bud p k f → 0 ≤ p → BudPrice k q f → InTune k q (Bud.root k f)

  remainder : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E},
    Bud p k f → 0 ≤ p → Bud p (k+1) (f - Bud.root k f)

  price_remainder : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E} {q},
    Bud p k f → 0 ≤ p → BudPrice k q f → BudPrice (k+1) q (f - Bud.root k f)

  root_eq : ∀ [Zoom], ∀note E, ∀ {p k} {f g : KV 4 → E},
    Bud p k f → 0 ≤ p → Note p k g → Bud p (k+1) (f-g) →
    Set.EqOn (Bud.root k f) g punctured

  root_unique : ∀ [Zoom], ∀note E, ∀ {p k} {f g : KV 4 → E} {q},
    Bud p k f → 0 ≤ p → Note p k g → BudPrice (k+1) q (f-g) →
    Set.EqOn (Bud.root k f) g punctured

  root_congr : ∀ [Zoom], ∀note E, ∀ {p k} {f g : KV 4 → E},
    Bud p k f → Set.EqOn f g budSet → Bud.root k f = Bud.root k g

  root_add : ∀ [Zoom], ∀note E, ∀ {p k} {f g : KV 4 → E},
    Bud p k f → Bud p k g → Bud.root k (fun x => f x + g x) = Bud.root k f + Bud.root k g

  root_linear : ∀ [Zoom], ∀note E, ∀note F, ∀ {p k} {f : KV 4 → E},
    Bud p k f → ∀ L : E →ₗ[K] F, Bud.root k (fun x => L (f x)) = fun x => L (Bud.root k f x)

  root_smul : ∀ [Zoom], ∀note E, ∀ {p k l} {f : KV 4 → K} {g : KV 4 → E},
    Bud p k f → Bud p l g →
    Set.EqOn (Bud.root (k+l) (fun x => f x • g x))
      (fun x => Bud.root k f x • Bud.root l g x) punctured

  root_D : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E},
    Bud p k f → 0 ≤ p → ∀ i,
    Set.EqOn (Bud.root (k-1) (Cal.D i f)) (Cal.D i (Bud.root k f)) punctured

  root_scale : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E} {a : K},
    Bud p k f → 0 < a → Price 0 a →
    Set.EqOn (Bud.root k (fun x => f (a • x))) (fun x => Bud.root k f (a • x)) punctured

  lifts_root : ∀ [Zoom], ∀note E, ∀page X, ∀ {U : Set X} {p k} {f : X → KV 4 → E},
    (∀ u ∈ U, Bud p k (f u)) →
    LiftsOn (Function.uncurry f) (U ×ˢ budSet) →
    LiftsOn (fun v => Bud.root k (f v.1) v.2) (U ×ˢ punctured)

  arc_root : ∀ [Zoom], ∀note E, ∀ {p k} {f : K → KV 4 → E},
    (∀ t ∈ delta, Bud p k (f t)) →
    (∀ x ∈ budSet, Arc (fun t => f t x)) →
    ∀ x ∈ punctured, Arc (fun t => Bud.root k (f t) x)

  -- Operators
  chord_root : ∀ [Zoom] {p k f}, BudTen p k f → 0 ≤ p → Chord p k (Bud.root k f)
  chopped : ∀ [Zoom] {p k h}, BudTen p k h → 0 ≤ p → BudTen p (k-2) (chop level h)
  root_chop : ∀ [Zoom] {p k h}, BudTen p k h → 0 ≤ p →
    Set.EqOn (Bud.root (k-2) (chop level h)) (chop level (Bud.root k h)) punctured
  div_bud : ∀ [Zoom] {p k} {f : SS.Ten}, Bud p k f → 0 ≤ p →
    Bud p (k-1) (EE.Spot.divDen level f)
  root_div : ∀ [Zoom] {p k} {f : SS.Ten}, Bud p k f → 0 ≤ p →
    Set.EqOn (Bud.root (k-1) (EE.Spot.divDen level f)) (EE.Spot.divDen level (Bud.root k f)) punctured

  -- Domains
  disc_subset : ∀ [Zoom] {p}, 0 ≤ p → ∀ x ∈ budSet, discAF p x ⊆ budSet
  parity_mem : ∀ [Zoom], ∀ {x}, x ∈ budSet → parity x ∈ budSet

export GermTheory (remedies)
namespace Bud
export GermTheory
  (congr zero add linear smul mono D price_D holAt hol_scale scale comp_action of_approx
   of_scale dif integral of_note note_root price_root remainder price_remainder root_eq
   root_unique root_congr root_add root_linear root_smul root_D root_scale lifts_root arc_root
   div_bud root_div)
end Bud
namespace BudTen
export GermTheory (chord_root chopped root_chop)
end BudTen
namespace budSet
export GermTheory (disc_subset parity_mem)
end budSet

variable [Zoom] {E R : Type}

lemma budSet_subset : budSet ⊆ punctured := fun _ h => h.1

/-! ### Convenience lemmas -/

namespace BudPrice

variable [AddCommGroup E] [Module K E] [Prices E] {k : ℤ} {q : ℝ} {f g : KV 4 → E}

lemma congr (h : BudPrice k q f) (he : Set.EqOn f g budSet) : BudPrice k q g := by
  intro x hx
  rw [← he hx]
  exact h x hx

lemma mono (h : BudPrice k q f) {q' : ℝ} (he : q' ≤ q) : BudPrice k q' f :=
  fun x hx => (h x hx).mono he

variable [PriceGroup E]

lemma zero : BudPrice k q (fun _ => (0 : E)) := by
  intro x _
  rw [smul_zero]
  exact .zero

lemma add (h : BudPrice k q f) (g' : BudPrice k q g) : BudPrice k q (fun x => f x + g x) := by
  intro x hx
  rw [smul_add]
  exact (h x hx).add (g' x hx)

lemma neg (h : BudPrice k q f) : BudPrice k q (fun x => -f x) := by
  intro x hx
  rw [smul_neg]
  exact (h x hx).neg

lemma sub (h : BudPrice k q f) (g' : BudPrice k q g) : BudPrice k q (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact h.add g'.neg

omit [PriceGroup E] in
lemma smul [PriceSMul K E] {l : ℤ} {p : ℝ} {a : KV 4 → K} (h : BudPrice l p a)
    (g' : BudPrice k q g) : BudPrice (l+k) (p+q) (fun x => a x • g x) := by
  intro x hx
  rw [neg_add, zpow_add₀ (show 0 < srad x from hx.1).ne', mul_smul,
    smul_comm _ (a x), ← smul_assoc]
  exact (h x hx).smul (g' x hx)

omit [PriceGroup E] in
lemma lower [PriceSMul K E] {l : ℤ} (h : BudPrice k q f) (hl : l ≤ k) : BudPrice l q f := by
  intro x hx
  rw [show -l = (k-l) + -k by ring, zpow_add₀ hx.1.ne', mul_smul]
  rw [← Int.toNat_of_nonneg (Int.sub_nonneg.mpr hl), zpow_natCast]
  simpa only [mul_zero, zero_add] using (hx.2.price.pow (k-l).toNat).smul (h x hx)

end BudPrice

variable [GermTheory] [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
  [Cart E] [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
variable {p : ℝ} {k l : ℤ} {ι κ : Type} {f g : KV 4 → E}

namespace Bud

lemma neg (h : Bud p k f) : Bud p k (fun x => -f x) :=
  h.linear (-LinearMap.id)

lemma sub (h : Bud p k f) (h' : Bud p k g) : Bud p k (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact h.add h'.neg

lemma const_smul (c : K) (h : Bud p k f) : Bud p k (fun x => c • f x) :=
  h.linear (c • LinearMap.id)

lemma mul {a b : KV 4 → K} (ha : Bud p k a) (hb : Bud p l b) :
    Bud p (k+l) (fun x => a x * b x) := ha.smul hb

lemma sum {s : Finset ι} {a : ι → KV 4 → E} (h : ∀ i ∈ s, Bud p k (a i)) :
    Bud p k (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [Fintype ι] [Fintype κ]

lemma apply {f : KV 4 → ι → E} (h : Bud p k f) (i : ι) : Bud p k (fun x => f x i) :=
  h.linear (LinearMap.proj i)

lemma pi {f : KV 4 → ι → E} (h : ∀ i, Bud p k (fun x => f x i)) : Bud p k f := by
  classical
  let L := LinearMap.single K (fun _ : ι => E)
  have e : f = fun x => ∑ i, L i (f x i) := by
    funext x i
    simp [L, Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact sum fun i _ => (h i).linear (L i)

lemma entry {f : KV 4 → Matrix ι κ E} (h : Bud p k f) (i : ι) (j : κ) :
    Bud p k (fun x => f x i j) := h.linear (Matrix.entryLinearMap _ _ i j)

lemma matrix {f : KV 4 → Matrix ι κ E} (h : ∀ i j, Bud p k (fun x => f x i j)) :
    Bud p k f :=
  (pi fun i => pi (h i)).linear (Matrix.ofLinearEquiv K).toLinearMap

end Bud

lemma Bud.lower (h : Bud p k f) (hl : l ≤ k) : Bud p l f :=
  h.mono le_rfl hl

lemma Bud.root_note (h : Note p k f) (hp : 0 ≤ p) :
    Set.EqOn (Bud.root k f) f punctured :=
  (Bud.of_note h).root_eq hp h (by rw [sub_self]; exact .zero)

lemma Bud.root_vanish [EarTheory] (h : Bud p (k+1) f) (hp : 0 ≤ p) :
    Set.EqOn (Bud.root k f) 0 punctured := by
  exact (h.lower (show k ≤ k+1 by omega)).root_eq hp Note.zero (by
    simpa only [show (fun _ : KV 4 => (0 : E)) = 0 from rfl, sub_zero] using h)

section
variable {a b : SS.Ten}

namespace BudTen

lemma zero : BudTen p k 0 :=
  ⟨.zero, fun _ _ => Matrix.isSymm_zero, fun _ _ => by simp [EvenAt]⟩

lemma congr (ha : BudTen p k a) (hp : 0 ≤ p) (he : Set.EqOn a b budSet) : BudTen p k b := by
  refine ⟨ha.toBud.congr hp he, fun x hx => he hx ▸ ha.symm x hx, fun x hx => ?_⟩
  unfold EvenAt
  rw [← he hx, ← he (budSet.parity_mem hx)]
  exact ha.even x hx

lemma add (ha : BudTen p k a) (hb : BudTen p k b) : BudTen p k (a+b) := by
  refine ⟨ha.toBud.add hb.toBud, fun x hx => (ha.symm x hx).add (hb.symm x hx), fun x hx => ?_⟩
  rw [EvenAt, Pi.add_apply, Pi.add_apply, ha.even x hx, hb.even x hx, mul_add, add_mul]

lemma smul (ha : BudTen p k a) (c : K) : BudTen p k (c • a) := by
  refine ⟨ha.toBud.const_smul c, fun x hx => (ha.symm x hx).smul c, fun x hx => ?_⟩
  rw [EvenAt, Pi.smul_apply, Pi.smul_apply, ha.even x hx, mul_smul_comm, smul_mul_assoc]

lemma neg (ha : BudTen p k a) : BudTen p k (-a) := by simpa using ha.smul (-1)

lemma sub (ha : BudTen p k a) (hb : BudTen p k b) : BudTen p k (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

lemma of_chord (ha : Chord p k a) : BudTen p k a :=
  ⟨Bud.of_note ha.toNote, fun x hx => ha.symm x hx.1, fun x hx => ha.even x hx.1⟩

end BudTen

namespace Remedies

variable {S : SS.Ten → SS.Ten}

lemma zero (h : Remedies p S) : S 0 = 0 := by simpa using h.smul .zero 0

omit [GermTheory] in
lemma neg (h : Remedies p S) (ha : BudTen p (-2) a) : S (-a) = -S a := by
  simpa using h.smul ha (-1)

lemma sub (h : Remedies p S) (ha : BudTen p (-2) a) (hb : BudTen p (-2) b) :
    S (a-b) = S a - S b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, h.add ha hb.neg, h.neg hb]

end Remedies
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip
