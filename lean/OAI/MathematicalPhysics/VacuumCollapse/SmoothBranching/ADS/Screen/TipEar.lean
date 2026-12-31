module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs

/-!
# Stationary profile algebra at the common end

API and estimates for Ear and Note. Division by a radius power after
canceling a leading term is valid with pricing; see `Ear.sentinel` and
`Ear.improve`. We often identify a leading term without any formal
calculation of coefficients, simply observing that subtracting a
proposed Note decreases growth.

-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

noncomputable section

open ZoomCalc AxK
open scoped Matrix

/-- A log-Tate coefficient with regular angular dependence. -/
structure Note.Coeff [Zoom] {E R : Type} [AddCommGroup E] [Module K E]
    [Prices E] [Arcs E] [Reps E R] (p : ℝ) (c : KS2 → K → E) : Prop where
  tate : ∀ n, Neck.Tate (c n)
  lifts : LiftsOn (Function.uncurry c) (Set.univ ×ˢ {z | Price 0 z})
  ang : ∀ z : K, Price 0 z → ∀ n, Hol (fun m => c m z) (kBall p n)
  bounded : ∃ q : ℝ, ∀ n z, Price 0 z → Price q (c n z)

namespace Tip

/-- Position after a spatial orthogonal transformation. -/
def action [Zoom] (Q : KMat 3 3) (x : KV 4) : KV 4 :=
  ktx (x 0) (Q *ᵥ ksp x)

scoped macro "∀note " A:ident ", " e:term : term =>
  `(∀ {$A R : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      [Reps $A R] [AddCommGroup R] [Module ℝ R] [RepsCart $A R], $e)
scoped macro "∀page " X:ident ", " e:term : term =>
  `(∀ {$X S : Type} [Reps $X S], $e)

class EarTheory : Prop where
  congr : ∀ [Zoom], ∀note E, ∀ {w p T k} {f g : KV 4 → E},
    Ear w p T k f → Tuned w p T → Set.EqOn f g (extAF w) → Ear w p T k g

  add : ∀ [Zoom], ∀note E, ∀ {w p T k} {f g : KV 4 → E},
    Ear w p T k f → Ear w p T k g → Ear w p T k (fun x => f x + g x)

  linear : ∀ [Zoom], ∀note E, ∀note F, ∀ {w p T k} {f : KV 4 → E},
    Ear w p T k f → ∀ L : E →ₗ[K] F, Ear w p T k (fun x => L (f x))

  smul : ∀ [Zoom], ∀note E, ∀ {w p T k l} {f : KV 4 → K} {g : KV 4 → E},
    Ear w p T k f → Ear w p T l g →
    Ear w p T (k+l) (fun x => f x • g x)

  zero : ∀ [Zoom], ∀note E, ∀ {w p T k}, Ear w p T k (fun _ => (0 : E))

  const : ∀ [Zoom], ∀note E, ∀ {w p T} (c : E), Ear w p T 0 (fun _ => c)

  mono : ∀ [Zoom], ∀note E, ∀ {w p T k w' p' T' k'} {f : KV 4 → E},
    Ear w p T k f → Tuned w p T → Tuned w' p' T' →
    w ≤ w' → p ≤ p' → Price 0 (T / T') → k ≤ k' → Ear w' p' T' k' f

  D : ∀ [Zoom], ∀note E, ∀ {w p T k} {f : KV 4 → E},
    Ear w p T k f → Tuned w p T → ∀ i, Ear w p T (k-1) (Cal.D i f)

  comp_action : ∀ [Zoom], ∀note E, ∀ {w p T k} {f : KV 4 → E} {Q : KMat 3 3},
    Ear w p T k f → Tuned w p T → Qᵀ * Q = 1 → Ear w p T k (fun x => f (action Q x))

  sentinel : ∀ [Zoom], ∀note E, ∀ {w p T k} {f : KV 4 → E} {q},
    Ear w p T k f → Tuned w p T →
    (∀ q' < q, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ extAF w, Price (-δ) (srad x / T) →
      Price q' (srad x ^ (-k) • f x)) →
    BoundAF w 0 (-(k:ℝ)) q f

  /-- Acyclic price improvement: any stronger power bound grants all
  implied integer degree drops. -/
  improve : ∀ [Zoom], ∀note E, ∀ {w p T k} {f : KV 4 → E} {l : ℤ} {b q : ℝ},
    Ear w p T k f → Tuned w p T → BoundAF w 0 (-b) q f →
    b < (l : ℝ) + 1 → Ear w p T l f

  leading_coeff : ∀ [Zoom], ∀note E, ∀ {w p T k} {f : KV 4 → E},
    Ear w p T k f → Tuned w p T → Note.Coeff p (Ear.leading T k f)

  price_leading : ∀ [Zoom], ∀note E, ∀ {w p T k} {f : KV 4 → E} {q : ℝ},
    Ear w p T k f → Tuned w p T → BoundAF w 0 (-(k:ℝ)) q f →
    ∀ n z, Price 0 z → Price q (Ear.leading T k f n z)

  note_top : ∀ [Zoom], ∀note E, ∀ {w p T k} {f : KV 4 → E},
    Ear w p T k f → Tuned w p T → Note p k (Ear.top T k f)

  price_top : ∀ [Zoom], ∀note E, ∀ {w p T k} {f : KV 4 → E} {q : ℝ},
    Ear w p T k f → Tuned w p T → BoundAF w 0 (-(k:ℝ)) q f →
    InTune k q (Ear.top T k f)

  remainder : ∀ [Zoom], ∀note E, ∀ {w p T k} {f : KV 4 → E},
    Ear w p T k f → Tuned w p T → Ear w p T (k-1) (f - Ear.top T k f)

  /-- Leading term recognition by better growth. -/
  top_unique : ∀ [Zoom], ∀note E, ∀ {w p T k} {f g : KV 4 → E} {b q : ℝ},
    Ear w p T k f → Tuned w p T → Note p k g → BoundAF w 0 (-b) q (f - g) →
    b < k → Set.EqOn (Ear.top T k f) g punctured

  lifts_top : ∀ [Zoom], ∀note E, ∀page X, ∀ {U : Set X} {w p T k} {f : X → KV 4 → E},
    Tuned w p T → (∀ u ∈ U, Ear w p T k (f u)) →
    LiftsOn (Function.uncurry f) (U ×ˢ extAF w) →
    LiftsOn (fun v => Ear.top T k (f v.1) v.2) (U ×ˢ punctured)

  arc_top : ∀ [Zoom], ∀note E, ∀ {w p T k} {f : K → KV 4 → E},
    Tuned w p T → (∀ t ∈ delta, Ear w p T k (f t)) →
    (∀ x ∈ extAF w, Arc (fun t => f t x)) →
    ∀ x ∈ punctured, Arc (fun t => Ear.top T k (f t) x)

  /-- Leading term recognition by order decrement. -/
  top_eq : ∀ [Zoom], ∀note E, ∀ {w p T k} {f g : KV 4 → E},
    Ear w p T k f → Tuned w p T → Note p k g → Ear w p T (k-1) (f - g) →
    Set.EqOn (Ear.top T k f) g punctured

  top_add : ∀ [Zoom], ∀note E, ∀ {w p T k} {f g : KV 4 → E},
    Ear w p T k f → Ear w p T k g → Tuned w p T →
    Set.EqOn (Ear.top T k (fun x => f x + g x)) (Ear.top T k f + Ear.top T k g) punctured

  top_linear : ∀ [Zoom], ∀note E, ∀note F, ∀ {w p T k} {f : KV 4 → E},
    Ear w p T k f → Tuned w p T → ∀ L : E →ₗ[K] F,
    Set.EqOn (Ear.top T k (fun x => L (f x))) (fun x => L (Ear.top T k f x)) punctured

  top_smul : ∀ [Zoom], ∀note E, ∀ {w p T k l} {f : KV 4 → K} {g : KV 4 → E},
    Ear w p T k f → Ear w p T l g → Tuned w p T →
    Set.EqOn (Ear.top T (k+l) (fun x => f x • g x))
      (fun x => Ear.top T k f x • Ear.top T l g x) punctured

  top_D : ∀ [Zoom], ∀note E, ∀ {w p T k} {f : KV 4 → E},
    Ear w p T k f → Tuned w p T → ∀ i,
    Set.EqOn (Ear.top T (k-1) (Cal.D i f)) (Cal.D i (Ear.top T k f)) punctured

  top_congr : ∀ [Zoom], ∀note E, ∀ {w p T k} {f g : KV 4 → E},
    Ear w p T k f → Tuned w p T → Set.EqOn f g (extAF w) →
    Set.EqOn (Ear.top T k f) (Ear.top T k g) punctured

  note_congr : ∀ [Zoom], ∀note E, ∀ {p k} {f g : KV 4 → E},
    Note p k f → 0 ≤ p → Set.EqOn f g punctured → Note p k g

  note_add : ∀ [Zoom], ∀note E, ∀ {p k} {f g : KV 4 → E},
    Note p k f → Note p k g → Note p k (fun x => f x + g x)

  note_linear : ∀ [Zoom], ∀note E, ∀note F, ∀ {p k} {f : KV 4 → E},
    Note p k f → ∀ L : E →ₗ[K] F, Note p k (fun x => L (f x))

  note_smul : ∀ [Zoom], ∀note E, ∀ {p k l} {f : KV 4 → K} {g : KV 4 → E},
    Note p k f → Note p l g → Note p (k+l) (fun x => f x • g x)

  note_zero : ∀ [Zoom], ∀note E, ∀ {p k}, Note p k (fun _ => (0 : E))

  note_const : ∀ [Zoom], ∀note E, ∀ {p} (c : E), Note p 0 (fun _ => c)

  note_coord : ∀ [Zoom], ∀ {p} (i : Fin 3), Note p 1 (fun x => x i.succ)

  note_rad : ∀ [Zoom], ∀ {p}, 0 ≤ p → ∀ k : ℤ, Note p k (fun x => srad x ^ k)

  note_mono : ∀ [Zoom], ∀note E, ∀ {p p' k} {f : KV 4 → E},
    Note p k f → p ≤ p' → Note p' k f

  note_D : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E},
    Note p k f → 0 ≤ p → ∀ i, Note p (k-1) (Cal.D i f)

  note_price_D : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E} {q : ℝ},
    Note p k f → 0 ≤ p → InTune k q f → ∀ i, InTune (k-1) (q-p) (Cal.D i f)

  note_comp_action : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E} {Q : KMat 3 3},
    Note p k f → 0 ≤ p → Qᵀ * Q = 1 → Note p k (fun x => f (action Q x))

  note_make : ∀ [Zoom], ∀note E, ∀ {p} {c : KS2 → K → E},
    Note.Coeff p c → 0 ≤ p → ∀ k : ℤ, Note p k (Note.make k c)

  leading_make : ∀ [Zoom], ∀note E, ∀ {p} {c : KS2 → K → E} {T : K},
    Note.Coeff p c → 0 ≤ p → 1 ≤ T → ∀ k n z, Price 0 z →
    Ear.leading T k (Note.make k c) n z = c n z

  note_sentinel : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E} {q : ℝ},
    Note p k f → ∀ s : ℝ,
    (∀ x ∈ punctured, ExactPrice s (srad x) → Price q (srad x ^ (-k) • f x)) →
    InTune k q f

  ear : ∀ [Zoom], ∀note E, ∀ {w p T k} {f : KV 4 → E},
    Note p k f → Tuned w p T → Ear w p T k f

  note_eq_top : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E} {T : K},
    Note p k f → 0 ≤ p → 1 ≤ T → Set.EqOn f (Ear.top T k f) punctured

  inTune_iff : ∀ [Zoom], ∀note E, ∀ {k} {f : KV 4 → E} {q : ℝ},
    InTune k q f ↔ ∀ x ∈ punctured, ∀ s : ℝ, ExactPrice (-s) (srad x) → Price (q - k*s) (f x)

  bound : ∀ [Zoom], ∀note E, ∀ {w k} {f : KV 4 → E} {q : ℝ},
    InTune k q f → 0 ≤ w → BoundAF w 0 (-(k:ℝ)) q f

  boundAF_iff : ∀ [Zoom], ∀note E, ∀ {w} {k : ℤ} {f : KV 4 → E} {q : ℝ},
    0 ≤ w → (BoundAF w 0 (-(k:ℝ)) q f ↔ ∀ x ∈ extAF w, Price q (srad x ^ (-k) • f x))

  integral : ∀ [Zoom], ∀note E, ∀page X, ∀ {w p T k} {μ : MeasureZ X} [μ.Finite]
      {f : X → KV 4 → E} {q : ℝ},
    Tuned w p T → (∀ u ∈ μ.set, Ear w p T k (f u)) →
    LiftsOn (Function.uncurry f) (μ.set ×ˢ extAF w) →
    (∀ u ∈ μ.set, BoundAF w 0 (-(k:ℝ)) q (f u)) →
    Ear w p T k (fun x => ∫ᶻ u, f u x ∂μ)

  note_integral : ∀ [Zoom], ∀note E, ∀page X, ∀ {p k} {μ : MeasureZ X} [μ.Finite]
      {f : X → KV 4 → E} {q : ℝ},
    0 ≤ p → (∀ u ∈ μ.set, Note p k (f u)) →
    LiftsOn (Function.uncurry f) (μ.set ×ˢ punctured) →
    (∀ u ∈ μ.set, InTune k q (f u)) →
    Note p k (fun x => ∫ᶻ u, f u x ∂μ)

  of_approx : ∀ [Zoom], ∀note E, ∀ {w p T k} {f : KV 4 → E},
    Tuned w p T → (∀ q, ∃ g, Ear w p T k g ∧ BoundAF w 0 (-(k:ℝ)) q (f-g)) →
    Ear w p T k f

  dif : ∀ [Zoom], ∀note E, ∀ {X : Type} [AddCommGroup X] [Module K X]
      {w p T k} {f : X → KV 4 → E} {u v : X} {q : ℝ},
    Tuned w p T → (∀ t ∈ delta, Ear w p T k (f (u + t • v))) →
    (∀ t ∈ delta, BoundAF w 0 (-(k:ℝ)) q (f (u + t • v))) →
    (∀ x ∈ extAF w, Arc (fun t => f (u + t • v) x)) →
    Ear w p T k (fun x => difZ (fun y => f y x) u v)

  note_of_approx : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E},
    0 ≤ p → (∀ q, ∃ g, Note p k g ∧ InTune k q (f-g)) → Note p k f

  note_dif : ∀ [Zoom], ∀note E, ∀ {X : Type} [AddCommGroup X] [Module K X]
      {p k} {f : X → KV 4 → E} {u v : X} {q : ℝ},
    0 ≤ p → (∀ t ∈ delta, Note p k (f (u + t • v))) →
    (∀ t ∈ delta, InTune k q (f (u + t • v))) →
    (∀ x ∈ punctured, Arc (fun t => f (u + t • v) x)) →
    Note p k (fun x => difZ (fun y => f y x) u v)

  eqOn_closed : ∀ [Zoom], ∀note E, ∀ {w} {f g : KV 4 → E},
    0 ≤ w → RegAF w f → RegAF w g → Set.EqOn f g {x | 3 ≤ srad x} → Set.EqOn f g (extAF w)

  top_integral : ∀ [Zoom], ∀note E, ∀page X, ∀ {w p T k} {μ : MeasureZ X} [μ.Finite]
      {f : X → KV 4 → E} {q : ℝ},
    Tuned w p T → (∀ u ∈ μ.set, Ear w p T k (f u)) →
    LiftsOn (Function.uncurry f) (μ.set ×ˢ extAF w) →
    (∀ u ∈ μ.set, BoundAF w 0 (-(k:ℝ)) q (f u)) →
    ∀ x ∈ punctured,
      Ear.top T k (fun y => ∫ᶻ u, f u y ∂μ) x = ∫ᶻ u, Ear.top T k (f u) x ∂μ

  holAt : ∀ [Zoom], ∀note E, ∀ {w p T k} {f : KV 4 → E},
    Ear w p T k f → 0 ≤ w → ∀ x ∈ extAF w, HolAt f x

  note_holAt : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E},
    Note p k f → ∀ x ∈ punctured, HolAt f x

end Tip

export Tip.EarTheory (inTune_iff boundAF_iff)
namespace InTune
export Tip.EarTheory (bound)
end InTune

namespace Ear
export Tip.EarTheory
  (congr add linear smul zero const mono D comp_action sentinel improve
   leading_coeff price_leading note_top price_top remainder top_unique top_eq
   top_add top_linear top_smul top_D top_congr lifts_top arc_top integral of_approx dif eqOn_closed
   top_integral holAt)
end Ear
namespace Note
export Tip.EarTheory (ear)
alias of_approx := Tip.EarTheory.note_of_approx
alias dif := Tip.EarTheory.note_dif
alias integral := Tip.EarTheory.note_integral
alias holAt := Tip.EarTheory.note_holAt
alias add := Tip.EarTheory.note_add
alias linear := Tip.EarTheory.note_linear
alias smul := Tip.EarTheory.note_smul
alias congr := Tip.EarTheory.note_congr
alias zero := Tip.EarTheory.note_zero
alias const := Tip.EarTheory.note_const
alias coord := Tip.EarTheory.note_coord
alias rad := Tip.EarTheory.note_rad
alias mono := Tip.EarTheory.note_mono
alias D := Tip.EarTheory.note_D
alias price_D := Tip.EarTheory.note_price_D
alias comp_action := Tip.EarTheory.note_comp_action
alias sentinel := Tip.EarTheory.note_sentinel
alias eq_top := Tip.EarTheory.note_eq_top
namespace Coeff
export Tip.EarTheory (note_make leading_make)
end Coeff
end Note

/-! ### Convenience lemmas -/

variable [Zoom] {E R : Type}

namespace InTune

variable [AddCommGroup E] [Module K E] [Prices E] {k : ℤ} {q : ℝ} {f g : KV 4 → E}

lemma congr (h : InTune k q f) (he : Set.EqOn f g punctured) : InTune k q g := by
  intro x hx
  rw [← he hx]
  exact h x hx

lemma mono (h : InTune k q f) {q' : ℝ} (he : q' ≤ q) : InTune k q' f :=
  fun x hx => (h x hx).mono he

variable [PriceGroup E]

lemma zero : InTune k q (fun _ => (0 : E)) := by
  intro x _
  rw [smul_zero]
  exact .zero

lemma add (h : InTune k q f) (g' : InTune k q g) : InTune k q (fun x => f x + g x) := by
  intro x hx
  rw [smul_add]
  exact (h x hx).add (g' x hx)

lemma neg (h : InTune k q f) : InTune k q (fun x => -f x) := by
  intro x hx
  rw [smul_neg]
  exact (h x hx).neg

lemma sub (h : InTune k q f) (g' : InTune k q g) : InTune k q (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact h.add g'.neg

omit [PriceGroup E] in
lemma smul [PriceSMul K E] {l : ℤ} {p : ℝ} {a : KV 4 → K} (h : InTune l p a)
    (g' : InTune k q g) : InTune (l+k) (p+q) (fun x => a x • g x) := by
  intro x hx
  rw [neg_add, zpow_add₀ (show 0 < srad x from hx).ne', mul_smul,
    smul_comm _ (a x), ← smul_assoc]
  exact (h x hx).smul (g' x hx)

end InTune

variable [Tip.EarTheory] [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
  [Cart E] [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
variable {w p : ℝ} {T : K} {k l : ℤ} {ι κ : Type} {f g : KV 4 → E}

namespace Ear

lemma neg (h : Ear w p T k f) : Ear w p T k (fun x => -f x) :=
  h.linear (-LinearMap.id)

lemma sub (h : Ear w p T k f) (h' : Ear w p T k g) : Ear w p T k (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact h.add h'.neg

lemma const_smul (c : K) (h : Ear w p T k f) : Ear w p T k (fun x => c • f x) :=
  h.linear (c • LinearMap.id)

lemma mul {a b : KV 4 → K} (ha : Ear w p T k a) (hb : Ear w p T l b) :
    Ear w p T (k+l) (fun x => a x * b x) := ha.smul hb

lemma sum {s : Finset ι} {a : ι → KV 4 → E} (h : ∀ i ∈ s, Ear w p T k (a i)) :
    Ear w p T k (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [Fintype ι] [Fintype κ]

lemma apply {f : KV 4 → ι → E} (h : Ear w p T k f) (i : ι) : Ear w p T k (fun x => f x i) :=
  h.linear (LinearMap.proj i)

lemma pi {f : KV 4 → ι → E} (h : ∀ i, Ear w p T k (fun x => f x i)) : Ear w p T k f := by
  classical
  let L := LinearMap.single K (fun _ : ι => E)
  have e : f = fun x => ∑ i, L i (f x i) := by
    funext x i
    simp [L, Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact sum fun i _ => (h i).linear (L i)

lemma entry {f : KV 4 → Matrix ι κ E} (h : Ear w p T k f) (i : ι) (j : κ) :
    Ear w p T k (fun x => f x i j) := h.linear (Matrix.entryLinearMap _ _ i j)

lemma matrix {f : KV 4 → Matrix ι κ E} (h : ∀ i j, Ear w p T k (fun x => f x i j)) :
    Ear w p T k f :=
  (pi fun i => pi (h i)).linear (Matrix.ofLinearEquiv K).toLinearMap

end Ear

namespace Note

lemma neg (h : Note p k f) : Note p k (fun x => -f x) :=
  h.linear (-LinearMap.id)

lemma sub (h : Note p k f) (h' : Note p k g) : Note p k (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact h.add h'.neg

lemma const_smul (c : K) (h : Note p k f) : Note p k (fun x => c • f x) :=
  h.linear (c • LinearMap.id)

lemma mul {a b : KV 4 → K} (ha : Note p k a) (hb : Note p l b) :
    Note p (k+l) (fun x => a x * b x) := ha.smul hb

lemma sum {s : Finset ι} {a : ι → KV 4 → E} (h : ∀ i ∈ s, Note p k (a i)) :
    Note p k (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [Fintype ι] [Fintype κ]

lemma apply {f : KV 4 → ι → E} (h : Note p k f) (i : ι) : Note p k (fun x => f x i) :=
  h.linear (LinearMap.proj i)

lemma pi {f : KV 4 → ι → E} (h : ∀ i, Note p k (fun x => f x i)) : Note p k f := by
  classical
  let L := LinearMap.single K (fun _ : ι => E)
  have e : f = fun x => ∑ i, L i (f x i) := by
    funext x i
    simp [L, Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact sum fun i _ => (h i).linear (L i)

lemma entry {f : KV 4 → Matrix ι κ E} (h : Note p k f) (i : ι) (j : κ) :
    Note p k (fun x => f x i j) := h.linear (Matrix.entryLinearMap _ _ i j)

lemma matrix {f : KV 4 → Matrix ι κ E} (h : ∀ i j, Note p k (fun x => f x i j)) :
    Note p k f :=
  (pi fun i => pi (h i)).linear (Matrix.ofLinearEquiv K).toLinearMap

end Note

lemma Ear.up (h : Ear w p T k f) (ht : Tuned w p T) (hk : k ≤ l) :
    Ear w p T l f :=
  h.mono ht ht le_rfl le_rfl (by
    rw [div_self (lt_of_lt_of_le zero_lt_one ht.one_le).ne']; exact Price.one) hk

lemma Note.lap (h : Note p k f) (hp : 0 ≤ p) : Note p (k-2) (Tip.lap f) := by
  unfold Tip.lap
  rw [show k-2 = k-1-1 by ring, Finset.sum_fn]
  exact .sum fun i _ => (h.D hp i.succ).D hp i.succ

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
