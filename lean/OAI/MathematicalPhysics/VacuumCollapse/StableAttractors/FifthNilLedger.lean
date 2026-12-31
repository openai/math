module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthNilSheet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilCosts

/-!
# The ledger

Small structures to keep track of prices and links for the variables
of the reduced equation.

* Auxiliary: families, operations on vectors, linearity.
* Sheets and prices: `RateLink.Fields` and `RateLink.Increment`;
  `Sheet.Funded` and `Sheet.Budget`.
* `Sheet.Vacuum`, `Sheet.Scaled`, `Sheet.Repositions`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Reckon.DualCache

open DualNumber

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

section

variable {σ ι : Type} {d : ℝ}

omit [Algebra ℚ R] in
def Diff.pi (D : Diff ι R) : Diff ι (σ → R) where
  D i x s := D i (x s)
  add i _ _ := funext fun _ => D.add i _ _
  mul i _ _ := funext fun _ => D.mul i _ _
  swap i j _ := funext fun _ => D.swap i j _

def Worth.pi (W : Worth R) : Worth (σ → R) where
  pay a x := ∀ s, W.pay a (x s)
  mono' h e s := (h s).mono e
  zero' _ := W.zero'
  add' h g s := (h s).add (g s)
  mul' h g s := (h s).mul (g s)
  rat' r _ := W.rat' r

variable {D : Diff ι R} {E : Diff ι S}
variable {P : RateLink d D E} {W : Worth R} {q : ℝ}

def RateLink.pi (P : RateLink d D E) :
    RateLink d (D.pi (σ := σ)) (E.pi (σ := σ)) where
  rel a x y := ∀ s, P.rel a (x s) (y s)
  zero' _ := P.zero'
  add' h g s := (h s).add (g s)
  mul' h g s := (h s).mul (g s)
  rat' r _ := P.rat' r
  diff' i h s := (h s).diff i

theorem Worth.Slope.pi (h : W.Slope d D) :
    W.pi.Slope d (D.pi (σ := σ)) :=
  fun _ _ t i s => h (t s) i

theorem Worth.Cut.pi (c : W.Cut q P) : W.pi.Cut q (P.pi (σ := σ)) where
  unique h g := funext fun s => c.unique (h s) (g s)
  domain := by
    refine ⟨fun h => ?_, fun ⟨_, h⟩ s => c.cost (h s)⟩
    choose y hy using fun s => c.domain.mp (h s)
    exact ⟨y, hy⟩
  kernel := forall_congr' fun _ => c.kernel

/-- Graph of a differential ring homomorphism. -/
def RateLink.graph (f : R →+* S) (h : ∀ i x, f (D i x) = E i (f x)) :
    RateLink 0 D E where
  rel _ x y := f x = y
  zero' := map_zero _
  add' h g := by rw [map_add, h, g]
  mul' h g := by rw [map_mul, h, g]
  rat' r := by
    have hh : f.comp (algebraMap ℚ R) = algebraMap ℚ S := Subsingleton.elim ..
    exact DFunLike.congr_fun hh r
  diff' i g := by rw [h, g]

def RateLink.Unique (P : RateLink d D E) : Prop :=
  ∀ ⦃a x y z⦄, P.rel a x y → P.rel a x z → y = z

theorem Worth.Cut.single (c : W.Cut q P) : P.Unique :=
  fun _ _ _ _ h g => c.unique h g

theorem RateLink.Unique.dual (u : P.Unique) (k : ℝ) : (P.dual k).Unique :=
  fun _ _ _ _ h g => TrivSqZeroExt.ext (u h.1 g.1) (u h.2 g.2)

theorem RateLink.Unique.nil (u : P.Unique) (k : σ → ℝ) : (P.nil k).Unique :=
  fun _ _ _ _ h g => Nil.ext (fun s => u (h s) (g s))

/-- Linearity over differential constants. -/
structure Diff.Linear {α β : Type} (D : Diff ι R)
    (f : (α → R) → (β → R)) : Prop where
  add (x y) : f (x+y) = f x + f y
  smul {c} : (∀ i, D i c = 0) → ∀ x, f (c • x) = c • f x

namespace Diff.Linear

omit [Algebra ℚ R]
variable {α β : Type} {f : (α → R) → (β → R)} (h : D.Linear f)
include h

def addHom : (α → R) →+ (β → R) := .mk' f h.add

theorem zero : f 0 = 0 := map_zero h.addHom
theorem neg (x) : f (-x) = -f x := map_neg h.addHom x
theorem sub (x y) : f (x - y) = f x - f y := map_sub h.addHom x y

theorem sum (s : Finset σ) (x : σ → α → R) :
    f (∑ i ∈ s, x i) = ∑ i ∈ s, f (x i) :=
  map_sum h.addHom x s

end Diff.Linear

end

open ER

variable {ι σ : Type} {d : ℝ} {D : Diff (Fin 4) R} {E : Diff (Fin 4) S}
variable {P : RateLink d D E} {W : Worth R} {q : ℝ}
variable {a b : ℝ} {x y : ι → R} {x' y' : ι → S}

namespace ER

omit [CommRing R] [Algebra ℚ R]

/-- Apply a map to a vector componentwise. -/
def vecMap (f : R → S) (x : ι → R) : ι → S := fun i => f (x i)

/-- Evaluate a vector of families. -/
def evalPi (x : ι → σ → R) (j : σ) : ι → R := fun i => x i j

def fstV (x : ι → R[ε]) : ι → R := fun i => (x i).fst
/-- Variation part (same as `getVar`). -/
def sndV (x : ι → R[ε]) : ι → R := fun i => (x i).snd
def coeffV (x : ι → Nil σ R) (s : Finset σ) : ι → R := fun i => (x i).coeff s

end ER

/-- Relation at all components of a vector (or symmetric tensor). -/
def RateLink.vec {ι : Type} (P : RateLink d D E) (a : ℝ) (x : ι → R) (y : ι → S) : Prop :=
  ∀ i, P.rel a (x i) (y i)

namespace RateLink.vec

theorem zero : P.vec a (0 : ι → R) 0 := fun _ => P.zero'

theorem add (h : P.vec a x x') (g : P.vec a y y') : P.vec a (x+y) (x'+y') :=
  fun i => (h i).add (g i)

theorem neg (h : P.vec a x x') : P.vec a (-x) (-x') := fun i => (h i).neg

theorem sub (h : P.vec a x x') (g : P.vec a y y') : P.vec a (x-y) (x'-y') :=
  fun i => (h i).sub (g i)

theorem smul {r : R} {s : S} (h : P.vec b x x') (hr : P.rel a r s) :
    P.vec (a+b) (r • x) (s • x') := fun i => hr.mul (h i)

end RateLink.vec

theorem RateLink.Unique.vec (u : P.Unique) (h : P.vec a x x') (g : P.vec a x y') :
    x' = y' := funext fun i => u (h i) (g i)

def Worth.vec (W : Worth R) (a : ℝ) (x : ι → R) : Prop :=
  ∀ i, W.pay a (x i)

namespace Worth.vec

theorem zero : W.vec a (0 : ι → R) := fun _ => W.zero'

theorem add (h : W.vec a x) (g : W.vec a y) : W.vec a (x+y) :=
  fun i => (h i).add (g i)

theorem neg (h : W.vec a x) : W.vec a (-x) := fun i => (h i).neg

theorem sub (h : W.vec a x) (g : W.vec a y) : W.vec a (x-y) :=
  fun i => (h i).sub (g i)

theorem smul {r : R} (h : W.vec b x) (hr : W.pay a r) : W.vec (a+b) (r • x) :=
  fun i => hr.mul (h i)

theorem mono (h : W.vec a x) (e : a ≤ b) : W.vec b x := fun i => (h i).mono e

/-- Self-link for feeding cost bounds to a `Fields` lemma. -/
theorem links (h : W.vec a x) (s : W.Slope d D) : s.link.vec a x x := h

end Worth.vec

namespace Worth.Cut

theorem repr (c : W.Cut q P) (h : W.vec a x) : ∃ y, P.vec a x y := by
  choose y hy using fun i => c.domain.mp (h i)
  exact ⟨y, hy⟩

theorem cost_vec (c : W.Cut q P) (h : P.vec a x x') : W.vec a x :=
  fun i => c.cost (h i)

theorem small_vec (c : W.Cut q P) (h : P.vec a x x') :
    W.vec (a+q) x ↔ x' = 0 := by
  rw [funext_iff]
  exact forall_congr' fun i => c.small (h i)

end Worth.Cut

/-! ## Sheet links -/

namespace RateLink

/-- Relation with weight d per derivative and base weight zero.
Includes inverse metric etc.; no unit assumption required just for transfer. -/
structure Fields (P : RateLink d D E) (x : Sheet R) (y : Sheet S) : Prop where
  metric : P.vec 0 x.g y.g
  aux : P.vec d x.a y.a
  lam : P.rel (2*d) x.lam y.lam
  f : P.vec (2*d) x.f y.f
  u : P.vec 0 x.u y.u
  r : P.rel 0 x.r y.r

/-- Sheet relation with overall shift a, e.g. on tangent sheets. -/
structure Increment (P : RateLink d D E) (a : ℝ) (x : Sheet R) (y : Sheet S) : Prop where
  metric : P.vec a x.g y.g
  aux : P.vec (a+d) x.a y.a
  lam : P.rel (a+2*d) x.lam y.lam
  f : P.vec (a+2*d) x.f y.f

theorem vec.wave {x : Ten R} {y : Ten S} (h : P.vec a x y) :
    P.Increment a (Sheet.wave x) (Sheet.wave y) :=
  ⟨h, vec.zero, P.zero', vec.zero⟩

theorem Fields.increment {x : Sheet R} {y : Sheet S} (h : P.Fields x y) :
    P.Increment 0 x y :=
  ⟨h.metric, by rw [zero_add]; exact h.aux,
    by rw [zero_add]; exact h.lam, by rw [zero_add]; exact h.f⟩

theorem Increment.complete {x : Sheet R} {y : Sheet S} (h : P.Increment 0 x y)
    (u : P.vec 0 x.u y.u) (r : P.rel 0 x.r y.r) : P.Fields x y := by
  refine ⟨h.metric, ?_, ?_, ?_, u, r⟩
  · simpa only [zero_add] using h.aux
  · simpa only [zero_add] using h.lam
  · simpa only [zero_add] using h.f

/-- Single-grade sheet relation as increment, at zero derivative grade. -/
theorem vec.increment {P : RateLink 0 D E} {x : Sheet R} {y : Sheet S}
    (h : P.vec a x y) : P.Increment a x y := by
  constructor
  · exact fun i => h _
  · rw [add_zero]; exact fun i => h _
  · rw [mul_zero, add_zero]; exact h _
  · rw [mul_zero, add_zero]; exact fun i => h _

end RateLink

/-! ## Sheet prices -/

namespace ER.Sheet

/-- State subject to prices, including both denominator inverses. -/
structure Funded (W : Worth R) (d : ℝ) (s : Sheet R) : Prop extends Good s where
  metric (i) : W.pay 0 (s.g i)
  aux (i) : W.pay d (s.a i)
  lam : W.pay (2*d) s.lam
  f (i) : W.pay (2*d) (s.f i)
  u (i) : W.pay 0 (s.u i)
  r : W.pay 0 s.r

/-- Increment budget. -/
structure Budget (W : Worth R) (d a : ℝ) (x : Sheet R) : Prop where
  metric : W.vec a x.g
  aux : W.vec (a+d) x.a
  lam : W.pay (a+2*d) x.lam
  f : W.vec (a+2*d) x.f

theorem Funded.links {x : Sheet R} (h : Funded W d x) (s : W.Slope d D) :
    s.link.Fields x x :=
  ⟨h.metric, h.aux, h.lam, h.f, h.u, h.r⟩

theorem Budget.links {x : Sheet R} (h : Budget W d a x) (s : W.Slope d D) :
    s.link.Increment a x x :=
  ⟨h.metric, h.aux, h.lam, h.f⟩

theorem Budget.mono {x : Sheet R} (h : Budget W d a x) (e : a ≤ b) :
    Budget W d b x :=
  ⟨h.metric.mono e, h.aux.mono (add_le_add e le_rfl), h.lam.mono (add_le_add e le_rfl),
    h.f.mono (add_le_add e le_rfl)⟩

theorem Funded.mono {x : Sheet R} (h : Funded W d x) (e : d ≤ a) : Funded W a x := by
  have ee : 2*d ≤ 2*a := by rw [two_mul, two_mul]; exact add_le_add e e
  exact ⟨h.toGood, h.metric, fun i => (h.aux i).mono e, h.lam.mono ee,
    fun i => (h.f i).mono ee, h.u, h.r⟩

/-! ## Sheet geometry -/

variable (D : Diff (Fin 4) R)

/-- Vacuum residual conditions, with no external stress. -/
structure Vacuum (s : Sheet R) : Prop where
  lam : s.lam = 0
  f : s.f = 0
  F : s.F D = 0
  C : s.C D = 0

/-- Scale for conversion to physical metric. -/
structure Scaled (s : Sheet R) (m n : R) : Prop where
  mul : m*n = 1
  grad (i) : D i m = 2 * s.z i * m

def fst (s : Sheet R[ε]) : Sheet R := fun i => (s i).fst
def snd (s : Sheet R[ε]) : Sheet R := fun i => (s i).snd

/-- Chart on a wave in the units of the sheet. -/
def act (s : Sheet R) (v : Four R) (l : R) (h : Ten R) : Ten R :=
  Raw.J h (d4 D h) s.z v (d4 D v) + l • h

/-- Infinitesimal chart change and metric re-scaling. Returning to
physical units with scale factors (`Scaled`) agreeing to zeroth order,
this encodes a Lie derivative plus an infinitesimal constant scaling. -/
structure Repositions (a c : Sheet R[ε]) (v : Four R) (l : R) : Prop where
  same : c.fst = a.fst
  metric : c.snd.g = a.snd.g + a.fst.act D v l a.fst.g
  scale (i) : c.snd.z i = a.snd.z i - half * D i l

end ER.Sheet

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
