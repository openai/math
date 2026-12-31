module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Joint price/regularity estimates for aiming

We use a small toolkit for calculations with a domain, an arc test,
and functions over the zoom field. For example, to invert a matrix
with bounded analytic coefficients we also want liftability and
price control; in a composition we want validity for the same widths;
and sometimes we restrict to curves in a pencil rather than a fixed
width. We only use tests in the direction in which we establish the
estimates, with no completeness requirements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open Set
open scoped Matrix

variable [Zoom]

/-- An arc test on a domain. -/
structure Trials (X : Type) where
  set : Set X
  run : (K → X) → Prop
  stays {x} : run x → MapsTo x delta set

variable {X Y : Type}

/-- All arcs. -/
def Trials.all [Arcs X] (U : Set X) : Trials X where
  set := U
  run x := Arc x ∧ MapsTo x delta U
  stays h := h.2

/-- Side-by-side. -/
def Trials.pair (D : Trials X) (E : Trials Y) : Trials (X × Y) where
  set := D.set ×ˢ E.set
  run x := D.run (fun t => (x t).1) ∧ E.run (fun t => (x t).2)
  stays h _ ht := ⟨D.stays h.1 ht, E.stays h.2 ht⟩

variable {R S : Type} [Reps X R] [Reps Y S]

/-- Travel between test domains. -/
structure Trips (D : Trials X) (E : Trials Y) (f : X → Y) : Prop where
  travels : MapsTo f D.set E.set
  run {x} : D.run x → E.run (fun t => f (x t))
  lifts : LiftsOn f D.set

variable {D : Trials X} {E : Trials Y} {p q : ℝ}

/-- Regularity and price in one test. -/
structure Steady (D : Trials X) (p : ℝ) [Prices Y] [Arcs Y] (f : X → Y) : Prop where
  price {x} : x ∈ D.set → Price p (f x)
  arc {x} : D.run x → Arc (fun t => f (x t))
  lifts : LiftsOn f D.set

namespace Trips

variable {Z T : Type} [Reps Z T] {F : Trials Z} {f : X → Y}

theorem comp {g : Y → Z} (hg : Trips E F g) (hf : Trips D E f) :
    Trips D F (fun x => g (f x)) :=
  ⟨hg.travels.comp hf.travels, fun hx => hg.run (hf.run hx), hg.lifts.comp hf.lifts hf.travels⟩

theorem id : Trips D D (fun x => x) :=
  ⟨fun _ h => h, fun h => h, .id⟩

theorem pair {g : X → Z} (hf : Trips D E f) (hg : Trips D F g) :
    Trips D (E.pair F) (fun x => (f x, g x)) :=
  ⟨fun _ h => ⟨hf.travels h, hg.travels h⟩, fun h => ⟨hf.run h, hg.run h⟩,
   hf.lifts.pair hg.lifts⟩

theorem fst : Trips (D.pair E) D Prod.fst :=
  ⟨fun _ h => h.1, fun h => h.1, LiftsOn.id.fst⟩

theorem snd : Trips (D.pair E) E Prod.snd :=
  ⟨fun _ h => h.2, fun h => h.2, LiftsOn.id.snd⟩

end Trips

namespace Steady

variable [Prices Y] [Arcs Y] {f g : X → Y}

theorem mono (hf : Steady D p f) (h : q ≤ p) : Steady D q f :=
  ⟨fun hx => (hf.price hx).mono h, hf.arc, hf.lifts⟩

theorem congr (hf : Steady D p f) (e : EqOn f g D.set) : Steady D p g :=
  ⟨fun hx => e hx ▸ hf.price hx,
   fun hx => (hf.arc hx).congr fun _ ht => e (D.stays hx ht),
   hf.lifts.congr e⟩

theorem comp {Z T : Type} [Reps Z T] {F : Trials Z} {h : Z → X}
    (hf : Steady D p f) (hg : Trips F D h) :
    Steady F p (fun z => f (h z)) :=
  ⟨fun hx => hf.price (hg.travels hx), fun hx => hf.arc (hg.run hx),
   hf.lifts.comp hg.lifts hg.travels⟩

theorem hol [Arcs X] {U : Set X} (hf : Steady (.all U) p f) : Hol f U :=
  fun _ hg hd => hf.arc ⟨hg, hd⟩

theorem trips {U : Set Y} (hf : Steady D p f) (hm : MapsTo f D.set U) :
    Trips D (.all U) f :=
  ⟨hm, fun hx => ⟨hf.arc hx, fun _ ht => hm (D.stays hx ht)⟩, hf.lifts⟩

theorem const {y : Y} (hy : Price p y) : Steady D p (fun _ => y) :=
  ⟨fun _ => hy, fun _ => .const _, .const _⟩

theorem zero [AddCommGroup Y] [PriceGroup Y] : Steady D p (fun _ => (0 : Y)) :=
  const .zero

theorem one [One Y] [PriceOne Y] : Steady D 0 (fun _ => (1 : Y)) :=
  const .one

section additive

variable [AddCommGroup Y] [Module K Y] [Cart Y]

section
variable [AddCommGroup S] [RepsGroup Y S]

theorem add (hf : Steady D p f) (hg : Steady D p g) : Steady D p (fun x => f x + g x) :=
  ⟨fun hx => (hf.price hx).add (hg.price hx),
   fun hx => (hf.arc hx).add (hg.arc hx), hf.lifts.add hg.lifts⟩

theorem sub (hf : Steady D p f) (hg : Steady D p g) : Steady D p (fun x => f x - g x) :=
  ⟨fun hx => (hf.price hx).sub (hg.price hx),
   fun hx => (hf.arc hx).sub (hg.arc hx), hf.lifts.sub hg.lifts⟩

theorem neg (hf : Steady D p f) : Steady D p (fun x => -f x) :=
  ⟨fun hx => (hf.price hx).neg, fun hx => (hf.arc hx).neg, hf.lifts.neg⟩

theorem sum {ι : Type} {s : Finset ι} {F : X → ι → Y}
    (h : ∀ i ∈ s, Steady D p (fun x => F x i)) :
    Steady D p (fun x => ∑ i ∈ s, F x i) :=
  ⟨fun hx => Price.sum (fun i hi => (h i hi).price hx),
   fun hx => Arc.sum (fun i hi => (h i hi).arc hx),
   LiftsOn.sum (f := fun i x => F x i) (fun i hi => (h i hi).lifts)⟩

end

variable [SMul ℝ S] [RepsSMul K ℝ Y S] {a : X → K}

theorem smul (ha : Steady D p a) (hf : Steady D q f) :
    Steady D (p+q) (fun x => a x • f x) :=
  ⟨fun hx => (ha.price hx).smul (hf.price hx),
   fun hx => (ha.arc hx).smul (hf.arc hx), ha.lifts.smul hf.lifts⟩

theorem smul0 (ha : Steady D 0 a) (hf : Steady D q f) :
    Steady D q (fun x => a x • f x) :=
  (ha.smul hf).mono (zero_add _).ge

end additive

section ring

variable [Ring Y] [Algebra K Y] [Cart Y] [PriceMul Y] [Mul S] [RepsMul Y S]

theorem mul (hf : Steady D p f) (hg : Steady D q g) :
    Steady D (p+q) (fun x => f x * g x) :=
  ⟨fun hx => (hf.price hx).mul (hg.price hx),
   fun hx => (hf.arc hx).mul (hg.arc hx), hf.lifts.mul hg.lifts⟩

theorem mul0 (hf : Steady D 0 f) (hg : Steady D q g) :
    Steady D q (fun x => f x * g x) :=
  (hf.mul hg).mono (zero_add _).ge

end ring

section root

variable {h : X → K}

theorem inv [ArcTheory] (hh : Steady D p h) (hl : ∀ x ∈ D.set, Low p (h x)) :
    Steady D (-p) (fun x => (h x)⁻¹) :=
  ⟨fun hx => (hl _ hx).inv,
   fun hx => (hh.arc hx).inv (fun _ ht => hh.price (D.stays hx ht))
     (hl _ (D.stays hx zero_mem_delta)),
   hh.lifts.inv fun _ hx => (hl _ hx).ne_zero⟩

theorem inv0 [ArcTheory] (hh : Steady D 0 h) (hl : ∀ x ∈ D.set, Low 0 (h x)) :
    Steady D 0 (fun x => (h x)⁻¹) :=
  (hh.inv hl).mono neg_zero.ge

theorem sqrt [ElemTheory] (hh : Steady D p h) (hl : ∀ x ∈ D.set, Low p (h x)) :
    Steady D (p/2) (fun x => K.sqrt (h x)) :=
  ⟨fun hx => (hh.price hx).sqrt,
   fun hx => (hh.arc hx).sqrt (hl _ (D.stays hx zero_mem_delta)) fun _ ht =>
     (hh.price (D.stays hx ht)).sub (hh.price (D.stays hx zero_mem_delta)),
   hh.lifts.sqrt⟩

theorem sqrt0 [ElemTheory] (hh : Steady D 0 h) (hl : ∀ x ∈ D.set, Low 0 (h x)) :
    Steady D 0 (fun x => K.sqrt (h x)) :=
  (hh.sqrt hl).mono (zero_div _).ge

end root

variable {m n : Type}

theorem pi {F : X → m → Y} (h : ∀ i, Steady D p (fun x => F x i)) :
    Steady D p F :=
  ⟨fun hx i => (h i).price hx, fun hx i => (h i).arc hx, .pi (fun i => (h i).lifts)⟩

theorem apply {F : X → m → Y} (h : Steady D p F) (i : m) : Steady D p (fun x => F x i) :=
  ⟨fun hx => (h.price hx).apply i, fun hx => (h.arc hx).apply i, h.lifts.apply i⟩

theorem matrix {F : X → Matrix m n Y} (h : ∀ i j, Steady D p (fun x => F x i j)) :
    Steady D p F :=
  ⟨fun hx i j => (h i j).price hx, fun hx i j => (h i j).arc hx,
   .matrix (fun i j => (h i j).lifts)⟩

theorem entry {F : X → Matrix m n Y} (h : Steady D p F) (i : m) (j : n) :
    Steady D p (fun x => F x i j) :=
  ⟨fun hx => (h.price hx).entry i j, fun hx => (h.arc hx).entry i j, h.lifts.entry i j⟩

theorem ktx {l : ℕ} {a : X → K} {v : X → KV l}
    (ha : Steady D p a) (hv : Steady D p v) :
    Steady D p (fun x => ktx (a x) (v x)) := by
  apply pi
  intro i
  cases i using Fin.cases with
  | zero => exact ha
  | succ i => simp only [ktx_succ]; exact hv.apply i

theorem ksp {l : ℕ} {v : X → KV (l+1)} (hv : Steady D p v) :
    Steady D p (fun x => ksp (v x)) :=
  pi (fun i => hv.apply i.succ)

section matrix

variable [Fintype n] {v w : X → n → K} {M : X → Matrix m n K}

theorem dot (hv : Steady D p v) (hw : Steady D q w) :
    Steady D (p+q) (fun x => v x ⬝ᵥ w x) := by
  unfold dotProduct
  exact sum fun i _ => (hv.apply i).mul (hw.apply i)

theorem dot0 (hv : Steady D 0 v) (hw : Steady D q w) :
    Steady D q (fun x => v x ⬝ᵥ w x) :=
  (hv.dot hw).mono (zero_add _).ge

theorem mulVec (hM : Steady D p M) (hv : Steady D q v) :
    Steady D (p+q) (fun x => M x *ᵥ v x) :=
  pi fun i => dot (pi fun j => hM.entry i j) hv

theorem mulVec0 (hM : Steady D 0 M) (hv : Steady D q v) :
    Steady D q (fun x => M x *ᵥ v x) :=
  (hM.mulVec hv).mono (zero_add _).ge

end matrix

section determinant

theorem prod {s : Finset m} {F : X → m → K}
    (h : ∀ i ∈ s, Steady D p (fun x => F x i)) :
    Steady D (s.card * p) (fun x => ∏ i ∈ s, F x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Finset.prod_empty]
    exact one
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

variable [DecidableEq n] [Fintype n] {M : X → Matrix n n K}

theorem det (hM : Steady D p M) :
    Steady D (Fintype.card n * p) (fun x => (M x).det) := by
  simp only [Matrix.det_apply']
  exact sum fun _ _ =>
    (const (.intCast _)).mul0 (prod fun _ _ => hM.entry _ _)

theorem det0 (hM : Steady D 0 M) :
    Steady D 0 (fun x => (M x).det) :=
  hM.det.mono (mul_zero _).ge

theorem adjugate0 (hM : Steady D 0 M) :
    Steady D 0 (fun x => (M x).adjugate) := by
  refine matrix fun i j => ?_
  simp only [Matrix.adjugate_apply]
  refine det0 (matrix fun a b => ?_)
  by_cases haj : a = j
  · simp only [haj, Matrix.updateRow_self, Pi.single_apply]
    split
    · exact one
    · exact zero
  · simp only [Matrix.updateRow_ne haj]
    exact hM.entry a b

theorem invMat0 [ArcTheory] (hM : Steady D 0 M) (hl : ∀ x ∈ D.set, Low 0 (M x).det) :
    Steady D 0 (fun x => (M x)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (hM.det0.inv0 hl).smul0 hM.adjugate0

end determinant

end Steady

/-- In particular, determinant price. -/
theorem detPrice {n : Type} [DecidableEq n] [Fintype n] {M : Matrix n n K} (h : Price p M) :
    Price (Fintype.card n * p) M.det :=
  ((Steady.const (D := Trials.all (Set.univ : Set K)) h).det.price
    (show (0 : K) ∈ Set.univ from trivial))

theorem detPrice0 {n : Type} [DecidableEq n] [Fintype n] {M : Matrix n n K} (h : Price 0 M) :
    Price 0 M.det :=
  (detPrice h).mono (mul_zero _).ge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone
