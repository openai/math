module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Calendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd

/-!
# Angles and signatures

Coordinates for the profile torus. In one stage there is one such torus for
all interactions. Different activations and slots can be tested and superposed
with no change of variables. Legs are indexed by booleans (`true` = plus).
See `Pin` for the coordinates.

Here also: elementary projection algebra. The spectrum is divided into
sixteen pieces (`Signal`); the projection `slice` to each piece will turn the
equation system into blocks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped FastAdd

/-! ## Coordinates -/

/-- (Leg, chord parity). -/
abbrev Plane := Bool × Bool

/-- (Activation group, carrier index). Within a group there are
two independent hard angles, for three leaves using frequencies
`(1,0)`, `(0,1)`, `(-1,-1)` respectively. -/
abbrev Digit := Act × Fin 2

/-- One angular coordinate.

* `clk p`: intermediate-frequency clock, used also to separate slots
  (localize to small clock windows).
* `key p i`: hard angle.
* `tag p i`: tag the same hard angle by slot. Thus a leaf from
  slot marked by `m` uses `key + m • tag` for that carrier.
* `visitor l`: extra angle for a guest wave of much higher frequency.
  Only one guest at a time.
-/
inductive Pin
  | clk (p : Plane)
  | key (p : Plane) (i : Digit)
  | tag (p : Plane) (i : Digit)
  | visitor (l : Bool)
deriving DecidableEq

namespace Pin

def equiv : Plane ⊕ (Plane × Digit) ⊕ (Plane × Digit) ⊕ Bool ≃ Pin where
  toFun := Sum.elim clk (Sum.elim (Function.uncurry key)
    (Sum.elim (Function.uncurry tag) visitor))
  invFun
    | clk p => .inl p
    | key p i => .inr (.inl (p,i))
    | tag p i => .inr (.inr (.inl (p,i)))
    | visitor l => .inr (.inr (.inr l))
  left_inv := by rintro (_|_|_|_) <;> rfl
  right_inv := by intro i; cases i <;> rfl

instance : Fintype Pin := Fintype.ofEquiv _ equiv

end Pin

/-- The layers of frequencies, slow to fast. -/
inductive Layer | low | tick | hard | visit

namespace Layer

def rank : Layer → ℕ
  | low => 0
  | tick => 1
  | hard => 2
  | visit => 3

instance : LinearOrder Layer :=
  LinearOrder.lift' rank (by
    intro x y e
    cases x <;> cases y <;> cases e <;> rfl)

instance : BoundedOrder Layer where
  bot := low
  top := visit
  bot_le x := by cases x <;> decide
  le_top x := by cases x <;> decide

end Layer

instance : Fintype Layer where
  elems := {.low, .tick, .hard, .visit}
  complete := by rintro (_|_|_|_) <;> simp

/-- A layer on each leg. -/
abbrev Signal := Bool → Layer

namespace Signal

abbrev low : Signal := fun _ => .low

/-- Mixed block. -/
def both (s : Signal) : Prop := ∀ l, s l ≠ .low

/-- Pure signal (if layer is not low). -/
def solo (l : Bool) (r : Layer) : Signal :=
  fun l' => if l' = l then r else .low

def swap (s : Signal) : Signal := fun l => s (!l)

end Signal

namespace Pin

def leg : Pin → Bool
  | clk p | key p _ | tag p _ => p.1
  | visitor l => l

def layer : Pin → Layer
  | clk _ => .tick
  | key .. | tag .. => .hard
  | visitor _ => .visit

/-- Plane, if applicable. -/
def plane : Pin → Option Plane
  | clk p | key p _ | tag p _ => some p
  | visitor _ => none

/-- Coordinates where one requires standard integral spectrum. -/
def fine : Pin → Prop
  | key .. | visitor _ => True
  | _ => False

/-- Coordinate in the same position on leg `l`. -/
def useLeg (l : Bool) : Pin → Pin
  | clk p => clk (l,p.2)
  | key p i => key (l,p.2) i
  | tag p i => tag (l,p.2) i
  | visitor _ => visitor l

end Pin

variable [Zoom]

abbrev Ang := Pin → K
abbrev Palm := Digit → K

def clk (p : Plane) : Ang →ₗ[K] K := LinearMap.proj (.clk p)
def key (p : Plane) : Ang →ₗ[K] Palm := LinearMap.pi fun i => LinearMap.proj (.key p i)
def tagAng (p : Plane) : Ang →ₗ[K] Palm := LinearMap.pi fun i => LinearMap.proj (.tag p i)
def visitor (l : Bool) : Ang →ₗ[K] K := LinearMap.proj (.visitor l)

theorem clk_apply (p : Plane) (θ : Ang) : clk p θ = θ (.clk p) := rfl
theorem key_apply (p : Plane) (θ : Ang) (i) : key p θ i = θ (.key p i) := rfl
theorem tagAng_apply (p : Plane) (θ : Ang) (i) : tagAng p θ i = θ (.tag p i) := rfl
theorem visitor_apply (l : Bool) (θ : Ang) : visitor l θ = θ (.visitor l) := rfl

theorem ang_ext {θ ρ : Ang} (a : ∀ p, clk p θ = clk p ρ)
    (b : ∀ p, key p θ = key p ρ) (c : ∀ p, tagAng p θ = tagAng p ρ)
    (d : ∀ l, visitor l θ = visitor l ρ) : θ = ρ := by
  funext i
  cases i with
  | clk p => exact a p
  | key p i => exact congrFun (b p) i
  | tag p i => exact congrFun (c p) i
  | visitor l => exact d l

def build (c : Plane → K) (k t : Plane → Palm) (v : Bool → K) : Ang
  | .clk p => c p
  | .key p i => k p i
  | .tag p i => t p i
  | .visitor l => v l

section
variable (c : Plane → K) (k t : Plane → Palm) (v : Bool → K)
@[simp] theorem clk_build (p) : clk p (build c k t v) = c p := rfl
@[simp] theorem key_build (p) : key p (build c k t v) = k p := rfl
@[simp] theorem tagAng_build (p) : tagAng p (build c k t v) = t p := rfl
@[simp] theorem visitor_build (l) : visitor l (build c k t v) = v l := rfl
end

/-- Offset in a single plane's key and tag coordinates. -/
def hand (p : Plane) (a b : Palm) : Ang :=
  build 0 (fun q => if q = p then a else 0) (fun q => if q = p then b else 0) 0

def setClk (p : Plane) (t : K) (θ : Ang) : Ang :=
  build (fun q => if q = p then t else clk q θ)
    (fun q => key q θ) (fun q => tagAng q θ) (fun l => visitor l θ)

/-- Pullback in the leg index. -/
def rewire (f : Bool → Bool) : Ang →ₗ[K] Ang :=
  LinearMap.pi fun i => LinearMap.proj (i.useLeg (f i.leg))

def double : Ang →ₗ[K] Ang := rewire fun _ => true

def swap : Ang →ₗ[K] Ang := rewire not

section
variable (p : Plane) (a b : Palm)

@[simp] theorem clk_hand (q) : clk q (hand p a b) = 0 := rfl

@[simp] theorem key_hand (q) : key q (hand p a b) = if q = p then a else 0 := rfl

@[simp] theorem tagAng_hand (q) : tagAng q (hand p a b) = if q = p then b else 0 := rfl

@[simp] theorem visitor_hand (l) : visitor l (hand p a b) = 0 := rfl

end

section
variable (p : Plane) (t : K) (θ : Ang)

@[simp] theorem clk_setClk (q) : clk q (setClk p t θ) = if q = p then t else clk q θ := rfl

@[simp] theorem key_setClk (q) : key q (setClk p t θ) = key q θ := rfl

@[simp] theorem tagAng_setClk (q) : tagAng q (setClk p t θ) = tagAng q θ := rfl

@[simp] theorem visitor_setClk (l) : visitor l (setClk p t θ) = visitor l θ := rfl

end

section
variable (f : Bool → Bool) (θ : Ang)

@[simp] theorem clk_rewire (q) : clk q (rewire f θ) = clk ((f q.1), q.2) θ := rfl

@[simp] theorem key_rewire (q) : key q (rewire f θ) = key ((f q.1), q.2) θ := rfl

@[simp] theorem tagAng_rewire (q) : tagAng q (rewire f θ) = tagAng ((f q.1), q.2) θ := rfl

@[simp] theorem visitor_rewire (l) : visitor l (rewire f θ) = visitor (f l) θ := rfl

end

section
variable (θ : Ang)

@[simp] theorem clk_double (q) : clk q (double θ) = clk (true, q.2) θ := rfl

@[simp] theorem key_double (q) : key q (double θ) = key (true, q.2) θ := rfl

@[simp] theorem tagAng_double (q) : tagAng q (double θ) = tagAng (true, q.2) θ := rfl

@[simp] theorem visitor_double (l) : visitor l (double θ) = visitor true θ := rfl

end

section
variable (θ : Ang)

@[simp] theorem clk_swap (q) : clk q (swap θ) = clk ((!q.1), q.2) θ := rfl

@[simp] theorem key_swap (q) : key q (swap θ) = key ((!q.1), q.2) θ := rfl

@[simp] theorem tagAng_swap (q) : tagAng q (swap θ) = tagAng ((!q.1), q.2) θ := rfl

@[simp] theorem visitor_swap (l) : visitor l (swap θ) = visitor (!l) θ := rfl

end

@[simp] theorem swap_swap (θ) : swap (swap θ) = θ := by
  apply ang_ext <;> simp

/-! ## Grade and projections -/

/-- Hard layer in a plane nonzero. -/
def Live (p : Plane) (k : Ang) : Prop :=
  key p k ≠ 0 ∨ tagAng p k ≠ 0

/-- Whole plane nonzero. -/
def Active (p : Plane) (k : Ang) : Prop :=
  clk p k ≠ 0 ∨ Live p k

open Classical in
/-- Legwise highest layer of a frequency. -/
def grade (k : Ang) : Signal := fun l =>
  if visitor l k ≠ 0 then .visit
  else if ∃ b, Live (l,b) k then .hard
  else if ∃ b, clk (l,b) k ≠ 0 then .tick
  else .low

def Held (s : Set Pin) (θ : Ang) : Prop := ∀ i, i ∉ s → θ i = 0

def Ignores {B : Type} (s : Set Pin) (f : Ang → B) : Prop :=
  ∀ θ δ, Held s δ → f (θ + δ) = f θ

open Classical in
def keep (s : Set Pin) : Ang →ₗ[K] Ang :=
  LinearMap.pi fun i => if i ∈ s then LinearMap.proj i else 0

open Classical in
theorem keep_apply (s : Set Pin) (θ : Ang) (i) : keep s θ i = if i ∈ s then θ i else 0 := by
  simp only [keep, LinearMap.pi_apply]
  split <;> rfl

def Signal.tail (s : Signal) : Set Pin := {i | s i.leg < i.layer}

omit [Zoom] in
theorem Signal.wf : WellFounded ((· < ·) : Signal → Signal → Prop) := wellFounded_lt

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Torus average. -/
def avg : (Ang → B) →ₗ[K] B := unitZ.integralLinear

/-- Average along a coordinate subtorus. -/
def proj (s : Set Pin) : (Ang → B) →ₗ[K] (Ang → B) where
  toFun f θ := avg (fun δ => f (θ + keep s δ))
  map_add' _ _ := funext fun _ => integralZ_add ..
  map_smul' _ _ := funext fun _ => integralZ_smul ..

theorem avg_apply (f : Ang → B) : avg f = ∫ᶻ θ, f θ ∂unitZ := rfl

theorem proj_apply (s) (f : Ang → B) (θ) :
    proj s f θ = avg (fun δ => f (θ + keep s δ)) := rfl

@[simp] theorem avg_const (b : B) : avg (fun _ => b) = b := unitZ_const b

@[simp] theorem proj_const (s) (b : B) : proj s (fun _ => b) = fun _ => b :=
  funext fun _ => avg_const b

theorem Ignores.proj_eq {s} {f : Ang → B} (h : Ignores s f) : proj s f = f := by
  funext θ
  have aux δ := h θ (keep s δ) (fun i hi => (keep_apply ..).trans <| ite_eq_right hi)
  rw [proj_apply, funext aux, avg_const]

theorem proj_empty (f : Ang → B) : proj ∅ f = f := by
  refine Ignores.proj_eq fun θ δ h => ?_
  rw [show δ = 0 from funext fun i => h i id, add_zero]

open Classical

-- Seal the construction to avoid costly reduction of the recursion.

private opaque pieces : {g : Signal → ((Ang → B) →ₗ[K] (Ang → B)) //
    ∀ s, g s = proj s.tail - ∑ t with t < s, g t} :=
  ⟨Signal.wf.fix fun s prev =>
    proj s.tail - ∑ t, if h : t < s then prev t h else 0, by
      intro s
      conv_lhs => rw [WellFounded.fix_eq]
      rw [Finset.sum_filter]
      simp only [dite_eq_ite]⟩

/-- Projection onto a single grade, by Möbius inversion. First
project to the cumulative part through `s` by averaging along
higher layers; then subtract all grades strictly below. -/
@[no_expose] def slice : Signal → ((Ang → B) →ₗ[K] (Ang → B)) :=
  pieces.val

theorem slice_eq (s) (f : Ang → B) :
    slice s f = proj s.tail f - ∑ t with t < s, slice t f := by
  have h : (slice s : (Ang → B) →ₗ[K] _) =
      proj s.tail - ∑ t with t < s, slice t := pieces.property s
  rw [h, LinearMap.sub_apply, LinearMap.sum_apply]

theorem slice_eq_apply (s) (f : Ang → B) (θ) :
    slice s f θ = proj s.tail f θ - ∑ t with t < s, slice t f θ := by
  rw [slice_eq, Pi.sub_apply, Finset.sum_apply]

omit [Zoom] in
private theorem splitSum {C : Type} [AddCommMonoid C] (s : Signal) (g : Signal → C) :
    ∑ t with t ≤ s, g t = g s + ∑ t with t < s, g t := by
  have e : Finset.univ.filter (· ≤ s) = insert s (Finset.univ.filter (· < s)) := by
    ext
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  rw [e, Finset.sum_insert (by simp)]

omit [Zoom] in
theorem Signal.of_sums {C : Type} [AddCommGroup C] {g h : Signal → C}
    (e : ∀ s, ∑ t with t ≤ s, g t = ∑ t with t ≤ s, h t) (s) : g s = h s := by
  induction s using Signal.wf.induction with
  | h s ih =>
    have a := e s
    rw [splitSum, splitSum, Finset.sum_congr rfl (g := h)
      (fun t ht => ih t (Finset.mem_filter.mp ht).2)] at a
    exact add_right_cancel a

theorem sum_slice_le (s) (f : Ang → B) :
    ∑ t with t ≤ s, slice t f = proj s.tail f := by
  rw [splitSum, slice_eq, sub_add_cancel]

theorem sum_slice_le_apply (s) (f : Ang → B) (θ) :
    ∑ t with t ≤ s, slice t f θ = proj s.tail f θ := by
  rw [← Finset.sum_apply, sum_slice_le]

theorem sum_slice (f : Ang → B) : ∑ s, slice s f = f := by
  have e : Signal.tail ⊤ = ∅ := Set.eq_empty_of_forall_notMem fun i =>
    show ¬ (⊤ : Layer) < i.layer from not_top_lt
  simpa [e, proj_empty] using sum_slice_le ⊤ f

theorem sum_slice_apply (f : Ang → B) (θ) : ∑ s, slice s f θ = f θ := by
  rw [← Finset.sum_apply, sum_slice]

theorem slice_const (s) (b : B) :
    slice s (fun _ => b) = if s = .low then (fun _ : Ang => b) else 0 := by
  refine Signal.of_sums (g := fun t => slice t (fun _ => b))
    (h := fun t => if t = .low then _ else _) (fun t => ?_) s
  rw [sum_slice_le, proj_const]
  have a : Signal.low ≤ t := show ⊥ ≤ t from bot_le
  simp [a]

theorem slice_low_apply (f : Ang → B) (θ) :
    slice .low f θ = avg (fun δ => f (θ + δ)) := by
  have e : ∀ t, ¬ t < Signal.low := fun _ => show ¬ _ < ⊥ from not_lt_bot
  have k (δ) : keep Signal.low.tail δ = δ := by
    funext i
    rw [keep_apply, ite_eq_left]
    change Layer.low < i.layer
    cases i <;> simp only [Pin.layer] <;> decide
  rw [slice_eq_apply]
  simp only [e, Finset.filter_false, Finset.sum_empty, sub_zero, proj_apply, k]

theorem map_avg {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    (L : B →ₗ[K] C) (f : Ang → B) : L (avg f) = avg (fun θ => L (f θ)) :=
  map_integralZ unitZ f L

theorem map_proj {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    (L : B →ₗ[K] C) (s) (f : Ang → B) (θ) :
    L (proj s f θ) = proj s (fun ρ => L (f ρ)) θ := map_avg L _

theorem map_slice {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    (L : B →ₗ[K] C) (s) (f : Ang → B) (θ) :
    L (slice s f θ) = slice s (fun ρ => L (f ρ)) θ := by
  refine Signal.of_sums (g := fun t => L (slice t f θ))
    (h := fun t => slice t _ θ) (fun t => ?_) s
  rw [← map_sum, sum_slice_le_apply, sum_slice_le_apply, map_proj]

theorem proj_translate (s) (f : Ang → B) (δ θ) :
    proj s (fun ρ => f (ρ + δ)) θ = proj s f (θ + δ) := by
  simp only [proj_apply, add_right_comm θ _ δ]

theorem slice_translate (s) (f : Ang → B) (δ θ) :
    slice s (fun ρ => f (ρ + δ)) θ = slice s f (θ + δ) := by
  refine Signal.of_sums (g := fun t => slice t (fun ρ => f (ρ + δ)) θ)
    (h := fun t => slice t f _) (fun t => ?_) s
  rw [sum_slice_le_apply, sum_slice_le_apply, proj_translate]

/-! ## Operations with spatial parameter -/

variable {X : Type}

/-- Average in angles. -/
def average : (Ang → X → B) →ₗ[K] (X → B) where
  toFun f x := avg (fun θ => f θ x)
  map_add' f g := funext fun x => map_add avg (fun θ => f θ x) (fun θ => g θ x)
  map_smul' c f := funext fun x => map_smul avg c (fun θ => f θ x)

/-- Isotype for one signal. -/
def sectionOf (s : Signal) : (Ang → X → B) →ₗ[K] (Ang → X → B) where
  toFun f θ x := slice s (fun ρ => f ρ x) θ
  map_add' f g := funext fun θ => funext fun x =>
    congrFun (map_add (slice s) (fun ρ => f ρ x) (fun ρ => g ρ x)) θ
  map_smul' c f := funext fun θ => funext fun x =>
    congrFun (map_smul (slice s) c (fun ρ => f ρ x)) θ

theorem average_apply (f : Ang → X → B) (x) : average f x = avg (fun θ => f θ x) := rfl

@[simp] theorem average_const (f : X → B) : average (fun _ => f) = f :=
  funext fun _ => avg_const _

theorem sectionOf_apply (s) (f : Ang → X → B) (θ) (x) :
    sectionOf s f θ x = slice s (fun ρ => f ρ x) θ := rfl

theorem sum_sectionOf (f : Ang → X → B) : ∑ s, sectionOf s f = f := by
  funext θ x
  simp only [Finset.sum_apply, sectionOf_apply, sum_slice_apply]

theorem sectionOf_translate (s) (f : Ang → X → B) (δ θ) :
    sectionOf s (fun ρ => f (ρ + δ)) θ = sectionOf s f (θ + δ) :=
  funext fun x => slice_translate s (fun ρ => f ρ x) _ _

theorem sectionOf_congr (s) {f g : Ang → X → B} {x} (h : ∀ ρ, f ρ x = g ρ x) (θ) :
    sectionOf s f θ x = sectionOf s g θ x := by
  rw [sectionOf_apply, sectionOf_apply, funext h]

def PureOn (s : Signal) (f : Ang → X → B) (D : Set X) : Prop :=
  ∀ x ∈ D, ∀ θ, sectionOf s f θ x = f θ x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile
