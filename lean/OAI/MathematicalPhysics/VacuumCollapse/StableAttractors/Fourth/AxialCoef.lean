module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.Algebra.Rat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.OptBox

/-!
# Universal coefficients: the core types

A coefficient denotes the *same recipe*
across all applications of axial reduction, including applications to
families of boxes with asymptotic parameters. `Generated` says what
operations may appear in such a recipe; `Tagged` gives a more refined
description, tracking the five classes of EOpt.4.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

noncomputable section

/-- Slot of an orthonormal screen direction in a ribbon frame.
(The remaining slots: 0 denotes D; 1 denotes L.) -/
@[expose] public def screen : Fin 2 → Fin 4 := Fin.natAdd 2

public theorem screen.eq_succ (i) : screen i = i.succ.succ := by
  fin_cases i <;> rfl

public theorem screen.ne_zero (i) : screen i ≠ 0 := by fin_cases i <;> decide

public theorem screen.ne_one (i) : screen i ≠ 1 := by fin_cases i <;> decide

public theorem screen.injective : Function.Injective screen := Fin.natAdd_injective ..

public theorem screen.inj_iff (i j) : screen i = screen j ↔ i = j :=
  screen.injective.eq_iff

namespace Axial

open ER

@[expose] public section

/-- Cases on a frame index. -/
@[elab_as_elim]
theorem frameCases {P : Fin 4 → Prop} (i) (d : P 0) (l : P 1)
    (e : ∀ a, P (screen a)) : P i := by
  fin_cases i
  · exact d
  · exact l
  · exact e 0
  · exact e 1

theorem sum_frame {F : Type*} [AddCommMonoid F] (f : Fin 4 → F) :
    ∑ i, f i = f 0 + f 1 + ∑ a, f (screen a) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_two, ← add_assoc]
  rfl

/-! ## Class flags (EOpt.4) -/

/-- Coefficient classes in increasing order of singularity.

`B` stands for b-star, `S` for s-star. -/
inductive Flag
  | d | b | B | s | S
  deriving DecidableEq, Repr

def Flag.level : Flag → Nat
  | .d => 0
  | .b => 1
  | .B => 2
  | .s => 3
  | .S => 4

instance : LE Flag := ⟨fun c c' => c.level ≤ c'.level⟩
instance (c c' : Flag) : Decidable (c ≤ c') :=
  inferInstanceAs (Decidable (c.level ≤ c'.level))

/-! ## Universal recipes -/

/-- Unbundled coefficient recipes. -/
abbrev CF := Box → X 4 → ℝ

/-- Equality on valid boxes. -/
def Agree (f g : CF) : Prop :=
  ∀ (B : Box), B.Valid → Set.EqOn (f B) (g B) B.dom

namespace CF

def g (i : IdS) : CF := fun B x => B.g (B.y x) i

def u (i j : Fin 4) : CF := fun B x => (tensor B.g (B.y x)).inv i j

def aux (i : IdA) : CF := fun B x => B.a (B.y x) i

/-- Frame vectors, regular components. -/
def fr (a i : Fin 4) : CF := fun B x => (B.J x).mv (B.fr a x) i

def reg (i : Fin 4) (f : CF) : CF := fun B => B.reg i (f B)

def der (a : Fin 4) (f : CF) : CF := fun B => B.der a (f B)

/-- Frame components of the log derivative of the depth. -/
def dlog (a : Fin 4) : CF := der a Box.depth * (Box.depth : CF)⁻¹

/-- Structure coefficient, frame component c of the bracket [a,b]. -/
def br (a b c : Fin 4) : CF := fun B x =>
  ∑ i, (B.frame x).inv i c *
    (B.der a (fun y => B.fr b y i) x - B.der b (fun y => B.fr a y i) x)

end CF

/-- The recipe grammar. First argument tracks a complexity bound, for the
coarse estimates: one unit per primitive, two per regular derivative. -/
inductive Grade : ℕ → CF → Prop
  | g (i) : Grade 1 (CF.g i)
  | u (i j) : Grade 1 (CF.u i j)
  | inv00 : Grade 1 (CF.u 0 0)⁻¹
  | aux (i) : Grade 1 (CF.aux i)
  | fr (a i) : Grade 1 (CF.fr a i)
  | depth : Grade 1 Box.depth
  | depth_inv : Grade 1 (Box.depth : CF)⁻¹
  | scale : Grade 1 Box.σ
  | scale_inv : Grade 1 (Box.σ : CF)⁻¹
  | reg (i) {n f} : Grade n f → Grade (n+2) (CF.reg i f)
  | rat (q : ℚ) : Grade 0 (fun _ _ => q)
  | add {n f g} : Grade n f → Grade n g → Grade n (f + g)
  | mul {n m f g} : Grade n f → Grade m g → Grade (n+m) (f * g)
  | congr {n f g} : Grade n f → Agree f g → Grade n g
  | mono {n m f} : Grade n f → n ≤ m → Grade m f

def Generated (f : CF) : Prop := ∃ n, Grade n f

namespace Generated

theorem g (i) : Generated (CF.g i) := ⟨_, .g i⟩
theorem u (i j) : Generated (CF.u i j) := ⟨_, .u i j⟩
theorem inv00 : Generated (CF.u 0 0)⁻¹ := ⟨_, .inv00⟩
theorem aux (i) : Generated (CF.aux i) := ⟨_, .aux i⟩
theorem fr (a i) : Generated (CF.fr a i) := ⟨_, .fr a i⟩
theorem depth : Generated Box.depth := ⟨_, .depth⟩
theorem depth_inv : Generated (Box.depth : CF)⁻¹ := ⟨_, .depth_inv⟩
theorem scale : Generated Box.σ := ⟨_, .scale⟩
theorem scale_inv : Generated (Box.σ : CF)⁻¹ := ⟨_, .scale_inv⟩

theorem rat (q : ℚ) : Generated (fun _ _ => q) := ⟨_, .rat q⟩

theorem reg (i) {f} : Generated f → Generated (CF.reg i f)
  | ⟨_, h⟩ => ⟨_, h.reg i⟩

theorem mul {f g} : Generated f → Generated g → Generated (f * g)
  | ⟨_, h⟩, ⟨_, k⟩ => ⟨_, h.mul k⟩

theorem add {f g} : Generated f → Generated g → Generated (f + g)
  | ⟨n, h⟩, ⟨m, k⟩ => ⟨max n m, (h.mono (le_max_left _ _)).add (k.mono (le_max_right _ _))⟩

theorem congr {f g} : Generated f → Agree f g → Generated g
  | ⟨_, h⟩, e => ⟨_, h.congr e⟩

end Generated

/-- Starting points of the coefficient class calculation. -/
inductive Mark : Flag → CF → Prop
  | g (i) : Mark .d (CF.g i)
  | u (i j) : Mark .d (CF.u i j)
  | aux (i) : Mark .d (CF.aux i)
  | dg (i j) : Mark .s (CF.reg i (CF.g j))
  | daux (i j) : Mark .d (CF.reg i (CF.aux j))
  | depth : Mark .d Box.depth
  | dlogD : Mark .d (CF.dlog 0)
  | dlogL : Mark .b (CF.dlog 1)
  | dlogE (a) : Mark .b (CF.dlog (screen a))
  | fr (a i) : Mark .d (CF.fr a i)
  -- Bracket table. Components not listed follow by antisymmetry
  -- or vanish identically.
  | DL_D : Mark .b (CF.br 0 1 0)
  | DL_L : Mark .d (CF.br 0 1 1)
  | DL_E (a) : Mark .b (CF.br 0 1 (screen a))
  | DE_E (a b) : Mark .d (CF.br 0 (screen a) (screen b))
  | LE_D (a) : Mark .s (CF.br 1 (screen a) 0)
  | LE_L (a) : Mark .b (CF.br 1 (screen a) 1)
  | LE_E (a b) : Mark .s (CF.br 1 (screen a) (screen b))
  | LE_skew (a b) : Mark .b
      (CF.br 1 (screen a) (screen b) - CF.br 1 (screen b) (screen a))
  | LE_trace : Mark .b (∑ a, CF.br 1 (screen a) (screen a))
  | EE_E (a b c) : Mark .b (CF.br (screen a) (screen b) (screen c))

/-- Derivative transitions. -/
inductive Flag.Der : Flag → Fin 4 → Flag → Prop
  | D (k) : Der k 0 k
  | L : Der .d 1 .s
  | Ed (a) : Der .d (screen a) .B
  | Eb (a) : Der .b (screen a) .s
  | EB (a) : Der .B (screen a) .S

/-- Derivation of membership in a class of EOpt.4. First argument is an
upper bound for the nesting depth of frame derivatives *after* taking the
starting quantities in `Mark`. -/
inductive Tagged : ℕ → Flag → CF → Prop
  | rat (q : ℚ) : Tagged 0 .d (fun _ _ => q)
  | mark {k f} : Mark k f → Tagged 0 k f
  | add {n k f g} : Tagged n k f → Tagged n k g → Tagged n k (f + g)
  | mul {n k f g} : Tagged n .d f → Tagged n k g → Tagged n k (f * g)
  | mulB {n f g} : Tagged n .B f → Tagged n .B g → Tagged n .s (f * g)
  | der {n k a l f} : Flag.Der k a l → Tagged n k f → Tagged (n+1) l (CF.der a f)
  | mono {n k m l f} : Tagged n k f → n ≤ m → k ≤ l → Tagged m l f
  | congr {n k f g} : Tagged n k f → Agree f g → Tagged n k g

end

/-! ## Ring of universal coefficients

Defined by restriction to all valid samples.
-/

structure Sample where
  B : Box
  valid : B.Valid
  x : X 4
  mem : x ∈ B.dom

def restrict (f : CF) (s : Sample) : ℝ := f s.B s.x

def carrier : Subalgebra ℚ (Sample → ℝ) where
  carrier := {u | ∃ f, Generated f ∧ restrict f = u}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨_, hf.mul hg, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨_, hf.add hg, rfl⟩
  algebraMap_mem' q := ⟨_, Generated.rat q, rfl⟩

public section

/-- Real smooth scalar coefficient recipes on optical boxes. -/
def Coef : Type := ↥carrier

namespace Coef

-- Hidden instances: no need to rewrap, since we're not exposing the subalgebra.

@[no_expose] instance : CommRing Coef := (inferInstance : CommRing ↥carrier)
@[no_expose] instance : Algebra ℚ Coef := (inferInstance : Algebra ℚ ↥carrier)

open Classical in
/-- Evaluate on a box (defined as zero if invalid or out of domain). -/
def val (c : Coef) : CF := fun B x =>
  if h : B.Valid ∧ x ∈ B.dom then c.1 ⟨B, h.1, x, h.2⟩ else 0

def mk (f : CF) (h : Generated f) : Coef :=
  ⟨restrict f, f, h, rfl⟩

theorem val_mk (f : CF) (h : Generated f) : Agree (mk f h).val f := by
  intro B hB x hx
  rw [val, dite_eq_left ⟨hB, hx⟩]
  rfl

theorem generated (c : Coef) : Generated c.val := by
  obtain ⟨f, hf, e⟩ := c.2
  have e' : mk f hf = c := Subtype.ext e
  apply hf.congr
  rw [← e']
  exact fun _ h _ hx => (val_mk _ _ _ h hx).symm

theorem ext {a b : Coef} (h : Agree a.val b.val) : a = b := by
  apply Subtype.ext
  funext s
  rcases s with ⟨B, hB, x, hx⟩
  specialize h B hB hx
  rwa [val, val, dite_eq_left ⟨hB, hx⟩, dite_eq_left ⟨hB, hx⟩] at h

@[simp] theorem val_zero : val 0 = 0 := by
  funext B x; unfold val; split <;> rfl

@[simp] theorem val_add (a b : Coef) : val (a + b) = val a + val b := by
  funext B x
  simp only [Pi.add_apply, val]
  split
  · rfl
  · exact (zero_add _).symm

@[simp] theorem val_mul (a b : Coef) : val (a * b) = val a * val b := by
  funext B x
  simp only [Pi.mul_apply, val]
  split
  · rfl
  · exact (zero_mul _).symm

variable {B : Box}

theorem val_one (hB : B.Valid) {x} (hx : x ∈ B.dom) : val 1 B x = 1 := by
  rw [val, dite_eq_left ⟨hB, hx⟩]; rfl

theorem val_rat (q : ℚ) (hB : B.Valid) {x} (hx : x ∈ B.dom) :
    val (algebraMap ℚ Coef q) B x = q := by
  rw [val, dite_eq_left ⟨hB, hx⟩]; rfl

@[expose] def eval (hB : B.Valid) {x} (hx : x ∈ B.dom) : Coef →ₐ[ℚ] ℝ where
  toFun c := c.val B x
  map_zero' := by rw [val_zero]; rfl
  map_one' := val_one hB hx
  map_add' _ _ := by rw [val_add]; rfl
  map_mul' _ _ := by rw [val_mul]; rfl
  commutes' q := val_rat q hB hx

/-- Membership in a coefficient class, with the fixed low-order budget
of eight additional derivatives. -/
@[expose] def In (c : Coef) (k : Flag) : Prop := Tagged 8 k c.val

theorem zero_in (k : Flag) : (0 : Coef).In k := by
  rw [In, val_zero]
  have h : Flag.d ≤ k := Nat.zero_le _
  refine ((Tagged.rat 0).mono (Nat.zero_le _) h).congr ?_
  exact fun _ _ _ _ => Rat.cast_zero

/-- A coarse complexity bound. -/
def cost (c : Coef) : ℕ := c.generated.choose

theorem grade (c : Coef) : Grade c.cost c.val := c.generated.choose_spec

end Coef
end
end Axial

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
