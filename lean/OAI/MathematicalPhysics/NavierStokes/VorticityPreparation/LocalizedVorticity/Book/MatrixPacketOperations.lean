module

public import Mathlib.Analysis.Complex.Basic

/-!
# Book operations

Our operations for the books of Paper I ("Applying matrices stored
in arrays of packets"), and exact semantics with auxiliary gains for
Paper IV (especially the GM and GS sections).

Each operation runs on a fixed shelf (finite set of cells), overwriting
a destination book. All other cells preserved up to individual gains.

First we set up addresses, projections, and spatial layouts of books.
Then we define what the operations do and record a coarse amplification bound.
-/

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set

namespace VorticityPreparation.LocalizedVorticity.Book

/-!
## Packet addresses

A book is addressed by pages. We use arbitrary
alphabets equipped with bits; e.g., for working with alphabet products
it is convenient that page bits concatenate directly.

`Proj f` says the function from one alphabet to another is given by an
injection of bits going the other way.
-/

section

class Addr (A : Type) where
  D : Type
  finite : Fintype D
  map : A ≃ (D → Bool)

export Addr (D)

attribute [implicit_reducible, instance] Addr.finite

variable {A B C : Type} [Addr A] [Addr B] [Addr C]

def bits : A ≃ (D A → Bool) := Addr.map

def width (A : Type) [Addr A] := Fintype.card (D A)

def Proj (f : A → B) : Prop :=
  ∃ e : D B ↪ D A, ∀ a i, bits (f a) i = bits a (e i)

theorem Proj.id : Proj (id : A → A) := ⟨Function.Embedding.refl _, fun _ _ => rfl⟩

theorem Proj.comp {f : B → C} {g : A → B} (hf : Proj f) (hg : Proj g) :
    Proj (f ∘ g) :=
  let ⟨e, he⟩ := hf
  let ⟨d, hd⟩ := hg
  ⟨e.trans d, fun a i => (he _ i).trans (hd a _)⟩

theorem width_card (A : Type) [Addr A] [Fintype A] :
    Fintype.card A = 2 ^ width A := by
  classical
  rw [Fintype.card_congr (bits (A := A)), Fintype.card_fun, Fintype.card_bool]
  rfl

/-- Bit strings. -/
instance {I : Type} [Fintype I] : Addr (I → Bool) where
  D := I
  finite := inferInstance
  map := Equiv.refl _

instance : Addr Bool where
  D := Unit
  finite := inferInstance
  map := (Equiv.funUnique _ _).symm

instance : Addr Unit where
  D := Empty
  finite := inferInstance
  map :=
    { toFun := fun _ => Empty.elim
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => funext (fun i => i.elim) }

instance : Addr (A × B) where
  D := D A ⊕ D B
  finite := inferInstance
  map := (bits.prodCongr bits).trans (Equiv.sumArrowEquivProdArrow ..).symm

theorem Proj.fst : Proj (Prod.fst : A × B → A) :=
  ⟨Function.Embedding.inl, fun _ _ => rfl⟩

theorem Proj.snd : Proj (Prod.snd : A × B → B) :=
  ⟨Function.Embedding.inr, fun _ _ => rfl⟩

@[simp] theorem width_prod : width (A × B) = width A + width B :=
  Fintype.card_sum (α := D A) (β := D B)

@[simp] theorem width_str {I : Type} [Fintype I] :
    width (I → Bool) = Fintype.card I := rfl

@[simp] theorem width_bool : width Bool = 1 := rfl

@[simp] theorem width_unit : width Unit = 0 := rfl

/-! ## Spatial layout

A Shelf for a script has cells indexed by any finite type. Each
cell is assigned a place (site + lane). The script-fitting hypotheses
include a width bound on sites and count bound on lanes. Physical
geometry is handled separately.

Operations access these cells as books. An address layout within a lane
assigns the page bits injectively to the bits in site coordinates;
additionally we allow translation (with ordinary carries). Consequently,
for pages varying freely in all bits, fitting inside the site cube implies
that only site bits below the cube width are used.
-/

abbrev Axis := Fin 3

abbrev Site := Axis → ℤ

structure Place where
  lane : ℕ
  site : Site

/-- Membership in the three-dimensional site cube of bit width `w`. -/
def Cube (w : ℕ) (x : Site) : Prop :=
  ∀ i, 0 ≤ x i ∧ x i < 2 ^ w

def Place.Fits (w n : ℕ) (x : Place) : Prop :=
  x.lane < n ∧ Cube w x.site

def weight (b : Axis × ℕ) : Site :=
  fun i => if b.1 = i then 2 ^ b.2 else 0

/-- The contribution from address bits, before translation. -/
def digits (e : D A → Axis × ℕ) (a : A) : Site :=
  ∑ d, if bits a d then weight (e d) else 0

def Rect (p : A → Place) : Prop :=
  ∃ l : ℕ, ∃ b : Site, ∃ e : D A ↪ Axis × ℕ,
    ∀ a, p a = ⟨l, b + digits e a⟩

/-- Small union of spatial books (disjointness not needed). -/
def Regions (n : ℕ) (S : Set Place) : Prop :=
  ∃ m ≤ n, ∃ r : Fin m → Set Place,
    S = (⋃ i, r i) ∧ ∀ i, ∃ (A : Type) (_ : Addr A) (p : A → Place),
      Rect p ∧ r i = Set.range p

end

/-!
## Rectangles in the cube of sites

Supporting lemmas for `Addr`, including routing predicates for the
dyadic grid ("Applying matrices stored in arrays of packets").
A `Shape A w` below is a bit layout in a cube of width w. It
describes an untranslated rectangle.
-/

section

variable {w n : ℕ} {A : Type} [Addr A]

abbrev Loc (w : ℕ) := Axis × Fin w

abbrev Shape (A : Type) [Addr A] (w : ℕ) := D A ↪ Loc w

def Loc.widen (w : ℕ) : Loc w ↪ Axis × ℕ :=
  Function.Embedding.prodMap (.refl _) Fin.valEmbedding

def Shape.atBit (s : Shape A w) : D A ↪ Axis × ℕ :=
  s.trans (Loc.widen w)

def Shape.write (s : Shape A w) : A → Site :=
  digits s.atBit

theorem Cube.mono {w v : ℕ} {x} (hw : w ≤ v) (hx : Cube w x) : Cube v x :=
  fun i => ⟨(hx i).1, ((hx i).2.trans_le (pow_le_pow_right₀ (by decide) hw))⟩

def digit (j : ℕ) (x : ℤ) : Bool :=
  2 ^ j ≤ x % (2 ^ (j + 1))

theorem digit_formula (x : ℤ) (j : ℕ) :
    x % (2 ^ (j + 1)) = x % (2 ^ j) + if digit j x then 2 ^ j else 0 := by
  let m : ℤ := 2 ^ j
  let y := x % (2 ^ (j + 1))
  have hd : m ∣ 2 ^ (j + 1) := ⟨2, pow_succ ..⟩
  have hy : 0 ≤ y := Int.emod_nonneg _ (pow_ne_zero _ (by decide))
  have hz : y < m * 2 := by
    rw [show m * 2 = 2 ^ (j + 1) from (pow_succ _ _).symm]
    exact Int.emod_lt_of_pos _ (pow_pos (by decide) _)
  rw [← Int.emod_emod_of_dvd _ hd]
  change y = y % m + if decide (m ≤ y) then m else 0
  simp only [decide_eq_true_eq]
  split
  · rw [← Int.sub_emod_right y m, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · rw [Int.emod_eq_of_lt hy (by omega), add_zero]

def binary (f : Fin w → Bool) : ℤ :=
  ∑ j, if f j then 2 ^ j.val else 0

theorem binary_digit (x : ℤ) :
    binary (w := w) (fun j => digit j.val x) = x % (2 ^ w) := by
  induction w with
  | zero => simp [binary]
  | succ w ih =>
    rw [binary, Fin.sum_univ_castSucc, digit_formula, ← ih]
    rfl

theorem binary_fin (x : Fin (2 ^ w)) :
    binary (w := w) (fun j => digit j.val x.val) = x.val := by
  rw [binary_digit, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast x.isLt)]

def digitEquiv (w : ℕ) : Fin (2 ^ w) ≃ (Fin w → Bool) :=
  Equiv.ofBijective (fun x j => digit j.val x.val) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => Fin.ext (Int.ofNat_inj.mp ?_), ?_⟩
    · rw [← binary_fin x, ← binary_fin y]
      exact congrArg binary h
    · simp)

theorem binary_unpack (x : Fin (2 ^ w)) : binary (digitEquiv w x) = x.val :=
  binary_fin x

theorem binary_bound (f : Fin w → Bool) :
    0 ≤ binary f ∧ binary f < 2 ^ w := by
  obtain ⟨x, rfl⟩ := (digitEquiv w).surjective f
  rw [binary_unpack]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast x.isLt⟩

theorem digit_binary (f : Fin w → Bool) (j : Fin w) :
    digit j.val (binary f) = f j := by
  obtain ⟨x, rfl⟩ := (digitEquiv w).surjective f
  rw [binary_unpack]
  rfl

namespace Shape

def fill (s : Shape A w) (a : A) : Loc w → Bool :=
  Function.extend s (bits a) (fun _ => false)

@[simp] theorem fill_at (s : Shape A w) (a : A) (j) :
    s.fill a (s j) = bits a j :=
  s.injective.extend_apply ..

theorem fill_away (s : Shape A w) (a : A) {j} (hj : j ∉ Set.range s) :
    s.fill a j = false :=
  Function.extend_apply' _ _ _ hj

theorem write_coord (s : Shape A w) (a : A) (i) :
    s.write a i = binary (fun j => s.fill a (i, j)) := by
  let u (l : Loc w) : Site := if s.fill a l then weight (Loc.widen w l) else 0
  have h : s.write a = ∑ l, u l := by
    apply Fintype.sum_of_injective s s.injective
    · intro j hj; simp [u, fill_away _ _ hj]
    · intro j; simp only [u, fill_at]; rfl
  rw [h, Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · unfold binary
    apply Finset.sum_congr rfl
    intro j _
    unfold u
    split
    · exact ite_eq_left rfl
    · rfl
  · intro k _ hki
    apply Finset.sum_eq_zero
    intro j _
    unfold u
    split
    · exact ite_eq_right hki
    · rfl
  · simp

theorem cube (s : Shape A w) (a : A) : Cube w (s.write a) := by
  intro i
  rw [write_coord]
  exact binary_bound _

theorem read (s : Shape A w) (a : A) (l : Loc w) :
    digit l.2.val (s.write a l.1) = s.fill a l := by
  rw [write_coord, digit_binary]

theorem read_bit (s : Shape A w) (a : A) (j) :
    digit (s j).2.val (s.write a (s j).1) = bits a j :=
  (s.read a (s j)).trans (s.fill_at a j)

theorem write_inj (s : Shape A w) : Function.Injective s.write := by
  intro a b h
  apply bits.injective
  funext j
  rw [← s.read_bit, ← s.read_bit, h]

theorem rect (s : Shape A w) (l : ℕ) (b : Site) :
    Rect (fun a => ⟨l, b + s.write a⟩) :=
  ⟨l, b, s.atBit, fun _ => rfl⟩

end Shape

@[simp] theorem card_loc : Fintype.card (Loc w) = 3 * w := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem shape_exists (h : width A ≤ 3 * w) :
    Nonempty (Shape A w) :=
  Function.Embedding.nonempty_of_card_le (by rw [card_loc]; exact h)

theorem Shape.width_le (s : Shape A w) : width A ≤ 3 * w := by
  rw [← card_loc]
  exact Fintype.card_le_of_injective _ s.injective

theorem exists_rect (h : width A ≤ 3 * w) (l : ℕ) :
    ∃ p : A → Place, Rect p ∧ (∀ a, (p a).lane = l) ∧ (∀ a, Cube w (p a).site) := by
  obtain ⟨s⟩ := shape_exists h
  exact ⟨fun a => ⟨l, s.write a⟩, by simpa using s.rect l 0, fun _ => rfl, s.cube⟩

def Shape.narrow (e : D A ↪ Axis × ℕ) (h : ∀ j, (e j).2 < w) : Shape A w :=
  let f (j) : Loc w := ((e j).1, ⟨(e j).2, h j⟩)
  ⟨f, fun _ _ hj => e.injective (congrArg (Loc.widen w) hj)⟩

variable {p : A → Place}

theorem Rect.injective (h : Rect p) : Function.Injective p := by
  obtain ⟨l, b, e, hp⟩ := h
  let w := (Finset.univ.sup (fun j => (e j).2)) + 1
  have hw (j) : (e j).2 < w :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (e j).2) (Finset.mem_univ j))
  intro a a' ha
  rw [hp, hp] at ha
  exact (Shape.narrow e hw).write_inj
    (add_left_cancel (Place.mk.inj ha).2)

def first (A : Type) [Addr A] : A := bits.symm (fun _ => false)

@[simp] theorem digits_first (e : D A → Axis × ℕ) :
    digits e (first A) = 0 := by simp [digits, first]

@[simp] theorem Shape.write_first (s : Shape A w) :
    s.write (first A) = 0 := digits_first _

/-- On an in-range rectangle the bit indices in the shape are in range too. -/
theorem Rect.fits (h : Rect p) (hf : ∀ a, (p a).Fits w n) :
    ∃ l : ℕ, ∃ b : Site, ∃ s : Shape A w, l < n ∧ Cube w b ∧
      (∀ a, p a = ⟨l, b + s.write a⟩) := by
  obtain ⟨l, b, e, hp⟩ := h
  have h0 : Place.Fits w n ⟨l, b⟩ := by simpa [hp] using hf (first A)
  have he (j) : (e j).2 < w := by
    classical
    let a : A := bits.symm (fun k => k = j)
    have hd : digits e a = weight (e j) := by simp [digits, a]
    have hpow : b (e j).1 + 2 ^ (e j).2 < 2 ^ w := by
      simpa [hp, hd, weight] using ((hf a).2 (e j).1).2
    by_contra! hj
    exact ((pow_le_pow_right₀ (by decide) hj).trans
      (le_add_of_nonneg_left (h0.2 (e j).1).1)).not_gt hpow
  exact ⟨l, b, Shape.narrow e he, h0.1, h0.2, hp⟩

end

/-! ## Operations

`broad` broadcasts a book into a larger one by projecting pages.
`mean` goes back by averaging over each fiber. `mix` is an entrywise
linear combination (coefficients not too large or small).
`mul` also uses light: it modulates the signal from a book pointwise
by the light on another.
-/

/-- Operation, including book selections (functions from pages to
cells). In `mul` the first operand is the one supplying brightness.
The last argument is the destination book. -/
inductive Step (C : Type) : Type 1
  | broad {A B : Type} [Addr A] [Addr B] (f : B → A) (x : A → C) (d : B → C)
  | mean {A B : Type} [Addr A] [Addr B] [Fintype A] (f : A → B) (x : A → C) (d : B → C)
  | mix {A : Type} [Addr A] (a b : ℝ) (x y d : A → C)
  | mul {A : Type} [Addr A] (x y d : A → C)

variable {C A B : Type}

def Setting (a : ℝ) : Prop := |a| ∈ Icc (1 / 10) 2

def Step.Valid (slot : C → Place) : Step C → Prop
  | broad f x d => Proj f ∧ Rect (slot ∘ x) ∧ Rect (slot ∘ d)
  | mean f x d => Proj f ∧ Rect (slot ∘ x) ∧ Rect (slot ∘ d)
  | mix a b x y d => Setting a ∧ Setting b ∧ Rect (slot ∘ x) ∧ Rect (slot ∘ y) ∧ Rect (slot ∘ d)
  | mul x y d => Rect (slot ∘ x) ∧ Rect (slot ∘ y) ∧ Rect (slot ∘ d)

def Step.dst : Step C → Set C
  | broad _ _ d | mean _ _ d | mix _ _ _ _ d | mul _ _ d => range d

def Step.lit : Step C → Set C
  | mul x _ _ => range x
  | _ => ∅

/-- Gain data for one operation; see `Step.eval`.

For the multiplier, there's also dependence on a brightness input `b`.
`factor b` is only used at cells actually supplying brightness. -/
structure Gears (C : Type) where
  idle : C → ℂ
  arm : Bool → C → ℂ
  factor : (C → ℂ) → C → ℂ

structure Gears.Good (G : Gears C) (δ : ℝ) : Prop where
  idle c : ‖G.idle c - 1‖ ≤ δ
  arm a c : ‖G.arm a c - 1‖ ≤ δ
  factor b : (∀ c, ‖b c‖ ≤ 2) → ∀ c, ‖G.factor b c - b c‖ ≤ δ

def fiber [Fintype A] (f : A → B) (j : B) : Finset A := by
  classical
  exact Finset.univ.filter fun i => f i = j

@[simp] theorem mem_fiber [Fintype A] {f : A → B} {i j} :
    i ∈ fiber f j ↔ f i = j := by
  classical
  simp [fiber]

def average [Fintype A] (f : A → B) (v : A → ℂ) (j : B) : ℂ :=
  (∑ i ∈ fiber f j, v i) / (fiber f j).card

def Gears.write (G : Gears C) (v : C → ℂ) (d : A → C) (z : A → ℂ) : C → ℂ :=
  Function.extend d z (fun c => G.idle c * v c)

def Step.eval (s : Step C) (G : Gears C) (light v : C → ℂ) : C → ℂ :=
  match s with
  | broad f x d => G.write v d fun j => G.arm false (d j) * v (x (f j))
  | mean f x d => G.write v d (average f fun i => G.arm false (x i) * v (x i))
  | mix a b x y d => G.write v d fun i =>
      a * G.arm false (d i) * v (x i) +
      b * G.arm true (d i) * v (y i)
  | mul x y d => G.write v d fun i => G.factor light (x i) * v (y i)

theorem Gears.write_at {d : A → C} (hd : Function.Injective d)
    (G : Gears C) (v : C → ℂ) (z : A → ℂ) (i : A) :
    G.write v d z (d i) = z i :=
  hd.extend_apply ..

theorem Step.eval_idle {s : Step C} {c : C} (hc : c ∉ s.dst)
    (G : Gears C) (l v : C → ℂ) :
    s.eval G l v c = G.idle c * v c := by
  cases s <;> unfold eval <;> exact Function.extend_apply' _ _ _ hc

theorem average_le [Fintype A] {v : A → ℂ} {R : ℝ} (h : 0 ≤ R) (hv : ∀ i, ‖v i‖ ≤ R)
    (f : A → B) (j : B) :
    ‖average f v j‖ ≤ R := by
  unfold average
  rw [norm_div, Complex.norm_natCast]
  by_cases hj : ((fiber f j).card : ℝ) = 0
  · rwa [hj, div_zero]
  rw [div_le_iff₀ ((Nat.cast_nonneg _).lt_of_ne (Ne.symm hj)), mul_comm]
  simpa using norm_sum_le_of_le (fiber f j) (fun i _ => hv i)

theorem Step.Valid.eval_le {slot : C → Place} {s : Step C} (hs : s.Valid slot)
    {G : Gears C} {δ} (hδ : δ ≤ 1) (hg : G.Good δ)
    {l v : C → ℂ} (hl : ∀ c, ‖l c‖ ≤ 2)
    {R : ℝ} (hR : 0 ≤ R) (hv : ∀ c, ‖v c‖ ≤ R)
    (c) : ‖s.eval G l v c‖ ≤ 8 * R := by
  have pair {z w : ℂ} {X : ℝ} (h : ‖z - w‖ ≤ δ) (g : ‖w‖ ≤ X) :
      ‖z‖ ≤ 1 + X := (norm_le_norm_sub_add _ _).trans (add_le_add (h.trans hδ) g)
  have arm a d : ‖G.arm a d‖ ≤ 2 :=
    (pair (hg.arm _ _) (norm_one.le)).trans (by norm_num)
  have term (z : ℂ) {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r ≤ 8) (d) :
      ‖z * v d‖ ≤ 8 * R :=
    (norm_mul_le ..).trans
      (mul_le_mul (hz.trans hr) (hv _) (norm_nonneg _) (by norm_num))
  have write {I : Type} {d : I → C} {z : I → ℂ}
      (hz : ∀ i, ‖z i‖ ≤ 8 * R) : ‖G.write v d z c‖ ≤ 8 * R := by
    classical
    unfold Gears.write Function.extend
    split
    · exact hz _
    · exact term _ (pair (hg.idle c) norm_one.le) (by norm_num) _
  cases s
  · exact write (fun _ => term _ (arm ..) (by norm_num) _)
  · exact write (average_le (by positivity) (fun _ => term _ (arm ..) (by norm_num) _) _)
  · have aux {a : ℝ} (ha : Setting a) j c d :
        ‖a * G.arm j c * v d‖ ≤ 2 * 2 * R := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul ha.2 (arm ..) (norm_nonneg _) (by norm_num))
        (hv d) (norm_nonneg _) (by norm_num)
    refine write (fun i => (norm_add_le ..).trans ?_)
    exact (add_le_add (aux hs.1 ..) (aux hs.2.1 ..)).trans (by linarith only)
  · exact write (fun _ => term _ (pair (hg.factor l hl _) (hl _)) (by norm_num) _)

end VorticityPreparation.LocalizedVorticity.Book

end

end OAI.MathematicalPhysics.NavierStokes
