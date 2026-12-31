module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
public import OAI.Analysis.VectorCalculus.Basic
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketExpression.Syntax
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Book.MatrixPacketOperations
import Mathlib.Algebra.BigOperators.Pi

/-!
# Book patches

Start with how to assign binary addresses. Then develop
the notion of a patch: positions for a bundle of books,
realized on an integer lattice (with a few offset lanes).
This includes rectangularity of the layout for each
individual book.
-/

open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.MemoryGeometry

open LocalizedVorticity Book

/-! ## Block addresses

A book whose addresses are tuples of unsigned binary numbers can use
them as disjoint blocks of bits of integer site coordinates, giving a
book rectangle. We'll use this for the placement of marker cells.
-/

namespace Block

variable {ι : Type}

abbrev Page (w : ι → ℕ) := ∀ i, Fin (2 ^ w i)

variable {w : ι → ℕ}

def unpack (w : ι → ℕ) : Page w ≃ ((Σ i, Fin (w i)) → Bool) :=
  (Equiv.piCongrRight (fun i => digitEquiv (w i))).trans (Equiv.piCurry (fun _ _ => Bool)).symm

/-- Bit blocks of widths `w` can be placed at offsets `d` in the target axes. -/
def Separated (w : ι → ℕ) (axis : ι → Axis) (d : ι → ℕ) : Prop :=
  ∀ i j, i ≠ j → axis i = axis j → d i + w i ≤ d j ∨ d j + w j ≤ d i

private theorem inj {axis : ι → Axis} {d : ι → ℕ} (h : Separated w axis d) :
    Function.Injective (fun ij : Σ i, Fin (w i) => (axis ij.1, d ij.1 + ij.2.val)) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ e
  obtain ⟨e₁, e₂⟩ : axis i = axis k ∧ d i + j.val = d k + l.val := Prod.mk.inj e
  by_cases hik : i = k
  · subst k
    rw [show j = l from Fin.ext (Nat.add_left_cancel e₂)]
  · exfalso
    rcases h i k hik e₁ with h' | h' <;> omega

variable [Fintype ι] {A : Type}

@[implicit_reducible]
def addr (e : A ≃ Page w) : Addr A where
  D := Σ i, Fin (w i)
  finite := inferInstance
  map := e.trans (unpack w)

/-- From such a placement, a rectangle using lane 0. -/
theorem rect (e : A ≃ Page w) (base : Site)
    {axis : ι → Axis} {d : ι → ℕ} (h : Separated w axis d) :
    @Rect A (addr e) (fun a => ⟨0, fun k => base k +
      ∑ i, if axis i = k then (2 : ℤ) ^ d i * (e a i).val else 0⟩) := by
  let := addr e
  refine ⟨0, base, ⟨_, inj h⟩, fun a => ?_⟩
  apply congrArg (Place.mk 0)
  ext k
  rw [Pi.add_apply, digits, Finset.sum_apply]
  apply congrArg (base k + ·)
  change _ = ∑ ij : Σ i, Fin (w i),
    (if digitEquiv _ (e a ij.1) ij.2 then weight (axis ij.1, d ij.1 + ij.2.val) else 0) k
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  split
  next hik =>
    conv_lhs => rw [← binary_unpack (e a i), binary, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split
    · simp [weight, hik, pow_add]
    · simp
  next hik =>
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    split
    · exact ite_eq_right hik
    · rfl

end Block

/-!
## Patching

Calculus of physical book placements across pitches, translations
and stations. Origin arbitrary, not necessarily a corner; no extents
here. Lanes can be tracked through to the terminals.
-/

open Analysis.AsymptoticField PacketExpression

/-! ### Origin arithmetic -/

/-- Read site coordinates at a given pitch. -/
def readAt (g : ℝ) (a : Site) : R3 := WithLp.toLp 2 fun i => g * a i

/-- The diagonal vector. -/
def diag3 (u : ℝ) : R3 := WithLp.toLp 2 fun _ => u

variable {g g' : ℝ}

@[simp] theorem readAt_apply (a) (i) : readAt g a i = g * a i := rfl
@[simp] theorem readAt_zero : readAt g 0 = 0 := by ext; simp
@[simp] theorem diag3_apply (u i) : diag3 u i = u := rfl
@[simp] theorem diag3_zero : diag3 0 = 0 := rfl

theorem readAt_inj (hg : 0 < g) : Function.Injective (readAt g) := by
  intro a b h
  funext i
  exact Int.cast_injective (mul_left_cancel₀ hg.ne' (congrArg (· i) h))

theorem readAt_add (a b) : readAt g (a + b) = readAt g a + readAt g b := by
  ext; simp [mul_add]

/-- Dyadic pitch refinement (finer first). -/
def Finer (g g' : ℝ) := ∃ n : ℕ, g' = g * 2 ^ n

/-- An origin shift along the grid. -/
def Aligned (g : ℝ) (v : R3) := ∃ a, v = readAt g a

theorem Finer.dyad (h : Dyad (g' / g)) (hle : g ≤ g') (hg : 0 < g) : Finer g g' := by
  obtain ⟨n, hn⟩ := h.bits ((one_le_div hg).mpr hle)
  exact ⟨n, by rw [← hn, mul_div_cancel₀ _ hg.ne']⟩

namespace Aligned

variable {x y : R3}

theorem zero : Aligned g 0 := ⟨0, readAt_zero.symm⟩

theorem add (hx : Aligned g x) (hy : Aligned g y) : Aligned g (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨_, (readAt_add a b).symm⟩

theorem neg (hx : Aligned g x) : Aligned g (-x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, by ext; simp⟩

theorem axis (h : Finer g g') (i) : Aligned g (g' • unitVec i) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨fun j => if j = i then 2 ^ n else 0, ?_⟩
  ext j; by_cases hj : j = i <;> simp [hj]

theorem diagonal (h : Finer g g') : Aligned g (diag3 g') := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨fun _ => 2 ^ n, by ext; simp⟩

theorem nsmul (hx : Aligned g x) (n : ℕ) : Aligned g ((n : ℝ) • x) := by
  induction n with
  | zero => simpa using (zero (g := g))
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul]; exact ih.add hx

end Aligned

/-! ### Rectangles after refinement -/

section

def grow (n : ℕ) (a : Site) := (2 ^ n : ℤ) • a

theorem readAt_grow (n a) : readAt g (grow n a) = readAt (g * 2 ^ n) a := by
  ext
  simp [grow, mul_assoc]

theorem Aligned.finer (h : Finer g g') {x} (hx : Aligned g' x) : Aligned g x := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨a, rfl⟩ := hx
  exact ⟨_, (readAt_grow n a).symm⟩

variable {A : Type} [Addr A] {p : A → Place}

private theorem rect_grow (h : Rect p) (n) :
    Rect (fun i => { p i with site := grow n (p i).site }) := by
  obtain ⟨l, b, e, hp⟩ := h
  let s : Axis × ℕ ↪ Axis × ℕ := .prodMap (.refl _) ⟨(n + ·), add_right_injective _⟩
  have hw a : grow n (weight a) = weight (s a) := by
    funext i
    change 2 ^ n * (if a.1 = i then _ else _) = if a.1 = i then 2 ^ (n + a.2) else 0
    split
    · rw [pow_add]
    · rw [mul_zero]
  refine ⟨l, grow n b, e.trans s, fun i => ?_⟩
  have hd : grow n (digits e i) = digits (e.trans s) i := by
    unfold grow digits
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split
    · exact hw _
    · rw [smul_zero]
  dsimp only
  rw [hp, ← hd]
  simp [grow, smul_add]

theorem rect_shift (h : Rect p) (a) :
    Rect (fun i => { p i with site := a + (p i).site }) := by
  obtain ⟨l, b, e, hp⟩ := h
  exact ⟨l, a + b, e, fun i => by simp [hp, add_assoc]⟩

private theorem rect_relane (h : Rect p) (k) :
    Rect (fun i => ⟨k, (p i).site⟩) := by
  obtain ⟨_, b, e, hp⟩ := h
  exact ⟨k, b, e, fun i => by simp [hp]⟩

end

/-! ### Bundle of translated rectangles -/

structure Grid where
  pitch : ℝ
  step : ℝ

def Grid.offset (G : Grid) (k : ℕ) := diag3 (G.step * k)

@[simp] theorem Grid.offset_zero (G : Grid) : G.offset 0 = 0 := by simp [Grid.offset]

variable {X Y : Type}

/-- A bundle placed on a lattice with a few offset lanes.
Each book is rectangular; no collisions within a lane. -/
structure Patched (G : Grid) (z : R3) (F : Bundle X) (lane : X → ℕ)
    (x : X → R3) : Prop where
  layout : ∃ s : X → Site,
    F.Rects (fun i => ⟨lane i, s i⟩) ∧
      ∀ i, x i = z + (readAt G.pitch (s i) + G.offset (lane i))
  inj {i j} : lane i = lane j → x i = x j → i = j
  small i : lane i ≤ 4

/-- Without lanes; convenient for changing pitch or scale. -/
abbrev Woven (g : ℝ) (z : R3) (F : Bundle X) :=
  Patched ⟨g, 0⟩ z F (fun _ => 0)

variable {G : Grid} {z z' : R3} {F : Bundle X} {lane : X → ℕ} {x x' : X → R3}

namespace Patched

/-- Shift the origin without changing the placement. -/
theorem recenter (h : Patched G z F lane x) (ha : Aligned G.pitch (z - z')) :
    Patched G z' F lane x := by
  obtain ⟨s, hr, hx⟩ := h.layout
  obtain ⟨a, ha⟩ := ha
  refine ⟨⟨fun i => a + s i, fun b => rect_shift (hr b) a, fun i => ?_⟩, h.inj, h.small⟩
  rw [hx, readAt_add, ← ha]
  abel

/-- Join bundles, given noncollision in any lane shared. -/
theorem join {F' : Bundle Y} {l : X ⊕ Y → ℕ} {p : X ⊕ Y → R3}
    (h : Patched G z F (l ∘ Sum.inl) (p ∘ Sum.inl))
    (h' : Patched G z F' (l ∘ Sum.inr) (p ∘ Sum.inr))
    (disj : ∀ i j, l (.inl i) = l (.inr j) → p (.inl i) ≠ p (.inr j)) :
    Patched G z (F.sum F') l p where
  layout := by
    obtain ⟨s, hr, hx⟩ := h.layout
    obtain ⟨t, hr', hx'⟩ := h'.layout
    refine ⟨Sum.elim s t, Bundle.rects_sum.mpr ⟨hr, hr'⟩, ?_⟩
    rintro (i | i)
    · exact hx i
    · exact hx' i
  inj := by
    rintro (i | i) (j | j) hl he
    · exact congrArg Sum.inl (h.inj hl he)
    · exact (disj i j hl he).elim
    · exact (disj j i hl.symm he.symm).elim
    · exact congrArg Sum.inr (h'.inj hl he)
  small := by
    rintro (i | i)
    · exact h.small i
    · exact h'.small i

end Patched

namespace Woven

theorem injective (h : Woven g z F x) : Function.Injective x := fun _ _ => h.inj rfl

theorem slots (h : Woven g z F x) :
    ∃ s : X → Site, F.Rects (fun i => ⟨0, s i⟩) ∧ ∀ i, x i = z + readAt g (s i) := by
  simpa using h.layout

theorem of_slots (inj : Function.Injective x) (s : X → Site) (hr : F.Rects (fun i => ⟨0, s i⟩))
    (hx : ∀ i, x i = z + readAt g (s i)) : Woven g z F x where
  inj _ h := inj h
  layout := ⟨s, hr, fun i => by rw [Grid.offset_zero, add_zero]; exact hx i⟩
  small _ := by decide

theorem finer (hf : Finer g g') (h : Woven g' z F x) : Woven g z F x := by
  obtain ⟨n, rfl⟩ := hf
  obtain ⟨s, hr, hx⟩ := h.slots
  exact of_slots h.injective (fun i => grow n (s i)) (fun b => rect_grow (hr b) n)
    fun i => by rw [hx, readAt_grow]

theorem stretch (h : Woven g z F x) {c : ℝ} (hc : 0 < c)
    (he : ∀ i, x' i - z' = c • (x i - z)) :
    Woven (c * g) z' F x' := by
  obtain ⟨s, hr, hx⟩ := h.slots
  refine of_slots ?_ s hr ?_
  · intro i j hij
    apply h.injective
    apply sub_left_inj (a := z) |>.mp
    apply smul_right_injective _ hc.ne'
    dsimp only
    rw [← he, ← he, hij]
  · intro i
    rw [← sub_eq_iff_eq_add', he, hx, add_sub_cancel_left]
    ext
    simp [mul_assoc]

theorem shift (h : Woven g z F x) (he : ∀ i, x' i - z' = x i - z) :
    Woven g z' F x' := by
  simpa [one_mul] using h.stretch (x' := x') (z' := z') one_pos (by simpa using he)

theorem assign {k} (h : Woven G.pitch (z + G.offset k) F x) (hk : k ≤ 4) :
    Patched G z F (fun _ => k) x where
  layout := by
    obtain ⟨s, hr, hx⟩ := h.slots
    refine ⟨s, fun b => rect_relane (hr b) _, fun i => ?_⟩
    rw [hx, add_assoc, add_comm (G.offset _)]
  inj _ e := h.injective e
  small _ := hk

theorem patch (h : Woven G.pitch z F x) : Patched G z F (fun _ => 0) x :=
  assign (by rw [Grid.offset_zero, add_zero]; exact h) (by decide)

theorem base {A : Alf} {x : A → R3} (hg : 0 < g) (s : A → Site)
    (hr : Rect (fun i => ⟨0, s i⟩))
    (hx : ∀ i, x i = z + readAt g (s i)) :
    Woven g z (.singleton A) x := by
  refine of_slots ?_ s (fun _ => hr) hx
  intro i j hij
  rw [hx, hx] at hij
  exact hr.injective (congrArg (Place.mk 0) (readAt_inj hg (add_left_cancel hij)))

section Cut

variable {F' : Bundle Y} {p : X ⊕ Y → R3}

theorem inl (h : Woven g z (F.sum F') p) : Woven g z F (p ∘ Sum.inl) := by
  obtain ⟨s, hr, hx⟩ := h.slots
  exact of_slots (h.injective.comp Sum.inl_injective) (s ∘ Sum.inl)
    (Bundle.rects_sum.mp hr).1 fun _ => hx _

theorem inr (h : Woven g z (F.sum F') p) : Woven g z F' (p ∘ Sum.inr) := by
  obtain ⟨s, hr, hx⟩ := h.slots
  exact of_slots (h.injective.comp Sum.inr_injective) (s ∘ Sum.inr)
    (Bundle.rects_sum.mp hr).2 fun _ => hx _

end Cut

section

variable {I : Type} [Fintype I] {U : I → Type}
  {F : (i : I) → Bundle (U i)} {p : Sigma U → R3}

theorem choice (h : ∀ i, Woven g z (F i) (p ∘ Sigma.mk i)) (hinj : Function.Injective p) :
    Woven g z (.choice F) p := by
  choose s hr hx using fun i => (h i).slots
  exact of_slots hinj (fun i => s i.1 i.2) (Bundle.rects_choice.mpr hr) fun i => hx _ _

theorem branch (h : Woven g z (.choice F) p) (i : I) :
    Woven g z (F i) (p ∘ Sigma.mk i) := by
  obtain ⟨s, hr, hx⟩ := h.slots
  exact of_slots (h.injective.comp sigma_mk_injective) (s ∘ Sigma.mk i)
    (Bundle.rects_choice.mp hr _) fun _ => hx _

end

end Woven

/-- Lane assignment 1–3 (e.g., for the sign books). -/
def color {X : Type} (i : Fin 3 × X) := i.1.val + 1

theorem Patched.triple {A : Alf} {p : Fin 3 × A → R3}
    (h : ∀ i : Fin 3, Woven G.pitch (z + G.offset (i.val + 1)) (.singleton A) (p ∘ Prod.mk i)) :
    Patched G z (.repeatBook (Fin 3) A) color p where
  layout := by
    choose s hr hx using fun i => ((h i).assign (by omega)).layout
    exact ⟨fun i => s i.1 i.2, fun i => hr i (), fun i => hx i.1 i.2⟩
  inj := by
    rintro ⟨i, x⟩ ⟨j, y⟩ he hxy
    have : i = j := Fin.ext (Nat.add_right_cancel he)
    subst j
    exact congrArg _ ((h i).injective hxy)
  small i := by unfold color; omega

end StableCascade.MemoryGeometry

end

end OAI.MathematicalPhysics.NavierStokes
