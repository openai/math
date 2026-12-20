module

public import OAI.NumberTheory.BSD.C04.PlaceEnv
public import OAI.NumberTheory.BSD.C04.Slot.Defs
public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Flags.Simple

@[expose] public section

noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C14

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}

/-- The loom. Raw data; assumptions in `Loom.OK`. -/
structure Loom (V : PlaceEnv A pr) (p r : pr) extends RDiag A pr

namespace Loom

variable {V : PlaceEnv A pr} {p r : pr} (X : Loom V p r) {B C : Box}

/-- Generic cuts of a slot in a fixed frame (width 0). -/
abbrev Core (B : Box) := (X.slot B 0).DCut

open Classical in
/-- Transport on generic slots from width `x` to width `y`, using r-radix. -/
def walk (B : Box) (x y : ℝ) : (X.slot B y).fiber ⟶ₒ (X.slot B x).fiber :=
  if h : y ≤ x then (X.srad B r h).fiber
  else
    let f := (X.srad B r (le_of_not_ge h)).fiber
    if hf : Function.Bijective f then (Iso.mk f hf).symm.hom else 0

/-- Realize at width `w` a generic cut written in the fixed frame. -/
def read (B : Box) (w : ℝ) (U : X.Core B) : (X.slot B w).DCut :=
  (X.walk B 0 w).dmap U

/-- Restrict a generic cut to a subbox (pullback by the inclusion). -/
def rest (h : C ≤ B) (U : X.Core B) : X.Core C :=
  (X.res h 0).fiber.dcomap U

/-- The generic cut contributed by a subbox. -/
def part (h : C ≤ B) : X.Core B := (X.res h 0).fiber.drange

/-- Cost at width `w`, for rational cuts. -/
def fee (B : Box) (w : ℝ) (U : X.Core B) : ℝ :=
  (X.slot B w).fee (X.read B w U)

/-- Rate (for stable cuts). -/
def rate (U : X.Core B) : ℝ := X.fee B 1 U - X.fee B 0 U

/-- Invariance between widths also using p-radix. -/
structure Invariant (U : X.Core B) : Prop where
  transport {x y : ℝ} (h : x ≤ y) :
    (X.srad B p h).fiber.dmap (X.read B y U) = X.read B x U

/-- A rational generic cut invariant between widths also using p-radix. -/
structure Stable (U : X.Core B) : Prop extends X.Invariant U where
  dgood : (X.slot B 0).DGood U

/-- Binary subdivision along a band. Designed to work on all subbands
without needing to specify a complementary partition. -/
structure Divide (B C D : Box) : Prop where
  le_left : C ≤ B
  le_right : D ≤ B
  h_left : C.h = B.h
  h_right : D.h = B.h
  lo : C.band.lo = B.band.lo
  hi : D.band.hi = B.band.hi
  seam : C.band.hi = D.band.lo

/-- Invariant and splitting over band subdivisions.
Just demand binary subdivisions of the band itself. -/
structure Fixed (U : X.Core B) : Prop extends X.Invariant U where
  divide {C D : Box} (d : Divide B C D) :
    U ⊓ X.part d.le_left ⊔ U ⊓ X.part d.le_right = U

structure Split (U : X.Core B) : Prop extends X.Stable U, X.Fixed U

/-- A cut system. -/
abbrev Cuts := ∀ B, X.Core B

/-- Cheap in the low-frequency limit at box-mass width. -/
def Cheap (u : X.Cuts) : Prop :=
  ∀ B : Box, Tendsto (fun t => X.fee (B.shift t) (B.shift t).m (u _)) atBot (𝓝 0)

/-- Specialize a generic slot cut (raw reduction). -/
def red (q : pr) (t : ℝ) (B : Box) (w : ℝ) (U : X.Core B) :
    ((V.place q).R t (X.slot B w)).DCut :=
  toDual ((V.place q).spec t _ (ofDual (X.read B w U)))

/-- Image in the tape after specialization. -/
def redImage (q : pr) (t : ℝ) (B : Box) (w : ℝ) (U : X.Core B) :
    ((V.place q).R t (X.tape w)).DCut :=
  ((X.eval B w).red (V.place q) t).dmap (X.red q t B w U)

/-- A good system of cuts on all slots with common fraction `σ`. -/
structure Good (u : X.Cuts) (σ : ℝ) : Prop where
  stable (B : Box) : X.Stable (u B)
  le_rest {C B : Box} (h : C ≤ B) : u C ≤ X.rest h (u B)
  len_eq (B : Box) : len (u B) = X.rho * B.m * σ
  cheap : X.Cheap u
  crossing {C B : Box} (q : pr) {t : ℝ} (ht : 0 < t) (h : CrossAt q 1 t B C) (w : ℝ) :
    X.redImage q t C w (u C) ≤ X.redImage q t B w (u B)

/-- A slot flag system. -/
abbrev Flags := ∀ B, F (X.Core B)

/-- A level set. -/
def level (f : X.Flags) (s : ℝ) : X.Cuts := fun B => cut (f B) s

/-- A good flag system. -/
structure GoodFlag (f : X.Flags) : Prop where
  simple (B : Box) : Simple (f B)
  good (s : ℝ) : ∃ σ, X.Good (X.level f s) σ

/-- Mean score. -/
def mean (f : X.Flags) : ℝ := len (f default) / (X.rho * (default : Box).m)

/-- Fraction at a given level. -/
def frac (f : X.Flags) (s : ℝ) : ℝ :=
  len (X.level f s default) / (X.rho * (default : Box).m)

/-- Shift all scores. -/
def raise (f : X.Flags) (a : ℝ) : X.Flags := fun B => shift (f B) a

/-- Every slot score ≤ a. -/
def Below (f : X.Flags) (a : ℝ) : Prop := ∀ B, f B ≤ anchor a

/-- Every slot score ≥ a. -/
def Above (f : X.Flags) (a : ℝ) : Prop := ∀ B, anchor a ≤ f B

/-- Data of a sector construction, to produce good flag systems. A decomposition
of each generic slot into cells of equal length, grouped by key into sectors.
Sectorwise the score's upper level sets must be good cut systems. -/
structure Sector (ι κ : Type*) where
  key : ι → κ
  cell (B : Box) : ι → X.Core B
  score : ι → ℝ

namespace Sector

variable {X} {ι κ : Type*} (S : X.Sector ι κ)

/-- Whole-sector cut. -/
def block (k : κ) (B : Box) : X.Core B := ⨆ i, ⨆ (_ : S.key i = k), S.cell B i

/-- Upper score slice of a sector. -/
def slice (k : κ) (s : ℝ) : X.Cuts :=
  fun B => ⨆ i, ⨆ (_ : S.key i = k), ⨆ (_ : s ≤ S.score i), S.cell B i

/-- Sector conditions. We require whole sectors still to span after specialization;
this condition will let us verify exact crossings of the systems we produce. -/
structure OK [Fintype ι] [Fintype κ] : Prop where
  span (B : Box) : (⨆ i, S.cell B i) = ⊤
  len_eq (B : Box) (i : ι) : len (S.cell B i) = X.rho * B.m / Fintype.card ι
  center : ∑ i, S.score i = 0
  good (k : κ) (s : ℝ) : ∃ σ, X.Good (S.slice k s) σ
  span_red (q : pr) {t : ℝ} (ht : 0 < t) (B : Box) (w : ℝ) :
    Finset.univ.sup (fun k => X.red q t B w (S.block k B)) = ⊤

end Sector

/-- `H` is a solution to the reception problem for `f` at width `w`. It is
a neutral tape cut. At any positive level `s`, on any slot, on any p-interval,
its specialization receives from the specialized level cut the kernel of
the p-radix deleting `s`. Here we phrase reception directly in terms of raw
reduction. -/
structure Receives (f : X.Flags) (w : ℝ) (H : (X.tape w).DCut) : Prop where
  clear : (X.tape w).DClear H
  recv (B : Box) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ((X.eval B w).red (V.place p) t).dmap (X.red p t B w (X.level f s B) ⊓
      ((X.srad B p (sub_le_self w hs.le)).red (V.place p) t).dker)
    ≤ toDual ((V.place p).spec t (X.tape w) (ofDual H))

/-- Early cut. -/
def early (f : X.Flags) (w : ℝ) : (X.tape w).DCut :=
  sInf {H | X.Receives f w H}

section Flag

variable (f g : X.Flags) (a s : ℝ)

theorem level_eq (B : Box) : X.level f s B = cut (f B) s := rfl

theorem raise_eq (B : Box) : X.raise f a B = shift (f B) a := rfl

@[simp] theorem level_raise : X.level (X.raise f a) s = X.level f (s - a) := by
  ext B : 1
  rw [level_eq, raise_eq, cut_shift, level_eq]

@[simp] theorem raise_zero : X.raise f 0 = f := funext fun B => shift_zero (f B)

@[simp] theorem raise_raise : X.raise (X.raise f a) s = X.raise f (a+s) :=
  funext fun B => shift_shift (f B) _ _

@[simp] theorem above_zero : X.Above f 0 ↔ 0 ≤ f := by
  simp only [Above, anchor_zero]
  rfl

variable {X} {f g}

theorem level_mono (h : f ≤ g) : X.level f s ≤ X.level g s := fun B => cut_mono (h B) _

theorem raise_mono (h : f ≤ g) : X.raise f a ≤ X.raise g a := fun B => shift_mono a (h B)

variable {a}

theorem Above.raise (h : X.Above f a) : X.Above (X.raise f s) (a+s) :=
  fun B => (shift_anchor a s).ge.trans (shift_mono s (h B))

theorem Below.raise (h : X.Below f a) : X.Below (X.raise f s) (a+s) :=
  fun B => (shift_mono s (h B)).trans (shift_anchor a s).le

theorem Above.mono (h : X.Above f a) {b} (hba : b ≤ a) : X.Above f b :=
  fun B => (anchor_mono hba).trans (h B)

theorem Below.mono (h : X.Below f a) {b} (hab : a ≤ b) : X.Below f b :=
  fun B => (h B).trans (anchor_mono hab)

theorem GoodFlag.raise {f : X.Flags} (h : X.GoodFlag f) (a : ℝ) :
    X.GoodFlag (X.raise f a) where
  simple B := (h.simple B).shift _
  good s := by rw [level_raise]; exact h.good _

end Flag

theorem read_mono (B : Box) (w : ℝ) : Monotone (X.read B w) := (X.walk B 0 w).dmap_mono

theorem red_mono (q : pr) (t : ℝ) (B : Box) (w : ℝ) : Monotone (X.red q t B w) := by
  intro U W h
  exact (V.place q).spec_mono t (X.slot B w) (X.read_mono B w h)

theorem Receives.minimal {X : Loom V p r} {f : X.Flags} {w : ℝ} {H : (X.tape w).DCut}
    (h : X.Receives f w H) : X.early f w ≤ H :=
  sInf_le h

theorem early_mono {f g : X.Flags} (h : f ≤ g) : X.early f ≤ X.early g := by
  intro w
  refine sInf_le_sInf ?_
  intro H (d : X.Receives g w H)
  refine ⟨d.clear, ?_⟩
  intro B s t hs ht
  apply le_trans _ (d.recv B hs ht)
  exact Hom.dmap_mono _ (inf_le_inf (X.red_mono p t B w (level_mono s h B)) le_rfl)

end Loom
end OAI.NumberTheory.BSD.C14
