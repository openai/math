module

public import OAI.NumberTheory.BSD.C05.Grid.Diag.Basic
public import OAI.NumberTheory.BSD.C05.Grid.Raise.TestRow
public import OAI.NumberTheory.BSD.C04.Wall.Lexact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05
open ShaFiniteness Stage

/-- Input for testing a pencil or a cutting sequence. -/
inductive PTest (M : MarkAlg) (ι : Bool → Type) [∀ b, Finite (ι b)]
    (ok : DFace ι → Prop)
  | pencil (f : {f // ok f}) (a b : FLbl M ι) (h : a.Pencil b)
      (U V W R : DWidth ι) (hUV : U + a.deg = V) (hUW : U + b.deg = W)
      (hVR : V + b.deg = R) (hWR : W + a.deg = R)
  | cut (f g : {f // ok f}) (w : DWall ι) (t : ℝ) (h : f.val.Cuts g.val w t)
      (U V : DWidth ι) (hUV : U + t • w.cost = V)

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]
  {ok : DFace ι → Prop} {C : Stage} {k : C.Scalars Kalg}
variable {X Y Z : Diagram M ι ok C}

namespace PTest

@[implicit_reducible, simp] def base : PTest M ι ok → {f // ok f}
  | .pencil f .. => f
  | .cut f .. => f

@[implicit_reducible, simp] def last : PTest M ι ok → {f // ok f}
  | .pencil f .. => f
  | .cut _ g .. => g

@[implicit_reducible, simp] def width : PTest M ι ok → DWidth ι
  | .pencil _ _ _ _ U .. => U
  | .cut _ _ _ _ _ U .. => U

@[simp] def IsPencil : PTest M ι ok → Prop
  | .pencil .. => True
  | .cut .. => False

@[simp] def IsCut : PTest M ι ok → Prop
  | .pencil .. => False
  | .cut .. => True

variable (τ : PTest M ι ok)

theorem base_le_last : τ.base ≤ τ.last := by
  cases τ with
  | pencil => exact le_rfl
  | cut _ _ _ _ h => exact h.le

/-- Translate the widths. -/
def shift (T : DWidth ι) : PTest M ι ok :=
  match τ with
  | .pencil f a b h U V W R hUV hUW hVR hWR =>
    .pencil f a b h (U+T) (V+T) (W+T) (R+T)
      (by rw [add_right_comm, hUV]) (by rw [add_right_comm, hUW])
      (by rw [add_right_comm, hVR]) (by rw [add_right_comm, hWR])
  | .cut f g w t h U V hUV =>
    .cut f g w t h (U+T) (V+T) (by rw [add_right_comm, hUV])

@[simp] theorem base_shift (T) : (τ.shift T).base = τ.base := by cases τ <;> rfl
@[simp] theorem last_shift (T) : (τ.shift T).last = τ.last := by cases τ <;> rfl
@[simp] theorem width_shift (T) : (τ.shift T).width = τ.width + T := by cases τ <;> rfl

variable {ok' : DFace ι → Prop}

/-- Test also on a bigger collection of faces. -/
def incl (s : ∀ f, ok f → ok' f) : PTest M ι ok' :=
  match τ with
  | .pencil f a b h U V W R hUV hUW hVR hWR =>
    .pencil ⟨f.val, s _ f.2⟩ a b h U V W R hUV hUW hVR hWR
  | .cut f g w t h U V hUV =>
    .cut ⟨f.val, s _ f.2⟩ ⟨g.val, s _ g.2⟩ w t h U V hUV

@[simp] theorem base_incl (s : ∀ f, ok f → ok' f) :
    (τ.incl s).base = ⟨τ.base.val, s _ τ.base.2⟩ := by cases τ <;> rfl
@[simp] theorem last_incl (s : ∀ f, ok f → ok' f) :
    (τ.incl s).last = ⟨τ.last.val, s _ τ.last.2⟩ := by cases τ <;> rfl
@[simp] theorem width_incl (s : ∀ f, ok f → ok' f) :
    (τ.incl s).width = τ.width := by cases τ <;> rfl

end PTest

namespace Rep

/-- Label map at a fixed face with specified end width.
Use this instead of `op` for better definitional behavior. -/
def atMap (X : Diagram M ι ok C) (f : {f // ok f}) (a : FLbl M ι)
    {U V} (h : U + a.deg = V) :
    X.cell f U ⟶ₒ X.cell f V :=
  X.map (i := ⟨f, U⟩) (j := ⟨f, V⟩) a ⟨le_rfl, h⟩

theorem atMap_eq (X : Diagram M ι ok C) (f) (a : FLbl M ι) {U V} (h : U + a.deg = V) :
    X.atMap f a h = (X.op f a).run U V :=
  (X.op_run f a h).symm

theorem Hom.naturality_atMap (φ : X ⟶ᵣ Y) (f) (a : FLbl M ι) {U V} (h : U + a.deg = V) :
    φ.app ⟨f, V⟩ ∘ₒ X.atMap f a h = Y.atMap f a h ∘ₒ φ.app ⟨f, U⟩ :=
  φ.naturality _ _

theorem Hom.naturality_atMap_apply (φ : X ⟶ᵣ Y) (f) (a : FLbl M ι)
    {U V} (h : U + a.deg = V) (x) :
    φ.app ⟨f, V⟩ (X.atMap f a h x) = Y.atMap f a h (φ.app ⟨f, U⟩ x) :=
  DFunLike.congr_fun (φ.naturality_atMap f a h) x

end Rep

namespace PTest
variable (τ : PTest M ι ok)

/-- Evaluate. Pencil second map has sign positive on first summand. -/
@[implicit_reducible] def row (X : Diagram M ι ok C) : TestRow C :=
  match τ with
  | .pencil f a b _ U V W R hUV hUW hVR hWR =>
    ⟨X.cell f U, X.cell f V ×ₒ X.cell f W, X.cell f R,
      (X.atMap f a hUV).prod (X.atMap f b hUW),
      X.atMap f b hVR ∘ₒ Obj.fst _ _ - X.atMap f a hWR ∘ₒ Obj.snd _ _⟩
  | .cut f g w t h U V hUV =>
    ⟨X.cell f U, X.cell f V, X.cell g V,
      X.atMap f (.wall w t) (by rw [FLbl.deg_wall _ h.pos.le, hUV]),
      X.res h.le V⟩

theorem row_X (X : Diagram M ι ok C) :
    (τ.row X).X = X.cell τ.base τ.width := by cases τ <;> rfl

theorem row_shift (X : Diagram M ι ok C) (T) :
    τ.row (X.shift T) = (τ.shift T).row X := by cases τ <;> rfl

variable {ok' : DFace ι → Prop}

theorem row_restrictFaces (X : Diagram M ι ok' C) (s : ∀ f, ok f → ok' f) :
    τ.row (X.restrictFaces s) = (τ.incl s).row X := by cases τ <;> rfl

theorem row_pencil (X : Diagram M ι ok C) (f a b h U V W R hUV hUW hVR hWR) :
    (pencil f a b h U V W R hUV hUW hVR hWR).row X =
    ⟨_, _, _, (X.op f a).pair (X.op f b) U V W, (X.op f a).boundary (X.op f b) V W R⟩ := by
  simp only [row, Rep.atMap_eq]
  rfl

theorem row_cut (X : Diagram M ι ok C) (f g w t h U V hUV) :
    (cut f g w t h U V hUV).row X =
    ⟨_, _, _, (X.op f (.wall w t)).run U V, X.res (f := f) (g := g) h.le V⟩ := by
  simp only [row, Rep.atMap_eq]

theorem valid_pencil (X : Diagram M ι ok C) (f a b h U V W R hUV hUW hVR hWR) :
    ((pencil f a b h U V W R hUV hUW hVR hWR).row X).Valid := by
  rw [row_pencil]
  exact GOp.boundary_pair (X.op_commute f a b) hUV hUW R

theorem valid (hX : X.Rels k) : (τ.row X).Valid := by
  cases τ with
  | pencil => apply valid_pencil
  | cut f g w t h U V hUV =>
    rw [row_cut]
    change X.res (f := f) (g := g) h.le V ∘ₒ (X.op f (.wall w t)).run U V = 0
    rw [X.res_op, hX.zero g w (h.pos.trans_eq h.thick.symm) h.thick.le, Obj.Hom.zero_comp]

end PTest

namespace Rep

theorem op_lex_iff (X : Diagram M ι ok C) (f) {a b : FLbl M ι} (h : a.Pencil b) :
    (X.op f a).Lex (X.op f b) ↔
    ∀ U V W R hUV hUW hVR hWR,
      ((PTest.pencil f a b h U V W R hUV hUW hVR hWR).row X).Lex := by
  constructor
  · intro e U V W R hUV hUW hVR hWR
    rw [PTest.row_pencil]
    exact e.lexact hUV hUW hVR
  · intro e
    apply GOp.lex_iff.mpr
    intro U V W R hUV hUW hVR
    simp only [deg_op] at hUV hUW hVR
    specialize e U V W R hUV hUW hVR (by rw [← hUW, add_right_comm, hUV, hVR])
    rw [PTest.row_pencil] at e
    exact e

theorem pencils_iff_lex :
    X.Pencils ↔ ∀ τ : PTest M ι ok, τ.IsPencil → (τ.row X).Lex := by
  constructor
  · intro hX τ p
    cases τ with
    | pencil f a b h U V W R hUV hUW hVR hWR =>
      exact (X.op_lex_iff f h).mp (hX f h) U V W R hUV hUW hVR hWR
    | cut => exact False.elim p
  · intro hX f a b h
    apply (X.op_lex_iff f h).mpr
    exact fun _ _ _ _ _ _ _ _ => hX _ trivial

theorem cutting_iff_lex :
    X.Cutting ↔ ∀ τ : PTest M ι ok, τ.IsCut → (τ.row X).Lex := by
  constructor
  · intro hX τ p
    cases τ with
    | pencil => exact False.elim p
    | cut f g w t h U V hUV =>
      rw [PTest.row_cut]
      exact hX f g h hUV
  · intro hX f g w t h U V hUV
    specialize hX (.cut f g w t h U V hUV) trivial
    rw [PTest.row_cut] at hX
    exact hX

theorem reg_iff_lex :
    X.Reg k ↔ X.Rels k ∧ ∀ τ : PTest M ι ok, (τ.row X).Lex := by
  constructor
  · intro h
    refine ⟨h.rels, fun τ => ?_⟩
    cases τ with
    | pencil => exact pencils_iff_lex.mp h.pencil _ trivial
    | cut => exact cutting_iff_lex.mp h.cut _ trivial
  · rintro ⟨r, l⟩
    exact ⟨r, pencils_iff_lex.mpr fun τ _ => l τ, cutting_iff_lex.mpr fun τ _ => l τ⟩

theorem Reg.lex (h : X.Reg k) (τ : PTest M ι ok) : (τ.row X).Lex :=
  (reg_iff_lex.mp h).2 τ

end Rep

namespace PTest

/-- Map tests vertically along a diagram map. -/
def vertical (τ : PTest M ι ok) (φ : X ⟶ᵣ Y) : (τ.row X).Vert (τ.row Y) :=
  match τ with
  | .pencil f a b _ U V W R hUV hUW hVR hWR => {
      x := φ.app ⟨f, U⟩
      y := (φ.app ⟨f, V⟩).prodMap (φ.app ⟨f, W⟩)
      z := φ.app ⟨f, R⟩
      left := Obj.Hom.ext fun x =>
        Prod.ext (φ.naturality_atMap_apply f a hUV x) (φ.naturality_atMap_apply f b hUW x)
      right := Obj.Hom.ext fun y =>
        (map_sub (φ.app ⟨f, R⟩) _ _).trans (congrArg₂ (· - ·)
          (φ.naturality_atMap_apply f b hVR y.1) (φ.naturality_atMap_apply f a hWR y.2)) }
  | .cut f g w t h U V hUV => {
      x := φ.app ⟨f, U⟩
      y := φ.app ⟨f, V⟩
      z := φ.app ⟨g, V⟩
      left := φ.naturality_atMap f (.wall w t)
        (show U + _ = V by rw [FLbl.deg_wall _ h.pos.le, hUV])
      right := φ.naturality_res (f := f) (g := g) h.le V }

variable (τ : PTest M ι ok) {φ : X ⟶ᵣ Y} {ψ : Y ⟶ᵣ Z}

theorem vertical_lexact (h : φ.LExact ψ) :
    (τ.vertical φ).LExact (τ.vertical ψ) := by
  cases τ with
  | pencil f _ _ _ U V W R =>
    exact ⟨h ⟨f, U⟩, TestRow.lexact_prodMap (h ⟨f, V⟩) (h ⟨f, W⟩), h ⟨f, R⟩⟩
  | cut f g _ _ _ U V => exact ⟨h ⟨f, U⟩, h ⟨f, V⟩, h ⟨g, V⟩⟩

theorem vertical_short (h : φ.Short ψ) :
    (τ.vertical φ).Short (τ.vertical ψ) := by
  cases τ with
  | pencil f _ _ _ U V W R =>
    exact ⟨h ⟨f, U⟩, TestRow.short_prodMap (h ⟨f, V⟩) (h ⟨f, W⟩), h ⟨f, R⟩⟩
  | cut f g _ _ _ U V => exact ⟨h ⟨f, U⟩, h ⟨f, V⟩, h ⟨g, V⟩⟩

theorem vertical_y_injective (h : ∀ V, Function.Injective (φ.app ⟨τ.base, V⟩)) :
    Function.Injective (τ.vertical φ).y := by
  cases τ with
  | pencil _ _ _ _ _ V W => exact (h V).prodMap (h W)
  | cut _ _ _ _ _ _ V => exact h V

theorem vertical_iso
    (h : ∀ V, Function.Bijective (φ.app ⟨τ.base, V⟩))
    (k : ∀ V, Function.Bijective (φ.app ⟨τ.last, V⟩)) :
    (τ.vertical φ).Iso := by
  cases τ with
  | pencil _ _ _ _ U V W R => exact ⟨h U, (h V).prodMap (h W), k R⟩
  | cut _ _ _ _ _ U V => exact ⟨h U, h V, k V⟩

theorem lex_iff_of_iso (e : X ≅ᵣ Y) :
    (τ.row X).Lex ↔ (τ.row Y).Lex :=
  (τ.vertical_iso (φ := e.hom) (fun _ => (e.app _).bijective)
    (fun _ => (e.app _).bijective)).lex_iff

theorem lex_of_lexact (h : φ.LExact ψ) (hY : (τ.row Y).Lex) (hZ : (τ.row Z).Lex) :
    (τ.row X).Lex :=
  (τ.vertical_lexact h).ker_lex hY hZ

end PTest
end OAI.NumberTheory.BSD.C05
