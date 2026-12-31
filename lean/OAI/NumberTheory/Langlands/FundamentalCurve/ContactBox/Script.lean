module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage
public import OAI.Combinatorics.Langlands.LatExpr

/-!
# Syntax for stage expressions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Combinatorics.Langlands


/-- Generators and bounds. -/
inductive Key (K : Type) [TopologicalSpace K] [MeasurableSpace K] (I C : Type) where
  | bot
  | top
  | lit (g : Seed K I C)

/-- Expression in generators and bounds. -/
abbrev Script (K : Type) [TopologicalSpace K] [MeasurableSpace K] (I C : Type) :=
  LatExpr (Key K I C)

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] {I C : Type}

namespace Script

open LatExpr

def bot : Script K I C := leaf .bot
def top : Script K I C := leaf .top
def lit (g : Seed K I C) : Script K I C := leaf (.lit g)
def axis (i : I) (t : ℝ) : Script K I C := lit (.axis i t)
def rail (c : C) (p : Bool) (a : ℝ) : Script K I C := lit (.rail c p a)
def packet (i : I) (c : C) (A : Light K) : Script K I C := lit (.packet i c A)

inductive In (s : Set I) (t : Set C) : Script K I C → Prop
  | bot : In s t bot
  | top : In s t top
  | lit {g} (h : Seed.In s t g) : In s t (lit g)
  | sup {x y} (hx : In s t x) (hy : In s t y) : In s t (x ⊔ y)
  | inf {x y} (hx : In s t x) (hy : In s t y) : In s t (x ⊓ y)

lemma full (x : Script K I C) : In Set.univ Set.univ x := by
  induction x with
  | leaf a =>
    cases a with
    | bot => exact .bot
    | top => exact .top
    | lit g => exact .lit (by cases g <;> simp [Seed.In])
  | sup _ _ h k => exact h.sup k
  | inf _ _ h k => exact h.inf k

end Script

namespace Stage

variable (X : Stage K I C)

def key : Key K I C → X.L
  | .bot => ⊥
  | .top => ⊤
  | .lit g => X.lit g

def read (x : Script K I C) := x.eval X.key

def score (x : Script K I C) := rk (X.read x)

lemma gap_read (x y) : gap (X.read x) (X.read y) = X.score x - X.score (x ⊓ y) := rfl

lemma built_read {s t} {x : Script K I C} (h : x.In s t) : X.Built s t (X.read x) := by
  induction h with
  | bot => exact .bot
  | top => exact .top
  | lit h => exact .lit h
  | sup _ _ h k => exact h.sup k
  | inf _ _ h k => exact h.inf k

lemma Built.script {X : Stage K I C} {s t} {x} (h : X.Built s t x) :
    ∃ a : Script K I C, a.In s t ∧ X.read a = x := by
  induction h with
  | bot => exact ⟨_,.bot,rfl⟩
  | top => exact ⟨_,.top,rfl⟩
  | lit h => exact ⟨_,.lit h,rfl⟩
  | sup _ _ a b =>
    obtain ⟨_,h,rfl⟩ := a
    obtain ⟨_,k,rfl⟩ := b
    exact ⟨_,h.sup k,rfl⟩
  | inf _ _ a b =>
    obtain ⟨_,h,rfl⟩ := a
    obtain ⟨_,k,rfl⟩ := b
    exact ⟨_,h.inf k,rfl⟩

lemma small_iff : X.Small ↔ Function.Surjective X.read := by
  constructor
  · intro h x
    obtain ⟨a,_,e⟩ := (h x).script
    exact ⟨_,e⟩
  · intro h x
    obtain ⟨a,rfl⟩ := h x
    exact X.built_read a.full

theorem read_map {M : Type*} [Lattice M] (f : LatticeHom X.L M) (x) :
    f (X.read x) = x.eval (f ∘ X.key) := by
  unfold read
  induction x <;> simp [*]

variable {X} {J D : Type} {Y : Stage K J D}

/-- Matching letter substitution realized on a small stage. -/
lemma Small.realize (h : X.Small)
    {M : Type*} [Lattice M] [Ranked M] (w : Key K I C → M)
    (ok : ∀ x y, X.read x ≤ X.read y → gap (x.eval w) (y.eval w) ≤ 0) :
    ∃ f : LatticeHom X.L M, ∀ x, f (X.read x) = x.eval w := by
  have sur := X.small_iff.mp h
  choose a ha using X.small_iff.mp h
  let g u := (a u).eval w
  have e (x) : g (X.read x) = x.eval w :=
    le_antisymm (gap_nonpos.mp (ok _ _ (ha _).le)) (gap_nonpos.mp (ok _ _ (ha _).ge))
  refine ⟨{ toFun := g, map_sup' := ?_, map_inf' := ?_ },e⟩ <;> intro u v <;>
    obtain ⟨x,rfl⟩ := sur u <;>
    obtain ⟨y,rfl⟩ := sur v <;> rw [e x,e y]
  · exact e (x ⊔ y)
  · exact e (x ⊓ y)

lemma Small.extension (h : X.Small) {Y : Stage K I C} (eq : ∀ x, X.score x = Y.score x) :
    Nonempty (X.Extension Y) := by
  obtain ⟨f,hf⟩ := h.realize Y.key (by
    intro x y le
    change gap (Y.read x) (Y.read y) ≤ 0
    rw [gap_read, ← eq, ← eq, ← gap_read]
    exact gap_nonpos.mpr le)
  refine ⟨⟨{ f with map_bot' := hf .bot, map_top' := hf .top },
    ?_,fun g => hf (.lit g)⟩⟩
  rintro x
  obtain ⟨a,rfl⟩ := X.small_iff.mp h x
  change rk (f _) = X.score a
  rw [hf, eq]; rfl

section
variable [Group K] [BorelSpace K] [IsTopologicalGroup K]

def padKey (f : I ↪ J) (g : C ↪ D) (a : I → TimeGroup K) :
    Key K I C → Key K J D
  | .top => .top
  | .bot => .bot
  | .lit k => .lit (k.byPad f g a)

def PadScores (X : Stage K I C) (Y : Stage K J D) (f : I ↪ J) (g : C ↪ D)
    (a : I → TimeGroup K) :=
  ∀ x, X.score x = Y.score (x.map (padKey f g a))

lemma Pad.scores {f g a} (p : X.Pad Y f g a) : X.PadScores Y f g a := by
  have e : p.map ∘ X.key = Y.key ∘ padKey f g a := by
    funext k
    cases k with
    | bot => exact map_bot p.map
    | top => exact map_top p.map
    | lit k => exact p.lit k
  intro x
  rw [score,← p.rank,score]
  change rk (p.map.toLatticeHom _) = _
  rw [read_map]
  change rk (x.eval (p.map ∘ X.key)) = _
  rw [e,read,LatExpr.eval_map];rfl

lemma Small.pad (h : X.Small) {f g a} (eq : X.PadScores Y f g a) :
    Nonempty (X.Pad Y f g a) := by
  have e (x : Script K I C) : rk (x.eval (Y.key ∘ padKey f g a)) = X.score x := by
    rw [eq,score,read,LatExpr.eval_map];rfl
  obtain ⟨p,hp⟩ := h.realize (Y.key ∘ padKey f g a) (by
    intro x y le
    rw [gap,e]
    change _ - rk ((x ⊓ y).eval _) ≤ _
    rw [e, ← gap_read]; exact gap_nonpos.mpr le)
  refine ⟨⟨{ p with map_bot' := hp .bot, map_top' := hp .top },
    ?_, fun k => hp (.lit k)⟩⟩
  intro x
  obtain ⟨x,rfl⟩ := X.small_iff.mp h x
  change rk (p _) = _
  rw [hp,e]; rfl

end

variable {u w : Shape I}

def sliceKey (R : u.Slice w) : Key K I C → Script K I C
  | .bot => .axis R.i R.a
  | .top => .axis R.i R.b
  | .lit k => Script.axis R.i R.a ⊔ (Script.lit (k.bySlice R) ⊓ Script.axis R.i R.b)

variable [Fintype I]

def SliceScores (X Y : Stage K I C) (R : u.Slice w) :=
  ∀ x y : Script K I C,
    w.vol * gap (Y.read (x.eval (sliceKey R))) (Y.read (y.eval (sliceKey R))) =
      u.vol * gap (X.read x) (X.read y)

lemma Slice.scores {R : u.Slice w} {Y} (p : X.Slice Y R) : X.SliceScores Y R := by
  have e : p.map ∘ X.key = Y.read ∘ sliceKey R := by
    funext k
    cases k with
    | bot => exact p.bot
    | top => exact p.top
    | lit k => exact (p.lit k).trans (by rw [p.bot,p.top];rfl)
  intro x y
  rw [← p.gaps,read_map,read_map,e]
  simp only [read, LatExpr.eval_eval]; rfl

lemma Small.slice (h : X.Small) {Y} {R : u.Slice w} (eq : X.SliceScores Y R) :
    Nonempty (X.Slice Y R) := by
  have e (x y : Script K I C) :
      w.vol * gap (x.eval (Y.read ∘ sliceKey R)) (y.eval (Y.read ∘ sliceKey R)) =
        u.vol * gap (X.read x) (X.read y) := by
    rw [← eq]
    simp only [read, LatExpr.eval_eval]; rfl
  obtain ⟨p,hp⟩ := h.realize (Y.read ∘ sliceKey R) (by
    intro x y le
    exact le_of_eq (mul_left_cancel₀ w.vol_pos.ne' (by rw [e,gap_eq_zero.mpr le]; ring)))
  have b : p ⊥ = Y.axis R.i R.a := hp .bot
  have t : p ⊤ = Y.axis R.i R.b := hp .top
  refine ⟨⟨p,?_,b,t,fun g => by rw [b,t]; exact hp (.lit g)⟩⟩
  intro x y
  obtain ⟨_,rfl⟩ := X.small_iff.mp h x
  obtain ⟨_,rfl⟩ := X.small_iff.mp h y
  rw [hp,hp,e]

end Stage

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
