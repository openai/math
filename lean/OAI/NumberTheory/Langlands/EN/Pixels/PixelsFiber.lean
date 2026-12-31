module

public import OAI.NumberTheory.Langlands.EN.PixelMap.PixelsReg
public import OAI.NumberTheory.Langlands.EN.Geo.Core.GeoCore

/-! # Evaluated geometry from regular states -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.EN.Pixels

open Lab MeasureTheory

variable {K : LabelKit} {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] {μ : Measure Ω}
  {G : Geo K} {H : Ω → Geo K} {A B : Lab K}
  (P : Pixels G μ H)

/-- The image of regular points, prior to taking closure. -/
def core (ω : Ω) : (H ω).Core where
  mem y := ∃ x, P.Reg x ∧ P.image x ω = y
  mem_zero _ := ⟨0,P.reg_zero _,P.image_zero ..⟩
  mem_push e := by
    rintro _ ⟨_,h,rfl⟩; exact ⟨_,h.push e,P.image_push e h _⟩
  mem_tens := by
    rintro _ _ _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
    exact ⟨_,h.tens k,P.image_tens h k _⟩
  mem_warm t := by
    rintro ⟨_,h,rfl⟩; exact ⟨_,h.warm t,P.image_warm h t _⟩
  mem_interp t := by
    rintro ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
    exact ⟨_,h.interp k t,P.image_interp h k t _⟩

def fiber (ω : Ω) : Geo K := (P.core ω).geo

def embed (ω : Ω) : (P.fiber ω).Embed (H ω) := (P.core ω).embed

@[simp] theorem embed_warm (ω) (x : State (P.fiber ω) A) (t) :
    P.embed ω (warm x t) = warm (P.embed ω x) t := rfl

open Classical in
def eval (ω) (x : State G A) : State (P.fiber ω) A :=
  if h : P.Reg x then (P.core ω).ofMem (x := P.image x ω) ⟨x,h,rfl⟩ else 0

theorem embed_eval (ω) {x : State G A} (hx : P.Reg x) :
    P.embed ω (P.eval ω x) = P.image x ω := by
  erw [eval, dite_eq_left hx]; rfl

theorem dense_eval (ω A) :
    Dense (P.eval ω '' {x : State G A | P.Reg x}) := by
  refine ((P.core ω).dense A).mono ?_
  rintro y ⟨x,h,hx⟩
  exact ⟨x,h,((P.embed ω).inj ..).mp ((P.embed_eval ω h).trans hx)⟩

@[simp] theorem eval_zero (ω A) : P.eval ω (0 : State G A) = 0 := by
  rw [← (P.embed ω).inj, P.embed_eval ω (P.reg_zero A), P.image_zero, Geo.Embed.map_zero]

theorem eval_push (ω) (e : Gate A B) {x} (hx : P.Reg x) :
    P.eval ω (push e x) = push e (P.eval ω x) := by
  rw [← (P.embed ω).inj, Geo.Embed.map_push, P.embed_eval ω (hx.push e),
    P.embed_eval ω hx, P.image_push e hx]

theorem eval_tens (ω) {x : State G A} {y : State G B} (hx : P.Reg x) (hy : P.Reg y) :
    P.eval ω (x ⊗ₑ y) = P.eval ω x ⊗ₑ P.eval ω y := by
  rw [← (P.embed ω).inj, Geo.Embed.map_tens, P.embed_eval ω (hx.tens hy),
    P.embed_eval ω hx, P.embed_eval ω hy, P.image_tens hx hy]

theorem eval_interp (ω) {x y : State G A} (t) (hx : P.Reg x) (hy : P.Reg y) :
    P.eval ω (interp x y t) = interp (P.eval ω x) (P.eval ω y) t := by
  rw [← (P.embed ω).inj, Geo.Embed.map_interp, P.embed_eval ω (hx.interp hy t),
    P.embed_eval ω hx, P.embed_eval ω hy, P.image_interp hx hy]

theorem eval_warm (ω) {x : State G A} (t) (hx : P.Reg x) :
    P.eval ω (warm x t) = warm (P.eval ω x) t := by
  rw [← (P.embed ω).inj, embed_warm, P.embed_eval ω (hx.warm t),
    P.embed_eval ω hx, P.image_warm hx]

theorem dist_eval (ω) {x y : State G A} (hx : P.Reg x) (hy : P.Reg y) :
    dist (P.eval ω x) (P.eval ω y) = dist (P.image x ω) (P.image y ω) := by
  rw [← (P.embed ω).dist_eq, P.embed_eval ω hx, P.embed_eval ω hy]

end OAI.NumberTheory.Langlands.EN.Pixels
