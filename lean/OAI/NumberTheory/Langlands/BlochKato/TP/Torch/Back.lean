module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Bill
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.BTaylor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Laws

/-!
# Display: interface for the scene backend

At a positive rational axis shape on a P1 First full machine, we seek a
dial interpretation in the primal lattice. Besides literal level ranks and
anchor debit bounds, require two comparisons with the matrix tape action:
scalar lamps give pin kernels; Taylor kernels dually give site cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open ArithmeticIntersections Toric Toric.Axis First
open Filter _root_.NumberField OrderDual

variable {μ : Type} [Finite μ] {g : ℕ} {F : GField}

open Classical in
def lamp (m : (frame g).Axes) (α : ℕ → 𝓞 F) : Mat F m m :=
  fun n => Matrix.diagonal (fun _ => α n)

/-- Sequence of integers with prescribed logarithmic profile for a scalar
lamp, allowing arbitrarily small slack relative to speck. -/
def Given (q : Pin) (α : ℕ → 𝓞 F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U.f, ∀ x : PinPoint,
    cap n (sky (Pin.width q) - q) (-ε) x ≤ x.abv (F.emb (α n)) ∧
    x.abv (F.emb (α n)) ≤ cap n (sky (Pin.width q) - q) ε x

variable {T : PlaceTower}

structure Display (M : Machine (frame g) T) (e : μ ≃ Fin g)
    (F : GField) (a : Vec g) (W : (frame g).Width) where
  reel : Cartridge μ (M.Slab F (axes a) W)ᵒᵈ
  tells : reel.TellsFor U.ultra F W.w (a ∘ e) F.d
  slots (f : Profile F.G) (hf : f.Step) :
    reel.TellsAtFor U.ultra F W.w (a ∘ e) F.d (toDual (M.slot F (axes a) W f)) f.mass
  split {d : Dial μ} (hd : d.Over F) (t : ℝ) : IsComplemented ((reel.eval d).ge t)
  cleared {d : Dial μ} (hd : d.Over F) (t : ℝ) :
    M.d _ (ofDual ((reel.eval d).ge t)) = 0
  site {m : (frame g).Axes} (V : (frame g).Width)
    (h : ∀ᶠ n in U.f, Nat.card (m.ι n) ≤ Nat.card (Slot a n))
    (A : Mat F m (axes a)) (hA : Bound A (V.w - W.w))
    {i x t} (hx : (Dial.site i x).Over F) (hK : TayKernel e A i x t) :
    ofDual ((reel.site i x).ge t) = (M.gen.map (First.row V W A)).range

  pin {q : Pin} (hq : 0 < q) (hq' : q.Through F)
    {s : ℝ} (hs : 0 ≤ s)
    (V : (frame g).Width) (hV : W.w - V.w = Pin.width (s • q))
    (α : ℕ → 𝓞 F) (hα : Given (s • q) α) :
    ofDual ((reel.pin q).ge s) =
      (M.gen.map (First.row W V (lamp (axes a) α))).ker

class ScreenAPI : Prop where
  exists_display {μ : Type} [Finite μ] {g : ℕ} {T : PlaceTower}
    (M : Machine (frame g) T) (full : M.Full)
    (e : μ ≃ Fin g) (F : GField) {a : Vec g} (ha : Pos a)
    (hr : ∀ i, ∃ q : ℚ, (q : ℝ) = a i) (W : (frame g).Width) :
    Nonempty (Display M e F a W)
  exists_given (F : GField) {q : Pin} (hq : 0 ≤ q) (hq' : q.Through F) :
    ∃ α : ℕ → 𝓞 F, Given q α
  lamp_bound {g : ℕ} {F : GField} {q : Pin} (hq : 0 ≤ q)
    {α : ℕ → 𝓞 F} (h : Given q α) (m : (frame g).Axes) :
    Bound (lamp m α) (Pin.width q)

export ScreenAPI (exists_display exists_given lamp_bound)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
