module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Back
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ready
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Children
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Prepared hubs (internal seam)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open OrderDual ArithmeticIntersections Toric.Axis First Mixed

variable {μ : Type} [Finite μ] {g : ℕ} {T : PlaceTower} {M : Machine (frame g) T}
  {e : μ ≃ Fin g} {a : Vec g}

/-- At the child wire: ready-level readings and local implication.
Note: cartridge is primal, so `gap` has arguments in primal order. -/
structure Ember (B : Base) [Arith.Full B.R] (k : ℕ) {V : (frame g).Width} (D : Display M e (T.K k) a V)
    (x : Hub B.R) (c : Cartridge μ x.X.Cutᵒᵈ) : Prop where
  clear {d : Dial μ} : d.Ready (T.K k) → ∀ t, x.X.d (ofDual ((c.eval d).ge t)) = 0
  rank {d : Dial μ} : d.Ready (T.K k) → ∀ t, rk ((c.eval d).ge t) =
    ((axes a).r (T.K k))⁻¹ * rk ((D.reel.eval d).ge t)
  fee {d : Dial μ} : d.Ready (T.K k) → ∀ t {f : Profile (T.K k).G}, f.Step →
    gap ((c.eval d).ge t) (toDual (x.slot (T.K k) f)) =
      ((axes a).r (T.K k))⁻¹ * gap ((D.reel.eval d).ge t) (toDual (M.slot (T.K k) (axes a) V f))
  flash {d : Dial μ} : d.Ready (T.K k) → ∀ t {f : Profile (T.K k).G}, f.Step →
    ∀ v {H h : ℝ}, 0 < h → h ≤ H →
    M.sp k v (M.slot (T.K k) (axes a) V f) 0 H ≤
      M.sp k v (ofDual ((D.reel.eval d).ge t)) 0 H →
    (B.pal (T.K k)).sp v 0 h x.X (x.slot (T.K k) ((1-h/H).toNNReal • f)) ≤
      (B.pal (T.K k)).sp v 0 h x.X (ofDual ((c.eval d).ge t))

/-- Prepared hubs at all widths. -/
structure Hearth (B : Base) [Arith.Full B.R] (M : Machine (frame g) T) (e : μ ≃ Fin g) (a : Vec g) : Prop where
  full : M.Full
  prepare (k : ℕ) (W : (frame g).Width) (hw : 0 < W.w) :
    ∃ x : Hub B.R, x.Rooted B.pal (Set.Iic (T.K k)) 1 W.w ∧
      ∀ (V : (frame g).Width), 0 < V.w → ∀ D : Display M e (T.K k) a V,
        ∀ i, Hop W.w V.w i → ∃ c, Ember B k D (x.child i) c

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
