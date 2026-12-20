module

public import OAI.NumberTheory.BSD.C02.Assembly.Diorama
public import OAI.NumberTheory.BSD.C02.Assign.RowWeb
public import OAI.NumberTheory.BSD.C02.Compare.Bench

/-!
# Local recording specification

Geometry required of approximations in a single local sample.
Rescaling convention: all distances in the sample scaled **up** by the actual
gear to go from reference to sample, i.e., sample = gear × reference (the
gear can itself be small). Arguments to `Lineage`, `Answer` are paths in
**reference** time (temperature): they should be evaluated in sample time
`gear * t`.

We ask for centering by vanishing length. The transfer will use orthogonality
on samples to confirm centering in the sense of `OAI.NumberTheory.HeckeWeil.G.Center`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Sample
open HeckeWeil AR Ent

variable {Site : Type} {C : Catalog Site}

variable (B : Bench) (W : RowWeb Time C)
local notation "lab" => B.grid.label (s := B.size)
section
variable {A D : Reg B.size.ent}

/-- Act by an entropy gate on a product. -/
def pairIso (g : Gate (A ×ₑ D) (A ×ₑ D)) :
    Row.Iso (lab A * lab D) (lab A * lab D) :=
  (B.grid.zip A D).trans ((B.grid.map g).trans (B.grid.zip A D).symm)

/-- Emit by invariance. -/
def Emits (x : W 1 (lab A)) (f : Value A D) (y : W 1 (lab D)) : Prop :=
  W.reindex (pairIso B (Gate.shear f)) (W.ltensor x y) = W.ltensor x y

/-- Shot displacement in a sample. Spectator with arbitrary rack and row. -/
def readout {R : Rack C} {E : Row Time}
    (g : Gate (A ×ₑ D) (A ×ₑ D)) (x : W R (E * lab A)) (y : W 1 (lab D)) : ℝ :=
  let z := W.reindex (Row.prodAssoc E (lab A) (lab D)) (W.ten x y)
  dist z (W.reindex (.prod (.refl E) (pairIso B g)) z)

abbrev Line := (A : Reg B.size.ent) → ℝ → W 1 (lab A)

end

structure Lineage (l : Gear) (Z : Line B W) : Prop where
  zero (A) : Z A 0 = 0
  center (A) {t : ℝ} : 0 ≤ t → len (Z A t) = 0
  speed (A) {t u : ℝ} : 0 ≤ t → 0 ≤ u →
    dist (Z A t) (Z A u) ^ 2 = (l : ℝ)^2 * ((t - u)^2 * Reg.rate A)
  act {A D} (g : Gate A D) {t : ℝ} : 0 ≤ t →
    W.reindex (B.grid.map g) (Z A t) = Z D t
  ten (A D) {t : ℝ} : 0 ≤ t →
    W.reindex (B.grid.zip A D) (W.ltensor (Z A t) (Z D t)) = Z (A ×ₑ D) t
  ctrl {A D : Reg B.size.ent} (f : ∀ i, A i → (D i ≃ D i)) {t u : ℝ} :
    0 ≤ u → u ≤ t →
      W.reindex (pairIso B (Gate.ctrl (A := A) (B := D) (C := D) f))
        (W.ltensor (Z A t) (Z D u)) = W.ltensor (Z A t) (Z D u)
  ea {A D J : Reg B.size.ent} {R : Rack C} {E : Row Time}
      (x : W R (E * lab A)) (f : Value A D)
      (p : ∀ i, D i → (J i ≃ J i)) {t : ℝ} : 0 ≤ t →
    readout B W (Gate.ctrl (fun i a => p i (f i a))) x (Z J t) ≤
      16 * readout B W (Gate.shear f) x (Z D t)

abbrev Picture (d : Diorama B.size.ent) :=
  (i : d.I) → d.Pt i → W 1 (lab (d.lab i))

structure Accurate (l : Gear) (Z : Line B W)
    {d : Diorama B.size.ent} (a : Picture B W d) : Prop where
  center (i) (x) : len (a i x) = 0
  dist_sq {i} (x y : d.Pt i) :
    dist (a i x) (a i y) ^ 2 = (l : ℝ)^2 * d.sq x y
  anchor (i) {t : ℝ} : 0 ≤ t → a i (d.anc i t) = Z (d.lab i) t
  shear {i j} {x : d.Pt i} {y : d.Pt j} {f} :
    d.shear x y f → Emits B W (a i x) f (a j y)

structure Answer (l : Gear) {d : B.F.Pl → Diorama B.size.ent}
    (r : Request d) (v : B.V) (a : Picture B W (d v))
    (X : ℝ → W 1 (lab r.lab)) : Prop where
  center {t : ℝ} : 0 < t → len (X t) = 0
  size_sq {t : ℝ} : 0 < t → size (X t) ^ 2 ≤ (l : ℝ)^2 * (t^2 * r.mass)
  lower {t : ℝ} : 0 < t → Emits B W (X t) (Value.id _) 0
  emits {t : ℝ} (ht : 0 < t) (i y f) (hy : r.tests v t i y f) :
    Emits B W (X t) f (a i y)

end OAI.NumberTheory.BSD.C02.Sample
