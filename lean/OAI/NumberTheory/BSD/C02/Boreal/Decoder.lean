module
public import OAI.NumberTheory.BSD.C02.Boreal.Climate
public import OAI.NumberTheory.HeckeWeil.EN.System

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

open HeckeWeil AR G Ent

variable {s : Ent.Scale} {F : Frame} {r : Recode (frame s) F} {W : Web F}

/-- A contraction interpreting centered points as entropy states. -/
structure Readout (L : Temps r W) (G : Geo s) where
  get {A : Reg s} : W (r A) → G A
  dist_le {A} {x y : W (r A)} (hx : Center x) (hy : Center y) :
    dist (get x) (get y) ≤ dist x y
  zero (A : Reg s) : get (0 : W (r A)) = 0
  anchor (A) {t : ℝ} (ht : 0 ≤ t) : get (L A t) = AR.anchor t
  act {A B : Reg s} (g : Gate A B) {x : W (r A)} (hx : Center x) :
    get (r.map g.up ▷ᵍ x) = g.act (get x)
  ten {A B} {x : W (r A)} {y : W (r B)} (hx : Center x) (hy : Center y) :
    get (r.zip A B ▷ᵍ (x ⊗ᵍ y)) = get x ⊗ₑ get y

lemma Readout.size_le {L : Temps r W} {G} (d : Readout L G)
    {A} {x : W (r A)} (hx : Center x) : size (d.get x) ≤ size x := by
  rw [size, ← d.zero]
  exact d.dist_le hx center_zero

/-- Path following the temperatures on a register. -/
structure Follows (L : Temps r W) {A} (X : ℝ → W (r A)) : Prop where
  speed {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (X t) (X u) = |t - u| * Real.sqrt (Reg.rate A)
  bounded : ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → dist (X t) (L A t) ≤ B

variable {P : Type} {ν : P → ℝ} {S : Stage ν}

/-- Continuation and decoding from a stage. -/
structure Decoder (c : Climate s S (Set.Ici 0)) (M : Sys s ν) where
  gen : Readout c.line M.G
  loc (v) : Readout (c.localLine v) (M.L v)
  size_eq {A} {x : S.X (c.r A)} (hx : Center x) : size (gen.get x) = size x
  len_eq {A} {x : S.X (c.r A)} (hx : Center x) : len (gen.get x) = pair x (c.line A 1)
  dil_eq {A} {x : S.X (c.r A)} (hx : Center x) (t : ℝ) :
    gen.get (dil t x) = dil t (gen.get x)
  height {A} {x : S.X (c.r A)} (hx : Center x) : M.h (gen.get x) ≤ S.h x
  solar {A} (v) {x : S.X (c.r A)} (hx : Center x)
    (h : ∀ t : ℝ, 0 < t → size ((loc v).get (S.R v (dil t x))) = t * size x)
    (t) (ht : 0 < t) :
    (loc v).get (S.R v (dil t x)) = M.R v (dil t (gen.get x))
  loc_dist (v) {A} {X Y : ℝ → S.Y v (c.r A)}
    (hx : Center (X 0)) (hy : Center (Y 0))
    (hX : Follows (c.localLine v) X) (hY : Follows (c.localLine v) Y)
    (pace : ∀ t : ℝ, 0 ≤ t → dist (X t) (Y t) = dist (X 0) (Y 0)) :
    dist ((loc v).get (X 0)) ((loc v).get (Y 0)) = dist (X 0) (Y 0)

end OAI.NumberTheory.BSD.C02
