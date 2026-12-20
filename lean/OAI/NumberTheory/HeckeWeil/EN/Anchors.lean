module
public import OAI.NumberTheory.HeckeWeil.EN.Frame
public import OAI.NumberTheory.HeckeWeil.EN.Geometry
public import OAI.NumberTheory.HeckeWeil.G.Center

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR G

variable {s : Scale} {F : Frame}

/-- Entropy-specific anchor data in a tensor geometry. -/
structure Anchors (W : Web F) (r : Recode (frame s) F) (κ : ℝ) where
  /-- Anchor line (degenerate at zero rate). -/
  line (A : Reg s) : ℝ → W (r A)
  zero (A) : line A 0 = 0
  center (A t) : Center (line A t)
  speed (A t u) : dist (line A t) (line A u) = κ * (|t - u| * Real.sqrt (Reg.rate A))
  act {A B : Reg s} (g : Gate A B) (t) : r.map g.up ▷ᵍ line A t = line B t
  ten (A B t) : r.zip A B ▷ᵍ (line A t ⊗ᵍ line B t) = line (A ×ₑ B) t

  control {A B : Reg s} (f : ∀ i, A i → (B i ≃ B i)) {t u : ℝ} (h : u ≤ t) :
    r.map (Gate.ctrl (A := A) (B := B) (C := B) f).up ▷ᵍ
      r.zip A B ▷ᵍ (line A t ⊗ᵍ line B u) =
      r.zip A B ▷ᵍ (line A t ⊗ᵍ line B u)

variable {W : Web F} {r : Recode (frame s) F} {κ : ℝ}

/-- Centered and parallel to the anchor line, in the sense of
vanishing axial pairing defect. This condition uses only the pointed metric and tensor
structure, so is absolute under a pointed, axial, tensor-compatible isometric inclusion. -/
structure Anchors.Fits (D : Anchors W r κ) {A : Reg s} (x : W (r A)) : Prop where
  center : Center x
  defect (t) : pair x (D.line A t) + pair x (D.line A (-t)) = 0

/-- Isometric (up to scale) interpretation of fitting points in an
entropy geometry. -/
structure Decode (D : Anchors W r κ) (G : Geo s) where
  /-- Decode as entropy state (specified on fitting points). -/
  get {A : Reg s} : W (r A) → G A
  anchor (A t) : get (D.line A t) = AR.anchor t
  act {A B : Reg s} (g : Gate A B) {x : W (r A)} (hx : D.Fits x) :
    get (r.map g.up ▷ᵍ x) = g.act (get x)
  ten {A B : Reg s} {x : W (r A)} {y : W (r B)} (hx : D.Fits x) (hy : D.Fits y) :
    get (r.zip A B ▷ᵍ (x ⊗ᵍ y)) = get x ⊗ₑ get y
  dist {A : Reg s} {x y : W (r A)} (hx : D.Fits x) (hy : D.Fits y) :
    dist (get x) (get y) = κ⁻¹ * dist x y

/-- The fitting geometry itself. -/
structure Total (D : Anchors W r κ) where
  /-- Geometry representing all fitting points. -/
  G : Geo s
  [proj : ProjLaw G]
  /-- Decoding onto that geometry. -/
  d : Decode D G
  onto {A : Reg s} (y : G A) : ∃ x, D.Fits x ∧ d.get x = y

attribute [instance] Total.proj

variable {A B : Reg s} {D : Anchors W r κ}

namespace Anchors

@[simp] lemma size (D : Anchors W r κ) (A) (t) :
    AR.size (D.line A t) = κ * (|t| * Real.sqrt (Reg.rate A)) := by
  rw [AR.size, ← D.zero, D.speed, sub_zero]

lemma pair (D : Anchors W r κ) (A) (t u) :
    AR.pair (D.line A t) (D.line A u) = t * u * κ ^ 2 * Reg.rate A := by
  simp [AR.pair, D.speed, mul_pow, Real.sq_sqrt (Reg.rate_nonneg A)]
  ring

@[simp] lemma fits_line (D : Anchors W r κ) (A) (t) : D.Fits (D.line A t) :=
  ⟨D.center .., fun u => by rw [D.pair, D.pair]; ring⟩

@[simp] lemma fits_zero (D : Anchors W r κ) : D.Fits (0 : W (r A)) := D.zero A ▸ D.fits_line A 0

lemma Fits.act {x : W (r A)} (hx : D.Fits x) (g : Gate A B) :
    D.Fits (r.map g.up ▷ᵍ x) := by
  refine ⟨hx.center.act _, fun t => ?_⟩
  rw [← D.act g t, ← D.act g (-t)]
  simpa using hx.defect t

lemma Fits.ten [CompleteCat W] {x : W (r A)} {y : W (r B)} (hx : D.Fits x)
    (hy : D.Fits y) : D.Fits (r.zip A B ▷ᵍ (x ⊗ᵍ y)) := by
  refine ⟨(hx.center.ten hy.center).act _, fun t => ?_⟩
  change AR.pair _ (D.line (A ×ₑ B) t) + _ = 0
  rw [← D.ten A B t, ← D.ten A B (-t)]
  simp_rw [Web.pair_act, hx.center.pair_ten (D.center _ _)]
  linarith [hx.defect t, hy.defect t]

end Anchors

namespace Decode

variable {G : Geo s}

lemma zero (d : Decode D G) : d.get (0 : W (r A)) = 0 := by
  rw [← D.zero A, d.anchor, AR.anchor, Axis.shift_zero]

lemma size (d : Decode D G) {x : W (r A)} (hx : D.Fits x) :
    AR.size (d.get x) = κ⁻¹ * AR.size x := by
  unfold AR.size
  rw [← d.zero, d.dist hx D.fits_zero]

end Decode

variable {F' : Frame} {W' : Web F'} {r' : Recode (frame s) F'} {D' : Anchors W' r' κ}

/-- Inclusion of one anchored center into another. -/
structure AnchorInc (D : Anchors W r κ) (D' : Anchors W' r' κ) where
  /-- Underlying map (specified on centered points). -/
  i {A : Reg s} : W (r A) → W' (r' A)
  line (A : Reg s) (t) : i (D.line A t) = D'.line A t
  dist {A : Reg s} {x y : W (r A)} (hx : Center x) (hy : Center y) :
    dist (i x) (i y) = dist x y
  act {A B : Reg s} (g : Gate A B) {x : W (r A)} (hx : Center x) :
    i (r.map g.up ▷ᵍ x) = r'.map g.up ▷ᵍ i x
  ten {A B : Reg s} {x : W (r A)} {y : W (r B)} (hx : Center x) (hy : Center y) :
    i (r.zip A B ▷ᵍ (x ⊗ᵍ y)) = r'.zip A B ▷ᵍ (i x ⊗ᵍ i y)

namespace AnchorInc

variable (j : AnchorInc D D')

lemma zero : j.i (0 : W (r A)) = 0 := by rw [← D.zero, j.line, D'.zero]

lemma size {x : W (r A)} (hx : Center x) : AR.size (j.i x) = AR.size x := by
  rw [AR.size, ← j.zero, j.dist hx center_zero]
  rfl

variable [CompleteCat W]

lemma center {x : W (r A)} (hx : Center x) : Center (j.i x) := by
  unfold Center
  rw [← Web.size_act W' (r'.zip A A) (_ ⊗ᵍ _), ← j.ten hx hx,
    j.size ((hx.ten hx).act _), Web.size_act, j.size hx]
  exact hx

lemma fits {x : W (r A)} (hx : D.Fits x) : D'.Fits (j.i x) := by
  refine ⟨j.center hx.center, fun t => ?_⟩
  rw [← j.line, ← j.line]
  simp_rw [AR.pair, j.size hx.center, j.size (D.center ..), j.dist hx.center (D.center ..)]
  exact hx.defect t

end AnchorInc

/-- Decode a smaller anchored geometry. -/
def Decode.pull [CompleteCat W] {G : Geo s} (d : Decode D' G) (j : AnchorInc D D') :
    Decode D G where
  get x := d.get (j.i x)
  anchor A t := by rw [j.line, d.anchor]
  act g _ hx := by rw [j.act g hx.center, d.act g (j.fits hx)]
  ten hx hy := by rw [j.ten hx.center hy.center, d.ten (j.fits hx) (j.fits hy)]
  dist hx hy := by rw [d.dist (j.fits hx) (j.fits hy), j.dist hx.center hy.center]

end OAI.NumberTheory.HeckeWeil.Ent
