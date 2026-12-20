module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJet
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Marker
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Walls
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Match
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Defs

/-!
# Horizontal packets and rectangles

Service API. On diagonal widths, axis packets are unary packets with
spectators, and coincide with axis wall images. Compatible fan families.
Hence rectangles specialize exactly.

A matched-wall containment in a rectangle is given by
`W.act_wall_matched` and `W.actAt_wall_matched`.

For unary shortening statements see `Shorten`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet LitMult CategoryTheory AG.Space

/-- Matching for the horizontal wall rule.

Sites restricted to dyadic. Axis set `t` supports the row, and can be
smaller than all axes. No clipping needed for the sum condition, i.e.
we don't require that depths be at most their widths.
-/
structure MatchedWall (E : Curve) (a : Color) (s t : Finset ℕ)
    (v : QRow ℕ) (j : (a.curve E).Point KB) (r : ℚ)
    (g : ℕ → (a.curve E).Point KB) (d : ℕ → ℝ) : Prop where
  sub : t ⊆ s
  axes : ∀ i ∈ t, color i = a
  ray : v.HorizontalRay a t
  site : j ∈ (a.curve E).dyadic
  nonneg : 0 ≤ r
  sites : ∀ i ∈ t, g i ∈ (a.curve E).dyadic
  matched : E.Matches a t v j g
  depths : ∀ i ∈ t, 0 ≤ d i
  total : ∑ i ∈ t, d i ≤ r

namespace Coh

class HJetAPI : Prop where
  reg_hjet (W : Coh) [W.Coords] (E : Curve) {a : Color} {s} {A : HMat ℕ} {i} :
    A.DP s → i ∈ s → color i = a → ∀ P b, W.Reg (W.horiz E A) (W.hjet E a A i P b)
  hjet_le (W : Coh) [W.Coords] (E : Curve) {a : Color} {s} {A : HMat ℕ} {i} :
    A.DP s → i ∈ s → color i = a → ∀ P b, W.hjet E a A i P b ≤ (W.η.ob (W.horiz E A)).full
  horiz_factor (W : Coh) [W.Coords] (E : Curve) {s} {A : HMat ℕ} {i} :
    A.DP s → i ∈ s →
    W.horiz E A = W.unary i (A.diagonal i) * W.horiz E (A - A.diagonal i • HMat.diagId {i})
  hjet_axis (W : Coh) [W.Coords] (E : Curve) {a : Color} {i} {q : ℚ} :
    color i = a → 0 < q → ∀ P b,
    W.hjet E a (q • HMat.diagId {i}) i P b = W.jet (a.curve E) i q P b
  hjet_add_left (W : Coh) [W.Coords] (E : Curve) {a : Color} {s t} {A B : HMat ℕ} {i} :
    A.DP s → B.DP t → Disjoint s t → i ∈ s → color i = a → ∀ P b,
    W.hjet E a (A+B) i P b = W.hjet E a A i P b * (W.η.ob (W.horiz E B)).full
  hjet_add_right (W : Coh) [W.Coords] (E : Curve) {a : Color} {s t} {A B : HMat ℕ} {i} :
    A.DP s → B.DP t → Disjoint s t → i ∈ t → color i = a → ∀ P b,
    W.hjet E a (A+B) i P b = (W.η.ob (W.horiz E A)).full * W.hjet E a B i P b
  fam_hjet (W : Coh) [W.Coords] (E : Curve) {a : Color} {s t : Finset ℕ} {A : HMat ℕ} :
    A.DP s → t ⊆ s → (∀ i ∈ t, color i = a) →
    IsFanFam ⊥ (W.η.ob (W.horiz E A)).full t A.diagonal (W.hjet E a A)
  fam_hdy (W : Coh) [W.Coords] (E : Curve) {a : Color} {s t : Finset ℕ} {A : HMat ℕ} :
    A.DP s → t ⊆ s → (∀ i ∈ t, color i = a) →
    IsFanFam ⊥ (W.η.ob (W.horiz E A)).full t A.diagonal (W.hdy E a A)
  fam_hdyAt (W : Coh) [W.Coords] (E : Curve) {a : Color} {s t : Finset ℕ} {A : HMat ℕ} {p h} :
    E.Good p → 0 ≤ h → A.DP s → t ⊆ s → (∀ i ∈ t, color i = a) →
    IsFanFam ⊥ ((W.place p).red h (W.horiz E A)).full t A.diagonal (W.hdyAt E a p h A)
  spec_hjet_rect (W : Coh) [W.Coords] (E : Curve) {a : Color} {s t : Finset ℕ} {A : HMat ℕ} {p h} :
    E.Good p → 0 ≤ h → A.DP s → t ⊆ s → (∀ i ∈ t, color i = a) →
    ∀ (g : ℕ → (a.curve E).Point KB) (d : ℕ → ℝ), (∀ i ∈ t, g i ∈ (a.curve E).dyadic) →
    (W.place p).spec h (W.horiz E A) (t.sup fun i => W.hjet E a A i (g i) (d i)) =
      t.sup fun i => W.hjetAt E a p h A i (g i) (d i)
  cut_hjet {W V : Coh} [W.Coords] [V.Coords] (F : W.Map V) [F.Coords]
      (E : Curve) {a : Color} {s} {A : HMat ℕ} {i} :
    A.DP s → i ∈ s → color i = a → ∀ P b, F.g.cut (W.hjet E a A i P b) = V.hjet E a A i P b
  act_axis_im (W : Coh) [W.Coords] (E : Curve) {a : Color} {s} {A : HMat ℕ}
      {i} {P} {r : ℚ} :
    A.DP s → i ∈ s → color i = a →
    IsOfFinAddOrder P → 0 ≤ r → (r : ℝ) < A.diagonal i →
    (W.act E (A - r • HMat.diagId {i}) A (wall E a (QMat.unitRow i) P r)).im =
      W.hjet E a A i P r
  actAt_axis_im (W : Coh) [W.Coords] (E : Curve) {a : Color} {s} {A : HMat ℕ}
      {i} {P} {r : ℚ} {p h} :
    E.Good p → 0 ≤ h → A.DP s → i ∈ s → color i = a →
    P ∈ (a.curve E).dyadic → 0 ≤ r → (r : ℝ) < A.diagonal i →
    (W.actAt E p h (A - r • HMat.diagId {i}) A (wall E a (QMat.unitRow i) P r)).im =
      W.hjetAt E a p h A i P r
  act_wall_matched (W : Coh) [W.Coords] (E : Curve) {a : Color} {s t : Finset ℕ} {A : HMat ℕ}
      {v : QRow ℕ} {j} {r : ℚ} {g d} :
    A.DP s → (A - r • v.sq).PD s → MatchedWall E a s t v j r g d →
    (W.act E (A - r • v.sq) A (wall E a v j r)).im ≤
      t.sup fun i => W.hjet E a A i (g i) (d i)
  actAt_wall_matched (W : Coh) [W.Coords] (E : Curve) {a : Color} {s t : Finset ℕ} {A : HMat ℕ}
      {v : QRow ℕ} {j} {r : ℚ} {g d} {p h} :
    E.Good p → 0 ≤ h →
    A.DP s → (A - r • v.sq).PD s → MatchedWall E a s t v j r g d →
    (W.actAt E p h (A - r • v.sq) A (wall E a v j r)).im ≤
      t.sup fun i => W.hjetAt E a p h A i (g i) (d i)
  act_hjet (W : Coh) [W.Coords] (E : Curve) {a : Color} {s} {A B : HMat ℕ}
      {i m P} :
    A.DP s → B.DP s → A ≤ B → i ∈ s → color i = a →
    Adm (B-A) m → IsOfFinAddOrder P → ∀ b,
    (W.act E A B m).map (W.hjet E a A i P b) ≤ W.hjet E a B i P b
  actAt_hjet (W : Coh) [W.Coords] (E : Curve) {a : Color} {s} {A B : HMat ℕ}
      {i m P} (p : Nat.Primes) {h} :
    0 ≤ h → A.DP s → B.DP s → A ≤ B → i ∈ s → color i = a →
    Adm (B-A) m → IsOfFinAddOrder P → ∀ b,
    (W.actAt E p h A B m).map (W.hjetAt E a p h A i P b) ≤ W.hjetAt E a p h B i P b
  mark_hjet (W : Coh) [W.Coords] (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge]
      {a : Color} {s} {A B : HMat ℕ} {i x P} :
    A.DP s → B.DP s → i ∈ s → color i = a →
    x ∈ T.H (B-A) → IsOfFinAddOrder P → ∀ b,
    (W.η.arr (W.mark T A B x)).map (W.hjet T.E a A i P b) ≤ W.hjet T.E a B i P b
  deck_hjet (W : Coh) [W.Coords] (E : Curve) {a : Color} {s} {A : HMat ℕ}
      {t : pt KB ⟶ E.world} {i P Δ} :
    A.DP s → i ∈ s → color i = a → IsOfFinAddOrder t → IsOfFinAddOrder P →
    t ≫ E.row kbI a color (QMat.unitRow i) = (a.curve E).points KB Δ → ∀ b,
    (W.η.arr (W.deck E A t)).map (W.hjet E a A i P b) = W.hjet E a A i (P-Δ) b

export HJetAPI (reg_hjet hjet_le horiz_factor hjet_axis hjet_add_left hjet_add_right
  fam_hjet fam_hdy fam_hdyAt spec_hjet_rect act_axis_im actAt_axis_im
  act_wall_matched actAt_wall_matched act_hjet actAt_hjet mark_hjet deck_hjet)

namespace Map
export HJetAPI (cut_hjet)
end Map

end Coh
end OAI.NumberTheory.BSD.RADCOM
