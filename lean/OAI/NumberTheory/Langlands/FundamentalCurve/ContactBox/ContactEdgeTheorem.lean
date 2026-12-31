module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Realized
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Roster
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Broad

/-!
# Edge and self tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open ArithmeticIntersections Arith Tower.Level _root_.Filter

/-- Global inputs, discharged in closure. -/
class Backdrop : Prop where
  proj : Projector
  atlas : HaveAtlas
  jet : JetLevelAPI
  rect : RectangleTheory
  tilt : HaveTiltTrick
  roll : HasRoll

attribute [scoped instance low] Backdrop.proj Backdrop.atlas Backdrop.jet Backdrop.rect
  Backdrop.tilt Backdrop.roll

variable [Backdrop] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}

structure EdgeTests (L : T.Level) : Prop where
  /-- At any point the data exist. -/
  every (x : L.CompactPt) : ∃ m : Shoot L, m.χ = x
  /-- Conditioning. -/
  spaces (m : Shoot L) : ∃ e, m.Zoom e
  conditioned (m : Shoot L) : ∃ E, m.Common E
  /-- Actual one-active presentations of slits are available
  (`Shoot.stripLens`; `Shoot.cutout_full`). -/
  readings {m : Shoot L} {I : Type} [Fintype I] {e : ℕ → I → Sector m.μ} {U : UFrame ℕ} [U.CI] {E} (h : m.Realized e U E)
      {C : Type} [Fintype C] (w : Shape I) (v : Magazine C) (j : I) :
    Nonempty (m.Strip w v j e U E)
  /-- Slit kernels, sliding, additivity (including reversed orientations and
  powers of a single operator); self tests. -/
  test (m : Shoot L) (E : Engine m.site) {I ι : Type} [Fintype I] {U : UFrame ι} [U.CI]
      {V : ι → Tray L.K I} (c : Catalog U V) :
    E.Laws U V

/-- P2, 20.8.3: Edge and self tests.

Part of the statement by construction or separately:

* Operators preserve downsets and slit cylinders (`RMap.img_le`).
* Commutation: `Engine.tests_commute`. Even the decompositions split
  (`Rack.split_pair`).
* Rectangular subquotients: `Street.rectangle`,
  `Street.pre_of_same`. Arbitrary downsets via `interior_event`.

The catalog convention (always pad so every test is available) takes
nothing away: `exists_catalog`, `Supplement.enlarge`, `Supplement.cinema`.
Use e.g. `rosterSignal` for any joint thinnings.
-/
theorem edge_tests : EdgeTests L where
  every := Shoot.exists_shoot
  spaces := Shoot.exists_zoom
  conditioned := Shoot.exists_common
  readings h := h.strip
  test _ E _ _ := E.laws

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
