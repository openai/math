module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow

/-!
# Geometry at cell scale

Facts derived from optical design for use in cell analysis.
Cf. Kit, Far.1, Beam.1–3.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Far

namespace Cell

variable [Epoch]

/-- Word key for charges meeting over a cell. -/
def key [Cur] (c : Cell) (q : Charge) : Word :=
  (book.recipe c.vertex).proj (q.word board c.vertex)

/-- Duct locality in a cell. The apertures have been doubled here to
absorb edge effects when working on the view itself. Cap allowances `z`
are deliberately coarse. -/
structure DuctBounds (c : ℋ Cell) (p : ℋ Port) : Prop where
  radius : K.Lo (-0.997 * a) (c.tube p).radius
  clear : Duct.Clear (c.tube p) (ER.tensor g0) z z
  here {t : ℋ ℝ} {y : ℋ (X 3)} :
    Ev (c.During 8 t) → K.Bd (-0.998 * a) y →
    Duct.Here (c.tube p) (X.cons t y)
  born : Ev ((c.tube p).birth ≤ c.lo + cutWidth)
  birth_new (_ : Ev (c.leg = none ∧ c.vertex = p.birth)) :
    Ev ((c.tube p).birth = c.center)
  after (_ : Ev (c.slot p ∈ c.inputs)) : Ev ((c.tube p).birth ≤ c.lo - cutWidth)
  loc {x : ℋ (X 4)} : Ev (c.leg = none) → Ev (c.Aperture p 2 x) →
    K.Bd (-0.998 * a) (x - c.loc)
  contact {x : ℋ (X 4)} (_ : Ev (c.leg = none)) {b : ℝ} :
    -a ≤ b → b ≤ -0.998 * a → K.Bd b (x - c.loc) →
    Duct.Inside (c.tube p) x ∧
    K.Bd b ((c.tube p).time x - c.center) ∧ K.Bd b ((c.tube p).labels x)
  clock {x : ℋ (X 4)} (_ : Ev (c.leg = none)) :
    K.Bd (-0.998 * a) (x - c.loc) → Ev ((c.tube p).time x = c.clock x)
  work_full {x : ℋ (X 4)} (_ : Ev (c.Aperture p 2 x)) : lfView.has x
  work_core {x : ℋ (X 4)} (_ : Ev (c.Aperture p 2 x)) :
    Ev (¬ c.Exits ∨ (c.tube p).time x ≤ c.lo + cutWidth) → Ev (x ∈ work 20)
  outflow {x : ℋ (X 4)} (_ : Ev (c.Aperture p 2 x)) {s : ℋ ℝ}
      (_ : Ev (x ∈ work 20))
      (_ : Ev (s ∈ Set.uIcc c.lo ((c.tube p).time x))) :
    Ev ((c.tube p).emb (X.cons s ((c.tube p).labels x)) ∈ work 20)

/-- Geometry on one cell. -/
structure SceneBounds (c : ℋ Cell) : Prop where
  interval : Ev (c.lo + 2 * cutWidth ≤ c.hi)
  lo_epoch : K.Mag 0 (Real.exp (c.lo - mark c.ep))
  hi_epoch : K.Mag 0 (Real.exp (c.hi - mark c.outEp))
  tube {p : ℋ Port} : Ev (c.Has p) → DuctBounds c p
  /-- Width overlap forces corresponding vertex proximity. -/
  proximity {x : ℋ (X 4)} (_ : Ev (c.leg = none)) (_ : K.Bd (-0.998 * a) (x - c.loc))
      {p q : ℋ Port} (_ : Ev (c.Has p)) (_ : Ev (c.Has q)) (_ : Ev (p ≠ q))
      {b : ℝ} (_ : -a ≤ b) :
    K.Bd b ((c.tube p).labels x) → K.Bd b ((c.tube q).labels x) → K.Bd b (x - c.loc)

/-- On-view charge geometry. Harmonic support requires the duct
label within width and clock at or after birth (with width allowance). -/
structure ChargeBounds (c : ℋ Cell) (x : ℋ (X 4)) : Prop where
  harmonic {p : ℋ Port} {n : ℋ ℤ} :
    K.Allowed carrier (.harm p n) x ↔
      Ev (c.Has p) ∧ Tone n ∧ K.Bd (-a) ((c.tube p).labels x) ∧
      K.Bd (-a) (max 0 ((c.tube p).birth - (c.tube p).time x))
  phase {p : ℋ Port} {n : ℋ ℤ} :
    K.Allowed carrier (.harm p n) x →
    Ev (carrier.phase (.harm p n) =ᶠ[nhds x] fun y => n * (K.val * (c.tube p).phase y))
  atVertex {q : ℋ Charge} :
    K.Allowed carrier q x → Ev (q.AtVertex board c.vertex)
  support {q : ℋ Charge} :
    K.Allowed carrier q x → Ev ((q.word board c.vertex).support ⊆ c.slots)
  phase_word {q : ℋ Charge} :
    K.Allowed carrier q x →
    Ev (carrier.phase q =ᶠ[nhds x] fun y =>
      eval (fun a => K.val * (c.tube (c.port a)).phase y) (q.word board c.vertex))
  gradient {q : ℋ Charge} :
    K.Allowed carrier q x →
    Ev (carrier.grad q =ᶠ[nhds x] fun y =>
      K.val • eval (fun a => (c.tube (c.port a)).cov y) (q.word board c.vertex))
  mixed {v : ℋ Vertex} {w : ℋ Word} :
    K.Allowed carrier (.mixed v w) x →
    Ev (c.leg = none ∧ v = c.vertex) ∧ K.Bd (-a) (x - c.loc)
  gap {v : ℋ Vertex} {w : ℋ Word} :
    K.Allowed carrier (.mixed v w) x →
    K.Lo 2 ((ER.tensor g0 x).inv.bil
      (carrier.grad (.mixed v w) x) (carrier.grad (.mixed v w) x))
  key_add {p q r : ℋ Charge} :
    K.Joins carrier p q r x → Ev (c.key r = c.key p + c.key q)

end Cell

/-- Geometry package for the cut solver. -/
class SceneOK [Epoch] : Prop where
  bounds {c : ℋ Cell} : Ev c.Ok → Cell.SceneBounds c
  charges {c : ℋ Cell} : Ev c.Ok → ∀ x : ℋ (X 4), (Cell.view c).has x → Cell.ChargeBounds c x
  overlap {c d : ℋ Cell} (_ : Ev c.Ok) (_ : Ev d.Ok) (_ : Ev (c ≠ d))
      {p q : ℋ Port} (_ : Ev (c.Has p)) (_ : Ev (d.Has q)) {x : ℋ (X 4)} :
    Ev (c.Aperture p 2 x) → Ev (d.Aperture q 2 x) →
    Ev (p = q ∧ ((¬ c.Exits ∧ c.next (c.slot p) = d) ∨ (¬ d.Exits ∧ d.next (d.slot q) = c)))
  cover {x : ℋ (X 4)} : Ev (x ∈ work 30) → beamActive x →
    ∃ (c : ℋ Cell) (p : ℋ Port), Ev c.Ok ∧ Ev (c.Has p) ∧ Ev (c.Aperture p 0.1 x)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
