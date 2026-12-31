module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketPurity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# The branch geometry of low prescriptions

Film entries are affine in LF at the corresponding event. Cap, plot, fit and
cleanliness tests for the geometry centered about a vertex: inputs `a` (early/late),
epoch index `i`, LF perturbation `l`. Coordinates here (including momenta) are centered.

The kit holds Usually; for patch and flight geometry see
`FlightFilm`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate

@[expose] public section
noncomputable section

open Fifth Packet PS ER

variable [Epoch]

abbrev FilmMap := (Ten ℝ × Aux ℝ × Ten ℝ) →L[ℝ] Glass.Film

section
variable [Cur]

/-- Linear part of LF-inputting the film. -/
def filmMap (a : Bool) (x : X 4) : FilmMap :=
  fderiv ℝ (fun v => (printGlass a 0 (fun _ => v)).film x) 0

/-- Exact formulas, including the affine splitting and periodicity of base geometry. -/
structure FilmExact : Prop where
  jac (a i l) : (printGlass a i l).j = jac (fromPrint a i)
  metric (a i l) : (printGlass a i l).g = pullTen (fromPrint a i) (metric l)
  frozen (a i l) : (printGlass a i l).fr = pullFrozen (fromPrint a i) (frozen l)
  base (a i) : printGlass a i 0 = printGlass a 0 0
  tensor (a i) : tensor (printGlass a i 0).g = print0 a
  row (a i l x) : (printGlass a i l).j x 0 = dtCov
  split (a i l x) :
    (printGlass a i l).film x =
      (printGlass a 0 0).film x + filmMap a x (l (fromPrint a i x))

end

/-- The centered nominal view (at normalized momentum) has a Good limit. -/
abbrev PrintValid (a : ℋ Bool) (w : ℋ Z4) : Prop :=
  Glass.Valid (printGlass a 0 0) w

/-- In the indicated working cylinder in Eulerian coordinates (at every epoch). -/
def PrintIn (w : ℝ) (a : ℋ Bool) (x : ℋ (X 4)) : Prop :=
  Ev (∀ i, fromPrint a i x ∈ work w)

/-- Patch inside cylinder plus validity test at center; suitable slope. -/
structure PrintPatch (w : ℝ) (a : ℋ Bool) {r : ℝ} (P : Patch ⟨K, r⟩) : Prop where
  slope : z ≤ P.d
  valid : PrintValid a P.z
  inside (x : ℋ (X 4)) : P.near x → PrintIn w a x

/-- Pointwise cleanliness of a glass (`Patch.Clean` data at one event). -/
structure FramePure (m : ℝ) (g : ℋ Glass) (x : ℋ (X 4)) : Prop where
  closed : Ev (∀ i j, pd i (Raw.z ∘ g.fr.a) x j = pd j (Raw.z ∘ g.fr.a) x i)
  lam : Ev (g.fr.lam x = 0)
  constraint : K.Bd m (g.fr.C g.g x)
  residual : K.Bd m (g.fr.F g.g x)
  stress : K.Bd m (g.fr.f x)

/-- Low geometry in centered coordinates. We can test the patch at nominal
and propagate applicability to perturbations and plots (`fits`, `arc`). Also,
on an inner cylinder, pull cleanliness from Eulerian (`clean`, `pure`). -/
class FilmKit : Prop where
  data : Ev FilmExact
  map_sym (a : ℋ Bool) (x : ℋ (X 4)) :
    K.Sym z 0 (filmMap a) x
  nominal (i : ℋ ℤ) {a : ℋ Bool} {x : ℋ (X 4)} (hx : Ev (fromPrint a i x ∈ work 55)) :
    K.Sym z 0 (printGlass a i 0).film x
  diff (a : ℋ Bool) (i : ℋ ℤ) {x : ℋ (X 4)} {l : ℋ LF} {c : ℝ}
      (hl : K.Sym z c l (fromPrint a i x)) :
    K.Sym z c ((printGlass a i l).film - (printGlass a i 0).film) x
  shift (a : ℋ Bool) (i i' : ℋ ℤ) {x : ℋ (X 4)} {l l' : ℋ LF}
      (hl : K.Negl (l (fromPrint a i x) - l' (fromPrint a i' x))) :
    K.Negl ((printGlass a i l).film x - (printGlass a i' l').film x)
  plot (i : ℋ ℤ) {a : ℋ Bool} {x : ℋ (X 4)} (hx : Ev (fromPrint a i x ∈ work 55))
      {l : ℋ (ℝ → LF)} (hl : K.Plot .arc (fun t => l t (fromPrint a i x))) :
    K.Plot .arc (fun t => (printGlass a i (l t)).film x)

  fits (i : ℋ ℤ) {a : ℋ Bool} {r : ℝ} {P : Patch ⟨K, r⟩}
      (hp : PrintPatch 55 a P)
      {l : ℋ LF} {c : ℝ} (hl : (workV 55).Band 0 z (-c) l) (hc : 0 < c) :
    P.Fits (printGlass a i l)
  arc (i : ℋ ℤ) {a : ℋ Bool} {r : ℝ} {P : Patch ⟨K, r⟩}
      (hp : PrintPatch 55 a P)
      {l : ℋ (ℝ → LF)} {c : ℝ}
      (hl : ∀ t : ℋ ℝ, K.Bd 0 t → (workV 55).Band 0 z (-c) (l t)) (hc : 0 < c)
      (hplot : (workV 55).Plot .arc l) :
    P.Arc (fun t => printGlass a i (l t))

  widen {a : ℋ Bool} {r : ℝ} {P : Patch ⟨K, r⟩} :
    PrintPatch 20 a P → PrintPatch 55 a P
  clean (i : ℋ ℤ) {a : ℋ Bool} {r : ℝ} {P : Patch ⟨K, r⟩}
      (hp : PrintPatch 20 a P)
      {l : ℋ LF} {c : ℝ} (hl : (workV 55).Band 0 z (-c) l) (hc : 0 < c)
      {m : ℝ} (he : EulerClean 20 m l) :
    P.Clean m (printGlass a i l)

  pure {a : ℋ Bool} {i : ℋ ℤ} {x : ℋ (X 4)} (hx : Ev (fromPrint a i x ∈ work 20))
      {l : ℋ LF} {c : ℝ} (hl : K.Sym z (-c) l (fromPrint a i x)) (hc : 0 < c)
      {m : ℝ} (he : EulerClean 20 m l) :
    FramePure m (printGlass a i l) x

  euler {x : ℋ (X 4)} {f : ℋ LF} {c : ℝ}
      (hx : Ev (x ∈ Cyl.tube 1)) (hf : K.Sym z (-c) f x) (hc : 0 < c) :
    K.Sym z 0 (metric f) x ∧ K.Sym z 0 (frozen f).a x ∧ Ev (Temporal (tensor (metric f) x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
