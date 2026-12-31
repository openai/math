module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Sun
public import OAI.NumberTheory.Langlands.Tits.TitsDefs
public import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Solar specialization API

Paper 9 S4 ordinary and transverse specialization. Lengths normalized
to unit mass. Assume `[Scope.SunAPI]`. For a valid scope `R`, use
`h.sf`, `h.vf`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope

variable {L W : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W] (R : Scope L W)

/-- Specialized direction at infinity. -/
def dir (x : Score2 L) : Tits R.Room :=
  Classical.epsilon fun ξ => ∀ t, ξ.ray 0 t = R.sun (dilate t x)

/-- Solar specialization facts. -/
structure SunFacts : Prop where
  sun_mono : Monotone R.sun
  sun_add (x t) : R.sun (x.addConst t) = shift (R.sun x) t
  sun_zero : R.sun 0 = 0
  sun_norm (x) : dist (R.sun x) 0 = dist x 0
  sun_dist (x y) : dist (R.sun x) (R.sun y) ≤ dist x y
  sun_strip {x} (hx : R.Good x) {a b} (h : a ≤ b) :
    R.sun (((Score2.ind x).scale (b-a)).addConst a) = R.pt (R.strip a b x)
  sun_rk (x) : rk (R.sun x) = x.mean
  sun_law (x) : displacement 0 (R.sun x) = x.law
  dir_ray (x t) : (R.dir x).ray 0 t = R.sun (dilate t x)
  dir_norm (x) : dist (R.dir x) 0 = dist x 0
  dir_dist (x y) : dist (R.dir x) (R.dir y) ≤ dist x y
  J_eq (x p) : R.J x p = -(R.dir x).busemann 0 p
  J_zero_left (p) : R.J 0 p = 0
  J_zero_right (x) : R.J x 0 = 0
  J_lip (x y p q) : (R.J x p - R.J y p) - (R.J x q - R.J y q) ≤ dist x y * dist p q
  J_concave (x) : GeoConcaveOn Set.univ (R.J x)
  J_sun (x y) : pairing x y ≤ R.J x (R.sun y)
  J_pairing (x p) : R.J x p ≤ pairing (R.sun x) p
  J_add (x p t) : R.J (x.addConst t) p = R.J x p + t * rk p
  J_dilate (x p) {t} (ht : 0 ≤ t) : R.J (dilate t x) p = t * R.J x p
  J_shift (x p t) : R.J x (shift p t) = R.J x p + t * x.mean
  J_ind {x} (hx : R.Good x) {p a b} (ha : shift 0 a ≤ p) (hb : p ≤ shift 0 b) :
    R.J (Score2.ind x) p = rk (p ⊓ R.pt (R.strip a b x)) - a + a * rk x

/-- Aperture specialization facts. -/
structure ViewFacts (w : PosReal) : Prop where
  ge (x t) : (R.view w x).ge t = R.color w (x.ge t)
  mean (x) : (R.view w x).mean = x.mean
  law (x) : (R.view w x).law = x.law
  add (x t) : R.view w (x.addConst t) = (R.view w x).addConst t
  scale (x t) : R.view w (x.scale t) = (R.view w x).scale t
  zero : R.view w 0 = 0
  norm (x) : dist (R.view w x) 0 = dist x 0
  lip (x y) : dist (R.view w x) (R.view w y) ≤ dist x y
  J_view (x) (p : R.Win w) :
    R.J x p.val.val = w.val * pairing (R.view w x) (Score2.ind p)

/-- Comparison of depths S4 (direction needed for replication). -/
structure ViewDepth : Prop where
  sun_le (w : PosReal) (a b : ℝ) {x y} (hx : Score2.constant a ≤ x)
      (hx' : x ≤ Score2.constant b) (hy : Score2.constant a ≤ y)
      (hy' : y ≤ Score2.constant b) :
    (w.val - (b-a)) * dist (R.sun x) (R.sun y) ^ 2 ≤
      w.val * dist (R.view w x) (R.view w y) ^ 2

class SunAPI : Prop where
  sunFacts {L W : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W] {R : Scope L W} :
    R.Valid → R.SunFacts ∧ (∀ w, R.ViewFacts w) ∧ R.ViewDepth

variable {R} [SunAPI]

theorem Valid.sf (h : R.Valid) : R.SunFacts := (SunAPI.sunFacts h).1

theorem Valid.vf (h : R.Valid) : ∀ w, R.ViewFacts w := (SunAPI.sunFacts h).2.1

theorem Valid.depth (h : R.Valid) : R.ViewDepth := (SunAPI.sunFacts h).2.2

end Scope

end OAI.NumberTheory.Langlands.BlochKato.Section
