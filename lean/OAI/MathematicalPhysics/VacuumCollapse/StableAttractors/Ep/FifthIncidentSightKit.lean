module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentSight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentBase

/-!
# Sight geometry

Label coordinates, carrier eikonal transversality and angles.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth Fifth.Canon

variable [Epoch]

/-- Read label coordinates of a covector. -/
@[expose] def labelRows [Cur] (f : Fibre) (x : X 4) : Mat 3 4 :=
  fun i => pd (.inl i) (sight f).back ((sight f).forward x)

/-- Immediate geometry at a point of the print patch. -/
structure SightPoint (f : ℋ Fibre) (x : ℋ (X 4)) : Prop where
  cov_eq : Ev ((sight f).cov x = jac (printY f) x 2)
  cov_sym : K.Sym z 0 (sight f).cov x
  null : Ev ((print0 f.sender x).inv.bil ((sight f).cov x) ((sight f).cov x) = 0)
  future : Ev (0 < (print0 f.sender x).inv.mv ((sight f).cov x) 0)
  transverse : K.Lo 0 ((print0 f.sender x).inv.mv ((sight f).cov x) 1)
  along : Ev ((jac (printY f) x).mv
    ((print0 f.sender x).inv.mv ((sight f).cov x)) = 0)
  jac_sym : K.Sym z 0 (jac (printY f)) x
  rows_sym : K.Sym z 0 (labelRows f) x
  rows_left : Ev ((labelRows f x).mm (jac (printY f) x).tp = Mat.one 3)
  project : Ev (∀ u, (print0 f.sender x).inv.bil u ((sight f).cov x) = 0 →
    (jac (printY f) x).tp.mv ((labelRows f x).mv u) = u)
  cov_pull (i : ℋ ℤ) : Ev ((sight f).cov x =
    (jac (fromPrint f.sender i) x).tp.mv ((duct f.port i).cov (fromPrint f.sender i x)))

class SightKit : Prop where
  ok {f : ℋ Fibre} (hf : Ev (f ∈ fibres)) :
    Sight.Ok (sight f) (nom f.sender)
  point {f : ℋ Fibre} (hf : Ev (f ∈ fibres)) {x : ℋ (X 4)} (hx : World x) :
    SightPoint f x
  prism_atV {f : ℋ Fibre} (hf : Ev (f ∈ fibres)) {x : ℋ (X 4)} (hx : Prism x)
      {v : ℋ ℝ} (hv : K.Bd (-j) v) :
    Prism ((sight f).atV x v)
  prism_foot {f : ℋ Fibre} (hf : Ev (f ∈ fibres)) {x : ℋ (X 4)} (hx : Prism x) :
    Prism ((sight f).foot x)
  cross {f g : ℋ Fibre} (hf : Ev (f ∈ fibres)) (hg : Ev (g ∈ fibres))
      (hs : Ev (f.sender = g.sender)) (hne : Ev (f ≠ g))
      {x : ℋ (X 4)} (hx : World x) :
    K.Lo 0 ((print0 f.sender x).inv.bil ((sight f).cov x) ((sight g).cov x))
  outLo {f : ℋ Fibre} (hf : Ev (f ∈ fibres)) {x : ℋ (X 4)} (hx : World x)
      {ξ : ℋ (X 3)} (hξ : TestDir ξ) :
    K.Lo 0 ((print0 f.sender x).inv.bil ((sight f).cov x)
      (Ray.cov (print0 f.sender x) 0 ξ))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
