module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendTilt

/-! # Sight geometry and tilt margins

`EdgeKit` extends `SightKit` with fields for the wider patch
(edges of world) and finer size at its center for choosing
the tilt. See Send.2, `EdgeAPI`
for the proof.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section

open Fifth
variable [Epoch]

/-- Label geometry on the wide patch. -/
structure SightEdge (f : ℋ Fibre) (x : ℋ (X 4)) : Prop where
  inside (i : ℋ ℤ) : Duct.Inside (duct f.port i) (fromPrint f.sender i x)
  time (i : ℋ ℤ) : Ev ((duct f.port i).time (fromPrint f.sender i x) = fromPrint f.sender i x 0)
  offset (i : ℋ ℤ) : K.Bd (-z) (fromPrint f.sender i x - fromPrint f.sender i 0)
  labels (i : ℋ ℤ) : Ev ((duct f.port i).labels (fromPrint f.sender i x) = printY f x)
  size : K.Bd (-z) (printY f x)
  sym : K.Sym z (-z) (printY f) x
  jac_sym : K.Sym z 0 (jac (printY f)) x

/-- Margins for choosing a good modulation box. -/
structure TiltMargins (f : ℋ Fibre) : Prop where
  jac_bd : tiltScale.Bd 0 (jac (printY f) 0)
  rows : tiltScale.Bd 0 (labelRows f 0)

class EdgeKit : Prop extends SightKit where
  wide {f : ℋ Fibre} (hf : Ev (f ∈ fibres)) {x : ℋ (X 4)} (hx : K.Bd (-z) x) :
    SightEdge f x
  margins {f : ℋ Fibre} (hf : Ev (f ∈ fibres)) : TiltMargins f
  regular {l : ℋ Loom} (hl : Ev (l ∈ looms)) : Trio.Regular tiltScale (baseTrio l)
  /-- Label coordinate 0 distinguishes addresses. -/
  address {f : ℋ Fibre} (hf : Ev (f ∈ fibres)) {q q' : ℋ (X 4)}
      (hq : K.Bd (-l) q) (hq' : K.Bd (-l) q')
      (ht : K.Lo (-l) ((q - q') 0)) (hs : K.Bd (-1.2 * l) (X.tail (q - q'))) :
    K.Lo (-l) (printY f q 0 - printY f q' 0)
  /-- Transversality of label lines, even allowing axial
  displacement of one origin. -/
  intersection {p : ℋ Bool} {f g : ℋ Fibre}
      (hf : Ev (f ∈ fibres)) (hg : Ev (g ∈ fibres))
      (hs : Ev (f.sender = p)) (hs' : Ev (g.sender = p)) (hn : Ev (f ≠ g))
      {q q' x : ℋ (X 4)} {i : ℋ ℤ} {b : ℝ}
      (hq : K.Bd (-l) q) (hq' : K.Bd (-l) q')
      (hx : K.Bd (-0.998 * a) (x - fromPrint p i 0)) :
    K.Bd b (X.tail (q - q')) →
    K.Bd b ((duct f.port i).labels x - printY f q) →
    K.Bd b ((duct g.port i).labels x - printY g q') →
    K.Bd b (q - q') ∧ K.Bd b (toPrint p i x - q)
  /-- The center modulation-direction crossing test ensures
  transverse crossing by the other duct on the spot patch. -/
  transverse {p : ℋ Bool} {f g : ℋ Fibre}
      (hf : Ev (f ∈ fibres)) (hg : Ev (g ∈ fibres))
      (hs : Ev (f.sender = p)) (hs' : Ev (g.sender = p))
      {q : ℋ (X 4)} (hq : K.Bd (-l) q)
      {v : ℋ (X 3)} (hv : K.Bd 0 v)
      (ht : K.Lo 0 ((jac (printY f) 0).tp.mv v ⬝ᵥ printRay g)) (i : ℋ ℤ) :
    K.Lo 0 ((jac (duct f.port i).labels (fromPrint p i q)).mv
      (pd 0 (duct g.port i).emb ((duct g.port i).back (fromPrint p i q))) ⬝ᵥ v)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
