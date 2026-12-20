module

public import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Tiles
public import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Advance

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Terrain
open Sheet OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

abbrev Sites (p : Param) (Λ : Type) := Duo.Sites p.d Λ
abbrev Vt (W : Coh) (p : Param) (Λ : Type) := Duo.Vt W p.d Λ
abbrev Hz (W : Coh) (p : Param) (Λ : Type) := Duo.Hz W p.d Λ

variable {W : Coh} {Λ R : Type} {p : Param}

/-- Horizontal layer at site t and threshold e.
`K : R → Cut` is the family on the lodge's packet and separator,
`atSite` maps labels to the site offsets. Here expressed generally,
so as to allow comparison with another horizontal register. -/
def layer [AddCommGroup Λ] (H : Hz W p Λ) (K : R → W.G.Back.Cut)
    (atSite : R → Sites p Λ) (t : Sites p Λ) (e : ℝ) : W.G.Back.Cut :=
  sSup { U | ∃ r x, 0 ≤ x ∧ (∑ i, x i) ≤ e ∧ U = K r * H.rect (t + atSite r) x }

variable [AddCommGroup Λ] [Fintype R]

/-- The blend cut, in Loom tensor order (V, H, spectator).
We swap when producing placement cuts in Escarp tensor order
(V, spectator, H). -/
def blend (V : Vt W p Λ) (H : Hz W p Λ) (K : R → W.G.Back.Cut)
    (atSite : R → Sites p Λ) (c e : ℝ) : Drum.Thread W :=
  fun B u => Finset.univ.sup fun r =>
    Duo.cone V H (atSite r) e (slope c) B u * K r

variable [AddCommGroup R]

/-- Horizontal data at grid locations and ambient fraction estimates. -/
structure Site (L : Lodge W R) (H : Hz W p Λ)
    (atSite : R →+ Sites p Λ) : Prop extends H.Good where
  matchE : H.E = L.Z.E
  sector (r : R) : L.Z.part r = H.rect (atSite r) (capD p (A p))
  same (t e) : len (layer H L.K atSite t e) = len (layer H L.K atSite 0 e)
  rank : len (layer H L.K atSite 0 (gate p)) ≤ W.r L.U * (L.theta + 1 / p.L ^ 5)

variable [W.Here]

/-- Ability to build a vertical ridge at any mesh, plus length information. -/
structure Cliff (V : Vt W p Λ) (rel : Setoid R)
    (atSite : R →+ Sites p Λ) (pr : Nat.Primes) (w : ℝ) : Prop extends V.Good where
  prime : V.D.p = pr
  mass (B u t δ) (hδ : δ ∈ Set.Icc 0 w) :
    len (V.rect t (fun _ => δ) B u) = W.r (V.D.S B u) * (δ / w) ^ p.d
  ridge (m : ℕ) (hm : 0 < m) : ∃ Z : Ridge W R, Z.Good V.D rel ∧
    Z.M = height p w ∧ ∀ r s B u,
      Z.tier r s B u = (tiles p w m s).sup
        (fun j => V.rect (atSite r) (face p w j) B u)

/-- Active threshold and cone hypotheses. -/
structure Summit (L : Lodge W R) (V : Vt W p Λ) (H : Hz W p Λ)
    (atSite : R →+ Sites p Λ) (w c e : ℝ) : Prop where
  gate : ZoneOK p e
  advances (r : R) (B : Box) (hb : B ≤ active p c) :
    Duo.Advances V H (atSite r) w (A p) e (slope c) B 0
  cost :
    let B := active p c
    let U := blend V H L.K atSite c e B B.mass
    let bundle := V.D.S B B.mass * H.E * (L.pkt * L.sep)
    W.Regular bundle U ∧ W.cost bundle U ≤ p.L * W.r bundle

class Climb : Prop where
  escarp {W : Coh} [W.Here] {Λ R : Type} [AddCommGroup Λ] [Infinite Λ]
    [Fintype R] [AddCommGroup R]
    {p : Param} {L : Lodge W R} {pr : Nat.Primes}
    (lg : L.Good (W.place pr)) (lp : logPrime pr ≤ p.T * p.P)
    (H : Hz W p Λ) (atSite : R →+ Sites p Λ)
    (site : Site L H atSite)
    (matched : ∀ (w : ℚ), 0 < w → ∃ V : Vt W p Λ, Cliff V L.rel atSite pr w ∧
      ∀ ⦃c h : ℝ⦄, Wide p w c h → ∃ e, Summit L V H atSite w c e) :
    L.Escarp p pr

end OAI.NumberTheory.BSD.RADCOM.C14.Terrain
