module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.TestAct.TestWarp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam.Vicinal
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Matrix

/-!
# Local lattice transport on a seam

Specification by a matrix on scalar caps, lifting the decoded
transition of coefficients across a sufficiently short seam.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Local
open scoped LiftChain
open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}

  {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Local.Venue

variable (V : Venue p W) {d d' : Paint K}

abbrev towerCap (d : Paint K) : LiftChain R :=
  W.cap [V.tx] {V.cut} d

abbrev towerUp (h : d ≤ d') : V.towerCap d ⟶l V.towerCap d' :=
  W.capUp [V.tx] {V.cut} h

abbrev up (n : ℕ) (h : d ≤ d') : V.cap n d ⟶d V.cap n d' :=
  (V.towerUp h).f n

variable {V}

abbrev PairGood.badges (g : V.PairGood) (F : GField) (r s : F.G) (n d) :
    End (V.cap n d) :=
  V.capL n d (badge p F r).ind * g.Ract n d (badge p F s).ind

abbrev PairGood.tag (g : V.PairGood) (nn : 0 ≤ V.e)
    (F : GField) (σ r s : F.G) (n d) :=
  (V.pieceMap nn F σ n d).comp (g.badges F r s n d)

end Local.Venue

namespace ENV.Shader

variable (S : Shader p ι)

/-- Local lattice transport by the seam y → x in V.
In étale coordinates it is ρ applied at any possible label,
mod pⁿ on layer n. And on sectors there is a formula in any test. -/
structure Hop (V : Venue p W) (ax cx ay cy : ℝ) {d d' : Paint K}
    (M : Matrix ι ι (V.towerCap d ⟶l V.towerCap d')) : Prop where
  le : d ≤ d'
  comm_left (i j n a) :
    ((M i j).f n).comp (V.capL n d a) = (V.capL n d' a).comp ((M i j).f n)
  comm_right (g : V.PairGood) (i j n a) :
    ((M i j).f n).comp (g.Ract n d a) = (g.Ract n d' a).comp ((M i j).f n)
  ethical (g : V.PairGood) (nn : 0 ≤ V.e)
      (n) {D} (higher : d' ≤ D) (F : GField) (σ r s : F.G)
      (L : Matrix ι ι ℤ)
      (labelled : ∀ z, label p F r s z = σ →
        CongMat ((p : ℤ_[p]) ^ n) (S.ρ z) (L.map (Int.castRingHom _)))
      (u : ι → V.cap n D) (v : ι → V.cap n d)
      (hu : ∀ i, matVec ((S.P ay).map (g.Ract n D)) u i =
        (g.Ract n D (S.Q cy)).f ((V.up n (le.trans higher)).f (v i)))
      (i : ι) :
    (g.tag nn F σ r s n D).f
      (matVec ((S.P ax).map (V.capL n D))
        (matVec (L.map (Int.castRingHom _)) u) i) =
    (g.tag nn F σ r s n D).f
      ((V.capL n D (S.Q cx)).f
        ((V.up n higher).f (matVec (M.map (·.f n)) v i)))
  formula {b} {I J : Gap p} {w : ℤ} (N : TestAct V b I J w)
      (over : ∀ n, V.OverCap n [V.tx] {V.cut} d')
      {ax' cx' ay' cy' : Cut}
      (hax : ∀ z ∈ I.zone, ix p ax z = ax')
      (hcx : ∀ z ∈ I.zone, ix p cx z = cx')
      (hay : ∀ z ∈ J.zone, ix p ay z = ay')
      (hcy : ∀ z ∈ J.zone, ix p cy z = cy')
      {c : N.A} {F : Matrix ι ι N.A}
      (quote : S.Quotes N.T w ax' cx' ay' cy' c F)
      (i j : ι) :
    (N.warpCap over c).comp (M i j) =
      (N.warpCap over (F i j)).comp (V.towerUp le)

/-- Availability of hops across eligible seams, after paying a
fixed multiple of seam height in x timer units. -/
def Hops (g : Gleam p W (tack K)) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∀ ⦃x y : ℕ⦄ ⦃e : Seam K⦄ ⦃l h b ax cx ay cy⦄
    ⦃d d' : Paint K⦄, x ≠ y → e.Sash l h b → 0 < b →
    S.Eligible l h b ax cx ay cy →
    d + timer p (tack K x) (T * b) ≤ d' →
    ∃ M, S.Hop (g.venue x y e) ax cx ay cy (d := d) (d' := d') M

end ENV.Shader
end OAI.NumberTheory.Langlands.BlochKato.TP
