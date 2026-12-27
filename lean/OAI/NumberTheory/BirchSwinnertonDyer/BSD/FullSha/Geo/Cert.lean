module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Mask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks.Rat

/-!
# Localization certificate in the arithmetic category

This is the interface from lifting packets to localization.

`R`: one comparison (ratio of two transports).
`B`: site blocks.
`off`: probe offset score.
`e`: endpoint difference.

We specify a full sublattice realizing the offset via slopes. Relative to
this lattice, R must have globally low pole. At each archimedean v, we
also require its subrectangles for far pairs of cells to have low pole
there even as maps into the lattice scaled down by `buffer`.

Nonarchimedean and residual poles need no special local hypotheses, as
the dial mask itself is via an archimedean modification.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo

open P2 P2.H
open _root_.CategoryTheory CategoryTheory

variable {A : Arith} [Shifts A] {k : Knob} {s : Stage k} {K : Level}
variable {Y : Type} [AddCommGroup Y] {Site : Type} [Fintype Site]
variable {M : A.C}

section

variable (b : BinGame s K Y) (d : Grain) (label : Site → Y)
  (B : Blocks Site (End M)) (off : SimpleScore (Cut M)) (R : RIso M M) (e : Y)

structure CertWitness (P : Subobject M) (δ : IPlace K → ℝ) : Prop where
  full : liftCut P = ⊤
  split : B.Split P
  pitch : ∃ c, tone P = (off.toScore.scale (strength s)).shift c
  global : ((RIso.lattice P full).symm.conj R.hom).pole ⊤ ≤
    10 * strength s * s.P ^ (-3 * d.c k)
  nonneg : ∀ v, 0 ≤ δ v
  budget : ∑' v, δ v ≤ 100 * strength s * s.P ^ (-3 * d.c k)
  far (v : IPlace K) : ∃ c : Cells b d label v e, ∀ i j, ¬ c.near i j →
    ((RIso.lattice P full).symm.conj
      (B.rat.sel (c.target ⁻¹' {j}) * R.hom * B.rat.sel (c.source ⁻¹' {i}))).debt
        (A.shiftAt K (.infinite v)).zone 0 (buffer A s) ≤ δ v

def Cert : Prop := ∃ P δ, CertWitness b d label B off R e P δ

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
