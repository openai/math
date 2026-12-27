module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Rain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tile
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Block.Genesis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Factorial.Factorial


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
open Spectrum Compression

universe u v
variable {K : Type} [Fintype K]

/-- Simultaneous spectral conclusions. With syntax attached:
`p.score` has all the equations and shifts of the Prelude language,
in particular it has `p.teich` with `p.harmonic`. -/
structure Concert (P : K → Pencil) (q : Quartet) : Prop where
  sharp : q.Sharp.{0,0}
  result (z : Ribbon) (I : Type) [Fintype I] [Nonempty I] :
    ∃ p : Prelude P I z, p.kanon.arithmetic.Unison.{u,v} q ∧
      Realizes.{0,0} p.score.shifts (allowance K) dyadic ∧
      ∃ Q : Probe.{0}, Q.Saturated ∧ Nonempty (Output p.score Q)

variable {P : K → Pencil}

lemma Concert.assembly {q} (h : Concert.{u,v} P q) :
    Assembly.{u,v} P q.short := by
  intro I _ _
  obtain ⟨p,rigid,_,Q⟩ := h.result (Classical.ofNonempty : Ribbon) I
  exact ⟨_,p.teich,rigid.rigid,Q⟩


/-- In the form used in P2: the quartet is specifically that
of a given tile package at unit widths. -/
theorem concert {f : Factorial} (t : TilePackage.{0} f P)
    (hg : ∀ k, (P k).IsGeom) :
    Concert.{u,v} P (Quartet.of (t.T.wire 1).square) := by
  refine ⟨⟨_,_,_,_,inferInstance,_,?_,rfl⟩,?_⟩
  · simpa [Rectangle.factor] using t.sharp 1 (by simp)
  · intro z I _ _
    obtain ⟨B⟩ := Block.exists hg t z I
    obtain ⟨r,_,snap⟩ := B.recital
    obtain ⟨l⟩ := Master.playlist.{u,v} r.toMaster
    let g : Song.{u,v} r := ⟨l⟩
    have a := g.realizes B.atlas
    exact ⟨_,g.unison snap,a,extension (a.mono (allowance_le K) (Set.subset_univ _))⟩

theorem simultaneous [Nonempty K] (hg : ∀ k, (P k).IsGeom) :
    ∃ q, Concert.{u,v} P q := by
  obtain ⟨t⟩ := tile_exists default P hg
  exact ⟨_,concert t hg⟩

theorem concert_assembly {f : Factorial} (hg : ∀ k, (P k).IsGeom)
    (t : TilePackage.{0} f P) :
    Assembly.{u,v} P (t.T.wire 1).square.pairTable :=
  Quartet.short_of (t.T.wire 1).square ▸ (concert t hg).assembly

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
