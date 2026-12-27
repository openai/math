module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Spectra
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.LawAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactAPI

/-!
# Scalar matrices from purity in weight one
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
open BSD Matrix Filter Module Common Abelian
open scoped Kronecker Topology

variable {K : Type} [Field K] [NumberField K] [Places K]
  {n : Type} [Fintype n] [DecidableEq n]
  {V : Stack (Galois K) n} {ok : (standard K).V → Prop}

theorem Glows.scalars (h : Glows (standard K) V ok 1) (c : View) (z : ℂ) (hz : z ≠ 0) :
    ∃ x : zcl (V c).range, x.val.val = z • 1 := by
  obtain ⟨v, hv⟩ := (h.purity c).pureAt.exists
  obtain ⟨x, hx⟩ := deligne_scalar zclosed_zcl (zfactor (V c) v.arithFrob)
    (q := v.q) (by exact_mod_cast v.one_lt_q) hz
  have e := hx _ (Rho.regular_ofGL _) 1 fun a ha => hv.norm a ha (.id ℂ)
  rw [pow_one] at e
  exact ⟨x, toLinAlgEquiv'.injective (by rw [map_smul, map_one]; exact e)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
