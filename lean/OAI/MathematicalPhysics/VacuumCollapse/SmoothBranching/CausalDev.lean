module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSurfaceDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchData

/-!
# Cauchy developments

See introduction of the manuscript: M is the maximal globally hyperbolic
development; uniqueness is understood throughout (Choquet-Bruhat–Geroch).

We use the universal property of M as in the first bullet of [V, §A6.3].
(This alone characterizes M; we do not need additional consequences
there like one-sided comparison or embeddings for restricted data.)
M is smooth;
any development of the same data embeds into M, including competitors
of finite regularity (metric C⁴⁰, transition maps C⁴¹, marked Cauchy
surface parametrization C⁴⁰). Developments are two-sided. The embedding
respecting the marking is automatically unique on its domain; in
particular M is unique up to unique marked isometry. These lemmas are
in DevAPI; see MaximalAPI for a criterion to prove maximality by
signals from high curvature.

This is *not* the maximality among all smooth vacuum extensions in A(4).

Work with small manifolds as elsewhere. This universe
convention does not restrict the usual Hausdorff second countable spacetimes
up to renaming points (a countable atlas already bounds cardinality). As in
Lor.Base, one can use open submanifolds; in particular any smooth manifold
(respectively C⁴¹ manifold) is allowed as its own ambient manifold
(region = univ). The marking keeps
the Cauchy surface parametrized, the data being literal fields on ℝ³, not a
diffeomorphism class.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Topology
open scoped ContDiff

namespace Lor

variable {N : Mfd 4}

/-- First and second fundamental forms of the marked surface, with
second form −g(normal, ∇dσ) and normal future unit (paper convention). -/
def data (g : Lor N) (σ : V 3 → N) : Data :=
  fun x => (g.first (flat 3) σ x, g.dataK (flat 3) σ x)

lemma data_h (g : Lor N) (σ : V 3 → N) : (g.data σ).h = g.first (flat 3) σ := rfl

lemma data_k (g : Lor N) (σ : V 3 → N) : (g.data σ).k = g.dataK (flat 3) σ := rfl

/-- Globally hyperbolic development (use with k≥2). Cauchy property of the marked
surface is part of the definition. The surface is an embedding; positivity
of its induced metric already forces injectivity of its differential. -/
structure DevAt (g : Lor N) (k : ℕ∞ω) (U : Set N) (σ : V 3 → N) : Prop
    extends g.Vacuum k U where
  cd : CdOn (flat 3) N k σ univ
  embedding : IsEmbedding σ
  spacelike : ∀ x, ((g.data σ).h x).PosDef
  cauchy : g.Cauchy U (range σ)

lemma DevAt.mem {g : Lor N} {k : ℕ∞ω} {U : Set N} {σ : V 3 → N}
    (h : g.DevAt k U σ) (x : V 3) : σ x ∈ U :=
  h.cauchy.subset (mem_range_self _)

/-- Smooth globally hyperbolic development. -/
abbrev Dev (g : Lor N) (U : Set N) (σ : V 3 → N) : Prop :=
  g.DevAt ∞ U σ

lemma DevAt.of_le {g : Lor N} {U : Set N} {σ : V 3 → N} {k j : ℕ∞ω}
    (h : g.DevAt k U σ) (hk : j ≤ k) : g.DevAt j U σ where
  toVacuum := h.toVacuum.of_le hk
  cd := h.cd.of_le hk
  embedding := h.embedding
  spacelike := h.spacelike
  cauchy := h.cauchy

/-- Maximal globally hyperbolic development. -/
structure MG (g : Lor N) (U : Set N) (σ : V 3 → N) : Prop extends toDev : g.Dev U σ where
  terminal40 {N' : Mfd 4} {g' : Lor N'} {U' : Set N'} {σ' : V 3 → N'} :
    g'.DevAt 40 U' σ' → g'.data σ' = g.data σ →
    ∃ f : N' → N, g'.IsoEmb g 40 U' U f ∧ f ∘ σ' = σ

end Lor

namespace Cau

class DevAPI : Prop where
  /-- Smooth-category target for smooth competitors. -/
  terminal {N : Mfd 4} {g : Lor N} {U : Set N} {σ : V 3 → N} :
    g.MG U σ → ∀ {N' : Mfd 4} {g' : Lor N'} {U' : Set N'} {σ' : V 3 → N'},
    g'.Dev U' σ' → g'.data σ' = g.data σ →
    ∃ f : N' → N, g'.IsoEmb g ∞ U' U f ∧ f ∘ σ' = σ
  /-- Uniqueness of marking-preserving maps (in fact any two local
  isometries agreeing on the Cauchy surface agree throughout). -/
  unique {M N : Mfd 4} {g : Lor M} {U : Set M} {σ : V 3 → M}
      {h : Lor N} {W : Set N} {f f' : M → N} {k : ℕ∞ω} :
    g.DevAt k U σ → 2 ≤ k → h.Regular k W →
    g.LocalIso h k U W f → g.LocalIso h k U W f' →
    f ∘ σ = f' ∘ σ → EqOn f f' U
  /-- Uniqueness of MG up to marked isometry. -/
  equiv {M N : Mfd 4} {g : Lor M} {U : Set M} {σ : V 3 → M}
      {h : Lor N} {W : Set N} {τ : V 3 → N} :
    g.MG U σ → h.MG W τ → g.data σ = h.data τ →
    ∃ (f : M → N) (f' : N → M),
      g.IsoEmb h ∞ U W f ∧ h.IsoEmb g ∞ W U f' ∧
      f ∘ σ = τ ∧ f' ∘ τ = σ ∧
      EqOn (f' ∘ f) id U ∧ EqOn (f ∘ f') id W
  /-- A smooth development into which MG embeds is itself MG. -/
  of_embeds {M N : Mfd 4} {g : Lor M} {U : Set M} {σ : V 3 → M}
      {h : Lor N} {W : Set N} {τ : V 3 → N} :
    g.MG U σ → h.Dev W τ → g.data σ = h.data τ →
    ∀ f : M → N, g.IsoEmb h ∞ U W f → f ∘ σ = τ → h.MG W τ

end Cau

namespace Lor.DevAt
export Cau.DevAPI (unique)
end Lor.DevAt

namespace Lor.MG
export Cau.DevAPI (terminal equiv of_embeds)
end Lor.MG

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
