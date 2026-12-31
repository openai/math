module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryRecentre

/-!
# Building compact wall developments

Here are the operations on pieces used to concatenate compact temporal
regions, retaining through-neighborhoods, and to identify them within
the greatest development. See also `Builder.Piece`.

Cf. ADd3, ADj2.2–2.3, ADl1: spacelike seams in known overlaps, crossed in
order; reaching the waveform marks in the center-based development.
Also used for the compact bulk tests and for joining at partial slices.

* `Piece.BasicAPI`: elementary operations, including re-parametrization
* `Wall.AdoptAPI`: adopting a conformal representative on a patch
* `Piece.PasteAPI`: paste pieces at ports (or splice at a more general seam)
* `Piece.ConsumeAPI`: embed pieces into the greatest development
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Matrix Topology

/-! ## Elementary operations -/

namespace Piece

class BasicAPI : Prop where
  port_of_le {k l} {D : Port} :
    D.Ok k → l ≤ k → 2 ≤ l → D.Ok l
  ok_of_le {k l} {P : Piece} :
    P.Ok k → l ≤ k → 30 ≤ l → P.Ok l
  top_of_le {k l} {P : Piece} {D f} :
    P.Top k D f → l ≤ k → 2 ≤ l → P.Top l D f
  bottom_of_le {k l} {P : Piece} {D f} :
    P.Bottom k D f → l ≤ k → 2 ≤ l → P.Bottom l D f
  foot_of_le {k l} {P : Piece} {B σ} :
    P.Foot k B σ → l ≤ k → 2 ≤ l → P.Foot l B σ
  paste_of_le {k l} {P Q R : Piece} {D f g a b} :
    P.Paste Q R k D f g a b → l ≤ k → 30 ≤ l → P.Paste Q R l D f g a b

  section_reparamOn {M : Mfd 4} {W : Wall M} {k A B σ} {φ : V 3 → V 3} :
    W.Section k B σ → IsCompact A → MapsTo φ A B → InjOn φ A →
    CdNear (flat 3) (flat 3) k φ A → (∀ x ∈ A, (jac (flat 3) (flat 3) φ x).det ≠ 0) →
    W.Section k A (σ ∘ φ)
  section_reparam {M : Mfd 4} {W : Wall M} {k B σ} {φ : V 3 ≃ₜ V 3} :
    W.Section k B σ → ContDiff ℝ k φ → ContDiff ℝ k φ.symm →
    W.Section k (φ ⁻¹' B) (σ ∘ φ)
  foot_reparamOn {P : Piece} {k A B σ} {φ : V 3 → V 3} :
    P.Foot k B σ → IsCompact A → BijOn φ A B →
    CdNear (flat 3) (flat 3) k φ A → (∀ x ∈ A, (jac (flat 3) (flat 3) φ x).det ≠ 0) →
    P.Foot k A (σ ∘ φ)
  foot_reparam {P : Piece} {k B σ} {φ : V 3 ≃ₜ V 3} :
    P.Foot k B σ → ContDiff ℝ k φ → ContDiff ℝ k φ.symm →
    P.Foot k (φ ⁻¹' B) (σ ∘ φ)

  first_reparam {M : Mfd 4} {W : Wall M} {k B σ} {φ : V 3 → V 3} {x} :
    W.Section k B σ → φ x ∈ B → ContDiffAt ℝ 1 φ x →
    W.g.first (flat 3) (σ ∘ φ) x =
      pull (W.g.first (flat 3) σ (φ x)) (jac (flat 3) (flat 3) φ x)
  dataK_reparam {M : Mfd 4} {W : Wall M} {k B σ} {φ : V 3 → V 3} {x} :
    W.Section k B σ → φ x ∈ B → 0 < W.Ω (σ (φ x)) → ContDiffAt ℝ 2 φ x →
    (jac (flat 3) (flat 3) φ x).det ≠ 0 →
    W.g.dataK (flat 3) (σ ∘ φ) x =
      pull (W.g.dataK (flat 3) σ (φ x)) (jac (flat 3) (flat 3) φ x)

alias Ok.of_le := BasicAPI.ok_of_le
alias Top.of_le := BasicAPI.top_of_le
alias Bottom.of_le := BasicAPI.bottom_of_le
alias Foot.of_le := BasicAPI.foot_of_le
alias Paste.of_le := BasicAPI.paste_of_le
alias Foot.reparamOn := BasicAPI.foot_reparamOn
alias Foot.reparam := BasicAPI.foot_reparam

end Piece

alias Port.Ok.of_le := Piece.BasicAPI.port_of_le
alias Wall.Section.reparamOn := Piece.BasicAPI.section_reparamOn
alias Wall.Section.reparam := Piece.BasicAPI.section_reparam

namespace Wall.Section
export Piece.BasicAPI (first_reparam dataK_reparam)
end Wall.Section

/-! ## Adopting a representative -/

namespace Wall

class AdoptAPI : Prop where
  /-- Near a compact set identified with a patch in a second solution,
  adopt *exactly* the ambient compact fields of that solution. Keep the
  fields unchanged as germs off a given neighborhood of that set, and
  stay in the same conformal class through the wall on the solution side. -/
  adopt {M N : Mfd 4} {W : Wall M} {X : Wall N} {k U} {K V : Set M} {f} :
    W.Local k U → IsCompact K → K ⊆ U → K ⊆ interior V → W.Copy X k K f →
    ∃ Y : Wall M, Y.mark = W.mark ∧ Y.Local k U ∧ Y.Emb W k U U id ∧
      (∀ x ∈ K, Y.h.cone =ᶠ[𝓝 x] (X.h.pullback M f).cone ∧ Y.Ω =ᶠ[𝓝 x] X.Ω ∘ f) ∧
      (∀ x ∉ V, Y.h.cone =ᶠ[𝓝 x] W.h.cone ∧ Y.Ω =ᶠ[𝓝 x] W.Ω)

namespace Local
export AdoptAPI (adopt)
end Local

end Wall

/-! ## Paste -/

namespace Piece

/-- Two pieces glued with matched germs on a seam.
Here S is a seam in the right piece Q, f maps its margin into the left piece P;
T is the part of Q included in the new entry. -/
structure Splice (P Q R : Piece) (k : ℕ∞ω) (S T : Set Q.M) (f : Q.M → P.M)
    (a : P.M → R.M) (b : Q.M → R.M) : Prop where
  ok : R.Ok k
  left : P.W.Copy R.W k P.K a
  right : Q.W.Copy R.W k Q.K b
  germ : ∀ x ∈ S, a ∘ f =ᶠ[𝓝 x] b
  inter : a '' P.K ∩ b '' Q.K = b '' S
  core : R.K = a '' P.K ∪ b '' Q.K
  entry : R.E = a '' P.E ∪ b '' T

class PasteAPI : Prop where
  /-- Paste at a port. -/
  paste {P Q : Piece} {k D f g} :
    P.Ok k → Q.Ok k → P.Top k D f → Q.Bottom k D g →
    ∃ R : Piece, ∃ a b, P.Paste Q R k D f g a b

  /-- General seam operation; allows partial entry and seams meeting other seams.
  Near each seam point the left core stays below a spacelike local cut, and
  intersection of the two cores is confined to the seam. -/
  splice {P Q : Piece} {k} {S T : Set Q.M} {f : Q.M → P.M}
      (left : P.Ok k) (right : Q.Ok k)
      (cpt : IsCompact S) (sub : S ⊆ Q.K) (maps : MapsTo f S P.K)
      (copy : Q.W.Copy P.W k S f)
      (below : ∀ x ∈ S, ∃ t, Q.W.h.TemporalAt t x ∧ ∀ᶠ y in 𝓝 x, f y ∈ P.K → t y ≤ t x)
      (seam : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, f y ∈ P.K → y ∈ Q.K → y ∈ S)
      (cpt' : IsCompact T) (sub' : T ⊆ Q.K) (cover : Q.E ⊆ S ∪ T) :
    ∃ R : Piece, ∃ a b, P.Splice Q R k S T f a b

  liftBottom {P Q R : Piece} {k D f g a b d e} :
    P.Paste Q R k D f g a b → P.Bottom k d e → R.Bottom k d (a ∘ e)
  liftFoot {P Q R : Piece} {k D f g a b B σ} :
    P.Paste Q R k D f g a b → P.Foot k B σ → R.Foot k B (a ∘ σ)
  liftTop {P Q R : Piece} {k D f g a b d e} :
    P.Paste Q R k D f g a b → Q.Top k d e → R.Top k d (b ∘ e)

namespace Ok
export PasteAPI (paste splice)
end Ok

namespace Paste
export PasteAPI (liftBottom liftFoot liftTop)
end Paste

end Piece

/-! ## Consumption -/

namespace Wall

/-- Starting from data on a slice σ on the full disk, a match at the bottom τ
of a piece, possibly spanning only part B of the disk. When only matching
a partial slice we assume margins in the matching of data over B. -/
def Match {M N : Mfd 4} (W : Wall M) (X : Wall N)
    (σ : V 3 → M) (τ : V 3 → N) (B : Set (V 3)) : Prop :=
  ∃ C, X.Section ∞ C τ ∧ B ⊆ disk ∧ (∀ z ∈ B, C ∈ 𝓝[disk] z) ∧ C ⊆ disk ∧
    (∀ z ∈ C, X.Ω (τ z) = 0 ↔ z ∉ interior disk) ∧
    (∀ z : sph 2, z.1 ∈ C → X.mark (τ z.1) = W.mark (σ z.1)) ∧
    EqOn (X.data τ).h (W.data σ).h C ∧ EqOn (X.data τ).k (W.data σ).k C

/-- Two compact pieces, above and below a section τ.
Conventions use a common ambient solution and time orientation;
we need not supply `Piece` structures themselves. -/
structure Halves {N : Mfd 4} (X : Wall N) (τ : V 3 → N) (B : Set (V 3)) (P F : Set N) :
    Prop where
  compact : IsCompact B
  compact_past : IsCompact P
  compact_future : IsCompact F
  around : X.Around ∞ (P ∪ F)
  temporal_past : ∃ t, X.h.TemporalOn t P
  temporal_future : ∃ t, X.h.TemporalOn t F
  inter : P ∩ F = τ '' B
  down : ∀ x ∈ F \ τ '' B, X.Down F x
  up : ∀ x ∈ P \ τ '' B, X.reverse.Down P x
  clock : ∀ z ∈ B, ∃ t, X.Clock τ z t ∧
    (∀ᶠ y in 𝓝 (τ z), y ∈ F → 0 ≤ t y ∧ (t y = 0 → y ∈ τ '' B)) ∧
    (∀ᶠ y in 𝓝 (τ z), y ∈ P → t y ≤ 0 ∧ (t y = 0 → y ∈ τ '' B))

end Wall

namespace Piece

class ConsumeAPI : Prop where
  /-- Consume a piece starting from the data, matching disk to disk. -/
  consume {M : Mfd 4} {W : Wall M} {U σ} {P : Piece} {τ : V 3 → P.M} :
    W.Full U → W.Whole U σ → P.Ok ∞ → P.Foot ∞ disk τ → P.W.ToFace τ →
    P.W.data τ = W.data σ → P.W.rim τ = W.rim σ →
    ∃ f, P.W.Copy W ∞ P.K f ∧ MapsTo f P.K U ∧ EqOn (f ∘ τ) σ disk

  consumePart {M : Mfd 4} {W : Wall M} {U σ} {P : Piece} {B} {τ : V 3 → P.M} :
    W.Full U → W.Whole U σ → P.Ok ∞ → P.Foot ∞ B τ → W.Match P.W σ τ B →
    ∃ f, P.W.Copy W ∞ P.K f ∧ MapsTo f P.K U ∧
      ∀ z ∈ B, f ∘ τ =ᶠ[𝓝[disk] z] σ

  /-- Two-sided version, useful e.g. for compact Cauchy stability tests. -/
  consumeHalves {M N : Mfd 4} {W : Wall M} {U σ} {X : Wall N} {τ B P F} :
    W.Full U → W.Whole U σ → X.Halves τ B P F → W.Match X σ τ B →
    ∃ f, X.Copy W ∞ (P ∪ F) f ∧ MapsTo f (P ∪ F) U ∧
      ∀ z ∈ B, f ∘ τ =ᶠ[𝓝[disk] z] σ

end Piece

namespace Wall.Full
export Piece.ConsumeAPI (consume consumePart consumeHalves)
end Wall.Full

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
