module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.Projection
public import OAI.AlgebraicGeometry.ZilberPink.Pink.InducedLevel
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PointedDomainMap

/-!
# Map at levels
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PointedDomain.Hom
variable {m n : PointedDomain}

lemma level (r : m.Hom n) (K : m.Level) (L : n.Level)
    (h : ∀ k ∈ K.val, r.φ.af k ∈ L.val) :
    (∀ g ∈ m.Gamma K, r.φ g ∈ n.Gamma L) ∧
    ∀ s : System, ∃ f : m.Base s K → n.Base s L,
      Morph f ∧ ∀ x, f (m.proj s K x) = n.proj s L (r.onDom x) := by
  constructor
  · intro g hg
    obtain ⟨a,b,c⟩ := (mem_Gamma g).mp hg
    have d := h _ c
    rw [r.φ.af_diag] at d
    exact (mem_Gamma _).mpr ⟨r.moves a,(r.φ.pts ℚ ⟨_,b⟩).property,d⟩
  intro s
  have e (x) :
      s.map r.toHom K L h (m.proj s K x).val =
      (n.proj s L (r.onDom x)).val := by
    simp only [proj,System.map_proj,QGrp.Hom.af_one]; rfl
  have t (y : m.Base s K) : s.map r.toHom K L h y.val ∈ connectedComponent ((s.S n.D L).proj 1 n.p) := by
    obtain ⟨x,rfl⟩ := m.proj_surj s K y
    rw [e]
    exact Subtype.property _
  exact ⟨fun y => ⟨_,t y⟩, morph_subtype_iff.mpr ((s.morph_map ..).comp imm_val.morph),
    fun x => Subtype.ext (e x)⟩
