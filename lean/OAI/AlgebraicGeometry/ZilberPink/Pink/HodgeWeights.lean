module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.FiltrationLimits
public import OAI.AlgebraicGeometry.ZilberPink.Pink.GroupLimits

/-!
# Weights and alignment for a Hodge homomorphism

Tools in `DeligneAction`, `FiltrationLimits` specialized to defining representation.

Related: `OAI.NumberTheory.Transcendence.MixedTate.Jets.Datum.Weight` for stabilizing a flag in the pure case,
and `OAI.NumberTheory.Transcendence.Groups.Hodge.Growth` for one-way filtered maps under
a determinant hypothesis; we test maps together with their inverses.

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix DirectSum Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

lemma QGrp.mat_mul (G : QGrp) (a b : G) : G.mat (a*b) = G.mat a * G.mat b := rfl

lemma QGrp.mat_one (G : QGrp) : G.mat 1 = 1 := rfl

namespace Hodge
variable {G H : QGrp} (h : Hodge G)

/-- Hodge representation on defining space. -/
def hue : DeligneAction G.V where
  act := (tautRep G.sub).comp h.hom
  regular := (coeffRegular_taut _).comp h.regular

lemma hue_act (s : SDel) (v) : h.hue.act s v = G.mat (h s) *ᵥ v := rfl

lemma F_eq : h.F = h.hue.F := by
  funext p
  apply le_antisymm
  · refine iSup_le fun q => iSup_le fun hq => iSup_le fun j => ?_
    have le : h.hue.piece (q,j) ≤ h.hue.F p := le_part _ _ hq
    exact Submodule.span_le.mpr fun _ hx => le (h.hue.mem_piece.mpr hx)
  · refine part_le ?_
    rintro ⟨q,j⟩ hq
    refine le_iSup_of_le q (le_iSup_of_le hq (le_iSup_of_le j ?_))
    exact fun _ hx => Submodule.subset_span (h.hue.mem_piece.mp hx)

lemma shade_iff (c : FiltrationLimits) (g : G) (h' : Hodge G) :
    (∀ n x, x ∈ c.step h.hue n ↔ G.mat g *ᵥ x ∈ c.step h'.hue n) ↔
    ∃ a, Tendsto (fun t => h' (c.path t) * (g * (h (c.path t))⁻¹)) drip (𝓝 a) := by
  have test (h h' : Hodge G) (g : G) :
      (∀ n x, x ∈ c.step h.hue n → G.mat g *ᵥ x ∈ c.step h'.hue n) ↔
      ∃ A, Tendsto (fun t => G.mat (h' (c.path t) * (g * (h (c.path t))⁻¹))) drip (𝓝 A) := by
    rw [exists_lim_matrix]
    simpa only [hue_act, mulVecLin_apply, mulVec_mulVec, map_inv, QGrp.mat_mul] using
      c.filtered_iff h.hue h'.hue (G.mat g).mulVecLin
  rw [QGrp.exists_lim_iff]
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
  rw [← test, ← test]
  constructor
  · intro e
    refine ⟨fun n x => (e n x).mp, ?_⟩
    intro n x hx
    rwa [e,mulVec_mulVec,← G.mat_mul,mul_inv_cancel,G.mat_one,one_mulVec]
  · rintro ⟨l,r⟩ n x
    refine ⟨l n x, fun hx => ?_⟩
    simpa only [mulVec_mulVec,← G.mat_mul,inv_mul_cancel,G.mat_one,one_mulVec] using r n _ hx

lemma align_iff (g : G) (h h' : Hodge G) :
    Align g h h' ↔ ∃ a, Tendsto (fun t => (h' (t,1))⁻¹ * g * h (t,1)) drip (𝓝 a) := by
  have eq  : FiltrationLimits.hodge.path = fun t => (t,(1 : ℂˣ))⁻¹ :=
    funext fun _ => Prod.ext rfl (inv_one.symm)
  simp only [Align,F_eq]
  have e := h.shade_iff .hodge g h'
  rw [eq] at e
  simpa only [map_inv, inv_inv, mul_assoc, FiltrationLimits.hodge_step] using e

variable {h h'} {g : G}

lemma Align.map (e : Align g h h') (f : G.Hom H) :
    Align (f g) (h.map f) (h'.map f) := by
  rw [align_iff] at *
  obtain ⟨a,e⟩ := e
  exact ⟨_, ((f.continuous.tendsto _).comp e).congr
    (fun t => by rw [Function.comp_apply,map_mul,map_mul,map_inv]; rfl)⟩

lemma align_inj (f : G.Hom H) (hf : Function.Injective f) (g : G) (h h' : Hodge G) :
    Align (f g) (h.map f) (h'.map f) ↔ Align g h h' := by
  rw [align_iff, align_iff, exists_lim_closed (f.closedEmbedding hf)]
  simp only [map_mul,map_inv]
  rfl

lemma align_one_iff : Align 1 h h' ↔ h.F = h'.F := by
  simp only [Align, QGrp.mat_one, one_mulVec, funext_iff, SetLike.ext_iff]

lemma Align.inv (e : Align g h h') : Align g⁻¹ h' h := by
  intro n x
  rw [e,mulVec_mulVec,← G.mat_mul,mul_inv_cancel,G.mat_one,one_mulVec]

lemma Align.mul {h'' : Hodge G} {g' : G} (e : Align g h' h'') (e' : Align g' h h') :
    Align (g * g') h h'' := by
  intro n x
  rw [e',e,mulVec_mulVec,G.mat_mul]

lemma align_of_conj (e : ∀ s, h' s = g * h s * g⁻¹) : Align g h h' := by
  rw [align_iff]
  simp only [e,_root_.mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  exact ⟨_,tendsto_const_nhds⟩
