module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Piece
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Bridge

/-!
# Shadow at a level

Scale algebra for the TP lower bound.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Studio DC Function

variable {R T : Type} [Ring R] [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {F : Fabric R T} {a : Dust F} {K : Set T} {t : T}

namespace Dust

/-- A projection to another fabric identifying its stalks with the residue window. -/
structure Shadow (a : Dust F) (p : ℕ) (V : Fabric R T) (f : F.A ⟶d V.A) :
    Prop extends a.OK where
  hp : 1 < p
  reduction : F.Goes V f
  epi (t : T) : Surjective (reduction.atW t).f
  ker {x} : x ∈ a.parent.space → (f.f x = 0 ↔ x ∈ (a.zone p).space)

namespace Shadow

variable {p : ℕ} {V : Fabric R T} {f : F.A ⟶d V.A}
  (h : a.Shadow p V f)

section
omit [AddCommGroup T] [IsOrderedAddMonoid T]

/-- Comparison isomorphism on stalks and slots. -/
def compare : (a.residue p).A ⟶d V.A :=
  ((a.zone p).inside a.parent).liftQ (f.comp a.parent.incl)
    (fun x hx => (h.ker x.2).mpr hx)

lemma compare_cut (x : a.parent.cx) :
    h.compare.f (((a.zone p).cut a.parent).f x) = f.f x.val := rfl

lemma compare_inj : Injective h.compare.f := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x,rfl⟩ := (a.zone p).cut_surj a.parent x
  intro e
  exact (Sub.cut_zero _ _ x).mpr ((h.ker x.2).mp e)

lemma compare_goes : (a.residue p).Goes V h.compare := by
  rintro t _ ⟨x,hx,rfl⟩
  exact h.reduction t hx

lemma compare_w_bijective (t) : Bijective (h.compare_goes.atW t).f := by
  constructor
  · exact fun _ _ e => Subtype.ext (h.compare_inj (Subtype.ext_iff.mp e))
  · intro y
    obtain ⟨x,rfl⟩ := h.epi _ y
    exact ⟨⟨_,⟨_,h.cover t x.2⟩,x.2,rfl⟩,rfl⟩

/-- Compare from bridge directly. -/
def «seal» : a.bridge.A ⟶d V.A :=
  h.compare.comp (h.toOK.chroma h.hp)

lemma seal_gate (x : a.post.A) : h.seal.f (a.gate.f x) = f.f (a.prior.f x) := rfl

lemma seal_inj : Injective h.seal.f :=
  h.compare_inj.comp (h.toOK.chroma_inj _)

lemma seal_goes : a.bridge.Goes V h.seal :=
  h.compare_goes.comp (h.toOK.chroma_goes _)

lemma seal_w_gate (x : (a.post.w t).cx) :
    (h.seal_goes.atW t).f ((a.gate_goes.atW t).f x) =
    (h.reduction.atW t).f ((a.prior_goes.atW t).f x) := rfl

end

omit [IsOrderedAddMonoid T] in
lemma seal_slot_gate (x : a.post.slot K t) :
    (h.seal_goes.map K t).f ((a.gate_goes.map K t).f x) =
    (h.reduction.map K t).f ((a.prior_goes.map K t).f x) := by
  obtain ⟨x,rfl⟩ := a.post.rf_surj _ _ x
  rfl

omit [IsOrderedAddMonoid T] in
lemma compare_slot_bijective (K t) : Bijective (h.compare_goes.map K t).f := by
  exact iso_slot h.compare_goes h.compare_inj (fun _ => (h.compare_w_bijective _).2) K t

lemma seal_slot (g : a.Good K) (t) : Injective (h.seal_goes.map K t).f := by
  let m := h.toOK.chroma_goes h.hp
  have e : h.seal_goes.map K t = (h.compare_goes.map K t).comp (m.map K t) :=
    Hom.ext_apply (h.compare_goes.map_comp m K t)
  rw [e]
  exact (h.compare_slot_bijective K t).1.comp
    ((h.toOK.chroma_vertical h.hp).inj (g.noise_reg _) t)

lemma seal_mono (g : a.Good K) (t i) (hv : ((a.noise p).slot K t).Van (i-1)) :
    Injective ((h.seal_goes.map K t).H i) := by
  let m := h.toOK.chroma_goes h.hp
  have e : h.seal_goes.map K t = (h.compare_goes.map K t).comp (m.map K t) :=
    Hom.ext_apply (h.compare_goes.map_comp m K t)
  rw [e, Hom.comp_H]
  exact (Hom.quasi_of_bijective _ (h.compare_slot_bijective K t) i).1.comp
    (g.chroma_mono h.hp t i hv)

end Shadow

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
