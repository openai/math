module
public import OAI.NumberTheory.BSD.RADCOM.C13.AmpDefs
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle

/-!
# Joint cuts for amplification
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Amp

open Sheet OAI.NumberTheory.HeckeWeil.AR Pen

variable {T : Tower} {W : Coh} {d : ℕ}
variable {M : Marks d} {B : Pen T W.C} {N : HMat ℕ → W.G.Cut}
variable {ta tw : ℚ} {ν ρ : ℝ}

/-- Combined hypotheses for amplification. -/
structure Context (M : Marks d) (B : Pen T W.C) (ta tw : ℚ) (ν ρ : ℝ)
    (N : HMat ℕ → W.G.Cut) : Prop extends Background M B ta tw ν ρ where
  joint : Joint M B ta tw N
  conservedN : Conserved M ta tw (B.cutDeg N)

lemma Joint.induct [W.Metric] {P : (HMat ℕ → W.G.Cut) → Prop}
    (full : P B.gen.full)
    (primary : ∀ X, Primary M B ta tw X → P X)
    (inf : ∀ X Y, P X → P Y → P (X ⊓ Y))
    (congr : ∀ X Y, B.dom.EqOn X Y → P X → P Y)
    (h : Joint M B ta tw N) : P N := by
  obtain ⟨ι,hι,X,hx,he⟩ := h
  refine congr _ _ (fun _ hu => (he _ hu).symm) ?_
  clear he
  revert X
  let motive := fun (ι : Type) => ∀ (X : ι → HMat ℕ → W.G.Cut),
    (∀ i, Primary M B ta tw (X i)) → P (fun u => meets (B.gen.full u) (fun i => X i u))
  refine Finite.induction_empty_option (P := motive) ?_ ?_ ?_ ι
  · intro _ _ e ih X hx
    exact congr _ _ (fun u _ => meets_comp_surjective _ (fun i => X i u) e.surjective)
      (ih (X ∘ e) (fun _ => hx _))
  · intro X hx; simpa only [meets_empty] using full
  · intro _ _ ih X hx
    refine congr _ _ ?_ (inf _ _ (ih (X ∘ some) (fun _ => hx _)) (primary _ (hx none)))
    intro u _
    simp only [Pi.inf_apply, meets_option, Function.comp_apply]
    rw [inf_comm (B.gen.full u), meets_inf_left, inf_comm]

namespace Context

variable (h : Context M B ta tw ν ρ N)
include h

lemma reg [W.Metric] : B.RegCut N :=
  h.joint.induct h.bun.regCut_full (fun _ hp => hp.reg) (fun _ _ => RegCut.inf)
    (fun _ _ he hx => hx.congr he)

lemma lex [W.Metric] : B.gen.LexCut N :=
  h.joint.induct B.gen.lexCut_full (fun _ hp => hp.flat.toLexCut)
    (fun _ _ => LexCut.inf) (fun _ _ he hx => hx.congr fun _ hu => he hu)

lemma ex : B.gen.Ex := h.toEx.gen

lemma free : M.free ⊆ B.supp := h.supp ▸ M.free_subset_all

lemma free_slice {A} (ha : A ∈ B.dom) : (B.slice M.free A).dom = Pen.all M.free := by
  ext u
  change (u.Width _ ∧ u+A ∈ B.dom) ↔ u.Width M.free
  rw [h.dom_eq] at ha ⊢
  rw [and_iff_left_iff_imp, add_comm]
  exact mixedDom.add_free ha h.marks.disjoint

variable {a w : Fin d → ℚ} (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i)
include ha hw

lemma diag : M.diag a w ∈ B.dom := h.dom_eq.ge (h.marks.diag_mem ha hw)

lemma center (t) : M.center a w t ∈ B.dom := h.dom_eq.ge (h.marks.center_mem ha hw t)

lemma put_diag : (W.slope (B.obj (M.diag a w))).put 0 = 0 := by simpa using h.put ha hw 0

end Context
end OAI.NumberTheory.BSD.RADCOM.C13.Amp
