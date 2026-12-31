module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Capture

import OAI.NumberTheory.Langlands.BlochKato.Cal.Support
import OAI.NumberTheory.Langlands.BlochKato.Cal.Exposure.ExposureLaw
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Snapshot docks

The passive circuit fulfills all dummy duties even with arbitrary
left padding in the chart. We can also gate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open _root_.Matrix EN Lab Probability.Langlands.Cov Filter

variable {I κ m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
  {E : κ → Type} {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {X : I → Geo finiteKit} {Ω : I → Type}
  {U : UFrame I} {r : ℝ} {c : Tapestry E W X}
  {e : ∀ i, Eye (X i) (Ω i)} {w : ∀ i, Ω i}

lemma Resolves.left_pad {A B : Lab finiteKit} {X : Geo finiteKit} {Ω : Type} {e : Eye X Ω}
    (he : Resolves e) (x : State X A) (y : State X B) {t : Tone B} (ht : t.Good) (w) :
    e.J (x ⊗ₑ y) ((0 : Tone A).product t) w = e.J y t w := by
  have h : (0 : Tone A).product t =
      Tone.pull (Gate.swap A B) (t.product (Tone.full A 0)) := by
    rw [Tone.full_zero]
    exact (blend_symm (.refl _) (L := A.prod B) (X := A) Tone.good_zero ht).symm
  rw [h, he.extend _ ht _ _ _ _ _ (push_swap _ _), zero_mul, add_zero]

namespace Capture

variable (h : Capture U r c e w)
  {C : Circuit U.f W E} (hC : (photo U r c e w).Fulfills C)
  {S : Stack E m} {T : Stack E n}
  {H L : I → Lab finiteKit} (x : ∀ i, State (X i) (H i))

section

include h

private lemma pad {t : Probes (Words W m)} (ht : Moderate U.f X t)
    {u : Probes (fun i => (H i).prod (Strip (W i) m))}
    (hu : ∀ i, u i = (0 : Tone (H i)).product (t i)) :
    snapshot U r e w (fun i Q => x i ⊗ₑ c i S Q) u = (photo U r c e w).j S t := by
  funext Q
  refine snapshot_eq h.weighs.pos ?_
  apply ((h.exposure S).tendsto ht Q).congr'
  filter_upwards [h.resolves, ht.good] with i he hi
  rw [hu, he.left_pad _ _ hi, he.left_pad _ _ hi]

include hC

private lemma padHot {A M} (hh : C S T A M) (hA : ∀ᶠ i in U.f, On (A i)) (hM : On M) :
    SatHot (snapshot U r e w (fun i Q => x i ⊗ₑ c i S Q)) (fun _ => Port.right) A M := by
  intro a ha
  rw [h.pad x (h.word.moderate_heat (fun _ => Port.std) hA ha)]
  · exact hC.hot hh hA hM a ha
  · intro i
    exact heat_blend (L := (H i).prod (Strip (W i) m)) (A := A i) (B := A i)
      (X := H i) (Y := Strip (W i) m) Port.right (.refl _) Port.std ha (fun _ => rfl)

private lemma padCold {A M} (hh : C T S A M) (hA : ∀ᶠ i in U.f, Into (A i)) (hM : Into M) :
    SatCold (snapshot U r e w (fun i Q => x i ⊗ₑ c i S Q)) (fun _ => Port.right) A M := by
  intro a ha
  rw [h.pad x (h.word.moderate_cool (fun _ => Port.std) hA ha)]
  · exact hC.cold hh hA hM a ha
  · intro i
    exact cool_blend (L := (H i).prod (Strip (W i) m)) (A := A i) (B := A i)
      (X := H i) (Y := Strip (W i) m) Port.right (.refl _) Port.std ha (fun _ _ => rfl)

end

variable [DecidableEq n]

omit [DecidableEq m] in
private lemma cols {R : Type} [CommRing R] (A : Matrix n m R) :
    On (fromCols A (1 : Matrix n n R)) := by simpa [graph] using on_graph (-A)

omit [Fintype m] [DecidableEq m] in
private lemma rows {R : Type} [CommRing R] (A : Matrix m n R) :
    Into (fromRows A (1 : Matrix n n R)) := by
  intro v w h
  funext j
  simpa only [fromRows_mulVec, Sum.elim_inr, one_mulVec] using congrFun h (.inr j)

variable (S T)
  (g : ∀ i, Gate ((H i).prod (Strip (W i) m)) (L i))

section

variable {R : Type} [CommRing R] [Finite R]
  {A B : Lab finiteKit} (f : Gate (A.prod (Strip R m)) B)

private def slip : Gate (A.prod (Strip R (m ⊕ n))) (B.prod (Strip R n)) :=
  ((Gate.refl A).prod (Strip.sew R m n).symm).trans
    ((Gate.assoc ..).symm.trans (f.prod (.refl _)))

omit [DecidableEq m] [DecidableEq n] in
private lemma slipPort :
    ((Port.right.pull f.symm.toEquiv).prod Port.std).pull (slip (n := n) f).toEquiv =
      Port.right := by
  apply Port.ext
  · funext x i
    rcases x with ⟨h,x⟩
    cases i with
    | inl i =>
      change (f.symm (f (h,x ∘ Sum.inl))).2 i = _
      rw [f.symm_apply_apply]; rfl
    | inr i => rfl
  · funext x v
    rcases x with ⟨h,x⟩
    apply (slip (n := n) f).toEquiv.injective
    rw [Port.pull, Equiv.apply_symm_apply]
    refine Prod.ext ?_ rfl
    change f (Port.right.shift (f.symm (f (h,x ∘ Sum.inl))) (v ∘ Sum.inl)) = _
    rw [f.symm_apply_apply]; rfl

end

include h hC

private lemma step :
    ∃ e' : ∀ i, ((H i).prod (Strip (W i) (m ⊕ n))) ≃ L i × (n → W i),
      Dock X r C S (snapshot U r e w (fun i Q => push (g i) (x i ⊗ₑ c i S Q)))
        (fun i => Port.right.pull (g i).symm.toEquiv) T e'
        (snapshot U r e w (fun i Q => x i ⊗ₑ c i (S.sum T) Q)) ∧
      Ports.extend (fun i => Port.right.pull (g i).symm.toEquiv) e' = (fun _ => Port.right) := by
  have hp : Ports.extend (L' := fun i => (H i).prod (Strip (W i) (m ⊕ n))) (L := L)
      (fun i => Port.right.pull (g i).symm.toEquiv)
      (fun i => (slip (g i)).toEquiv) = (fun _ => Port.right) :=
    funext fun i => slipPort _
  refine ⟨_,⟨((h.exposure _).right x).jLaw, ?_, ?_, ?_⟩,hp⟩
  · intro t ht
    apply h.split (((h.exposure S).right x).gate g) T (fun i => slip (g i)) _ ht
    intro i P Q
    simp [Shuttle.split, slip, push_trans, push_prod, push_assoc_symm]
  · intro A M hh
    rw [hp]
    exact h.padHot hC x (C.cols hh (C.id T)) (.of_forall fun _ => cols _) (cols _)
  · intro A M hh
    rw [hp]
    exact h.padCold hC x (C.rows hh (C.id T)) (.of_forall fun _ => rows _) (rows _)

theorem dock_gate :
    Dockable X r C S (snapshot U r e w (fun i Q => push (g i) (x i ⊗ₑ c i S Q)))
        (fun i => Port.right.pull (g i).symm.toEquiv) where
  law := (((h.exposure _).right x).gate g).jLaw
  dock T := by
    obtain ⟨_,h₁,hp⟩ := h.step hC S T x g
    refine ⟨_,_,_,h₁,?_⟩
    intro _ _ _ T'
    rw [hp]
    obtain ⟨_,h₂,-⟩ := h.step hC (S.sum T) T' x (fun _ => .refl _)
    simp only [push_refl] at h₂
    exact ⟨_,_,_,h₂⟩

theorem dock_right :
    Dockable X r C S (snapshot U r e w (fun i Q => x i ⊗ₑ c i S Q))
      (fun _ => Port.right) := by
  simpa only [push_refl] using! h.dock_gate hC S x (fun _ => .refl _)

theorem dock :
    Dockable X r C S (snapshot U r e w (fun i => c i S))
      (fun _ => Port.std) := by
  simpa only [push_unitProd] using! h.dock_gate hC S (fun _ => 0) (fun _ => .unitProd _)

end Capture
end OAI.NumberTheory.Langlands.BlochKato.Cal
