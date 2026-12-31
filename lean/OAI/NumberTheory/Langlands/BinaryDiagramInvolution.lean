module

public import OAI.NumberTheory.Langlands.MGL.Swap
public import OAI.NumberTheory.Langlands.MGL.Diagram
public import OAI.MeasureTheory.Langlands.MatMeasure
public import OAI.NumberTheory.Langlands.SmRep.Pull
public import OAI.NumberTheory.Langlands.BZCuspidality
public import OAI.RepresentationTheory.Langlands.GK.API

/-! # Diagram involution of binary blocks -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

open MeasureTheory.Langlands

open Matrix

variable {a b n : ℕ} {R : Type} [CommRing R] (h : a+b=n)
local notation "hs" => Eq.trans (Nat.add_comm b a) h

/-- Reflection about the antidiagonal (also for rectangular matrices). -/
def antiT : Matrix (Fin a) (Fin b) R ≃+ Matrix (Fin b) (Fin a) R where
  toFun X := of fun j i => X i.rev j.rev
  invFun X := of fun i j => X j.rev i.rev
  left_inv X := Matrix.ext fun i j => by simp
  right_inv X := Matrix.ext fun i j => by simp
  map_add' _ _ := rfl

def revV (x : Fin n → R) (i : Fin n) := x i.rev

lemma antiT_mv (X : Matrix (Fin a) (Fin b) R) (x : Fin a → R) :
    antiT X *ᵥ x = revV (revV x ᵥ* X) := by
  funext j
  change ∑ i, X i.rev j.rev * x i = ∑ i, x i.rev * X i j.rev
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => by simp [mul_comm])

lemma diagram_mv (g : MGL n R) (x : Fin n → R) :
    (diagram g).val *ᵥ x = revV (revV x ᵥ* (g⁻¹).val) := by
  rw [← antiT_mv]
  exact congrArg (· *ᵥ x) (Matrix.ext (diagram_entry g))


omit [CommRing R] in
lemma rev_cat (x : Fin a → R) (y : Fin b → R) :
    revV (cat h x y) = cat hs (revV y) (revV x) := by
  apply cat_ext hs
  · intro i
    have hi : (catL hs i).rev = catR h i.rev := by ext; simp [Fin.val_rev]; omega
    rw [revV,hi,cat_right,cat_left]; rfl
  · intro i
    have hi : (catR hs i).rev = catL h i.rev := by ext; simp [Fin.val_rev]; omega
    rw [revV,hi,cat_left,cat_right]; rfl

omit [CommRing R] in
lemma rev_twice (x : Fin n → R) : revV (revV x) = x :=
  funext fun i => congrArg x (Fin.rev_rev i)

lemma diagram_block₂ (p : MGL a R × MGL b R) :
    diagram (block₂ _ _ h p) = block₂ _ _ hs (diagram p.2, diagram p.1) := by
  apply ext_mulVec_cat hs
  intro y x
  rw [diagram_mv, ← map_inv, rev_cat, cat_vecMul_block₂, rev_cat, block₂_mulVec_cat]
  dsimp
  rw [diagram_mv, diagram_mv]

lemma diagram_swap₂ :
    diagram (swap₂ _ _ h (R := R)) = swap₂ _ _ hs := by
  apply ext_mulVec_cat hs
  intro y x
  rw [diagram_mv, inv_swap₂, rev_cat, cat_vecMul_swap₂, rev_cat, swap₂_mulVec_cat,
    rev_twice, rev_twice]

lemma diagram_rad₂ (X : Matrix (Fin a) (Fin b) R) :
    diagram (rad₂ _ _ h X) = rad₂ _ _ hs (antiT (-X)) := by
  apply ext_mulVec_cat hs
  intro y x
  rw [diagram_mv, ← rad₂_neg, rev_cat, cat_vecMul_rad₂, rev_cat, rad₂_mulVec_cat,
    rev_twice, antiT_mv]

  have add (z w : Fin b → R) : revV (z+w) = revV z + revV w := rfl
  rw [add, rev_twice, add_comm y]

lemma diagram_mem_unipotent₂ {u : MGL n R}
    (hu : u ∈ (Blocks.bin _ _ h).unipotent R) :
    diagram u ∈ (Blocks.bin _ _ hs).unipotent R := by
  rw [← rad₂_slice _ hu, diagram_rad₂]
  exact rad₂_mem_unipotent ..


open _root_.MeasureTheory

lemma antiT_preserving [MeasurableSpace R] (μ : Measure R) [SigmaFinite μ] :
    MeasurePreserving antiT (matMeasure (Fin a) (Fin b) μ) (matMeasure (Fin b) (Fin a) μ) :=
  (measurePreserving_matUncurry _ _ μ).symm _ |>.comp <|
    (measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ)
      ((Equiv.prodCongr Fin.revPerm Fin.revPerm).trans (Equiv.prodComm (Fin a) (Fin b)))
      (MeasurableEquiv.refl R) (fun _ => MeasurePreserving.id _)).comp
      (measurePreserving_matUncurry _ _ μ)


variable [TopologicalSpace R] [IsTopologicalRing R]

def diagramₜ : MGL n R →ₜ* MGL n R :=
  ⟨diagram.toMonoidHom, (continuous_const.mul continuous_contragredient).mul continuous_const⟩

end OAI.NumberTheory.Langlands.MGL

namespace OAI.NumberTheory.Langlands.BZ

open RepresentationTheory.Langlands

open MGL

variable {n : ℕ} {K : Type} [NontriviallyNormedField K]
  {π : SmRep (MGL n K)} {ψ : AddCharacter K}

lemma theta_diagram (π : SmRep (MGL n K)) :
    (π.pull GK.theta).IsIso (π.pull diagramₜ) :=
  ⟨π.pull_inner GK.theta diagramₜ _ long_mul_contragredient⟩

lemma Cuspidal.pull_diagram (hπ : Cuspidal π) : Cuspidal (π.pull diagramₜ) := by
  intro a b h ha hb L hL
  exact hπ b a ((Nat.add_comm b a).trans h) hb ha L (fun u hu v => by
    have e := hL _ (diagram_mem_unipotent₂ _ hu) v
    change L (π.ρ (diagram (diagram u)) v) = L v at e
    rwa [diagram_diagram] at e)

lemma Cuspidal.pull_theta (hπ : Cuspidal π) : Cuspidal (π.pull GK.theta) :=
  (theta_diagram π).bz_cuspidal_iff.mpr hπ.pull_diagram

def whDiagram (L : wh ψ π) : wh ψ⁻¹ (π.pull diagramₜ) := by
  refine ⟨L.val, ?_⟩
  intro u hu v
  change L.val (π.ρ (diagram u) v) = _
  rw [L.property _ ((diagram_mem_unip _).mpr hu), simpleSum_diagram hu]
  simp

lemma whFn_whDiagram (L : wh ψ π) (v : π) (g : MGL n K) :
    whFn (whDiagram L) v g = whFn L v (diagram g) := rfl

lemma whDiagram_ne {L : wh ψ π} (h : L ≠ 0) : whDiagram L ≠ 0 :=
  fun e => have hz := congrArg Subtype.val e; h (Subtype.ext hz)

end OAI.NumberTheory.Langlands.BZ
