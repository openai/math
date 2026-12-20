module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Relative
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Operations
import OAI.NumberTheory.BSD.RADCOM.EC.C11.Pencil
import OAI.NumberTheory.BSD.RADCOM.EC.H.KoszulSections

/-! Path rows and blocks. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

variable [Curve.ThetaPositive] [CubeLaw] [UnaryRR]

lemma Degree.multiply {F : Type} [Field F] {φ : KB →+* F}
    {L₁ L₂ : Line (M.base φ)} {d₁ d₂}
    (h₁ : Degree φ L₁ d₁) (h₂ : Degree φ L₂ d₂) (hd : 2 ≤ d₁) (hlt : d₁ < d₂)
    {s} (hs : s ∈ (L₁+L₂).sects) :
    ∃ x ∈ L₁.sects, ∃ y ∈ L₁.sects,
      ∃ u ∈ L₂.sects, ∃ v ∈ L₂.sects, x*u + y*v = s := by
  let := Curve.aux.smooth_map φ
  have := proj_M φ
  have : Infinite (Curve.aux.Point F) := Infinite.of_injective (fun x : Γ => Curve.aux.map φ x.val)
    ((Curve.map_injective _ _).comp Subtype.val_injective)
  obtain ⟨x,hx,y,hy,hxy⟩ := h₁.choose_spec.exists_coprime hd
  have hvan := ((h₂.sub h₁).pos (sub_pos.mpr hlt)).1 1 (by decide)
  rw [add_comm] at hs
  exact ⟨x,hx,y,hy, Line.pencil_surj hx hy hxy hvan hs⟩

lemma IsTwist.row_blocks [Cohigher] [Fintype I] [Fintype J] [Fintype K]
    {L₁ L₂ : Line M} {q₁ q₂} (h₁ : IsTwist L₁ q₁) (h₂ : IsTwist L₂ q₂)
    (hq : 2 ≤ q₁) (hlt : q₁ < q₂)
    (e : I ⊕ J ≃ K) (a : K → Γ) (w : K → ℤ) :
    let l := e ∘ Sum.inl
    let r := e ∘ Sum.inr
    ∃ f ∈ (((pathVB (a ∘ l) (w ∘ l) L₁ q₁).pull (rename l)).tensor
            ((pathVB (a ∘ r) (w ∘ r) L₂ q₂).pull (rename r))).hom
            (pathVB a w (L₁+L₂) (q₁+q₂)),
      Mat.SplitEpi f
      ∧ ∀ x, pathRow a w (L₁+L₂) (q₁+q₂) x * f =
        RelRow.product
          ((pathRow (a ∘ l) (w ∘ l) L₁ q₁ x).map (rename l).comap)
          ((pathRow (a ∘ r) (w ∘ r) L₂ q₂ x).map (rename r).comap) := by
  intro l r
  have gl := (h₁.hasRel (a ∘ l) (w ∘ l) (by omega)).pull (rename l)
  have gr := (h₂.hasRel (a ∘ r) (w ∘ r) (by omega)).pull (rename r)
  have g := (h₁.add h₂).hasRel a w (by omega)
  unfold HasRel at g
  nth_rw 1 [family_blocks e] at g
  rw [path_rename, path_rename] at g
  obtain ⟨f,hf,he,ef⟩ := gl.multiply gr g (fun q _ hs =>
    Degree.multiply
      (h₁.degree_family (a ∘ l) (w ∘ l) (q.post (rename l)))
      (h₂.degree_family (a ∘ r) (w ∘ r) (q.post (rename r)))
      hq hlt hs)
  refine ⟨f,hf,he,fun x => ?_⟩
  let ι := (tor x).pair (𝟙 (mp K))
  have k := congrArg (fun N => Matrix.map N ι.comap) ef
  rw [Matrix.map_mul, RelRow.product_map] at k
  exact k

end OAI.NumberTheory.BSD.RADCOM.C11EC
