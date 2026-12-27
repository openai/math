module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
open CategoryTheory Filter Probe Probe.RAb Vol
open scoped ENNReal Topology

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜] {X Y Z : Ban 𝕜 P}

/-- Cost of filling unit cycles to log-radius `a`. -/
def Vol.fill (f : X ⟶ Y) (g : Y ⟶ Z) (a : ℝ) : ℝ≥0∞ :=
  h (Y.ball 1 ⊓ (⊥ : Z.obj.Part).preimage g.hom)
    ((X.ball (Real.exp a)).image f.hom)

namespace Det

/-- Lifting cost P. -/
def liftCost (f : X ⟶ Y) (a : ℝ) : ℝ≥0∞ :=
  fill f (0 : Y ⟶ Y) a

/-- Filling with errors. Specializes to both lower and upper interval costs of a map
when the preceding or following map, respectively, is zero. -/
def alpha (f : X ⟶ Y) (g : Y ⟶ Z) (a b : ℝ) : ℝ≥0∞ :=
  h (Y.ball 1 ⊓ (Z.ball (Real.exp (-b))).preimage g.hom)
    ((X.ball (Real.exp a)).image f.hom + Y.ball (Real.exp (a-b)))

private theorem fill_zero_eq (f : X ⟶ Y) (a : ℝ) :
    fill f (0 : Y ⟶ Z) a = h (Y.ball 1) ((X.ball (Real.exp a)).image f.hom) := by
  unfold fill
  congr 1
  ext; simp

theorem liftCost_eq (f : X ⟶ Y) (a : ℝ) :
    liftCost f a = h (Y.ball 1) ((X.ball (Real.exp a)).image f.hom) :=
  fill_zero_eq f a

theorem fill_zero (f : X ⟶ Y) (a : ℝ) :
    fill f (0 : Y ⟶ Z) a = liftCost f a := by
  rw [fill_zero_eq, liftCost_eq]

variable [P.Saturated]

theorem liftCost_iso (f : X ⟶ Y) [IsIso f] (a : ℝ) :
    liftCost f a = ocost (inv f) a := by
  rw [liftCost_eq, Ban.ocost_preimage]
  congr 1
  apply le_antisymm
  · rw [Part.image_le_iff_le_preimage]
    intro U x hx
    rw [Part.preimage_apply, Part.preimage_apply, ← RAb.comp_apply, ← Ban.comp_hom,
      IsIso.hom_inv_id]
    exact hx
  · intro U y hy
    rw [Part.preimage_apply] at hy
    have hy' := Part.mem_image f.hom hy
    rw [← RAb.comp_apply, ← Ban.comp_hom, IsIso.inv_hom_id] at hy'
    exact hy'

theorem tendsto_liftCost (f : X ⟶ Y) [IsIso f] :
    Tendsto (liftCost f) atTop (𝓝 0) := by
  simpa only [funext (liftCost_iso f)] using ocost_tendsto (inv f)

end Det
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
