module
public import OAI.NumberTheory.RankCircuits.HX.Quotient

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

open Obj
namespace Viewlift

variable {X Y M X' Y' M' : C.Obj} (i : M ⟶ₕ X) (q : M ⟶ₕ Y)

/-- Lift a cut through a subquotient presentation. When `i` injective, `q` surjective,
  identifies cuts of `Y` with the interval `[i.image q.ker, i.range]` in `X`. -/
def up (U : Y.Sub) := i.image (q.preimage U)
/-- Project a cut through a subquotient presentation. -/
def down (W : X.Sub) := q.image (i.preimage W)

@[legal] theorem legal_up : Legal (@up G kx C) := by unfold up; legal
@[legal] theorem legal_down : Legal (@down G kx C) := by unfold down; legal

theorem up_mono : Monotone (up i q) := fun _ _ h => i.image_mono (q.preimage_mono h)
theorem down_mono : Monotone (down i q) := fun _ _ h => q.image_mono (i.preimage_mono h)

theorem up_top : up i q ⊤ = i.range := by rw [up,Hom.preimage_top,Hom.image_top]
theorem up_bot : up i q ⊥ = i.image q.ker := rfl

theorem up_down (W) :
    up i q (down i q W) = up i q ⊥ ⊔ (up i q ⊤ ⊓ W) := by
  rw [down,up,q.preimage_image,i.image_sup,i.image_preimage,up_top,up_bot]

variable {i q}

theorem down_up (hi : i.Injective) (hq : q.Surjective) (U) :
    down i q (up i q U) = U := by rw [down,up,hi.preimage_image,hq.image_preimage]

theorem up_reflect (hi : i.Injective) (hq : q.Surjective) {U V} :
    up i q U ≤ up i q V ↔ U ≤ V :=
  ⟨fun h => by simpa only [down_up hi hq] using down_mono i q h,fun h => up_mono i q h⟩

theorem up_inf (hi : i.Injective) (U V : Y.Sub) :
    up i q (U ⊓ V) = up i q U ⊓ up i q V := by
  unfold up
  rw [q.preimage_inf,← i.image_inf_preimage,hi.preimage_image]

theorem up_sup (hq : q.Surjective) (U V : Y.Sub) :
    up i q (U ⊔ V) = up i q U ⊔ up i q V := by
  unfold up
  rw [← i.image_sup,← q.preimage_sup_image,hq.image_preimage]

variable {i' : M' ⟶ₕ X'} {q' : M' ⟶ₕ Y'}
    {f : X ⟶ₕ X'} {g : Y ⟶ₕ Y'} {h : M ⟶ₕ M'}

theorem up_image (hq : q.Surjective) (a : i'.comp h = f.comp i) (b : q'.comp h = g.comp q)
    (U) : up i' q' (g.image U) = f.image (up i q U) ⊔ up i' q' ⊥ := by
  have e : g.image U = q'.image (h.image (q.preimage U)) := by
    rw [← q'.image_comp,b,g.image_comp,hq.image_preimage]
  rw [up,e,q'.preimage_image,i'.image_sup,← i'.image_comp,a,f.image_comp, sup_comm]
  rfl

theorem up_preimage (hi : i'.Injective) (a : i'.comp h = f.comp i) (b : q'.comp h = g.comp q)
    (V) : up i q (g.preimage V) = up i q ⊤ ⊓ f.preimage (up i' q' V) := by
  rw [up_top,← i.image_preimage,← f.preimage_comp,← a,i'.preimage_comp,
      up,up,hi.preimage_image,← q'.preimage_comp,b,g.preimage_comp]
