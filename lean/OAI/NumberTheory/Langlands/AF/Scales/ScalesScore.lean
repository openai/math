module

public import OAI.NumberTheory.Langlands.IsoA.MapFlag
public import OAI.NumberTheory.Langlands.AF.ScalesBasic
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Transporting scores along a scaling exact functor

Unfold `score` to use the `RankHom.mapScore` API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF.Scales

variable {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D] {X Y : C}
  {f : AF C D} {r : ℝ} (h : f.Scales r)

/-- Subobject action as a scaled lattice homomorphism. -/
def rankHom (X : C) : RankHom (Sb X) (Sb (f X)) where
  toFun := f.sub
  map_sup' := h.exact.sub_sup
  map_inf' := h.exact.sub_inf
  map_bot' := f.sub_bot
  map_top' := f.sub_top
  scale := r
  scale_nonneg := h.nonneg
  rk_apply' := h.sb_mul

@[simp] theorem scale_rankHom : (h.rankHom X).scale = r := rfl

theorem rankHom_apply (V : Sb X) : h.rankHom X V = f.sub V := rfl

variable [LengthComplete C] [LengthComplete D] (F : Score (Sb X))

def score : Score (Sb (f X)) := (h.rankHom X).mapScore F

@[simp] theorem ge_score (t : ℝ) : (h.score F).ge t = f.sub (F.ge t) := rfl

@[simp] theorem gt_score (t : ℝ) : (h.score F).gt t = f.sub (F.gt t) :=
  (h.rankHom X).gt_mapScore F t

theorem score_iso (e : IsoA X Y) :
    h.score (e.score F) = (f.iso e).score (h.score F) :=
  Score.ext (funext fun _ => h.exact.sub_push e.hom _)

end OAI.NumberTheory.Langlands.AF.Scales
