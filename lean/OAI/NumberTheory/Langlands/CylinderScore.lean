module

public import OAI.CategoryTheory.Langlands.TensorScaling
public import OAI.NumberTheory.Langlands.AF.Scales.ScalesScore
public import OAI.NumberTheory.Langlands.Normalized
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.IsoA.MapNorm
import OAI.NumberTheory.Langlands.Score.NormalizedLaw

/-! Score cylinders; normalized transport cost. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {W X Y Z : C}

namespace IsoA

variable (e : IsoA X Y) (F : Score (Sb X)) (G : Score (Sb Y))

/-- Normalized cost of transporting F to G via e. -/
def cost : ℝ := G.nd2 (e.score F)

lemma cost_nonneg : 0 ≤ e.cost F G := Score.nd2_nonneg ..

lemma cost_eq_zero (h : e.score F = G) : e.cost F G = 0 := by simp [cost, h]

lemma cost_symm : e.symm.cost G F = e.cost F G := by
  rw [cost, cost, ← e.nd2_score, score_symm_score, Score.nd2_comm]

lemma cost_square (d : IsoA W Z) (p : IsoA X W) (q : IsoA Y Z)
    (h : e.hom ≫ₐ q.hom = p.hom ≫ₐ d.hom) :
    e.cost F G = d.cost (p.score F) (q.score G) := by
  rw [cost, cost, ← trans_score,
    show p.trans d = e.trans q by exact IsoA.ext h.symm, trans_score, nd2_score]

variable {F G}

lemma cost_trans (d : IsoA Y Z) {H : Score (Sb Z)}
    (hf : F.L2) (hg : G.L2) (hh : H.L2) :
    (e.trans d).cost F H ≤ e.cost F G + d.cost G H := by
  rw [cost, trans_score, add_comm]
  refine (Score.nd2_triangle hh ((d.l2_score_iff G).2 hg) (by simpa)).trans ?_
  rw [nd2_score]
  exact le_rfl

end IsoA

variable [Tensor C] [TensorMeasured C]

namespace Score

open CategoryTheory.Langlands

variable (F : Score (Sb X))

/-- Tensor the flag trivially by Y. -/
def cylinder (Y : C) : Score (Sb (X ⊗ₒ Y)) :=
  (tRight_scales Y).score F

lemma ge_cylinder (Y : C) (t) : (F.cylinder Y).ge t = (F.ge t).tensor ⊤ :=
  (Sb.tensor_top ..).symm

lemma nd2_cylinder (G : Score (Sb X)) (hy : 0 < len C Y) :
    (F.cylinder Y).nd2 (G.cylinder Y) = F.nd2 G :=
  ((tRight_scales Y).rankHom X).nd2_mapScore hy ..

lemma L2.cylinder {F : Score (Sb X)} (h : F.L2) (Y : C) : (F.cylinder Y).L2 :=
  h.mapScore _

lemma assoc_cylinder (Y Z : C) :
    (tAssoc X Y Z).score ((F.cylinder Y).cylinder Z) = F.cylinder (Y ⊗ₒ Z) := by
  apply Score.ext
  funext t
  rw [IsoA.ge_score, ge_cylinder, ge_cylinder, ge_cylinder]
  change Mor.push _ _ = _
  rw [Sb.assoc_push_tensor, Sb.top_tensor_top]

end Score

lemma Mor.Sends.cylinder {F : Score (Sb X)} {G : Score (Sb Y)} {a b : ℝ}
    {f : Mor X Y} (h : f.Sends (F.ge a) (G.ge b)) (g : Mor W Z) :
    (f ⊗ₐ g).Sends ((F.cylinder W).ge a) ((G.cylinder Z).ge b) := by
  rw [Score.ge_cylinder, Score.ge_cylinder, sends_iff_push, Sb.push_tensor]
  exact Sb.tensor_mono (sends_iff_push.mp h) le_top

namespace IsoA
variable (e : IsoA X Y) (d : IsoA W Z) (F : Score (Sb X))

lemma tensor_score_cylinder (F : Score (Sb X)) :
    (e.tensor d).score (F.cylinder W) = (e.score F).cylinder Z := by
  apply Score.ext
  funext t
  rw [ge_score, Score.ge_cylinder, Score.ge_cylinder, ge_score]
  change (e.hom ⊗ₐ d.hom).push _ = _
  rw [Sb.push_tensor, Mor.push_top, d.hom_epic.range]
  rfl

lemma refl_tensor_score :
    ((IsoA.refl X).tensor d).score (F.cylinder W) = F.cylinder Z := by
  rw [tensor_score_cylinder, refl_score]

lemma tensor_cost (G : Score (Sb Y)) (hz : 0 < len C Z) :
    (e.tensor d).cost (F.cylinder W) (G.cylinder Z) = e.cost F G := by
  rw [cost, cost, tensor_score_cylinder, Score.nd2_cylinder _ _ hz]

end IsoA
end OAI.NumberTheory.Langlands
