module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Grants
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Radiate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Read

/-!
# Activating the projective wire

A wire grants the corresponding scalar ribbon system the global
column `spark` at pole zero. This is also the projective construction
behind `Sheet.seed` and thus the entire evaluation map.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Raw.Sheet
open P4 Ribbon

variable {C : Context}

lemma grants_tag {D : Sheet C} {X : Ribbon} (hx : X.Valid C) (e : X.base = D) :
    D.Grants (X.tag 1) :=
  ⟨hx.tag _,e,rfl⟩

variable {D E : Sheet C} {X Y : Ribbon}

lemma spark_res (d : D ≤ E) (x : D.Grants X) (y : E.Grants Y) (s : X.star ≤ Y.star) :
    (D.spark X).map (res C X Y) = (E.spark Y).pre (spread d) := by
  exact propagates d x y s

lemma spark_same (x : D.Grants X) (y : D.Grants Y) (s : X.star ≤ Y.star) :
    (D.spark X).map (res C X Y) = D.spark Y := by
  rw [spark_res le_rfl x y s, spread_refl, Wide.Global.pre_id]

lemma spark_tag (D : Sheet C) {X Y : Ribbon}
    (hx : X.Valid C) (hy : Y.Valid C)
    (ex : X.base = D) (ey : Y.base = D)
    (s : X.star ≤ Y.star) :
    (D.spark (X.tag 1)).map (res C (X.tag 1) (Y.tag 1)) = D.spark (Y.tag 1) :=
  spark_same (grants_tag hx ex) (grants_tag hy ey) s

/-- The regular jet prefixes. -/
lemma spark_prefix (x : D.Grants X) (v l) :
    ((D.spark X).view v).app (D.spark_depth X v) l =
      D.lampDress.res ((X.wire C).dressB v 0 l) := by
  obtain ⟨a,ha,h,e⟩ := (X.wide C).raise_away 0 v
  have hk : 0 ≤ -a v := by rw [e]; simp
  rw [← Wide.Global.app_read' ha ((D.spark_bound X).mono h) v hk, spark_app x ha h]
  exact x.valid.wire.res_triangle D.valid_lampDress v l ha hk (x.refines_E h) (x.refines_B v l)

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
