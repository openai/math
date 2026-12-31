module

public import OAI.CategoryTheory.Langlands.Skew.Red
public import OAI.CategoryTheory.Langlands.Skew.Light
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Old generic cuts

A Diag also acts on generic fibers. For clarity we include how its
subobject action interacts with reduction: taking an old generic cut
means actually applying the window functor to the saturated cut.
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open MeasureTheory NumberTheory.Langlands.Depths
open scoped NumberTheory.Langlands.Ac NNReal

set_option autoImplicit false

namespace Diag

open NumberTheory.Langlands

variable {M N : Model} (j : Diag M N) (G : Glance M) (H : Glance N)
variable {A B : Bundle M}

theorem rank_map {X Y : M.C} (f : Mor X Y) :
    (len N.C).rk (j.F.map f) = (len M.C).rk f := by
  rw [Length.rk, ← j.exact.sub_range]
  exact ((len N.C).rk_monic (j.exact.map_monic f.range.incl_monic)).trans (j.length _)

theorem test : Test (j.B.seq H.F) := by
  refine ⟨fun f => (H.behavior.rank _).trans (iSup_congr fun d => ?_)⟩
  unfold slope spanAt
  rw [map_B, rank_map]

/-- The diagonal on generic fibers. -/
@[instance_reducible] def through : AF G.cat H.cat :=
  (j.test H).factor G

theorem through_obj (A : Bundle M) : j.through G H (G.F A) = H.F (j.B A) := rfl

theorem through_map (f : Mor A B) :
    (j.through G H).map (G.F.map f) = H.F.map (j.B.map f) :=
  (j.test H).factor_map G f

theorem through_len (X : G.cat) :
    len H.cat (j.through G H X) = len G.cat X :=
  (j.test H).factor_len G X

theorem through_exact : (j.through G H).Exact :=
  (j.test H).factor_exact G

theorem through_faithful : (j.through G H).Faithful := by
  refine (j.through_exact G H).faithful_iff.mpr fun {X} h => ?_
  exact len_faithful G.cat X ((j.through_len G H X).symm.trans ((len H.cat).isZero h))

theorem through_eval (e : N.w.Ω) (X : G.cat) :
    H.ev e (j.through G H X) = G.ev (j.point e) X :=
  j.size_B e (G.rep X)

theorem through_sub (e : N.w.Ω) {X : G.cat} (U : Sb X) :
    (H.ev e).sb ((j.through G H).sub U) = (G.ev (j.point e)).sb U :=
  ((H.ev e).rk_monic ((j.through_exact G H).map_monic U.incl_monic)).trans
    (j.through_eval G H e _)

theorem strictIn_map {f : Mor A B} (h : StrictIn f) : StrictIn (j.B.map f) :=
  fun d => j.exact.map_monic (h d)

theorem red_through [LengthComplete M.C] [LengthComplete N.C]
    (U : Sb (G.F A)) (d : ℝ≥0) :
    H.red (A := j.B A) ((j.through G H).sub (X := G.F A) U) d = j.F.sub (G.red U d) := by
  obtain ⟨_, i, hi, rfl⟩ := G.lift U
  rw [(j.through_exact G H).sub_range, through_map, H.red_range (j.strictIn_map hi),
    G.red_range hi, j.exact.sub_range]
  rfl

end Diag
end OAI.CategoryTheory.Langlands.Skew
