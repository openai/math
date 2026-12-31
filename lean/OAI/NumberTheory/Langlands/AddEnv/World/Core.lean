module

public import OAI.NumberTheory.Langlands.AddEnv.API
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AFBasic

/-! # Elementary degree and saturation in additive arithmetic -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddEnv

open scoped Ac

set_option autoImplicit false

-- The degree arithmetic follows three files in `ArithmeticIntersections`
-- (`Arith.Measured`, `Torsion` and `Arith.Deg`). Here it needs no tensor assumptions.
namespace World
variable {G : Ac.{0}} [Abel G] {W : World G}
variable {X Y : W.C}

lemma bundle_of_detect (h : ∀ ⦃T⦄ ⦃f : Mor T X⦄, W.η.map f = 0 → f = 0) :
    W.Bundle X := by
  intro S t
  rw [← S.range_incl, h (IsZeroA.eq_from t (W.η.map S.incl))]
  exact Mor.range_zero ..

lemma bound (S : Sb X) : (W.degree S.obj : EReal) ≤ W.d X (W.η.sub S) :=
  le_iSup₂_of_le S rfl le_rfl

namespace Basic

open ArithmeticIntersections

variable (h : W.Basic)
include h

lemma detect (b : W.Bundle Y) {f : Mor X Y} (e : W.η.map f = 0) : f = 0 := by
  have eq := b f.range ((map_eq_zero_iff_range h.exact f).mp e)
  have le : f.range ≤ (aid Y).ker := eq ▸ bot_le
  simpa using Mor.range_le_ker_iff.mp le

lemma faithful_into (b : W.Bundle Y) {f g : Mor X Y} (e : W.η.map f = W.η.map g) : f = g := by
  apply sub_eq_zero.mp
  apply h.detect b
  simp [e]

lemma bundle_of_monic {f : Mor X Y} (m : f.Monic) (b : W.Bundle Y) : W.Bundle X := by
  apply bundle_of_detect
  intro T g zero
  apply m.cancel.mp
  rw [Mor.zero_seq]
  apply h.detect b
  simp [zero]

lemma bundle_sub (b : W.Bundle X) (S : Sb X) : W.Bundle S.obj :=
  h.bundle_of_monic S.incl_monic b

lemma monic (b : W.Bundle X) {f : Mor X Y} (m : (W.η.map f).Monic) : f.Monic := by
  rw [Mor.monic_iff_ker]
  have e : W.η.map f.ker.incl = 0 := m.cancel.mp (by
    rw [← W.η.map_seq, Mor.ker_incl_seq]
    simp)
  rw [← f.ker.range_incl, h.detect b e]
  simp

lemma torsion_iff_sub (S : Sb X) : W.Torsion S.obj ↔ W.η.sub S = ⊥ := by
  constructor
  · intro t
    exact congrArg Mor.range (IsZeroA.eq_from t (W.η.map S.incl)) |>.trans (Mor.range_zero ..)
  · intro hz
    have le : (W.η.map S.incl).range ≤ (aid _).ker :=
      le_trans (le_of_eq hz) bot_le
    have z : W.η.map S.incl = 0 := by simpa using Mor.range_le_ker_iff.mp le
    apply (h.exact.map_monic S.incl_monic).cancel.mp
    simp [z]

lemma degree_zero : W.degree 0 = 0 := by
  simpa using (h.degree_exact (Arith.isoshort (IsoA.refl 0))).symm

lemma degree_iso (e : IsoA X Y) : W.degree X = W.degree Y := by
  simpa only [h.degree_zero, add_zero] using (h.degree_exact (Arith.isoshort e)).symm

lemma degree_range {f : Mor X Y} (m : f.Monic) : W.degree f.range.obj = W.degree X :=
  h.degree_iso (f.range.incl_monic.iso m f.range.range_incl)

lemma degree_push_monic {f : Mor X Y} (m : f.Monic) (U : Sb X) :
    W.degree (f.push U).obj = W.degree U.obj := by
  simpa only [Mor.range_seq, Sb.range_incl] using h.degree_range (U.incl_monic.seq m)

lemma degree_push (f : Mor X Y) (U : Sb X) :
    W.degree (f.push U).obj = W.degree U.obj - W.degree (U ⊓ f.ker).obj := by
  have add := h.degree_exact (U.incl ≫ₐ f).short_factor
  rw [Mor.ker_seq, Mor.range_seq, Sb.range_incl, ← h.degree_push_monic U.incl_monic,
    Mor.push_pull, Sb.range_incl, inf_comm] at add
  exact eq_sub_of_add_eq' add.symm

lemma degree_modular (U V : Sb X) :
    W.degree (U ⊔ V).obj + W.degree (U ⊓ V).obj = W.degree U.obj + W.degree V.obj := by
  have commute : V.proj.push (U ⊔ V) = V.proj.push U := by
    have eq := V.proj_epic.push_pull (V.proj.push U)
    rwa [Mor.pull_push, V.ker_proj] at eq
  have d := congrArg (fun T => W.degree T.obj) commute
  rw [h.degree_push, h.degree_push, Sb.ker_proj,
    inf_eq_right.mpr (le_sup_right : V ≤ U ⊔ V)] at d
  exact sub_eq_sub_iff_add_eq_add.mp d

lemma degree_top : W.degree (⊤ : Sb X).obj = W.degree X := by
  simpa using h.degree_range (Mor.IsIso.aid X).monic

lemma degree_lt {U V : Sb X} (lt : U < V) (e : W.η.sub U = W.η.sub V) :
    W.degree U.obj < W.degree V.obj := by
  have d := h.degree_push U.proj V
  rw [Sb.ker_proj, inf_eq_right.mpr lt.le] at d
  rw [← sub_pos, ← d]
  apply h.positive
  · rw [h.torsion_iff_sub, h.exact.sub_push, ← e, ← h.exact.sub_push]
    have r : U.proj.push U ≤ ⊥ := Mor.push_le_iff.mpr (by simp)
    rw [le_bot_iff.mp r]
    simp
  · intro z
    have r : U.proj.push V = ⊥ := by
      rw [← (U.proj.push V).range_incl, z.eq_from (U.proj.push V).incl, Mor.range_zero]
    exact lt.not_ge (by simpa using Mor.push_le_iff.mp r.le)

lemma degree_le {U V : Sb X} (le : U ≤ V) (e : W.η.sub U = W.η.sub V) :
    W.degree U.obj ≤ W.degree V.obj :=
  (lt_or_eq_of_le le).elim (fun lt => (h.degree_lt lt e).le) (fun r => r ▸ le_rfl)

lemma saturated_iff {S : Sb X} {U : Sb (W.η X)} (e : W.η.sub S = U) :
    W.Saturation U S ↔ W.d X U = W.degree S.obj := by
  subst U
  constructor
  · intro sat
    apply le_antisymm _ (bound S)
    exact iSup₂_le (fun T m => EReal.coe_le_coe_iff.mpr (h.degree_le (sat.2 T m) m))
  · intro eq
    refine ⟨rfl, fun T m => sup_eq_left.mp ?_⟩
    have r : W.η.sub (S ⊔ T) = W.η.sub S := by rw [h.exact.sub_sup, m, sup_idem]
    have k := bound (W := W) (S ⊔ T)
    rw [r, eq] at k
    rcases lt_or_eq_of_le (le_sup_left : S ≤ S ⊔ T) with lt | eq'
    · exact ((h.degree_lt lt r.symm).not_ge (EReal.coe_le_coe_iff.mp k)).elim
    exact eq'.symm

lemma d_top : W.d X ⊤ = W.degree X := by
  rw [← h.degree_top, ← h.saturated_iff (by simp)]
  exact ⟨by simp, fun _ _ => le_top⟩

lemma no_increase {S : Sb X} (deg : W.degree X ≤ W.degree S.obj) (full : W.η.sub S = ⊤) :
    S = ⊤ := by
  by_contra e
  have d := h.degree_lt (lt_top_iff_ne_top.mpr e) (by simpa using full)
  rw [h.degree_top] at d
  exact d.not_ge deg

lemma d_le_of_monic {f : Mor X Y} (m : f.Monic) (U : Sb (W.η X)) :
    W.d X U ≤ W.d Y ((W.η.map f).push U) := by
  refine iSup₂_le (fun S u => ?_)
  subst U
  rw [← h.degree_push_monic m, ← h.exact.sub_push]
  exact bound _

lemma d_iso (e : IsoA X Y) (U : Sb (W.η X)) :
    W.d Y ((W.η.map e.hom).push U) = W.d X U := by
  apply le_antisymm _ (h.d_le_of_monic e.hom_monic U)
  refine (h.d_le_of_monic e.inv_monic _).trans ?_
  rw [← Mor.seq_push, ← AF.map_seq, e.hom_inv]
  simp

lemma map_sat {U : Sb (W.η X)} {V : Sb (W.η Y)}
    {T : Sb Y} (sat : W.Saturation V T)
    (f : Mor X Y) {S : Sb X} (e : W.η.sub S = U)
    (le : (W.η.map f).push U ≤ V) :
    f.push S ≤ T := by
  apply le_trans le_sup_right
  apply sat.2 (T ⊔ f.push S)
  rw [h.exact.sub_sup, h.exact.sub_push, e, sat.1, sup_eq_left.mpr le]

lemma saturation_iff_bundle {S : Sb X} {U} (e : W.η.sub S = U) :
    W.Saturation U S ↔ W.Bundle S.quot := by
  have eker : U = (W.η.map S.proj).ker := by
    rw [← h.exact.sub_ker, S.ker_proj, e]
  constructor
  · intro sat T tor
    have le := sat.2 (S.proj.pull T) (by
      rw [h.exact.sub_pull, (h.torsion_iff_sub _).mp tor, Mor.pull_bot, eker])
    apply S.proj_epic.pull_injective
    rw [Mor.pull_bot, S.ker_proj]
    exact le_antisymm le (by simpa using S.proj.ker_le_pull T)
  · intro b
    refine ⟨e, fun T u => ?_⟩
    have z : S.proj.push T = ⊥ := by
      apply b
      rw [h.torsion_iff_sub, h.exact.sub_push, u, eker, ← le_bot_iff, Mor.push_le_iff,
        Mor.pull_bot]
    simpa using Mor.push_le_iff.mp z.le

end Basic

lemma d_eq_bot {U : Sb (W.η X)} :
    W.d X U = ⊥ ↔ ¬ ∃ S, W.η.sub S = U := by
  constructor
  · rintro bot ⟨S, rfl⟩
    exact (EReal.bot_lt_coe _).not_ge ((bound S).trans_eq bot)
  · intro none
    exact le_bot_iff.mp (iSup₂_le (fun S u => (none ⟨S,u⟩).elim))

end World
end OAI.NumberTheory.Langlands.AddEnv
