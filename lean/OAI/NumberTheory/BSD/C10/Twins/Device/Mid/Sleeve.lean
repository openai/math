module

public import OAI.NumberTheory.BSD.C10.Scan.Mold
public import OAI.NumberTheory.BSD.C06.Decor.Strict
public import OAI.NumberTheory.BSD.C03.Form.ShiftPrice
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Law.Basic

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C10.Mold

variable {G : PhaseGroup} {B : Deck G} {a a' : B.A.N.Obj}

structure Sleeve (M : Mold B a) (S : B.A.Bundle)
    (i : S.fiber ⟶ₒ B.A.nG.obj a) : Prop where
  range : i.range = M.cut
  embeds : (B.v.shift (-M.shift) S.form).Embeds (B.A.nb a).form i

namespace Sleeve

variable {M : Mold B a}
variable {S T : B.A.Bundle} {i : S.fiber ⟶ₒ B.A.nG.obj a}
variable {j : T.fiber ⟶ₒ B.A.nG.obj a}

theorem canonical (g : M.Good) :
    M.Sleeve (B.v.tw M.shift ((B.A.nb a).sub M.cut g.good)) M.cut.incl where
  range := M.cut.range_incl
  embeds := by
    rw [B.v.form_tw, B.v.shift_neg_shift]
    exact ⟨((B.A.nb a).incl M.cut g.good).form_strict_iff.mpr ((B.A.nb a).isStrict_incl g.good),
      M.cut.incl_injective⟩

theorem exists_of_good (g : M.Good) : ∃ S i, M.Sleeve S i :=
  ⟨_, _, canonical g⟩

theorem blank (a : B.A.N.Obj) :
    (Mold.blank B a).Sleeve (B.A.nb a) (B.A.nG.obj a).id where
  range := Hom.range_eq_top.mpr Function.surjective_id
  embeds := by
    rw [blank_shift, neg_zero, B.v.shift_zero]
    exact .id _

variable (h : M.Sleeve S i)
include h

theorem injective : Function.Injective i :=
  h.embeds.injective

theorem via {f : a ⟶ₒ a'} (hf : Function.Injective f) :
    (M.via f).Sleeve S ((B.A.nG.map f).comp i) where
  range := by rw [Hom.range_comp, h.range, via_cut]
  embeds := AC.Form.Embeds.comp ⟨
    (B.A.nbMap f).form_strict_iff.mpr
      ((B.A.nbMap f).isStrict_semistable (B.A.nb_neutral a) (B.A.nb_neutral a')), hf⟩
    h.embeds

theorem exists_hom (h' : M.Sleeve T j) : ∃ f : S ⟶ᵦ T, j.comp f.fiber = i := by
  choose g e using show ∀ x : S.fiber, ∃ y, j y = i x by
    intro x
    rw [← Hom.mem_range, h'.range, ← h.range]
    exact Hom.mem_range.mpr ⟨x, rfl⟩
  let u : S.fiber ⟶ₒ T.fiber :=
    ⟨g, IsHom.of_comp_injective j h'.injective
      (by simp only [e]; exact i.isHom)⟩
  have he : j.comp u = i := Hom.ext e
  have h0 : S.Integral T u := by
    rw [← S.form_integral, ← B.v.integral_shift_shift_iff (-M.shift),
      ← h'.embeds.integral_comp_iff, he]
    exact h.embeds.integral
  exact ⟨h0.lift, he⟩

theorem len_map (U : S.Cut) : len (i.map U) = len U :=
  Hom.len_map_of_injective h.injective _

theorem map_le (U : S.Cut) : i.map U ≤ M.cut :=
  (i.map_le_range U).trans h.range.le

theorem rank : S.rank = len M.cut := by
  rw [← h.range]
  exact (h.len_map ⊤).symm

theorem good_map (U : S.Cut) : (B.A.nb a).Good (i.map U) ↔ S.Good U := by
  rw [← (B.A.nb a).form_good, h.embeds.good_map, B.v.good_shift, S.form_good]

theorem d_map {U : S.Cut} (hU : S.Good U) : M.d (i.map U) = S.price U := by
  have e := h.embeds.deg_map U
  rw [(B.A.nb a).form_deg, (B.A.nb a).deg_eq ((h.good_map U).mpr hU), B.v.deg_shift,
    S.form_deg, S.deg_eq hU, ← WithBot.coe_add, WithBot.coe_eq_coe, B.v_n, one_mul, neg_mul] at e
  rw [d, h.len_map, e, add_assoc, neg_add_cancel, add_zero]

theorem mass : S.mass = M.d M.cut := by
  rw [← h.range, ← S.price_top]
  exact (h.d_map S.good_top).symm

section
variable {V : (B.A.nG.obj a).Cut} (hV : (B.A.nb a).Good V) (hle : V ≤ M.cut)
include hle

theorem map_comap : i.map (i.comap V) = V := by
  rw [Hom.map_comap, h.range, inf_eq_right.mpr hle]

include hV

theorem good_comap : S.Good (i.comap V) := by
  rwa [← h.good_map, h.map_comap hle]

theorem price_comap : S.price (i.comap V) = M.d V := by
  rw [← h.d_map (h.good_comap hV hle), h.map_comap hle]

end

theorem pressure (t : ℝ) (p : Penalty a.Cut) :
    S.D.pressure t ((p.push B.A.nG.cut).push i.comap) = M.W t p := by
  let q := p.push B.A.nG.cut
  have eq (U : S.Cut) (hU : S.Good U) :
      M.d (i.map U) + t * len (i.map U) - q.cost (i.map U) =
        S.price U + t * len U - (q.push i.comap).cost U := by
    rw [h.d_map hU, h.len_map, q.push_cost]
    exact congrArg _ (q.sum_congr (fun _ _ => i.gap_map ..))
  apply le_antisymm
  · refine S.D.pressure_le fun U hU => ?_
    exact (eq U hU).ge.trans (M.le_W ((h.good_map U).mpr hU) (h.map_le U) t p)
  · refine M.W_le fun V hV hle => ?_
    have g := h.good_comap hV hle
    rw [← h.map_comap hle, eq _ g]
    exact S.D.le_pressure g t _

theorem absMean : S.law.absMean = M.mom := by
  rw [mom, ← h.pressure, Penalty.zero_push, Penalty.zero_push, Degree.pressure_zero,
    neg_zero, AC.Bundle.call_D, ← h.mass, Law.absMean_eq, S.call_law, S.put_law,
    S.put_eq, zero_mul, add_zero, two_mul, add_sub_assoc]

end Sleeve
end OAI.NumberTheory.BSD.C10.Mold
