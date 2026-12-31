module

public import OAI.CategoryTheory.Langlands.Skew.Glance.Images
import OAI.NumberTheory.Langlands.AFExact

/-!
# Reduction of cuts to windows

Generic cuts are the saturated cuts. Indeed, clear denominators on a
representative mono and use image lifting. This correspondence respects
inclusion by faithfulness.
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands

open MeasureTheory Depths
open scoped Ac NNReal

set_option autoImplicit false

namespace Glance

variable {M : Model} (G : Glance M)
variable {A B C : Bundle M}

theorem sub_range {i : Mor C B} (hi : StrictIn i) (f : Mor A B) :
    (G.F.map f).range ≤ (G.F.map i).range ↔
      ∀ d, ((win d).map f).range ≤ ((win d).map i).range := by
  obtain ⟨_, q, s⟩ := hi.sequence
  rw [(G.behavior.short s).exact.range, Mor.range_le_ker_iff, G.behavior.complex]
  exact forall_congr' fun d => by rw [(s d).exact.range, Mor.range_le_ker_iff]

variable [LengthComplete M.C]

theorem lift (U : Sb (G.F A)) :
    ∃ (X : Bundle M) (i : Mor X A), StrictIn i ∧ (G.F.map i).range = U := by
  obtain ⟨_, j, f, p⟩ := G.clear U.incl
  obtain ⟨_, _, hi, e⟩ := G.behavior.image f
  rw [← p, j.hom_epic.range_seq, U.range_incl] at e
  exact ⟨_, _, hi, e⟩

theorem exists_family (U : Sb (G.F A)) :
    ∃ S : ∀ d, Sb (win d A),
      ∀ (X : Bundle M) (i : Mor X A), StrictIn i → (G.F.map i).range = U →
        ∀ d, S d = ((win d).map i).range := by
  obtain ⟨_, j, hj, rfl⟩ := G.lift U
  exact ⟨_, fun _ i hi e d =>
    le_antisymm ((G.sub_range hi j).mp e.ge d) ((G.sub_range hj i).mp e.le d)⟩

def red (U : Sb (G.F A)) : ∀ d, Sb (win d A) := (G.exists_family U).choose

theorem red_range {i : Mor C A} (hi : StrictIn i) (d) :
    G.red (G.F.map i).range d = ((win d).map i).range :=
  (G.exists_family _).choose_spec _ i hi rfl d

theorem red_sat (U : Sb (G.F A)) : Sat (G.red U) := by
  obtain ⟨_, i, hi, rfl⟩ := G.lift U
  rw [funext (G.red_range hi)]
  exact hi.sat

theorem sat_iff (S : ∀ d, Sb (win d A)) : Sat S ↔ ∃ U, G.red U = S := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, s, e⟩ := h.sequence
    exact ⟨_, (funext (G.red_range s.strictIn)).trans (funext e)⟩
  · rintro ⟨U, rfl⟩; exact G.red_sat U

theorem sub_iff (f : Mor B A) (U : Sb (G.F A)) :
    (G.F.map f).range ≤ U ↔ ∀ d, ((win d).map f).range ≤ G.red U d := by
  obtain ⟨_, i, hi, rfl⟩ := G.lift U
  rw [funext (G.red_range hi)]
  exact G.sub_range hi f

theorem le_iff (U V : Sb (G.F A)) : U ≤ V ↔ ∀ d, G.red U d ≤ G.red V d := by
  obtain ⟨_, i, hi, rfl⟩ := G.lift U
  rw [funext (G.red_range hi)]
  exact G.sub_iff i V

theorem eval_red (U : Sb (G.F A)) (e : M.w.Ω) (d : ℝ≥0) :
    (M.w.ev e).sb (G.red U d) = d * (G.ev e).sb U := by
  obtain ⟨X, i, hi, rfl⟩ := G.lift U
  rw [G.red_range hi, ← Length.rk, ← Length.rk, Length.rk_monic _ (hi d),
    Length.rk_monic _ (G.behavior.mono hi)]
  exact eval_win ..

theorem rank_red (U : Sb (G.F A)) (d : ℝ≥0) :
    (len M.C).sb (G.red U d) = d * (len G.cat).sb U := by
  obtain ⟨X, i, hi, rfl⟩ := G.lift U
  rw [G.red_range hi, ← Length.rk, ← Length.rk, Length.rk_monic _ (hi d),
    Length.rk_monic _ (G.behavior.mono hi), G.behavior.bulk_eq]
  exact length_win ..

theorem of_linear (f : Mor B A) {r : ℝ} (h : ∀ d : ℝ≥0, spanAt (len M.C) f d = d * r)
    (d : ℝ≥0) :
    ((win d).map f).range = G.red (G.F.map f).range d := by
  refine (len_faithful M.C).sb_eq ((G.sub_iff ..).mp le_rfl d) ?_
  rw [rank_red, show (len G.cat).sb _ = r from G.behavior.linear h]
  exact h d

end Glance

namespace Test
variable {M : Model} {A B : Bundle M} {D : Ac.{0}} [Abel D] [Measured D]
    {F : AF (Bundle M) D} (t : Test F) (G : Glance M)
include t

theorem inverts : F.Inverts FullRank := fun _ _ f => (t.iso f).mpr

@[instance_reducible] def factor : AF G.cat D :=
  G.loc.desc _ t.inverts

theorem factor_map (f : Mor A B) :
    (t.factor G).map (G.F.map f) = F.map f :=
  G.loc.desc_map _ t.inverts f

theorem factor_len (X : G.cat) :
    len D (t.factor G X) = len G.cat X :=
  (t.bulk_eq (G.rep X)).trans (G.behavior.bulk_eq _).symm

theorem factor_rank {X Y : G.cat} (f : Mor X Y) :
    (len D).rk ((t.factor G).map f) = (len G.cat).rk f := by
  obtain ⟨_, i, g, k⟩ := G.clear (B := G.rep Y) f
  rw [← (len G.cat).rk_epic_seq i.hom_epic,
    ← (len D).rk_epic_seq ((t.factor G).map_isIso i.hom_isIso).epic,
    ← AF.map_seq, k, factor_map]
  exact (t.rank g).trans (G.behavior.rank _).symm

theorem factor_exact : (t.factor G).Exact := by
  apply AF.exact_iff.mpr
  intro _ _ _ f g h
  rw [(len_faithful D).exact_iff, factor_rank, factor_rank, factor_len]
  exact ⟨by rw [← AF.map_seq, h.seq_eq_zero, AF.map_zero], (len G.cat).rk_add h⟩

end Test
end OAI.CategoryTheory.Langlands.Skew
