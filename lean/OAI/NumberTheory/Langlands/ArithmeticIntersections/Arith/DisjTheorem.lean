module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.DisjSpec
public import OAI.NumberTheory.Langlands.RankAPI
public import Mathlib.Topology.MetricSpace.Isometry
import OAI.NumberTheory.Langlands.ActionA.ExtendAction
import OAI.NumberTheory.Langlands.Length.SbDist
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Existence of specialization
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable (R : Arith)

theorem eta_subquotDense [Trimmed R] : R.η.SubquotDense := by
  intro Y
  obtain ⟨A, U, p, hp⟩ := Trimmed.generated Y
  exact ⟨A.obj, U.obj, _, p, U.incl_monic.seq A.iso.inv_monic, hp⟩

/-- Density of images for arbitrary coherents. -/
theorem eta_approx [IsDense R] {X : R.C} (S : Sb (R.η X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, dist (R.η.sub T) S < ε := by
  obtain ⟨A, p, hA, hp⟩ := R.cover' X
  have : IsBundle A := ⟨hA⟩
  let U := (R.η.map p).pull S
  obtain ⟨V, ⟨T, hV⟩, h⟩ := Metric.mem_closure_iff.mp ((Bundle.of A).dense U) ε hε
  have e : R.η.sub T = V := by
    rw [← hV, Bundle.fiber, show (Bundle.of A).iso.hom = aid _ from rfl, Mor.aid_push]
  rw [← e, dist_comm] at h
  refine ⟨p.push T, ?_⟩
  have g := (len R.G).sbDist_push (R.η.map p) (R.η.sub T) U
  rw [show (R.η.map p).push U = S from (R.exact.map_epic hp).push_pull _] at g
  rw [R.exact.sub_push]
  rw [Sb.dist_eq] at h ⊢
  exact g.trans_lt h

theorem eta_rankGenerates [Trimmed R] [IsDense R] : R.η.RankGenerates := by
  refine ⟨R.eta_subquotDense, ?_⟩
  intro X S ε hε
  obtain ⟨T, h⟩ := R.eta_approx S hε
  refine ⟨_, _, aid X, T.incl, ?_⟩
  rw [AF.preRange, AF.map_aid, Mor.aid_pull, ← Sb.dist_eq]
  exact h

namespace Map

variable {R} {S : Arith} (m : Map R S)

theorem disjIncl_sub_surjective (X : m.Disj) :
    Function.Surjective (m.disjIncl.sub (X := X)) := by
  intro U
  let Y : m.Disj := ⟨U.obj, (m.isFresh_disjIncl X).of_monic U.incl_monic⟩
  let f : Mor Y X := U.incl
  exact ⟨f.range, (m.freshSub.incl_exact.sub_range f).trans U.range_incl⟩

theorem disjIncl_sub_rk {X : m.Disj} (U : Sb X) :
    Ranked.rk (m.disjIncl.sub U) = Ranked.rk U := by
  change S.deg (m.disjIncl.map U.incl).range.obj = S.deg _
  exact S.deg_range_of_monic (m.freshSub.incl_exact.map_monic U.incl_monic)

theorem disjIncl_sub_isometry (X : m.Disj) :
    Isometry (m.disjIncl.sub (X := X)) := by
  have e : m.disjIncl.Exact := m.freshSub.incl_exact
  refine isometry_iff_dist_eq.mpr fun U V => ?_
  rw [dist_eq_rdist, dist_eq_rdist U, rdist_eq, rdist_eq, ← e.sub_sup, ← e.sub_inf,
    disjIncl_sub_rk, disjIncl_sub_rk]

instance [Complete S] : LengthComplete m.Disj := by
  refine lengthComplete_iff.mpr fun X => ?_
  have h := m.disjIncl_sub_isometry X
  let e : Sb X ≃ᵢ Sb (m.disjIncl X) :=
    ⟨Equiv.ofBijective _ ⟨h.injective, m.disjIncl_sub_surjective X⟩, h⟩
  exact e.completeSpace

end Map

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

variable {R S : Arith} (m : Map R S)


private theorem mono_zero {C : Ac} [Abel C] {X Y : C} {f : Mor X Y} (hf : f.Monic) :
    IsZeroA X ↔ f.range = ⊥ := by
  refine ⟨fun h => by rw [h.eq_from f, Mor.range_zero], fun h => hf.cancel.mp ?_⟩
  rw [Mor.aid_seq, Mor.zero_seq]
  refine Mor.ext fun x => ?_
  have : f x ∈ f.range := ⟨x, rfl⟩
  simpa [h] using this

private theorem exists_part (X : R.C) :
    ∃ U : Sb X, IsTorsion U.obj ∧ IsBundle U.quot := by
  obtain ⟨U, hz, hm⟩ := R.tors_max' X
  have z {Y : R.C} (V : Sb Y) : IsZeroA (R.η V.obj) ↔ R.η.sub V = ⊥ :=
    mono_zero (R.exact.map_monic V.incl_monic)
  refine ⟨U, ⟨hz⟩, isBundle_iff.mpr (fun V h => (mono_zero V.incl_monic).mpr ?_)⟩
  have hv : U.proj.pull V ≤ U := hm _ (by
    rw [z, R.exact.sub_pull, (z V).mp h.zero, Mor.pull_bot,
        ← R.exact.sub_ker, Sb.ker_proj, ← z]
    exact hz)
  rw [Sb.range_incl, ← U.proj_epic.push_pull V]
  exact le_bot_iff.mp ((U.proj.push_mono (show U.proj.pull V ≤ U.proj.ker by simpa)).trans
    (U.proj.push_ker).le)

private theorem rk_old (A : R.C) : S.rk (m.c A) = R.rk A :=
  (S.rank_iso (m.fiber.app _)).trans (m.rank_eq _)

private theorem rightExact_left (X : m.Disj) :
    (m.disjAction.left X).RightExact :=
  m.exactC.rightExact.seq (m.rawGood.rightExact_left X)

private theorem rightExact_right (A : R.C) :
    (m.disjAction.right A).RightExact := by
  intro X Y Z f g e p
  change ExactA (m.rawAction.map f (m.c.map (aid A)))
      (m.rawAction.map g (m.c.map (aid A))) ∧ (m.rawAction.map g (m.c.map (aid A))).Epic
  rw [m.c.map_aid]
  exact m.rawGood.rightExact_right _ e p

theorem len_disjAction (X : m.Disj) (A : R.C) :
    len m.Disj (m.disjAction X A) = len m.Disj X * R.rk A := by
  obtain ⟨U, hu, hq⟩ := exists_part A
  let F := m.disjAction.left X
  have z : IsZeroA (F U.obj) :=
    (m.isFresh_disjIncl X).zero_tensor _
  obtain ⟨e, p⟩ := m.rightExact_left X U.short.exact U.short.epic
  have i : (F.map U.proj).IsIso := (e.monic_iff.mpr (z.eq_from _)).isIso p
  apply Eq.trans ((len m.Disj).isIso i)
  change len m.Disj (m.disjAction X U.quot) = _
  rw [R.rk_exact U.short, IsTorsion.rk_eq U.obj, zero_add, len_disj, m.len_disj X, disjAction_obj,
      S.deg_tensor_right, IsTorsion.rk_eq (m.disjIncl X), zero_mul, zero_add, m.rk_old]

private theorem exactOfLen {C D : Ac} [Abel C] [Abel D] [Measured D]
    {F : AF C D} (h : F.RightExact)
    (l : ∀ ⦃X Y Z : C⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄, ShortExactA f g →
      len D (F Y) = len D (F X) + len D (F Z)) : F.Exact := by
  intro X Y Z f g a
  obtain ⟨e, p⟩ := h a.exact a.epic
  have r := (len D).rk_add e
  rw [l a, (len D).rk_epic p] at r
  exact ⟨(len_faithful D).monic_of_rk (add_right_cancel r), e, p⟩

theorem exact_disjAction_left (X : m.Disj) :
    (m.disjAction.left X).Exact := by
  refine exactOfLen (m.rightExact_left X) (fun _ _ _ _ _ h => ?_)
  dsimp only [BiAF.left]
  rw [len_disjAction, len_disjAction, len_disjAction, R.rk_exact h, mul_add]

theorem exact_disjAction_right (A : R.C) :
    (m.disjAction.right A).Exact := by
  refine exactOfLen (m.rightExact_right A) (fun _ _ _ _ _ h => ?_)
  dsimp only [BiAF.right]
  rw [len_disjAction, len_disjAction, len_disjAction, (len m.Disj).add h, add_mul]

theorem rk_disjAction_left (X : m.Disj) {A B : R.C} (f : Mor A B) :
    (len m.Disj).rk ((m.disjAction.left X).map f) = len m.Disj X * (len R.G).rk (R.η.map f) := by
  rw [← f.factor_incl, AF.map_seq, AF.map_seq]
  have h := m.exact_disjAction_left X
  rw [(len m.Disj).rk_epic_seq (h.map_epic f.factor_epic),
      (len R.G).rk_epic_seq (R.exact.map_epic f.factor_epic),
      (len m.Disj).rk_monic (h.map_monic f.range.incl_monic),
      (len R.G).rk_monic (R.exact.map_monic f.range.incl_monic)]
  exact m.len_disjAction _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

theorem exists_spec [RankGenerationAPI] {R S : Arith} [IsDense R] [Trimmed R] [Complete S]
    (m : Map R S) (hc : m.disjAction.Coherent) :
    Nonempty m.Spec := by
  obtain ⟨U, h, ⟨w⟩, k⟩ := m.disjAction.extendScalars R.ηT
    (R.eta_rankGenerates.canExtend _) (fun X _ _ => m.rk_disjAction_left X)
    m.exact_disjAction_right
  exact ⟨U, k hc, h, w⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
