module

public import OAI.NumberTheory.Langlands.ArrayLens.ArrayProjection
public import OAI.NumberTheory.Langlands.ArrayLensFocus
import OAI.NumberTheory.Langlands.Score.WidthSupport
import Mathlib.Data.Matrix.Basis

/-!
# Forgetting projection

Fixed by all rational matrices on a factor ⟺ ignoring that factor.
Forgetting commutes with adding spectators and with focusing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open bipro Score

variable {C : Ac} [Abel C] [QLinear C]
  {E : C} {I J K : Type*} [Finite I] [Finite J] [Finite K]

open Matrix in
private theorem plus_single (i j : I) [Fintype I] [DecidableEq I] :
    ∃ g : MatIso I I, g.mat = 1 + single i j 1 := by
  let z : ℚ := if j = i then -1/2 else -1
  let a : Matrix I I ℚ := 1 + single i j 1
  let b : Matrix I I ℚ := 1 + single i j z
  refine ⟨MatIso.ofInverse a b ?_ ?_, rfl⟩ <;>
    dsimp only [a, b, z] <;>
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, add_assoc] <;>
    split
  all_goals first | (subst j; rw [single_mul_single_same]) | rw [single_mul_single_of_ne _ _ _ _ (by assumption)]
  all_goals norm_num [← single_add]

private theorem cut_diag [Nonempty I] (U : Sb (copies I E))
    (h : ∀ g : MatIso I I, g.onCut U = U) :
    ∃ V : Sb E, U = Sb.prodPi (fun _ => V) := by
  classical
  let := Fintype.ofFinite I
  let X : I → C := fun _ => E
  have all (i j : I) x (hx : x ∈ U) : incl X i (proj X j x) ∈ U := by
    obtain ⟨g, hg⟩ := plus_single i j
    have hx' : (g.iso E).hom x ∈ U := by rw [← h g]; exact ⟨x, hx, rfl⟩
    rw [MatIso.iso_hom, hg, scalar_add, Mor.add_apply, scalar_one] at hx'
    have z := U.sub_mem hx' hx
    simp only [Mor.aid_apply] at z
    rw [add_sub_cancel_left, scalar_apply] at z
    convert z using 1
    apply el_ext
    intro k
    rw [proj_tuple]
    by_cases hki : k = i
    · subst k; simp [Matrix.single, X]
    · simp [proj_incl_apply_ne _ hki, Matrix.single, Ne.symm hki]
  let i : I := Classical.ofNonempty
  use (proj X i).push U
  apply le_antisymm
  · intro x hx j
    exact ⟨_, all i j x hx, proj_incl_apply ..⟩
  · intro x hx
    rw [← sum_incl_proj x]
    apply U.sum_mem
    intro j _
    obtain ⟨y, hy, he⟩ := hx j
    rw [← he]
    exact all j i _ hy

namespace ArrayLens

variable [Measured C] [LengthComplete C]

abbrev Idle (p : ArrayLens I J) := Frozen (E := E) p.mat
abbrev Drops (p : ArrayLens I J) := Projects (E := E) p.mat

theorem diag_of_fixed [Nonempty I] {F : Score (Sb (copies I E))}
    (h : ∀ g : MatIso I I, g.act F = F) :
    ∃ P : Score (Sb E), F = P.diag I := by
  classical
  obtain ⟨o, _⟩ := Score.exists_antitone_order (fun _ : I => (0:ℝ))
  let i : I := Classical.ofNonempty
  use F.head o i
  apply Score.ext
  funext t
  obtain ⟨V,hV⟩ := cut_diag (F.ge t) (fun g => by rw [← MatIso.ge_act, h])
  rw [ge_diag, ge_head, hV, Sb.head_prodPi]

/-- Ignoring the left factor allows dropping it. -/
theorem exists_flag [Nonempty I] [Nonempty K] (e : J ≃ I × K)
    {F : Score (Sb (copies J E))} (h : (splitLeft e).Idle F) :
    ∃ P, F = (split e).flag P := by
  have i g : MatIso.act g (F.group e) = F.group e := by rw [act_group, h]
  obtain ⟨P,hP⟩ := diag_of_fixed i
  use P
  exact group_injective e (by dsimp only; rw [hP, flag_split, group_tile])

section

variable [Nonempty J] (p : ArrayLens I J) (F : Score (Sb (copies I E)))

omit [QLinear C] in
theorem flag_injective :
    Function.Injective (p.flag (E := E)) :=
  (Sb.tileHom E p.cut).mapScore_injective (by simp)

omit [QLinear C] in
theorem l2_flag : (p.flag F).L2 ↔ F.L2 :=
  (Sb.tileHom E p.cut).l2_mapScore_iff (by simp) F

omit [QLinear C] in
theorem bounded_flag : (p.flag F).Bounded ↔ F.Bounded := by
  refine ⟨?_, fun h => h.flag _⟩
  let f := Sb.tileHom E p.cut
  have hs : 0 < f.scale := by simp [f]
  rintro ⟨a,b,h1,h2⟩
  refine ⟨a,b, (f.mapScore_le_mapScore_iff _ _ hs).mp ?_, (f.mapScore_le_mapScore_iff _ _ hs).mp ?_⟩
  · rw [f.mapScore_constant]; exact h1
  · rw [f.mapScore_constant]; exact h2

end

omit [QLinear C] [Measured C] [LengthComplete C] [Finite I] [Finite J] in
theorem apart_comp (q : ArrayLens I J) : (splitLeft q.cut).Apart q := by
  change ((left _ _).trans (ofEquiv q.cut.symm)).Apart
    ((right _ _).trans (ofEquiv q.cut.symm))
  exact (apart_lr _ _).post _

theorem idle_flag [Nonempty J] [Nonempty K] (p : ArrayLens I J) (q : ArrayLens J K)
    (F : Score (Sb (copies J E))) :
    (p.trans q).Idle (q.flag F) ↔ p.Idle F := by
  simp only [Idle, Frozen, mat_trans, act_flag, q.flag_injective.eq_iff]

theorem drops_flag [Nonempty J] [Nonempty K]
    {p : ArrayLens I J} {F P : Score (Sb (copies J E))}
    (h : p.Drops F P) (q : ArrayLens J K) :
    (p.trans q).Drops (q.flag F) (q.flag P) := by
  obtain ⟨Q, hQ⟩ := exists_projects (p.trans q).mat (h.source.flag q)
  have i : (splitLeft q.cut).Idle Q :=
    fun g => hQ.fixes (fun _ => (q.apart_comp.symm.pre p).commute ..)
      (q.apart_comp.fixed ..)
  obtain ⟨R,rfl⟩ := exists_flag q.cut i
  change (p.trans q).Drops (q.flag F) (q.flag R) at hQ
  have j := hQ.min (h.l2.flag q) ((idle_flag p q P).mpr h.fixed)
  rw [nd2_flag, nd2_flag] at j
  rw [h.eq_of_le ((q.l2_flag R).mp hQ.l2) ((idle_flag p q R).mp hQ.fixed) j]
  exact hQ

variable {A : Type*} [Finite A] {p : ArrayLens I J}

theorem idle_group (e : A ≃ J × K) (F : Score (Sb (copies A E))) :
    p.Idle (F.group e) ↔ (p.trans (splitLeft e)).Idle F := by
  simp only [Idle, Frozen, act_group, mat_trans, (group_injective e).eq_iff]

theorem drops_group (e : A ≃ J × K)
    {F P : Score (Sb (copies A E))} (h : (p.trans (splitLeft e)).Drops F P) :
    p.Drops (F.group e) (P.group e) := by
  refine ⟨h.source.group _, h.l2.group _, (idle_group ..).mpr h.fixed, ?_⟩
  intro Q hq hz
  let g := copies.packProd E e
  let R := g.score Q
  have hr : R.L2 := hq.mapScore g.rankHom
  have eq : Q = R.group e := (g.symm_score_score Q).symm
  rw [eq] at hz
  rw [eq, nd2_group, nd2_group, nd2_group]
  exact h.pyth hr ((idle_group ..).mp hz)

theorem drops_focus {F P : Score (Sb (copies J E))} (h : p.Drops F P) :
    (whole I).Drops (p.focus F) (p.focus P) :=
  drops_group p.cutLeft h

theorem drops_cost [Nonempty I] {F P : Score (Sb (copies J E))} (h : p.Drops F P) :
    F.nd2 P ≤ (p.focus F).switch := by
  have hd := drops_flag (drops_focus h) (right I I)
  have hz := hd.min ((h.source.focus p).flag (left I I))
    (fun g => (apart_lr I I).symm.fixed ..)
  rw [nd2_flag, flag_right, flag_left] at hz
  rwa [switch, focus, ← nd2_group F P p.cutLeft]

end OAI.NumberTheory.Langlands.ArrayLens
