module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.WeilDecomposition
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PositiveGroup

/-!
# The real and complex slices
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Hodge

open QGrp
open scoped RealApproximation Matrix.Norms.Operator

variable {G : QGrp} (h : Hodge G)

abbrev day := h.adj.F 0

def night := part h.adj.piece (fun i => i.1 < 0)

lemma horizon : IsCompl h.night h.day where
  disjoint := h.adj.internal.part_disjoint (fun _ hi => hi.not_ge)
  codisjoint := by
    rw [codisjoint_iff_le_sup,night,day,DeligneAction.F,part_sup]
    simp [lt_or_ge,part_true,h.adj.exhaust]

lemma still_day : h.still ≤ h.day := le_part h.adj.piece (p := fun i => 0 ≤ i.1) (0,0) le_rfl

namespace WeightReality

variable {h} {U : G.QSub} (v : h.WeightReality U)
include v

lemma bounds (i) (X) (hx : X ∈ h.adj.piece i) (n : X ≠ 0) :
    -1 ≤ i.1 ∧ -1 ≤ i.2 ∧ i.1+i.2 ≤ 0 :=
  h.types_iff.mp v.shape.types i _ hx n

lemma swap (i) (X) (hx : X ∈ h.adj.piece i) :
    G.lieCc X ∈ h.adj.piece i.swap ⊔ U.skin := by
  by_cases n : X = 0
  · rw [n,map_zero]; exact zero_mem _
  rw [← v.bottom]
  have e := (v.bounds i _ hx n).2.2
  refine (v.mirror_adj.map_le i).trans (sup_le_sup le_rfl (part_mono _ ?_))
    (show G.lieCc X ∈ _ from ⟨_,hx,rfl⟩)
  intro j hj
  change j.1 < i.2 ∧ j.2 < i.1 at hj
  omega

lemma still_of_day {X} (hx : X ∈ U.steamL) (d : X ∈ h.day) : X ∈ h.still := by
  let S := part h.adj.piece (fun i => 0 ≤ i.2) ⊔ U.skin
  have c : G.lieCc X ∈ S := by
    refine part_induction d ?_ (by rw [map_zero]; exact S.zero_mem)
      (fun _ _ a b => by rw [map_add]; exact S.add_mem a b)
    intro i hi Y hy
    have l : h.adj.piece i.swap ⊔ U.skin ≤ S :=
      sup_le_sup (le_part _ i.swap hi) le_rfl
    exact l (v.swap _ _ hy)
  have u : U.skin ≤ S := le_sup_right
  have both : X ∈ h.day ⊓ S :=
    ⟨d,(S.sub_mem_iff_left c).mp (u ((U.mem_steamL X).mp hx))⟩
  unfold S day DeligneAction.F at both
  rw [← v.bottom,DeligneAction.W,part_sup,h.adj.internal.part_inf] at both
  refine part_induction both ?_ (zero_mem _) (fun _ _ => h.still.add_mem)
  intro i hi Y hy
  by_cases n : Y = 0
  · rw [n]; exact zero_mem _
  obtain ⟨_,b,g⟩ := v.bounds _ _ hy n
  change 0 ≤ i.1 ∧ (0 ≤ i.2 ∨ i.1+i.2 ≤ -2) at hi
  have : i = (0,0) := Prod.ext (show i.1 = 0 by omega) (show i.2 = 0 by omega)
  subst i; exact hy

lemma steam_day : U.steamL ⊔ h.day.restrictScalars ℝ = ⊤ := by
  let S := U.steamL ⊔ h.day.restrictScalars ℝ
  have d : h.day.restrictScalars ℝ ≤ S := le_sup_right
  have u : U.skin.restrictScalars ℝ ≤ S := U.steamL_skin.trans le_sup_left
  apply top_unique
  intro X _
  have x : X ∈ part h.adj.piece (fun _ => True) := by
    rw [part_true,h.adj.exhaust]; trivial
  refine part_induction x ?_ S.zero_mem (fun _ _ => S.add_mem)
  intro i _ Y hy
  rcases le_or_gt 0 i.1 with p|p
  · exact d (le_part h.adj.piece (p := fun j => 0 ≤ j.1) i p hy)
  rcases lt_or_ge i.2 0 with q|q
  · have k : Y ∈ h.adj.W (-2) := le_part h.adj.piece (p := fun j => j.1 + j.2 ≤ -2) i (by omega) hy
    exact u (show Y ∈ U.skin by rwa [v.bottom] at k)
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (v.swap i Y hy)
  have c : G.lieCc Y ∈ S :=
    e ▸ S.add_mem (d (le_part h.adj.piece (p := fun j => 0 ≤ j.1) i.swap q ha)) (u hb)
  apply (S.add_mem_iff_left c).mp
  have l : G.clear ≤ S := U.clear_le.trans le_sup_left
  exact l (show G.lieCc (Y + G.lieCc Y) = Y + G.lieCc Y by rw [map_add,G.lieCc_invol _,add_comm])

lemma score_mem : h score ∈ U.plus := v.mem_plus _ score_real

lemma motion_day : IsCompl (h.motion U.steamL) (h.day.restrictScalars ℝ) where
  disjoint := Submodule.disjoint_def.mpr fun _ hx hy =>
    Submodule.disjoint_def.mp h.rustle_disjoint _ hx.2 (v.still_of_day hx.1 hy)
  codisjoint := by
    rw [codisjoint_iff_le_sup]
    refine v.steam_day.ge.trans (sup_le ?_ le_sup_right)
    refine (h.sup_motion v.drop.steam v.score_mem v.shape.types).ge.trans (sup_le le_sup_left ?_)
    exact (show h.calm U.steamL ≤ h.day.restrictScalars ℝ from fun _ hx => h.still_day hx.2).trans
      le_sup_right

lemma sewing_horizon :
    Nonempty (ProductInversion 1 (h.motion U.steamL) (h.day.restrictScalars ℝ) ⊤) :=
  ProductInversion.pair AnalyticSubgroup.top v.motion_day.disjoint v.motion_day.sup_eq_top
