module

public import OAI.NumberTheory.Langlands.AG.Bend.Defect
public import OAI.NumberTheory.Langlands.AG.Bend.Sharp
public import OAI.NumberTheory.Langlands.AG.Bend.Atlas
public import OAI.NumberTheory.Langlands.AG.Bend.Profile
public import OAI.NumberTheory.Langlands.AG.Bend.Cut

/-!
# Equivariant cut formula by deformation
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Bend

open Space EO locus

variable {k : Type} [Field k]
variable {X Y : Space k} {G : GD X} {H : GD Y}
variable {u v : Set X.Pt} {u' : Set Y.Pt}
variable (s : EStamp G)

private lemma inter_support (hu : Support G u) (hv : Support G v) :
    Support G (u ∩ v) :=
  ⟨hu.closed.inter hv.closed, fun a => and_congr (hu.stable a) (hv.stable a)⟩

private lemma trace_pull {f : Y ⟶ X} (m : H.Map G f) (h : ptMap f ⁻¹' u ⊆ u') :
    ptMap (s.cutBase m) ⁻¹' s.trace u ⊆ (s.pull m).trace u' := by
  intro y hy
  change ptMap s.inc (ptMap _ y) ∈ u at hy
  rw [← ptMap_comp, (s.pb m).w, ptMap_comp] at hy
  exact h hy

private abbrev shade (u : Set X.Pt) := s.supp ∩ u
private abbrev supportV (u) := area s (shade s u)

private lemma shade_inc (i : Y ⟶ s.cut) :
    ptMap i ⁻¹' s.trace u ⊆ ptMap (i ≫ s.inc) ⁻¹' shade s u := by
  intro y h
  rw [Set.mem_preimage, ptMap_comp]
  exact ⟨s.cut_mem _, h⟩

private lemma drop_pre :
    ptMap (drop s) ⁻¹' s.trace u ⊆ (pole s).trace (supportV s u) := by
  intro y hy
  refine ⟨(pole s).cut_mem y, ?_⟩
  have h := shade_inc s _ hy
  rw [drop_inc, Set.mem_preimage, ptMap_comp] at h
  exact h

variable [ChowBM k] [Biv (Space k)] [ChowCharge k]
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable [BMLaws (Space k)] [CycleAPI k] [ChowModelAPI k]
variable [ChargeAPI k] [WK.StackAPI k] [WK.CAPI k]

include p

private lemma at_zero (g : G.CanNet) (h : s.Sharp) (hs : Support G (shade s u))
    (a : Support (GDV s) (supportV s u)) (x : Coeff s u) :
    EO.pull (atStart s) rfl (defect (pole s) (WK.pullG (dropGD s) (drop_pre s) x)) = 0 := by
  let i := (start s.stamp).ι
  let m := atStart s
  let b := ptMap i ⁻¹' supportV s u
  let c := ptMap (i ≫ root _) ⁻¹' shade s u
  have lt : b ⊆ c := by
    intro y hy
    change ptMap (i ≫ root _) y ∈ shade s u
    rw [ptMap_comp]
    exact hy.2
  have ge : (initial s).supp ∩ c ⊆ b := by
    rw [initial, EStamp.pull_supp]
    rintro y ⟨hy,yc⟩
    refine ⟨hy, ?_⟩
    rw [Set.mem_preimage, ← ptMap_comp]
    exact yc
  have k' := trace_pull (pole s) m (Set.Subset.refl b)
  have tr : (initial s).trace c ⊆ (initial s).trace b :=
    fun y hy => ge ⟨(initial s).cut_mem _, hy⟩
  have ey : ptMap (surf s) ⁻¹' s.trace u ⊆ c := shade_inc s _
  have j : ptMap ((initial s).inc ≫ surf s) ⁻¹' s.trace u ⊆ (initial s).trace b := by
    intro y hy
    rw [Set.mem_preimage, ptMap_comp] at hy
    exact tr (ey hy)
  have e :
      WK.pullG ((pole s).cutBaseGD (atStart s)) k' (WK.pullG (dropGD s) (drop_pre s) x) =
        WK.pullG (initial s).incGD tr (WK.pullG (surfGD s) ey x) := by
    refine (WK.pullG_trans ((pole s).cutBaseGD (atStart s)) (dropGD s) k' _ j x).symm.trans
      (Eq.trans ?_ (WK.pullG_trans _ _ tr ey j x))
    exact congrArg (fun m => WK.pullG m j x) (start_drop s)
  rw [← pullLE_of_eq a _ rfl,
    pull_defect (pole s) p m (pole_can s g) (initial_can s g)
      (pole_sharp s g h) (initial_sharp s) a (a.preimage m) .rfl Set.inter_subset_right k', e]
  exact defect_extends (initial s) p (initial_can s g) (initial_sharp s) (a.preimage m)
    (hs.preimage (m.trans (action s).map)) lt ge tr _

variable [Orientation k] [AffineHomotopyAPI k]

lemma defect_eq_zero (g : G.CanNet) (h : s.Sharp) (hu : Support G u)
    (x : Coeff s u) : defect s x = 0 := by
  have hs : Support G (shade s u) := inter_support s.support hu
  have a : Support (GDV s) (supportV s u) :=
    inter_support (pole s).support (hs.preimage (action s).map)
  let α := defect (pole s) (WK.pullG (dropGD s) (drop_pre s) x)
  have i' : shade s u ⊆ s.supp := Set.inter_subset_left
  have z := deformEO s p hs.closed i' α (at_zero s p g h hs a x)
  have eq : ptMap (one _) ⁻¹' supportV s u = shade s u := region_one _ i'
  have k' := eq.subset.trans (show shade s u ⊆ u from Set.inter_subset_right)
  have tr := trace_pull (pole s) (atEnd s) k'
  have zu : EO.pullLE (atEnd s) k' α = 0 := by
    rw [pullLE_via _ eq Set.inter_subset_right, z, map_zero]
  have j : ptMap (𝟙 s.cut) ⁻¹' s.trace u ⊆ s.trace u := by
    intro y hy
    rwa [Set.mem_preimage, ptMap_id] at hy
  unfold α at zu
  rw [pull_defect (pole s) p (atEnd s) (pole_can s g) g (pole_sharp s g h) h
      a hu k' eq.symm.subset tr, ← WK.pullG_trans _ _ _ _ j] at zu
  change defect s (WK.pullG (GD.refl _) j x) = 0 at zu
  rwa [WK.pullG_refl] at zu

lemma cutChargeAPI : CutChargeAPI k where
  charge_cPush g sharp hu x y e := by
    rw [← lift_eq _ p hu x e]
    exact sub_eq_zero.mp (defect_eq_zero _ p g sharp hu x)

end Bend
end OAI.NumberTheory.Langlands.AG
