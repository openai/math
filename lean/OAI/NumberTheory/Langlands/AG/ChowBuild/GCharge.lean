module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.Dev
public import OAI.NumberTheory.Langlands.AG.ChowBuild.GFlat
public import OAI.NumberTheory.Langlands.AG.Cap

/-!
# The G operation of a supported WK class
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

open WK

variable (k) in
class CapProjectionAPI : Prop where
  cap_proj {X Y : Space k} [QP X] [QP Y] {f : Y ⟶ X}
      {s t u : Set X.Pt} {s' t' u' : Set Y.Pt}
      (hf : Proper f) (hs : ptMap f ⁻¹' s ⊆ s')
      (ht : Set.MapsTo (ptMap f) t' t) (hu : Set.MapsTo (ptMap f) u' u)
      (h : s ∩ t ⊆ u) (h' : s' ∩ t' ⊆ u') (x : WK s) (z : G t') :
    cap h x (G.push f _ _ z) = G.push f _ _ (cap h' (pull f hs x) z)

variable {s : Set X.Pt}

/-- Cap and dévissage. -/
def capDev (i : Y ⟶ X) (s : Set X.Pt) : WK s →ₗ[ℚ] G.all X →ₗ[ℚ] G.all Y where
  toFun x := (dev i s).comp (cap Set.inter_subset_left x)
  map_add' a b := by rw [map_add,LinearMap.comp_add]
  map_smul' r a := LinearMap.ext fun _ => by simp

def chargeG (i : Y ⟶ X) (x : WK s) : GOp i :=
  fun _ _ u _ g _ => capDev g _ (pull u .rfl x)

lemma chargeG_act {i : Y ⟶ X} (x : WK s)
    {u : T ⟶ X} {v : U ⟶ Y} {g : U ⟶ T} (sq : IsPullback v g i u)
    {t} (e : ptMap u ⁻¹' s = t) :
    chargeG i x sq = capDev g _ (pull u e.subset x) := by subst t; rfl

lemma capDev_eq (i : Y ⟶ X) (x : WK s) (z : G.all X) :
    capDev i s x z = dev i s (cap Set.inter_subset_left x z) := rfl

namespace Holds
variable [GPushAPI k] {i : Y ⟶ X}

lemma push_capDev [FTSep X] [FTSep Y] (hi : Holds i s) (x : WK s) (z : G.all X) :
    G.push i _ _ (capDev i s x z) = cap Set.inter_subset_left x z :=
  hi.push_dev _

section
variable [QP X] [QP Y] [QP T] [QP U]
variable {v : U ⟶ Y} {g : U ⟶ T} {u : T ⟶ X} {t : Set T.Pt}

lemma capDev_push [CapProjectionAPI k] (hi : Holds i s) (hg : Holds g t)
    (hu : Proper u) (hv : Proper v) (e : v ≫ i = g ≫ u)
    (ht : ptMap u ⁻¹' s = t) (x : WK s) (z : G.all T) :
    capDev i s x (fwd u z) = fwd v (capDev g t (pull u ht.subset x) z) := by
  rw [capDev_eq,fwd,CapProjectionAPI.cap_proj hu ht.subset (Set.mapsTo_univ ..)
    (u := s) ht.symm.subset Set.inter_subset_left Set.inter_subset_left,
    hi.dev_push_eq hg hu hv e ht.symm.subset]
  rfl

lemma capDev_pull [CapAPI k] (hi : Holds i s) (hg : Holds g t)
    (sq : IsPullback v g i u) (hu : Flat u) (ht : ptMap u ⁻¹' s ⊆ t)
    (x : WK s) (z : G.all X) :
    capDev g t (pull u ht x) (G.pull u _ _ z) = G.pull v _ _ (capDev i s x z) := by
  rw [capDev_eq, ← cap_pull hu ht (Set.subset_univ _) ht Set.inter_subset_left]
  exact hi.dev_pull_eq hg sq hu ht _

lemma capDev_mul [QP Z] [CapAPI k] [CapProjectionAPI k] (hi : Holds i s)
    {j : Z ⟶ Y} {s' : Set X.Pt} {t : Set Y.Pt}
    (hj : Holds j t) (ht : ptMap i ⁻¹' s' = t)
    {l : Z ⟶ X} (e : j ≫ i = l) {u : Set X.Pt} (hu : s ∩ s' = u)
    (x : WK s) (y : WK s') (z : G.all X) :
    capDev j t (pull i ht.subset y) (capDev i s x z) =
      capDev l u (mul hu.subset x y) z := by
  subst t l u
  have m := (hi.comp hj)
  have mt : Set.MapsTo (ptMap i) (ptMap i ⁻¹' s') (s ∩ s') :=
    fun _ h => ⟨hi.mem _,h⟩
  apply m.bijective.1
  rw [m.push_capDev, G.push_comp hj.proper hi.proper hj.maps mt, hj.push_capDev,
    ← CapProjectionAPI.cap_proj hi.proper .rfl hi.maps mt (by rw [Set.inter_comm]),
    hi.push_capDev, WK.mul_comm _ (by rw [Set.inter_comm]), cap_assoc _ _ Set.inter_subset_left]
end

omit [GPushAPI k] in
private lemma pull_congr {u v : T ⟶ X} (e : u = v) {t : Set T.Pt}
    (h : ptMap u ⁻¹' s ⊆ t) (h' : ptMap v ⁻¹' s ⊆ t) :
    pull u h = pull v h' := by subst v; rfl

lemma chargeG_nat [CapProjectionAPI k] (hi : Holds i s) (x : WK s) :
    (chargeG i x).Natural := by
  intro T U T' U' _ _ _ _ u v g u' v' g' sq sq' l r hl el _ cart z
  have hr := hl.base cart.flip
  have ht : ptMap l ⁻¹' ptMap u' ⁻¹' s = ptMap u ⁻¹' s := by
    ext a; simp only [Set.mem_preimage,← el, ptMap_comp]
  unfold chargeG
  erw [(hi.base sq').capDev_push (hi.base sq) hl hr cart.w ht, pull_pull, pull_congr el _ .rfl]

lemma chargeG_flat [CapAPI k] (hi : Holds i s) (x : WK s) {j : S ⟶ Z} (hj : Flat j) :
    (chargeG i x).Commutes (flatG j) := by
  intro T U V W _ _ _ _ u _ _ _ _ q _ _ sq sq' cart z
  have ht : ptMap q ⁻¹' ptMap u ⁻¹' s ⊆ ptMap (q ≫ u) ⁻¹' s := by
    intro _ h; simpa only [Set.mem_preimage, ptMap_comp] using h
  unfold chargeG flatG
  rw [← (hi.base sq).capDev_pull (hi.base (cart.paste_horiz sq)) cart (hj.base sq') ht,
    pull_pull]

lemma chargeG_comm [CapAPI k] [CapProjectionAPI k] (hi : Holds i s)
    {j : S ⟶ Z} {t : Set Z.Pt} (hj : Holds j t) (x : WK s) (y : WK t) :
    (chargeG i x).Commutes (chargeG j y) := by
  intro T U V W _ _ _ _ u _ g d _ q a b sq sq' cart z
  have hs : ptMap q ⁻¹' ptMap u ⁻¹' s = ptMap (q ≫ u) ⁻¹' s := by
    ext; simp only [Set.mem_preimage, ptMap_comp]
  have ht : ptMap g ⁻¹' ptMap d ⁻¹' t = ptMap (g ≫ d) ⁻¹' t := by
    ext; simp only [Set.mem_preimage, ptMap_comp]
  have e := (hj.base sq').capDev_mul (hi.base (cart.paste_horiz sq)) hs
    cart.w.symm (Set.inter_comm _ _) (pull d .rfl y) (pull u .rfl x) z
  have e' := (hi.base sq).capDev_mul (hj.base (cart.flip.paste_horiz sq')) ht
    rfl rfl (pull u .rfl x) (pull d .rfl y) z
  rw [pull_pull,WK.mul_comm _ .rfl] at e
  rw [pull_pull] at e'
  exact e.trans e'.symm

end Holds
end ChowBuild
end OAI.NumberTheory.Langlands.AG
