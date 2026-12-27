module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Covered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BandRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Reach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.SpectatorRibbon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MoreOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Certificate

/-!
# Defect rank estimate for critical ribbons

## Comparing dimension increments in an exterior product

Useful for a rectangle section compared to its detecting band.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.Log.Knot.Tight

open P2

variable {R : Realization} {X Y D D' X₀ X₁ Y₀ Y₁ : Raw R.A}
  {S T U : Subring R.A}
  {K₀ : Knot X D X₀} {K₁ : Knot X D' X₁}
  {L₀ : Knot Y D Y₀} {L₁ : Knot Y D' Y₁}

private lemma sub_rank {i : X ⟶ Y} {p : Y ⟶ X} (h : i ≫ p = 𝟙 _) :
    R.rankA.mat Y.proj - R.rankA.mat X.proj = R.rankA.raw (𝟙 _ - p ≫ i) := by
  rw [sub_eq_iff_eq_add, ← R.rankA_retract _ _ h, ← R.rankA_add_orthogonal, sub_add_cancel]
  · rfl
  all_goals simp [reassoc_of% h]


/-- Dimension increment in the spectator argument. -/
lemma dim_sub (hk₀ : K₀.Tight) (hk₁ : K₁.Tight)
    (hc : Cross S T U) (hx : X.over S)
    {d : D ⟶ D'} {p : D' ⟶ D} (hd : d.over T) (hp : p.over T) (e : d ≫ p = 𝟙 _) :
    R.rankA.mat X₁.proj - R.rankA.mat X₀.proj =
      R.rankA.raw (K₁.map K₁ (𝟙 _) (𝟙 _ - p ≫ d)) := by
  have E : K₀.map K₁ (𝟙 _) d ≫ K₁.map K₀ (𝟙 _) p = 𝟙 _ := by
    rw [hk₁.map_comp _ _ hc hx hx.id hp, e, Category.id_comp, hk₀.map_id]
  rw [sub_rank E,hk₀.map_comp _ _ hc hx hx.id hd,Category.id_comp]
  congr 1
  rw [sub_eq_iff_eq_add,← map_add₂,sub_add_cancel,hk₁.map_id]


/-- Dimension increments are monotone in a retract. -/
lemma dim_sub_mono (hk₀ : K₀.Tight) (hk₁ : K₁.Tight)
    (hl₀ : L₀.Tight) (hl₁ : L₁.Tight)
    (hc : Cross S T U) (hx : X.over S) (hy : Y.over S) (ht : D'.over T)
    {d : D ⟶ D'} {p : D' ⟶ D} (hd : d.over T) (hp : p.over T) (e : d ≫ p = 𝟙 _)
    {i : X ⟶ Y} {r : Y ⟶ X} (hi : i.over S) (he : i ≫ r = 𝟙 _) :
    R.rankA.mat X₁.proj - R.rankA.mat X₀.proj ≤
      R.rankA.mat Y₁.proj - R.rankA.mat Y₀.proj := by
  rw [hk₀.dim_sub hk₁ hc hx hd hp e, hl₀.dim_sub hl₁ hc hy hd hp e]
  have hq := ht.id.sub (hp.comp hd)
  have eq : K₁.map L₁ i (𝟙 _) ≫ L₁.map L₁ (𝟙 _) (𝟙 _ - p ≫ d) ≫ L₁.map K₁ r (𝟙 _) =
      K₁.map K₁ (𝟙 _) (𝟙 _ - p ≫ d) := by
    rw [hl₁.map_comp _ _ hc hy hy.id ht.id, Category.id_comp, Category.comp_id,
      hl₁.map_comp _ _ hc hy hi hq, Category.id_comp, he]
  rw [← eq]
  exact (R.rankA.raw_comp_le_right ..).trans (R.rankA.raw_comp_le_left ..)

end BSD.Log.Knot.Tight

namespace BSD.P4.Wide

open P2 Log

lemma dimE_le_iso {R : Realization} {V : Type} [Nontrivial V]
    {X Y : Wide V (Raw R.A)} {f : X ⟶ Y}
    (F : X.Frame) {a} (ha : X.High a) (hb : Y.High a)
    [IsIso f] (hf : f.Fits 1) :
    X.dimE a ≤ Y.dimE a := by
  obtain ⟨b,hb',h,-⟩ := (inv f).both_high (inv f) a
  have e : a ≤ a ⊔ b := le_sup_left
  let s := F.pull ha e Classical.ofNonempty
  apply R.rankA_le_of_retract (f.onE ha hb (hf.refl _))
    ((inv f).onE hb (ha.mono e) (h.mono le_rfl le_sup_right) ≫ s.retraction)
  rw [Hom.onE_onE_assoc, Hom.congr_onE (IsIso.hom_inv_id f), Hom.onE_id _ _ e]
  exact s.id

end BSD.P4.Wide


namespace BSD.P4.Ribbon.DefectRank

open Log P2

variable {C : Context} {X Y : Ribbon}


private lemma growth {Z : Ribbon} {D E : C.R.Rect}
    (hx : More C Z D X) (hy : More C Z E Y)
    (de : D ≤ E) {a} (ha : X.ceil C ≤ Wide.deg a) :
    (Y.wide C).dimE a - (X.wide C).dimE a ≤
      (Y.density C - X.density C) * (Wide.deg a - X.floor C) := by
  rw [hx.ceil] at ha
  rw [hx.floor]
  let v : Place ℚ := .infinite ratInf
  let b := a.update v (a v + Z.floor C - Wide.deg a)
  let k := -(a v)
  let l := -(b v)
  have le := (Z.floor_le_ceil C).trans ha
  have eq : l-k = Wide.deg a - Z.floor C := by
    simp only [l,k,b,Wide.update_self_apply]; ring
  have bump : Wide.Bump v b a := Wide.Bump.of_update (by linarith)
  have low : (Z.wide C).Low b := by rw [wide_low, Wide.deg_update]; linarith
  suffices (Y.wide C).dimE a - (X.wide C).dimE a ≤
      (Y.wide C).dimB v k l - (X.wide C).dimB v k l by
    simpa only [v,hy.tgt.band_arch_rank,hx.tgt.band_arch_rank,eq,
      max_eq_left (sub_nonneg.mpr le),sub_mul] using this
  have hd := C.model.subset_spread (D.live ∪ E.live)
  have hc := (show C.Block (Z.axes C) from ⟨hx.src.finite,hx.src.subset⟩).cross
    (hx.plain.block.union hy.plain.block)
    (Set.disjoint_union_right.mpr ⟨hx.disjoint,hy.disjoint⟩)
  let pde := Box.physical_mono de

  have hb := C.R.supported.back pde
    ((Box.live_physical _).le.trans (physical_mono (Set.subset_union_left.trans hd)))
    ((Box.live_physical _).le.trans (physical_mono (Set.subset_union_right.trans hd)))
  have hi := C.R.supported.map pde
    ((Box.live_physical _).le.trans (physical_mono (Set.subset_union_left.trans hd)))
    ((Box.live_physical _).le.trans (physical_mono (Set.subset_union_right.trans hd)))
  have he := C.R.supported.obj E.physical
    ((Box.live_physical _).le.trans (physical_mono (Set.subset_union_right.trans hd)))
  exact (hx.tightE ha).dim_sub_mono (hy.tightE ha) (hx.tightB v k l) (hy.tightB ..)
    hc (hx.src.over_E ha) (hx.src.over_B v k l) he hi hb (Box.inc_back ..)
    (hx.src.wide_over.read v l ha le_rfl)
    ((Z.frame C).detect low ha bump).id

/-- The arithmetic rank gain when adding spectator width to a rectangle
is controlled by the rank gain for its detecting band at infinity. -/
lemma rectangle_growth (hx : X.Valid C) (hy : Y.Valid C)
    (empty : X.leaves = ∅)
    (st : X.star = Y.star) (co : X.coeff = Y.coeff) (sc : X.scale = Y.scale)
    (e : X.base X.star.root = Y.base X.star.root)
    (le : X.base ≤ Y.base)
    {a} (ha : X.ceil C ≤ Wide.deg a) :
    (Y.wide C).dimE a - (X.wide C).dimE a ≤
      (Y.density C - X.density C) * (Wide.deg a - X.floor C) := by
  classical
  have sx : (X.star.face : Set ℝ) ⊆ {X.star.root} := by
    rw [← X.insert_leaves,empty]; simp
  have sy : (Y.star.face : Set ℝ) ⊆ {X.star.root} := st ▸ sx
  have E : X.crop C {X.star.root} = Y.crop C {X.star.root} := by
    refine Ribbon.ext st (funext fun i => ?_) co sc
    rw [base_crop,base_crop]
    split
    · simpa [show i = X.star.root by assumption] using e
    rfl
  exact growth (hx.more sx) (E.symm ▸ hy.more sy) (fringe_le hx hy le _) ha

lemma density_empty (X : Ribbon) (hn : ∀ i ∉ X.star.face, X.base i = C.R.ref) :
    (X.keep ∅).density C =
      (Fintype.card X.coeff.ι : ℝ) / C.R.b * ∏ i ∈ X.leaves, X.width i / C.R.b := by
  have hs : X.axes C ⊆ X.star.face := by
    intro i hi
    by_contra h
    exact (hi.resolve_left h) (hn i h)
  rw [density_eq_prod _ _ ((X.live_keep ..).trans hs), ← X.insert_leaves, Finset.prod_insert]

  · have er : (X.keep ∅).factor C X.star.root = 1 := factor_root _ _
    rw [er,one_mul,coeff_keep]
    congr 1
    refine Finset.prod_congr rfl fun i hi => (X.keep ∅).factor_spectator C ?_
    simp [(X.mem_leaves.mp hi).2]
  · simp [leaves]


public lemma dimE_critical_le {X : Ribbon} {C : Context} (cv : CoveredLaw C)
    (hx : X.Valid C)
    (hc : X.Critical) (hn : ∀ i ∉ X.star.face, X.base i = C.R.ref)
    {δ σ} (h : X.Funds δ σ) {a} (ha : X.ceil C ≤ Wide.deg a)
    (ha' : (X.reset .two (X.inflated δ)).ceil C + ∑ i ∈ X.leaves, σ i ≤ Wide.deg a) :
    (X.wide C).dimE a ≤ ((X.keep ∅).wide C).dimE a +
      (Fintype.card X.coeff.ι : ℝ) / C.R.b *
        (Wide.deg a - (X.keep ∅).floor C) *
        ((∏ i ∈ X.leaves, ((X.star.spoke i).mass + δ i) / C.R.b) -
          ∏ i ∈ X.leaves, (X.star.spoke i).mass / C.R.b) := by
  let Y := X.reset .two (X.inflated δ)
  have hy : Y.Valid C := hx.inflate ..
  have hf : Y.Covered σ := h.inflate hc .two
  have reset : Reset X Y .two := .reset _ _ _ (fun _ => X.inflated_off)
  have le := X.le_reset .two h.le_inflated
  have res : Restrict X Y := ⟨le_refl _,rfl,rfl,le⟩
  have ha'' : Y.ceil C + ∑ i ∈ Y.leaves, σ i ≤ Wide.deg a := ha'
  obtain ⟨_,_,e⟩ := cv hy hf ha''
  have := reset.isIso hx hy
  refine (Wide.dimE_le_iso (X.frame C) ha (hf.high ha'') (res.fits hx hy)).trans ?_
  refine (C.R.rankA_le_of_retract _ _ e).trans ?_
  change ((Y.keep ∅).wide C).dimE a ≤ _
  rw [add_comm, ← sub_le_iff_le_add]
  have he : X.base X.star.root = Y.base X.star.root :=
    (X.reset_of_eq .two _ X.inflated_root).symm
  refine (rectangle_growth (hx.keep ∅ (hc.passive hx)) (hf.keep hy ∅) (by ext; simp)
    rfl rfl rfl he le ((X.ceil_keep_le ..).trans ha)).trans ?_
  have hn' : ∀ i ∉ Y.star.face, Y.base i = C.R.ref := fun i hi =>
    (X.reset_of_eq .two _ (X.inflated_outside i hi)).trans (hn i hi)
  have eδ (i : ℝ) (hi : i ∈ X.leaves) :
      Y.width i = (X.star.spoke i).mass + δ i := by
    rw [show Y.width = _ from X.width_reset .., X.inflated_leaf hi, hc i hi]

  rw [density_empty _ hn, density_empty _ hn', show Y.leaves = X.leaves from rfl,
    Finset.prod_congr rfl (fun i hi => congrArg (· / C.R.b) (eδ i hi)),
    Finset.prod_congr rfl (fun i hi => congrArg (· / C.R.b) (hc i hi)), show Y.coeff = X.coeff from rfl]
  exact le_of_eq (by ring)

end BSD.P4.Ribbon.DefectRank

end OAI.NumberTheory.BirchSwinnertonDyer
