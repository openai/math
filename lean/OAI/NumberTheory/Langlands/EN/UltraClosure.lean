module

public import OAI.NumberTheory.Langlands.EN.UltraAPI
import OAI.NumberTheory.Langlands.EN.Control
import OAI.NumberTheory.Langlands.EN.UltraProof.GeoOps
import OAI.NumberTheory.Langlands.EN.GeoBuild
import OAI.NumberTheory.Langlands.EN.UltraProof.WorldHeight
import OAI.NumberTheory.Langlands.UltraTits
import OAI.NumberTheory.Langlands.EN.WorldCost
import OAI.NumberTheory.Langlands.EN.EntropyHeat
import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.Tits.BusemannPairing
import OAI.NumberTheory.Langlands.Tits.TitsCone
import Mathlib.Algebra.BigOperators.Field

/-!
# Closure: results on ultralimits in entropy geometry

Final proof components: ultralimits with heat; costs and minimizers.
The theorem `ultraResults` supplies all conclusions of `UltraAPI`.
-/

/-!
# Ultralimits and heat
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.UltraProof

open _root_.Filter
open scoped Topology

variable {I : Type} {F : LabelFamily I} {K : LabelKit}
  {E : LabLens F K} {s : ULScale I}

lemma tendsto_J {Gs G Hs H} [∀ i, IsCone (Gs i)] {L : GeoUL E s Gs G} {M : GeoUL E s Hs H}
    {Rs R} (h : SolarUL L M Rs R)
    {A} {c : E.Cursor A} {xs x zs z} (hx : L.RepAt c xs x) (hz : M.RepAt c zs z) :
    Tendsto (fun i => (Rs i).J (xs i) (zs i) / s.H i) F.U.f (𝓝 (R.J x z)) := by
  let := cone L
  have ht : (M.space c).TitsRep (fun i => (Rs i).dir (xs i)) (R.dir x) := by
    apply XUL.titsRep_of_base (M.zeroAt c)
    intro t _
    simp only [Solar.dir_ray]
    exact h (rep_dilate hx t)
  refine (ht.busemann (M.zeroAt c) hz).neg.congr fun i => ?_
  rw [s.distFactor_sq_mul, ← neg_div]
  rfl

variable {Gs : (i : I) → Geo (F.K i)} {G : Geo K} (L : GeoUL E s Gs G)

lemma read_fst {A B} (a : E.Cursor A) (b : E.Cursor B) :
    (L.space (a.prod b)).TitsRep
      (fun i => dilate (s.T i) (readDir (Gs i) (.fst (a.seq i) (b.seq i))))
      (readDir G (.fst A B)) := by
  apply XUL.titsRep_of_base (L.zeroAt (a.prod b))
  intro t ht
  rw [readDir_ray _ _ ht, readLine_fst]
  have ht' : Tendsto (fun i => (s.T i * t) / s.T i) F.U.f (𝓝 t) :=
    tendsto_const_nhds.congr fun i => (mul_div_cancel_left₀ _ (s.T_pos i).ne').symm
  refine ((L.anchorAt a ht').tens (L.zeroAt b)).congr (Eventually.of_forall fun i => ?_)
  rw [Tits.dilate_ray _ _ _ (s.T_pos i).le,
    readDir_ray _ _ (mul_nonneg (s.T_pos i).le ht), readLine_fst]

theorem geoULResults : GeoULResults L where
  interp := rep_interp
  dilate := rep_dilate
  splitAt := rep_split
  heat_fstAt a b _ _ hx _ _ ht := by
    refine ((read_fst L a b).ray hx ht).congr (Eventually.of_forall fun i => ?_)
    rw [Tits.dilate_ray _ _ _ (s.T_pos i).le, mul_div_cancel₀ _ (s.T_pos i).ne']
    rfl
  entropy_fstAt a b _ _ hx := by
    refine ((read_fst L a b).busemann (L.zeroAt _) hx).congr fun i => ?_
    rw [Tits.dilate_busemann _ _ _ (s.T_pos i).le, s.distFactor_sq_mul,
      ← s.T_mul_L, mul_div_mul_left _ _ (s.T_pos i).ne']
    rfl

end OAI.NumberTheory.Langlands.EN.UltraProof

/-!
# Costs and minimizers in world ultralimits

Use recovering sequences and convergence of losses to pass the convexity
inequality for cost and the split-cost axiom. Minimizers stay bounded for
bounded references; hence taking limits yields macro minimizers with the
correct height.
-/

namespace OAI.NumberTheory.Langlands.EN.UltraProof

open _root_.Filter
open scoped Topology

variable {I : Type} {F : LabelFamily I} {K : LabelKit}
  {E : LabLens F K} {s : ULScale I}

lemma fee_convex {xs ys zs : I → EReal} {x y z : EReal}
    (hx : Fee F s xs x) (hy : Fee F s ys y) (hz : Fee F s zs z) (t : ℝ)
    (h : ∀ i (a b : ℝ), xs i ≤ a → ys i ≤ b → zs i ≤ ((1 - t) * a + t * b : ℝ))
    {a b : ℝ} (ha : x ≤ a) (hb : y ≤ b) :
    z ≤ ((1 - t) * a + t * b : ℝ) := by
  by_contra! hz'
  obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real hz'
  have e (i : I) (x : EReal) (a : ℝ) :
      x / (s.H i : EReal) ≤ a ↔ x ≤ (a * s.H i : ℝ) := by
    rw [← not_lt, EReal.lt_div_iff (scale_pos ..) (EReal.coe_ne_top _),
      not_lt, EReal.coe_mul]
  obtain ⟨δ, hδ, eδ⟩ : ∃ δ > 0, c = (1 - t) * (a + δ) + t * (b + δ) :=
    ⟨_, sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc), by ring⟩
  have hxa : x < (a + δ : ℝ) :=
    ha.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hδ))
  have hyb : y < (b + δ : ℝ) :=
    hb.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hδ))
  refine hc'.not_ge (le_of_tendsto hz.tendsto ?_)
  filter_upwards [hx.tendsto.eventually (ge_mem_nhds hxa),
    hy.tendsto.eventually (ge_mem_nhds hyb)] with i hi hi'
  rw [e, eδ, add_mul, mul_assoc, mul_assoc t]
  exact h i _ _ ((e ..).mp hi) ((e ..).mp hi')

variable {V : Type} {Ws : (i : I) → World (F.K i) V} {W : World K V}
  (L : WorldUL E s Ws W)

section OnePerPlace

variable [∀ i, WorldLaw (Ws i)]
variable {A : Lab K} {a : E.Cursor A} (D : Finset V)
  {zs : (i : I) → (v : V) → State ((Ws i).loc v) (a.seq i)}
  {z : (v : V) → State (W.loc v) A}
  (hz : ∀ v, (L.loc v).RepAt a (fun i => zs i v) (z v))
include hz

lemma fee_local {xs x} (hx : L.gen.RepAt a xs x) {b}
    (hb : Fee F s (fun i => (Ws i).height (xs i)) b) :
    Fee F s (fun i => (Ws i).localCost D (zs i) (xs i))
      (b - (↑(∑ v ∈ D, W.wt v * (W.sun v).J x (z v)) : EReal)) := by
  unfold World.localCost baseCost
  apply hb.sub_real
  simp only [Finset.sum_div]
  refine tendsto_finsetSum D fun v _ => ?_
  simp only [mul_div_assoc]
  exact (L.wt v).mul (tendsto_J (L.sun v) hx (hz v))

lemma lower {xs x} (hx : L.gen.RepAt a xs x) :
    ∃ y, Fee F s (fun i => (Ws i).localCost D (zs i) (xs i)) y ∧
      W.localCost D z x ≤ y := by
  obtain ⟨_, hb⟩ := exists_fee L hx
  exact ⟨_, fee_local L D (zs := zs) hz hx hb, EReal.sub_le_sub (le_fee L hx hb) le_rfl⟩

lemma upper (x) :
    ∃ xs, L.gen.RepAt a xs x ∧
      Fee F s (fun i => (Ws i).localCost D (zs i) (xs i)) (W.localCost D z x) := by
  obtain ⟨_, hx, hb⟩ := recover_fee L a x
  exact ⟨_, hx, fee_local L D (zs := zs) hz hx hb⟩

end OnePerPlace

section Transfer

variable [∀ i, WorldLaw (Ws i)]
include L

lemma convex (A) : CostConvex W.wt W.height (fun v => (W.sun v).atLab A) := by
  intro D z x a ha y b hb t ht ht'
  choose zs hz using fun v => (L.loc v).exists_rep (z v)
  obtain ⟨_, hx, hx'⟩ := upper L D (a := E.base A) (zs := fun i v => zs v i) hz x
  obtain ⟨_, hy, hy'⟩ := upper L D (a := E.base A) (zs := fun i v => zs v i) hz y
  obtain ⟨_, hf, h⟩ := lower L D (a := E.base A) (zs := fun i v => zs v i) hz (rep_interp hx hy t)
  exact h.trans (fee_convex hx' hy' hf t (fun i _ _ ha hb =>
    WorldLaw.convex (W := Ws i) _ D _ ha hb ht ht') ha hb)

variable [∀ i, SplitCost (Ws i)]

lemma splitCost : SplitCost W where
  le {A B} D z hzr x := by
    choose zz hzz using fun v => (L.loc v).exists_repAt ((E.base A).prod (E.base B)) (z v)
    let zs i v := splitProj (zz v i)
    have hz v : (L.loc v).RepAt ((E.base A).prod (E.base B)) (fun i => zs i v) (z v) := by
      obtain ⟨ha, hb⟩ := rep_split _ _ (hzz v)
      rw [← (hzr v).splitProj_eq]
      exact ha.tens hb
    obtain ⟨_, hx, hx'⟩ := upper L D (a := (E.base _).prod (E.base _)) (zs := zs) hz x
    obtain ⟨ha, hb⟩ := rep_split _ _ hx
    obtain ⟨_, hf, h⟩ := lower L D (a := (E.base _).prod (E.base _)) (zs := zs) hz (ha.tens hb)
    exact h.trans (hf.le hx' (Eventually.of_forall fun i =>
      SplitCost.le (W := Ws i) D (zs i) (fun _ => isSplit_splitProj _) _))

lemma law : WorldLaw W where
  cone := cone L.gen
  wt_nonneg v := ge_of_tendsto (L.wt v) (Eventually.of_forall fun _ => WorldLaw.wt_nonneg _)
  height_nonneg := height_nonneg L
  height_zero := height_zero L
  height_lsc := height_lsc L
  height_hom := height_hom L
  height_push := height_push L
  height_tens := height_tens L
  height_warm := height_warm L
  convex := convex L

end Transfer

include L in
lemma good [∀ i, GoodWorld (Ws i)] : GoodWorld W where
  toWorldLaw := law L
  toSplitCost := splitCost L
  splitGen := transferSplit L.gen
  splitLoc v := transferSplit (L.loc v)
  controlGen := L.gen.transferControl
  controlLoc v := (L.loc v).transferControl

section Minimization

variable [∀ i, WorldLaw (Ws i)]
variable {A : Lab K} (a : E.Cursor A) (S : RefSpec V)
  (zs : (i : I) → (Ws i).Refs S (a.seq i)) (z : W.Refs S A)
  (hz : ∀ j, (L.geo (S.site j)).RepAt a (fun i => zs i j) (z j))
include hz

omit hz [∀ i, WorldLaw (Ws i)] in
def charge (x : State W.gen A) (b : EReal) :=
  b - (lossSum (fun p => (W.sunAt p).atLab A) S z x : EReal) + (dist x 0 ^ 2 / 2 : ℝ)

omit hz [∀ i, WorldLaw (Ws i)] in
lemma charge_le (x : State W.gen A) (b c) :
    charge S z x b ≤ charge S z x c ↔ b ≤ c := by
  rw [charge, charge, (EReal.addLECancellable_coe _).add_le_add_iff_right]
  simp only [sub_eq_add_neg, ← EReal.coe_neg]
  exact (EReal.addLECancellable_coe _).add_le_add_iff_right

lemma fee_obj {xs x} (hx : L.gen.RepAt a xs x) {b}
    (hb : Fee F s (fun i => (Ws i).height (xs i)) b) :
    Fee F s (fun i => obj ((Ws i).cost S (zs i)) (xs i)) (charge S z x b) := by
  unfold obj World.cost augCost charge
  refine (hb.sub_real ?_).add (.coe ?_)
  · simp only [lossSum, Finset.sum_div]
    refine tendsto_finsetSum _ fun j _ => ?_
    simp only [mul_div_assoc]
    exact (tendsto_J (L.sunAt _) hx (hz j)).const_mul _
  · exact (((hx.dist (L.gen.zeroAt a)).pow 2).div_const _).congr fun i => by
      rw [div_pow, s.D_sq, div_right_comm]

lemma minimizes {xs x} (hx : L.gen.RepAt a xs x)
    (best : ∀ᶠ i in F.U.f, ∀ y,
      obj ((Ws i).cost S (zs i)) (xs i) ≤ obj ((Ws i).cost S (zs i)) y) :
    (∀ y, obj (W.cost S z) x ≤ obj (W.cost S z) y) ∧
    Fee F s (fun i => (Ws i).height (xs i)) (W.height x) := by
  obtain ⟨b, hb⟩ := exists_fee L hx
  have h (y) : charge S z x b ≤ obj (W.cost S z) y := by
    obtain ⟨_, hy, hy'⟩ := recover_fee L a y
    exact (fee_obj L a S zs z hz hx hb).le (fee_obj L a S zs z hz hy hy')
      (best.mono fun i hi => hi _)
  have e : W.height x = b := le_antisymm (le_fee L hx hb) ((charge_le ..).mp (h x))
  subst b
  exact ⟨h, hb⟩

lemma lim_mini [WorldLaw W] (hS : S.Valid W.wt)
    (hSs : ∀ᶠ i in F.U.f, S.Valid (Ws i).wt) :
    L.gen.RepAt a (fun i => (Ws i).minimizer S (zs i)) (W.minimizer S z) ∧
    Tendsto (fun i => (Ws i).height ((Ws i).minimizer S (zs i)) / (s.H i : EReal))
      F.U.f (𝓝 (W.height (W.minimizer S z))) := by
  have hex : ∃ x, L.gen.RepAt a (fun i => (Ws i).minimizer S (zs i)) x := by
    have ht : Tendsto (fun i => (∑ j, S.w j * dist (zs i j) 0) / s.D i)
        F.U.f (𝓝 (∑ j, S.w j * dist (z j) 0)) := by
      simp only [Finset.sum_div]
      refine tendsto_finsetSum _ fun j _ => ?_
      simp only [mul_div_assoc]
      exact ((hz j).dist ((L.geo _).zeroAt a)).const_mul _
    refine L.gen.exists_lim_of_le (L.gen.zeroAt _) ht (hSs.mono fun i hi =>
      div_le_div_of_nonneg_right ?_ (s.D_pos i).le)
    simpa only [World.minimizer_zero] using (Ws i).dist_minimizer_le hi (zs i) (fun _ => 0)
  obtain ⟨x, hx⟩ := hex
  obtain ⟨hm, hb⟩ := minimizes L a S zs z hz hx
    (hSs.mono fun i hi => ((Ws i).isHN hi (zs i)).min)
  have he : W.minimizer S z = x := ((W.isHN hS z).unique (hm _)).symm
  exact he.symm ▸ And.intro hx hb.tendsto

end Minimization

theorem worldULResults : WorldULResults E s Ws W where
  law := law
  splitCost := splitCost
  good := good
  minimizer_limAt L _ _ S hS hSs _ a zs z hz := lim_mini L a S zs z hz hS hSs

end OAI.NumberTheory.Langlands.EN.UltraProof

namespace OAI.NumberTheory.Langlands.EN

open UltraProof

public theorem ultraResults : UltraResults where
  results _ _ := {
    geoResults := geoULResults
    worldResults := worldULResults
    cone := cone
    split := transferSplit
    control := GeoUL.transferControl
    solar := exists_solar
    J := tendsto_J
  }
  geo _ _ _ := RateBound.exists_geo
  world _ _ _ _ _ := exists_world

end OAI.NumberTheory.Langlands.EN
