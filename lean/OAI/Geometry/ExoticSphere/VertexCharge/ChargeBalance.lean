import OAI.Geometry.ExoticSphere.VertexCharge.PeripheralClasses
import OAI.Geometry.ExoticSphere.VertexCharge.RibbonNormalForm

/-!
The charge of the assembled ribbons is the sum of the central contribution and the charges carried
by the incident seams.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open Decomposition Skein.FramedFamily Skein.FramedCurve Skein.TorusSlopes
open Manifold.Gluing Manifold.Cutting Manifold.Surface Manifold.TorusGluing
open Set Function Filter _root_.Topology

namespace VertexModel
variable {Y : Manifold.Collars.OrientedManifold 3} {b : Bool} (T : VertexModel Y b)

lemma near_avoidsCollar {d : ℝ} (hd : d < 1) (i : Free b) (y)
    (h : y ∉ range (T.collarPlacement i).f) :
    ∀ᶠ y' in 𝓝 y, ∀ p : thickenedTorus.X, (collarDepth p.2).val < d → y' ≠
      (T.collarPlacement i).f p := by
  rcases T.cover y with ⟨q,rfl⟩ | ⟨hb,a,rfl⟩
  · have k : d < Pages.PlanarCurves.depth i.val q.2.val :=
      hd.trans_le (not_lt.mp fun u => h ((T.mem_collarPlacement _ _).mpr u))
    have c : Continuous (fun q : pantsBundle.X => Pages.PlanarCurves.depth i.val q.2.val) :=
      ((Pages.PlanarCurves.depth_continuous i.val).comp continuous_subtype_val).comp continuous_snd

    rw [← (placeHere _ _).map, eventually_map]
    filter_upwards [c.continuousAt.eventually (eventually_gt_nhds k)] with q hq
    intro p hp e
    exact hq.not_gt ((T.collarPlacement_depth i e).trans_lt hp)
  rw [← (placeHere _ _).map, eventually_map]
  exact Eventually.of_forall fun q p _ e => Set.disjoint_left.mp (T.collarPlacement_tube i hb)
    (mem_range_self p) ⟨q, e⟩

private lemma fix_ribbon (x : Ribbon Y.toOpenManifold) (f : Manifold.Collars.OrientedEmbedding Y Y)
    (hf : ∀ y ∈ x.s, f.f =ᶠ[𝓝 y] id) : x.place f = x := by
  apply Ribbon.ext
  · rw [Ribbon.place_s, image_congr (g := id) (fun y hy => (hf y hy).eq_of_nhds), image_id]
  rintro _ ⟨y, hy, rfl⟩
  rw [Ribbon.place_v f hy, (hf y hy).eq_of_nhds, d_congr (hf y hy), d_id]
  rfl

variable {T}

lemma AvoidsCollar.fixed {x : Ribbon Y.toOpenManifold} {i} (h : T.AvoidsCollar i x)
    (f : Manifold.Collars.OrientedEmbedding Y Y) {d : ℝ} (hd : d < 1)
    (hf : ∀ y, (∀ p : thickenedTorus.X, (collarDepth p.2).val < d → y ≠ (T.collarPlacement i).f p) →
        f.f y = y) :
    x.place f = x :=
  fix_ribbon _ _ fun y hy => (T.near_avoidsCollar hd i y (Set.disjoint_left.mp h hy)).mono (hf ·)

end VertexModel

namespace SeamModel
open Incidence

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam}
variable (T : SeamModel P i) (j : IncidentSlots i)

lemma fixed {x} (h : T.AvoidsCollar (T.freeBoundaries j) x)
    (f : Manifold.Collars.OrientedEmbedding (piece P i).inside (piece P i).inside) {d : ℝ}
      (hd : d < 1)
    (hf : ∀ y, (∀ z (b : OpenUnit), b.val < d →
      y ≠ (piece P i).body.innerCollar ((P.seamBoundary i).chart j z, b)) → f.f y = y) :
    x.place f = x := by
  refine h.fixed f hd (fun y g => hf y ?_)
  rintro ⟨z, w⟩ b hb
  obtain ⟨k, rfl⟩ := collarDepth_surj b
  rw [← T.collarPlacement_apply]
  exact g ((turn (T.transition j)).f ((z, w), k)) (by
    rw [turn_apply, signedHeight_id (T.transition_det j)]
    exact hb)

def reparametrize : OrderedSlopes → OrderedSlopes :=
  (TorusReparametrization.byTurn (T.transition j)).orderedSlopes

lemma reparametrize_slopes (s : OrderedSlopes) :
    (T.reparametrize j s).slopes = s.slopes.map (Charge.Collar.transform (T.transition j)) :=
  TorusReparametrization.turn_slopes (T.transition_det j) _

lemma reparametrize_place (s : OrderedSlopes) :
    (T.reparametrize j s).link.place (T.toVertexModel.collarPlacement (T.freeBoundaries j)) =
      s.link.place (T.collarPlacement j) := by
  rw [collarPlacement, Ribbon.place_then, TorusReparametrization.turn_orderedSlopes]
  rfl

variable {T j}

private local instance : T2Space (piece P i).inside.X := (piece P i).inside.hausdorff

lemma join_collarPlacement {flag x} (w : T.NormalForm flag x) (s : OrderedSlopes)
    (earlier : ∀ p, (T.collarPlacement j).f p ∈ x.s → ∀ q ∈ s.link.s, p.2 < q.2) :
    ∃ d, T.NormalForm flag (x.union (s.link.place (T.collarPlacement j)) d) := by
  let a := turn (T.transition j)
  have snd (p) : (a.f p).2 = p.2 := by rw [turn_apply, signedHeight_id (T.transition_det j)]; rfl
  have e : T.Earlier (T.freeBoundaries j) x (T.reparametrize j s).link := by
    have eq : s.link.place a = (T.reparametrize j s).link :=
      TorusReparametrization.turn_orderedSlopes ..
    rw [← eq]
    intro p hp
    obtain ⟨r, rfl⟩ := turn_surjective (T.transition j) p
    rintro _ ⟨q, hq, rfl⟩
    rw [snd, snd]
    exact earlier r hp q hq
  simpa only [T.reparametrize_place] using w.join _ (Or.inl e)

variable (T j)

def CollarFactorization (f : Manifold.Collars.OrientedEmbedding thickenedTorus (piece P i).inside)
    (k : Band → OpenUnit) :
    Prop :=
  StrictAnti k ∧ ∀ z h, f.f (z, h) = (piece P i).body.innerCollar ((P.seamBoundary i).chart j z,
      k h)

lemma collarFactorization_collarPlacement {f k} (h : CollarFactorization j f k) :
    ∃ l, StrictMono l ∧ (∀ z, collarDepth (l z) = k z) ∧
      f.f = (T.collarPlacement j).f ∘ Prod.map id l := by
  choose l e using fun z => collarDepth_surj (k z)
  refine ⟨l, ?_, e, ?_⟩
  · intro x y g
    by_contra! n
    exact (h.1 g).not_ge (by rw [← e, ← e]; exact collarDepth_strict.antitone n)
  · funext ⟨⟨z, w⟩, a⟩
    exact (h.2 _ _).trans (by rw [← e]; exact (T.collarPlacement_apply ..).symm)

lemma collarFactorization_reparametrize {f k} (h : CollarFactorization j f k) (s : OrderedSlopes) :
    ∃ s' : OrderedSlopes, s'.slopes = s.slopes ∧
      s.link.place f = (T.reparametrize j s').link.place (T.toVertexModel.collarPlacement
          (T.freeBoundaries j)) := by
  obtain ⟨l, p, -, e⟩ := T.collarFactorization_collarPlacement j h
  let c := TorusReparametrization.level l p (TorusReparametrization.reg_height e)
  refine ⟨c.orderedSlopes s, TorusReparametrization.level_slopes _, ?_⟩
  rw [reparametrize_place]
  exact c.orderedSlopes_via (by rw [TorusReparametrization.level_fn]; exact e) _

open scoped Skein.TorusSlopes

lemma reparametrize_surj (s : OrderedSlopes) :
    ∃ s', s'.slopes = s.slopes.map (Charge.Collar.transform (T.transition j)⁻¹) ∧
      (T.reparametrize j s').slopes = s.slopes := by
  have d : (T.transition j)⁻¹.det = 1 := by rw [det_inv, T.transition_det]
  refine ⟨_, TorusReparametrization.turn_slopes d s, ?_⟩
  rw [reparametrize_slopes, TorusReparametrization.turn_slopes d, List.map_map]
  simp [comp_def, ← move_mul, move_one]

def reparametrizedStack (s : IncidentSlots i → OrderedSlopes) (h : Free (cable i)) :
    OrderedSlopes :=
  T.reparametrize (T.freeBoundaries.symm h) (s (T.freeBoundaries.symm h))

lemma reparametrizedStack_at (s : IncidentSlots i → OrderedSlopes) :
    T.reparametrizedStack s (T.freeBoundaries j) = T.reparametrize j (s j) := by rw [reparametrizedStack, Equiv.symm_apply_apply]

def assembledRibbons (flag : Bool) (u : flag = true → cable i = true)
    (s : IncidentSlots i → OrderedSlopes) :=
  T.assembleStacks flag u (T.reparametrizedStack s)

variable {T} {s s' : IncidentSlots i → OrderedSlopes} {flag : Bool}
  {u : flag = true → cable i = true}

lemma assembledRibbons_slide (e : ∀ j, (s j).slopes = (s' j).slopes) :
    Ribbon.Isotopic (T.assembledRibbons flag u s) (T.assembledRibbons flag u s') :=
  VertexModel.assembleStacks_slide fun k => by rw [reparametrizedStack, reparametrizedStack, reparametrize_slopes, reparametrize_slopes, e]

lemma assembledRibbons_of {x} (w : T.NormalForm flag x) :
    ∃ u s, Ribbon.Isotopic x (T.assembledRibbons flag u s) := by
  obtain ⟨u, a, m⟩ := w.stow
  choose s _ k using fun j => T.reparametrize_surj j (a (T.freeBoundaries j))
  refine ⟨u, s, m.trans (VertexModel.assembleStacks_slide ?_)⟩
  intro f
  obtain ⟨j, rfl⟩ := T.freeBoundaries.surjective f
  rw [T.reparametrizedStack_at, k]

private lemma ribbon_empty_of_slopes {t : OrderedSlopes} (h : t.slopes = []) :
    t.link = Ribbon.empty _ := by
  have e : t = OrderedSlopes.nil := OrderedSlopes.ext (List.map_eq_nil_iff.mp h)
  rw [e, OrderedSlopes.link_nil]

private lemma reparametrizedStack_empty (h : (s j).slopes = []) :
    (T.reparametrizedStack s (T.freeBoundaries j)).link = Ribbon.empty _ := by
  apply ribbon_empty_of_slopes
  rw [reparametrizedStack_at, reparametrize_slopes, h]; rfl

lemma assembledRibbons_clear (h : (s j).slopes = []) :
    T.AvoidsCollar (T.freeBoundaries j) (T.assembledRibbons flag u s) :=
  T.toVertexModel.assemble_avoidsCollar (h := T.toVertexModel.tail_central) _
    (reparametrizedStack_empty j h)

lemma assembledRibbons_empty (h : ∀ j, (s j).slopes = []) :
    T.assembledRibbons flag u s = T.tail flag u := by
  unfold assembledRibbons VertexModel.assembleStacks
  have e : (fun f => (T.reparametrizedStack s f).link) = fun _ => Ribbon.empty _ := by
    funext f
    obtain ⟨j, rfl⟩ := T.freeBoundaries.surjective f
    exact reparametrizedStack_empty j (h j)
  rw [e, T.toVertexModel.assemble_empty]

lemma assembledRibbons_collarFactorization (h : (s j).slopes = []) {f k}
    (p : CollarFactorization j f k)
    (same : ∀ j', j' ≠ j → (s' j').slopes = (s j').slopes) :
    ∃ d, Ribbon.Isotopic ((T.assembledRibbons flag u s).union ((s' j).link.place f) d)
      (T.assembledRibbons flag u s') := by
  obtain ⟨t, e, v⟩ := T.collarFactorization_reparametrize j p (s' j)
  let b := update s j t
  have m : Ribbon.Isotopic (T.assembledRibbons flag u b) (T.assembledRibbons flag u s') :=
    assembledRibbons_slide (by
      intro j'
      by_cases ne : j' = j
      · simpa [b, ne] using e
      · simpa [b, ne] using (same j' ne).symm)
  rw [v, ← show T.reparametrizedStack b (T.freeBoundaries j) = T.reparametrize j t by rw [reparametrizedStack_at]; simp [b]]
  obtain ⟨d, q⟩ := VertexModel.assemble_add
    (h := T.toVertexModel.tail_central (h := u))
    (f := fun k => (T.reparametrizedStack s k).link) (g := fun k => (T.reparametrizedStack b k).link)
    (by
      intro k
      obtain ⟨j', rfl⟩ := T.freeBoundaries.surjective k
      intro ne
      rw [reparametrizedStack_at, reparametrizedStack_at, show b j' = s j' from
        update_of_ne (fun e => ne (congrArg T.freeBoundaries e)) _ _])
    (reparametrizedStack_empty j h)
  exact ⟨d, by erw [← q]; exact m⟩

open Charge.Collar

lemma transition_ex : transform (T.transition j) firstSlope = firstSlope := by
  simp [transform, transition, firstSlope]

lemma assembledRibbons_vertical (v : ∀ j, vertical (s j)) {no} :
    ∃ R : VertexModel.PointConfiguration, T.assembledRibbons false no s =
      R.ribbon.place T.base := by
  apply VertexModel.assembleStacks_vertical
  intro k
  obtain ⟨j, rfl⟩ := T.freeBoundaries.surjective k
  intro a ha
  have e : a.slope ∈ (T.reparametrizedStack s (T.freeBoundaries j)).slopes :=
    List.mem_map.mpr ⟨_, ha, rfl⟩
  rw [reparametrizedStack_at, reparametrize_slopes] at e
  obtain ⟨_, h, q⟩ := List.mem_map.mp e
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  rw [← q]
  rcases v j p hp with e|e
  · rw [e, transition_ex]; exact Or.inl rfl
  · rw [e, move_neg, transition_ex]; exact Or.inr rfl

variable (T)

def transverseSlope : ℤ × ℤ := transform (T.transition j)⁻¹ secondSlope

lemma transverseSlope_snd : (T.transverseSlope j).2 = 1 := by
  have e : transform (T.transition j) (T.transverseSlope j) = secondSlope := by
    rw [transverseSlope, ← move_mul, mul_inv_cancel, move_one]
  have k := congrArg Prod.snd e
  simpa only [secondSlope, transform, transition, zero_mul, one_mul, zero_add] using k

variable (z : Circle)

private lemma constant_layer (a : OrderedSlopes) (h : ∀ p ∈ a.slopes, p.1 = 0) :
    ∃ b : OrderedSlopes, b.slopes = a.slopes ∧ ∀ q ∈ b.link.s, q.1.1 = z := by
  let f (p : FramedSlope) := {p with base := (z, 1)}
  let b : OrderedSlopes := ⟨a.framedSlopes.map f, List.pairwise_map.mpr a.heights_increasing⟩
  refine ⟨b, by simp [OrderedSlopes.slopes, b, f], ?_⟩
  intro q hq
  obtain ⟨p, hp, g⟩ := b.mem_link.mp hq
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
  obtain ⟨w, rfl⟩ := (f u).link_s ▸ g
  have e := h u.slope (List.mem_map.mpr ⟨_, hu, rfl⟩)
  exact show z * w ^ u.slope.1 = z by rw [e,zpow_zero,mul_one]

lemma assembledRibbons_transverseSlope
    (v : ∀ j, ∀ p ∈ (s j).slopes, p = T.transverseSlope j ∨ p = -T.transverseSlope j)
    {no} :
    ∃ y, Ribbon.Isotopic (T.assembledRibbons false no s) y ∧
      y.s ⊆ range (fun p => T.base.f (z, p)) := by
  have v' : ∀ k, ∀ p ∈ (T.reparametrizedStack s k).slopes, p.1 = 0 := by
    intro k
    obtain ⟨j, rfl⟩ := T.freeBoundaries.surjective k
    rw [reparametrizedStack_at, reparametrize_slopes]
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rcases v j q hq with rfl|rfl
    · rw [transverseSlope, ← move_mul, mul_inv_cancel, move_one]; rfl
    · rw [move_neg, transverseSlope, ← move_mul, mul_inv_cancel, move_one]
      exact neg_zero
  choose a e c using fun k => constant_layer z _ (v' k)
  refine ⟨T.assembleStacks false no a, (VertexModel.assembleStacks_slide e).symm, ?_⟩
  rw [VertexModel.assembleStacks_false]
  intro y hy
  obtain ⟨k, ⟨⟨z', w⟩, b⟩, hp, rfl⟩ := (T.toVertexModel.mem_peripheralRibbon _).mp hy
  have : z' = z := c k _ hp
  rw [this, VertexModel.collarPlacement_apply]
  exact ⟨_, rfl⟩

end SeamModel
end VertexCharge

end

end OAI.Geometry.ExoticSphere

/-! ## Charge bookkeeping in a vertex -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge.SeamModel
open Decomposition Skein.FramedFamily Skein.FramedCurve Skein.TorusSlopes
open Manifold.Gluing Manifold.Cutting Manifold.Surface Manifold.TorusGluing
open Set Function Filter _root_.Topology

open Incidence
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc Charge.Collar
open scoped CohomologyCharts
variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam} (T : SeamModel P i)

abbrev ChargeGroup (P : SeamDecomposition r) (i : Seam) := Hc (piece P i).inside.X 2

def chargeMap (j : IncidentSlots i) : (ℤ × ℤ) →+ ChargeGroup P i :=
  (push (T.leg_open j shallow_cts shallow_anti) 2).comp torusBandChargeClass.symm.toAddMonoidHom

def totalCharge : (IncidentSlots i → ℤ × ℤ) →+ ChargeGroup P i where
  toFun b := ∑ j, T.chargeMap j (b j)
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]

lemma totalCharge_apply (b) : T.totalCharge b = ∑ j, T.chargeMap j (b j) := rfl

def centralCharge : Bool → ChargeGroup P i
  | false => 0
  | true => T.peripheral none

def Balanced (flag : Bool) (b : IncidentSlots i → ℤ × ℤ) : Prop :=
  T.centralCharge flag + T.totalCharge b = 0

lemma balanced_zero : T.Balanced false 0 := by simp [Balanced, centralCharge]

def along (b : IncidentSlots i → ℤ × ℤ) : ℤ := ∑ j, ((b j).1 + T.height j * (b j).2)

private def side (b : IncidentSlots i → ℤ × ℤ) (j : IncidentSlots i) : ℤ := (b j).2

private def freeClass (j : IncidentSlots i) := T.peripheral (T.freeBoundaries j).val

private lemma totalCharge_formula (b) :
    T.totalCharge b = T.along b • T.fiber - linearCombination T.freeClass (side b) := by
  rw [totalCharge_apply, along, Finset.sum_smul,
    show linearCombination T.freeClass (side b) = ∑ j, side b j • T.freeClass j from rfl, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change push _ 2 (torusBandChargeClass.symm (b j)) = _
  rw [leg_chargeClass T _ shallow_cts shallow_anti, AddEquiv.apply_symm_apply]; rfl

private lemma select (k : ℤ) (ys : IncidentSlots i → ℤ) :
    ∃ b, T.along b = k ∧ side b = ys := by
  let d := T.freeBoundaries.symm ⟨some 0, by simp⟩
  exact ⟨fun j => ((if j = d then k else 0) - T.height j * ys j, ys j),
    by simp [along], rfl⟩

section Product
variable (h : cable i = false)

private def freeBoundaryVector (j : IncidentSlots i) := edge (T.freeBoundaries j).val

private lemma product_totalCharge (b) :
    T.prodChargeClass h (T.totalCharge b) = (T.along b, -linearCombination T.freeBoundaryVector
        (side b)) := by
  have k :
      T.prodChargeClass h (linearCombination T.freeClass (side b)) = ∑ j,
        side b j • (0, T.freeBoundaryVector j) := by
    change T.prodChargeClass h (∑ j, side b j • T.peripheral (T.freeBoundaries j).val) = _
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_zsmul, VertexModel.prodChargeClass_peripheral]; rfl
  rw [totalCharge_formula, map_sub, k, map_zsmul, VertexModel.prodChargeClass_fiber]
  apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, linearCombination, -zsmul_eq_mul]

include h
private lemma product_peripheralGenerators : PeripheralGenerators T.freeBoundaryVector :=
  (edge_peripheralGenerators 2).reindex (T.freeBoundaries.trans
    ⟨Subtype.val, fun j => ⟨j, fun _ => h⟩, fun _ => rfl, fun _ => rfl⟩)

lemma balanced_product (b) :
    T.Balanced false b ↔ T.along b = 0 ∧ ∀ j j', (b j).2 = (b j').2 := by
  rw [Balanced, centralCharge, zero_add, ← (T.prodChargeClass h).injective.eq_iff,
      product_totalCharge, map_zero,
      Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero, (T.product_peripheralGenerators h).ker]
  rfl

private lemma product_surj : Surjective T.totalCharge := by
  intro x
  obtain ⟨ys, e⟩ := (T.product_peripheralGenerators h).onto (-(T.prodChargeClass h x).2)
  obtain ⟨b, a, s⟩ := T.select (T.prodChargeClass h x).1 ys
  exact ⟨b, (T.prodChargeClass h).injective (by rw [product_totalCharge, a, s, e, neg_neg])⟩

end Product

section Cable
variable (h : cable i = true)
include h

private def boundaryClass (j : Option (IncidentSlots i)) : ChargeGroup P i :=
  j.elim (T.peripheral none) T.freeClass

private lemma cable_peripheralGenerators : PeripheralGenerators T.boundaryClass := by
  have a :=
    (edge_peripheralGenerators 2).reflect (T.cableChargeClass h)
      (T.toVertexModel.cableChargeClass_peripheral h)
  let e : IncidentSlots i ≃ {k : BoundaryIndex 2 // k ≠ none} := T.freeBoundaries.trans
    (Equiv.subtypeEquivRight (q := (· ≠ none)) (by intro; simp [h]))
  let f := (Equiv.optionCongr e).trans (Equiv.optionSubtypeNe none)
  have g : T.boundaryClass = T.peripheral ∘ f := funext fun | none => rfl | some _ => rfl
  rw [g]
  exact a.reindex f

private lemma cable_totalCharge (flag b) :
    T.centralCharge flag + T.totalCharge b =
      linearCombination T.boundaryClass (Option.elim · (flag.toNat + 2 * T.along b) (-side b)) := by
  have t : T.centralCharge flag = (flag.toNat : ℤ) • T.peripheral none := by
    cases flag <;> simp [centralCharge]
  rw [t, totalCharge_formula, VertexModel.fiber_eq _ h, smul_comm (T.along b) (2 : ℤ)]
  simp [linearCombination, Fintype.sum_option, boundaryClass, add_smul, mul_smul, sub_eq_add_neg,
      add_assoc]

lemma balanced_cable (flag b) :
    T.Balanced flag b ↔ ∀ j, flag.toNat + 2 * T.along b = -(b j).2 := by
  rw [Balanced, cable_totalCharge _ h, (T.cable_peripheralGenerators h).ker]
  refine ⟨fun a j => a none (some j), ?_⟩
  rintro g (_ | j) (_ | k)
  exacts [rfl, g k, (g j).symm, (g j).symm.trans (g k)]

private lemma cable_surj : Surjective T.totalCharge := by
  intro x
  obtain ⟨c, rfl⟩ := (T.cable_peripheralGenerators h).onto x
  obtain ⟨b, a, s⟩ := T.select 0 (fun j => c none - c (some j))
  refine ⟨b, ?_⟩
  rw [← zero_add (T.totalCharge b), show (0 : ChargeGroup P i) = T.centralCharge false from rfl]
  rw [cable_totalCharge _ h, a, s]
  let k := fun _ : Option (IncidentSlots i) => c none
  have z : linearCombination T.boundaryClass k = 0 := ((T.cable_peripheralGenerators h).ker _).mpr (by intros; rfl)
  refine (congrArg (linearCombination T.boundaryClass) (a₂ := c-k) ?_).trans
    (by rw [map_sub, z, sub_zero])
  funext j
  cases j <;> simp [k]

end Cable

lemma totalCharge_surj : Surjective T.totalCharge := by
  cases h : cable i
  · exact T.product_surj h
  · exact T.cable_surj h

lemma balanced_adjust (flag b) (h : ∃ z, T.centralCharge flag + T.totalCharge b = z + z) :
    ∃ c, T.Balanced flag (b + (c+c)) := by
  obtain ⟨z, h⟩ := h
  obtain ⟨c, g⟩ := T.totalCharge_surj (-z)
  exact ⟨c, by rw [Balanced, map_add, map_add, g, ← add_assoc, h]; abel⟩

lemma balanced_common {flag b} (u : flag = true → cable i = true) (w : T.Balanced flag b) :
    ∃ n, (∀ j, (b j).2 = n) ∧ (flag = true ↔ cable i = true ∧ Odd n) := by
  cases h : cable i
  · have : flag = false := by simpa [h] using u
    subst flag
    let d := T.freeBoundaries.symm ⟨some 0, by simp⟩
    exact ⟨(b d).2, fun j => ((T.balanced_product h b).mp w).2 j d, by simp⟩
  · refine ⟨-(flag.toNat + 2 * T.along b), fun j => ?_, ?_⟩
    · rw [((T.balanced_cable h _ _).mp w) j, neg_neg]
    · rw [Int.odd_iff]
      cases flag <;> simp
      omega

lemma balanced_double :
    ∃ b, T.Balanced false ((2 : ℤ) • b) ∧ ∀ j, (b j).2 = 2 := by
  obtain ⟨b, a, s⟩ := T.select (if cable i then -1 else 0) (fun _ => 2)
  have v (j) : (b j).2 = 2 := congrFun s j
  have e : T.Balanced false b := by
    cases h : cable i
    · rw [T.balanced_product h, a]
      exact ⟨by simp [h], fun j j' => (v j).trans (v j').symm⟩
    · rw [T.balanced_cable h, a]
      intro j
      rw [v, h]; rfl
  simp only [Balanced, centralCharge, zero_add] at e
  exact ⟨b, by rw [Balanced, centralCharge, zero_add, map_zsmul, e, smul_zero], v⟩

lemma chargeMap_d (j : IncidentSlots i) {d : Band → OpenUnit} (c : Continuous d) (m : StrictAnti d)
    (b : ℤ × ℤ) :
    T.chargeMap j b = push (T.leg_open j c m) 2 (torusBandChargeClass.symm b) := by
  change push (T.leg_open _ shallow_cts shallow_anti) 2 (torusBandChargeClass.symm b) = _
  rw [leg_chargeClass T _ shallow_cts shallow_anti, leg_chargeClass T _ c m]

def SupportedInCollar (j : IncidentSlots i) (f : Manifold.Collars.OrientedEmbedding
      (piece P i).inside (piece P i).inside) :
    Prop :=
  ∀ y, (∀ z (b : OpenUnit), b.val < 3/4 →
      y ≠ (piece P i).body.innerCollar ((P.seamBoundary i).chart j z, b)) → f.f y = y

private def deep (w : Band) : OpenUnit := ⟨(7 - w.val)/8, by
  constructor <;> linarith [w.property.1, w.property.2]⟩

include T in
lemma supportedInCollar_push {j : IncidentSlots i} {f : Manifold.Collars.OrientedEmbedding
      (piece P i).inside (piece P i).inside}
    (h : SupportedInCollar j f) (x : ChargeGroup P i) : push f.embedding 2 x = x := by
  have m : StrictAnti deep := fun _ _ w =>
    div_lt_div_of_pos_right (sub_lt_sub_left (show (_ : Band).val < _ from w) _) (by norm_num)
  have c : Continuous deep := by unfold deep; fun_prop
  obtain ⟨b, rfl⟩ := T.totalCharge_surj x
  rw [totalCharge_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [T.chargeMap_d k c m]

  symm
  apply push_comp_eq
  funext ⟨z, w⟩
  symm
  apply h
  intro z' a ha e

  have eq := congrArg (piece P i).body.inner.f e
  rw [leg, CollaredManifold.map_innerCollar, CollaredManifold.map_innerCollar] at eq
  have g := ((piece P i).body.collar.emb.injective eq)
  have : (deep w).val = a.val := congrArg (fun z => z.2.val) g
  rw [← this] at ha
  change (7 - w.val)/8 < _ at ha
  linarith [w.property.2]

end VertexCharge.SeamModel

end

end OAI.Geometry.ExoticSphere
