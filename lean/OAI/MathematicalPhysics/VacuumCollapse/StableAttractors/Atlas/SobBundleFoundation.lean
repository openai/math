module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.SobBundleBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch

-- internal

/-!
# Basic calculus for Sobolev sections

A finite collection of tiles defines the norm. Use `B.raw n` to bundle
the seminormed space (`Has` and `size` are `B.IsH n` and `B.hNorm n`).
The norm is separating for `B.Good` at all orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas

open scoped Accelerate FastAdditive

open Set Filter
open scoped Topology
set_option autoImplicit false

@[expose] public section
noncomputable section

variable {d : ℕ} {M : Atlas d}
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {a b c : Chart d M} {K : Set (X d)} {x : X d} {p : M}
  {B : Bundle M V} {T : Bundle M W}
  {f g : M → V} {u : X d → V}
  {n m : ℕ} {k : ℕ∞}

namespace Closed

variable (h : M.Closed)

include h

lemma dom_open (hc : c ∈ M.charts) : IsOpen c.dom := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  simpa only [h.pts, nhdsWithin_univ] using (h.good.valid hc).isOpen.2 p hp

lemma nhds_coord (hc : c ∈ M.charts) (hp : p ∈ c.dom) : ContinuousAt c.coord p :=
  ((h.good.valid hc).cont p hp).continuousAt ((h.dom_open hc).mem_nhds hp)

lemma nhds_pt (hc : c ∈ M.charts) (hx : x ∈ c.box) : ContinuousAt c.pt x :=
  ((h.good.valid hc).inv_cont x hx).continuousAt ((h.isOpen c hc).mem_nhds hx)

lemma compat_at (ha : a ∈ M.charts) (hb : b ∈ M.charts)
    (hx : x ∈ a.box) (hx' : a.pt x ∈ b.dom) : CAt ⊤ (b.coord ∘ a.pt) x := by
  have hs := (h.good.compat ha hb _ ((h.good.valid ha).inv_maps hx) hx').1
  rw [(h.good.valid ha).right hx, max_eq_right le_top] at hs
  obtain ⟨g, he, hs⟩ := hs
  rw [(h.isOpen _ ha).nhdsWithin_eq hx] at he hs
  exact hs.self_of_nhds.congr_of_eventuallyEq he.symm

lemma open_inside (t : M.Tile) : IsOpen t.inside :=
  isOpen_iff_mem_nhds.mpr fun _ hp =>
    inter_mem ((h.dom_open t.chart).mem_nhds hp.1)
      ((h.nhds_coord t.chart hp.1).preimage_mem_nhds (isOpen_interior.mem_nhds hp.2))

/-- Extract a finite cover using tiles with any prescribed local property. -/
lemma cover_of_local {P : M.Tile → Prop}
    (hP : ∀ p, ∃ t : M.Tile, p ∈ t.inside ∧ P t) :
    ∃ ts : Finset M.Tile, TilesCover ts ∧ ∀ t ∈ ts, P t := by
  classical
  choose t ht hp using hP
  obtain ⟨s, -, hs⟩ := h.compact.elim_nhds_subcover (fun p => (t p).inside)
    (fun p _ => (h.open_inside _).mem_nhds (ht p))
  refine ⟨s.image t, fun p => ?_, ?_⟩
  · obtain ⟨q, hq, hqp⟩ := mem_iUnion₂.mp (hs (a := p) (by rw [h.pts]; exact mem_univ _))
    exact ⟨_, Finset.mem_image_of_mem _ hq, hqp⟩
  · intro u hu
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hu
    exact hp _

/-- Cover by tiles of any prescribed shape available at arbitrarily small scales. -/
lemma cover_of_shape {P : Set (X d) → Prop}
    (hP : ∀ x, ∀ U ∈ 𝓝 x, ∃ K ∈ 𝓝 x, IsCompact K ∧ K ⊆ U ∧ P K) :
    ∃ ts : Finset M.Tile, TilesCover ts ∧ ∀ t ∈ ts, P t.K := by
  apply h.cover_of_local
  intro p
  obtain ⟨c, hc, hp⟩ := h.good.cover p (by rw [h.pts]; exact mem_univ _)
  obtain ⟨K, hx, hK, hsub, hP⟩ :=
    hP _ _ ((h.isOpen _ hc).mem_nhds ((h.good.valid hc).maps hp))
  exact ⟨⟨c, K, hc, hK, hsub⟩, ⟨hp, mem_interior_iff_mem_nhds.mpr hx⟩, hP⟩

lemma cover_cube :
    ∃ ts : Finset M.Tile, TilesCover ts ∧ ∀ t ∈ ts, ∃ x, ∃ r > 0, t.K = Metric.closedBall x r := by
  refine h.cover_of_shape (P := fun K => ∃ x, ∃ r > 0, K = Metric.closedBall x r) ?_
  intro x U hU
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  exact ⟨_, Metric.closedBall_mem_nhds x hr, isCompact_closedBall _ _, hs, x, r, hr, rfl⟩

lemma tiles_cover : TilesCover M.tiles :=
  Classical.epsilon_spec (let ⟨_, hs, _⟩ := h.cover_cube; ⟨_, hs⟩)

end Closed

variable (V) in
lemma Closed.good_triv (h : M.Closed) : (M.trivBundle V).Good :=
  ⟨h, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => contDiffAt_const (c := ContinuousLinearMap.id ℝ V)⟩

namespace Bundle

lemma Good.prod (hB : B.Good) (hT : T.Good) : (B.prod T).Good where
  closed := hB.closed
  left _ hc _ hp v := Prod.ext (hB.left hc hp v.1) (hT.left hc hp v.2)
  right _ hc _ hp v := Prod.ext (hB.right hc hp v.1) (hT.right hc hp v.2)
  smooth := by
    intro a ha b hb p hpa hpb
    have h := (hB.smooth ha hb hpa hpb).prodMk (hT.smooth ha hb hpa hpb)
    exact (ContinuousLinearMap.prodMapL ℝ V V W W).contDiff.contDiffAt.comp _ h

/-! ### Coordinates and changes of chart -/

section Coord

variable (B c)

def coordLinear : (M → V) →ₗ[ℝ] (X d → V) where
  toFun := B.coord c
  map_add' _ _ := funext fun x => (B.jac c (c.pt x)).map_add _ _
  map_smul' _ _ := funext fun x => (B.jac c (c.pt x)).map_smul _ _

lemma coord_zero : B.coord c 0 = 0 := map_zero (B.coordLinear c)

lemma coord_add (f g : M → V) : B.coord c (f+g) = B.coord c f + B.coord c g :=
  map_add (B.coordLinear c) _ _

lemma coord_neg (f : M → V) : B.coord c (-f) = -B.coord c f :=
  map_neg (B.coordLinear c) _

lemma coord_sub (f g : M → V) : B.coord c (f-g) = B.coord c f - B.coord c g :=
  map_sub (B.coordLinear c) _ _

lemma coord_smul (r : ℝ) (f : M → V) : B.coord c (r • f) = r • B.coord c f :=
  map_smul (B.coordLinear c) _ _

lemma coord_sum {ι : Type*} (s : Finset ι) (F : ι → M → V) :
    B.coord c (∑ i ∈ s, F i) = ∑ i ∈ s, B.coord c (F i) :=
  map_sum (B.coordLinear c) _ _

lemma coord_mul (χ : M → ℝ) (f : M → V) :
    B.coord c (fun p => χ p • f p) = fun x => χ (c.pt x) • B.coord c f x :=
  funext fun x => (B.jac c (c.pt x)).map_smul _ _

lemma prod_coord (T : Bundle M W) (h : M → V × W) :
    (B.prod T).coord c h =
      fun x => (B.coord c (fun p => (h p).1) x, T.coord c (fun p => (h p).2) x) := rfl

variable {B c}

lemma Good.at_coord (hB : B.Good) (hc : c ∈ M.charts) (hp : p ∈ c.dom) (f : M → V) :
    B.coord c f (c.coord p) = B.jac c p (f p) := by
  rw [coord, (hB.closed.good.valid hc).left hp]

lemma Good.ijac_coord (hB : B.Good) (hc : c ∈ M.charts) (hp : p ∈ c.dom) (f : M → V) :
    B.ijac c p (B.coord c f (c.coord p)) = f p := by
  rw [hB.at_coord hc hp, hB.left hc hp]

variable (B) in
/-- Transition to `a`-components from `b`-components, as a function in chart `a`. -/
def fromChart (a b : Chart d M) (x : X d) : V →L[ℝ] V :=
  (B.jac a (a.pt x)).comp (B.ijac b (a.pt x))

lemma Good.from_smooth (hB : B.Good) (ha : a ∈ M.charts) (hb : b ∈ M.charts)
    (hx : x ∈ a.box) (hx' : a.pt x ∈ b.dom) :
    CAt ⊤ (B.fromChart a b) x := by
  have hs := hB.smooth hb ha hx' ((hB.closed.good.valid ha).inv_maps hx)
  refine (hs.comp x (hB.closed.compat_at ha hb hx hx')).congr_of_eventuallyEq ?_
  filter_upwards [(hB.closed.nhds_pt ha hx).preimage_mem_nhds
    ((hB.closed.dom_open hb).mem_nhds hx')] with y hy
  rw [Function.comp_apply, Function.comp_apply, trans, (hB.closed.good.valid hb).left hy]
  rfl

lemma Good.from_coord (hB : B.Good) (hb : b ∈ M.charts) (hx' : a.pt x ∈ b.dom)
    (f : M → V) :
    B.fromChart a b x (B.coord b f (b.coord (a.pt x))) = B.coord a f x := by
  rw [fromChart, ContinuousLinearMap.comp_apply, hB.ijac_coord hb hx']
  rfl

end Coord

/-! ### Pasting from a single chart -/

section Paste

variable (B)

lemma paste_of_mem (hp : p ∈ c.dom) (u : X d → V) :
    B.paste c u p = B.ijac c p (u (c.coord p)) := ite_eq_left hp

lemma paste_of_notMem (hp : p ∉ c.dom) (u : X d → V) : B.paste c u p = 0 := ite_eq_right hp

variable (c)

def pasteLinear : (X d → V) →ₗ[ℝ] (M → V) where
  toFun := B.paste c
  map_add' u v := by
    funext p
    by_cases hp : p ∈ c.dom <;> simp [paste, hp]
  map_smul' r u := by
    funext p
    by_cases hp : p ∈ c.dom <;> simp [paste, hp]

lemma paste_zero : B.paste c 0 = 0 := map_zero (B.pasteLinear c)

lemma paste_add (f g : X d → V) : B.paste c (f+g) = B.paste c f + B.paste c g :=
  map_add (B.pasteLinear c) _ _

lemma paste_neg (f : X d → V) : B.paste c (-f) = -B.paste c f :=
  map_neg (B.pasteLinear c) _

lemma paste_sub (f g : X d → V) : B.paste c (f-g) = B.paste c f - B.paste c g :=
  map_sub (B.pasteLinear c) _ _

lemma paste_smul (r : ℝ) (f : X d → V) : B.paste c (r • f) = r • B.paste c f :=
  map_smul (B.pasteLinear c) _ _

lemma paste_sum {ι : Type*} (s : Finset ι) (F : ι → X d → V) :
    B.paste c (∑ i ∈ s, F i) = ∑ i ∈ s, B.paste c (F i) :=
  map_sum (B.pasteLinear c) _ _

variable {B c}

lemma Good.coord_paste (hB : B.Good) (hc : c ∈ M.charts) (u : X d → V) :
    EqOn (B.coord c (B.paste c u)) u c.box := by
  intro x hx
  have v := hB.closed.good.valid hc
  rw [coord, B.paste_of_mem (v.inv_maps hx), v.right hx, hB.right hc (v.inv_maps hx)]

lemma Good.paste_coord (hB : B.Good) (hc : c ∈ M.charts) (f : M → V) :
    EqOn (B.paste c (B.coord c f)) f c.dom := by
  intro p hp
  rw [B.paste_of_mem hp, hB.ijac_coord hc hp]

lemma Good.tsupport_paste (hB : B.Good) (hc : c ∈ M.charts) (hK : IsCompact K)
    (hs : K ⊆ c.box) (hu : Function.support u ⊆ K) :
    tsupport (B.paste c u) ⊆ c.pt '' K := by
  have v := hB.closed.good.valid hc
  refine closure_minimal ?_ (hK.image_of_continuousOn (v.inv_cont.mono hs)).isClosed
  intro p hp
  have hm : p ∈ c.dom := by_contra fun h => hp (B.paste_of_notMem h _)
  refine ⟨_, hu ?_, v.left hm⟩
  intro he
  exact hp (by rw [B.paste_of_mem hm, he, map_zero])

end Paste

/-! ### Classical regularity -/

lemma IsC.of_le (hf : B.IsC k f) {l} (h : l ≤ k) : B.IsC l f :=
  fun a ha x hx => (hf a ha x hx).of_le (WithTop.coe_le_coe.mpr h)

variable (B) in
lemma isC_zero (k : ℕ∞) : B.IsC k 0 := by
  intro a ha x hx
  rw [coord_zero]
  exact contDiffAt_const

lemma IsC.add (hf : B.IsC k f) (hg : B.IsC k g) : B.IsC k (f+g) := by
  intro a ha x hx
  rw [coord_add]
  exact (hf a ha x hx).add (hg a ha x hx)

lemma IsC.neg (hf : B.IsC k f) : B.IsC k (-f) := by
  intro a ha x hx
  rw [coord_neg]
  exact (hf a ha x hx).neg

lemma IsC.sub (hf : B.IsC k f) (hg : B.IsC k g) : B.IsC k (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma IsC.smul (hf : B.IsC k f) (r : ℝ) : B.IsC k (r • f) := by
  intro a ha x hx
  rw [coord_smul]
  exact contDiffAt_const.smul (hf a ha x hx)

lemma isC_sum {ι : Type*} {s : Finset ι} {F : ι → M → V} (h : ∀ i ∈ s, B.IsC k (F i)) :
    B.IsC k (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => IsC.add) (B.isC_zero _) h

lemma IsC.prod (hf : B.IsC k f) {g} (hg : T.IsC k g) :
    (B.prod T).IsC k (fun p => (f p, g p)) :=
  fun a ha x hx => (hf a ha x hx).prodMk (hg a ha x hx)

lemma IsC.fst {F} (hf : (B.prod T).IsC k F) : B.IsC k (fun p => (F p).1) :=
  fun a ha x hx => (hf a ha x hx).fst

lemma IsC.snd {F} (hf : (B.prod T).IsC k F) : T.IsC k (fun p => (F p).2) :=
  fun a ha x hx => (hf a ha x hx).snd

lemma prod_isC {F} : (B.prod T).IsC k F ↔
    B.IsC k (fun p => (F p).1) ∧ T.IsC k (fun p => (F p).2) :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prod h.2⟩

lemma Good.change_cAt (hB : B.Good) (ha : a ∈ M.charts) (hb : b ∈ M.charts)
    (hx : x ∈ a.box) (hx' : a.pt x ∈ b.dom)
    (hf : CAt k (B.coord b f) (b.coord (a.pt x))) : CAt k (B.coord a f) x := by
  have le := WithTop.coe_le_coe.mpr (show k ≤ ⊤ from le_top)
  have reg := ((hB.from_smooth ha hb hx hx').of_le le).clm_apply
    (hf.comp x ((hB.closed.compat_at ha hb hx hx').of_le le))
  refine reg.congr_of_eventuallyEq ?_
  filter_upwards [(hB.closed.nhds_pt ha hx).preimage_mem_nhds
    ((hB.closed.dom_open hb).mem_nhds hx')] with y hy
  exact (hB.from_coord hb hy f).symm

lemma Good.isC_of_local (hB : B.Good)
    (hf : ∀ p, ∃ c ∈ M.charts, p ∈ c.dom ∧ CAt k (B.coord c f) (c.coord p)) :
    B.IsC k f := by
  intro a ha x hx
  obtain ⟨b, hb, hx', h⟩ := hf (a.pt x)
  exact hB.change_cAt ha hb hx hx' h

lemma Good.isC_of_tsupport (hB : B.Good) (hc : c ∈ M.charts)
    (hs : tsupport f ⊆ c.dom) (hf : COn k (B.coord c f) c.box) :
    B.IsC k f := by
  intro a ha x hx
  by_cases h : a.pt x ∈ tsupport f
  · exact hB.change_cAt ha hc hx (hs h) (hf _ ((hB.closed.good.valid hc).maps (hs h)))
  · refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto
      (hB.closed.nhds_pt ha hx)] with y hy
    change f (a.pt y) = 0 at hy
    rw [coord, hy, map_zero]

lemma Good.cOn_coord_paste (hB : B.Good) (hc : c ∈ M.charts) (hu : COn k u c.box) :
    COn k (B.coord c (B.paste c u)) c.box := fun x hx =>
  (hu x hx).congr_of_eventuallyEq
    (eventually_of_mem ((hB.closed.isOpen _ hc).mem_nhds hx) (fun _ h => hB.coord_paste hc u h))

lemma Good.isC_paste (hB : B.Good) (hc : c ∈ M.charts)
    (hK : IsCompact K) (hs : K ⊆ c.box) (hu : Function.support u ⊆ K)
    (hreg : COn k u c.box) : B.IsC k (B.paste c u) := by
  exact hB.isC_of_tsupport hc ((hB.tsupport_paste hc hK hs hu).trans
    (image_subset_iff.mpr (hs.trans (hB.closed.good.valid hc).inv_maps)))
    (hB.cOn_coord_paste hc hreg)

/-! ### Sobolev algebra -/

variable (B) in
lemma hNorm_nonneg (n : ℕ) (f : M → V) : 0 ≤ B.hNorm n f :=
  Finset.sum_nonneg fun _ _ => StableAttractors.hNorm_nonneg _ _ _

variable (B) in
lemma hNorm_of_le (f : M → V) (h : m ≤ n) : B.hNorm m f ≤ B.hNorm n f :=
  Finset.sum_le_sum fun _ _ => StableAttractors.hNorm_of_le _ _ h

lemma IsH.of_le (hf : B.IsH n f) {l} (h : l ≤ n) : B.IsH l f :=
  fun a ha x hx => (hf a ha x hx).of_le h

variable [CompleteSpace V] [CompleteSpace W]

variable (B) in
lemma isH_zero (n : ℕ) : B.IsH n 0 := by
  intro a ha x hx
  rw [coord_zero]
  exact hAt_zero

lemma IsH.add (hf : B.IsH n f) (hg : B.IsH n g) : B.IsH n (f+g) := by
  intro a ha x hx
  rw [coord_add]
  exact (hf a ha x hx).add (hg a ha x hx)

lemma IsH.neg (hf : B.IsH n f) : B.IsH n (-f) := by
  intro a ha x hx
  rw [coord_neg]
  exact (hf a ha x hx).neg

lemma IsH.sub (hf : B.IsH n f) (hg : B.IsH n g) : B.IsH n (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma IsH.smul (hf : B.IsH n f) (r : ℝ) : B.IsH n (r • f) := by
  intro a ha x hx
  rw [coord_smul]
  exact (hf a ha x hx).smul r

lemma isH_sum {ι : Type} {s : Finset ι} {F : ι → M → V} (h : ∀ i ∈ s, B.IsH n (F i)) :
    B.IsH n (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => IsH.add) (B.isH_zero _) h

lemma IsH.prod (hf : B.IsH n f) {g} (hg : T.IsH n g) :
    (B.prod T).IsH n (fun p => (f p, g p)) :=
  fun a ha x hx => (hf a ha x hx).prod (hg a ha x hx)

lemma IsH.fst {F} (hf : (B.prod T).IsH n F) : B.IsH n (fun p => (F p).1) :=
  fun a ha x hx => (hf a ha x hx).clm (ContinuousLinearMap.fst ℝ V W)

lemma IsH.snd {F} (hf : (B.prod T).IsH n F) : T.IsH n (fun p => (F p).2) :=
  fun a ha x hx => (hf a ha x hx).clm (ContinuousLinearMap.snd ℝ V W)

lemma prod_isH {F} : (B.prod T).IsH n F ↔
    B.IsH n (fun p => (F p).1) ∧ T.IsH n (fun p => (F p).2) :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prod h.2⟩

lemma IsC.isH (hf : B.IsC n f) : B.IsH n f :=
  fun a ha x hx => (hf a ha x hx).hAt

lemma IsC.isH_all (hf : B.IsC ⊤ f) (n : ℕ) : B.IsH n f :=
  (hf.of_le le_top).isH

lemma IsH.hOn (hf : B.IsH n f) (hc : c ∈ M.charts) (hK : IsCompact K)
    (hs : K ⊆ c.box) : HOn n (B.coord c f) K := /-impl-/
  hOn_of_hAt hK fun x hx => hf c hc x (hs hx)

lemma IsH.tile (hf : B.IsH n f) (t : M.Tile) : HOn n (B.coord t.c f) t.K :=
  hf.hOn t.chart t.compact t.sub

lemma IsH.norm_add_le (hf : B.IsH n f) (hg : B.IsH n g) :
    B.hNorm n (f+g) ≤ B.hNorm n f + B.hNorm n g := by
  simp only [hNorm, coord_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => (hf.tile t).mem.norm_add_le (hg.tile t).mem

lemma IsH.norm_smul (hf : B.IsH n f) (r : ℝ) :
    B.hNorm n (r • f) = |r| * B.hNorm n f := by
  simp only [hNorm, coord_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => (hf.tile t).mem.norm_smul r

lemma IsH.norm_neg (hf : B.IsH n f) : B.hNorm n (-f) = B.hNorm n f := by
  simpa using hf.norm_smul (-1)

lemma IsH.norm_sub_le (hf : B.IsH n f) (hg : B.IsH n g) :
    B.hNorm n (f-g) ≤ B.hNorm n f + B.hNorm n g := by
  simpa only [sub_eq_add_neg, hg.norm_neg] using hf.norm_add_le hg.neg

variable (B) in
lemma hNorm_zero (n : ℕ) : B.hNorm n 0 = 0 := by
  simpa using (B.isH_zero n).norm_smul 0

lemma hNorm_sum_le {ι : Type} {s : Finset ι} {F : ι → M → V}
    (h : ∀ i ∈ s, B.IsH n (F i)) :
    B.hNorm n (∑ i ∈ s, F i) ≤ ∑ i ∈ s, B.hNorm n (F i) := by
  simp only [hNorm, coord_sum]
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_le_sum fun t _ => StableAttractors.hNorm_sum_le fun i hi => ((h i hi).tile t).mem

lemma IsH.norm_clm (hf : B.IsH n f) {g : M → W} (L : V →L[ℝ] W)
    (hg : ∀ c, T.coord c g = L ∘ B.coord c f)
    (hL : ∀ v, ‖L v‖ ≤ ‖v‖) : T.hNorm n g ≤ B.hNorm n f := by
  have h : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun v => by rw [one_mul]; exact hL v
  refine Finset.sum_le_sum fun t _ => ?_
  rw [hg]
  exact ((hf.tile t).mem.norm_clm L).trans (mul_le_of_le_one_left (StableAttractors.hNorm_nonneg _ _ _) h)

lemma IsH.norm_fst {F} (hf : (B.prod T).IsH n F) :
    B.hNorm n (fun p => (F p).1) ≤ (B.prod T).hNorm n F :=
  hf.norm_clm (.fst ℝ V W) (fun _ => rfl) fun _ => le_max_left _ _

lemma IsH.norm_snd {F} (hf : (B.prod T).IsH n F) :
    T.hNorm n (fun p => (F p).2) ≤ (B.prod T).hNorm n F :=
  hf.norm_clm (.snd ℝ V W) (fun _ => rfl) fun _ => le_max_right _ _

lemma IsH.norm_prod (hf : B.IsH n f) {g} (hg : T.IsH n g) :
    (B.prod T).hNorm n (fun p => (f p, g p)) ≤ B.hNorm n f + T.hNorm n g := by
  rw [show (fun p => (f p, g p)) = (fun p => (f p, 0)) + (fun p => (0, g p))
    from funext fun _ => Prod.ext (add_zero _).symm (zero_add _).symm]
  refine ((hf.prod (T.isH_zero n)).norm_add_le ((B.isH_zero n).prod hg)).trans ?_
  apply add_le_add
  · exact hf.norm_clm (.inl ℝ V W) (fun c => funext fun x =>
      Prod.ext rfl ((T.jac c (c.pt x)).map_zero)) (by simp)
  · exact hg.norm_clm (.inr ℝ V W) (fun c => funext fun x =>
      Prod.ext ((B.jac c (c.pt x)).map_zero) rfl) (by simp)

lemma Good.norm_eq_zero (hB : B.Good) (hf : B.IsH n f) : B.hNorm n f = 0 ↔ f = 0 := by
  refine ⟨fun he => ?_, fun e => e.symm ▸ B.hNorm_zero n⟩
  funext p
  obtain ⟨t, ht, hp⟩ := hB.closed.tiles_cover p
  have hle : StableAttractors.hNorm n (B.coord t.c f) t.K ≤ B.hNorm n f :=
    Finset.single_le_sum (f := fun t : M.Tile => StableAttractors.hNorm n (B.coord t.c f) t.K)
      (fun t _ => StableAttractors.hNorm_nonneg _ _ _) ht
  have hz : StableAttractors.hNorm n (B.coord t.c f) (interior t.K) = 0 :=
    le_antisymm (((hf.tile t).mem.norm_mono interior_subset).trans (hle.trans_eq he))
      (StableAttractors.hNorm_nonneg _ _ _)
  have eq : B.coord t.c f (t.c.coord p) = 0 :=
    (((hf.tile t).mono interior_subset).norm_eq_zero
      (by rw [interior_interior]; exact subset_closure)).mp hz hp.2
  rw [← hB.ijac_coord t.chart hp.1 f, eq, map_zero]
  rfl

variable (B) in
/-- Raw space of sections. See `RawSpace.El` for the bundled normed space. -/
def raw (n : ℕ) : RawSpace (M → V) where
  Has := B.IsH n
  size := B.hNorm n
  zero := B.isH_zero n
  add := IsH.add
  smul c _ h := h.smul c
  nonneg _ := B.hNorm_nonneg _ _
  add_le := IsH.norm_add_le
  size_smul c _ h := h.norm_smul c

lemma Good.sep (hB : B.Good) (n : ℕ) : (B.raw n).Sep :=
  ⟨fun hf => (hB.norm_eq_zero hf).mp⟩

instance [Fact B.Good] : (B.raw n).Sep := Good.sep Fact.out _

variable (B) in
def incl (le : m ≤ n) : (B.raw n).El →L[ℝ] (B.raw m).El :=
  LinearMap.mkContinuous {
    toFun := fun f => ⟨f.val, IsH.of_le f.has le⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  } 1 fun f => by
    rw [one_mul]
    exact B.hNorm_of_le f.val le

lemma incl_val (le : m ≤ n) (f : (B.raw n).El) : (B.incl le f).val = f.val := rfl

end Bundle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas
