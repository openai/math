import OAI.Geometry.Skein.FramedCurve.AxialRibbons

/-!
Moving the levels of an ordered slope list inside an open band gives smoothly isotopic framed links.
-/

/-! ## Layered links are movable -/

namespace OAI.Geometry.Skein.TorusSlopes

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve

open ExoticSphere.Charge.Collar

abbrev overBand (I : Set Band) (a : Ribbon thickenedTorus.toOpenManifold) := a.s ⊆ Prod.snd ⁻¹' I

abbrev annulus := smoothCircle.prod openBand

abbrev cylinder := smoothCircle.prod annulus

def reassociate (z : cylinder.X) : thickenedTorus.X := ((z.1, z.2.1), z.2.2)

lemma d_reassociate (z) (v) :
    derivAt cylinder thickenedTorus.toOpenManifold reassociate z v =
      ((v.1, v.2.1), v.2.2) := by
  change derivAt cylinder ((smoothCircle.prod smoothCircle).prod openBand)
    (fun x => ((Prod.fst x, (Prod.fst ∘ Prod.snd) x), (Prod.snd ∘ Prod.snd) x)) z v = _
  have hy := smoothAt_snd (A := smoothCircle) (B := smoothCircle.prod openBand) (z := z)
  erw [(smoothAt_fst.pair (smoothAt_fst.comp hy)).d_pair (smoothAt_snd.comp hy),
    smoothAt_fst.d_pair (smoothAt_fst.comp hy), smoothAt_fst.d_comp hy,
    smoothAt_snd.d_comp hy, d_fst, d_fst, d_snd, d_snd]
  rfl

lemma inj_reassociate : Injective reassociate := by
  exact LeftInverse.injective (g := fun x => (x.1.1, x.1.2, x.2)) (fun _ => rfl)

lemma immersion_reassociate (z) :
    ImmersionAt cylinder thickenedTorus.toOpenManifold reassociate z := by
  refine ⟨(smoothAt_fst.pair smoothAt_snd.fst).pair smoothAt_snd.snd, ?_⟩
  intro v w e
  rw [d_reassociate, d_reassociate] at e
  exact congrArg (fun x => (x.1.1, x.1.2, x.2)) e

private local instance : T2Space annulus.X := inferInstanceAs (T2Space (Circle × Band))

lemma preconnected_band {I : Set Band} (hi : I.OrdConnected) : IsPreconnected I := by
  have ind : IsInducing (Subtype.val : Band → ℝ) := ⟨rfl⟩
  apply ind.isPreconnected_image.mp
  apply OrdConnected.isPreconnected
  constructor
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z ⟨hz, hz'⟩
  exact ⟨⟨z, x.2.1.trans_le hz, hz'.trans_lt y.2.2⟩, hi.out hx hy ⟨hz, hz'⟩, rfl⟩

namespace FramedSlope

def axial (a : FramedSlope) : Ribbon cylinder :=
  Ribbon.axial annulus (a.base.2, a.height) (0, a.normalSpeed)
    (fun e => a.nonzero (congrArg Prod.snd e))

lemma set_firstSlope {a : FramedSlope} (ha : a.slope = firstSlope) :
    reassociate '' a.axial.s = a.link.s := by
  rw [axial, Ribbon.axial_s, link_s]
  apply subset_antisymm
  · rintro _ ⟨⟨x, q⟩, h, rfl⟩
    change q = _ at h; subst q
    exact ⟨a.base.1⁻¹ * x, by
      exact Prod.ext (Prod.ext (by simp [point,ha,slopeMap_firstSlope,reassociate]) (by simp [point,ha,slopeMap_firstSlope,reassociate])) rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨(a.base.1 * z, a.base.2, a.height), rfl, by
      exact Prod.ext (Prod.ext (by simp [point,ha,slopeMap_firstSlope,reassociate]) (by simp [point,ha,slopeMap_firstSlope,reassociate])) rfl⟩

lemma link_firstSlope {a : FramedSlope} (ha : a.slope = firstSlope) {i j} :
    a.axial.map reassociate i j = a.link := by
  apply Ribbon.ext (set_firstSlope ha)
  rintro _ ⟨x, hx, rfl⟩
  have h : reassociate x ∈ a.link.s := set_firstSlope ha ▸ mem_image_of_mem _ hx
  rw [Ribbon.map_v hx, d_reassociate, link_v _ h]
  have vx : a.axial.v x = (0, 0, a.normalSpeed) := Ribbon.axial_v hx
  rw [vx]; rfl

private lemma slide_firstSlope {a b : FramedSlope} (ha : a.slope = firstSlope)
    (hb : b.slope = firstSlope)
    {I : Set Band} (ho : IsOpen I) (hi : I.OrdConnected)
    (ia : a.height ∈ I) (ib : b.height ∈ I) :
    Ribbon.IsotopicIn (overBand I) a.link b.link := by
  let U : Set annulus.X := univ ×ˢ I
  have h : Ribbon.IsotopicIn (fun c => c.s ⊆ Prod.snd ⁻¹' U) a.axial b.axial :=
    Ribbon.axial_isotopicIn (Y := annulus) (by decide)
      (isOpen_univ.prod ho)
      ((isPreconnected_univ (α := Circle)).prod (preconnected_band hi))
      ⟨trivial, ia⟩ ⟨trivial, ib⟩
  have k := h.image (fun _ _ _ _ => immersion_reassociate _) (fun _ _ => inj_reassociate.injOn)
    (K := overBand I) (by rintro _ g _ ⟨x, hx, rfl⟩; exact (g hx).2)
  rwa [link_firstSlope ha, link_firstSlope hb] at k

lemma fields {a b : FramedSlope} (p : a.slope = b.slope) (d : a.normalSpeed = b.normalSpeed)
    (bh : (a.base, a.height) = (b.base, b.height)) : a = b := by
  cases a; cases b; obtain ⟨_, _⟩ := Prod.mk.inj bh; congr

lemma twisted_inv (t : TorusMatrix) (a : FramedSlope) :
    (a.twisted t⁻¹).twisted t = a := by
  refine fields (move_inv' t a.slope) ?_ (turn_inv' t (a.base, a.height))
  change (t.det : ℝ) * ((t⁻¹.det : ℝ) * a.normalSpeed) = _
  rw [det_inv, ← mul_assoc, ← Int.cast_mul, det_det, Int.cast_one, one_mul]

lemma slide {a b : FramedSlope} (e : a.slope = b.slope)
    {I : Set Band} (ho : IsOpen I) (hi : I.OrdConnected)
    (ia : a.height ∈ I) (ib : b.height ∈ I) :
    Ribbon.IsotopicIn (overBand I) a.link b.link := by
  obtain ⟨t, d, r⟩ := a.primitive.turn
  have ht := signedHeight_id ((det_inv t).trans d)
  have g :
      ∀ c : FramedSlope, transform t firstSlope = c.slope → (c.twisted t⁻¹).slope = firstSlope :=
    fun c q => show transform _ c.slope = _ by rw [← q, move_inv]
  have k :=
    slide_firstSlope (g a r) (g b (r.trans e)) ho hi (by simpa [twisted, ht])
      (by simpa [twisted, ht])
  have l := k.image (f := (turn t).f) (K := overBand I)
    (fun _ _ _ _ => LocalDiffeoAt.immersionAt ((turn t).preservesOrientation.pointwise _).regular)
    (fun _ _ => (turn t).inj.injOn) (by
      rintro _ hc _ ⟨x, hx, rfl⟩
      change signedHeight t _ ∈ I
      rw [signedHeight_id d]
      exact hc hx)
  rwa [turn_link, turn_link, twisted_inv, twisted_inv] at l

lemma slide_all {a b : FramedSlope} (e : a.slope = b.slope) :
    Ribbon.Isotopic a.link b.link :=
  (slide e isOpen_univ ordConnected_univ trivial trivial).isotopic

end FramedSlope

namespace OrderedSlopes

def Fits (s : OrderedSlopes) (I : Set Band) := ∀ a ∈ s.framedSlopes, a.height ∈ I

variable {s t : OrderedSlopes} {I J : Set Band}

lemma Fits.mono (h : s.Fits I) (l : I ⊆ J) : s.Fits J :=
  fun _ m => l (h _ m)

lemma fits_one {a : FramedSlope} : (one a).Fits I ↔ a.height ∈ I := by simp [Fits, one]

lemma fits_nil : nil.Fits I := by simp [Fits, nil]

lemma fits_join {h} : (s.join t h).Fits I ↔ s.Fits I ∧ t.Fits I := by
  simp [Fits, join, or_imp, forall_and]

lemma fits_iff : s.Fits I ↔ overBand I s.link := by
  constructor
  · intro h x hx
    obtain ⟨a, m, k⟩ := s.mem_link.mp hx
    exact show x.2 ∈ I from a.snd k ▸ h a m
  · intro h a m; exact h (s.mem_link.mpr ⟨a, m, a.point_mem 1⟩)

def below (t : OrderedSlopes) : Set Band := {z | ∀ a ∈ t.framedSlopes, z < a.height}

lemma before_iff : s.Before t ↔ s.Fits t.below := Iff.rfl

lemma below_open (t : OrderedSlopes) : IsOpen t.below := by
  classical
  have e : t.below = ⋂ a ∈ t.framedSlopes.toFinset, Iio a.height := by
    ext; simp [below]
  rw [e]
  exact isOpen_biInter_finset fun _ _ => isOpen_Iio

lemma below_ord (t : OrderedSlopes) : t.below.OrdConnected :=
  ⟨fun _ _ _ h _ hz _ m => hz.2.trans_lt (h _ m)⟩

lemma below_disjoint {x} (h : overBand t.below x) : Disjoint x.s t.link.s :=
  Set.disjoint_left.mpr fun _ hx hy => by
    obtain ⟨a, m, k⟩ := t.mem_link.mp hy
    exact (h hx a m).ne (a.snd k)

private lemma slide_head {a b : FramedSlope} (e : a.slope = b.slope)
    (ho : IsOpen I) (hi : I.OrdConnected)
    (ia : a.height ∈ I) (ib : b.height ∈ I) (it : t.Fits I)
    {l : (one a).Before t} {r : (one b).Before t} :
    Ribbon.IsotopicIn (overBand I) ((one a).join t l).link ((one b).join t r).link := by
  rw [link_join, link_join]
  have h : Ribbon.IsotopicIn (overBand (I ∩ t.below)) (one a).link (one b).link := by
    rw [link_one, link_one]
    exact FramedSlope.slide e (ho.inter t.below_open) (hi.inter t.below_ord)
      ⟨ia, fits_one.mp (before_iff.mp l)⟩ ⟨ib, fits_one.mp (before_iff.mp r)⟩
  exact h.tailUnion _ (fun _ g => below_disjoint (fun _ m => (g m).2))
    (fun _ g => union_subset (fun _ m => (g m).1) (fits_iff.mp it))

private def IsotopicInInterval (s t : OrderedSlopes) := ∀ I : Set Band, IsOpen I → I.OrdConnected →
  s.Fits I → t.Fits I → Ribbon.IsotopicIn (overBand I) s.link t.link

private lemma IsotopicInInterval.symm (h : IsotopicInInterval s t) : IsotopicInInterval t s :=
  fun _ ho hi ht hs => (h _ ho hi hs ht).symm

private lemma IsotopicInInterval.step {a b : FramedSlope} (h : IsotopicInInterval s t)
    (e : a.slope = b.slope) (le : a.height ≤ b.height)
    {l : (one a).Before s} {r : (one b).Before t} :
    IsotopicInInterval ((one a).join s l) ((one b).join t r) := by
  intro I ho hi js jt
  obtain ⟨ia, iis⟩ := fits_join.mp js
  obtain ⟨ib, it⟩ := fits_join.mp jt
  have st := fits_one.mp (before_iff.mp l)
  have m : (one a).Before t := before_iff.mpr <| fits_one.mpr (fun _ j => le.trans_lt (fits_one.mp (before_iff.mp r) _ j))
  refine Ribbon.IsotopicIn.trans (b := ((one a).join t m).link) ?_
    (slide_head e ho hi (fits_one.mp ia) (fits_one.mp ib) it)

  have k := h (I := I ∩ Ioi a.height) (ho.inter isOpen_Ioi) (hi.inter ordConnected_Ioi)
    (fun _ j => ⟨iis _ j, st _ j⟩) (fun _ j => ⟨it _ j, fits_one.mp (before_iff.mp m) _ j⟩)
  rw [link_join, link_join]
  refine k.fan _ ?_ (fun _ g => union_subset (fits_iff.mp ia) (fun _ j => (g j).1))
  intro x hx
  rw [link_one]
  exact Set.disjoint_left.mpr fun _ ma mx => (hx mx).2.ne (a.snd ma).symm

lemma induction {P : OrderedSlopes → Prop} (base : P nil)
    (step : ∀ a t h, P t → P ((one a).join t h)) (s : OrderedSlopes) : P s := by
  rcases s with ⟨l, r⟩
  induction l with
  | nil => exact base
  | cons a l ih =>
      have k := List.pairwise_cons.mp r
      exact step a ⟨l, k.2⟩ (by simpa [Before, one] using k.1) (ih k.2)

/-- Isotopy between stacks in a band. -/
lemma slide (e : s.slopes = t.slopes)
    (ho : IsOpen I) (hi : I.OrdConnected) (hs : s.Fits I) (ht : t.Fits I) :
    Ribbon.IsotopicIn (overBand I) s.link t.link := by
  suffices r : IsotopicInInterval s t from r _ ho hi hs ht
  clear hs ht
  induction s using induction generalizing t with
  | base =>
      rcases cases t with rfl | ⟨b,v,r,rfl⟩
      · exact fun _ _ _ k _ => Ribbon.IsotopicIn.self (fits_iff.mp k)
      · cases e
  | step a u l ih =>
      rcases cases t with rfl | ⟨b,v,r,rfl⟩
      · cases e
      obtain ⟨p, q⟩ := List.cons.inj e
      have g : IsotopicInInterval u v := ih q
      rcases le_total a.height b.height with le|le
      · exact g.step p le
      · exact (g.symm.step p.symm le).symm

lemma fits_univ : s.Fits univ := fun _ _ => trivial

lemma slide_all (e : s.slopes = t.slopes) : Ribbon.Isotopic s.link t.link :=
  (slide e isOpen_univ ordConnected_univ fits_univ fits_univ).isotopic

def Valid (ps : List TorusLabel) : Prop := ∀ p ∈ ps, Primitive p

lemma valid (s : OrderedSlopes) : Valid s.slopes := by
  rintro p hp; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp; exact a.primitive

lemma band_above {z} (ho : IsOpen I) (hz : z ∈ I) : (I ∩ Ioi z).Nonempty := by
  have h := ho.mem_nhds hz

  have k : I ∩ Ioi z ∈ 𝓝[>] z := inter_mem (mem_nhdsWithin_of_mem_nhds h) self_mem_nhdsWithin
  exact Filter.nonempty_of_mem k

lemma Valid.fill {ps} (h : Valid ps) (ho : IsOpen I) (ne : I.Nonempty) :
    ∃ s : OrderedSlopes, s.slopes = ps ∧ s.Fits I := by
  induction ps generalizing I with
  | nil => exact ⟨nil,rfl,fits_nil⟩
  | cons p l ih =>
      obtain ⟨z, hz⟩ := ne
      obtain ⟨t, r, m⟩ := ih (fun _ j => h _ (List.mem_cons_of_mem _ j))
        (ho.inter isOpen_Ioi) (band_above ho hz)
      let a : FramedSlope := ⟨p, 1, z, 1, h _ (by simp), one_ne_zero⟩
      have d : (one a).Before t :=
        before_iff.mpr (fits_one.mpr (fun _ j => (m _ j).2))
      exact ⟨(one a).join t d, by rw [slopes_join,r]; rfl,
        fits_join.mpr ⟨fits_one.mpr hz, m.mono inter_subset_left⟩⟩

lemma Valid.orderedSlopes {ps} (h : Valid ps) : ∃ s : OrderedSlopes, s.slopes = ps :=
  let ⟨_, r, _⟩ := h.fill isOpen_univ ⟨0, trivial⟩; ⟨_, r⟩

end OrderedSlopes

end

end OAI.Geometry.Skein.TorusSlopes

namespace OAI.Geometry.Skein.TorusSlopes

noncomputable section

set_option backward.isDefEq.respectTransparency false

open ExoticSphere.Charge.Collar ExoticSphere.Decomposition FramedFamily FramedCurve
open Manifold.Gluing Manifold.Cutting Manifold.Surface Manifold.TorusGluing
open Set Function Filter _root_.Topology

structure TorusReparametrization where
  linearPart : TorusMatrix
  translation : Angles
  reparametrize : Band → Band
  strict : StrictMono reparametrize ∨ StrictAnti reparametrize
  reg : ∀ x, LocalDiffeoAt openBand openBand reparametrize x

namespace TorusReparametrization

variable (c : TorusReparametrization)

def affine (q : Angles) : Angles := c.translation * c.linearPart.act q

def fn : thickenedTorus.X → thickenedTorus.X := Prod.map c.affine c.reparametrize

lemma fn_pair (q : Angles) (h : Band) :
    c.fn (q, h) = (c.translation * c.linearPart.act q, c.reparametrize h) := rfl

lemma h_inj : Injective c.reparametrize := c.strict.elim StrictMono.injective StrictAnti.injective

lemma inj : Injective c.fn :=
  Injective.prodMap (fun _ _ e => c.linearPart.diffeomorph.injective
      (mul_left_cancel (a := c.translation) e)) c.h_inj

lemma affine_localDiffeoAt (q) : LocalDiffeoAt smoothTorus smoothTorus c.affine q :=
  LocalDiffeoAt.comp (((positive_rotate c.translation).pointwise _).regular)
    (c.linearPart.isLocalDiffeomorph q)

lemma localDiffeoAt (x) :
    LocalDiffeoAt thickenedTorus.toOpenManifold thickenedTorus.toOpenManifold c.fn x :=
  (c.affine_localDiffeoAt x.1).prod (c.reg x.2)

lemma d_fn (x) (dz) :
    derivAt thickenedTorus.toOpenManifold thickenedTorus.toOpenManifold c.fn x (verticalVector dz) =
      verticalVector (derivAt openBand openBand c.reparametrize x.2 dz) :=
  d_vertical (z := x) (c.affine_localDiffeoAt _).smoothAt (c.reg _).smoothAt _

lemma reg_of_immersion {h : Band → Band} {t : TorusMatrix} {z : Angles}
    (hf : ∀ x, ImmersionAt thickenedTorus.toOpenManifold thickenedTorus.toOpenManifold
      (Prod.map (fun q => z * t.act q) h) x)
    (b : Band) : LocalDiffeoAt openBand openBand h b := by
  let a : Angles := 1
  have s : SmoothAt smoothTorus smoothTorus (fun q => z * t.act q) a :=
    (LocalDiffeoAt.comp (((positive_rotate z).pointwise _).regular) (t.isLocalDiffeomorph a)).smoothAt
  have u : SmoothAt openBand openBand h b :=
    ((show SmoothAt (smoothTorus.prod openBand) (smoothTorus.prod openBand) _ (a, b)
      from (hf (a, b)).smoothAt).comp smoothAt_slice).snd
  refine ImmersionAt.localDiffeoAt ⟨u, fun r s' e => congrArg Prod.snd
    (show (0, r) = ((0, s') : ModelSpace thickenedTorus.toOpenManifold) from ?_)⟩ rfl
  exact (hf (a, b)).inj ((d_vertical (M := smoothTorus) (N := smoothTorus)
        (z := (a, b)) s u r).trans
    ((congrArg (0,·) e).trans (d_vertical (M := smoothTorus) (N := smoothTorus) (z := (a, b)) s u s').symm))

lemma not_up (a : StrictAnti c.reparametrize) : ¬ StrictMono c.reparametrize := fun h =>
  let b : Band := ⟨1/2, by constructor <;> norm_num⟩
  let e : 0 < b := by change (0:ℝ) < 1/2; positivity
  (a e).not_gt (h e)

def framedSlope (a : FramedSlope) : FramedSlope where
  slope := transform c.linearPart a.slope
  base := c.affine a.base
  height := c.reparametrize a.height
  normalSpeed := derivAt openBand openBand c.reparametrize a.height a.normalSpeed
  primitive := a.primitive.map _
  nonzero := fun e => a.nonzero ((c.reg _).bij.1 (e.trans (map_zero _).symm))

lemma point (a : FramedSlope) (z) : c.fn (a.point z) = (c.framedSlope a).point z := by
  simp only [FramedSlope.point, framedSlope, TorusReparametrization.affine, slopeMap_move,
      mul_assoc]
  rw [fn_pair, send_mul]

lemma framedSlope_link (a : FramedSlope) {i j} :
    a.link.map c.fn i j = (c.framedSlope a).link := by
  apply Ribbon.ext
  · rw [Ribbon.map_s, FramedSlope.link_s, FramedSlope.link_s, ← range_comp]
    exact congrArg range (funext (c.point a))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, rfl⟩ := a.link_s ▸ hx
  rw [Ribbon.map_v hx, a.link_v hx, c.point, FramedSlope.link_v _ (FramedSlope.point_mem ..)]
  exact c.d_fn (a.point z) _

open Classical in
def orderedSlopes (s : OrderedSlopes) : OrderedSlopes where
  framedSlopes := if StrictMono c.reparametrize then s.framedSlopes.map c.framedSlope else (s.framedSlopes.map c.framedSlope).reverse
  heights_increasing := by
    split
    · rename_i h
      exact List.pairwise_map.mpr (s.heights_increasing.imp (fun e => h e))
    · rename_i h
      exact List.pairwise_reverse.mpr (List.pairwise_map.mpr
        (s.heights_increasing.imp (fun e => (c.strict.resolve_left h) e)))

lemma up (h : StrictMono c.reparametrize) (s : OrderedSlopes) :
    (c.orderedSlopes s).framedSlopes = s.framedSlopes.map c.framedSlope := ite_eq_left h

lemma down (h : StrictAnti c.reparametrize) (s : OrderedSlopes) :
    (c.orderedSlopes s).framedSlopes = (s.framedSlopes.map c.framedSlope).reverse :=
      ite_eq_right (c.not_up h)

lemma slopes_up (h : StrictMono c.reparametrize) (s : OrderedSlopes) :
    (c.orderedSlopes s).slopes = s.slopes.map (transform c.linearPart) := by
  rw [OrderedSlopes.slopes, up c h, OrderedSlopes.slopes, List.map_map, List.map_map]
  rfl

lemma slopes_down (h : StrictAnti c.reparametrize) (s : OrderedSlopes) :
    (c.orderedSlopes s).slopes = (s.slopes.map (transform c.linearPart)).reverse := by
  rw [OrderedSlopes.slopes, down c h, OrderedSlopes.slopes, List.map_reverse, List.map_map,
      List.map_map]
  rfl

lemma mem_orderedSlopes {a : FramedSlope} {s : OrderedSlopes} :
    a ∈ (c.orderedSlopes s).framedSlopes ↔ ∃ p ∈ s.framedSlopes, c.framedSlope p = a := by
  rcases c.strict with h|h
  · rw [up c h, List.mem_map]
  · rw [down c h, List.mem_reverse, List.mem_map]

lemma orderedSlopes_link (s : OrderedSlopes) {i j} :
    s.link.map c.fn i j = (c.orderedSlopes s).link := by
  apply Ribbon.ext
  · rw [Ribbon.map_s]
    apply subset_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, ha, g⟩ := s.mem_link.mp hx
      obtain ⟨z, rfl⟩ := a.link_s ▸ g
      rw [c.point]
      exact (c.orderedSlopes s).mem_link.mpr ⟨_, c.mem_orderedSlopes.mpr ⟨a, ha, rfl⟩,
          FramedSlope.point_mem ..⟩
    · intro y hy
      obtain ⟨b, hb, g⟩ := (c.orderedSlopes s).mem_link.mp hy
      obtain ⟨a, ha, rfl⟩ := c.mem_orderedSlopes.mp hb
      obtain ⟨z, rfl⟩ := (c.framedSlope a).link_s ▸ g
      exact ⟨_, s.mem_link.mpr ⟨a, ha, FramedSlope.point_mem ..⟩, c.point a z⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, g⟩ := s.mem_link.mp hx
  obtain ⟨z, rfl⟩ := a.link_s ▸ g
  rw [Ribbon.map_v hx, s.link_v ha g, c.point, (c.orderedSlopes s).link_v
    (c.mem_orderedSlopes.mpr ⟨a, ha, rfl⟩) (FramedSlope.point_mem ..)]
  exact c.d_fn (a.point z) _

lemma orderedSlopes_place {f : Manifold.Collars.OrientedEmbedding thickenedTorus thickenedTorus}
    (e : f.f = c.fn) (s : OrderedSlopes) :
    s.link.place f = (c.orderedSlopes s).link := by
  cases f; cases e
  exact c.orderedSlopes_link _

lemma orderedSlopes_via_map {M : OpenManifold 3} [T2Space M.X]
    {f g : thickenedTorus.X → M.X} (e : f = g ∘ c.fn) (s : OrderedSlopes) {i j k l} :
    s.link.map f i j = (c.orderedSlopes s).link.map g k l := by
  subst f
  have a :=
    c.orderedSlopes_link s (i := fun x _ => (c.localDiffeoAt x).immersionAt) (j := c.inj.injOn)
  apply Ribbon.ext
  · rw [Ribbon.map_s, Ribbon.map_s, image_comp, ← a, Ribbon.map_s]
  rintro _ ⟨x, hx, rfl⟩
  have h : c.fn x ∈ (c.orderedSlopes s).link.s := by rw [← a]; exact ⟨_,hx,rfl⟩
  rw [Ribbon.map_v hx, comp_apply, Ribbon.map_v h,
    (k _ h).smoothAt.d_comp (c.localDiffeoAt x).smoothAt, ← a, Ribbon.map_v hx]
  rfl

lemma orderedSlopes_via {Y : Manifold.Collars.OrientedManifold 3}
    {f g : Manifold.Collars.OrientedEmbedding thickenedTorus Y} (e : f.f = g.f ∘ c.fn)
    (s : OrderedSlopes) :
    s.link.place f = (c.orderedSlopes s).link.place g :=
  c.orderedSlopes_via_map e _

def byTurn (t : TorusMatrix) : TorusReparametrization where
  linearPart := t
  translation := 1
  reparametrize := signedHeight t
  reg := signedHeight_localDiffeoAt t
  strict := by
    rcases det_or t with h|h
    · rw [signedHeight_id h]
      exact Or.inl strictMono_id
    refine Or.inr ?_
    intro x y e
    change (signedHeight t y).val < (signedHeight t x).val
    simpa only [signedHeight_val, h, Int.cast_neg, Int.cast_one, neg_one_mul, neg_lt_neg_iff]

lemma byTurn_fn (t : TorusMatrix) : (turn t).f = (byTurn t).fn := by
  funext ⟨z, h⟩
  rw [fn_pair, turn_apply]
  exact Prod.ext (one_mul (t.act z)).symm rfl

lemma byTurn_up {t : TorusMatrix} (h : t.det = 1) : StrictMono (byTurn t).reparametrize :=
  show StrictMono (signedHeight t) from (signedHeight_id h).symm ▸ strictMono_id

lemma turn_orderedSlopes (t : TorusMatrix) (s : OrderedSlopes) :
    s.link.place (turn t) = ((byTurn t).orderedSlopes s).link :=
  orderedSlopes_place _ (byTurn_fn _) s

lemma turn_slopes {t : TorusMatrix} (h : t.det = 1) (s : OrderedSlopes) :
    ((byTurn t).orderedSlopes s).slopes = s.slopes.map (transform t) :=
  (byTurn t).slopes_up (byTurn_up h) _

lemma reg_of_places {Y : Manifold.Collars.OrientedManifold 3}
    {f g : Manifold.Collars.OrientedEmbedding thickenedTorus Y} {t : TorusMatrix} {z} {h}
    (e : f.f = g.f ∘ Prod.map (fun q => z * t.act q) h) :
    ∀ b, LocalDiffeoAt openBand openBand h b := by
  apply reg_of_immersion (z := z) (t := t)
  intro x
  have p :
      Manifold.Orientation.PreservesOrientation thickenedTorus.orientation
        thickenedTorus.orientation (Prod.map (fun q => z * t.act q) h) :=
    g.preservesOrientation.of_comp_left g.inj (e ▸ f.preservesOrientation)
  exact (show LocalDiffeoAt thickenedTorus.toOpenManifold thickenedTorus.toOpenManifold _
      _ from p.regular x).immersionAt

lemma reg_height {Y : Manifold.Collars.OrientedManifold 3}
    {f g : Manifold.Collars.OrientedEmbedding thickenedTorus Y} {h}
    (e : f.f = g.f ∘ Prod.map id h) : ∀ b, LocalDiffeoAt openBand openBand h b := by
  apply reg_of_places (t := 1) (z := 1) (f := f) (g := g)
  rw [e]
  congr 2
  funext q
  exact ((one_mul _).trans (TorusMatrix.one_act q)).symm

def level (h : Band → Band) (up : StrictMono h) (reg : ∀ x, LocalDiffeoAt openBand openBand h x) :
    TorusReparametrization where
  linearPart := 1
  translation := 1
  reparametrize := h
  strict := Or.inl up
  reg := reg

lemma level_fn {h up r} : (level h up r).fn = Prod.map id h := by
  funext ⟨q, b⟩
  exact Prod.ext ((one_mul _).trans (TorusMatrix.one_act q)) rfl

lemma level_slopes {h up r} (s : OrderedSlopes) :
    ((level h up r).orderedSlopes s).slopes = s.slopes := by
  rw [slopes_up _ up]
  change s.slopes.map (transform 1) = _
  rw [show transform 1 = id by funext; exact move_one _, List.map_id]

end TorusReparametrization

end

end OAI.Geometry.Skein.TorusSlopes
