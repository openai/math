import OAI.Geometry.ExoticSphere.PageCuts.InducedCut

/-!
Matchings at the source and target cuts record the same excursions of each placed strand.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Decomposition Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

open Manifold.Collars.InteriorCuts Skein.TangleCategory

namespace PairedColorings
variable {X L : Type} [TopologicalSpace X]
  {S : Set X} {tip : L → X} {τ : L → L}

lemma image {Y : Type} [TopologicalSpace Y] (p : PairedColorings S tip τ)
    {f : X → Y} (hf : Topology.IsEmbedding f) :
    PairedColorings (f '' S) (f ∘ tip) τ := by
  have k (c : Y → Bool) : ContinuousOn c (f '' S) → ContinuousOn (c ∘ f) S :=
    fun h => h.comp hf.continuous.continuousOn (mapsTo_image ..)
  refine ⟨fun x => mem_image_of_mem _ (p.mem x), ?_, ?_⟩
  · rintro c d u v e _ ⟨x, hx, rfl⟩
    exact p.separates _ _ (k _ u) (k _ v) e hx
  intro a
  rw [← p.attainable]
  constructor
  · rintro ⟨c, u, e⟩; exact ⟨_, k _ u, e⟩
  · rintro ⟨c, u, rfl⟩
    let d := Function.extend f c (fun _ => false)
    have e : d ∘ f = c := funext (hf.injective.extend_apply c (fun _ => false))
    refine ⟨d, ?_, congrArg (· ∘ tip) e⟩
    rintro _ ⟨x, hx, rfl⟩

    rw [ContinuousWithinAt, ← hf.isInducing.map_nhdsWithin_eq, tendsto_map'_iff]
    change Tendsto (d ∘ f) _ (𝓝 ((d ∘ f) x))
    rw [e]
    exact u x hx

lemma by_pieces {I : Type} (s : I → Set X) (h : L → I)
    (sub : ∀ i, s i ⊆ S)
    (cover : ∀ x ∈ S, ∃ i, x ∈ s i)
    (piece : ∀ i, ∀ x ∈ s i, ∀ᶠ y in 𝓝[S] x, ∀ j, y ∈ s j → i = j)
    (conn : ∀ i, IsPreconnected (s i))
    (near : ∀ l, tip l ∈ s (h l))
    (pair : ∀ l r, h r = h l ↔ r = l ∨ r = τ l)
    (onto : Surjective h) :
    PairedColorings S tip τ where
  mem l := sub _ (near l)
  separates c d hc hd e x hx := by
    obtain ⟨i, xi⟩ := cover x hx
    obtain ⟨l, rfl⟩ := onto i
    rw [(conn _).constant (hc.mono (sub _)) xi (near l),
      (conn _).constant (hd.mono (sub _)) xi (near l)]
    exact congrFun e l
  attainable a := by
    classical
    constructor
    · rintro ⟨c, hc, rfl⟩ l
      have e : h (τ l) = h l := (pair l _).mpr (.inr rfl)
      exact (conn _).constant (hc.mono (sub _))
        (show tip (τ l) ∈ s (h l) from e ▸ near _) (near l)

    · intro e
      choose i hi using cover
      choose r hr using onto
      let c (x : X) := if hx : x ∈ S then a (r (i x hx)) else false
      refine ⟨c, fun x hx => ?_, funext fun l => ?_⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [piece _ x (hi x hx), self_mem_nhdsWithin] with y eq hy
        unfold c; rw [dite_eq_left hx, dite_eq_left hy, eq _ (hi y hy)]
      have m := sub _ (near l)
      change c (tip l) = _
      unfold c; rw [dite_eq_left m]
      have j := (piece _ _ (near l)).self_of_nhdsWithin m _ (hi _ m)
      rcases (pair l _).mp ((hr (i _ m)).trans j.symm) with eq|eq
      · rw [eq]
      · rw [eq, e]

end PairedColorings

lemma tow {k : ℕ} {M N U V : Manifold.Collars.OrientedManifold k}
    (i : Manifold.Collars.OrientedEmbedding U M) (j : Manifold.Collars.OrientedEmbedding V N)
    {w : Frame M.toOpenManifold} {v : Frame N.toOpenManifold}
      {f : Manifold.Collars.OrientedEmbedding M N} (g : Manifold.Collars.OrientedEmbedding U V)
    (e : j.f ∘ g.f = f.f ∘ i.f)
    (cart : ∀ x, f.f x ∈ range j.f → x ∈ range i.f)
    (c : PushesFrame f w v) :
    PushesFrame g (pullFrame _ i.f w) (pullFrame _ j.f v) where
  back' := by
    funext x
    rw [(placeHere g x).smoothAt.pullFrame_comp (placeHere j _).smoothAt, e,
      ← (placeHere i x).smoothAt.pullFrame_comp (placeHere f _).smoothAt, c.back']
  off x hx := by
    refine zero_of_off fun h => hx ?_
    rw [(placeHere j x).supp_iff, c.supp_eq] at h
    obtain ⟨y, -, q⟩ := h
    obtain ⟨z, rfl⟩ := cart y ⟨x, q.symm⟩
    exact ⟨z, j.inj ((congrFun e z).trans q)⟩

section
variable {F G : PortSurface} {M N : Manifold.Collars.OrientedManifold 3}

def CuttingBand.strand (A : CuttingBand F M) (d) (w : Link M) : Frame (A.U d).toOpenManifold :=
  pullFrame _ (A.side d).f w.w

def CuttingBand.tip (A : CuttingBand F M) (d : Bool) (p : F.Y.X) :=
  (A.collar d).innerCollar (p, ⟨1/2, by constructor <;> norm_num⟩)

variable {A : CuttingBand F M} {B : CuttingBand G N} {i : PortEmbedding F G}
  {j : Manifold.Collars.OrientedEmbedding M N} {w : Link M} {v : Link N}

lemma RespectsBand.carries_links (g : RespectsBand A B i j) (d) (c : PushesFrame j w.w v.w) :
    PushesFrame (g.lift d) (A.strand d w) (B.strand d v) :=
  tow (A.side d) (B.side d) (g.lift d) (funext (g.side_lift d))
    (fun _ => (g.sides ..).mp) c

lemma RespectsBand.pairedColorings (g : RespectsBand A B i j) {d : Bool} (c : PushesFrame j w.w v.w)
    {L : Type} {τ : L → L} {p : L → F.Y.X}
    (h : PairedColorings (Skein.TangleCategory.support (A.strand d w)) (A.tip d ∘ p) τ) :
    PairedColorings (Skein.TangleCategory.support (B.strand d v)) (B.tip d ∘ i.inc.f ∘ p) τ := by
  rw [(g.carries_links d c).supp_eq,
    show B.tip d ∘ i.inc.f ∘ p = (g.lift d).f ∘ A.tip d ∘ p from
      funext fun _ => (g.lift_collar d ..).symm]
  exact h.image (g.lift d).embedding.isEmbedding

end

variable {n : ℕ} {ι : Type} {C : BeltSystem n ι} {b : BeltArrangement C}

namespace PageDiagram
variable (s : PageDiagram C)

def markedPoint [Finite ι] (l : s.Leg) := C.hold l.1 (s.y l) 0

abbrev Run := Σ i, (C i).Cell × s.CombinedEndpoints i

def incidentArc (d : Bool) (l : s.Leg) : s.Run :=
  ⟨_, (C l.1.1).incidentArc d l.1.2, l.2⟩

lemma incidentArc_tau (d l) : s.incidentArc d (s.tau d l) = s.incidentArc d l :=
  congrArg (fun c => (⟨l.1.1, c, l.2⟩ : s.Run)) ((C _).incidentArc_mark _ _)

lemma incidentArc_pair (d) (l l' : s.Leg) :
    s.incidentArc d l' = s.incidentArc d l ↔ l' = l ∨ l' = s.tau d l := by
  refine ⟨fun e => ?_, by rintro (rfl|rfl); rfl; exact s.incidentArc_tau ..⟩
  rcases l with ⟨⟨i, x⟩, r⟩
  rcases l' with ⟨⟨j, z⟩, u⟩
  obtain rfl : j = i := congrArg Sigma.fst e
  have h : ((C j).incidentArc d z, u) = ((C j).incidentArc d x, r) :=
    sigma_mk_injective (i := j) (β := fun i => (C i).Cell × s.CombinedEndpoints i) e
  obtain rfl : u = r := congrArg Prod.snd h
  by_cases k : (C j).sign z = (C j).sign x

  · left
    have eq := (C j).endpoint_incidentArc d z
    rw [k, show (C j).incidentArc d z = (C j).incidentArc d x from congrArg Prod.fst h,
      NormalizedBelt.endpoint_incidentArc] at eq
    rw [eq]
  · right
    have g : (C j).sign z = (C j).sign ((C j).mark d x) := by
      have := (C j).opposite d x
      exact (Bool.not_eq.mpr (Ne.symm k)).symm.trans (Bool.not_eq.mpr this.symm)
    have eq := (C j).endpoint_incidentArc d z
    rw [g, show (C j).incidentArc d z = (C j).incidentArc d x from congrArg Prod.fst h,
      ← (C j).incidentArc_mark d x, NormalizedBelt.endpoint_incidentArc] at eq
    rw [← eq]
    rfl

lemma incidentArc_onto (d) : Surjective (s.incidentArc d) := by
  rintro ⟨i, c, r⟩
  exact ⟨⟨⟨i, c.val⟩, r⟩, congrArg (fun w => (⟨i, w, r⟩ : s.Run)) ((C i).incidentArc_self d c)⟩

end PageDiagram

namespace LinkPlacement
variable (v : LinkPlacement b)

/-- Support in annular slots. -/
lemma stop_mem (i θ r z) :
    b.stop i θ r z ∈ Skein.TangleCategory.support v.src.w ↔ z = 0 ∧ ∃ u, r = v.level i u := by
  rw [BeltArrangement.stop, ← (placeHere (b.slots.e i) _).supp_iff, (v.rotated_word i).axis]
  constructor
  · rintro ⟨u, a, h⟩
    exact ⟨congrArg (fun p : annulusInterior.X => p.1.2) h, u, congrArg Prod.snd h⟩
  · rintro ⟨rfl, u, rfl⟩; exact ⟨u, _, rfl⟩

variable [Finite ι] (g : SeamCoordinates b.time) (d : Bool)

lemma arcChart_mem (c p) :
    b.arcChart g d c p ∈ Skein.TangleCategory.support ((b.cuttingBand g).strand d v.src) ↔
      p.2 = 0 ∧ ∃ u, p.1.2 = v.level c.1 u := by
  rw [CuttingBand.strand, (placeHere _ _).supp_iff, b.arcChart_eq, v.stop_mem]

def trace (r : v.toPageDiagram.Run) (s : extendedBand.X) :=
  b.arcChart g d ⟨r.1, r.2.1⟩ ((s, v.level r.1 r.2.2), 0)

lemma trace_conn (r) : IsPreconnected (range (v.trace g d r)) :=
  have := extendedBand_connected
  isPreconnected_range ((b.arcChart_ct g d _).comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const))

private lemma trace_piece (r : v.toPageDiagram.Run) (x) (hx : x ∈ range (v.trace g d r)) :
    ∀ᶠ y in 𝓝 x, ∀ j, y ∈ range (v.trace g d j) → r = j := by
  obtain ⟨s, rfl⟩ := hx
  rcases r with ⟨i, c, u⟩
  let p : arcSlab.X := ((s, v.level i u), 0)
  apply (b.arcChart_here g d ⟨i, c⟩ p).lift
  have hr : ∀ᶠ q in 𝓝 p, ∀ a, q.1.2 = v.level i a → u = a := by

    apply eventually_all.mpr
    intro a
    by_cases h : u = a
    · exact Eventually.of_forall fun _ _ => h
    · have ct : Continuous (fun q : arcSlab.X => (q.1.2 : Band)) :=
        continuous_fst.snd
      filter_upwards [ct.continuousAt.eventually (eventually_ne_nhds
        ((v.inc i).injective.ne h))] with q he e
      exact (he e).elim
  filter_upwards [hr] with q hq
  rintro ⟨j, t, a⟩ ⟨z, e⟩
  obtain ⟨h, rfl⟩ := b.arcChart_sep g d e
  cases h
  rw [hq _ rfl]

lemma pairedColorings_src :
    PairedColorings (Skein.TangleCategory.support ((b.cuttingBand g).strand d v.src)) ((b.cuttingBand g).tip d ∘
        v.toPageDiagram.markedPoint)
      (v.toPageDiagram.tau d) := by
  refine PairedColorings.by_pieces (fun r => range (v.trace g d r)) (v.toPageDiagram.incidentArc d)
    ?_ ?_
    (fun r x hx => (v.trace_piece g d r x hx).filter_mono nhdsWithin_le_nhds)
    (v.trace_conn g d) ?_ (v.toPageDiagram.incidentArc_pair d) (v.toPageDiagram.incidentArc_onto d)
  · rintro r _ ⟨s, rfl⟩
    exact (v.arcChart_mem g d ..).mpr ⟨rfl, _, rfl⟩
  · intro x hx
    obtain ⟨⟨i, c⟩, ⟨⟨s, r⟩, z⟩, rfl⟩ := b.arcChart_cover g d x
    obtain ⟨rfl, u, rfl⟩ := (v.arcChart_mem g d ..).mp hx
    exact ⟨⟨i, c, u⟩, s, rfl⟩

  · intro l
    rw [comp_apply, CuttingBand.tip, PageDiagram.markedPoint, b.collar_arcChart, PageDiagram.y,
        signBand_signBand _ _]
    exact ⟨_, rfl⟩

lemma carries_side : PushesFrame ((b.respectsBand g).lift d)
    ((b.cuttingBand g).strand d v.src) (g.cuttingBand.strand d v.tgt) :=
  (b.respectsBand g).carries_links d v.push

lemma pairedColorings_tgt : PairedColorings (Skein.TangleCategory.support (g.cuttingBand.strand d v.tgt))
    (g.cuttingBand.tip d ∘ g.embedPorts.inc.f ∘ v.toPageDiagram.markedPoint)
    (v.toPageDiagram.tau d) :=
  (b.respectsBand g).pairedColorings v.push (v.pairedColorings_src g d)

end LinkPlacement
end PageCuts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Decomposition Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

open Skein (Euclidean)
open Manifold.SupportedIsotopy (axes)
open Manifold.Collars.InteriorCuts Skein.TangleCategory

lemma d_ray {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (h : Module.finrank ℝ E = k) (v w : E) (z : Band) (t : ℝ) :
    derivAt openBand (.self E h) (fun x => v + x.val • w) z t = t • w := by
  have u : SmoothAt openBand R Subtype.val z :=
    LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular z)
  have c (a : E) := smoothAt_const (A := openBand) (B := .self E h) (x := z) a
  have dz : derivAt openBand R Subtype.val z = .id ℝ ℝ :=
    Manifold.Cutting.Orientation.mfderiv_band z
  erw [(c v).d_add (u.smul (c w)), d_const, u.d_smul (c w), d_const, dz]
  change (0 : E) + (z.val • (0 : E) + t • w) = _
  rw [smul_zero, zero_add, zero_add]

abbrev PageSlab := Manifold.Collars.InteriorCuts.slab Manifold.Collars.planeDisk

/-- The vertical axis test on an actual path. -/
def Vertical (f : Band → PageSlab.X) : Prop :=
  ∃ (x : Band) (y a b : ℝ), 0 < b ∧
    (∀ t, (f t).2 = x) ∧ ∀ t, axes (f t).1.val = (y, a+b*t.val)

lemma Vertical.up {f} (v : Vertical f) {t} (sf : SmoothAt openBand PageSlab.toOpenManifold f t) :
    ∃ r : ℝ, 0 < r ∧ derivAt openBand PageSlab.toOpenManifold f t (1 : ℝ) = r • zaxis := by
  obtain ⟨x, y, a, b, h, bot, top⟩ := v
  let u := axes.symm (y, a)
  let w := b • axes.symm (0, 1)
  have eq : Subtype.val ∘ Prod.fst ∘ f = fun z => u + z.val • w := by
    funext z
    apply axes.injective
    rw [comp_apply, comp_apply, top, map_add, map_smul]
    simp [u, w, mul_comm]
  have fl : SmoothAt openBand Manifold.Collars.planeDisk.toOpenManifold (Prod.fst ∘ f) t := sf.fst
  have sk :
      SmoothAt Manifold.Collars.planeDisk.toOpenManifold (Skein.TangleCategory.Euclidean 2) Subtype.val
        ((Prod.fst ∘ f) t) :=
    LocalDiffeoAt.smoothAt ((Manifold.Collars.openDisk_pos 2).regular _)
  have q := sk.d_comp fl
  have dw (p : Manifold.Collars.planeDisk.X) :
      derivAt Manifold.Collars.planeDisk.toOpenManifold (Skein.TangleCategory.Euclidean 2) Subtype.val p =
        .id ℝ (Skein.Euclidean 2) :=
    mfderiv_extChartAt_self (I := Manifold.Collars.planeDisk.atlas.I) (x := p)
  erw [eq, dw, smoothAt_fst.d_comp sf, d_fst] at q
  have z := smoothAt_snd.d_comp sf
  erw [show Prod.snd ∘ f = fun _ => x from funext bot, d_const, d_snd] at z
  refine ⟨b, h, Prod.ext ?_ ?_⟩
  · change _ = w
    exact (DFunLike.congr_fun q.symm (1 : ℝ)).trans ((d_ray _ u w t 1).trans (one_smul ..))
  · change _ = b • (0 : ℝ)
    rw [smul_zero]
    exact DFunLike.congr_fun z.symm (1 : ℝ)

lemma SinglePortEmbedding.coords {F : PortSurface} (a : SinglePortEmbedding F) (i) (y z : Band) :
    axes (a.plateMap.f ((F.slot i).f (y, z))).val =
      ((1/2)*(a.interval i).f y.val, (1/2)*z.val) := by
  change axes (Manifold.Collars.SquareCoordinates.toDisk.f (a.inc.f ((F.slot i).f (y, z)))).val = _
  rw [Manifold.Collars.SquareCoordinates.toDisk_val, a.eqn]; rfl

lemma SinglePortEmbedding.vertical {F : PortSurface} (a : SinglePortEmbedding F) (i : F.Port)
    (x y : Band)
    {f : Band → (Manifold.Collars.InteriorCuts.slab F.Y).X} (h : Band → Band) (r s : ℝ)
      (pos : 0 < s)
    (col : ∀ t, (h t).val = r + s*t.val)
    (e : ∀ t, f t = ((F.slot i).f (y, h t), x)) :
    Vertical (a.plateMap.onCylinder.f ∘ f) := by
  refine ⟨x, (1/2)*(a.interval i).f y.val, (1/2)*r, (1/2)*s, by positivity, ?_, ?_⟩
  · intro t; rw [comp_apply, e]; rfl
  · intro t; rw [comp_apply, e]
    change axes (a.plateMap.f ((F.slot i).f (y, h t))).val = _
    rw [SinglePortEmbedding.coords, col, mul_add, mul_assoc]

lemma xy_height {p q : PageSlab.X} (e : xy p = xy q)
    (h : (axes p.1.val).2 = (axes q.1.val).2) : p = q := by
  obtain ⟨a, b⟩ := Prod.mk.inj e
  exact Prod.ext (Subtype.ext (axes.injective (Prod.ext b h))) (Subtype.ext a)

section
variable {U V : Manifold.Collars.OrientedManifold 3} {w : Frame U.toOpenManifold}
  {v : Frame V.toOpenManifold}

/-- The framing part of `BlackboardFramed`. -/
def VerticalFraming (j : Manifold.Collars.OrientedEmbedding U PageSlab)
    (w : Frame U.toOpenManifold) :
    Prop :=
  ∀ x ∈ Skein.TangleCategory.support w, ∃ n, ∃ r : ℝ, 0 < r ∧
    derivAt U.toOpenManifold PageSlab.toOpenManifold j.f x n = r • zaxis ∧
    0 < w x n 0 ∧ w x n 1 = 0

lemma VerticalFraming.carry {g : Manifold.Collars.OrientedEmbedding U V}
    {j : Manifold.Collars.OrientedEmbedding V PageSlab} (c : PushesFrame g w v)
    (p : VerticalFraming (g.comp j) w) : VerticalFraming j v := by
  intro x hx
  rw [c.supp_eq] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨n, r, pos, e, u⟩ := p y hy
  rw [← c.back'] at u
  refine ⟨derivAt U.toOpenManifold V.toOpenManifold g.f y n, r, pos, ?_, u⟩
  exact (DFunLike.congr_fun
    ((placeHere j _).smoothAt.d_comp (placeHere g y).smoothAt).symm n).trans e

lemma verticalFraming_at (j : Manifold.Collars.OrientedEmbedding U PageSlab) {f : Band → U.X}
    (t : Band)
    (s : SmoothAt openBand U.toOpenManifold f t)
    (v : Vertical (j.f ∘ f))
    (u : 0 < pullFrame openBand f w t (1 : ℝ) 0 ∧ pullFrame openBand f w t (1 : ℝ) 1 = 0) :
    ∃ n, ∃ r : ℝ, 0 < r ∧ derivAt U.toOpenManifold PageSlab.toOpenManifold j.f (f t) n = r • zaxis ∧
      0 < w (f t) n 0 ∧ w (f t) n 1 = 0 := by

  have k := (placeHere j (f t)).smoothAt
  obtain ⟨r, p, e⟩ := v.up (k.comp s)
  rw [k.d_comp s] at e
  exact ⟨derivAt openBand U.toOpenManifold f t (1 : ℝ), r, p, e, u⟩

end

variable {n : ℕ} {ι : Type} {C : BeltSystem n ι} {b : BeltArrangement C}

namespace LinkPlacement
variable (v : LinkPlacement b)

open Manifold.Surface (smoothCircle)

private lemma smooth_spin (θ r t) : SmoothAt openBand smoothAnnulus (PageCuts.spin θ r) t :=
  ((smoothAt_const (B := smoothCircle) θ⁻¹).pair smoothAt_id).pair
    (smoothAt_const (B := openBand) r)

private lemma d_spin (θ r t) :
    derivAt openBand smoothAnnulus (PageCuts.spin θ r) t (1 : ℝ) = ((0, (1 : ℝ)), (0 : ℝ)) := by
  have a := smoothAt_const (A := openBand) (B := smoothCircle) (x := t) θ⁻¹
  have c := smoothAt_const (A := openBand) (B := openBand) (x := t) r
  change derivAt openBand ((smoothCircle.prod openBand).prod openBand)
    (fun z => ((θ⁻¹, id z), r)) t _ = _
  rw [(a.pair smoothAt_id).d_pair c, a.d_pair smoothAt_id, d_const, d_id, d_const]
  rfl

private lemma slot_check (i θ) (u : v.toPageDiagram.CombinedEndpoints i) :
    0 < pullFrame openBand (b.stop i θ (v.level i u)) v.src.w 0 (1 : ℝ) 0 ∧
    pullFrame openBand (b.stop i θ (v.level i u)) v.src.w 0 (1 : ℝ) 1 = 0 := by

  have k :
      pullFrame openBand (b.stop i θ (v.level i u)) v.src.w 0 (1 : ℝ) =
        pullFrame smoothAnnulus (b.slots.e i).f v.src.w ((θ⁻¹, 0), v.level i u) ((0, (1 : ℝ)), (0 : ℝ)) := by
    rw [show b.stop i θ (v.level i u) = (b.slots.e i).f ∘ PageCuts.spin θ (v.level i u) from rfl]
    erw [← (smooth_spin θ (v.level i u) 0).pullFrame_comp (placeHere (b.slots.e i) _).smoothAt]
    rw [← d_spin θ (v.level i u) 0]
    rfl
  rw [k, ((v.rotated_word i).form u _ _).1, ((v.rotated_word i).form u _ _).2]
  exact ⟨zero_lt_one, by simp⟩

variable [Finite ι] (g : SeamCoordinates b.time) (d : Bool)

abbrev pole (b : BeltArrangement C) (g : SeamCoordinates b.time) (d : Bool) (c : C.Cell)
    (k : arcStrip.X) :=
  fun t => b.arcChart g d c (k, t)

lemma verticalFraming (j : Manifold.Collars.OrientedEmbedding ((b.cuttingBand g).U d) PageSlab)
    (vert : ∀ c k, Vertical (j.f ∘ pole b g d c k)) :
    VerticalFraming j ((b.cuttingBand g).strand d v.src) := by
  intro x hx
  obtain ⟨c, ⟨⟨s, r⟩, t⟩, rfl⟩ := b.arcChart_cover g d x
  obtain ⟨rfl, u, rfl⟩ := (v.arcChart_mem g d ..).mp hx
  let k : arcStrip.X := (s, v.level c.1 u)
  have sm : SmoothAt openBand ((b.cuttingBand g).U d).toOpenManifold (pole b g d c k) 0 :=
    (b.arcChart_here g d c _).smoothAt.comp ((smoothAt_const (B := arcStrip) k).pair smoothAt_id)

  refine verticalFraming_at j (w := (b.cuttingBand g).strand d v.src) 0 sm (vert c k) ?_
  have eq : ((b.cuttingBand g).side d).f ∘ pole b g d c k =
      b.stop c.1 (b.time.path d c s) (v.level c.1 u) :=
    funext fun t => b.arcChart_eq g d c (k, t)
  rw [CuttingBand.strand, sm.pullFrame_comp (placeHere _ _).smoothAt, eq]
  exact v.slot_check ..

end LinkPlacement

lemma BeltArrangement.mast [Finite ι] (b : BeltArrangement C) (g : SeamCoordinates b.time) (d)
    (c p) :
    (axes (((b.moat g d).sectorMerge.merge.f (b.arcChart g d c p)).1).val).2 = (1/2)*p.2.val := by
  change (axes ((C.cellPortSurface.choosePlacement.plateMap.f
    (((b.moat g d).into.f (b.arcChart g d c p)).1)).val)).2 = _
  rw [b.moored]
  exact congrArg Prod.snd (C.cellPortSurface.choosePlacement.coords c
      (SlitCoordinates.slitCoordinates d p.1).2 p.2)

lemma LinkPlacement.blackboardFramed_src [Finite ι] (v : LinkPlacement b)
    (g : SeamCoordinates b.time) (d) :
    BlackboardFramed (b.moat g d).sectorMerge.merge ((b.cuttingBand g).strand d v.src) where
  clear := by
    intro x hx y hy e
    apply (b.moat g d).sectorMerge.merge.inj
    apply xy_height e
    obtain ⟨_, _, rfl⟩ := b.arcChart_cover g d x
    obtain ⟨_, _, rfl⟩ := b.arcChart_cover g d y
    rw [b.mast, b.mast, ((v.arcChart_mem g d ..).mp hx).1, ((v.arcChart_mem g d ..).mp hy).1]
  lapel := by
    apply v.verticalFraming
    intro c k
    exact C.cellPortSurface.choosePlacement.vertical (f := (b.moat g d).into.f ∘
        LinkPlacement.pole b g d c k)
      c (SlitCoordinates.slitCoordinates d k).1 (SlitCoordinates.slitCoordinates d k).2 id 0 1 zero_lt_one
      (fun t => by simp) (fun t => b.moored g d c (k, t))

namespace SeamCoordinates
variable {T : C.SeamWidth} (g : SeamCoordinates T) (d : Bool)

private def widen (y : ℝ) := (1/2) * (single.choosePlacement.interval ()).f y

private lemma widen_inj : Injective widen := fun _ _ e =>
  (single.choosePlacement.interval ()).inj (mul_left_cancel₀ (by norm_num : (1 : ℝ)/2 ≠ 0) e)

private lemma mast (x) :
    let p := (g.cuttingBand.side d).f x
    let q := (g.slitModel d).sectorMerge.merge.f x
    q.2.val + orientHeight d 1 = g.transverseCoord p.1 ∧
    axes q.1.val = (widen (g.side p.1.val.re), (1/2)*p.2.val) := by
  intro p q
  have e := g.sideChart_into d x
  have h : signedDepth d q.2 = g.transverseCoord p.1 := congrArg (fun u => u.2) e
  rw [signedDepth_eq] at h
  have m : ((g.slitModel d).into.f x).1 = (g.bandCoordinate p.1.val.re, p.2) :=
    congrArg (fun u => u.1) e
  refine ⟨h, ?_⟩
  change axes (single.choosePlacement.plateMap.f (((g.slitModel d).into.f x).1)).val = _
  rw [m]
  exact single.choosePlacement.coords () (g.bandCoordinate p.1.val.re) p.2

lemma recovers (x y)
    (e : xy ((g.slitModel d).sectorMerge.merge.f x) = xy ((g.slitModel d).sectorMerge.merge.f y)) :
    ((g.cuttingBand.side d).f x).1 = ((g.cuttingBand.side d).f y).1 := by
  obtain ⟨x1, x2⟩ := g.mast d x
  obtain ⟨y1, y2⟩ := g.mast d y

  rw [xy, xy, x2, y2] at e
  obtain ⟨u, v⟩ := Prod.mk.inj e
  rw [u, y1] at x1
  exact g.inj (Prod.ext (widen_inj v) x1.symm)

lemma vertical {f : Band → (g.cuttingBand.U d).X}
    (base : (page n).X) (a r : ℝ) (pos : 0 < r)
    (q : ∀ t, ((g.cuttingBand.side d).f (f t)).1 = base)
    (h : ∀ t, ((g.cuttingBand.side d).f (f t)).2.val = a + r*t.val) :
    Vertical ((g.slitModel d).sectorMerge.merge.f ∘ f) := by
  refine ⟨((g.slitModel d).sectorMerge.merge.f (f 0)).2, widen (g.side base.val.re),
    (1/2)*a,(1/2)*r,by positivity, ?_, ?_⟩
  · intro t
    apply Subtype.ext
    apply add_right_cancel (b := orientHeight d 1)
    rw [comp_apply, (g.mast d (f t)).1, (g.mast d (f 0)).1, q, q 0]
  · intro t
    rw [comp_apply, (g.mast d (f t)).2, q, h, mul_add, mul_assoc]

end SeamCoordinates

namespace LinkPlacement
variable (v : LinkPlacement b)

private lemma mem_used_span {p : (pageAmbient n).X} (hp : p ∈ Skein.TangleCategory.support v.tgt.w) :
    ∃ i ∈ C.used v.batch, p.1.val ∈ C.span i ∧
      p.2 = b.time.rescaleBand b.layer i p.1.val.im 1 0 := by
  rw [v.push.supp_eq] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨i, θ, r, z, rfl⟩ := b.stops x
  obtain ⟨rfl, u, -⟩ := (v.stop_mem ..).mp hx
  exact ⟨i, v.toPageDiagram.used u, ⟨_, (b.fst ..).symm⟩, b.snd ..⟩

lemma clear_tgt : InjOn Prod.fst (Skein.TangleCategory.support v.tgt.w) := by
  intro p hp q hq e
  obtain ⟨i, hi, x, u⟩ := v.mem_used_span hp
  obtain ⟨j, hj, y, w⟩ := v.mem_used_span hq
  rw [e] at x u
  obtain rfl : i = j := by
    by_contra n
    exact disjoint_left.mp (C.separate v.gen hi hj n) x y
  exact Prod.ext e (u.trans w.symm)

variable [Finite ι] (g : SeamCoordinates b.time) (d : Bool)

lemma blackboardFramed_tgt :
    BlackboardFramed (g.slitModel d).sectorMerge.merge (g.cuttingBand.strand d v.tgt) where
  clear := by
    intro x hx y hy e
    apply (g.cuttingBand.side d).inj
    rw [CuttingBand.strand, (placeHere _ _).supp_iff] at hx hy
    exact v.clear_tgt hx hy (g.recovers d x y e)

  lapel := by
    refine VerticalFraming.carry (v.carries_side g d) (v.verticalFraming g d _ (fun c k => ?_))
    let θ := b.time.path d c k.1
    let l (t) := b.stop c.1 θ k.2 t
    let f := ((b.respectsBand g).lift d).f ∘ pole b g d c k
    have e (t) : (g.cuttingBand.side d).f (f t) = b.embed.f (l t) := by
      unfold f pole; rw [comp_apply, (b.respectsBand g).side_lift, b.arcChart_eq]
    let p := (b.embed.f (l 0)).1
    have q (t) : (b.embed.f (l t)).1 = p :=
      Subtype.ext ((b.fst ..).trans (b.fst ..).symm)
    refine g.vertical d (f := f) p (b.time.shift b.layer c.1 p.val.im 1) _
      (b.time.speed_pos p.val.im 1) (fun t => by rw [e, q]) (fun t => ?_)
    rw [e]
    rw [show (b.embed.f (l t)).2 = b.time.rescaleBand b.layer c.1 (b.embed.f (l t)).1.val.im 1
        t from b.snd ..,
      q t]
    exact add_comm _ _

end LinkPlacement
end PageCuts

end

end OAI.Geometry.ExoticSphere
