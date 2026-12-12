import OAI.Geometry.ExoticSphere.Sweep.DiagramInsertion

/-!
Control the support near slot boundaries when combining two separated families of framed diagrams.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology Skein.PhasedTangle Skein.FramedFamily
  Skein.WeightedTangle
open Skein.TangleCategory (Frame support pullFrame)
open Skein.Cylinder (PlacementPiecewiseSmooth)

namespace SupportGluing

variable {K : Type} {L : K → Manifold.Collars.CollaredPiece 2}
  {M : Manifold.Collars.CollaredPiece 2}
  {P : Topology.Prism} {s : P → Skein.WeightedTangle.Site M} {t : P → ∀ k,
      Skein.WeightedTangle.Site (L k)} {p : P}

abbrev slotClosure (c : ∀ p, ColoredOp (t p) (s p)) :=
  closure (familySupport c).hole

variable {c : ∀ p, ColoredOp (t p) (s p)} {f : P → PortCoordinates → M.inside.X} {wt : ℝ}

local instance (p : P) : NeBot (halfGerm p) := by
  have : NeBot (comap (Subtype.val : OpenUnit → ℝ) (𝓝 0)) := by
    apply comap_neBot
    intro v hv
    obtain ⟨x, vx, k⟩ := mem_closure_iff_nhds.mp
      (show (0 : ℝ) ∈ closure (Ioo 0 1) by rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.mpr zero_le_one)
      v hv
    exact ⟨⟨x, k⟩, vx⟩
  unfold halfGerm
  infer_instance

lemma atInput_mem_slotClosure {d k u} (reg : PlotAt PortSpace (Inner M) f p (0 : PortCoordinates))
    (occ : AtInput c p f wt d k u) : (p, f p 0) ∈ slotClosure c := by
  apply mem_closure_of_tendsto (reg.tendsto_graph.comp (halfGerm_inc p d))
  filter_upwards [occ.2.2] with y ey
  change f y.1 _ ∈ (diagramSupport (c y.1)).hole
  rw [← ey]
  exact diagramSupport_slot ..

lemma seam_hit (h : Seam c p f wt) : (c p).profile wt (f p 0) ≠ 0 := by
  intro e
  have m : f p 0 ∈ Exterior (c p).placements := h.cut.self_of_nhds
  have k := h.through.self_of_nhds m wt
  change pullFrame PortSpace (f p) ((c p).profile wt) (0 : PortCoordinates) = _ at k
  unfold pullFrame at k
  rw [e, weightedAxis, ite_eq_left rfl, axis, indicator_of_mem (by exact rfl)] at k
  obtain ⟨x, n⟩ := exists_ne (0 : Plane)
  exact n (congrArg (fun g : PortCoordinates →L[ℝ] Plane => g (x, 0)) k.symm)

lemma free_iff (x : M.inside.X) : free c p x ↔ (p, x) ∉ slotClosure c :=
  ((not_congr mem_closure_iff_frequently).trans not_not).symm

def Input (c : ∀ p, ColoredOp (t p) (s p)) (p : P) (k) :=
  ∀ u, IsPortSection (fun q => t q k) u →
    ∃ f, Seam c p f (u p).weight ∧ AtInput c p f (u p).weight (u p).out k u

def AtWire (c : ∀ p, ColoredOp (t p) (s p)) (p : P) :=
  ∀ wt x, (p, x) ∈ slotClosure c → wt ≠ 0 → (c p).profile wt x ≠ 0 →
    ∃ f, Seam c p f wt ∧ f p 0 = x

lemma clear_iff (ports : (s p).count = 0) :
    MatchedPorts c p ↔ (∀ k, Input c p k) ∧ AtWire c p := by
  constructor
  · intro h
    refine ⟨fun k u r => (h.input k u r).resolve_left ?_,

      fun wt x hx n hw =>
      (h.free_or_seam _ x n hw).resolve_left (fun e => (free_iff _).mp e hx)⟩
    rintro ⟨_, t, _⟩; exact no_portSection ports t
  · rintro ⟨l, w⟩
    refine ⟨fun k u r => .inr (l k u r), fun _ r => (no_portSection ports r).elim, ?_⟩
    intro wt x n hw
    by_cases hx : (p, x) ∈ slotClosure c
    · exact .inr (w _ _ hx n hw)
    exact .inl ((free_iff x).mpr hx)

lemma absent_black [Finite K] {c : ∀ p, ColoredOp (t p) (s p)}
    (h : ColoredOpPlot c) (z : P × M.inside.X) (hz : z ∉ (familySupport c).reducedSupport.2) :
    ∀ᶠ y in 𝓝 z, (c y.1).profile 0 y.2 = 0 := by
  choose v hv using fun k => (h.dom k).realizable
  let x p k := (v k p).toColoredTangle
  have rim : z.2 ∈ Exterior (c z.1).placements := fun e => hz (RawSupport.hole_reducedSupport e)
  have off := ((c z.1).exterior (x z.1) 0 rim).trans (by_contradiction (fun e => hz (.inl e)))
  have hf := absent_act ((h.regularOp (a := x) hv).1 0) off
  filter_upwards [hf] with y hy
  by_cases r : y.2 ∈ Exterior (c y.1).placements
  · exact ((c _).exterior (x y.1) 0 r).symm.trans hy
  exact (c _).erased 0 r

def Stable (c : ∀ p, ColoredOp (t p) (s p)) : Prop :=
  ∀ z : P × M.inside.X, z ∉ (familySupport c).reducedSupport.2 →
    ∀ᶠ y in 𝓝 z, (c y.1).profile 0 y.2 = 0

variable {I J : Type} {i : I → K} {j : J → K}
  {r u : P → Skein.WeightedTangle.Site M}

structure FamilyDecomposition (i : I → K) (j : J → K)
    (a : ∀ p, ColoredOp (fun x => t p (i x)) (r p))
    (b : ∀ p, ColoredOp (fun y => t p (j y)) (u p))
    (c : ∀ p, ColoredOp (t p) (s p)) : Prop where
  decomposition (p : P) : Decomposition i j (rawDiagram (a p)) (rawDiagram (b p)) (rawDiagram (c p))
  separated : Separated (familySupport a).reducedSupport (familySupport b).reducedSupport

namespace FamilyDecomposition
variable {a : ∀ p, ColoredOp (fun x => t p (i x)) (r p)}
  {b : ∀ p, ColoredOp (fun y => t p (j y)) (u p)}
  (h : FamilyDecomposition i j a b c)
include h

lemma symm : FamilyDecomposition j i b a c := ⟨fun _ => (h.decomposition _).symm, h.separated.symm⟩

lemma partition : Partition i j := (h.decomposition P.point).partition

lemma left (p x) : (c p).placements (i x) = (a p).placements x := (h.decomposition p).left x

lemma sum (p) : (c p).profile = (a p).profile + (b p).profile := (h.decomposition p).sum

lemma skins : familySupport c = familySupport a + familySupport b := by
  apply RawSupport.ext
  · exact Set.ext fun z => Set.ext_iff.mp (congrArg RawSupport.hole
        (h.decomposition z.1).framedSupport) _
  exact funext fun d => funext fun z => congrFun (congrFun (h.sum z.1) d) z.2

lemma skirts : slotClosure c = slotClosure a ∪ slotClosure b := by
  unfold slotClosure; rw [h.skins, RawSupport.add_hole, closure_union]

lemma sub : slotClosure a ⊆ slotClosure c := by rw [h.skirts]; exact subset_union_left

lemma avoid : Disjoint (familySupport a).nonblackSupport (slotClosure b) :=
  h.separated.left.mono_right (closure_mono RawSupport.hole_nonblackSupport)

lemma supported {x} (hx : (p, x) ∈ slotClosure a) (n : wt ≠ 0) :
    (c p).profile wt x ≠ 0 ↔ (a p).profile wt x ≠ 0 := by
  have g : (b p).profile wt x = 0 := by
    by_contra e
    exact disjoint_right.mp h.symm.avoid hx (.inr ⟨_, n, e⟩)
  rw [h.sum, Pi.add_apply, Pi.add_apply, g, add_zero]

lemma chartPullback_iff {d x v} : AtInput c p f wt d (i x) v ↔ AtInput a p f wt d x v := by
  unfold AtInput
  simp_rw [h.left]

lemma present (reg : PlotAt PortSpace (Inner M) f p (0 : PortCoordinates))
    (z : (p, f p 0) ∈ (familySupport a).nonblackSupport) (d) :
    (∃ k v, IsPortSection (fun q => t q k) v ∧ AtInput c p f wt d k v) ↔
      (∃ x v, IsPortSection (fun q => t q (i x)) v ∧ AtInput a p f wt d x v) := by
  constructor
  · rintro ⟨k, v, g, e⟩
    rcases h.partition.cover k with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨_, _, g, h.chartPullback_iff.mp e⟩
    exact (disjoint_left.mp h.avoid z (atInput_mem_slotClosure reg (h.symm.chartPullback_iff.mp e))).elim
  rintro ⟨x, v, g, e⟩
  exact ⟨_, _, g, h.chartPullback_iff.mpr e⟩

variable (hb : Stable b)
include hb

lemma germ {z} (haz : z ∈ (familySupport a).nonblackSupport) (hz : z ∈ slotClosure a) :
    ∀ᶠ t in 𝓝 z,
      (t.2 ∈ Exterior (c t.1).placements ↔ t.2 ∈ Exterior (a t.1).placements) ∧
      ∀ d, (c t.1).profile d t.2 = (a t.1).profile d t.2 := by
  filter_upwards [h.separated.avoid_high haz,
    hb _ (disjoint_left.mp h.separated.low (.inr ⟨haz, hz⟩))] with y high low
  constructor
  · change y ∉ (familySupport c).hole ↔ y ∉ (familySupport a).hole
    rw [h.skins, RawSupport.add_hole, mem_union, or_iff_left (fun e => high (.inl e))]
  intro d
  have k : (b y.1).profile d y.2 = 0 := by
    rcases eq_or_ne d 0 with rfl|n
    · exact low
    exact by_contradiction fun e => high (.inr ⟨_, n, e⟩)
  rw [h.sum, Pi.add_apply, Pi.add_apply, k, add_zero]

lemma seam_same (reg : PlotAt PortSpace (Inner M) f p (0 : PortCoordinates))
    (haz : (p, f p 0) ∈ (familySupport a).nonblackSupport)
    (hz : (p, f p 0) ∈ slotClosure a) :
    Seam c p f wt ↔ Seam a p f wt := by
  have g := reg.tendsto_graph.eventually (h.germ hb haz hz)
  have k : Tendsto (fun z : P × Plane => (z.1, (z.2, (0 : ℝ)))) (𝓝 (p, 0))
      (𝓝 (p, (0 : PortCoordinates))) :=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt

  have u (d) : InExterior c p f d ↔ InExterior a p f d :=
    eventually_congr (((halfGerm_inc p d).eventually g).mono fun _ e => e.1)
  constructor
  · intro m
    refine ⟨reg, m.localDiffeoAt, (m.cut.and (k.eventually g)).mono (fun _ r => r.2.1.mp r.1), ?_,
      fun d => (m.sides d).imp (u d).mp (h.present reg haz d).mp⟩
    filter_upwards [m.through, g] with y t e
    intro hy d
    unfold pullFrame
    rw [← e.2 d]
    exact t (e.1.mpr hy) _
  · intro m
    refine ⟨reg, m.localDiffeoAt, (m.cut.and (k.eventually g)).mono (fun _ r => r.2.1.mpr r.1), ?_,
      fun d => (m.sides d).imp (u d).mpr (h.present reg haz d).mpr⟩
    filter_upwards [m.through, g] with y t e
    intro hy d
    unfold pullFrame
    rw [e.2 d]
    exact t (e.1.mp hy) _

lemma seam (hz : (p, f p 0) ∈ slotClosure a) (n : wt ≠ 0) :
    Seam c p f wt ↔ Seam a p f wt :=
  ⟨fun m => (h.seam_same hb m.plot
    (.inr ⟨_, n, (h.supported hz n).mp (seam_hit m)⟩) hz).mp m,
   fun m => (h.seam_same hb m.plot (.inr ⟨_, n, seam_hit m⟩) hz).mpr m⟩

lemma input (p : P) (x) : Input c p (i x) ↔ Input a p x := by
  constructor
  · intro g v run
    obtain ⟨f, m, k⟩ := g v run
    exact ⟨_, (h.seam hb (atInput_mem_slotClosure m.plot (h.chartPullback_iff.mp k)) (v p).ne).mp m,
        h.chartPullback_iff.mp k⟩
  intro g v run
  obtain ⟨f, m, k⟩ := g v run
  exact ⟨_, (h.seam hb (atInput_mem_slotClosure m.plot k) (v p).ne).mpr m, h.chartPullback_iff.mpr k⟩

lemma part (nc : (s p).count = 0) (na : (r p).count = 0) (gc : MatchedPorts c p) :
    MatchedPorts a p := by
  obtain ⟨d, w⟩ := (clear_iff nc).mp gc
  refine (clear_iff na).mpr ⟨fun x => (h.input hb _ _).mp (d _), ?_⟩
  intro wt x hx n hit
  obtain ⟨f, m, rfl⟩ := w wt x (h.sub hx) n ((h.supported hx n).mpr hit)
  exact ⟨_, (h.seam hb hx n).mp m, rfl⟩

lemma whole_wire (na : (r p).count = 0) (ga : MatchedPorts a p)
    {x} (hx : (p, x) ∈ slotClosure a) (n : wt ≠ 0) (hit : (c p).profile wt x ≠ 0) :
    ∃ f, Seam c p f wt ∧ f p 0 = x := by
  obtain ⟨f, m, rfl⟩ := ((clear_iff na).mp ga).2 wt x hx n ((h.supported hx n).mp hit)
  exact ⟨_, (h.seam hb hx n).mpr m, rfl⟩

lemma whole (ha : Stable a) (nc : (s p).count = 0) (na : (r p).count = 0) (nb : (u p).count = 0)
    (ga : MatchedPorts a p) (gb : MatchedPorts b p) : MatchedPorts c p := by
  apply (clear_iff nc).mpr
  constructor
  · intro k
    rcases h.partition.cover k with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact (h.input hb _ _).mpr (((clear_iff na).mp ga).1 x)
    exact (h.symm.input ha _ _).mpr (((clear_iff nb).mp gb).1 y)
  intro wt x hx
  rw [h.skirts] at hx
  rcases hx with hx|hx
  · exact h.whole_wire hb na ga hx
  exact h.symm.whole_wire ha nb gb hx

end FamilyDecomposition

variable [Finite I] [Finite J] [Finite K]

def seen (a : P → RawDiagram L M) := RawSupport.totalSupport (fun p => (a p).framedSupport)

omit [Finite I] [Finite J] [Finite K] in
lemma slice {a : P → RawDiagram L M} {L' : I → Manifold.Collars.CollaredPiece 2}
    {b : P → RawDiagram L' M}
    (sep : Separated (seen a).reducedSupport (seen b).reducedSupport) (p : P) :
    Separated (a p).framedSupport.reducedSupport (b p).framedSupport.reducedSupport :=
  (sep.pull (continuous_const.prodMk continuous_id)).mono
    (RawSupport.totalSupport_slice (fun q => (a q).framedSupport) p)
      (RawSupport.totalSupport_slice (fun q => (b q).framedSupport) p)

lemma smoothFamily {a : ∀ p, ColoredOp (fun x => t p (i x)) (s p)}
    {b : ∀ p, ColoredOp (fun y => t p (j y)) (vac M)}
    (h : FamilyDecomposition i j a b c) (ports : ∀ p, (s p).count = 0)
    (A : ColoredOpPlot a) (B : ColoredOpPlot b) : ColoredOpPlot c := by

  have d (k) : SitePlot (fun p => t p k) := by
    rcases h.partition.cover k with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact A.dom x
    exact B.dom y
  choose v hv using fun k => (d k).realizable
  let z p k := (v k p).toColoredTangle
  refine ColoredOpPlot.seed d A.cod ?_ z hv ?_ ?_
  · intro k
    rcases h.partition.cover k with ⟨x,rfl⟩|⟨y,rfl⟩
    · simp_rw [h.left]; exact A.place x
    simp_rw [h.symm.left]
    exact B.place y
  · let a' p := (a p).regularOp (fun x => z p (i x))
    let b' p := (b p).regularOp (fun y => z p (j y))
    have s' (p) : ColorwiseDisjoint (a' p).profile (b' p).profile := by
      unfold a' b'
      rw [← fill_motion, ← fill_motion]
      exact RawDiagram.fill_separated
        (slice (a := fun q => rawDiagram (a q)) (b := fun q => rawDiagram (b q)) h.separated p) _ _
    have eq p : (c p).regularOp (z p) = mergeWires (a' p) (b' p) (s' p) := by
      apply ColoredTangle.by_profile
      change _ = (a' p).profile + (b' p).profile
      unfold a' b'
      rw [← fill_motion, ← fill_motion, ← fill_motion]
      exact (h.decomposition p).fill _
    simp_rw [eq]
    exact mergeWires_smoothFamily (A.regularOp (fun _ => hv _)) (B.regularOp (fun _ => hv _)) _

  · intro p
    exact h.whole (absent_black B) (absent_black A) (ports p) (ports p) rfl
      (A.clear p) (B.clear p)

end SupportGluing

variable {I J K : Type} {i : I → K} {j : J → K}
  {L : K → Manifold.Collars.CollaredPiece 2} {M : Manifold.Collars.CollaredPiece 2}
    {P : Topology.Prism}

def underlyingDiagram {t : ∀ k, Skein.WeightedTangle.Site (L k)} {s : Skein.WeightedTangle.Site M}
    (a : AdmissibleOp t s) :=
  rawDiagram a.toColoredOp

def Admissible (t : ∀ k, Skein.WeightedTangle.Site (L k)) (s : Skein.WeightedTangle.Site M)
    (a : RawDiagram L M) :=
  ∃ c : AdmissibleOp t s, underlyingDiagram c = a

def AdmissibleFamily (t : P → ∀ k, Skein.WeightedTangle.Site (L k))
    (s : P → Skein.WeightedTangle.Site M) (a : P → RawDiagram L M) :=
  ∃ c : ∀ p, AdmissibleOp (t p) (s p), AdmissibleOpPlot c ∧ ∀ p, underlyingDiagram (c p) = a p

lemma AdmissibleFamily.slice {t : P → ∀ k, Skein.WeightedTangle.Site (L k)}
    {s : P → Skein.WeightedTangle.Site M} {a : P → RawDiagram L M}
    (h : Sweep.AdmissibleFamily t s a) (p) : Admissible (t p) (s p) (a p) := by
  obtain ⟨c, _, e⟩ := h; exact ⟨c p, e p⟩

variable [Finite I] [Finite J] [Finite K]

lemma Admissible.smoothFamily {t : ∀ k, Skein.WeightedTangle.Site (L k)}
    {s : Skein.WeightedTangle.Site M} {a : RawDiagram L M}
    (h : Admissible t s a) : Sweep.AdmissibleFamily (fun _ : P => t) (fun _ => s) (fun _ => a) := by
  obtain ⟨c, rfl⟩ := h; exact ⟨_, AdmissibleOpPlot.const c, fun _ => rfl⟩

lemma admissible_sumDiagram {t : P → ∀ k, Skein.WeightedTangle.Site (L k)}
    {s : P → Skein.WeightedTangle.Site M}
    {a : P → RawDiagram (L ∘ i) M} {b : P → RawDiagram (L ∘ j) M} {c : P → RawDiagram L M}
    (ne : Nonempty M.inside.X) (ports : ∀ p, (s p).count = 0)
    (A : Sweep.AdmissibleFamily (fun p x => t p (i x)) s a)
    (B : Sweep.AdmissibleFamily (fun p y => t p (j y)) (fun _ => vac M) b)
    (h : ∀ p, Decomposition i j (a p) (b p) (c p))
    (sep : Separated (SupportGluing.seen a).reducedSupport (SupportGluing.seen b).reducedSupport) :
    Sweep.AdmissibleFamily t s c := by
  obtain ⟨a', A, e⟩ := A
  obtain ⟨b', B, f⟩ := B
  obtain rfl := funext e
  obtain rfl := funext f
  have g (p) : Realizable (t p) (s p) (c p) :=
    ((h p).realizable (SupportGluing.slice sep p) ne ⟨(b' p).toColoredOp, rfl⟩).mpr
      ⟨(a' p).toColoredOp, rfl⟩
  choose c' r using g
  have C : ColoredOpPlot c' :=
    SupportGluing.smoothFamily (i := i) (j := j) ⟨fun p => by rw [r p]; exact h p, sep⟩ ports A B
  exact ⟨fun p => ⟨c' p, C.pt p⟩, C, r⟩

lemma Decomposition.admissible_iff {t : ∀ k, Skein.WeightedTangle.Site (L k)}
    {s : Skein.WeightedTangle.Site M}
    {a : RawDiagram (L ∘ i) M} {b : RawDiagram (L ∘ j) M} {c : RawDiagram L M}
    (h : Decomposition i j a b c)
    (ne : Nonempty M.inside.X) (ports : s.count = 0)
    (sep : Separated a.framedSupport.reducedSupport b.framedSupport.reducedSupport)
    (B : Admissible (fun y => t (j y)) (vac M) b) :
    Admissible t s c ↔ Admissible (fun x => t (i x)) s a := by
  have g : Separated (SupportGluing.seen (fun _ : Topology.Prism.unit => a)).reducedSupport
      (SupportGluing.seen (fun _ => b)).reducedSupport :=
    (sep.pull continuous_snd).mono (RawSupport.totalSupport_const a.framedSupport) (RawSupport.totalSupport_const b.framedSupport)
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨b, rfl⟩ := B
    obtain ⟨a, rfl⟩ := (h.realizable sep ne ⟨b.toColoredOp, rfl⟩).mp ⟨c.toColoredOp, rfl⟩
    have pan : SupportGluing.FamilyDecomposition i j (fun _ : Topology.Prism.unit => a)
        (fun _ => b.toColoredOp) (fun _ => c.toColoredOp) :=
      ⟨fun _ => h, g⟩
    exact ⟨⟨a, pan.part (SupportGluing.absent_black (AdmissibleOpPlot.const b)) ports ports
          c.clear⟩, rfl⟩
  intro A
  exact (admissible_sumDiagram (t := fun _ => t) ne (fun _ => ports) A.smoothFamily B.smoothFamily
      (fun _ => h) g).slice
    Topology.Prism.unit.point

end Sweep

end

end OAI.Geometry.ExoticSphere
