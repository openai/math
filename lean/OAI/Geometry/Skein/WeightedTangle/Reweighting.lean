import OAI.Geometry.Skein.WeightedTangle.SingleWeight

/-!
Reindexing the weight fibers transports sites, ports, tangles and operations and commutes with
grafting and reversal.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

structure Reweighting where
  fn : ℝ → ℝ
  zero (c) : fn c = 0 ↔ c = 0

namespace Reweighting

instance : CoeFun Reweighting (fun _ => ℝ → ℝ) := ⟨Reweighting.fn⟩

def collapse : Reweighting :=
  ⟨fun c => if c = 0 then 0 else 1, fun _ => by simp⟩

def compose (r t : Reweighting) : Reweighting :=
  ⟨t ∘ r, fun _ => (t.zero _).trans (r.zero _)⟩

def scale (k : ℝ) (h : 0 < k) : Reweighting :=
  ⟨fun c => k * c, fun _ => mul_eq_zero_iff_left h.ne'⟩

lemma scale_inj {k} (h : 0 < k) : Injective (scale k h) :=
  fun _ _ => mul_left_cancel₀ h.ne'

lemma ext {r t : Reweighting} (e : ∀ c, r c = t c) : r = t := by
  cases r; cases t; cases funext e; rfl

lemma over_collapse (r : Reweighting) : r.compose collapse = collapse := by
  apply ext
  intro c
  change (if r c = 0 then _ else _) = _
  simp only [r.zero]
  rfl

variable {X Y A B : Type} [AddCommMonoid A] [AddCommMonoid B]

def slice (r : Reweighting) (w : ℝ → X → A) (b c : ℝ) : X → A :=
  if r c = b then w c else 0

def pushforward (r : Reweighting) (w : ℝ → X → A) (b : ℝ) : X → A :=
  gather (r.slice w b)

abbrev Admissible (r : Reweighting) (w : ℝ → X → A) :=
  DisjointWeights w ∨ Injective r

variable {r : Reweighting} {w : ℝ → X → A} {x : X} {b c : ℝ}

lemma color_of_slice (h : r.slice w b c x ≠ 0) : r c = b ∧ w c x ≠ 0 := by
  unfold slice at h
  split_ifs at h with e
  · exact ⟨e, h⟩
  · exact (h rfl).elim

lemma mergesWeights_slice (h : Admissible r w) (b) :
    MergesWeights (r.slice w b) (r.pushforward w b) := by
  apply DisjointWeights.mergesWeights
  intro c d x m n
  obtain ⟨i, j⟩ := color_of_slice m
  obtain ⟨k, l⟩ := color_of_slice n
  rcases h with u|u
  · exact u _ _ _ j l
  · exact u (i.trans k.symm)

lemma pushforward_obtain (h : r.pushforward w b x ≠ 0) :
    ∃ c, r c = b ∧ w c x ≠ 0 := by
  unfold pushforward gather at h
  split_ifs at h with e
  · exact ⟨_, color_of_slice h⟩
  · exact (h rfl).elim

lemma pushforward_zero (r : Reweighting) : pushforward r (0 : ℝ → X → A) = 0 := by
  funext b x
  exact by_contradiction fun n => (pushforward_obtain n).elim (fun _ k => k.2 rfl)

lemma pushforward_read (h : Admissible r w) (n : w c x ≠ 0) :
    r.pushforward w (r c) x = w c x := by
  have e : r.slice w (r c) c = w c := ite_eq_left rfl
  rw [(mergesWeights_slice h _).any x c (e.symm ▸ n), e]

lemma pushforward_inj (i : Injective r) (w : ℝ → X → A) (c) :
    r.pushforward w (r c) = w c := by
  funext x
  refine ((mergesWeights_slice (.inr i) _).only (c := c) ?_).trans
    (congrFun (show r.slice w (r c) c = w c from ite_eq_left rfl) x)
  intro d n
  rw [slice, ite_eq_right (show r d ≠ r c from fun e => n (i e))]; rfl

lemma pushforward_center (r : Reweighting) (w : ℝ → X → A) : r.pushforward w 0 = w 0 := by
  have h : SupportedAt 0 (r.slice w 0) := fun c n => ite_eq_right (n ∘ (r.zero _).mp)
  exact h.gather_eq.trans (ite_eq_left ((r.zero 0).mpr rfl))

lemma pushforward_point {z : ℝ → Y → A} {y : Y} (e : ∀ c, w c x = z c y)
    (h : Admissible r w) (k : Admissible r z) (b) :
    r.pushforward w b x = r.pushforward z b y := by
  apply (mergesWeights_slice h b).point (mergesWeights_slice k b)
  intro c
  unfold slice
  split_ifs
  · exact e c
  · rfl

lemma disjointWeights (r : Reweighting) (h : DisjointWeights w) :
    DisjointWeights (r.pushforward w) := by
  intro b d x m n
  obtain ⟨_, rfl, i⟩ := pushforward_obtain m
  obtain ⟨_, rfl, j⟩ := pushforward_obtain n
  exact congrArg r (h _ _ _ i j)

lemma mergesWeights (r : Reweighting) {v : X → A} (h : MergesWeights w v) :
    MergesWeights (r.pushforward w) v where
  disjointWeights := r.disjointWeights h.disjointWeights
  any x b n := by
    obtain ⟨c, rfl, i⟩ := pushforward_obtain n
    rw [h.any x c i, pushforward_read (.inl h.disjointWeights) i]
  none x n := h.none _ fun c => by_contradiction fun i =>
    i ((pushforward_read (.inl h.disjointWeights) i).symm.trans (n _))

lemma pushforward_then (r t : Reweighting) (h : DisjointWeights w) :
    t.pushforward (r.pushforward w) = (r.compose t).pushforward w := by
  funext b x
  have e (c) (n : w c x ≠ 0) :
      t.pushforward (r.pushforward w) (t (r c)) x = (r.compose t).pushforward w (t (r c)) x := by
    have j : r.pushforward w (r c) x = w c x := pushforward_read (.inl h) n
    rw [pushforward_read (.inl (r.disjointWeights h)) (by rwa [j]), j]
    exact (pushforward_read (.inl h) n).symm
  by_cases u : t.pushforward (r.pushforward w) b x ≠ 0
  · obtain ⟨_, rfl, i⟩ := pushforward_obtain u
    obtain ⟨_, rfl, j⟩ := pushforward_obtain i
    exact e _ j
  by_cases v : (r.compose t).pushforward w b x ≠ 0
  · obtain ⟨_, rfl, i⟩ := pushforward_obtain v
    exact e _ i
  exact (not_not.mp u).trans (not_not.mp v).symm

lemma finiteWeights (r : Reweighting) (h : FiniteWeights w) : FiniteWeights (r.pushforward w) := by
  refine (Set.Finite.image r h).subset ?_
  intro b n
  obtain ⟨x, m⟩ := Function.ne_iff.mp n
  obtain ⟨c, e, i⟩ := pushforward_obtain m
  exact ⟨c, fun j => i (congrFun j _), e⟩

lemma uniformlyFiniteWeights (r : Reweighting) {w : P → Profile M} (h : UniformlyFiniteWeights w) :
    UniformlyFiniteWeights (fun p => r.pushforward (w p)) := by
  refine (Set.Finite.image r h).subset ?_
  intro b n
  obtain ⟨p, m⟩ := Function.ne_iff.mp n
  obtain ⟨x, k⟩ := Function.ne_iff.mp m
  obtain ⟨c, e, i⟩ := pushforward_obtain k
  exact ⟨c, fun j => i (congrFun (congrFun j _) _), e⟩

variable {m n : ℕ} {S : OpenManifold m} {T : OpenManifold n}
  {w : ℝ → Frame T} {x : S.X}

lemma back_combs (h : Admissible r w) (f : S.X → T.X) (b) :
    MergesWeights (r.slice (fun c => pullFrame S f (w c)) b)
      (pullFrame S f (r.pushforward w b)) := by
  have m := (mergesWeights_slice h b).back' (T := S) f
  have e : (fun c => pullFrame S f (r.slice w b c)) =
      r.slice (fun c => pullFrame S f (w c)) b := by
    funext c
    unfold slice
    split_ifs
    · rfl
    exact pullFrame_zero ..
  rwa [e] at m

lemma back_eq (h : Admissible r w)
    {z : ℝ → Frame S} (k : Admissible r z) {f : S.X → T.X}
    (e : ∀ c, pullFrame S f (w c) = z c) (b) :
    pullFrame S f (r.pushforward w b) = r.pushforward z b := by
  have m := back_combs h (S := S) f b
  rw [funext e] at m
  exact m.eq.trans (mergesWeights_slice k b).eq.symm

lemma back_read (h : Admissible r w) {f : S.X → T.X}
    (n : pullFrame S f (w c) x ≠ 0) :
    pullFrame S f (r.pushforward w (r c)) x = pullFrame S f (w c) x := by
  let z d := pullFrame S f (w d)
  have e : r.slice z (r c) c = _ := ite_eq_left rfl
  rw [(back_combs h (S := S) f _).any x c, e]
  rwa [e]

lemma back_weightedAxis (h : Admissible r w) {x : PortCoordinates} {f : PortCoordinates → T.X}
    (e : ∀ d, pullFrame PortSpace f (w d) x = weightedAxis c d x) (b) :
    pullFrame PortSpace f (r.pushforward w b) x = weightedAxis (r c) b x := by
  rw [(back_combs h (S := PortSpace) f b).only (c := c)]
  · unfold slice
    split_ifs with m
    · dsimp only
      rw [e]
      simp only [weightedAxis, m, ite_true]
    rw [weightedAxis, ite_eq_right m]
  intro d n
  unfold slice
  split_ifs
  · dsimp only
    rw [e, weightedAxis, ite_eq_right (Ne.symm n)]
    rfl
  rfl

end Reweighting

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace Reweighting
variable (r : Reweighting) (s : WeightedTangle.Site M)

abbrev hues (s : WeightedTangle.Site M) := fun c => BoundaryFrame (s.fiber c)

lemma pushed (b) {x} (n : r.pushforward (hues s) b x ≠ 0) :
    BoundaryFrame s.boundary x = r.pushforward (hues s) b x :=
  (r.mergesWeights s.mergesWeights).any x b n

open scoped Classical in
def spots (b : ℝ) : TangleCategory.FramedPoints M.bd where
  sites := s.boundary.boundary.points.sites.filter (fun x => r.pushforward (hues s) b x ≠ 0)
  atSite x h := s.boundary.boundary.points.atSite x (Finset.mem_filter.mp h).1

def boundary (b : ℝ) : WeightedTangle.Boundary M := unphasedBackground M (r.spots s b)

lemma boundary_boundaryFrame (b : ℝ) :
    BoundaryFrame (r.boundary s b) = r.pushforward (hues s) b := by
  classical
  funext x
  change (r.spots s b).w x = _
  unfold TangleCategory.FramedPoints.w
  by_cases n : r.pushforward (hues s) b x = 0
  · rw [dite_eq_right (fun h : x ∈ (r.spots s b).sites => (Finset.mem_filter.mp h).2 n), n]
  rw [← pushed r s b n]
  have m : x ∈ s.boundary.boundary.points.sites := by
    change x ∈ (s.boundary.boundary.points.sites : Set M.bd.X)
    rw [← spot_support]
    change BoundaryFrame s.boundary x ≠ 0
    rwa [pushed r s b n]
  have j : x ∈ (r.spots s b).sites := Finset.mem_filter.mpr ⟨m, n⟩
  erw [dite_eq_left j, BoundaryFrame, TangleCategory.FramedPoints.w, dite_eq_left m]
  rfl

lemma boundary_wide {n} {S : OpenManifold n} {d : Set S.X} {s : S.X → WeightedTangle.Site M}
    (few : ∀ᶠ c in cofinite, ∀ p, hues (s p) c = 0)
    (all : BackgroundFamilyOn S d (fun p => (s p).boundary))
    (cl : ∀ c, BackgroundFamilyOn S d (fun p => (s p).fiber c))
    (b) : BackgroundFamilyOn S d (fun p => r.boundary (s p) b) := by
  obtain ⟨_, K, hK, t⟩ := all.boundary.spots
  apply BackgroundFamilyOn.of_unphased
  change CompactFamily S M.bd d (fun p => BoundaryFrame (r.boundary (s p) b))
  simp only [boundary_boundaryFrame]
  refine ⟨?_, K, hK, fun p hp x hx => t p hp (fun e => hx
    ((r.pushed _ b hx).symm.trans e))⟩
  intro z hz
  obtain ⟨c, f⟩ := (s z.1).mergesWeights.hit z.2
  have F : ∀ᶠ y in fiberNhds d z, ∀ i, i ≠ c → hues (s y.1) i y.2 = 0 := by
    refine eventually_forall_of_cofinite (few.mono fun _ e y _ => congrFun (e y.1) _) fun i => ?_
    by_cases k : i ≠ c
    · exact (((cl i).boundary.spots.1 z hz).off hz
        (fun m => m (f i k))).mono fun _ g _ => not_not.mp g
    exact .of_forall fun _ g => (k g).elim
  have g : RegularFamilyAt S M.bd d (fun p => r.slice (hues (s p)) b c) z := by
    unfold slice
    split_ifs
    · exact (cl c).boundary.spots.1 z hz
    exact regularFamilyAt_zero
  apply g.congr
  filter_upwards [F] with y fy
  exact ((mergesWeights_slice (.inl (s y.1).mergesWeights.disjointWeights) _).only
    (fun i n => by_contradiction fun j => (color_of_slice j).2 (fy i n))).symm

lemma boundary_plot {s : P → WeightedTangle.Site M} (h : SitePlot s) (b) :
    BackgroundPlot (fun p => r.boundary (s p) b) := by
  obtain ⟨x, a⟩ := h.realizable
  have few : ∀ᶠ c in cofinite, ∀ p, hues (s p) c = 0 :=
    a.2.zero.mono fun _ e p => boundaryFrame_blank (e p)
  have cl : ∀ᶠ q in Topology.AffinePlot.cover P.s,
      ∀ c, BackgroundFamily (vec P.E) (fun p => (s (q.i p)).fiber c) :=
    eventually_forall_of_cofinite (a.2.zero.mono fun _ e _ _ _ =>
      (plot_blank (fun _ => e _)).background) h.fiber
  unfold BackgroundPlot
  filter_upwards [h.sig, cl] with q hq cq
  intro l e
  exact r.boundary_wide (few.mono fun _ f _ => f _) (hq l e) (fun i => cq i l e) b

def restrictFiber (b c : ℝ) (X : BinaryFunctor.Both M) : BinaryFunctor.Both M :=
  if r c = b then X else ⟨_, WeightedTangle.emptyTangle M⟩

variable {s}

abbrev tangleFiber (x : ColoredTangle s) (b c : ℝ) := r.restrictFiber b c ⟨_, x.fiber c⟩

lemma tangleFiber_frame (x : ColoredTangle s) (b c) :
    frame (r.tangleFiber x b c).2 = r.slice x.profile b c := by
  let L (p : BinaryFunctor.Both M) := frame p.2
  change L (r.tangleFiber x b c) = _
  unfold tangleFiber restrictFiber slice
  split_ifs <;> rfl

lemma foot (x : ColoredTangle s) (b) :
    MergesWeights (fun c => BoundaryFrame (r.tangleFiber x b c).1)
      (BoundaryFrame (r.boundary s b)) := by
  rw [boundary_boundaryFrame]
  have e : (fun c => BoundaryFrame (r.tangleFiber x b c).1) = r.slice (hues s) b := by
    funext c
    unfold tangleFiber restrictFiber slice
    split_ifs
    · rfl
    exact emptyTangle_boundaryFrame M
  rw [e]
  exact mergesWeights_slice (.inl s.mergesWeights.disjointWeights) _

lemma wire (x : ColoredTangle s) (a : Admissible r x.profile) (b) :
    MergesWeights (fun c => frame (r.tangleFiber x b c).2) (r.pushforward x.profile b) := by
  rw [funext (r.tangleFiber_frame x b)]
  exact mergesWeights_slice a _

lemma cuts (x : ColoredTangle s) (b c) (e : x.profile c = 0) :
    frame (r.tangleFiber x b c).2 = 0 := by
  simp only [tangleFiber_frame, slice, e, ite_self]

def act (x : ColoredTangle s) (a : Admissible r x.profile) (b) : DecoratedTangle (r.boundary s b) :=
  aggregateAct (r.foot x b) (fun c => (r.tangleFiber x b c).2)
    ((eventually_zero x.finiteWeights).mono fun c => r.cuts x b c)
    (r.wire x a b)

lemma act_plot {s : P → WeightedTangle.Site M} (h : SitePlot s)
    {x : ∀ p, ColoredTangle (s p)} (v : ColoredTanglePlot x) (a : ∀ p, Admissible r (x p).profile)
    (b) : DecoratedTanglePlot (fun p => r.act (x p) (a p) b) := by
  refine aggregatePlot (r.boundary_plot h b) (fun p => r.foot (x p) b)
    (a := fun p c => (r.tangleFiber (x p) b c).2) ?_ ?_ (fun p => r.wire (x p) (a p) b)
  · intro c
    let IsPP (v : P → BinaryFunctor.Both M) := DecoratedTanglePlot (fun p => (v p).2)
    change IsPP (fun p => r.tangleFiber (x p) b c)
    unfold tangleFiber restrictFiber
    split_ifs
    · exact v.1 c
    exact .const _
  exact v.2.zero.mono fun _ e => funext fun p => r.cuts _ b _ (e p)

def port (u : Port M) : Port M :=
  ⟨r u.weight, fun e => u.ne ((r.zero _).mp e), u.chart, u.out, u.pos⟩

def site (s : WeightedTangle.Site M) : WeightedTangle.Site M where
  boundary := s.boundary
  fiber := r.boundary s
  mergesWeights := by simp only [boundary_boundaryFrame]; exact r.mergesWeights s.mergesWeights
  count := s.count
  port i := r.port (s.port i)
  injective_center := s.injective_center
  marked i := by
    rw [boundary_boundaryFrame]
    refine (back_read (.inl s.mergesWeights.disjointWeights) ?_).trans (s.marked i)
    erw [s.marked i]
    obtain ⟨x, n⟩ := exists_ne (0 : Plane)
    exact fun e => n (DFunLike.congr_fun e x)
  covers b n x k := by
    rw [boundary_boundaryFrame] at k
    obtain ⟨c, rfl, u⟩ := pushforward_obtain k
    obtain ⟨i, g, v⟩ := s.covers c (fun e => n ((r.zero _).mpr e)) x u
    exact ⟨i, congrArg r g, v⟩
  realizable := by
    let x := s.exists_regularTangle.some
    exact ⟨r.act _ (.inl x.disjointWeights), r.disjointWeights x.disjointWeights,
        r.finiteWeights x.finiteWeights⟩

def coloredTangle (x : ColoredTangle s) (a : Admissible r x.profile) : ColoredTangle (r.site s) :=
  ⟨r.act x a, r.finiteWeights x.finiteWeights⟩

def regularTangle (x : RegularTangle s) : RegularTangle (r.site s) :=
  ⟨r.coloredTangle _ (.inl x.disjointWeights), r.disjointWeights x.disjointWeights⟩

lemma all (x : RegularTangle s) : (r.regularTangle x).all = x.all :=
  frame_ext <| (r.regularTangle x).mergesWeights.eq.trans (r.mergesWeights x.mergesWeights).eq.symm

lemma coloredTangle_plot {s : P → WeightedTangle.Site M} (h : SitePlot s)
    {x : ∀ p, ColoredTangle (s p)} (v : ColoredTanglePlot x) (a : ∀ p, Admissible r (x p).profile) :
    ColoredTanglePlot (fun p => r.coloredTangle _ (a p)) :=
  ⟨r.act_plot h v a, r.uniformlyFiniteWeights v.2⟩

lemma regularTangle_plot {s : P → WeightedTangle.Site M} (h : SitePlot s)
    {x : ∀ p, RegularTangle (s p)} (v : RegularTanglePlot x) :
    RegularTanglePlot (fun p => r.regularTangle (x p)) :=
  r.coloredTangle_plot h v _

lemma site_plot {s : P → WeightedTangle.Site M} (h : SitePlot s) :
    SitePlot (fun p => r.site (s p)) where
  sig := h.sig
  realizable := by
    obtain ⟨_, v⟩ := h.realizable
    exact ⟨_, r.regularTangle_plot h v⟩
  count := h.count
  port i n :=
    let v := h.port i n
    ⟨fun p q => ⟨congrArg r (v.1 p q).1, (v.1 p q).2⟩, v.2⟩

end Reweighting

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace Reweighting

variable [Finite I] (r : Reweighting) {s : WeightedTangle.Site M}
  {t : ∀ i, WeightedTangle.Site (L i)}

section
variable (A : ColoredOp t s) (m : Admissible r A.profile)
variable (x : ∀ i, RegularTangle (t i))

lemma filled (m : Admissible r A.profile) (x : ∀ i, RegularTangle (t i)) :
    Admissible r (A.regularOp (fun i => (x i).toColoredTangle)).profile :=
  Or.imp_left (fun h => A.disjointWeights _ h (fun i => (x i).disjointWeights)) m

def sample : Sample (fun i => r.site (t i)) (r.site s) where
  e := A.placements
  disjoint_ranges := A.placements_eq 0 ▸ (A.fiber 0).disjoint_ranges
  nondegenerateInputs := A.nondegenerateInputs
  x i := (r.regularTangle (x i)).toColoredTangle
  z := r.coloredTangle _ (r.filled A m x)
  read i := Reweighting.back_eq (r.filled A m x) (.inl (x i).disjointWeights) (A.see i _)

lemma sample_w : (r.sample A m x).coloredOp.profile = r.pushforward A.profile := by
  funext b z
  by_cases h : z ∈ Exterior A.placements
  · change (Exterior A.placements).indicator (r.pushforward _ b) z = _
    rw [indicator_of_mem h]
    exact pushforward_point (fun d => A.exterior _ d h) (r.filled A m x) m b
  rw [(r.sample A m x).coloredOp.erased b h]
  exact (by_contradiction fun n => (pushforward_obtain n).elim (fun _ k => k.2 (A.erased _ h))).symm

end

def coloredOp (A : ColoredOp t s) (m : Admissible r A.profile) :
    ColoredOp (fun i => r.site (t i)) (r.site s) :=
  let S := r.sample A m (fun i => (t i).exists_regularTangle.some)
  { S.coloredOp with
    profile := r.pushforward A.profile
    finiteWeights := r.finiteWeights A.finiteWeights
    out := fun b x => (S.coloredOp.out b x).trans (congrFun (sample_w ..) b) }

lemma coloredOp_fill (A : ColoredOp t s) (m : Admissible r A.profile)
    (x : ∀ i, RegularTangle (t i)) :
    (r.coloredOp A m).regularOp (fun i => (r.regularTangle (x i)).toColoredTangle) =
      r.coloredTangle _ (r.filled A m x) := by
  rw [show r.coloredOp A m = (r.sample A m x).coloredOp from
    ColoredOp.ext (fun _ => rfl) (sample_w ..).symm]
  exact (r.sample A m x).hit

section clearing
variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
variable {A : ∀ p, ColoredOp (t p) (s p)} (m : ∀ p, Admissible r (A p).profile) {p : P}

lemma runs {u} (h : IsPortSection s u) :
    IsPortSection (fun p => r.site (s p)) (fun p => r.port (u p)) := by
  obtain ⟨i, a, b⟩ := h
  exact ⟨i, a, fun p => congrArg r.port (b p)⟩

lemma unrun {u} (h : IsPortSection (fun p => r.site (s p)) u) :
    ∃ v, IsPortSection s v ∧ u = fun p => r.port (v p) := by
  obtain ⟨i, a, b⟩ := h
  exact ⟨_, ⟨i, a, fun _ => rfl⟩, funext b⟩

lemma carries_reweighting {i u v} (h : carries A p i u v) :
    carries (fun p => r.coloredOp _ (m p)) p i (fun p => r.port (u p))
      (fun p => r.port (v p)) :=
  ⟨congrArg r h.1, h.2⟩

lemma atInput {f c b i u} (h : AtInput A p f c b i u) :
    AtInput (fun p => r.coloredOp _ (m p)) p f (r c) b i (fun p => r.port (u p)) :=
  ⟨congrArg r h.1, h.2⟩

lemma seam {f c} (h : Seam A p f c) :
    Seam (fun p => r.coloredOp _ (m p)) p f (r c) where
  plot := h.plot
  localDiffeoAt := h.localDiffeoAt
  cut := h.cut
  through := h.through.mono fun y k b => back_weightedAxis (m y.1) (k b)
  sides b := by
    rcases h.sides b with k | ⟨_,_,a,d⟩
    · exact .inl k
    · exact .inr ⟨_, _, r.runs a, r.atInput m d⟩

lemma clear (h : MatchedPorts A p) : MatchedPorts (fun p => r.coloredOp _ (m p)) p where
  input i _ u := by
    obtain ⟨_, k, rfl⟩ := r.unrun u
    rcases h.input i _ k with ⟨_,a,d⟩ | ⟨_,a,d⟩
    · exact .inl ⟨_, r.runs a, r.carries_reweighting m d⟩
    · exact .inr ⟨_, r.seam m a, r.atInput m d⟩
  output _ u := by
    obtain ⟨_, k, rfl⟩ := r.unrun u
    rcases h.output _ k with j | ⟨_,_,a,d⟩
    · exact .inl j
    · exact .inr ⟨_, _, r.runs a, r.carries_reweighting m d⟩
  free_or_seam b x n hx := by
    obtain ⟨c, rfl, i⟩ := pushforward_obtain hx
    rcases h.free_or_seam c x (fun e => n ((r.zero _).mpr e)) i with j | ⟨_,a,d⟩
    · exact .inl j
    · exact .inr ⟨_, r.seam m a, d⟩

lemma coloredOp_plot (h : ColoredOpPlot A) : ColoredOpPlot (fun p => r.coloredOp _ (m p)) := by
  choose x v using fun i => (h.dom i).realizable
  refine ColoredOpPlot.seed (fun i => r.site_plot (h.dom i)) (r.site_plot h.cod) h.place
    (fun p i => (r.regularTangle (x i p)).toColoredTangle)
    (fun i => r.regularTangle_plot (h.dom i) (v i)) ?_
    (fun p => r.clear m (h.clear p))
  simp_rw [coloredOp_fill _ _ _ (fun i => x i _)]
  exact r.coloredTangle_plot h.cod (h.regularOp v) _

end clearing

def admissibleOp (A : AdmissibleOp t s) (m : Admissible r A.profile) :
    AdmissibleOp (fun i => r.site (t i)) (r.site s) :=
  ⟨r.coloredOp A.toColoredOp m, r.clear (fun _ => m) A.clear⟩

def regularOp (A : RegularOp t s) : RegularOp (fun i => r.site (t i)) (r.site s) :=
  ⟨r.admissibleOp A.toAdmissibleOp (.inl A.disjointWeights), r.disjointWeights A.disjointWeights⟩

lemma admissibleOp_plot {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {A : ∀ p, AdmissibleOp (t p) (s p)} (h : AdmissibleOpPlot A)
    (m : ∀ p, Admissible r (A p).profile) : AdmissibleOpPlot (fun p => r.admissibleOp (A p)
        (m p)) :=
  r.coloredOp_plot m h

lemma regularOp_plot {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {A : ∀ p, RegularOp (t p) (s p)} (h : RegularOpPlot A) :
    RegularOpPlot (fun p => r.regularOp (A p)) :=
  r.coloredOp_plot _ h

lemma fill (A : RegularOp t s) (x : ∀ i, RegularTangle (t i)) :
    (r.regularOp A).filled (fun i => r.regularTangle (x i)) = r.regularTangle (A.filled x) :=
  RegularTangle.by_w <| congrArg ColoredTangle.profile (r.coloredOp_fill A.toColoredOp _ x)

lemma pack (A : RegularOp t s) : (r.regularOp A).pack = A.pack := by
  let x i := (t i).exists_regularTangle.some
  refine Insertion.insertionSample_ext rfl (fun i => (r.regularTangle (x i)).all) ?_
  rw [RegularOp.pack_act, fill, r.all]
  simp_rw [r.all, RegularOp.pack_act]

lemma regularOp_var [Subsingleton I] (t : ∀ i, WeightedTangle.Site (L i)) (i : I) :
    r.regularOp (.var t i) = RegularOp.var _ i := by
  refine RegularOp.ext (AdmissibleOp.ext (ColoredOp.ext (fun j => ?_) (r.pushforward_zero)))
  obtain rfl : i = j := Subsingleton.elim ..
  exact funext fun x => (var_eq (t := t) i x).trans
    (var_eq (t := fun i => r.site (t i)) i x).symm

lemma regularOp_graft
    {J : I → Type} [∀ i, Finite (J i)]
    {K : Type} [Finite K] {R : K → Manifold.Collars.CollaredPiece 2} {k : ∀ i, J i → K}
    (A : RegularOp t s) (u : ∀ z, WeightedTangle.Site (R z)) (h : InputPartition k)
    (B : ∀ i, RegularOp (fun j => u (k i j)) (t i)) :
    r.regularOp (A.graft u h B) =
      (r.regularOp A).graft (fun z => r.site (u z)) h (fun i => r.regularOp (B i)) := by
  refine RegularOp.ext (AdmissibleOp.ext (ColoredOp.ext ?_ ?_))
  · intro z
    obtain ⟨⟨i, j⟩, rfl⟩ := h.2 z
    exact funext fun x => (A.nested u h _ i j x).trans
      ((r.regularOp A).nested (fun z => r.site (u z)) h
        (fun i => (r.regularOp (B i)).toColoredOp) i j x).symm
  · refine ColoredOp.Paste.unique (r.regularOp A).toColoredOp _ ?_
    exact ⟨fun b _ n => pushforward_point (fun c => A.pasted_out _ c n)
        (.inl (A.graft u h B).disjointWeights) (.inl A.disjointWeights) b,
      fun i => Reweighting.back_eq (.inl (A.graft u h B).disjointWeights)
        (.inl (B i).disjointWeights) (A.pasted_read _ i)⟩

end Reweighting

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

lemma RegularOp.by_profile {s s' : WeightedTangle.Site M} {t t' : ∀ i, WeightedTangle.Site (L i)}
    {A : RegularOp t s} {B : RegularOp t' s'} (h : s = s') (k : ∀ i, t i = t' i)
    (e : A.placements = B.placements) (w : A.profile = B.profile) : HEq A B := by
  cases h; cases funext k
  exact heq_of_eq <| ext (AdmissibleOp.ext (ColoredOp.ext (fun i => by rw [e]) w))

namespace Reweighting

variable (r k : Reweighting) {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}

lemma site_then (s : WeightedTangle.Site M) :
    k.site (r.site s) = (r.compose k).site s := by
  refine Site.bit_ext rfl (funext fun b => ?_) rfl (fun _ => rfl)
  apply Background.unphased_ext
  apply spot_ext
  change BoundaryFrame (k.boundary (r.site s) b) = BoundaryFrame ((r.compose k).boundary s b)
  have e : hues (r.site s) = r.pushforward (hues s) := funext (r.boundary_boundaryFrame s)
  rw [boundary_boundaryFrame, boundary_boundaryFrame, e,
      pushforward_then _ _ s.mergesWeights.disjointWeights]

lemma regularOp_e [Finite I] (A : RegularOp t s) : (r.regularOp A).placements = A.placements := rfl

lemma regularOp_w [Finite I] (A : RegularOp t s) :
    (r.regularOp A).profile = r.pushforward A.profile := rfl

lemma regularOp_then [Finite I] (A : RegularOp t s) :
    HEq (k.regularOp (r.regularOp A)) ((r.compose k).regularOp A) := by
  refine RegularOp.by_profile (site_then ..) (fun _ => site_then ..) ?_ ?_
  · exact (regularOp_e ..).trans ((regularOp_e ..).trans (regularOp_e ..).symm)
  · rw [regularOp_w, regularOp_w, regularOp_w, pushforward_then _ _ A.disjointWeights]

lemma site_minus (s : WeightedTangle.Site M) :
    r.site s.minus = (r.site s).minus := by
  refine Site.bit_ext rfl (funext fun b => ?_) rfl (fun _ => rfl)
  apply Background.unphased_ext
  apply spot_ext
  exact (r.boundary_boundaryFrame s.minus b).trans (r.boundary_boundaryFrame s b).symm

lemma regularOp_minus [Finite I] (A : RegularOp t s) :
    HEq (r.regularOp A.minus) (r.regularOp A).minus := by
  refine RegularOp.by_profile (site_minus ..) (fun _ => site_minus ..) ?_ ?_
  · exact (regularOp_e ..).trans <| funext fun i =>
      congrArg Manifold.Collars.OrientedEmbedding.neg (congrFun (r.regularOp_e A).symm i)
  · exact (regularOp_w ..).trans (r.regularOp_w A).symm

lemma pushforward_weightZero {X A : Type} [AddCommMonoid A] {w : ℝ → X → A}
    (h : WeightZero w) : r.pushforward w = w := by
  funext b
  rcases eq_or_ne b 0 with rfl|n
  · exact pushforward_center ..
  rw [h b n]
  funext x
  exact by_contradiction fun i =>
    let ⟨c, e, m⟩ := pushforward_obtain i
    m (congrFun (h c (fun u => n (e.symm.trans ((r.zero c).mpr u)))) x)

lemma site_weightZero (s : WeightedTangle.Boundary M) (h : Nonempty (DecoratedTangle s)) :
    r.site (Site.weightZero s h) = Site.weightZero s h := by
  refine Site.bit_ext rfl (funext fun b => ?_) rfl (fun i => Fin.elim0 i)
  apply Background.unphased_ext
  apply spot_ext
  exact (r.boundary_boundaryFrame _ b).trans (congrFun (r.pushforward_weightZero weightZero_hue) b)

end Reweighting

end

end OAI.Geometry.Skein.WeightedTangle
