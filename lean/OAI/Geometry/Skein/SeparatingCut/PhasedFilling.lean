import OAI.Geometry.Skein.SeparatingCut.Gluing
import OAI.Geometry.Skein.SeparatingCut.Phase

/-!
A phase on a relative filling is defined on the slab outside the input balls and agrees with chosen
phases near its two boundary links.
-/

/-!
## Closed exterior for the phase test

All true face and slot boundary points have product charts of the right kind.
-/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Phases
variable {S : Ambient} {x : S.X}

lemma holes_near_body {l : List (Slot S)} (d : l.Pairwise Slot.Apart)
    {s} (a : s ∈ l) (b : x ∈ s.port.body) :
    ∀ᶠ y in 𝓝 x, y ∈ holes l ↔ y ∈ s.port.inside := by
  induction l with
  | nil => cases a
  | cons k l ih =>
    obtain ⟨h, g⟩ := List.pairwise_cons.mp d
    rw [holes_cons]
    rcases List.mem_cons.mp a with (rfl | t)
    · have i : x ∈ (bodies l)ᶜ := by
        intro q
        obtain ⟨w, u, j⟩ := (mem_bodies _).mp q
        exact Set.disjoint_left.mp (h _ u) b j
      filter_upwards [(bodies_closed l).isOpen_compl.mem_nhds i] with y m
      exact ⟨fun j => j.resolve_right (mt (@holes_subset S l y) m), Or.inl⟩
    have i : x ∈ k.port.bodyᶜ := fun j => Set.disjoint_left.mp (h s t) j b
    filter_upwards [k.port.body_closed.isOpen_compl.mem_nhds i, ih g t] with y m n
    exact ⟨fun j => n.mp (j.resolve_left (fun u => m (k.port.inside_sub u))), Or.inr ∘ n.mpr⟩

namespace Slot
open RadialCoordinates
variable (s : Slot S)

def portTube : Tube ThreeSphere S.X := radial.trans s.port.chart

variable {p : FramedSubmanifold AmbientSpace S.X 2}

lemma radial_product (m : s.Matches p)
    (e : x ∈ s.port.boundary) : ProductAt s.portTube p s.link.sheet x := by
  obtain ⟨w, u, rfl⟩ := e
  have v : w ≠ 0 := by rintro rfl; simp [unitSphere] at u
  have i := Metric.sphere_subset_closedBall u
  have j : w ∈ radial.target := v
  let z := radial.symm w
  have r : radial z = w := radial.apply_symm_apply j
  have a : z ∈ s.portTube.source :=
    ⟨radial.mem_source j, show radial z ∈ s.port.chart.source from r.symm ▸
        s.port.disk_subset_source i⟩
  have g := radial.continuousAt a.1
  rw [← show s.portTube z = s.port.chart w from congrArg s.port.chart r]
  refine ProductAt.by_source a ?_
  filter_upwards [s.portTube.open_source.mem_nhds a,
    g.eventually (r.symm ▸ m.collar w i v)] with t b k
  intro V
  rw [portTube, tangent_trans _ _ b, trans_apply, ContinuousLinearMap.comp_apply]
  exact (DFunLike.congr_fun k (radial.tangent t V)).trans
    (s.link.cone_frame t.1 t.2 V)

lemma not_inside (tar : x ∈ s.portTube.target) :
    x ∉ s.port.inside ↔ 1 ≤ Real.exp (s.portTube.symm x).1 := by
  let u := s.portTube.symm x
  have t := s.portTube.mem_source tar
  have h : x = s.port.chart (radial u) := (s.portTube.apply_symm_apply tar).symm
  have e : x ∈ s.port.inside ↔ radial u ∈ disk 4 := by
    refine ⟨fun g => ?_, fun g => ⟨_, g, h.symm⟩⟩
    obtain ⟨z, i, k⟩ := g
    have w : z = radial u :=
      s.port.chart.injOn_source (s.port.disk_subset_source (Metric.ball_subset_closedBall i)) t.2 (k.trans h)
    rwa [← w]
  have g : radial u = Real.exp u.1 • (u.2 : AmbientSpace) := rfl
  change _ ↔ 1 ≤ Real.exp u.1
  rw [e, g]
  simp [disk, norm_smul]

end Slot

namespace Boundary

variable (a : Boundary S)

lemma target (v : S.height x = a.time) : x ∈ S.collar.target := by
  rw [S.collar_target, mem_preimage, v]
  apply levels_subset_collarInterval
  rcases a.levels_or_end with b | ⟨b | b,_⟩
  · exact b
  · exact absurd (v.trans b) (S.bounds x).1.ne'
  · exact absurd (v.trans b) (S.bounds x).2.ne

theorem productAt {p} (h : a.Collared p) (v : S.height x = a.time) :
    ProductAt S.collar p a.link.sheet x where
  located := a.target v
  read := (h _ v).mono fun _ i w => DFunLike.congr_fun i w

end Boundary

namespace RelativeFilling

variable {a b : Boundary S} (F : RelativeFilling a b)

/-- Entire closed exterior of this representative. -/
def puncturedSlab := exterior a b F.slots

lemma puncturedSlab_closed : IsClosed F.puncturedSlab := exterior_closed a b F.slots

private lemma normalCompatible_body {s} (g : s ∈ F.slots) (e : x ∈ s.port.body)
    (j : x ∈ F.puncturedSlab) (k : x ∈ F.sheet.support) :
    NormalCompatibleAt F.sheet F.puncturedSlab x := by
  have d : x ∈ s.port.boundary := ((s.port.body_eq ▸ e :
    x ∈ s.port.inside ∪ s.port.boundary).resolve_left fun h => j.2 ((mem_holes _).mpr ⟨s, g, h⟩))
  have h := s.radial_product (F.valid.matchSlots s g) d
  refine h.normalCompatibleAt j k (fun t => 1 ≤ Real.exp t) ?_
  filter_upwards [S.gap_open.mem_nhds (F.valid.fits s g e),
    holes_near_body F.valid.apart g e, s.portTube.open_target.mem_nhds h.located] with y u w r
  exact Iff.trans ⟨fun n m => n.2 (w.mpr m), fun n =>
    ⟨S.gap_subset_slab u, fun m => n (w.mp m)⟩⟩ (s.not_inside r)

theorem normalCompatible_slab : NormalCompatible F.sheet F.puncturedSlab := by
  intro y j k
  by_cases e : y ∈ bodies F.slots
  · obtain ⟨s, h, m⟩ := (mem_bodies _).mp e
    exact F.normalCompatible_body h m j k
  have g : (holes F.slots)ᶜ ∈ 𝓝 y :=
    mem_of_superset ((bodies_closed _).isOpen_compl.mem_nhds e) (compl_subset_compl.mpr (holes_subset _))
  have atFace (f : Boundary S) (h : f.Collared F.sheet) (i : S.height y = f.time) :
      NormalCompatibleAt F.sheet F.puncturedSlab y := by
    have u := f.productAt h i
    refine u.normalCompatibleAt j k (fun t => t ∈ Icc a.time b.time) ?_
    filter_upwards [g, S.collar.open_target.mem_nhds u.located] with z v s
    rw [S.height_symm s]
    exact ⟨fun n => n.1, fun n => ⟨n, v⟩⟩
  rcases j.1.1.lt_or_eq with i | i
  · rcases j.1.2.lt_or_eq with t | t
    · exact normalCompatibleAt_interior k (inter_mem (mem_of_superset
        (S.gap_open.mem_nhds (show y ∈ S.gap a.time b.time from ⟨i, t⟩)) S.gap_subset_slab) g)
    exact atFace _ F.valid.ceiling t
  exact atFace _ F.valid.floor i.symm

end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut

/-! Both at the end faces and on the exterior, use our phase model. -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Phases
variable {S : Ambient} {x : S.X} {a b : Boundary S} (F : RelativeFilling a b) {u v : S.X → Circle}

namespace RelativeFilling

abbrev Phase := PhaseOn F.sheet F.puncturedSlab

lemma puncturedSlab_mono {G : RelativeFilling a b} (h : holes F.slots ⊆ holes G.slots) :
    G.puncturedSlab ⊆ F.puncturedSlab := sdiff_subset_sdiff (by rfl) h

lemma puncturedSlab_eq {G : RelativeFilling a b} (h : holes F.slots = holes G.slots) :
    F.puncturedSlab = G.puncturedSlab :=
  (G.puncturedSlab_mono h.ge).antisymm (F.puncturedSlab_mono h.le)

lemma glue_puncturedSlab {c : Boundary S} (E : RelativeFilling b c) :
    (E.glue F).puncturedSlab = E.puncturedSlab ∪ F.puncturedSlab :=
  glue_exterior E F

variable {F}

lemma transfer {c d : Boundary S} {G : RelativeFilling c d}
    (h : F.Phase u) (i : G.puncturedSlab ⊆ F.puncturedSlab)
      (e : EqOn F.frame G.frame G.puncturedSlab) :
    G.Phase u := (h.mono i).change G.normalCompatible_slab e

lemma normalCompatible_of_eq {p : FramedSubmanifold AmbientSpace S.X 2}
    (e : EqOn F.frame p.frame F.puncturedSlab) :
    NormalCompatible p F.puncturedSlab := by
  intro y a₁ b₁ n m h g
  have e₁ : y ∈ F.sheet.support := by
    rwa [← F.frame_ne, e a₁, p.frame_ne]
  exact F.normalCompatible_slab a₁ e₁ (h.change a₁ e.symm) (g.change a₁ e.symm)

variable {c : Boundary S} {E : RelativeFilling b c}

lemma phaseLeft (h : (E.glue F).Phase u) : E.Phase u :=
  transfer h (glue_puncturedSlab F E ▸ subset_union_left) fun _ g => E.glue_left F g.1.1

lemma phaseRight (h : (E.glue F).Phase u) : F.Phase u :=
  transfer h (glue_puncturedSlab F E ▸ subset_union_right) fun _ g => E.glue_right F g.1.2

-- Combine phases via union.
lemma phaseGlue (h : E.Phase u) (g : F.Phase u) :
    (E.glue F).Phase u := by
  have e : EqOn E.frame (E.glue F).frame E.puncturedSlab :=
    fun _ t => (E.glue_left F t.1.1).symm

  have b' : EqOn F.frame (E.glue F).frame F.puncturedSlab :=
    fun _ t => (E.glue_right F t.1.2).symm
  have i := h.change (E.normalCompatible_of_eq (p := (E.glue F).sheet) e) e
  have j := g.change (F.normalCompatible_of_eq (p := (E.glue F).sheet) b') b'
  unfold Phase; rw [glue_puncturedSlab]
  exact i.union j E.puncturedSlab_closed F.puncturedSlab_closed

end RelativeFilling

/-- Lift (seam datum) for the actual link. -/
@[ext] structure PhasedBoundary (a : Boundary S) where
  f : S.Y → Circle
  phase : PhaseOn a.link.sheet Set.univ f

def PhasedBoundary.low (S : Ambient) : PhasedBoundary S.lo :=
  ⟨1, fun _ _ => PhaseAt.bare id continuousWithinAt_const⟩

def PhasedBoundary.high (S : Ambient) : PhasedBoundary S.hi :=
  ⟨1, fun _ _ => PhaseAt.bare id continuousWithinAt_const⟩

namespace PhasedBoundary

/-- Function for the product. -/
def toCollar (α : PhasedBoundary a) := α.f ∘ coreY S.collar

/-- Literal product near the face including expression of lift on sheet. We use two-sided germs
(any collar-product choice on one side has representatives like this). -/
def ExtendsNear (α : PhasedBoundary a) (u : S.X → Circle) : Prop :=
  ∀ x, S.height x = a.time → u =ᶠ[𝓝 x] α.toCollar

lemma extendsNear_low (u : S.X → Circle) : (low S).ExtendsNear u :=
  fun x e => ((S.bounds x).1.ne' e).elim

lemma extendsNear_high (u : S.X → Circle) : (high S).ExtendsNear u :=
  fun x e => ((S.bounds x).2.ne e).elim

variable {α : PhasedBoundary a}

lemma ExtendsNear.change (h : α.ExtendsNear u)
    (e : ∀ x, S.height x = a.time → u =ᶠ[𝓝 x] v) : α.ExtendsNear v :=
  fun _ t => (e _ t).symm.trans (h _ t)

lemma ExtendsNear.eq (h : α.ExtendsNear u) (g : α.ExtendsNear v) (j : S.height x = a.time) :
    u x = v x := ((h _ j).trans (g _ j).symm).self_of_nhds

end PhasedBoundary

/-- Lifted filling. -/
@[ext] structure PhasedFilling (α : PhasedBoundary a) (β : PhasedBoundary b) where
  rep : RelativeFilling a b
  u : S.X → Circle
  phase : rep.Phase u
  low : α.ExtendsNear u
  high : β.ExtendsNear u

namespace PhasedFilling

variable {α : PhasedBoundary a} {β : PhasedBoundary b}

lemma Phase_push (g : F.Phase u)
    (m : PositiveDiffeomorph S) (h : m.SupportedIn (S.gap a.time b.time)) :
    (F.push m h).Phase (u ∘ m.f.symm) := by
  apply g.pull
  · intro y _
    exact {
      smooth := m.f.symm.contMDiff.contMDiffAt
      mem := .of_forall fun _ => F.sheet.mem_pushforward m.chart (by trivial)
      frame := F.push_frame m h y }
  intro y i
  obtain ⟨w, t, rfl⟩ := (push_exterior m F.slots h ▸ (show y ∈ exterior a b _ from i)
      : y ∈ m.f '' F.puncturedSlab)
  simpa

/-- Push. Precisely pull the phase along inverse. -/
def push (z : PhasedFilling α β) (m : PositiveDiffeomorph S)
    (h : m.SupportedIn (S.gap a.time b.time)) :
    PhasedFilling α β where
  rep := z.rep.push m h
  u := z.u ∘ m.f.symm
  phase := Phase_push _ z.phase m h
  low := z.low.change fun y i =>
    ((h.symm y (fun t => t.1.ne i.symm)).fun_comp z.u).symm
  high := z.high.change fun y i =>
    ((h.symm y (fun t => t.2.ne i)).fun_comp z.u).symm

@[simp] lemma push_rep (z : PhasedFilling α β) (m h) :
    (z.push m h).rep = z.rep.push m h := rfl

/-- Copy to a new underlying representative with literal smaller ground. -/
def copy (z : PhasedFilling α β) (G : RelativeFilling a b)
    (s : G.puncturedSlab ⊆ z.rep.puncturedSlab)
    (e : EqOn z.rep.frame G.frame G.puncturedSlab) :
    PhasedFilling α β :=
  ⟨G, z.u, RelativeFilling.transfer z.phase s e, z.low, z.high⟩

def perm (z : PhasedFilling α β) (l : List (Slot S)) (v : z.rep.slots.Perm l) :
    PhasedFilling α β :=
  z.copy (z.rep.perm l v)
    (z.rep.puncturedSlab_mono (subset_of_eq (by simp [holes, RelativeFilling.perm, v.mem_iff])))
    (fun _ _ => rfl)

end PhasedFilling

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Lifted ordinary laws -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Phases
variable {S : Ambient} {x : S.X}
variable {a b c : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b} {γ : PhasedBoundary c}

namespace PhasedFilling

def AgreeOnSlab (F G : PhasedFilling α β) :=
  EqOn F.u G.u F.rep.puncturedSlab

instance : Std.Refl (@AgreeOnSlab S a b α β) := ⟨fun _ _ _ => rfl⟩

def ZeroNearBoundary (a : Boundary S) (θ : S.X → ℝ) :=
  ∀ x, S.height x = a.time → θ =ᶠ[𝓝 x] 0

lemma zero_near_boundary (a : Boundary S) : ZeroNearBoundary a 0 :=
  fun _ _ => EventuallyEq.rfl

lemma quiet_lo (θ) : ZeroNearBoundary S.lo θ :=
  fun x e => ((S.bounds x).1.ne' e).elim

lemma quiet_hi (θ) : ZeroNearBoundary S.hi θ :=
  fun x e => ((S.bounds x).2.ne e).elim

structure PhaseChange (F G : PhasedFilling α β) where
  same : F.rep = G.rep
  θ : S.X → ℝ
  regular : ContinuousOn θ F.rep.puncturedSlab
  low : ZeroNearBoundary a θ
  high : ZeroNearBoundary b θ
  eq : EqOn ((Circle.exp ∘ θ) * F.u) G.u F.rep.puncturedSlab

abbrev Words (α : PhasedBoundary a) (β : PhasedBoundary b) := PhasedFilling α β →₀ ℂ

def word (F : PhasedFilling α β) : Words α β := Finsupp.single F 1

inductive Law (α : PhasedBoundary a) (β : PhasedBoundary b) : Words α β → Prop where
  | linear {r s : ℂ} {F G K : PhasedFilling α β}
      (h : RelativeFilling.LinearAt r s F.rep G.rep K.rep)
      (e : F.AgreeOnSlab G) (d : F.AgreeOnSlab K) :
    Law α β (word F - (r • word G + s • word K))
  | swap {F G} (h : RelativeFilling.SwapAt (rep F) (rep G))
      (e : F.AgreeOnSlab G) :
    Law α β (word F - h.sign • word G)
  | reparam {F G} (h : RelativeFilling.Reparam (rep F) (rep G))
      (e : F.AgreeOnSlab G) :
    Law α β (word F - word G)
  | plug {F G} (h : RelativeFilling.PlugAt (rep F) (rep G))
      (e : F.AgreeOnSlab G) :
    Law α β (word F - word G)
  | move (F : PhasedFilling α β) (m : PositiveDiffeomorph S) (h : m.IsotopicIn (S.gap a.time b.time)) :
    Law α β (word F - word (F.push m h.within))
  | phaseChange {F G} (h : PhaseChange F G) :
    Law α β (word F - word G)

def relations (α : PhasedBoundary a) (β : PhasedBoundary b) : Submodule ℂ (Words α β) :=
  Submodule.span ℂ {w | Law α β w}

end PhasedFilling

/-- Ordinary relative module with lifts. -/
abbrev PhasedModule (α : PhasedBoundary a) (β : PhasedBoundary b) :=
  PhasedFilling.Words α β ⧸ PhasedFilling.relations α β

namespace PhasedFilling
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

structure Respects (f : PhasedFilling α β → W) : Prop where
  linear {r s F G K} (h : RelativeFilling.LinearAt r s (rep F) (rep G) (rep K)) :
    F.AgreeOnSlab G → F.AgreeOnSlab K → f F = r • f G + s • f K
  swap {F G} (h : RelativeFilling.SwapAt (rep F) (rep G)) :
    F.AgreeOnSlab G → f F = h.sign • f G
  reparam {F G} (h : RelativeFilling.Reparam (rep F) (rep G)) :
    F.AgreeOnSlab G → f F = f G
  plug {F G} (h : RelativeFilling.PlugAt (rep F) (rep G)) :
    F.AgreeOnSlab G → f F = f G
  move (F : PhasedFilling α β) (m : PositiveDiffeomorph S) (h : m.IsotopicIn (S.gap a.time b.time)) :
    f F = f (F.push m h.within)
  phaseChange {F G} (h : PhaseChange F G) :
    f F = f G

def cls (F : PhasedFilling α β) : PhasedModule α β := (PhasedFilling.relations α β).mkQ F.word

private lemma imposed {w} (h : Law α β w) : (PhasedFilling.relations α β).mkQ w = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span h)

lemma respects (α : PhasedBoundary a) (β : PhasedBoundary b) :
    Respects (cls : PhasedFilling α β → _) where
  linear h e d := sub_eq_zero.mp (by simpa [cls] using imposed (.linear h e d))
  swap h e := sub_eq_zero.mp (by simpa [cls] using imposed (.swap h e))
  reparam h e := sub_eq_zero.mp (by simpa [cls] using imposed (.reparam h e))
  plug h e := sub_eq_zero.mp (by simpa [cls] using imposed (.plug h e))
  move F m h := sub_eq_zero.mp (by simpa [cls] using imposed (.move F m h))
  phaseChange h := sub_eq_zero.mp (by simpa [cls] using imposed (.phaseChange h))

variable {r s : ℂ} {F G K : PhasedFilling α β}

lemma cls_linear (h : RelativeFilling.LinearAt r s F.rep G.rep K.rep)
    (e : F.AgreeOnSlab G) (d : F.AgreeOnSlab K) :
    F.cls = r • G.cls + s • K.cls := (respects ..).linear h e d

lemma cls_swap (h : RelativeFilling.SwapAt F.rep G.rep)
    (e : F.AgreeOnSlab G) :
    F.cls = h.sign • G.cls := (respects ..).swap h e

lemma cls_reparam (h : RelativeFilling.Reparam F.rep G.rep)
    (e : F.AgreeOnSlab G) :
    F.cls = G.cls := (respects ..).reparam h e

lemma cls_plug (h : RelativeFilling.PlugAt F.rep G.rep)
    (e : F.AgreeOnSlab G) :
    F.cls = G.cls := (respects ..).plug h e

lemma cls_move (F : PhasedFilling α β) (m : PositiveDiffeomorph S)
    (h : m.IsotopicIn (S.gap a.time b.time)) :
    F.cls = (F.push m h.within).cls := (respects ..).move F m h

lemma cls_phaseChange (h : PhaseChange F G) :
    F.cls = G.cls := (respects ..).phaseChange h

end PhasedFilling

end

end OAI.Geometry.Skein.SeparatingCut

/-! With chosen cut boundary colors. -/

namespace OAI.Geometry.Skein.SeparatingCut.BoundaryLog

open scoped _root_.Manifold _root_.Topology ContDiff
open _root_.Manifold _root_.Topology TopologicalSpace Function Set Filter Metric
noncomputable section

open Manifold.PartialDiffeomorph
open Phases
attribute [local instance] Ambient.chartedCollar Ambient.smoothCollar
variable {S : Ambient}
local notation "C" => S.collar
variable {a b : Boundary S} {l : PhasedBoundary a} {k : PhasedBoundary b} {F G : PhasedFilling l k}
section
variable (F G)

open Classical in
def ratio (x : S.X) : Circle := if x ∈ S.slab a.time b.time then (G.u/F.u) x else 1

end

lemma ratio_eqOn (_H : F.rep.slots=[]) : EqOn (ratio F G) (G.u/F.u) F.rep.puncturedSlab :=
  fun _ h => ite_eq_left h.1

lemma ratio_eventually_one (p : Boundary S) (i : p = a ∨ p = b) (x : S.X)
    (j : S.height x = p.time) :
    ratio F G =ᶠ[𝓝 x] 1 := by
 have e : G.u =ᶠ[𝓝 x] F.u :=
   i.elim (fun h => (G.low x (h ▸ j)).trans (F.low x (h ▸ j)).symm)
     (fun h => (G.high x (h ▸ j)).trans (F.high x (h ▸ j)).symm)
 filter_upwards [e] with y t; unfold ratio; split; simp [t];rfl

lemma continuous_ratio (H : F.rep.slots=[]) (e : F.rep = G.rep) : Continuous (ratio F G) := by
 apply continuous_iff_continuousAt.mpr; intro x
 by_cases v : x ∈ S.slab a.time b.time
 · rcases eq_or_ne (S.height x) a.time with r|r
   · exact continuousAt_const.congr (ratio_eventually_one a (.inl rfl) x r).symm
   rcases eq_or_ne (S.height x) b.time with h|h
   · exact continuousAt_const.congr (ratio_eventually_one b (.inr rfl) x h).symm
   have w : F.rep.puncturedSlab ∈ 𝓝 x := by
     rw [SeparatingCut.RelativeFilling.puncturedSlab, exterior, H, holes_nil, sdiff_empty]; exact mem_of_superset (S.gap_open.mem_nhds (show x ∈ S.gap _ _ from ⟨lt_of_le_of_ne v.1 r.symm, lt_of_le_of_ne v.2 h⟩)) S.gap_subset_slab
   have a : PhaseOn F.rep.sheet F.rep.puncturedSlab G.u := e ▸ G.phase
   exact (((a.ratio F.phase).congr (ratio_eqOn H)) x (mem_of_mem_nhds w)).continuousAt w
 rcases eq_or_ne (1:Circle) 1 with r|r
 · refine (continuousAt_const (y := (1 : Circle))).congr ?_
   filter_upwards [S.slab_closed.isOpen_compl.mem_nhds v] with y p; exact Eq.symm (ite_eq_right p)
 exact (r rfl).elim

lemma eventually_const_of_exp {X : Type*} [TopologicalSpace X] (f : X→ℝ) {x} (h : ContinuousAt f x)
    (w : ∀ᶠ y in 𝓝 x, Circle.exp (f y) = Circle.exp (f x)) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
 let a := f x - Real.pi/2
 let b := f x + Real.pi/2
 have g : f x ∈ Ioo a b := ⟨by dsimp [a]; linarith [Real.pi_pos], by dsimp [b];linarith [Real.pi_pos]⟩
 have p : b-a<2*Real.pi := by dsimp [a,b]; linarith [Real.pi_pos]
 filter_upwards [h.eventually (isOpen_Ioo.mem_nhds g), w] with z i h
 exact Circle.exp_injOn_Icc p (Ioo_subset_Icc_self i) (Ioo_subset_Icc_self g) h

lemma log_eventually_const (K : Boundary S) (i : K = a ∨ K = b) {f : S.X→ℝ} (e : Continuous f)
    (r : ∀ x, ratio F G x = Circle.exp (f x)) {x} (v : S.height x = K.time) : ∀ᶠ y in 𝓝 x,
      f y = f x := by
 refine eventually_const_of_exp f e.continuousAt ?_
 have p := ratio_eventually_one (F:=F) (G:=G) K i x v; exact p.mono fun y (h : ratio F G y=1)=> by rw [←r,←r,h, (show ratio F G x=1 from p.self_of_nhds)]

variable (L : HasCircleLogs (Set.univ : Set S.X)) [ConnectedSpace S.Y]

private def boundaryInclusion (a : Boundary S) (u : S.Y) := S.collar (a.time, u)

lemma log_eq_on_boundary (K : Boundary S) (p : K.time ∈ levels) (i : K = a ∨ K = b)
    {f : S.X→ℝ} (e : Continuous f) (r : ∀ x, ratio F G x = Circle.exp (f x)) (k) (x)
      (v : S.height x = K.time) : f x = f (boundaryInclusion K k) := by
  let g := boundaryInclusion K; have u (j : S.Y) : (K.time, j) ∈ S.collar.source := S.collar_source ▸ levels_subset_collarInterval p
  have h (z : S.Y) : S.height (g z) = K.time := S.collar_height _ (u _)
  have w (z : S.Y) : ContinuousAt g z :=
    (S.collar.continuousAt (u _)).comp (f := fun y => (K.time, y)) (x := z)
      (continuous_const.prodMk continuous_id).continuousAt
  have m : IsLocallyConstant (f ∘ g) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun x => (w x).eventually
      (log_eventually_const _ i e r (h x))
  have j : g (S.collar.symm x).2 = x := by
    have a : x∈ S.collar.target := by rw [S.collar_target,mem_preimage,v]; exact levels_subset_collarInterval p
    apply Eq.trans _ (S.collar.apply_symm_apply a); exact congrArg C (Prod.ext (v.symm.trans ((S.height_symm a).symm)) rfl)
  exact (congrArg f j.symm).trans (m.apply_eq_of_preconnectedSpace ..)

omit [ConnectedSpace S.Y] in
private lemma class_eq_of_log_const (e : F.rep = G.rep) (m : F.rep.slots=[])
    {f : S.X→ℝ} {v : ℝ} (c : Continuous f) (w : ∀ x, ratio F G x = Circle.exp (f x))
      (p : Circle.exp v = 1)
    (H : ∀ x, S.height x = a.time ∨ S.height x = b.time → f x = v) : F.cls = G.cls := by
  let z : S.X→ℝ := fun x => f x-v
  have a' (K : Boundary S) (i : K = a ∨ K = b) : PhasedFilling.ZeroNearBoundary K z :=
    fun x y => (log_eventually_const K i c w y).mono fun u t => by
    unfold z; rw [t, H x (i.elim (fun h => Or.inl (h ▸ y)) (fun h => Or.inr (h ▸ y))), Pi.zero_apply, sub_self]
  refine PhasedFilling.cls_phaseChange ⟨e, z, (c.sub continuous_const).continuousOn,
      a' a (Or.inl rfl), a' b (Or.inr rfl), ?_⟩
  intro x v; change Circle.exp (_ - _) * _ = _; rw [Circle.exp_sub, p, div_one, ← w, ratio_eqOn m v]; simp

include L
omit [ConnectedSpace S.Y] in
private lemma exists_log (m : F.rep.slots=[]) (e : F.rep = G.rep) :
    ∃ f, Continuous f ∧ ∀ x, ratio F G x = Circle.exp (f x) := by
  obtain ⟨f, w, p⟩ := L _ (continuous_ratio m e).continuousOn; exact ⟨f, continuousOn_univ.mp w, fun x => p (Set.mem_univ _)⟩

lemma class_eq_of_eqOn_fiber (e : F.rep = G.rep) (m : F.rep.slots=[]) (i : a.time ∈ levels)
    (j : b.time ∈ levels) (x : S.Y)
    (t : ∀ r ∈ Icc a.time b.time, F.u (C (r, x)) = G.u (C (r, x))) : F.cls = G.cls := by
 obtain ⟨f, c, w⟩ := exists_log L m e
 let X := boundaryInclusion a x; let Y := boundaryInclusion b x
 have g : a.time ≤ b.time := F.rep.valid.lt.le
 let τ (r : Icc a.time b.time) := S.collar (r.val, x)
 have up (r : Icc a.time b.time) : (r.val, x) ∈ S.collar.source :=
   S.collar_source ▸ levels_subset_collarInterval ⟨lt_of_lt_of_le i.1 r.prop.1,
       lt_of_le_of_lt r.prop.2 j.2⟩
 have mark (r : Icc a.time b.time) : S.height (τ r) = r.val := S.collar_height _ (up r)
 have l : Continuous τ :=
   continuous_iff_continuousAt.mpr fun v => ((C).continuousAt (up v)).comp (f := fun r :
       Icc a.time b.time => (r.val, x)) (x := v) (continuous_subtype_val.prodMk
       continuous_const).continuousAt
 have y : S.height X = a.time := mark ⟨_, left_mem_Icc.mpr g⟩
 have L (r : Icc a.time b.time) : Circle.exp (f (τ r)) = 1 := by
   rw [← w, ratio, ite_eq_left (show τ r ∈ _ from (S.mem_slab).mpr (by rw [mark]; exact r.prop)), Pi.div_apply, ← t r.val r.prop, div_self']
 have := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Icc (a := a.time) (b := b.time))
 have q : f X = f Y := by
   let d := f ∘ τ; have h : IsLocallyConstant d := (IsLocallyConstant.iff_eventually_eq _).mpr fun x => eventually_const_of_exp d (c.comp l).continuousAt (.of_forall fun y => (L y).trans (L x).symm)
   exact h.apply_eq_of_preconnectedSpace (⟨_, left_mem_Icc.mpr g⟩) (⟨_, right_mem_Icc.mpr g⟩)
 apply class_eq_of_log_const e m c w (L ⟨_, left_mem_Icc.mpr g⟩)
 rintro z (h|h); exacts [log_eq_on_boundary a i (.inl rfl) c w x z h,(log_eq_on_boundary b j (.inr rfl) c w x z h).trans q.symm]

end

end OAI.Geometry.Skein.SeparatingCut.BoundaryLog
