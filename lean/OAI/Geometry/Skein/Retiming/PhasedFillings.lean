import OAI.Geometry.Skein.Retiming.SupportedClock
import OAI.Geometry.Skein.SeparatingCut.PhasedGluing

/-!
Retiming gives a linear equivalence on phased fillings and commutes with gluing. The map depends
only on the prescribed cut heights.
-/

namespace OAI.Geometry.Skein.Retiming

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph

open Skein Manifold.SupportedIsotopy.RealLine
open SeparatingCut SeparatingCut.Phases

variable {S : Ambient} {a b u v c d : Boundary S} {j : Link S}
  (f p : SupportedClock)

local notation "J" => (f.move S)
namespace SupportedClock
variable (S : Ambient) (x : S.X)

@[simp] lemma pre_height : S.height ((f.move S).f.symm.toFun x) = f.inv.clock (S.height x) := by
  rw [show (f.move S).f.symm.toFun = ((f.inv.move S).f : S.X → S.X) by rw [rev_move]; rfl]
  exact f.inv.height S x

@[simp] lemma pre_height' : S.height ((f.move S).f.symm x) = f.inv.clock (S.height x) :=
  f.pre_height S x

@[simp] lemma pre_core : coreY S.collar ((f.move S).f.symm x) = coreY S.collar x := by
  rw [← f.preserves_collarCoordinate S ((f.move S).f.symm x), Diffeomorph.apply_symm_apply]

lemma mem_collar_target_iff : (f.move S).f x ∈ S.collar.target ↔ x ∈ S.collar.target := by
  rw [S.collar_target, Set.mem_preimage, Set.mem_preimage]; rw [f.height]; exact f.clock_mem_iff _

lemma locally_id_outside (h : x ∉ S.collar.target) : ((f.move S).f : S.X → S.X) =ᶠ[𝓝 x] id := by
  rw [S.collar_target] at h; exact (f.move_isotopicIn _ f.inside).within _ h

private lemma derivative_collarCoordinate (u) (h : u ∈ S.collar.target) :
    MDifferentiableAt (𝓡 4) (𝓡 3) (coreY S.collar) u ∧
    mfderiv (𝓡 4) (𝓡 3) (coreY S.collar) u =
      (ContinuousLinearMap.snd ℝ ℝ (Euclidean 3)).comp (S.collar.symm.tangent u) := by
  have s (z : ℝ × S.Y) : MDifferentiableAt 𝓘(ℝ, ℝ × Euclidean 3) (𝓡 3) Prod.snd z := by
    rw [modelWithCornersSelf_prod]; exact mdifferentiableAt_snd
  have r := OAI.Geometry.Manifold.PartialDiffeomorph.mdifferentiableAt S.collar.symm h
  refine ⟨(s _).comp u r, ?_⟩
  unfold coreY; rw [mfderiv_comp u (s _) r]
  have k := mfderiv_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (x := S.collar.symm u)
  rw [← modelWithCornersSelf_prod] at k
  exact congrArg (fun E : ℝ × Euclidean 3 →L[ℝ] Euclidean 3 => E.comp (S.collar.symm.tangent u))
    (show _ from k)

lemma face_frame (c : Boundary S) :
    (c.frame ((f.move S).f x)).comp ((f.move S).chart.tangent x) = c.frame x := by
  by_cases h : x ∈ S.collar.target
  · have d := f.mem_collar_target_iff S x
    have e := S.collar
    let P := ContinuousLinearMap.snd ℝ ℝ (Euclidean 3)
    have q := mfderiv_comp x (derivative_collarCoordinate S _ (d.2 h)).1
      (OAI.Geometry.Manifold.PartialDiffeomorph.mdifferentiableAt (f.move S).chart (by trivial : x ∈ (f.move S).chart.source))
    have u : coreY S.collar ∘ (f.move S).f = coreY S.collar :=
      funext (preserves_collarCoordinate f S)
    rw [u] at q
    have e1 := (derivative_collarCoordinate S _ h).2
    have e2 := (derivative_collarCoordinate S _ (d.2 h)).2
    change mfderiv _ _ _ x = (mfderiv _ _ _ ((f.move S).f x)).comp ((f.move S).chart.tangent x) at q
    rw [e1, e2] at q
    change (((c.link.sheet.frame (coreY S.collar ((f.move S).f x))).comp P).comp
        (S.collar.symm.tangent _)).comp _ = ((c.link.sheet.frame _).comp P).comp _
    rw [preserves_collarCoordinate]
    ext w : 1; exact congrArg (c.link.sheet.frame _) (DFunLike.congr_fun q.symm w)
  · have g := locally_id_outside f S x h
    rw [g.self_of_nhds, tangent_congr _ (refl AmbientSpace S.X) g, tangent_refl, ContinuousLinearMap.comp_id]; rfl

lemma face_inverse (c : Boundary S) :
    (c.frame ((f.move S).f.symm x)).comp ((f.move S).chart.symm.tangent x) = c.frame x := by
  have e := f.inv.face_frame S x c; rw [rev_move] at e; exact e

end SupportedClock

structure RetimesFace (f : SupportedClock) (a b : Boundary S) : Prop where
  link : a.link = b.link
  time : f.clock a.time = b.time

variable {f p}
namespace RetimesFace
variable (h : RetimesFace f a b)

lemma low : RetimesFace f S.lo S.lo := ⟨rfl, f.fixes_lower⟩

lemma high : RetimesFace f S.hi S.hi := ⟨rfl, f.fixes_upper⟩
include h
lemma rev : RetimesFace f.inv b a := ⟨h.link.symm, by rw [← h.time, SupportedClock.left_inv]⟩

omit h in
lemma ident : RetimesFace SupportedClock.neutral a a := ⟨rfl, rfl⟩

lemma seq (k : RetimesFace p b c) : RetimesFace (p.comp f) a c :=
  ⟨h.link.trans k.link, by rw [SupportedClock.comp_clock, h.time, k.time]⟩
attribute [simp] SupportedClock.left_inv

variable (w : RetimesFace f u v)

lemma comp_frame (x) :
    (a.frame ((J).f.symm x)).comp ((J).chart.symm.tangent x) = b.frame x :=
  (f.face_inverse S _ a).trans (congrFun (Boundary.frame_eq_of_link h.link) x)

lemma height_eq_iff {x : S.X} : S.height ((J).f x) = b.time ↔ S.height x = a.time := by
  rw [SupportedClock.height, ← h.time]; exact f.clock.map.injective.eq_iff

lemma eq_rev {x : S.X} : S.height ((J).f.symm x) = a.time ↔ S.height x = b.time := by
  rw [← h.height_eq_iff, Diffeomorph.apply_symm_apply]
include w
lemma mem_gap_iff {x} : (J).f x ∈ S.gap b.time v.time ↔ x ∈ S.gap a.time u.time := by
  rw [S.mem_gap, S.mem_gap, SupportedClock.height, ← h.time, ← w.time]; exact and_congr f.clock.mono.lt_iff_lt f.clock.mono.lt_iff_lt

lemma gap_rev {x} : (J).f.symm x ∈ S.gap a.time u.time ↔ x ∈ S.gap b.time v.time := by
  rw [← h.mem_gap_iff w, Diffeomorph.apply_symm_apply]

lemma slab {x} : (J).f x ∈ S.slab b.time v.time ↔ x ∈ S.slab a.time u.time := by
  rw [S.mem_slab, S.mem_slab, SupportedClock.height, ← h.time, ← w.time]; exact and_congr f.clock.mono.le_iff_le f.clock.mono.le_iff_le

lemma slab_rev {x} : (J).f.symm x ∈ S.slab a.time u.time ↔ x ∈ S.slab b.time v.time := by
  rw [← h.slab w, Diffeomorph.apply_symm_apply]

lemma exterior_move (l : List (Slot S)) {x} :
    (J).f x ∈ exterior b v (l.map (Slot.push J)) ↔ x ∈ exterior a u l := by
  rw [exterior, push_holes, Set.mem_sdiff, h.slab w,
    (show Injective (J).f from (J).f.injective).mem_set_image]; rfl

lemma exterior_image (l : List (Slot S)) :
    exterior b v (l.map (Slot.push J)) = (J).f '' exterior a u l := by
  ext x; obtain ⟨x, rfl⟩ := (show Surjective (J).f from (J).f.surjective) x
  rw [h.exterior_move w, (show Injective (J).f from (J).f.injective).mem_set_image]

lemma skin_image (l : List (Slot S)) (s : FramedSubmanifold AmbientSpace S.X 2) :
    exteriorSupport b v (l.map (Slot.push J)) (s.pushforward (J).chart) =
      (J).f '' exteriorSupport a u l s := by
  rw [exteriorSupport, exteriorSupport, FramedSubmanifold.pushforward_diff_support,
      h.exterior_image w, image_inter (show Injective (J).f from (J).f.injective)]

omit w in
lemma collared {s : FramedSubmanifold AmbientSpace S.X 2} (e : a.Collared s) :
    b.Collared (s.pushforward (J).chart) := by
  intro x hx
  filter_upwards [(J).f.symm.continuous.continuousAt.eventually
    (e ((J).f.symm x) (h.eq_rev.mpr hx))] with y v
  rw [FramedSubmanifold.pushforward_frame _ _ (by trivial), PositiveDiffeomorph.chart,
      ofDiffeomorph_symm_apply]
  change (s.frame ((J).f.symm _)).comp _ = b.frame y; rw [show s.frame ((J).f.symm y) = _ from v]; exact h.comp_frame y

/-- Retime at the level of representatives. Literally push by ambient move. -/
def retime (F : RelativeFilling a u) : RelativeFilling b v where
  slots := F.slots.map (Slot.push J)
  sheet := F.sheet.pushforward (J).chart
  valid := {
    lt := by rw [← h.time,← w.time]; exact f.clock.mono F.valid.lt
    apart := List.pairwise_map.mpr (F.valid.apart.imp fun {_ _} e => e.push J _ _)
    fits := by
      intro s e; obtain ⟨t, i, rfl⟩ := List.mem_map.mp e
      rw [Slot.Fits, Slot.push_port, pushPort_body]; rintro x ⟨y, d, rfl⟩; exact (h.mem_gap_iff w).mpr (F.valid.fits _ i d)
    matchSlots := fun x i => by obtain ⟨t,j,rfl⟩ := List.mem_map.mp i; exact (F.valid.matchSlots _ j).push ..
    floor := h.collared F.valid.floor
    ceiling := w.collared F.valid.ceiling
    bounded := by rw [h.skin_image w]; exact F.valid.bounded.image (J).f.continuous }

@[simp] lemma slots (F : RelativeFilling a u) :
    (h.retime w F).slots = F.slots.map (Slot.push J) := rfl

lemma frame (F : RelativeFilling a u) (x) :
    (h.retime w F).frame x = (F.frame ((J).f.symm x)).comp ((J).chart.symm.tangent x) :=
      FramedSubmanifold.pushforward_frame _ _ (by trivial)

lemma puncturedRegion_eq_image (F : RelativeFilling a u) :
    (h.retime w F).puncturedSlab = (J).f '' F.puncturedSlab :=
  h.exterior_image w F.slots

lemma mem_ground (F : RelativeFilling a u) {x} :
    (J).f.symm x ∈ F.puncturedSlab ↔ x ∈ (h.retime w F).puncturedSlab := by
  rw [h.puncturedRegion_eq_image w, (J).f.image_eq_preimage_symm, Set.mem_preimage]

variable {m n : Boundary S}

lemma retime_comp (k : RetimesFace p b m) (g : RetimesFace p v n) (F : RelativeFilling a u) :
    (h.seq k).retime (w.seq g) F = k.retime g (h.retime w F) := by
  apply RelativeFilling.ext
  · simp only [slots, SupportedClock.trans_move, List.map_map]; exact congrArg (fun e => F.slots.map e) (funext fun s => s.push_trans _ _)
  change F.sheet.pushforward ((p.comp f).move S).chart = _; rw [SupportedClock.trans_move];
  exact (Diagram.surface_move_diff_comp F.sheet (J).f _).symm

omit h w in
lemma retime_id (F : RelativeFilling a u) : ident.retime ident F = F := by
  apply RelativeFilling.ext
  · simp [show Slot.push (PositiveDiffeomorph.refl S) = id from funext Slot.push_refl]
  · change F.sheet.pushforward (SupportedClock.neutral.move S).chart = _; rw [SupportedClock.neutral_move]; exact F.sheet.pushforward_refl

lemma congr (k : RetimesFace p a b) (g : RetimesFace p u v) (e : ∀ t, f.clock t = p.clock t)
    (F : RelativeFilling a u) :
    h.retime w F = k.retime g F := by
  apply RelativeFilling.ext
  · rw [slots, slots, f.move_same S p e]
  change F.sheet.pushforward (J).chart = F.sheet.pushforward _
  rw [f.move_same]
  exact e

lemma retime_glue (z : RetimesFace f m n) (F : RelativeFilling u m) (G : RelativeFilling a u) :
    h.retime z (F.glue G) = (w.retime z F).glue (h.retime w G) := by
  apply RelativeFilling.ext
  · simp
  apply FramedSubmanifold.ext_frame; funext x
  change (h.retime z (F.glue G)).frame x = ((w.retime z F).glue (h.retime w G)).frame x
  rcases le_total (S.height x) v.time with i|i
  · have g : S.height ((J).f.symm x) ≤ u.time := by
      rw [SupportedClock.pre_height']; exact (f.inv.clock.mono.monotone i).trans w.rev.time.le
    erw [frame, RelativeFilling.glue_right F G g, RelativeFilling.glue_right (w.retime z F)
        (h.retime w G) i, frame]
  have g : u.time ≤ S.height ((J).f.symm x) := by rw [SupportedClock.pre_height']; exact w.rev.time.ge.trans (f.inv.clock.mono.monotone i)
  erw [frame, RelativeFilling.glue_left F G g, RelativeFilling.glue_left (w.retime z F)
      (h.retime w G) i, frame]

end RetimesFace

variable {α : PhasedBoundary a} {β : PhasedBoundary b} {γ : PhasedBoundary u} {δ : PhasedBoundary v}
  {μ : PhasedBoundary c} {ν : PhasedBoundary d}

structure RetimesCut (f : SupportedClock) {a b : Boundary S} (α : PhasedBoundary a)
    (β : PhasedBoundary b) :
    Prop where
  face : RetimesFace f a b
  color : α.f = β.f

namespace RetimesCut

lemma low : RetimesCut f (PhasedBoundary.low S) (PhasedBoundary.low S) := ⟨.low, rfl⟩

lemma high : RetimesCut f (PhasedBoundary.high S) (PhasedBoundary.high S) := ⟨.high, rfl⟩

lemma ident : RetimesCut SupportedClock.neutral α α := ⟨.ident, rfl⟩

variable (h : RetimesCut f α β) (w : RetimesCut f γ δ)
include h
lemma rev : RetimesCut f.inv β α := ⟨h.face.rev, h.color.symm⟩

lemma seq (g : RetimesCut p β μ) : RetimesCut (p.comp f) α μ :=
  ⟨h.face.seq g.face, h.color.trans g.color⟩

lemma phaseFn_comp : α.toCollar ∘ (J).f.symm = β.toCollar := by
  funext x; simp only [PhasedBoundary.toCollar, h.color, Function.comp_apply, SupportedClock.pre_core]

lemma seen (u : S.X → Circle) (e : α.ExtendsNear u) : β.ExtendsNear (u ∘ (J).f.symm) := by
  rw [PhasedBoundary.ExtendsNear, ← h.phaseFn_comp]; intro x i;
  exact ((J).f.symm.continuous.continuousAt.eventually (e _ (h.face.eq_rev.mpr i)))

def retimeFilling (P : PhasedFilling α γ) : PhasedFilling β δ where
  rep := h.face.retime w.face P.rep
  u := P.u ∘ (J).f.symm
  phase := P.phase.pull (fun y _ => show PullsBackFrame (P.rep.sheet.pushforward _) _ _ _ from
    { smooth := (J).f.symm.contMDiff.contMDiffAt
      mem := .of_forall fun _ => P.rep.sheet.mem_pushforward _ (by trivial)
      frame := h.face.frame w.face _ _ }) fun _ i => (h.face.mem_ground w.face _).mpr i
  low := h.seen _ P.low
  high := w.seen _ P.high

include w
lemma retimeFilling_frame (P : PhasedFilling α γ) (x) :
    (h.retimeFilling w P).rep.frame x = (P.rep.frame ((J).f.symm x)).comp
      ((J).chart.symm.tangent x) := h.face.frame w.face _ _

lemma retimeFilling_u (P : PhasedFilling α γ) (x) :
    (h.retimeFilling w P).u x = P.u ((J).f.symm x) := rfl

lemma retimeFilling_order (k : RetimesCut p β μ) (g : RetimesCut p δ ν) (F : PhasedFilling α γ) :
    (h.seq k).retimeFilling (w.seq g) F = k.retimeFilling g (h.retimeFilling w F) := by
  apply PhasedFilling.ext (h.face.retime_comp w.face k.face g.face F.rep)
  funext x; rw [retimeFilling_u, SupportedClock.trans_move]; rfl

lemma retimeFilling_same (k : RetimesCut p α β) (g : RetimesCut p γ δ)
    (e : ∀ t, f.clock t = p.clock t) (F : PhasedFilling α γ) :
    h.retimeFilling w F = k.retimeFilling g F := by
  apply PhasedFilling.ext (h.face.congr w.face k.face g.face e F.rep)
  funext x; rw [retimeFilling_u, retimeFilling_u, f.move_same _ _ e]

omit h w in
lemma retimeFilling_id (F : PhasedFilling α γ) :
    RetimesCut.ident.retimeFilling RetimesCut.ident F = F := by
  apply PhasedFilling.ext (RetimesFace.retime_id F.rep)
  funext x; rw [retimeFilling_u, SupportedClock.neutral_move]; rfl

lemma retimeFilling_glue (z : RetimesCut f μ ν) (F : PhasedFilling γ μ) (G : PhasedFilling α γ) :
    h.retimeFilling z (F.glue G) = (w.retimeFilling z F).glue (h.retimeFilling w G) := by
  apply PhasedFilling.ext (h.face.retime_glue w.face z.face _ _)
  funext x
  rcases le_total (S.height x) v.time with i|i
  · have g : S.height ((J).f.symm x) ≤ u.time := by
      rw [SupportedClock.pre_height']; exact (f.inv.clock.mono.monotone i).trans w.face.rev.time.le
    rw [retimeFilling_u, PhasedFilling.glue_right F G g, PhasedFilling.glue_right _ _ i,
        retimeFilling_u]
  have g : u.time ≤ S.height ((J).f.symm x) := by rw [SupportedClock.pre_height']; exact w.face.rev.time.ge.trans (f.inv.clock.mono.monotone i)
  rw [retimeFilling_u, PhasedFilling.glue_left F G g, PhasedFilling.glue_left _ _ i,
      retimeFilling_u]

end RetimesCut

end

end OAI.Geometry.Skein.Retiming

namespace OAI.Geometry.Skein.Retiming

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut
variable {S : Ambient} {a b u v c d : Boundary S} {f p : SupportedClock}

local notation "J" => (f.move S)
namespace RetimesFace
open SeparatingCut.RelativeFilling
variable (h : RetimesFace f a b) (s : RetimesFace f u v) {F G K : RelativeFilling a u}
    {A B : ℂ}

local notation "ret" => retime h s
include h s

lemma reparametrization (e : F.Reparam G) : (ret F).Reparam (ret G) := by
  refine ⟨List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
        (e.slots.imp fun _ _ p => Slot.Reparam.push _ p)), ?_⟩
  intro x hx; rw [RetimesFace.frame, RetimesFace.frame, e.frame ((h.mem_ground s F).2 hx)]

private lemma frames_eqOn (w : EqOn F.frame G.frame (S.slab a.time u.time)) :
    EqOn (ret F).frame (ret G).frame (S.slab b.time v.time) := by
  intro x hx; rw [RetimesFace.frame, RetimesFace.frame, w ((h.slab_rev s).2 hx)]

def linearCombination (e : LinearAt A B F G K) : LinearAt A B (ret F) (ret G) (ret K) := {
  l := e.l.map (Slot.push J)
  r := e.r.map (Slot.push J)
  port := pushPort J e.port
  link := e.link
  deg := e.deg
  x := e.x
  y := e.y
  first := by simp [e.first,Slot.push]
  second := by simp [e.second,Slot.push]
  third := by simp [e.third,Slot.push]
  fg := h.frames_eqOn s e.fg
  fk := h.frames_eqOn s e.fk }

def swap (e : SwapAt F G) : SwapAt (ret F) (ret G) := {
  l := e.l.map (Slot.push J)
  r := e.r.map (Slot.push J)
  s := e.s.push J
  t := e.t.push J
  first := by simp [e.first]
  second := by simp [e.second]
  fg := h.frames_eqOn s e.fg }

def plug (e : PlugAt F G) : PlugAt (ret F) (ret G) where
  l := e.l.map (Slot.push J)
  r := e.r.map (Slot.push J)
  P := {e.P with port := pushPort J e.P.port}
  first := by simp [e.first, Slot.push, Substitution.parent]
  second := by simp [e.second, Substitution.children_push]
  unchange := fun x hx => by
    have q : (J).f.symm x ∉ e.P.port.inside :=
      fun w => hx.2 (show x ∈ _ from (pushPort_inside J e.P.port) ▸ (show x ∈
            (J).f '' e.P.port.inside from
      ⟨_, w, (J).f.apply_symm_apply x⟩))
    rw [RetimesFace.frame, RetimesFace.frame, e.unchange ⟨(h.slab_rev s).2 hx.1, q⟩]
  within := by
    change EqOn (Substitution.insert {e.P with port := pushPort J e.P.port}).frame _ _
    rw [Substitution.insert_push, pushPort_inside]
    rintro _ ⟨x, g, rfl⟩
    rw [FramedSubmanifold.pushforward_frame _ _ (by trivial), RetimesFace.frame,
        show (J).chart.symm ((J).f x) = x from
      (J).f.symm_apply_apply x, Diffeomorph.symm_apply_apply, e.within g]

variable (m : PositiveDiffeomorph S)

omit h s in
def push (f : SupportedClock) (m : PositiveDiffeomorph S) :=
  ((f.move S)).symm.trans m |>.trans (f.move S)

omit h s in
lemma push_square (f : SupportedClock) (m : PositiveDiffeomorph S) :
    m.trans (f.move S) = ((f.move S)).trans (RetimesFace.push f m) := by
  rw [RetimesFace.push, ← PositiveDiffeomorph.trans_assoc, ← PositiveDiffeomorph.trans_assoc,
      PositiveDiffeomorph.trans_symm, PositiveDiffeomorph.refl_trans]

lemma conjugate_supported (r : m.IsotopicIn (S.gap a.time u.time)) :
    (RetimesFace.push f m).IsotopicIn (S.gap b.time v.time) := by
  obtain ⟨γ, e⟩ := r
  refine ⟨Isotopy.conj _ γ _, fun x hx => ?_⟩
  have hy : (J).f.symm x ∉ S.gap a.time u.time := mt (h.gap_rev s).1 hx
  filter_upwards [(J).f.symm.continuous.continuousAt.eventually (e ((J).f.symm x) hy)] with y j
  intro t; change (J).f (γ.step t ((J).f.symm y)) = y; rw [j t, Diffeomorph.apply_symm_apply]

lemma retime_push (M : PositiveDiffeomorph S) (r : m.trans J = (J).trans M) (e w) :
    ret (F.push m e) = (ret F).push M w := by
  apply RelativeFilling.ext
  · rw [slots, push_slots, push_slots, slots, List.map_map, List.map_map]; congr 1
    funext z; rw [comp_apply, comp_apply, ← Slot.push_trans, ← Slot.push_trans, r]
  change (F.sheet.pushforward m.chart).pushforward (J).chart =
    (F.sheet.pushforward (J).chart).pushforward _
  rw [Diagram.surface_move_diff_comp, Diagram.surface_move_diff_comp]; exact congrArg (fun t : PositiveDiffeomorph S => F.sheet.pushforward t.chart) r

end RetimesFace

variable {α : PhasedBoundary a} {β : PhasedBoundary b} {γ : PhasedBoundary u} {δ : PhasedBoundary v}
  {μ : PhasedBoundary c} {ν : PhasedBoundary d}
namespace RetimesCut
variable (h : RetimesCut f α β) (s : RetimesCut f γ δ) {P Q : PhasedFilling α γ}
include h s
lemma shares (e : P.AgreeOnSlab Q) : (h.retimeFilling s P).AgreeOnSlab (h.retimeFilling s Q) :=
  fun _ i => e ((h.face.mem_ground s.face _).2 i)

def phaseChange (e : P.PhaseChange Q) : (h.retimeFilling s P).PhaseChange (h.retimeFilling s Q) := {
  same := congrArg (RetimesFace.retime h.face s.face) e.same
  θ := e.θ ∘ (J).f.symm
  regular := e.regular.comp (J).f.symm.continuous.continuousOn
    (fun _ i => (h.face.mem_ground s.face _).2 i)
  low := fun _ w => (J).f.symm.continuous.continuousAt.eventually (e.low _ (h.face.eq_rev.mpr w))
  high := fun _ w => (J).f.symm.continuous.continuousAt.eventually (e.high _ (s.face.eq_rev.mpr w))
  eq := fun _ v => e.eq ((h.face.mem_ground s.face _).2 v) }

lemma retime_push {m n : PositiveDiffeomorph S} (e p) (r : m.trans J = (J).trans n) :
    h.retimeFilling s (P.push m e) = (h.retimeFilling s P).push n p := by
  apply PhasedFilling.ext; exact RetimesFace.retime_push h.face s.face m n r e p
  funext x; exact congrArg (fun t : PositiveDiffeomorph S => P.u (t.f.symm x)) r

theorem respectsRetimeFilling :
    PhasedFilling.Respects (fun P : PhasedFilling α γ => (h.retimeFilling s P).cls) := by
  constructor
  · intro r t F G K e y z; exact PhasedFilling.cls_linear (F := h.retimeFilling s F) (G := h.retimeFilling s G) (K := h.retimeFilling s K) (h.face.linearCombination s.face e) (h.shares s y) (h.shares s z)
  · intro F G e y; exact PhasedFilling.cls_swap (F := h.retimeFilling s F) (G := h.retimeFilling s G) (h.face.swap s.face e) (h.shares s y)
  · intro F G e y; exact PhasedFilling.cls_reparam (F := h.retimeFilling s F) (G := h.retimeFilling s G) (h.face.reparametrization s.face e) (h.shares s y)
  · intro F G e y; exact PhasedFilling.cls_plug (F := h.retimeFilling s F) (G := h.retimeFilling s G) (h.face.plug s.face e) (h.shares s y)
  · intro F m e
    let j := h.face.conjugate_supported s.face m e
    exact (PhasedFilling.cls_move (h.retimeFilling s F) _ j).trans (congrArg PhasedFilling.cls
        (h.retime_push (P := F) s e.within j.within (RetimesFace.push_square f m)).symm)
  intro F G t; exact PhasedFilling.cls_phaseChange (h.phaseChange s t)

def adjust : PhasedModule α γ →ₗ[ℂ] PhasedModule β δ :=
  PhasedModule.lift (h.respectsRetimeFilling s)

@[simp] lemma adjust_cls (F : PhasedFilling α γ) : h.adjust s F.cls = (h.retimeFilling s F).cls :=
  PhasedModule.lift_cls ..

lemma adjust_order (k : RetimesCut p β μ) (j : RetimesCut p δ ν) :
    (k.adjust j).comp (h.adjust s) = (h.seq k).adjust (s.seq j) := by
  apply PhasedModule.linear_ext; intro i; rw [LinearMap.comp_apply, adjust_cls, adjust_cls, adjust_cls, retimeFilling_order]

omit h s in
lemma adjust_id (x : PhasedModule α γ) : RetimesCut.ident.adjust RetimesCut.ident x = x := by
  induction x using PhasedModule.induction <;> simp [*, retimeFilling_id]

lemma clock_eq (t : RetimesCut p α β) (j : RetimesCut p γ δ) (e : ∀ x, f.clock x = p.clock x) :
    h.adjust s = t.adjust j := PhasedModule.linear_ext fun i => by rw [adjust_cls,adjust_cls,h.retimeFilling_same s _ _ e]

lemma undo_adjust (x : PhasedModule α γ) : h.rev.adjust s.rev (h.adjust s x) = x := by
  rw [← LinearMap.comp_apply, adjust_order, clock_eq _ _ RetimesCut.ident RetimesCut.ident (by intro; simp), adjust_id]

lemma adjust_undo (x : PhasedModule β δ) : h.adjust s (h.rev.adjust s.rev x) = x := by
  rw [← LinearMap.comp_apply, adjust_order, clock_eq _ _ RetimesCut.ident RetimesCut.ident (by intro; simp), adjust_id]

def linearEquiv : PhasedModule α γ ≃ₗ[ℂ] PhasedModule β δ :=
  LinearEquiv.ofLinearMap (h.adjust s) (h.rev.adjust s.rev)
  (LinearMap.ext (h.adjust_undo s ·)) (LinearMap.ext (h.undo_adjust s ·))

lemma glue (k : RetimesCut f μ ν) (x : PhasedModule α γ) (y : PhasedModule γ μ) :
    h.adjust k (gluePhased y x) = gluePhased (s.adjust k y) (h.adjust s x) := by
  induction x using PhasedModule.induction with
  | gen => induction y using PhasedModule.induction <;> solve | simp [*, -adjust_cls] | simp [*,retimeFilling_glue h s k]
  | _ => simp [*]

end RetimesCut

end

end OAI.Geometry.Skein.Retiming

namespace OAI.Geometry.Skein.Retiming

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut
variable {S : Ambient} {a b u v c d : Boundary S} {f p : SupportedClock}
   {α : PhasedBoundary a} {β : PhasedBoundary b} {γ : PhasedBoundary u} {δ : PhasedBoundary v}
     {P Q : PhasedFilling α β}

namespace SupportedClock
variable (S : Ambient) (p f)

lemma same_inv (I : Set ℝ) (h : EqOn p.clock f.clock I) :
    EqOn p.inv.clock f.inv.clock (p.clock '' I) := by
  rintro _ ⟨x, u, rfl⟩
  nth_rw 2 [h u]
  rw [SupportedClock.left_inv, SupportedClock.left_inv]

lemma same_interval {l u : ℝ} (h : EqOn p.clock f.clock (Icc l u)) :
    EqOn p.inv.clock f.inv.clock (Icc (p.clock l) (p.clock u)) := by
  apply (same_inv f p _ h).mono
  intro x t
  use p.inv.clock x; exact ⟨⟨p.left_inv l ▸ p.inv.clock.mono.monotone t.1, p.left_inv u ▸ p.inv.clock.mono.monotone t.2⟩, p.right_inv _⟩

lemma maps_agree {l u : ℝ} (h : EqOn p.clock f.clock (Icc l u))
    {x} (e : x ∈ S.gap l u) :
   ((p.move S).f : S.X → S.X) =ᶠ[𝓝 x] (f.move S).f :=
  f.move_germ _ _ (h.mono Ioo_subset_Icc_self) isOpen_Ioo e

lemma inv_agree {l u : ℝ} (h : EqOn p.clock f.clock (Icc l u))
    {x} (e : x ∈ S.gap (p.clock l) (p.clock u)) :
    ((p.move S).f.symm : S.X → S.X) =ᶠ[𝓝 x] (f.move S).f.symm := by
  have g := maps_agree f.inv p.inv S (same_interval f p h) e
  rw [rev_move, rev_move] at g; exact g

end SupportedClock

structure ProductAtHeight (P : PhasedFilling α β) (γ : PhasedBoundary u) (t : ℝ) : Prop where
  frame (x : S.X) : S.height x = t → P.rep.frame x = u.frame x
  color (x : S.X) : S.height x = t → P.u x = γ.toCollar x
  void : ∀ x ∈ bodies P.rep.slots, S.height x ≠ t

lemma locally_product (e : u.Collared P.rep.sheet) (t : γ.ExtendsNear P.u)
    (g : ∀ x ∈ bodies P.rep.slots, S.height x ≠ u.time) :
    ∀ᶠ r in 𝓝 u.time, ProductAtHeight P γ r := by
  have z := Ambient.over_near (P := fun x => x ∉ bodies P.rep.slots) fun x d =>
    (bodies_closed _).isOpen_compl.mem_nhds (show x ∈ _ from (show x ∉ _ from fun j => g _ j d))
  filter_upwards [z, Ambient.over_near (P := fun x => P.u x = γ.toCollar x) t,
    Ambient.over_near (P := fun x => P.rep.frame x = u.frame x) e] with r h j k
  exact ⟨k, j, fun x t e => h x e t⟩

lemma product_near_start (P : PhasedFilling α β) : ∀ᶠ r in 𝓝 a.time, ProductAtHeight P α r :=
  locally_product P.rep.valid.floor P.low (fun _ i => (P.rep.valid.bodies_subset i).1.ne')

lemma product_near_end (P : PhasedFilling α β) : ∀ᶠ r in 𝓝 b.time, ProductAtHeight P β r :=
  locally_product P.rep.valid.ceiling P.high (fun _ i => (P.rep.valid.bodies_subset i).2.ne)

lemma lower_product_interval (P : PhasedFilling α β) {l} (h : a.time < l) :
    ∃ u, a.time < u ∧ u < l ∧ ∀ t ∈ Icc a.time u, ProductAtHeight P α t := by
  obtain ⟨r,u,m,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp (product_near_start P : {t | ProductAtHeight P α t} ∈ _)
  obtain ⟨j, e, y⟩ := exists_between (lt_min h m.2)
  exact ⟨j, e, (lt_min_iff.mp y).1, fun t h => k (Icc_subset_Ioo m.1 (lt_min_iff.mp y).2 h)⟩

lemma upper_product_interval (P : PhasedFilling α β) {l} (h : l < b.time) :
    ∃ u, u < b.time ∧ l < u ∧ ∀ t ∈ Icc u b.time, ProductAtHeight P β t := by
  obtain ⟨r,u,m,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp (product_near_end P : {t | ProductAtHeight P β t} ∈ _)
  obtain ⟨j, e, y⟩ := exists_between (max_lt h m.1)
  exact ⟨j, y, (max_lt_iff.mp e).1, fun t h => k (Icc_subset_Ioo (max_lt_iff.mp e).2 m.2 h)⟩

lemma lower_body_lt {l} (k : ∀ t ∈ Icc a.time l, ProductAtHeight P α t)
    (x : S.X) (h : x ∈ bodies P.rep.slots) : l < S.height x :=
  lt_of_not_ge fun z => (k _ ⟨(P.rep.valid.bodies_subset h).1.le, z⟩).void x h rfl

lemma upper_body_gt {l} (k : ∀ t ∈ Icc l b.time, ProductAtHeight P β t)
    (x : S.X) (h : x ∈ bodies P.rep.slots) : S.height x < l :=
  lt_of_not_ge fun z => (k _ ⟨z, (P.rep.valid.bodies_subset h).2.le⟩).void x h rfl

lemma same_slot (t u : PositiveDiffeomorph S) (l : Slot S)
    (h : ∀ x ∈ l.port.body, (t.f : S.X → S.X) =ᶠ[𝓝 x] u.f) :
    (l.push t).Reparam (l.push u) := by
  refine Slot.reparam_of_same (l.push t) (pushPort u _) ?_
  intro x e; exact (l.port.chart.continuousAt (l.port.disk_subset_source e)).eventually
    (h _ (show _ ∈ l.port.body from ⟨_, e, rfl⟩))

lemma same_slots (t u : PositiveDiffeomorph S) (L : List (Slot S))
    (h : ∀ x ∈ bodies L, (t.f : S.X → S.X) =ᶠ[𝓝 x] u.f) :
    List.Forall₂ Slot.Reparam (L.map (Slot.push t)) (L.map (Slot.push u)) := by
  induction L with
  | nil => exact .nil
  | cons p l ih =>
    exact List.Forall₂.cons (same_slot t u p (fun x e => h _ ((mem_bodies _).2
            ⟨p, List.mem_cons_self, e⟩)))
      (ih (fun x i => h _ (by rw [bodies_cons]; exact Or.inr i)))

lemma fixed_slotL (t : PositiveDiffeomorph S) (L : List (Slot S))
    (h : ∀ x ∈ bodies L, (t.f : S.X → S.X) =ᶠ[𝓝 x] id) :
    List.Forall₂ Slot.Reparam (L.map (Slot.push t)) L := by
  simpa [show Slot.push (PositiveDiffeomorph.refl S) =
      id from funext Slot.push_refl] using same_slots t (PositiveDiffeomorph.refl S) L h

namespace RetimesCut
local notation "J" => (f.move S)
variable (j : RetimesCut f α γ) (k : RetimesCut f β δ)
    {μ : PhasedBoundary c} {ν : PhasedBoundary d}

lemma retimeFilling_hom (i : RetimesCut f μ ν) {x} (g : ProductAtHeight P μ
      (S.height ((J).f.symm x))) :
    (j.retimeFilling k P).rep.frame x = d.frame x ∧ (j.retimeFilling k P).u x = ν.toCollar x := by
  rw [retimeFilling_frame, retimeFilling_u, g.frame _ rfl, i.face.comp_frame, g.color _ rfl]
  exact ⟨rfl, congrFun i.phaseFn_comp x⟩
include j k

lemma agreesOn (z : RetimesCut p α γ) (w : RetimesCut p β δ) (P : PhasedFilling α β) {l m r y}
    (pL : ∀ t ∈ Icc a.time m, ProductAtHeight P α t)
    (pR : ∀ t ∈ Icc r b.time, ProductAtHeight P β t)
    (g : l < m) (e : m ≤ r) (t : r < y) (same : EqOn f.clock p.clock (Icc l y)) :
    (j.retimeFilling k P).cls = (z.retimeFilling w P).cls := by
  have iM := same (⟨g.le, le_trans e t.le⟩ : m ∈ Icc l y)
  have iR := same (⟨le_trans g.le e, t.le⟩ : r ∈ Icc l y)
  have cases_ (x) (hx : x ∈ (j.retimeFilling k P).rep.puncturedSlab) :
      (j.retimeFilling k P).rep.frame x = (z.retimeFilling w P).rep.frame x ∧ (j.retimeFilling k P).u x = (z.retimeFilling w P).u x := by

    by_cases H : S.height x ≤ f.clock m
    · have hm (q : SupportedClock) (i : RetimesCut q α γ) (g : q.clock m = f.clock m) :
          S.height ((q.move S).f.symm x) ∈ Icc a.time m := by
        rw [SupportedClock.pre_height']; exact ⟨i.face.rev.time.ge.trans (q.inv.clock.mono.monotone hx.1.1),
           (q.inv.clock.mono.monotone (show S.height x ≤ q.clock m from g.symm ▸ H)).trans (q.left_inv _).le⟩
      have T := j.retimeFilling_hom k j (x := x) (pL _ (hm f j rfl))
      have U := z.retimeFilling_hom w z (x := x) (pL _ (hm p z iM.symm)); rw [T.1, U.1, T.2, U.2]; trivial
    by_cases h : f.clock r ≤ S.height x
    · have hm (q : SupportedClock) (i : RetimesCut q β δ) (g : q.clock r = f.clock r) :
          S.height ((q.move S).f.symm x) ∈ Icc r b.time := by
        rw [SupportedClock.pre_height']; exact ⟨(q.left_inv _).ge.trans (q.inv.clock.mono.monotone (show q.clock r ≤ S.height x from g.symm ▸ h)),
          (q.inv.clock.mono.monotone hx.1.2).trans i.face.rev.time.le⟩
      have T := j.retimeFilling_hom k k (x := x) (pR _ (hm f k rfl)); have U := z.retimeFilling_hom w w (x := x) (pR _ (hm p w iR.symm))
      rw [T.1, U.1, T.2, U.2]; trivial
    have u : x ∈ S.gap (f.clock l) (f.clock y) :=
      ⟨(f.clock.mono g).trans (lt_of_not_ge H), (lt_of_not_ge h).trans (f.clock.mono t)⟩
    have s := SupportedClock.inv_agree p f S same u
    rw [retimeFilling_frame, retimeFilling_frame, retimeFilling_u, retimeFilling_u, s.self_of_nhds, tangent_congr _ (p.move S).chart.symm s]; trivial
  exact PhasedFilling.cls_reparam (F := j.retimeFilling k P) (G := z.retimeFilling w P)
    ⟨same_slots _ _ _ (fun x h => SupportedClock.maps_agree p f S same (show x ∈ S.gap l y from
      ⟨lt_trans g (lower_body_lt pL x h), lt_trans (upper_body_gt pR x h) t⟩)), fun x k => (cases_ x k).1⟩
    (fun x k => (cases_ x k).2)

omit j k in
lemma cls_eq_of_fixed (i : RetimesCut f α α) (y : RetimesCut f β β) (P : PhasedFilling α β) :
    P.cls = (i.retimeFilling y P).cls := by
  obtain ⟨l, h, d⟩ := exists_between P.rep.valid.lt
  obtain ⟨m, am, ml, pL⟩ := lower_product_interval P h
  obtain ⟨r, rb, lr, pR⟩ := upper_product_interval P d
  obtain ⟨L, aL, Lm⟩ := exists_between am
  obtain ⟨R, rR, Rb⟩ := exists_between rb
  obtain ⟨p, v, s⟩ :=
    f.restrict_support aL Rb (Lm.trans (ml.trans (lr.trans rR))).le i.face.time y.face.time
  let g : RetimesCut p α α := ⟨⟨rfl, v.off left_notMem_Ioo⟩, rfl⟩
  let j : RetimesCut p β β := ⟨⟨rfl, v.off right_notMem_Ioo⟩, rfl⟩
  have hz := p.move_isotopicIn S v
  exact (PhasedFilling.cls_move P (p.move S) (show _ from hz)).trans
    (g.agreesOn j i y P pL pR Lm (ml.trans lr).le rR s)

theorem independent_clock (z : RetimesCut p α γ) (w : RetimesCut p β δ) :
    j.adjust k = z.adjust w := by
  apply PhasedModule.linear_ext; intro P
  apply (z.linearEquiv w).symm.injective
  change z.rev.adjust w.rev (j.adjust k P.cls) = z.rev.adjust w.rev (z.adjust w P.cls)
  rw [← LinearMap.comp_apply, adjust_order, undo_adjust, adjust_cls]
  exact (cls_eq_of_fixed _ _ P).symm

end RetimesCut

end

end OAI.Geometry.Skein.Retiming
