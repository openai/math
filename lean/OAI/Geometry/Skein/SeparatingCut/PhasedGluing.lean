import OAI.Geometry.Skein.SeparatingCut.Cutting
import OAI.Geometry.Skein.SeparatingCut.PhasedFilling

/-!
Glue phase lifts along a common link. The resulting composition is compatible with the elementary
filling relations and changes by a real-valued phase lift.
-/

/-! ## Maps out of lifted modules -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Phases
variable {S : Ambient} {x : S.X}
variable {a b c : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b} {γ : PhasedBoundary c}

namespace PhasedModule
open PhasedFilling
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

def total (f : PhasedFilling α β → W) : Words α β →ₗ[ℂ] W :=
  Finsupp.linearCombination ℂ f

@[simp] lemma total_word (f : PhasedFilling α β → W) (F : PhasedFilling α β) :
    total f F.word = f F := by simp [total, word]

def lift {f : PhasedFilling α β → W} (h : Respects f) : PhasedModule α β →ₗ[ℂ] W :=
  (PhasedFilling.relations α β).liftQ (total f) (Submodule.span_le.mpr <| by
    intro w hw
    change total f w = 0
    cases hw with
    | linear i e j => simp [h.linear i e j]
    | swap i e => simp [h.swap i e]
    | reparam i e => simp [h.reparam i e]
    | plug i e => simp [h.plug i e]
    | move F m e => simp only [map_sub,total_word]; exact sub_eq_zero.mpr (h.move F m e)
    | phaseChange i => simp [h.phaseChange i])

@[simp] lemma lift_cls {f : PhasedFilling α β → W} (h : Respects f) (F : PhasedFilling α β) :
    lift h F.cls = f F := total_word f F

lemma linear_ext {f g : PhasedModule α β →ₗ[ℂ] W}
    (e : ∀ F : PhasedFilling α β, f F.cls = g F.cls) : f = g := by
  let π := (PhasedFilling.relations α β).mkQ
  have h : f.comp π = g.comp π := Finsupp.lhom_ext' fun F =>
    LinearMap.ext_ring (h := e F)
  apply LinearMap.ext
  intro y
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ y
  exact DFunLike.congr_fun h _

@[elab_as_elim]
lemma induction {P : PhasedModule α β → Prop} (y : PhasedModule α β) (z : P 0)
    (add : ∀ j w, P j → P w → P (j+w))
    (smul : ∀ (s : ℂ) j, P j → P (s • j))
    (gen : ∀ F : PhasedFilling α β, P F.cls) :
    P y := by
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ y
  induction w using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add f g pf pg => rw [map_add]; exact add _ _ pf pg
  | single F c =>
    rw [show Finsupp.single F c = c • F.word by simp [word], map_smul]
    exact smul _ _ (gen F)

def forget : PhasedModule α β →ₗ[ℂ] RelativeModule a b :=
  lift (f := fun z => z.rep.cls) {
    linear h _ _ := RelativeFilling.cls_linear h
    swap h _ := RelativeFilling.cls_swap h
    reparam h _ := RelativeFilling.cls_reparam h
    plug h _ := RelativeFilling.cls_plug h
    move F m h := RelativeFilling.cls_move _ m h
    phaseChange h := by rw [h.same] }

@[simp] lemma forget_cls (z : PhasedFilling α β) : forget z.cls = z.rep.cls := lift_cls _ z

variable {d : Boundary S} {δ : PhasedBoundary d}
  (f : PhasedFilling α β → PhasedFilling γ δ → W)
  (l : ∀ G, Respects (fun F => f F G))
  (r : ∀ F, Respects (f F))

include l in
private lemma respects_lift (r : ∀ F, Respects (f F)) :
    Respects (fun F => lift (r F)) where
  linear h e j := linear_ext fun G => by simpa using (l G).linear h e j
  swap h e := linear_ext fun G => by simpa using (l G).swap h e
  reparam h e := linear_ext fun G => by simpa using (l G).reparam h e
  plug h e := linear_ext fun G => by simpa using (l G).plug h e
  move F m h := linear_ext fun G => by simpa using (l G).move F m h
  phaseChange h := linear_ext fun G => by simpa using (l G).phaseChange h

def lift₂ : PhasedModule α β →ₗ[ℂ] PhasedModule γ δ →ₗ[ℂ] W :=
  lift (respects_lift f l r)

@[simp] lemma lift₂_cls (F : PhasedFilling α β) (G : PhasedFilling γ δ) :
    lift₂ f l r F.cls G.cls = f F G := by simp [lift₂]

end PhasedModule

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Gluing lifted representatives -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Phases
namespace PhasedFilling
variable {S : Ambient} {x : S.X}
variable {a b c : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b} {γ : PhasedBoundary c}
variable (z : PhasedFilling β γ) (k : PhasedFilling α β)

/-- Glue u v. -/
def join (b : Boundary S) {T : Type} (u v : S.X → T) (x : S.X) :=
  if S.height x < b.time then v x else u x

lemma join_eqLeft {T} (u v : S.X → T) (h : b.time ≤ S.height x) :
    join b u v x = u x :=
  ite_eq_right h.not_gt

lemma join_eqRight {T} (u v : S.X → T) (h : S.height x ≤ b.time)
    (e : S.height x = b.time → u x = v x) :
    join b u v x = v x := by
  rcases h.lt_or_eq with h | h
  · exact ite_eq_left h
  exact (join_eqLeft u v h.ge).trans (e h)

lemma join_left {T} (u v : S.X → T) (h : b.time < S.height x) :
    u =ᶠ[𝓝 x] join b u v :=
  (S.height_cont.continuousAt.eventually (lt_mem_nhds h)).mono
    fun _ i => (join_eqLeft u v i.le).symm

lemma join_right {T} (u v : S.X → T) (h : S.height x < b.time) :
    v =ᶠ[𝓝 x] join b u v :=
  (S.height_cont.continuousAt.eventually (gt_mem_nhds h)).mono
    fun _ i => (ite_eq_left i).symm

lemma seen_join : β.ExtendsNear (join b z.u k.u) := by
  intro y e
  filter_upwards [z.low y e, k.high y e] with i g h
  unfold join; split <;> assumption

/-- Gluing. Color needs to match. -/
def glue : PhasedFilling α γ where
  rep := z.rep.glue k.rep
  u := join b z.u k.u
  phase := RelativeFilling.phaseGlue (z.phase.congr fun _ i => (join_eqLeft _ _ i.1.1).symm)
    (k.phase.congr fun _ i => (join_eqRight z.u _ i.1.2 (z.low.eq k.high)).symm)
  low := k.low.change fun _ i => join_right _ _ (i.le.trans_lt k.rep.valid.lt)
  high := z.high.change fun _ i => join_left _ _ (z.rep.valid.lt.trans_le i.ge)

@[simp] lemma glue_rep : (z.glue k).rep = z.rep.glue k.rep := rfl

@[simp] lemma glue_u : (z.glue k).u = join b z.u k.u := rfl

lemma glue_left (h : b.time ≤ S.height x) :
    (glue z k).u x = z.u x := join_eqLeft _ _ h

lemma glue_right (h : S.height x ≤ b.time) :
    (glue z k).u x = k.u x := join_eqRight _ _ h (z.low.eq k.high)

end PhasedFilling

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Actions on ordinary lifted module -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Phases

namespace PhasedFilling
variable {S : Ambient} {x : S.X}
variable {a b c : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b} {γ : PhasedBoundary c}
variable {z z' : PhasedFilling β γ} {k k' : PhasedFilling α β}

lemma AgreeOnSlab.glue (e : z.AgreeOnSlab z') (i : k.AgreeOnSlab k') :
    (z.glue k).AgreeOnSlab (z'.glue k') := by
  unfold AgreeOnSlab
  rw [glue_rep, RelativeFilling.glue_puncturedSlab]
  rintro y (t|t)
  · rw [glue_left _ _ t.1.1, glue_left _ _ t.1.1]; exact e t
  rw [glue_right _ _ t.1.2, glue_right _ _ t.1.2]; exact i t

namespace PhaseChange

def refl (k : PhasedFilling α β) : PhaseChange k k where
  same := rfl
  θ := 0
  regular := continuousOn_const
  low := zero_near_boundary a
  high := zero_near_boundary b
  eq _ _ := by simp

def combine (w : PhaseChange z z') (g : PhaseChange k k') :
    PhaseChange (z.glue k) (z'.glue k') := by
  let f := join b w.θ g.θ
  have i : EqOn f w.θ z.rep.puncturedSlab := fun _ t => join_eqLeft _ _ t.1.1
  have j : EqOn f g.θ k.rep.puncturedSlab := fun _ t => join_eqRight _ _ t.1.2 fun h =>
    ((w.low _ h).trans (g.high _ h).symm).self_of_nhds
  refine {
    same := by rw [glue_rep,glue_rep,w.same,g.same]
    θ := f
    regular := by rw [glue_rep,RelativeFilling.glue_puncturedSlab]
                  exact (w.regular.congr i).union_of_isClosed (g.regular.congr j)
                    z.rep.puncturedSlab_closed k.rep.puncturedSlab_closed
    low := fun y t =>
      (join_right _ _ (t.le.trans_lt k.rep.valid.lt)).symm.trans (g.low y t)
    high := fun y t =>
      (join_left _ _ (z.rep.valid.lt.trans_le t.ge)).symm.trans (w.high y t)
    eq := ?_ }
  rw [glue_rep, RelativeFilling.glue_puncturedSlab]
  rintro y (t|t)
  · rw [Pi.mul_apply, comp_apply, i t, glue_left _ _ t.1.1, glue_left _ _ t.1.1]
    exact w.eq t
  rw [Pi.mul_apply, comp_apply, j t, glue_right _ _ t.1.2, glue_right _ _ t.1.2]
  exact g.eq t

end PhaseChange

variable (z k) (m : PositiveDiffeomorph S)

lemma move_left (h : m.SupportedIn (S.gap b.time c.time))
    (w : m.SupportedIn (S.gap a.time c.time)) :
    ((z.push m h).glue k).AgreeOnSlab ((z.glue k).push m w) := by
  intro y _
  change (PhasedFilling.glue _ _).u _ = (z.glue k).u (m.f.symm y)
  rcases le_total b.time (S.height y) with t|t
  · have g : b.time ≤ S.height (m.f.symm y) := h.symm.mapsTo
      (B := {x | b.time ≤ S.height x}) (fun _ i => i.1.le) t
    rw [glue_left _ _ t, glue_left _ _ g]; rfl
  rw [show m.f.symm y = y from h.symm.apply fun g => t.not_gt g.1,
    glue_right _ _ t, glue_right _ _ t]

lemma move_right (h : m.SupportedIn (S.gap a.time b.time))
    (w : m.SupportedIn (S.gap a.time c.time)) :
    (z.glue (k.push m h)).AgreeOnSlab ((z.glue k).push m w) := by
  intro y _
  change (PhasedFilling.glue _ _).u _ = (z.glue k).u (m.f.symm y)
  rcases le_total (S.height y) b.time with t|t
  · have g : S.height (m.f.symm y) ≤ b.time := h.symm.mapsTo
      (B := {x | S.height x ≤ b.time}) (fun _ i => i.2.le) t
    rw [glue_right _ _ t, glue_right _ _ g]; rfl
  rw [show m.f.symm y = y from h.symm.apply fun g => t.not_gt g.2,
    glue_left _ _ t, glue_left _ _ t]

variable (γ) in
lemma respects_left : Respects (fun j : PhasedFilling β γ => (j.glue k).cls) := by
  constructor
  · intro r s F G K h e i
    exact cls_linear (h.glue_right k.rep) (e.glue (_root_.refl k)) (i.glue (_root_.refl k))
  · intro F G h e
    have hx := cls_swap (h.glue_right k.rep) (e.glue (_root_.refl k))
    have d : (h.glue_right k.rep).sign = h.sign := by
      unfold RelativeFilling.SwapAt.sign RelativeFilling.SwapAt.glue_right
      rfl

    change (F.glue k).cls = @RelativeFilling.SwapAt.sign _ _ _ (F.rep.glue k.rep) (G.rep.glue k.rep)
      (h.glue_right k.rep) • (G.glue k).cls at hx
    rw [d] at hx
    exact hx
  · intro F G h e
    exact cls_reparam (h.glue (_root_.refl k.rep)) (e.glue (_root_.refl k))
  · intro F G h e
    exact cls_plug (h.glue_right k.rep) (e.glue (_root_.refl k))
  · intro j r h
    let u := h.mono (S.gap_mono k.rep.valid.lt.le le_rfl)
    exact (cls_move (j.glue k) r u).trans (cls_reparam
      (j.rep.pushLeft_reparam k.rep r h.within u.within)
      (j.move_left k r h.within u.within)).symm
  · intro F G h
    exact cls_phaseChange (h.combine (.refl _))

include z in
lemma respects_right {a : Boundary S} (α : PhasedBoundary a) :
    Respects (fun j : PhasedFilling α β => (z.glue j).cls) where
  linear h e i := cls_linear (h.glue_left z.rep) ((_root_.refl z : AgreeOnSlab z z).glue e)
    ((_root_.refl z : AgreeOnSlab z z).glue i)
  swap h e := by
    have hx := cls_swap (h.glue_left z.rep) ((_root_.refl z : AgreeOnSlab z z).glue e)
    unfold RelativeFilling.SwapAt.sign RelativeFilling.SwapAt.glue_left at hx
    exact hx
  plug h e := cls_plug (h.glue_left z.rep) ((_root_.refl z : AgreeOnSlab z z).glue e)
  reparam h e := cls_reparam
    ((_root_.refl z.rep : z.rep.Reparam z.rep).glue h)
    ((_root_.refl z : AgreeOnSlab z z).glue e)
  move j r h :=
    let u := h.mono (S.gap_mono le_rfl z.rep.valid.lt.le)
    (cls_move (z.glue j) r u).trans (cls_reparam
      (z.rep.pushRight_reparam j.rep r h.within u.within)
      (z.move_right j r h.within u.within)).symm
  phaseChange h := cls_phaseChange ((PhaseChange.refl z).combine h)

end PhasedFilling

variable {S : Ambient} {x : S.X}
variable {a b c : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b} {γ : PhasedBoundary c}

/-- Ordinary gluing with lifts. Traversal right to left. -/
def gluePhased : PhasedModule β γ →ₗ[ℂ] PhasedModule α β →ₗ[ℂ] PhasedModule α γ :=
  PhasedModule.lift₂ (fun z k => (z.glue k).cls)
    (fun k => PhasedFilling.respects_left γ k)
    (fun z => PhasedFilling.respects_right z α)

@[simp] lemma gluePhased_cls (z : PhasedFilling β γ) (k : PhasedFilling α β) :
    gluePhased z.cls k.cls = (z.glue k).cls :=
  PhasedModule.lift₂_cls ..

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Cut and lifted restriction -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Phases
variable {S : Ambient} {x : S.X}
variable {a b c : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b} {γ : PhasedBoundary c}

namespace RelativeFilling
variable {m n : Boundary S} {l : PhasedBoundary m} {j : PhasedBoundary n}
variable {F : RelativeFilling a b} (h : F.CanCut m)

lemma puncturedSlab_union :
    F.puncturedSlab = (F.upper h).puncturedSlab ∪ (F.lower h).puncturedSlab :=
  exterior_eq h

lemma puncturedSlab_upper : (F.upper h).puncturedSlab ⊆ F.puncturedSlab := by
  rw [puncturedSlab_union h]; exact subset_union_left

lemma puncturedSlab_lower : (F.lower h).puncturedSlab ⊆ F.puncturedSlab := by
  rw [puncturedSlab_union h]; exact subset_union_right

end RelativeFilling

namespace PhasedFilling
variable {F G : PhasedFilling α β}

/-- Signed exchange of labels, with lifts. -/
lemma cls_via {s}
    (v : SignedPerm Slot.h F.rep.slots G.rep.slots s)
    (e : EqOn F.rep.frame G.rep.frame (S.slab a.time b.time))
    (t : F.AgreeOnSlab G) : F.cls = s • G.cls := by
  generalize h : F.rep.slots = r, g : G.rep.slots = k at v
  induction v generalizing F G with
  | refl =>
    rw [one_smul]
    exact cls_reparam (.of_agree (h.trans g.symm) e) t
  | swap p y z i =>
    have w := cls_swap (⟨p, i, y, z, h, g, e⟩) t
    unfold RelativeFilling.SwapAt.sign at w
    exact w
  | @trans l r _ _ _ v _ i j =>
    let A := F.perm r (h.symm ▸ v.perm)
    have share : A.AgreeOnSlab G := by
      rwa [AgreeOnSlab, show A.rep.puncturedSlab = F.rep.puncturedSlab from A.rep.puncturedSlab_eq
        (by simp [holes,show A.rep.slots = r from rfl,← v.perm.mem_iff,h])]
    rw [i (F := F) (G := A) (fun _ _ => rfl) (fun _ _ => rfl) h rfl,
        j (F := A) e share rfl g, smul_smul]

variable {m n : Boundary S} {l : PhasedBoundary m} {j : PhasedBoundary n}

/-- Good slice, phase product in the collar. -/
structure CanCut (F : PhasedFilling α β) {m : Boundary S} (l : PhasedBoundary m) : Prop where
  raw : F.rep.CanCut m
  seen : l.ExtendsNear F.u

section
variable (F : PhasedFilling α β) (h : F.CanCut l)

def upper : PhasedFilling l β :=
  ⟨F.rep.upper h.raw, F.u, F.phase.mono (RelativeFilling.puncturedSlab_upper h.raw), h.seen, F.high⟩

def lower : PhasedFilling α l :=
  ⟨F.rep.lower h.raw, F.u, F.phase.mono (RelativeFilling.puncturedSlab_lower h.raw), F.low, h.seen⟩

lemma cls_cut :
    F.cls = F.rep.cutSign m.time • gluePhased (F.upper h).cls (F.lower h).cls := by
  rw [gluePhased_cls]
  exact cls_via (F.rep.cut_via h.raw)
    (fun y _ => by
      change F.rep.frame y = if S.height y < m.time then F.rep.frame y else F.rep.frame y
      simp)
    (fun y _ => by
      change F.u y = if S.height y < m.time then F.u y else F.u y
      simp)

end

variable (z : PhasedFilling β γ) (k : PhasedFilling α β)

lemma glue_ready : (z.glue k).CanCut β :=
  ⟨z.rep.glue_ready k.rep, z.seen_join k⟩

@[simp] lemma cls_glue_upper : ((z.glue k).upper (z.glue_ready k)).cls = z.cls := by
  refine cls_reparam (z.rep.glue_upper_reparam k.rep) ?_
  exact fun _ h => glue_left z k h.1.1

@[simp] lemma cls_glue_lower : ((z.glue k).lower (z.glue_ready k)).cls = k.cls := by
  refine cls_reparam (z.rep.glue_lower_reparam k.rep) ?_
  exact fun _ h => glue_right z k h.1.2

end PhasedFilling

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Lifting the ordinary laws -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Phases

variable {S : Ambient} {x : S.X}
variable {a b c : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b} {γ : PhasedBoundary c}

namespace RelativeFilling
variable {F G K : RelativeFilling a b}

lemma Reparam.puncturedSlab (e : F.Reparam G) : F.puncturedSlab = G.puncturedSlab :=
  F.puncturedSlab_eq e.holes_eq

lemma PlugAt.puncturedSlab (h : F.PlugAt G) : F.puncturedSlab ⊆ G.puncturedSlab := by
  apply G.puncturedSlab_mono
  have n : holes h.P.children ⊆ h.P.port.inside := by
    intro y u
    obtain ⟨s, t, i⟩ := (mem_holes _).mp u
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp t
    exact h.P.nests j ((h.P.child j).port.inside_sub i)
  rw [h.second,h.first,holes_append,holes_append,holes_append,holes_cons ]
  exact union_subset_union_right _ (union_subset_union_left _ n)

lemma SwapAt.puncturedSlab (h : F.SwapAt G) : F.puncturedSlab = G.puncturedSlab :=
  F.puncturedSlab_eq (by simp only [holes, h.v.perm.mem_iff])

lemma LinearAt.puncturedSlab_G {r s} (h : LinearAt r s F G K) : F.puncturedSlab = G.puncturedSlab :=
  F.puncturedSlab_eq (by rw [h.first,h.second,holes_append,holes_append,holes_cons,holes_cons])

lemma LinearAt.puncturedSlab_K {r s} (h : LinearAt r s F G K) : F.puncturedSlab = K.puncturedSlab :=
  F.puncturedSlab_eq (by rw [h.first,h.third,holes_append,holes_append,holes_cons,holes_cons])

end RelativeFilling

namespace PhasedFilling

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem lifts_respect {J : Type*} (A : J → PhasedBoundary a) (B : J → PhasedBoundary b)
    (f : RelativeFilling a b → W)
    (L : ∀ j, PhasedModule (A j) (B j) →ₗ[ℂ] W)
    (w : ∀ j (P : PhasedFilling (A j) (B j)), f P.rep = L j P.cls)
    (k : ∀ F, ∃ j, ∃ P : PhasedFilling (A j) (B j), P.rep = F) :
    RelativeFilling.Respects f := by
  constructor
  · intro r s F G K h
    obtain ⟨j, P, rfl⟩ := k F
    let Q := P.copy G h.puncturedSlab_G.ge fun _ i => h.fg i.1
    let T := P.copy K h.puncturedSlab_K.ge fun _ i => h.fk i.1
    change _ = r • f Q.rep + s • f T.rep
    rw [w j P, w j Q, w j T, cls_linear (G := Q) (K := T) h (fun _ _ => rfl) (fun _ _ => rfl),
      map_add, map_smul, map_smul]
  · intro F G h
    obtain ⟨j, P, rfl⟩ := k F
    let Q := P.copy G h.puncturedSlab.ge fun _ i => h.fg i.1
    change _ = h.sign • f Q.rep
    rw [w j P, w j Q, cls_swap (G := Q) h (fun _ _ => rfl), map_smul];rfl
  · intro F G h
    obtain ⟨j, P, rfl⟩ := k F
    let Q := P.copy G h.puncturedSlab.ge (h.frame.mono h.puncturedSlab.ge)
    change _ = f Q.rep
    rw [w j P, w j Q, cls_reparam (G := Q) h (fun _ _ => rfl)]
  · intro F m h
    obtain ⟨j, P, rfl⟩ := k F
    change _ = f (P.push m h.within).rep
    rw [w j P, w j (P.push ..), P.cls_move m h]
  · intro F G h
    obtain ⟨j, P, rfl⟩ := k G
    let Q := P.copy F h.puncturedSlab h.end_common.symm
    change f Q.rep = _
    rw [w j P, w j Q, cls_plug (F := Q) h (fun _ _ => rfl)]

end PhasedFilling

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## One more seam in the collar -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Phases

variable {S : Ambient}

lemma Ambient.over_near {t} {P : S.X → Prop}
    (e : ∀ x, S.height x = t → ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ r in 𝓝 t, ∀ x, S.height x = r → P x := by
  let B := (interior {x|P x})ᶜ
  have c : IsClosed B := isOpen_interior.isClosed_compl
  have v := (c.isCompact.image S.height_cont).isClosed
  have i : t ∈ (S.height '' B)ᶜ :=
    fun ⟨x, a, b⟩ => a (mem_interior_iff_mem_nhds.mpr (e x b))
  filter_upwards [v.isOpen_compl.mem_nhds i] with s h x hs
  have q : x ∉ B := fun j => h ⟨x, j, hs⟩
  exact interior_subset (s := {x|P x}) (not_not.mp q)

namespace RelativeFilling
variable {a b : Boundary S} {F : RelativeFilling a b} {m : Cut S}
variable (h : F.CanCut m.face)
include h

lemma CanCut.mem_puncturedSlab {x} (j : S.height x = m.time) : x ∈ F.puncturedSlab :=
  ⟨(by rw [S.mem_slab, j]; exact ⟨h.lt.le, h.gt.le⟩),
    fun g => h.free x (holes_subset _ g) j⟩

lemma CanCut.product_eventually :
    ∀ᶠ t in 𝓝 m.time, ∀ x, S.height x = t →
      x ∈ F.puncturedSlab ∧ ProductAt S.collar F.sheet m.link.sheet x := by
  refine Ambient.over_near ?_
  intro x e
  have d : x ∈ S.gap a.time b.time \ bodies F.slots :=
    ⟨S.mem_gap.mpr ⟨(e.symm ▸ h.lt : a.time < S.height x),
      (e.symm ▸ h.gt : S.height x < b.time)⟩, fun g => h.free x g e⟩
  have p := m.face.productAt h.collar e
  filter_upwards [(S.gap_open.sdiff (bodies_closed F.slots)).mem_nhds d, p.eventually]
    with y g i using ⟨⟨S.gap_subset_slab g.1, fun t => g.2 (holes_subset _ t)⟩, i⟩

variable {l j : PhasedBoundary m.face} {u v}

/-- Two product colors stay good at a further slice nearby. -/
lemma CanCut.next (s : l.ExtendsNear u) (r : j.ExtendsNear v) :
    ∃ n : Cut S, m.time < n.time ∧ F.CanCut n.face ∧
      (∃ i : PhasedBoundary n.face, i.ExtendsNear u) ∧
      (∃ k : PhasedBoundary n.face, k.ExtendsNear v) := by
  have h1 := Ambient.over_near (P := fun x =>
    F.sheet.frame =ᶠ[𝓝 x] m.face.frame) (fun x e => (h.collar x e).eventually_nhds)
  have h2 := Ambient.over_near (P := fun x => u =ᶠ[𝓝 x] l.toCollar)
    (fun x e => (s x e).eventually_nhds)
  have h3 := Ambient.over_near (P := fun x => v =ᶠ[𝓝 x] j.toCollar)
    (fun x e => (r x e).eventually_nhds)
  have ht := h1.and (h2.and (h3.and ((gt_mem_nhds h.gt).and (free_nhds m.level h.free))))
  have p := ht.filter_mono (nhdsWithin_le_nhds (s := Ioi m.time))
  obtain ⟨t, d₁, u1, u2, u3, d, f, g⟩ :=
    ((show ∀ᶠ t in 𝓝[>] m.time, m.time < t from self_mem_nhdsWithin).and p).exists
  exact ⟨⟨t, m.link, f⟩, d₁, ⟨h.lt.trans d₁, d, g, u1⟩,
    ⟨⟨l.f, l.phase⟩, u2⟩, ⟨⟨j.f, j.phase⟩, u3⟩⟩

/-- Induced color at this seam. -/
def CanCut.inducedPhase (e : F.Phase u) : PhasedBoundary m.face where
  f := u ∘ slice S.collar m.time
  phase := by
    refine e.pull ?_ ?_
    · intro y _
      have g := m.face.productAt h.collar (S.collar_height _ (m.in_collar y))
      exact g.takes (m.in_collar y)
    · rintro y _
      exact h.mem_puncturedSlab (S.collar_height _ (m.in_collar y))

end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut
