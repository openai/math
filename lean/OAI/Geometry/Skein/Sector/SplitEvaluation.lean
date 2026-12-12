import OAI.Geometry.Skein.Sector.Region

/-!
Restrict an unphased filling to either side of a cut. The sign for sorting the input balls makes
evaluation compatible with gluing and changing the order of the pieces.
-/

namespace OAI.Geometry.Skein.Sector.Region

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut
variable {S : Ambient} {A B C : Region S}

namespace Filling
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

structure Respects (v : Region.Filling A → M) : Prop where
  linearCombination {r s F G K} (h : LinearCombination r s F G K) : v F = r • v G + s • v K
  swap {F G} (h : Swap F G) : v F = h.sign • v G
  reparametrization {F G} (h : Filling.Reparametrization F G) : v F = v G
  plug {F G} (h : Filling.Substitution F G) : v F = v G
  move (F : Region.Filling A) (m : PositiveDiffeomorph S) (e : m.IsotopicIn A.freeRegion) : v F = v (F.push m e.within)

abbrev Words (A : Region S) := (Region.Filling A) →₀ ℂ

def letter (F : Region.Filling A) : Words A := Finsupp.single F 1

inductive Law (A : Region S) : Words A → Prop where
  | linearCombination {r s F G J} (h : LinearCombination r s F G J) : Law A (F.letter - (r • G.letter + s • J.letter))
  | swap {F G} (h : Swap F G) : Law A (F.letter - h.sign • G.letter)
  | reparametrization {F G} (h : Filling.Reparametrization F G) : Law A (F.letter - G.letter)
  | plug {F G} (h : Filling.Substitution F G) : Law A (F.letter - G.letter)
  | move (F : Region.Filling A) (m : PositiveDiffeomorph S) (h : m.IsotopicIn A.freeRegion) :
    Law A (F.letter - (F.push m h.within).letter)

def rels (A : Region S) := Submodule.span ℂ {w | Law A w}

abbrev SkeinModule (A : Region S) := (Words A) ⧸ rels A

def cls (F : Region.Filling A) : SkeinModule A := (rels A).mkQ F.letter

lemma law_kills {w : Words A} (h : Law A w) : (rels A).mkQ w = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)

lemma respects : Respects (cls : Region.Filling A → SkeinModule A) where
  linearCombination h := sub_eq_zero.mp (by simpa [cls] using law_kills (.linearCombination h))
  swap h := sub_eq_zero.mp (by simpa [cls] using law_kills (.swap h))
  reparametrization h := sub_eq_zero.mp (by simpa [cls] using law_kills (.reparametrization h))
  plug h := sub_eq_zero.mp (by simpa [cls] using law_kills (.plug h))
  move F m h := sub_eq_zero.mp (by simpa [cls] using law_kills (A := A) (.move F m h))

namespace SkeinModule
variable (v : Region.Filling A → M)

private abbrev raw : Words A →ₗ[ℂ] M := Finsupp.linearCombination ℂ v

@[simp] private lemma raw_letter (F : Region.Filling A) : raw v F.letter = v F := by
  simp [raw, letter]

variable {v}

def lift (e : Respects v) : SkeinModule A →ₗ[ℂ] M := (rels A).liftQ (raw v) (Submodule.span_le.mpr <| by
  intro x h
  change raw v x = 0
  cases h with
  | linearCombination h => simp [e.linearCombination h]
  | swap h => simp [e.swap h]
  | reparametrization h => simp [e.reparametrization h]
  | plug h => simp [e.plug h]
  | move F m h =>
    simp only [map_sub, raw_letter, sub_eq_zero]; exact e.move F m h)

@[simp] lemma lift_cls (e : Respects v) (F : Region.Filling A) : lift e F.cls = v F := raw_letter ..

lemma linear_ext {u v : SkeinModule A →ₗ[ℂ] M} (k : ∀ F : Region.Filling A, u F.cls = v F.cls) :
    u = v := by
  let t := (rels A).mkQ; have h : u.comp t = v.comp t := Finsupp.lhom_ext' fun F => LinearMap.ext_ring (h := k F)
  apply LinearMap.ext
  intro x; obtain ⟨d, rfl⟩ := Submodule.mkQ_surjective _ x
  exact DFunLike.congr_fun h _

def lift₂ (q : Region.Filling A → Region.Filling B → M)
    (e : ∀ F, Respects (q F)) (h : ∀ K, Respects (fun F => q F K)) :
      SkeinModule A →ₗ[ℂ] SkeinModule B →ₗ[ℂ] M :=
  lift (v := fun F => lift (e F)) {
    linearCombination t := linear_ext fun F => by simpa using (h F).linearCombination t
    swap t := linear_ext fun F => by simpa using (h F).swap t
    reparametrization t := linear_ext fun F => by simpa using (h F).reparametrization t
    plug t := linear_ext fun F => by simpa using (h F).plug t
    move x m d := linear_ext fun F => by simpa using (h F).move x m d }

@[simp] lemma lift₂_cls (q : Region.Filling A → Region.Filling B → M) (e h) (F G) :
    lift₂ q e h (cls F) (cls G) = q F G := by rw [lift₂,lift_cls,lift_cls]

end SkeinModule

variable {r s : ℂ} {F G J : A.Filling}

lemma nodup (F : A.Filling) : F.slots.Nodup := by
  apply F.apart.imp
  rintro s t h rfl
  exact Set.disjoint_left.mp h (s.port.center_body S.orientation) (s.port.center_body S.orientation)

lemma cls_via (p : SignedPerm Slot.h F.slots G.slots s) (h : EqOn F.frame G.frame A.carrier) :
    F.cls = s • G.cls := by
  generalize a : F.slots = l, b : G.slots = k at p
  induction p generalizing F G with
  | refl => rw [one_smul]; exact respects.reparametrization (.of_agree (a.trans b.symm) h)
  | swap p x y q => exact respects.swap (F:=F) (G:=G) ⟨p,q,x,y,a,b,h⟩
  | @trans _ l _ _ _ e f i j =>
    let T := F.perm l (a.symm ▸ e.perm)
    rw [i (F := F) (G := T) (fun _ _ => rfl) a rfl, j (F := T) (G := G) h rfl b, smul_smul]

variable (m n : PositiveDiffeomorph S) (h : m.SupportedIn A.freeRegion)

@[simp] theorem push_refl (F : Region.Filling A) (w) : F.push (.refl S) w = F := by
  apply Filling.ext
  · have e : Slot.push (PositiveDiffeomorph.refl S) = id := funext Slot.push_refl
    rw [push_slots, e, List.map_id]
  exact FramedSubmanifold.pushforward_refl _

theorem push_trans (F : Region.Filling A) (k : n.SupportedIn A.freeRegion) :
    F.push (m.trans n) (h.trans k) = (F.push m h).push n k := by
  apply Filling.ext
  · simp only [push_slots, List.map_map]
    exact congrArg (fun f => F.slots.map f) (funext fun s => s.push_trans m n)
  exact (Diagram.surface_move_diff_comp F.sheet m.f n.f).symm

private lemma push_eqOn {U V : Set S.X} (e : MapsTo m.f.symm U V) (t : EqOn F.frame G.frame V) :
    EqOn (F.push m h).frame (G.push m h).frame U := by
  intro x g; rw [push_frame, push_frame, t (e g)]

private lemma push_eqOn_all (t : EqOn F.frame G.frame A.carrier) :
    EqOn (F.push m h).frame (G.push m h).frame A.carrier := push_eqOn m h
      (h.symm.mapsTo A.freeRegion_subset) t

lemma Reparametrization.push (p : Filling.Reparametrization F G) :
    Filling.Reparametrization (F.push m h) (G.push m h) where
  slots := List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (p.slots.imp (fun _ _ z => Slot.Reparam.push m z)))
  frame := push_eqOn _ _ (by
    rw [Filling.puncturedRegion_move, m.f.image_eq_preimage_symm]; exact fun _ hx => hx) p.frame

def LinearCombination.push (p : LinearCombination r s F G J) :
    LinearCombination r s (F.push m h) (G.push m h) (J.push m h) where
  prefixSlots := p.prefixSlots.map (Slot.push m)
  suffixSlots := p.suffixSlots.map (Slot.push m)
  port := pushPort m p.port
  link := p.link
  deg := p.deg
  x := p.x
  y := p.y
  combined_slots := by simp [p.combined_slots, Slot.push]
  left_slots := by simp [p.left_slots, Slot.push]
  right_slots := by simp [p.right_slots, Slot.push]
  left_frame := push_eqOn_all m h p.left_frame
  right_frame := push_eqOn_all m h p.right_frame

def Swap.push (p : Swap F G) : Swap (F.push m h) (G.push m h) where
  prefixSlots := p.prefixSlots.map (Slot.push m)
  suffixSlots := p.suffixSlots.map (Slot.push m)
  firstSlot := p.firstSlot.push m
  secondSlot := p.secondSlot.push m
  slots_eq := by simp [p.slots_eq]
  slots_swapped := by simp [p.slots_swapped]
  frame_eq := push_eqOn_all m h p.frame_eq

def Substitution.push (p : Filling.Substitution F G) :
    Filling.Substitution (F.push m h) (G.push m h) where
  prefixSlots := p.prefixSlots.map (Slot.push m)
  suffixSlots := p.suffixSlots.map (Slot.push m)
  substitution := { p.substitution with port := pushPort m p.substitution.port }
  parent_slots := by simp [p.parent_slots, Slot.push, Substitution.parent]
  child_slots := by simp [p.child_slots, Substitution.children_push]
  away := push_eqOn m h (by
    rw [pushPort_inside]
    exact fun x k => ⟨h.symm.mapsTo A.freeRegion_subset k.1, fun y => k.2 ⟨_, y, m.f.apply_symm_apply _⟩⟩) p.away
  body := by
    simp only [pushPort_inside]
    rintro _ ⟨x, g, rfl⟩
    rw [Substitution.insert_push, FramedSubmanifold.pushforward_frame _ _ (by trivial), push_frame,
      show m.chart.symm (m.f x) = x from m.f.symm_apply_apply x,
      m.f.symm_apply_apply, p.body g]

end Filling
namespace PhasedModule
open Filling

def forget (A : Region S) : Region.PhasedModule A →ₗ[ℂ] Filling.SkeinModule A :=
  lift (f := fun F : Region.PhasedFilling A => F.underlying.cls) {
    linearCombination p _ _ := respects.linearCombination p
    swap p _ := respects.swap p
    reparametrization p _ := respects.reparametrization p
    plug p _ := respects.plug p
    move F m p := respects.move F.underlying m p
    phaseChange p := congrArg cls p.same }

@[simp] lemma forget_cls (F : Region.PhasedFilling A) :
    forget A F.cls = F.underlying.cls := lift_cls ..

end PhasedModule
namespace Gluing
open Filling

lemma moveReparametrization_left (w : Gluing A B C) (F : Region.Filling A) (G : Region.Filling B)
    (m : PositiveDiffeomorph S)
    (h : m.SupportedIn A.freeRegion) :
    Filling.Reparametrization (w.glueFilling (F.push m h) G) ((w.glueFilling F G).push m
        (h.mono w.left_free_subset)) := by
  have g : List.Forall₂ Slot.Reparam G.slots (G.slots.map (Slot.push m)) :=
    List.forall₂_map_right_iff.mpr <| List.forall₂_same.mpr fun s t =>
      Slot.reparam_of_same _ _ (pushPort_same m h (w.rev.avoids.mono_left ((G.slots_in t).trans B.freeRegion_subset)))
  constructor
  · simp only [glueFilling_slots, push_slots, List.map_append]
    exact List.rel_append (List.forall₂_refl _) g
  intro x t
  rcases (w.cover ▸ t.1 : x∈ A.carrier ∪ B.carrier) with i | i
  · have u : m.f.symm x ∈ A.carrier := h.symm.mapsTo A.freeRegion_subset i
    rw [(w.glueFilling_left _ G _ i).self_of_nhds, push_frame, push_frame,
      (w.glueFilling_left F G _ u).self_of_nhds]
  exact ((w.glueFilling_right _ G _ i).self_of_nhds.trans
    ((w.glueFilling_right F G _ i).self_of_nhds).symm).trans
    (h.fixed (Set.disjoint_left.mp w.rev.avoids i) (w.glueFilling F G).sheet).self_of_nhds.symm

lemma commute (w : Gluing A B C) (F : Region.Filling A) (G : Region.Filling B) :
    (w.glueFilling F G).cls = koszulSign (weight Slot.h F.slots) (weight Slot.h G.slots) •
      (w.rev.glueFilling G F).cls := by
  apply cls_via (SignedPerm.block _ _ _)
  rw [w.cover]
  intro x h
  rcases h with t | t
  · rw [(w.glueFilling_left F G x t).self_of_nhds, (w.rev.glueFilling_right G F x t).self_of_nhds]
  rw [(w.glueFilling_right F G x t).self_of_nhds, (w.rev.glueFilling_left G F x t).self_of_nhds]

protected def sewUnphased (w : Gluing A B C) :
    SkeinModule A →ₗ[ℂ] SkeinModule B →ₗ[ℂ] SkeinModule C :=
  SkeinModule.lift₂ (fun i j => (w.glueFilling i j).cls)
    (fun x => {
      linearCombination p := respects.linearCombination (w.linearCombinationRight _ p)
      swap p := respects.swap (w.swapRight _ p)
      plug p := respects.plug (w.substituteRight _ p)
      reparametrization p := respects.reparametrization (w.reparametrization (.refl _) p)
      move y m g := by
        have h := g.mono w.right_free_subset
        have k : (w.rev.glueFilling y x).cls = (w.rev.glueFilling (y.push m g.within) x).cls :=
          (respects.move (w.rev.glueFilling y x) m h).trans (respects.reparametrization (w.rev.moveReparametrization_left y x m g.within)).symm
        rw [w.commute x y, k, w.commute x (y.push m g.within)]
        simp only [Filling.push_slots, weight, List.map_map]; rfl
    })
    (fun x => {
      linearCombination p := respects.linearCombination (w.linearCombinationLeft _ p)
      swap p := respects.swap (w.swapLeft _ p)
      plug p := respects.plug (w.substituteLeft _ p)
      reparametrization p := respects.reparametrization (w.reparametrization p (.refl _))
      move y m g :=
        (respects.move (w.glueFilling y x) m (g.mono w.left_free_subset)).trans
          (respects.reparametrization (w.moveReparametrization_left _ _ m g.within)).symm })

@[simp] lemma sewUnphased_cls (w : Gluing A B C) (F : Region.Filling A) (G : Region.Filling B) :
    w.sewUnphased F.cls G.cls = (w.glueFilling F G).cls := SkeinModule.lift₂_cls ..

lemma sew_forget (w : Gluing A B C) (F : Region.PhasedModule A) (G : Region.PhasedModule B) :
    Region.PhasedModule.forget C (w.sew F G) = w.sewUnphased (Region.PhasedModule.forget A F)
      (Region.PhasedModule.forget B G) := by
  let lhs : Region.PhasedModule A →ₗ[ℂ] Region.PhasedModule B →ₗ[ℂ] SkeinModule C :=
    (LinearMap.llcomp ℂ (Region.PhasedModule B) (Region.PhasedModule C) (SkeinModule C)
        (Region.PhasedModule.forget C)).comp w.sew
  let rhs₀ := w.sewUnphased.comp (Region.PhasedModule.forget A)

  let rhs :=
    ((LinearMap.llcomp ℂ _ _ (SkeinModule C)).flip (Region.PhasedModule.forget B)).comp rhs₀
  have e : lhs = rhs :=
    Region.PhasedModule.linear_ext fun v => Region.PhasedModule.linear_ext fun t => by
    change Region.PhasedModule.forget _ (w.sew _ _) = w.sewUnphased
      (Region.PhasedModule.forget A v.cls) (Region.PhasedModule.forget B t.cls)
    rw [sew_cls, Region.PhasedModule.forget_cls, Region.PhasedModule.forget_cls, Region.PhasedModule.forget_cls, sewUnphased_cls]; rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun e F) G

end Gluing

end

end OAI.Geometry.Skein.Sector.Region

namespace OAI.Geometry.Skein.Sector.Region

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut
variable {S : Ambient} {A B C : Region S}

namespace Filling

open Classical in
def stays (A : Region S) (s : Slot S) : Bool := decide (s.port.body ⊆ A.freeRegion)

@[simp] lemma stays_iff (A : Region S) (s : Slot S) :
    stays A s = true ↔ s.port.body ⊆ A.freeRegion := by
  classical simp [stays]

structure Restrictable (A : Region S) (F : Region.Filling C) : Prop where
  side s : s ∈ F.slots → s.port.body ⊆ A.freeRegion ∨ Disjoint A.carrier s.port.body
  collar x : x ∈ A.edge → F.frame =ᶠ[𝓝 x] A.boundaryFrame x

variable (F : Region.Filling C)
include F
lemma holes_restrictFilling (A : Region S) (a : Restrictable A F) :
    A.carrier \ (holes (F.slots.filter (stays A))) = A.carrier \ holes F.slots := by
  ext x; constructor
  · rintro ⟨u, t⟩
    refine ⟨u, fun v => ?_⟩
    obtain ⟨s, k, w⟩ := (mem_holes _).1 v
    exact t ((mem_holes _).2 ⟨s,List.mem_filter.mpr ⟨k,(stays_iff A s).2 <|
      (a.side _ k).resolve_right fun m => Set.disjoint_left.mp m u (s.port.inside_sub w)⟩, w⟩)
  rintro ⟨u, t⟩; exact ⟨u, fun i => t (by
    obtain ⟨s, k, w⟩ := (mem_holes _).1 i; exact (mem_holes _).2 ⟨s, (List.mem_filter.mp k).1, w⟩)⟩

def restrictFilling (K : A.carrier ⊆ C.carrier) (t : Restrictable A F) : Region.Filling A where
  slots := F.slots.filter (stays A)
  sheet := F.sheet
  apart := F.apart.sublist List.filter_sublist
  bodies := by
    intro x h
    obtain ⟨s, m, u⟩ := (mem_bodies _).1 h; exact (stays_iff _ _).1 (List.mem_filter.mp m).2 u
  matchSlots s h := F.matchSlots _ (List.mem_filter.mp h).1
  collar := t.collar
  bound := by
    rw [F.holes_restrictFilling A t]
    have e : F.sheet.support ∩ (A.carrier \ holes F.slots) =
        F.sheet.support ∩ (C.carrier \ holes F.slots) ∩ A.carrier := Set.ext fun x =>
      ⟨fun h => ⟨⟨h.1, K h.2.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2.2⟩⟩
    rw [e]; exact F.bound.inter_right A.closed

@[simp] lemma restrictFilling_slots (K : A.carrier ⊆ C.carrier) (t) :
    (F.restrictFilling K t).slots = F.slots.filter (stays A) := rfl

lemma restrictFilling_puncturedRegion (K : A.carrier ⊆ C.carrier) (t) :
    (F.restrictFilling K t).puncturedRegion = A.carrier \ holes F.slots :=
      F.holes_restrictFilling A t

-- Restriction of a restriction.
lemma restrictFilling_iter (g : B.carrier ⊆ A.carrier) (v : B.freeRegion ⊆ A.freeRegion)
    (K : A.carrier ⊆ C.carrier) (t u e) :
    (F.restrictFilling K t).restrictFilling g u = F.restrictFilling (g.trans K) e := by
  refine Filling.ext ?_ rfl
  simp only [restrictFilling_slots, List.filter_filter]
  congr 1
  ext s
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, stays_iff]
  exact and_iff_left_of_imp (fun h => h.trans v)

end Filling

open Filling
namespace Gluing
variable (t : Gluing A B C)
include t

lemma freeDisjoint : Disjoint A.freeRegion B.freeRegion := t.avoids.mono_left A.freeRegion_subset

structure SplitsAlong (_ : Gluing A B C) (F : C.Filling) : Prop where
  avoids_cut : bodies F.slots ⊆ A.freeRegion ∪ B.freeRegion
  left_boundary x : x ∈ A.edge → F.frame =ᶠ[𝓝 x] A.boundaryFrame x
  right_boundary x : x ∈ B.edge → F.frame =ᶠ[𝓝 x] B.boundaryFrame x

variable {F G : C.Filling}
namespace SplitsAlong
variable {t} (a : SplitsAlong t F)
include a

lemma rev : SplitsAlong t.rev F where
  avoids_cut := by rw [union_comm]; exact a.avoids_cut
  left_boundary := a.right_boundary
  right_boundary := a.left_boundary

lemma side (s : Slot S) (i : s ∈ F.slots) :
    s.port.body ⊆ A.freeRegion ∨ s.port.body ⊆ B.freeRegion :=
  IsPreconnected.subset_or_subset A.freeRegion_open B.freeRegion_open t.freeDisjoint
    (fun _ p => a.avoids_cut ((mem_bodies _).2 ⟨_, i, p⟩))
    ((convex_closedBall (0 : AmbientSpace) _).isPreconnected.image s.port.chart
      ((continuousOn s.port.chart).mono s.port.disk_subset_source))

lemma left : Restrictable A F where
  side s p := (a.side s p).imp id (fun h => t.avoids.mono_right h)
  collar := a.left_boundary

lemma right : Restrictable B F := a.rev.left

lemma decision (s : Slot S) (i : s ∈ F.slots) : (!stays A s) = stays B s := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, stays_iff]
  exact ⟨(a.side s i).resolve_left, fun q v => Set.disjoint_left.mp t.freeDisjoint
    (v (s.port.center_body S.orientation)) (q (s.port.center_body S.orientation))⟩

end SplitsAlong

def leftPart (F : C.Filling) (a : SplitsAlong t F) := F.restrictFilling t.cover'.1 a.left

def rightPart (F : C.Filling) (a : SplitsAlong t F) := F.restrictFilling t.cover'.2 a.right

variable (F : C.Filling) (a : SplitsAlong t F)

@[simp] lemma leftPart_slots : (t.leftPart F a).slots = F.slots.filter (stays A) := rfl

@[simp] lemma rightPart_slots : (t.rightPart F a).slots = F.slots.filter (stays B) := rfl

def sign (_ : Gluing A B C) (F : C.Filling) := sortSign Slot.h (stays A) F.slots

lemma reorder_splitSlots :
    SignedPerm Slot.h F.slots ((t.leftPart F a).slots ++ (t.rightPart F a).slots) (sign t F) := by
  convert! sortSign_via Slot.h (stays A) F.slots using 1
  simp only [leftPart_slots, rightPart_slots]
  congr 1
  exact List.filter_congr fun s i => (a.decision s i).symm

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
/-- The reading at this cut, including the Koszul sign to shuffle to two ordered open sectors. -/
def evaluateSplit (f : Filling.SkeinModule A →ₗ[ℂ] Filling.SkeinModule B →ₗ[ℂ] M) :=
  (sign t F) • f (t.leftPart F a).cls (t.rightPart F a).cls

lemma evaluateSplit_sew : evaluateSplit t F a t.sewUnphased = F.cls := by
  rw [evaluateSplit, sewUnphased_cls]
  refine Eq.symm (cls_via (t.reorder_splitSlots F a) ?_)
  rw [t.cover]
  intro x h; rcases h with p|p
  exacts [ (t.glueFilling_left (t.leftPart F a) (t.rightPart F a) _ p).self_of_nhds.symm,
    (t.glueFilling_right (t.leftPart F a) (t.rightPart F a) _ p).self_of_nhds.symm ]

variable (E : A.Filling) (K : B.Filling)

lemma glueFilling_splitsAlong : SplitsAlong t (t.glueFilling E K) where
  avoids_cut := by rw [glueFilling_slots,bodies_append]; exact union_subset_union E.bodies K.bodies
  left_boundary x p := (t.glueFilling_left E K x p.1).trans (E.collar _ p)
  right_boundary x p := (t.glueFilling_right E K x p.1).trans (K.collar _ p)

lemma leftPart_of_glueFilling :
    (leftPart t (t.glueFilling E K) (t.glueFilling_splitsAlong E K)).slots = E.slots := by
  have p s (h : s ∈ E.slots) := (stays_iff _ s).2 (E.slots_in h)
  have v (s : Slot S) (h : s ∈ K.slots) (i : stays A s = true) :=
    Set.disjoint_left.mp t.freeDisjoint
    ((stays_iff _ s).1 i (s.port.center_body S.orientation)) (K.slots_in h (s.port.center_body S.orientation))
  rw [leftPart_slots, glueFilling_slots, List.filter_append, List.filter_eq_self.mpr p,
      List.filter_eq_nil_iff.mpr v, List.append_nil]

lemma rightPart_of_glueFilling :
    (rightPart t (t.glueFilling E K) (t.glueFilling_splitsAlong E K)).slots = K.slots := by
  have p s (h : s ∈ K.slots) := (stays_iff _ s).2 (K.slots_in h)
  have v (s : Slot S) (h : s ∈ E.slots) (i : stays B s = true) :=
    Set.disjoint_left.mp t.freeDisjoint.symm
    ((stays_iff _ s).1 i (s.port.center_body S.orientation)) (E.slots_in h (s.port.center_body S.orientation))
  rw [rightPart_slots, glueFilling_slots, List.filter_append, List.filter_eq_nil_iff.mpr v,
      List.filter_eq_self.mpr p, List.nil_append]

lemma evaluateSplit_glueFilling (f : Filling.SkeinModule A →ₗ[ℂ] Filling.SkeinModule B →ₗ[ℂ] M) :
    evaluateSplit t (t.glueFilling E K) (t.glueFilling_splitsAlong E K) f = f E.cls K.cls := by
  have p := reorder_splitSlots t (t.glueFilling E K) (t.glueFilling_splitsAlong E K)
  rw [leftPart_of_glueFilling, rightPart_of_glueFilling, ← glueFilling_slots t E K] at p
  let a := (t.glueFilling_splitsAlong E K)
  have k : (leftPart t _ a).cls = E.cls :=
    respects.reparametrization (.of_agree (t.leftPart_of_glueFilling ..) fun x z =>
    (t.glueFilling_left E K x z).self_of_nhds)
  have j : (rightPart t _ a).cls = K.cls :=
    respects.reparametrization (.of_agree (t.rightPart_of_glueFilling ..) fun x z =>
    (t.glueFilling_right E K x z).self_of_nhds)
  rw [evaluateSplit, k, j, p.unique (.refl _) (t.glueFilling E K).nodup, one_smul]

end Gluing

end

end OAI.Geometry.Skein.Sector.Region

namespace OAI.Geometry.Skein.Sector.Region

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Filling
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {S : Ambient} {A B C : Region S}

namespace Filling

variable {F G K : Region.Filling C} {c d : ℂ}

theorem stays_eq {s t : Slot S} (h : s.port.body = t.port.body) : stays A s = stays A t := by
  rw [Bool.eq_iff_iff, stays_iff, stays_iff, h]

theorem Reparametrization.same {l r} (h : List.Forall₂ (@Slot.Reparam S) l r) :
    SeparatingCut.bodies l = SeparatingCut.bodies r ∧ holes l = holes r := by
  induction h with
  | nil => simp
  | cons g _ ih => simp [g.body,g.inside,ih]

lemma LinearCombination.bodies_eq (t : LinearCombination c d F G K) :
    SeparatingCut.bodies F.slots = SeparatingCut.bodies G.slots ∧ SeparatingCut.bodies F.slots =
      SeparatingCut.bodies K.slots := by
  simp [t.combined_slots, t.left_slots, t.right_slots]

private lemma reparametrization_filter {l r : List (Slot S)} (p : List.Forall₂ Slot.Reparam l r) :
    List.Forall₂ Slot.Reparam (l.filter (stays A)) (r.filter (stays A)) := by
  induction p with
  | nil => exact .nil
  | @cons x y _ _ v _ i =>
    rw [List.filter_cons, List.filter_cons, stays_eq (A := A) v.body]
    split
    · exact .cons v i
    · exact i

lemma Reparametrization.restrictFilling (k : A.carrier ⊆ C.carrier) (p : F.Reparametrization G)
    (u v) :
    Filling.Reparametrization (F.restrictFilling k u) (G.restrictFilling k v) where
  slots := reparametrization_filter p.slots
  frame := p.frame.mono (by rw [F.restrictFilling_puncturedRegion]; exact fun x h => ⟨k h.1, h.2⟩)

lemma Substitution.partial (h : Filling.Substitution F G) :
    EqOn F.frame G.frame F.puncturedRegion :=
  fun x i => h.away ⟨i.1, fun u => i.2 ((mem_holes _).2
        ⟨h.substitution.parent, by simp [h.parent_slots], u⟩)⟩

lemma Substitution.bodies_subset (h : Filling.Substitution F G) :
    SeparatingCut.bodies G.slots ⊆ SeparatingCut.bodies F.slots := by
  simp only [h.parent_slots, h.child_slots, bodies_append, bodies_cons]
  exact union_subset_union_right _ (union_subset_union_left _ (by
    intro x v; obtain ⟨_, i, p⟩ := (mem_bodies _).1 v; exact h.substitution.under i p))

lemma Swap.via (k : Swap F G) : SignedPerm Slot.h F.slots G.slots k.sign := by
  rw [k.slots_eq, k.slots_swapped]; exact SignedPerm.swap ..

lemma Substitution.sameSide (h : Filling.Substitution F G) (p : Restrictable A F) {s}
    (i : s ∈ h.substitution.children) :
    stays A s = stays A h.substitution.parent := by
  rw [Bool.eq_iff_iff,stays_iff,stays_iff]; rcases p.side _ (show h.substitution.parent∈ F.slots by simp [h.parent_slots]) with k|k
  · exact ⟨fun _ => k, fun _ => (h.substitution.under i).trans k⟩
  have e : ¬h.substitution.parent.port.body ⊆ A.freeRegion := fun z =>
    Set.disjoint_left.mp k (A.freeRegion_subset (z (h.substitution.port.center_body S.orientation))) (h.substitution.port.center_body S.orientation)
  exact iff_of_false (fun q => Set.disjoint_left.mp k (A.freeRegion_subset
        (q (s.port.center_body S.orientation)))
    (h.substitution.under i (s.port.center_body S.orientation))) e

lemma Substitution.restrict_eq (h : Filling.Substitution F G) (k : A.carrier ⊆ C.carrier) (u v) :
    (F.restrictFilling k u).cls = (G.restrictFilling k v).cls := by
  rcases u.side _ (show h.substitution.parent ∈ F.slots by simp [h.parent_slots]) with m|m
  · have e := (stays_iff _ _).2 m
    apply respects.plug
    exact ⟨h.substitution, h.prefixSlots.filter (stays A), h.suffixSlots.filter (stays A), by simp [h.parent_slots,e], by
      have q : h.substitution.children.filter (stays A) = h.substitution.children :=
        List.filter_eq_self.mpr fun s p =>
        (h.sameSide u p).trans e
      simp [h.child_slots, q],
      h.away.mono (sdiff_subset_sdiff k Subset.rfl), h.body⟩
  have j : stays A h.substitution.parent = false :=
    Bool.eq_false_iff.mpr fun z => Set.disjoint_left.mp m
    (A.freeRegion_subset ((stays_iff _ _).1 z (h.substitution.port.center_body S.orientation))) (h.substitution.port.center_body S.orientation)
  have q : h.substitution.children.filter (stays A) = [] := List.filter_eq_nil_iff.mpr fun s i => by
    rw [h.sameSide u i, j]; decide
  apply respects.reparametrization
  exact .of_agree (by simp [h.parent_slots, h.child_slots, j, q]) (fun x hx => h.away
    (show x ∈ _ from ⟨k hx, fun t => Set.disjoint_left.mp m hx (h.substitution.port.inside_sub t)⟩))

variable (h : LinearCombination c d F G K) (a : A.carrier ⊆ C.carrier) (u : Restrictable A F)
  (v : Restrictable A G) (w : Restrictable A K)

private abbrev slot (x : S.ballData.Label h.link h.deg) := (Slot.mk h.port h.link h.deg x : Slot S)

private lemma LinearCombination.slot_eq (x) :
    stays A (slot h x) = stays A (slot h h.x) := stays_eq rfl

lemma LinearCombination.restrict_eq (e : h.port.body ⊆ A.freeRegion) :
    (F.restrictFilling a u).cls = c • (G.restrictFilling a v).cls +
      d • (K.restrictFilling a w).cls := by
  have k (x) : stays A (.mk h.port h.link h.deg x) = true :=
    (h.slot_eq x).trans ((stays_iff _ _).2 e)
  apply respects.linearCombination
  exact ⟨h.prefixSlots.filter (stays A), h.suffixSlots.filter (stays A), h.port, h.link, h.deg, h.x,
      h.y,
    by simp [h.combined_slots,k],by simp [h.left_slots,k],by simp [h.right_slots,k],h.left_frame.mono a,h.right_frame.mono a⟩

lemma LinearCombination.restrict_out (e : ¬ h.port.body ⊆ A.freeRegion) :
    (F.restrictFilling a u).cls = (G.restrictFilling a v).cls ∧ (F.restrictFilling a u).cls =
      (K.restrictFilling a w).cls := by
  have k (x) : stays A (.mk h.port h.link h.deg x) = false :=
    Bool.eq_false_iff.mpr (mt (stays_iff _ _).1 e)
  exact ⟨respects.reparametrization (.of_agree (by simp [h.combined_slots, h.left_slots, k])
        (h.left_frame.mono a)), respects.reparametrization
    (.of_agree (by simp [h.combined_slots,h.right_slots,k]) (h.right_frame.mono a))⟩

end Filling

namespace Gluing
variable {t : Gluing A B C} {F G K : Region.Filling C} {c d : ℂ}

namespace SplitsAlong
variable (u : SplitsAlong t F)

include t in
lemma off_union {x : S.X} (p : x ∈ A.edge) : x ∉ A.freeRegion ∪ B.freeRegion :=
  fun m => Set.disjoint_left.mp t.avoids p.1 (m.resolve_left p.2)
include u
private lemma leftEq (q : EqOn F.frame G.frame F.puncturedRegion)
    (x : S.X) (p : x ∈ A.edge) : G.frame =ᶠ[𝓝 x] A.boundaryFrame x := by
  by_cases g : x ∈ C.freeRegion
  · refine EventuallyEq.trans ?_ (u.left_boundary x p)
    filter_upwards [C.freeRegion_open.mem_nhds g, (bodies_closed _).isOpen_compl.mem_nhds
      (mt (fun m => u.avoids_cut m) (off_union (t := t) p) : x ∈ (bodies F.slots)ᶜ)] with y v k
    exact (q ⟨C.freeRegion_subset v, fun h => k (holes_subset _ h)⟩).symm
  have h := (show x ∈ C.edge from ⟨t.cover'.1 p.1, g⟩)
  exact (G.collar _ h).trans ((t.boundary_frame _).1 ⟨h, p.1⟩)

lemma congr (k : bodies G.slots ⊆ bodies F.slots) (q : EqOn F.frame G.frame F.puncturedRegion) :
    SplitsAlong t G := ⟨k.trans u.avoids_cut, u.leftEq q, u.rev.leftEq q⟩

end SplitsAlong

variable (t) (q : SplitsAlong t F) (f : SkeinModule A →ₗ[ℂ] SkeinModule B →ₗ[ℂ] M)

lemma evaluateSplit_via (v : SignedPerm Slot.h F.slots G.slots c)
    (e : EqOn F.frame G.frame C.carrier) (r : SplitsAlong t G) :
    t.evaluateSplit F q f = c • t.evaluateSplit G r f := by
  obtain ⟨x, p⟩ := SignedPerm.of_perm Slot.h (v.perm.filter (stays A))
  obtain ⟨y, k⟩ := SignedPerm.of_perm Slot.h (v.perm.filter (stays B))
  change SignedPerm Slot.h (t.leftPart F q).slots (t.leftPart G r).slots x at p
  change SignedPerm Slot.h (t.rightPart F q).slots (t.rightPart G r).slots y at k
  have d :=
    SignedPerm.unique ((t.reorder_splitSlots F q).trans (p.append k))
      (v.trans (t.reorder_splitSlots G r)) F.nodup
  unfold evaluateSplit
  rw [cls_via p (e.mono t.cover'.1), cls_via k (e.mono t.cover'.2)]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm y x, d]

lemma evaluateSplit_swap (h : Swap F G) (r : SplitsAlong t G) :
    t.evaluateSplit F q f = h.sign • t.evaluateSplit G r f :=
      t.evaluateSplit_via q f h.via h.frame_eq r

lemma evaluateSplit_reparametrization (h : Filling.Reparametrization F G) (r : SplitsAlong t G) :
    t.evaluateSplit F q f = t.evaluateSplit G r f := by
  unfold evaluateSplit leftPart rightPart
  rw [respects.reparametrization (h.restrictFilling _ q.left r.left), respects.reparametrization
      (h.restrictFilling _ q.right r.right),
    show sign t F = sign t G from sortSign_rel (fun _ _ p => ⟨p.h_eq, stays_eq p.body⟩) h.slots]

lemma evaluateSplit_plug (h : Filling.Substitution F G) (r : SplitsAlong t G) :
    t.evaluateSplit F q f = t.evaluateSplit G r f := by
  unfold evaluateSplit leftPart rightPart
  rw [h.restrict_eq _ q.left r.left, h.restrict_eq _ q.right r.right]
  congr 1
  unfold sign
  rw [h.parent_slots, h.child_slots]; exact (sortSign_block Slot.h (stays A) (x := h.substitution.parent) (fun _ v => h.sameSide q.left v)
    h.substitution.weight_children _ _).symm

lemma evaluateSplit_linearCombination (h : LinearCombination c d F G K) (v : SplitsAlong t G)
    (w : SplitsAlong t K) :
    t.evaluateSplit F q f = c • t.evaluateSplit G v f + d • t.evaluateSplit K w f := by
  have eq (x y) :
      sortSign Slot.h (stays A) (h.prefixSlots ++ Slot.mk h.port h.link h.deg x :: h.suffixSlots) =
      sortSign Slot.h (stays A) (h.prefixSlots ++ Slot.mk h.port h.link h.deg y :: h.suffixSlots) := by
    apply sortSign_block (l := [_]); exacts [fun z hz => (List.mem_singleton.mp hz).symm ▸ stays_eq rfl,
      by simp [Slot.h]]
  have u :
      f (t.leftPart F q).cls (t.rightPart F q).cls = c • f (t.leftPart G v).cls
        (t.rightPart G v).cls +
      d • f (t.leftPart K w).cls (t.rightPart K w).cls := by
    unfold leftPart rightPart
    rcases v.side _ (show Slot.mk h.port h.link h.deg h.x ∈ G.slots by simp [h.left_slots]) with z|z
    · have m := h.restrict_eq t.cover'.1 q.left v.left w.left z
      obtain ⟨a, b⟩ := h.restrict_out t.cover'.2 q.right v.right w.right (fun e =>
        Set.disjoint_left.mp t.freeDisjoint (z (h.port.center_body S.orientation)) (e (h.port.center_body S.orientation)))
      rw [← a, ← b, m]; simp
    have m := h.restrict_eq t.cover'.2 q.right v.right w.right z
    obtain ⟨a, b⟩ := h.restrict_out t.cover'.1 q.left v.left w.left (fun e =>
      Set.disjoint_left.mp t.freeDisjoint.symm (z (h.port.center_body S.orientation)) (e (h.port.center_body S.orientation)))
    rw [← a, ← b, m]; simp
  unfold evaluateSplit
  rw [u, show sign t G = sign t F from by unfold sign; rw [h.combined_slots,h.left_slots]; apply eq,
    show sign t K = sign t F from by unfold sign; rw [h.combined_slots,h.right_slots]; apply eq,
    smul_add, smul_comm _ c, smul_comm _ d]

end Gluing

end

end OAI.Geometry.Skein.Sector.Region

namespace OAI.Geometry.Skein.Sector.Region

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Filling Gluing
variable {S : Ambient} {A B C D E G : Region S} {M : Type*} [AddCommGroup M] [Module ℂ M]

private lemma filter_mono (a : A.freeRegion ⊆ B.freeRegion) (l : List (Slot S)) :
    (l.filter (stays B)).filter (stays A) = l.filter (stays A) := by
  rw [List.filter_filter]; congr 1; ext s
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, stays_iff]
  exact and_iff_left_of_imp (fun e => e.trans a)

lemma evaluateSplit_assoc (a : Gluing A D E) (b : Gluing D B G) (u : Gluing E B C)
    (v : Gluing A G C) (F : Region.Filling C)
    (p : u.SplitsAlong F) (q : v.SplitsAlong F) (r : a.SplitsAlong (u.leftPart F p))
      (s : b.SplitsAlong (v.rightPart F q))
    (f : SkeinModule E →ₗ[ℂ] SkeinModule B →ₗ[ℂ] M) (g : SkeinModule A →ₗ[ℂ] SkeinModule G →ₗ[ℂ] M)
    (h : ∀ (x : A.Filling) (y : D.Filling) (z : B.Filling), f (a.glueFilling x y).cls z.cls =
        g x.cls (b.glueFilling y z).cls) :
    u.evaluateSplit F p f = v.evaluateSplit F q g := by
  have tA :=
    F.restrictFilling_iter (B := A) a.cover'.1 a.left_free_subset u.cover'.1 p.left r.left q.left
  change a.leftPart (u.leftPart F p) r = v.leftPart F q at tA
  have tB :=
    F.restrictFilling_iter (B := B) b.cover'.2 b.right_free_subset v.cover'.2 q.right s.right
      p.right
  change b.rightPart (v.rightPart F q) s = u.rightPart F p at tB
  have tD : a.rightPart (u.leftPart F p) r = b.leftPart (v.rightPart F q) s := by
    refine Filling.ext ?_ rfl
    rw [rightPart_slots, leftPart_slots, leftPart_slots, rightPart_slots,
        filter_mono a.right_free_subset, filter_mono b.left_free_subset]
  have i := (u.reorder_splitSlots F p).trans ((a.reorder_splitSlots _ r).suffixWith _)
  have k := (v.reorder_splitSlots F q).trans ((b.reorder_splitSlots _ s).prefixWith _)
  rw [tA, tD, List.append_assoc] at i; rw [tB] at k
  have m := i.unique k F.nodup
  have e : (u.leftPart F p).cls = _ := (a.evaluateSplit_sew _ r).symm
  have w : (v.rightPart F q).cls = _ := (b.evaluateSplit_sew _ s).symm
  unfold evaluateSplit at *
  rw [e, w, tA, tB, tD]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, sewUnphased_cls, h, m]

open Filling
namespace Filling

def recast (e : A = B) (F : Region.Filling A) : Region.Filling B := e ▸ F

lemma same_slots (e : A = B) (F : Region.Filling A) : (recast e F).slots = F.slots := by
  cases e; rfl

lemma same_sheet (e : A = B) (F : Region.Filling A) : (recast e F).sheet = F.sheet := by
  cases e; rfl

end Filling

lemma evaluateSplit_swap (u : Gluing A B C) (v : Gluing D A C) (e : B = D)
    (f : SkeinModule A →ₗ[ℂ] SkeinModule B →ₗ[ℂ] M) (g : SkeinModule D →ₗ[ℂ] SkeinModule A →ₗ[ℂ] M)
    (h : ∀ (x : A.Filling) (y : B.Filling), f x.cls y.cls = koszulSign (weight Slot.h x.slots)
        (weight Slot.h y.slots) • g (recast e y).cls x.cls)
    (F : Region.Filling C) (p : u.SplitsAlong F) (q : v.SplitsAlong F) : u.evaluateSplit F p f =
      v.evaluateSplit F q g := by
  cases e
  have m := (u.reorder_splitSlots F p).trans (SignedPerm.block Slot.h _ _)
  have k := m.unique (v.reorder_splitSlots F q) F.nodup
  unfold evaluateSplit; rw [h, smul_smul, k]; rfl

end

end OAI.Geometry.Skein.Sector.Region
