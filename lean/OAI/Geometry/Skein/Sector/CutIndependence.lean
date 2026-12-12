import OAI.Geometry.Skein.Sector.SplitEvaluation
import OAI.Geometry.Skein.SeparatingCut.RegularSlice

/-!
Move the input balls away from a cut and put the filling in product form near it. Compatible
evaluations descend to a map on the skein module.
-/

namespace OAI.Geometry.Skein.Sector.Region

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Filling
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {S : Ambient} {A B C : Region S}
  (t : Gluing A B C) {m n : PositiveDiffeomorph S}
  {F G : Region.Filling C}
namespace Gluing

include t in
lemma union_sub : A.freeRegion ∪ B.freeRegion ⊆ C.freeRegion :=
  union_subset t.left_free_subset t.right_free_subset

namespace SplitsAlong
variable {t}

lemma push (q : SplitsAlong t F) (h : m.SupportedIn (A.freeRegion ∪ B.freeRegion)) :
    SplitsAlong t (F.push m (h.mono t.union_sub)) where
  avoids_cut := by rw [push_slots, push_bodies]; exact image_subset_iff.mpr fun x hx => h.mapsTo Subset.rfl (q.avoids_cut hx)
  left_boundary x p := (h.fixed (off_union (t := t) p) F.sheet).trans (q.left_boundary x p)
  right_boundary x p := (h.fixed (x := x) (union_comm B.freeRegion A.freeRegion ▸ off_union (t := t.rev) p) F.sheet).trans (q.right_boundary x p)

end SplitsAlong

private lemma disj_mem (p : Disjoint A.freeRegion B.freeRegion) (h : m.SupportedIn A.freeRegion)
    (x) :
    m.f x ∈ B.freeRegion ↔ x ∈ B.freeRegion := by
  by_cases k : x ∈ A.freeRegion
  · exact iff_of_false (Set.disjoint_left.mp p (h.mapsTo Subset.rfl k)) (Set.disjoint_left.mp p k)
  rw [h.apply k]

include t in
private lemma preserves_freeRegion (g : m.IsotopicIn A.freeRegion ∨ m.IsotopicIn B.freeRegion) :
    ∀ x, m.f x ∈ A.freeRegion ↔ x ∈ A.freeRegion := fun x =>
  g.elim (fun p => p.within.mem Subset.rfl) (fun p => disj_mem t.rev.freeDisjoint p.within x)

private lemma stays_push (a : ∀ x, m.f x ∈ A.freeRegion ↔ x ∈ A.freeRegion) (s : Slot S) :
    stays A (Slot.push m s) = stays A s := by
  rw [Bool.eq_iff_iff, stays_iff, stays_iff, Slot.push_port, pushPort_body, image_subset_iff]
  exact ⟨fun h z v => (a z).1 (h v), fun h z v => (a z).2 (h v)⟩

include t in
private lemma sign_push (h : m.SupportedIn C.freeRegion) (a : ∀ x, m.f x ∈ A.freeRegion ↔ x ∈
      A.freeRegion) :
    sign t F = sign t (F.push m h) := by
  unfold sign; rw [push_slots]
  refine sortSign_rel (R := fun s t => t = s.push m) (fun _ _ r => ?_)
    (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr (fun _ _ => rfl)))
  subst r
  exact ⟨rfl, (stays_push a _).symm⟩

lemma evaluateSplit_congr (a : F = G) (f : SkeinModule A →ₗ[ℂ] SkeinModule B →ₗ[ℂ] M) (u v) :
    evaluateSplit t F u f = evaluateSplit t G v f := by subst G; rfl

private lemma leftPart_push (p : SplitsAlong t F) (q : m.SupportedIn C.freeRegion)
    (w : SplitsAlong t (F.push m q))
    (g : m.IsotopicIn A.freeRegion ∨ m.IsotopicIn B.freeRegion) :
    (t.leftPart F p).cls = (t.leftPart (F.push m q) w).cls := by
  have h := stays_push (t.preserves_freeRegion g)
  have k : (t.leftPart (F.push m q) w).slots = (t.leftPart F p).slots.map (Slot.push m) := by
    rw [leftPart_slots, leftPart_slots, push_slots, List.filter_map, show stays A ∘ Slot.push m =
        stays A from funext h]
  rcases g with a|a
  · have hk : t.leftPart (F.push m q) w = (t.leftPart F p).push m a.within := Filling.ext k rfl
    exact (respects.move (t.leftPart F p) m a).trans (congrArg Filling.cls hk.symm)
  apply respects.reparametrization
  refine ⟨k.symm ▸ ?_, fun x e => ?_⟩
  · apply List.forall₂_map_right_iff.mpr
    exact List.forall₂_same.mpr fun s h =>
      Slot.reparam_of_same _ _ (pushPort_same m a.within (t.freeDisjoint.mono_left ((t.leftPart F p).slots_in h)))
  exact (a.within.fixed (Set.disjoint_left.mp t.avoids e.1) F.sheet).self_of_nhds.symm

private lemma evaluateSplit_leg (p : SplitsAlong t F) (q : m.SupportedIn C.freeRegion)
    (w : SplitsAlong t (F.push m q))
    (f : SkeinModule A →ₗ[ℂ] SkeinModule B →ₗ[ℂ] M) (g : m.IsotopicIn A.freeRegion ∨
        m.IsotopicIn B.freeRegion) :
    evaluateSplit t F p f = evaluateSplit t (F.push m q) w f := by
  unfold evaluateSplit
  rw [t.leftPart_push p q w g, t.sign_push q (t.preserves_freeRegion g)]
  rw [show (t.rightPart F p).cls = (t.rightPart (F.push m q) w).cls from t.rev.leftPart_push p.rev q
      w.rev g.symm]

theorem evaluateSplit_push (p : SplitsAlong t F) (g : m.IsotopicIn (A.freeRegion∪ B.freeRegion))
    (f : SkeinModule A →ₗ[ℂ] SkeinModule B →ₗ[ℂ] M) :
    evaluateSplit t F p f = evaluateSplit t (F.push m (g.within.mono t.union_sub))
      (p.push g.within) f := by
  obtain ⟨i, j, c, d, rfl⟩ := g.separated A.freeRegion_open B.freeRegion_open t.freeDisjoint
  let e := p.push (c.within.mono subset_union_left)
  let v := e.push (d.within.mono subset_union_right)
  exact (t.evaluateSplit_leg p _ e f (Or.inl c)).trans
    ((t.evaluateSplit_leg e _ v f (Or.inr d)).trans
      (t.evaluateSplit_congr (Filling.push_trans ..).symm f v _))

end Gluing

end

end OAI.Geometry.Skein.Sector.Region

namespace OAI.Geometry.Skein.Sector.Region

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Filling
variable {S : Ambient} {C : Region S} {I J M : Type*}

/-- Many cuts, not necessarily all, and possible positions for preparing and moving them. -/
structure CutSystem (C : Region S) (I J : Type*) where
  leftPart : I → Region S
  rightPart : I → Region S
  gluing i : Gluing (leftPart i) (rightPart i) C
  cutLocus : J → Set S.X
  closed j : IsClosed (cutLocus j)

namespace CutSystem

variable (p : CutSystem C I J)
  {k r : J} {i : I} {F G : Region.Filling C} {m : PositiveDiffeomorph S}

def Separates (i : I) (k : J) :=
  C.freeRegion \ p.cutLocus k ⊆ (p.leftPart i).freeRegion ∪ (p.rightPart i).freeRegion

def AvoidsCut (F : Region.Filling C) (k : J) := Disjoint (bodies F.slots) (p.cutLocus k)

structure PreparedCut (F : Region.Filling C) (k : J) where
  cut : I
  separates : p.Separates cut k
  motion : PositiveDiffeomorph S
  supports : motion.IsotopicIn (C.freeRegion ∩ p.cutLocus k)
  splitsAlong : Gluing.SplitsAlong (p.gluing cut) (F.push motion (supports.within.mono inter_subset_left))

structure Admissible : Prop where
  avoids (F : Set S.X) (k : F.Finite) : ∃ r, Disjoint F (p.cutLocus r)
  exposed {j : I} (A : Region.Filling C) (u : (p.gluing j).SplitsAlong A) : ∃ k, p.AvoidsCut A k ∧ p.Separates j k
  spare {k j : J} (A : Region.Filling C) : p.AvoidsCut A k → p.AvoidsCut A j → ∃ r, p.AvoidsCut A r ∧
    Disjoint (p.cutLocus r) (p.cutLocus k) ∧ Disjoint (p.cutLocus r) (p.cutLocus j)
  prepare j (A : Region.Filling C) : p.AvoidsCut A j → Nonempty (p.PreparedCut A j)

def HasAvoidingCut (F : Region.Filling C) := ∃ k, p.AvoidsCut F k

variable {p}
section
variable [AddCommGroup M] [Module ℂ M]

structure CompatibleEvaluations (p : CutSystem C I J) (M : Type*) [AddCommGroup M]
    [Module ℂ M] where
  evalPair i : SkeinModule (p.leftPart i) →ₗ[ℂ] SkeinModule (p.rightPart i) →ₗ[ℂ] M
  independent : ∀ (x y : I) (F : Region.Filling C) (u v), (p.gluing x).evaluateSplit F u (evalPair x) = (p.gluing y).evaluateSplit F v (evalPair y)

namespace CompatibleEvaluations
variable (f : CompatibleEvaluations p M)

abbrev evalPrepared (a : p.PreparedCut F k) :=
  (p.gluing a.cut).evaluateSplit _ a.splitsAlong (f.evalPair a.cut)

lemma consistent {x y} (e : F = G) (u v) :
    (p.gluing x).evaluateSplit F u (f.evalPair x) = (p.gluing y).evaluateSplit G v
      (f.evalPair y) := by
  subst G; exact f.independent ..

lemma vacant_push (g : p.AvoidsCut F k) (d : m.IsotopicIn (C.freeRegion \ p.cutLocus k)) :
    p.AvoidsCut (F.push m (d.within.mono sdiff_subset)) k := by
  apply Set.disjoint_left.mpr
  rw [Filling.push_slots, push_bodies]
  rintro _ ⟨x, hx, rfl⟩ y
  exact (d.within.mapsTo Subset.rfl (show x ∈ _ from ⟨F.bodies hx, Set.disjoint_left.mp g hx⟩)).2 y

lemma evalPrepared_push (a : p.PreparedCut F k) (e : m.IsotopicIn (C.freeRegion \ p.cutLocus k)) :
    f.evalPrepared a = (p.gluing a.cut).evaluateSplit _ (a.splitsAlong.push
        (e.within.mono a.separates)) (f.evalPair a.cut) :=
  (p.gluing a.cut).evaluateSplit_push a.splitsAlong (e.mono a.separates) _

lemma push_comm {m n : PositiveDiffeomorph S} {u v t a} (e : Disjoint (p.cutLocus k) (p.cutLocus r))
    (i : m.SupportedIn (C.freeRegion ∩ p.cutLocus k)) (j : n.SupportedIn
        (C.freeRegion∩p.cutLocus r)) :
    (F.push m u).push n v = (F.push n t).push m a := by
  have h := PositiveDiffeomorph.commute i j (e.mono inter_subset_right inter_subset_right)
  have k {m' n' : PositiveDiffeomorph S} (p a) (h : m'=n') : F.push m' p = F.push n' a := by cases h; rfl
  exact (Filling.push_trans ..).symm.trans ((k _ _ h).trans (Filling.push_trans ..))

lemma screen_sep {r k : J} (e : Disjoint (p.cutLocus k) (p.cutLocus r)) :
    C.freeRegion ∩ p.cutLocus k ⊆ C.freeRegion \ p.cutLocus r := fun _ m => ⟨m.1,
        Set.disjoint_left.mp e m.2⟩

lemma evalPrepared_disjoint (e : Disjoint (p.cutLocus k) (p.cutLocus r)) (a : p.PreparedCut F k)
    (b : p.PreparedCut F r) :
    f.evalPrepared a = f.evalPrepared b := by
  rw [f.evalPrepared_push a (b.supports.mono (screen_sep e.symm)), f.evalPrepared_push b
      (a.supports.mono (screen_sep e))]
  exact f.consistent (push_comm e a.supports.within b.supports.within) _ _

variable (W : p.Admissible)
include W

lemma evalPrepared_independent (g : p.AvoidsCut F k) (h : p.AvoidsCut F r) (a : p.PreparedCut F k)
    (b : p.PreparedCut F r) :
    f.evalPrepared a = f.evalPrepared b := by
  obtain ⟨w, t, x, y⟩ := W.spare F g h; obtain ⟨c⟩ := W.prepare w F t
  exact (f.evalPrepared_disjoint x.symm a c).trans (f.evalPrepared_disjoint y c b)

private lemma exists_common_value (h : p.HasAvoidingCut F) :
    ∃ z, ∀ k, p.AvoidsCut F k → ∀ A : p.PreparedCut F k, z = f.evalPrepared A := by
  obtain ⟨k, v⟩ := h; obtain ⟨h⟩ := W.prepare k F v
  exact ⟨f.evalPrepared h, fun k a j => f.evalPrepared_independent W v a h j⟩

open Classical in
protected def evalAtCut (F : Region.Filling C) : M :=
  if e : p.HasAvoidingCut F then (f.exists_common_value W e).choose else 0

lemma evalAtCut_eq (u : p.AvoidsCut F k) (a : p.PreparedCut F k) :
    f.evalAtCut W F = f.evalPrepared a := by
  unfold CompatibleEvaluations.evalAtCut; have e : p.HasAvoidingCut F := ⟨k, u⟩
  rw [dite_eq_left e]; exact (f.exists_common_value W e).choose_spec k u a

lemma evalAtCut_split (a : (p.gluing i).SplitsAlong F) :
    f.evalAtCut W F = (p.gluing i).evaluateSplit F a (f.evalPair i) := by
  obtain ⟨k, d, r⟩ := W.exposed F a
  let x : p.PreparedCut F k := ⟨i, r, PositiveDiffeomorph.refl S, PositiveDiffeomorph.isotopicIn_refl, by rw [Filling.push_refl]; exact a⟩
  rw [f.evalAtCut_eq W d x]
  exact f.consistent (F.push_refl _) x.splitsAlong _

lemma evalAtCut_push_off_cut (v : p.AvoidsCut F k) (e : m.IsotopicIn (C.freeRegion\p.cutLocus k)) :
    f.evalAtCut W F = f.evalAtCut W (F.push m (e.within.mono sdiff_subset)) := by
  obtain ⟨a⟩ := W.prepare k F v
  have s := CompatibleEvaluations.vacant_push v e
  have b := a.splitsAlong.push (e.within.mono a.separates)
  have k :=
    PositiveDiffeomorph.commute a.supports.within e.within (Set.disjoint_left.mpr
        (fun x p t => t.2 p.2))
  have r {m' n' : PositiveDiffeomorph S} (g h) (p : m'=n') : F.push m' g = F.push n' h := by cases p; rfl
  have t :
      (F.push a.motion (a.supports.within.mono inter_subset_left)).push m
        ((e.within.mono a.separates).mono (p.gluing a.cut).union_sub) =
      (F.push m (e.within.mono sdiff_subset)).push a.motion (a.supports.within.mono inter_subset_left) :=
    (Filling.push_trans ..).symm.trans ((r _ _ k).trans (Filling.push_trans ..))
  let j : p.PreparedCut _ _ := {cut := a.cut, separates := a.separates, motion := a.motion, supports := a.supports, splitsAlong := t ▸ b}
  rw [f.evalAtCut_eq W v a, f.evalAtCut_eq W s j, f.evalPrepared_push a e]
  exact f.consistent t _ j.splitsAlong

end CompatibleEvaluations
end

private lemma persists {K : Set S.X} {γ : SmoothFamily S} {t : ℝ} (hk : IsCompact K)
    (e : Disjoint ((γ.step t).f '' K) (p.cutLocus k)) :
    ∃ U : Set ℝ, ∃ V : Set S.X, IsOpen U ∧ IsOpen V ∧ t ∈ U ∧ K ⊆ V ∧
      ∀ w ∈ U, Disjoint ((γ.step w).f '' V) (p.cutLocus k) := by
  let f (z : ℝ × S.X) := (γ.step z.1).f z.2
  have o : IsOpen (f ⁻¹' (p.cutLocus k)ᶜ) := (p.closed k).isOpen_compl.preimage γ.smooth.continuous
  obtain ⟨U, V, a, b, c, g, q⟩ := generalized_tube_lemma (isCompact_singleton (x := t)) hk o
    (fun y hy => by
      change (γ.step y.1).f y.2 ∉ _; rw [show y.1 = t from hy.1]; exact Set.disjoint_left.mp e (mem_image_of_mem _ hy.2))
  exact ⟨U, V, a, b, c rfl, g, fun w m => Set.disjoint_left.mpr (by rintro _ ⟨y, i, rfl⟩; exact @q (w, y) ⟨m, i⟩)⟩

variable (W : Admissible p)
namespace CompatibleEvaluations
variable [AddCommGroup M] [Module ℂ M] (f : CompatibleEvaluations p M)

private lemma push_eq {n} (F : Region.Filling C) (e : m = n) (u v) : F.push m u = F.push n v := by
  cases e; rfl

lemma locally_constant_evalAtCut (γ : SmoothFamily S) (g : γ.Inside C.freeRegion)
    (F : Region.Filling C) (t : ℝ)
    (e : p.HasAvoidingCut (F.push (γ.step t) (g.each t))) :
    ∀ᶠ w in 𝓝 t, f.evalAtCut W (F.push _ (g.each w)) = f.evalAtCut W (F.push _ (g.each t)) := by
  obtain ⟨j, h⟩ := e
  obtain ⟨k, w, a, -⟩ := W.spare _ h h
  have l : Disjoint ((γ.step t).f '' bodies F.slots) (p.cutLocus k) := by simpa [AvoidsCut,push_bodies] using w
  obtain ⟨U, V, ho, _, m, b, q⟩ := persists (bodies_compact _) l
  filter_upwards [ho.mem_nhds m, SmoothFamily.fragment g (p.closed _) (p.closed _) a.symm t] with v
    d h'
  obtain ⟨r, s, i, z, j⟩ := h'
  have c : p.AvoidsCut (F.push _ (g.each v)) k := by
    simpa [AvoidsCut, push_bodies] using (q v d).mono_left (image_mono b)
  rw [f.evalAtCut_push_off_cut W h i, f.evalAtCut_push_off_cut W c z]
  exact congrArg (f.evalAtCut W) ((Filling.push_trans ..).symm.trans
      ((push_eq _ j.symm _ _).trans (Filling.push_trans ..)))

lemma evalAtCut_path (γ : SmoothFamily S) (g : γ.Inside C.freeRegion) (F : Region.Filling C)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, p.HasAvoidingCut (F.push _ (g.each t))) :
    f.evalAtCut W (F.push _ (g.each 0)) = f.evalAtCut W (F.push _ (g.each 1)) := by
  have h : IsLocallyConstant fun t : Icc (0 : ℝ) 1 => f.evalAtCut W (F.push _ (g.each t.val)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun t => continuous_subtype_val.continuousAt.eventually
      (f.locally_constant_evalAtCut W γ g F t (e t t.prop))
  exact h.apply_eq_of_preconnectedSpace ⟨0, by simp⟩ ⟨1, by simp⟩

end CompatibleEvaluations

namespace Admissible
include W
section aux
variable (γ : SmoothFamily S) (g : γ.Inside C.freeRegion)
variable (F : Region.Filling C)

private abbrev centers := (fun s : Slot S => s.port.center S.orientation) '' {s | s ∈ F.slots}
local notation "K" => (centers F)
private lemma locally_disjoint_cut (t : ℝ) :
    ∃ (k : J) (U : Set ℝ) (V : Set S.X), IsOpen U ∧ IsOpen V ∧ t ∈ U ∧
      K ⊆ V ∧ ∀ w ∈ U, Disjoint ((γ.step w).f '' V) (p.cutLocus k) := by
  obtain ⟨k, v⟩ :=
    W.avoids _ (show (((γ.step t).f) '' K).Finite from (F.slots.finite_toSet.image _).image _)
  exact ⟨k, persists (F.slots.finite_toSet.image _).isCompact v⟩

private lemma uniform_cut_neighborhood : ∃ U, IsOpen U ∧ K ⊆ U ∧
    ∀ w ∈ Icc (0 : ℝ) 1, ∃ k, Disjoint ((γ.step w).f '' U) (p.cutLocus k) := by
  choose k V U a b c d h using W.locally_disjoint_cut γ F
  obtain ⟨t, s⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_finite_subcover V a
    (fun x _ => Set.mem_iUnion.mpr ⟨x, c x⟩)
  use ⋂ i ∈ t, U i
  refine ⟨isOpen_biInter_finset (fun i _ => b i), (fun _ q => Set.mem_iInter₂.mpr fun i _ => d i q),
      fun w g => ?_⟩
  obtain ⟨i, j, e⟩ := Set.mem_iUnion₂.mp (s g); exact ⟨k i, (h i w e).mono_left (image_mono
    (fun x m => Set.mem_iInter₂.mp m i j))⟩

lemma exists_avoiding_route :
    ∃ (δ : SmoothFamily S), δ.step 0 = PositiveDiffeomorph.refl S ∧ ∃ (h : δ.Inside C.freeRegion),
    (∀ t, (δ.step t).f '' bodies F.slots ⊆ bodies F.slots) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, p.HasAvoidingCut ((F.push (δ.step 1) (h.each 1)).push (γ.step t)
        (g.each t)) := by
  obtain ⟨U, u, v, j⟩ := W.uniform_cut_neighborhood γ F
  obtain ⟨δ, z, i, k, a⟩ := compress_slots _ C.freeRegion_open.isClosed_compl
    (disjoint_compl_left.mono_right F.bodies) F.apart (fun s h => u.mem_nhds (v ⟨s, h, rfl⟩))
  refine ⟨δ, z, i, fun t => image_subset_iff.mpr (fun x p => ?_), fun t h => ?_⟩
  · obtain ⟨s, p, m⟩ := (mem_bodies _).1 p; exact (mem_bodies _).2 ⟨s, p, k s p t m⟩
  obtain ⟨w, h⟩ := j t h
  use w
  simp only [AvoidsCut, Filling.push_slots, push_bodies]
  apply h.mono_left
  apply image_mono
  refine image_subset_iff.mpr (fun x q => ?_); obtain ⟨s, e, x'⟩ := (mem_bodies _).1 q; exact a s e x'

end aux

set_option backward.isDefEq.respectTransparency false in
lemma move_to_avoiding_cut (F : Region.Filling C) :
    ∃ (m : PositiveDiffeomorph S) (e : m.IsotopicIn C.freeRegion), p.HasAvoidingCut
      (F.push m e.within) := by
  let q : (SmoothFamily.still (PositiveDiffeomorph.refl S)).Inside C.freeRegion :=
    SmoothFamily.Inside.still PositiveDiffeomorph.isotopicIn_refl.within
  obtain ⟨γ, z, h, _, e⟩ := W.exists_avoiding_route _ q F
  refine ⟨γ.step 1, h.isotopicIn z, ?_⟩
  have b := e 0 (by simp); change p.HasAvoidingCut ((F.push _ _).push (PositiveDiffeomorph.refl S) _) at b; rwa [Filling.push_refl] at b

lemma move_to_split_filling (F : Region.Filling C) :
    ∃ (m : PositiveDiffeomorph S) (e : m.IsotopicIn C.freeRegion) (i : I),
    (p.gluing i).SplitsAlong (F.push m e.within) := by
  obtain ⟨m, e, k, h⟩ := W.move_to_avoiding_cut F; obtain ⟨a⟩ := W.prepare k _ h
  have w := Filling.push_trans m a.motion e.within F (a.supports.within.mono inter_subset_left)
  refine ⟨_, e.trans (a.supports.mono inter_subset_left), a.cut, ?_⟩; rw [w]; exact a.splitsAlong

end Admissible
end CutSystem

end

end OAI.Geometry.Skein.Sector.Region

namespace OAI.Geometry.Skein.Sector.Region.CutSystem.CompatibleEvaluations

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Filling
variable {M I J : Type*} [AddCommGroup M] [Module ℂ M] {S : Ambient} {C : Region S}
    {t : CutSystem C I J} (p : t.Admissible) (f : t.CompatibleEvaluations M)
    {m n : PositiveDiffeomorph S}

private lemma transport_eq (F : Region.Filling C) (e : m = n) (u v) : F.push m u = F.push n v := by
  cases e; rfl

lemma evalAtCut_endpoints (γ : SmoothFamily S) (g : γ.Inside C.freeRegion) (F : Region.Filling C)
    (e : t.HasAvoidingCut (F.push _ (g.each 0))) (d : t.HasAvoidingCut (F.push _ (g.each 1))) :
    f.evalAtCut p (F.push _ (g.each 0)) = f.evalAtCut p (F.push _ (g.each 1)) := by
  obtain ⟨δ, z, h, b, k⟩ := p.exists_avoiding_route γ g F
  have leg (m : PositiveDiffeomorph S) (q : m.SupportedIn C.freeRegion)
      (e : t.HasAvoidingCut (F.push m q)) :
      f.evalAtCut p (F.push m q) = f.evalAtCut p ((F.push _ (h.each 1)).push m q) := by
    let v : (δ.trans (SmoothFamily.still m)).Inside C.freeRegion := h.trans (.still q)
    have s (x : ℝ) : F.push _ (v.each x) = (F.push _ (h.each x)).push m q := Filling.push_trans ..
    have u (x : ℝ) : t.HasAvoidingCut (F.push _ (v.each x)) := by
      rw [s]
      obtain ⟨w, j⟩ := e
      refine ⟨w, ?_⟩
      rw [AvoidsCut, Filling.push_slots, push_bodies] at j
      simp only [AvoidsCut, Filling.push_slots, push_bodies]; exact j.mono_left (image_mono (b x))
    have l := f.evalAtCut_path p _ v F (fun x _ => u x)
    rw [s, s, show F.push _ (h.each 0) =
        F from (transport_eq F z _ PositiveDiffeomorph.isotopicIn_refl.within).trans
        (F.push_refl _)] at l
    exact l
  rw [leg _ _ e, leg _ _ d]; exact f.evalAtCut_path p γ g _ k

lemma evalAtCut_push (F : Region.Filling C) (h : m.IsotopicIn C.freeRegion) (e : t.HasAvoidingCut F)
    (j : t.HasAvoidingCut (F.push m h.within)) :
    f.evalAtCut p F = f.evalAtCut p (F.push m h.within) := by
  obtain ⟨γ, z, v, k⟩ := h.route
  have n :=
    (transport_eq F z (k.each 0) PositiveDiffeomorph.isotopicIn_refl.within).trans (F.push_refl _)
  have t' := transport_eq F v (k.each 1) h.within
  rw [← n] at e
  have u := f.evalAtCut_endpoints p γ k F e (t'.symm ▸ j); rwa [n, t'] at u

private lemma exists_invariant_value (F : Region.Filling C) :
    ∃ x : M, ∀ (m : PositiveDiffeomorph S) (h : m.IsotopicIn C.freeRegion),
    t.HasAvoidingCut (F.push m h.within) → x = f.evalAtCut p (F.push m h.within) := by
  obtain ⟨m, h, g⟩ := p.move_to_avoiding_cut F
  use f.evalAtCut p (F.push m h.within)
  intro n i d
  have j := h.symm.trans i
  have a :=
    (by rw [← PositiveDiffeomorph.trans_assoc, PositiveDiffeomorph.trans_symm, PositiveDiffeomorph.refl_trans] : m.trans (m.symm.trans n) = n)
  have k := (Filling.push_trans m _ h.within F j.within).symm.trans (transport_eq F a _ i.within)
  rw [f.evalAtCut_push p _ j g (k.symm ▸ d), k]

def evaluate (F : Region.Filling C) := (exists_invariant_value p f F).choose

lemma evaluate_push (F : Region.Filling C) (m : PositiveDiffeomorph S)
    (p' : m.IsotopicIn C.freeRegion) :
    f.evaluate p F = f.evaluate p (F.push m p'.within) := by
  obtain ⟨n, h, g⟩ := p.move_to_avoiding_cut (F.push m p'.within)
  have e := Filling.push_trans m n p'.within F h.within
  unfold evaluate; rw [(exists_invariant_value _ _ _).choose_spec _ h g, (exists_invariant_value _ _ _).choose_spec _ (p'.trans h) (e.symm ▸ g), e]

lemma evaluate_split (i : I) (F : Region.Filling C) (h : (t.gluing i).SplitsAlong F) :
    f.evaluate p F = (t.gluing i).evaluateSplit F h (f.evalPair i) := by
  obtain ⟨k, d, _⟩ := p.exposed F h
  have v : t.HasAvoidingCut F := ⟨_, d⟩
  rw [evaluate, (exists_invariant_value p f F).choose_spec (.refl S) PositiveDiffeomorph.isotopicIn_refl (by rw [Filling.push_refl]; exact v), Filling.push_refl]
  exact f.evalAtCut_split p h

lemma respects_relations {F : Region.Filling C} {i} (p' : m.IsotopicIn C.freeRegion)
    (h : (t.gluing i).SplitsAlong (F.push m p'.within)) :
    f.evaluate p F = (t.gluing i).evaluateSplit _ h (f.evalPair i) :=
      (f.evaluate_push p F m p').trans (f.evaluate_split p ..)

lemma respects_evaluation : Filling.Respects (f.evaluate p) where
  move := f.evaluate_push p
  reparametrization {F G} h := by
    obtain ⟨m, v, w, d⟩ := p.move_to_split_filling F
    have u := h.push m v.within
    rw [f.respects_relations p v d, f.respects_relations p v
        (d.congr (Filling.Reparametrization.same u.slots).1.ge u.frame)]
    exact (t.gluing w).evaluateSplit_reparametrization _ _ u _
  plug {F G} h := by
    obtain ⟨m, v, w, d⟩ := p.move_to_split_filling F
    let u := h.push m v.within
    rw [f.respects_relations p v d, f.respects_relations p v (d.congr u.bodies_subset u.partial)]
    exact (t.gluing w).evaluateSplit_plug _ _ u _
  swap {F G} h := by
    obtain ⟨m, v, w, d⟩ := p.move_to_split_filling F
    let j := h.push m v.within
    rw [f.respects_relations p v d, f.respects_relations p v (d.congr (by unfold SeparatingCut.bodies; simp only [j.via.perm.mem_iff]; exact Subset.rfl)
      (fun x u => j.frame_eq u.1))]
    exact (t.gluing w).evaluateSplit_swap _ _ j _
  linearCombination {c d F G K} h := by
    obtain ⟨m, v, i, k⟩ := p.move_to_split_filling F
    let u := h.push m v.within
    rw [f.respects_relations p v k, f.respects_relations p v (k.congr u.bodies_eq.1.ge
          (fun x k => u.left_frame k.1)),
      f.respects_relations p v (k.congr u.bodies_eq.2.ge (fun x k => u.right_frame k.1))]
    exact (t.gluing i).evaluateSplit_linearCombination _ _ u _ _

/-- The resulting linear map on the unlifted patch. -/
def inducedMap : SkeinModule C →ₗ[ℂ] M := SkeinModule.lift (f.respects_evaluation p)

theorem inducedMap_sew (i) (x y) :
    inducedMap p f ((t.gluing i).sewUnphased x y) = f.evalPair i x y := by
  let L :=
    (LinearMap.llcomp ℂ (SkeinModule (t.rightPart i)) (SkeinModule C) M (inducedMap p f)).comp
      (t.gluing i).sewUnphased
  have e : L = f.evalPair i := SkeinModule.linear_ext fun x => SkeinModule.linear_ext fun y => by
    change inducedMap p f ((t.gluing i).sewUnphased x.cls y.cls) = _
    rw [Gluing.sewUnphased_cls, inducedMap, SkeinModule.lift_cls, f.evaluate_split p _ _
        ((t.gluing i).glueFilling_splitsAlong x y)]
    exact (t.gluing i).evaluateSplit_glueFilling ..
  exact LinearMap.congr_fun (LinearMap.congr_fun e x) y

end

end OAI.Geometry.Skein.Sector.Region.CutSystem.CompatibleEvaluations
