import OAI.Geometry.Skein.BallSplitting
import OAI.Geometry.Skein.DiskInsertion

/-!
Relations for reparametrization, graded permutation and ball insertion imply invariance under
isotopies supported in the interior.
-/

/-! ## Factor moves relative to any fixed collection of neighborhoods -/

namespace OAI.Geometry.Skein.SeparatingCut.Fragmentation

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient} {V : Set S.X} (U : Set (Set S.X))

inductive Factors (U : Set (Set S.X)) : PositiveDiffeomorph S → Prop
  | refl : Factors U (PositiveDiffeomorph.refl S)
  | of_support (W : Set S.X) (u : W∈U) (m : PositiveDiffeomorph S) (w : m.SupportedIn W) : Factors U m
  | trans {k m} : Factors U k → Factors U m → Factors U (k.trans m)

lemma Factors.inverse {U : Set (Set S.X)} {m : PositiveDiffeomorph S} (w : Factors U m) :
    Factors U m.symm := by
  induction w with
  | refl => exact .refl
  | of_support a b c d => exact .of_support a b _ d.symm
  | trans i j p q=> exact q.trans p

variable (ρ : SmoothFamily S) {t : ℝ}

private structure Cutoff where
  W : Set S.X
  within : W ∈ U
  f : S.X→ ℝ
  smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f
  off (x : S.X) : x ∉ W → ∀ᶠ y in 𝓝 x, f y = 0

namespace Cutoff
variable {U} (l : List (Cutoff U))

private def combined : List (Cutoff U) → S.X→ℝ
  | [] => 0
  | h::t => fun x=> combined t x + h.f x * (1 - combined t x)

private lemma zero_combined : combined ([] : List (Cutoff U)) = 0 := rfl

private lemma combined_smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (combined l) := by
 induction l with
 | nil => exact contMDiff_const
 | cons h t ih => exact ih.add (h.smooth.mul (contMDiff_const.sub ih))

private lemma combined_eq_one (w : Cutoff U) (x) (h : w ∈ l) (v : w.f x = 1) :
    combined l x = 1 := by
 induction l with
 | nil => simp at h
 | cons i t ih =>
   rcases List.mem_cons.mp h with a|b
   · subst i; simp only [combined, v]; ring
   simp only [combined, ih b]; ring

variable (e : ρ.step t = PositiveDiffeomorph.refl S)
include e
private lemma factors_near_time : ∀ᶠ r in 𝓝 t, ∃ m : PositiveDiffeomorph S, Factors U m ∧
      ∀ x, m.f x = (ρ.step (towards t r (combined l x))).f x := by
 induction l with
 | nil =>
   refine Eventually.of_forall fun r => ⟨.refl S, .refl, fun x => ?_⟩; simp [zero_combined, towards, e]
 | cons v l ih =>
   let f (p : ℝ × S.X) := (ρ.step (towards t p.1 (combined (v::l) p.2))).f p.2
   have sm : ContMDiff (TimeProductModel AmbientSpace) (𝓡 4) ∞ f := by
     exact ρ.smooth.comp (f := fun p : ℝ × S.X => (towards t p.1 (combined (v::l) p.2), p.2))
       ((contMDiff_const.add (((combined_smooth (v::l)).comp contMDiff_snd).mul (contMDiff_fst.sub contMDiff_const))).prodMk contMDiff_snd)
   have j :=
     FamilyInverse.exists_local_route (a := f) (fun _ => Eventually.of_forall sm) (t := t)
       (fun x => by simp [f, towards, e, PositiveDiffeomorph.refl])
   filter_upwards [ih, j] with r i j
   obtain ⟨m, i, h⟩ := i; obtain ⟨γ, H, y⟩ := j
   let n:= γ.step 1; have d (x): n.f x=f (r,x):= by unfold n; rw [y,smoothInterpolate_one]
   let g := n.trans m.symm
   refine ⟨n, ?_, fun x => d x⟩; have k : g.SupportedIn v.W := by
     intro x b; filter_upwards [v.off x b] with x l
     suffices d : n.f x=m.f x by simp only [g,PositiveDiffeomorph.trans_apply,d,id_eq,PositiveDiffeomorph.symm_f,Diffeomorph.symm_apply_apply]
     simp only [d, h, f, combined, l, zero_mul, add_zero]
   rw [← show g.trans m =
       n from by rw [show g = n.trans m.symm from rfl, PositiveDiffeomorph.trans_assoc, PositiveDiffeomorph.symm_trans, PositiveDiffeomorph.trans_refl]]
   exact Factors.trans (.of_support v.W v.within g k) i

end Cutoff

variable (cover : ∀ x ∈ V, ∃ W ∈ U, IsOpen W ∧ x ∈ W)
include cover
private lemma exists_cutoff_cover (K : Set S.X) (k : K ⊆ V) (c : IsCompact K) :
    ∃ t : List (Cutoff U), ∀ x ∈ K, Cutoff.combined t x = 1 := by
 classical
 have j : ∀ x : K, ∃ l : Cutoff U, ∀ᶠ y in 𝓝 x.val, l.f y = 1 := by
   intro x; obtain ⟨W, d, i, w⟩ := cover _ (k x.prop)
   obtain ⟨f, sm, _, e, m⟩ :=
     Manifold.exists_smooth_cutoff (𝓡 4) i.isClosed_compl (isClosed_singleton (x := x.val))
       (Set.disjoint_singleton_right.mpr (not_not.mpr w))
   exact ⟨⟨W, d, f, sm, e⟩, m x.val rfl⟩
 choose l h using j
 let s := fun x : K => interior ((l x).f ⁻¹' {1})
 have m (x : K) : x.val ∈ s x := mem_interior_iff_mem_nhds.mpr (h x)
 obtain ⟨t, e⟩ :=
   c.elim_finite_subcover s (fun _ => isOpen_interior) (fun x a => mem_iUnion.mpr ⟨⟨x, a⟩,
         m ⟨x, a⟩⟩)
 refine ⟨t.toList.map l, fun x a => ?_⟩; obtain ⟨y, b, i⟩ := mem_iUnion₂.mp (e a); exact Cutoff.combined_eq_one _ _ _ (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr b, rfl⟩) (show (l y).f x = 1 from interior_subset (s := (l y).f ⁻¹' {1}) i)

theorem factors_of_isotopic {m : PositiveDiffeomorph S} (e : m.IsotopicIn V) : Factors U m := by
 classical
 obtain ⟨γ, w⟩ := e
 let q : SmoothFamily S :=
   ⟨fun t => ⟨γ.step t, positive_step S.orientation γ t⟩, γ.smooth, γ.smooth_inv⟩
 let A (x : S.X) := ∀ v, (q.step v).f x = x
 let K := (interior (Set.ofPred A))ᶜ
 have k : K ⊆ V := fun x p => of_not_not fun v => p (mem_interior_iff_mem_nhds.mpr (w x v))
 obtain ⟨l, u⟩ := exists_cutoff_cover U cover K k isOpen_interior.isClosed_compl.isCompact
 have s : IsLocallyConstant (fun t => Factors U (q.step t)) := by
   refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_

   let P := (SmoothFamily.still (q.step t).symm).trans q
   filter_upwards [Cutoff.factors_near_time P l (t := t) (PositiveDiffeomorph.symm_trans _)] with r
     j
   obtain ⟨p, a, b⟩ := j
   have y : P.step r = p := by
     refine PositiveDiffeomorph.ext (Diffeomorph.ext fun x => ?_)
     rw [b x]
     by_cases v : x ∈ K
     · rw [u x v, towards]; simp
     have d (r : ℝ) : (q.step r).f x = x := (interior_subset (s := Set.ofPred A) (of_not_not v)) r
     have j0 : (q.step t).f.symm x = x :=
       (congrArg (fun z => (q.step t).f.symm z) (d t).symm).trans ((q.step t).f.symm_apply_apply x)
     have g (v) : (P.step v).f x=x := by change (q.step v).f ((q.step t).f.symm x)=x; rw [j0,d]
     rw [g, g]
   have v : (q.step t).trans p=q.step r := by rw [←y]; change (q.step t).trans ((q.step t).symm.trans _)=_; rw [← PositiveDiffeomorph.trans_assoc, PositiveDiffeomorph.trans_symm, PositiveDiffeomorph.refl_trans]
   refine propext ⟨fun d => ?_, fun d => v ▸ d.trans a⟩
   have g' := d.trans a.inverse; rw [← v, PositiveDiffeomorph.trans_assoc, PositiveDiffeomorph.trans_symm, PositiveDiffeomorph.trans_refl] at g'; exact g'
 have h : Factors U (q.step 0) :=
   (show q.step 0 = PositiveDiffeomorph.refl S from PositiveDiffeomorph.ext γ.starts).symm ▸
     Factors.refl
 exact (show q.step 1 = m from PositiveDiffeomorph.ext γ.ends) ▸
   (s.apply_eq_of_preconnectedSpace 0 1 ▸ h : Factors U (q.step 1))

end

end OAI.Geometry.Skein.SeparatingCut.Fragmentation

/-! ## Ball-local shifts without `pushforward` laws -/

namespace OAI.Geometry.Skein.RelativeIsotopy.LocalRelations

open scoped ContDiff _root_.Manifold _root_.Topology Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading BallSplitting SeparatingCut
open Sector Sector.Region Sector.Region.Filling
noncomputable section

open BallSplitting.Substitution BallSplitting.Substitution.BallExterior
variable {S : Ambient} {P : Region S} {f : EmbeddedBall S.orientation}
  {l r : List (SeparatingCut.Slot S)} {L : FramedLink} {D : Region.Filling P}

theorem reco_of_insertion (b : BallCut D l r f L) :
    D.Reparametrization (b.exterior.insertFilling b.innerFilling) := by
  refine ⟨?_, ?_⟩
  · change List.Forall₂ _ D.slots ((fillingPlug b.innerFilling f).children ++ l); rw [b.slots_eq]
    apply List.rel_append _ (List.forall₂_refl _)
    have old (i : Fin r.length) : (r.get i).Reparam ((fillingPlug b.innerFilling f).child i) := by
      refine SeparatingCut.Slot.reparam_of_same _ _ ?_
      intro x p
      let k :=
        ((((fillingPlug b.innerFilling f).child i).port.chart).open_source).mem_nhds
          ((((fillingPlug b.innerFilling f).child i).port).disk_subset_source p)
      filter_upwards [k] with w a
      exact (f.chart.apply_symm_apply (show (r.get i).port.chart w ∈ _ from a.1.2)).symm
    have w :=
      (show ∀ {n} (f g : Fin n → SeparatingCut.Slot S), (∀ i, (f i).Reparam (g i)) →
          List.Forall₂ SeparatingCut.Slot.Reparam (List.ofFn f) (List.ofFn g) from fun {_} f g
          h => List.forall₂_iff_get.mpr
          ⟨by simp, fun i e p => by simpa using h ⟨i, by simpa using e⟩⟩) r.get
        ((fillingPlug b.innerFilling f).child) old
    rwa [List.ofFn_get] at w
  intro x a; by_cases h : x ∈ f.inside; swap; exact (b.exterior.insertFilling_outside _ h).self_of_nhds.symm
  rw [(b.exterior.insertFilling_inside b.innerFilling (f.inside_sub h)).self_of_nhds]
  obtain ⟨y, i, rfl⟩ := h; have w := f.disk_subset_source (Metric.ball_subset_closedBall i)
  ext z : 1; obtain ⟨z, rfl⟩ := (f.chart.tangentIso w).surjective z
  change D.frame (f.chart y) _ = (b.innerSheet.pushforward f.chart).frame (f.chart y) _
  erw [b.innerSheet.pushforward_frame_apply f.chart w]
  exact (DFunLike.congr_fun ((SheetGluing.inside _ _ _ b.pull_matches_cone
          (Metric.ball_subset_closedBall i)).self_of_nhds.trans
        (D.sheet.pushforward_frame f.chart.symm w)) z).symm

def fill_of_insertion (b : BallCut D l r f L) (W : DiskReading.IndexedFilling S.ballData L) :
    (b.exterior.attachLabel W.degree (S.ballData.enclose W.ball W.deg W.labels)).Substitution
      (b.exterior.insertFilling W) :=
  ⟨fillingPlug W f,[], l, rfl, rfl,
    fun _ i => (b.exterior.attachLabel_outside _ _ i.2).self_of_nhds.trans
      (b.exterior.outside (b.exterior.insert_agree W) i.2).self_of_nhds.symm,
    fun _ i => (b.exterior.inside (b.exterior.insert_agree W) (f.inside_sub i)).self_of_nhds.symm⟩

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
    {F : Region.Filling P→ M} {m n : PositiveDiffeomorph S} (p : m.SupportedIn P.freeRegion)
      (q : n.SupportedIn P.freeRegion)

private theorem reparam_of_supported_motion (s : SeparatingCut.Slot S)
    (h : m.SupportedIn s.port.inside) :
    s.Reparam (s.push m) := by
 have i {A : Set S.X} (t : s.port.inside ⊆ A) : m.f '' A = A := by
    ext y; obtain ⟨x, rfl⟩ := (show Surjective m.f from m.f.surjective) y
    rw [(show Injective m.f from m.f.injective).mem_set_image]; exact (h.mem t).symm
 let f := s.port; let u := pushPort m f
 have p₀ : f.Reparametrization u (LinkEquiv.refl s.link).map := {
   body := (show f.body = u.body from ((pushPort_body m f).trans (i f.inside_sub)).symm)
   inside := (show f.inside = u.inside from ((pushPort_inside m f).trans (i Subset.rfl)).symm)
   boundary_eq := fun x => (h.apply (Set.disjoint_right.mp f.inside_disj_boundary (show f.chart (x : AmbientSpace) ∈ f.boundary from mem_image_of_mem _ x.prop))).symm }
 refine ⟨LinkEquiv.refl s.link, p₀, ?_⟩
 change SeparatingCut.Slot.mk _ _ _ s.label = SeparatingCut.Slot.mk _ _ _ (S.ballData.reparam (LinkEquiv.refl s.link) s.deg s.label); rw [S.reparam_id]; rfl

private theorem reparam_inserted_of_motion (w : m.SupportedIn f.inside) (b : BallCut D l r f L)
    (i : Bidegree) (x : S.ballData.Label L i) :
    (b.exterior.attachLabel i x).Reparametrization ((b.exterior.attachLabel i x).push m p) := by
  let X := b.exterior.attachLabel i x; let s : SeparatingCut.Slot S := ⟨f, L, i, x⟩
  have h : X.slots = s::l := rfl
  change X.Reparametrization _
  refine ⟨?_, fun y v => ?_⟩
  · rw [push_slots, h, List.map_cons]
    refine .cons (reparam_of_supported_motion s w) (List.forall₂_map_right_iff.mpr
        (List.forall₂_same.mpr fun t i => ?_))
    exact t.reparam_of_same (pushPort m _) (pushPort_same _ w (b.outside_disjoint.symm.mono
          (fun x p => (mem_bodies _).mpr ⟨_, i, p⟩) f.inside_sub))
  exact (w.fixed (show y ∉ _ from fun i => v.2 (h.symm ▸ (mem_holes _).2 ⟨s, List.mem_cons_self,
          i⟩)) X.sheet).self_of_nhds.symm

structure RespectsLocalRelations (F : Region.Filling P → M) : Prop where
  swap {x y} (p : Swap x y) : F x = p.sign • F y
  substitution {x y} (p : Region.Filling.Substitution x y) : F x = F y
  reparam {x y} (p : Filling.Reparametrization x y) : F x = F y

namespace RespectsLocalRelations
variable (a : RespectsLocalRelations F)
include a
theorem push : RespectsLocalRelations (fun x => F (x.push m p)) where
  swap w := a.swap (Swap.push m p w)
  substitution w := a.substitution (Substitution.push m p w)
  reparam w := a.reparam (Reparametrization.push m p w)

theorem graded_perm {s} {x y : Region.Filling P}
    (p : SignedPerm SeparatingCut.Slot.h x.slots y.slots s) (h : x.sheet = y.sheet) :
    F x = s • F y := by
 generalize i : x.slots = l, v : y.slots = k at p
 induction p generalizing x y with
 | refl => rw [one_smul]; exact a.reparam (.of_agree (i.trans v.symm) (fun x _ => congrFun (congrArg FramedSubmanifold.frame h) x))
 | swap l x' y' m => exact a.swap (x:=x) (y:=y) ⟨l,m,x',y',i,v, fun s _=> congrFun (congrArg FramedSubmanifold.frame h) s⟩
 | @trans _ l _ _ _ e f H K =>
    let L := x.perm l (i.symm ▸ e.perm)
    rw [H (x := x) (y := L) rfl i rfl, K (x := L) (y := y) h rfl v, smul_smul]

theorem insertion (b : BallCut D l r f L) :
    F D = F (b.exterior.attachLabel b.innerFilling.degree
        (S.ballData.enclose b.innerFilling.ball b.innerFilling.deg b.innerFilling.labels)) :=
  (a.reparam (reco_of_insertion b)).trans (a.substitution (fill_of_insertion b b.innerFilling)).symm

theorem invariant_inside (w : m.SupportedIn f.inside) (b : BallCut D l r f L) :
    F (D.push m p) = F D :=
  (insertion (RespectsLocalRelations.push p a) b).trans
    ((a.reparam (reparam_inserted_of_motion p w b _ _)).symm.trans (a.insertion b).symm)

end RespectsLocalRelations

structure FitsBall (D : Region.Filling P) (f : EmbeddedBall S.orientation) : Prop where
  subset_interior : f.body ⊆ P.freeRegion
  separates_inputs (s) : s ∈ D.slots → s.port.body ⊆ f.inside ∨ Disjoint f.body s.port.body
  rim_frame : ∃ L : FramedLink, ∀ x ∈ f.boundary, D.frame =ᶠ[𝓝 x] (L.cone.pushforward f.chart).frame

namespace FitsBall
variable (h : FitsBall D f)
include h
private lemma exists_insertion :
    ∃ l r, ∃ u : D.slots.Perm (r++l), ∃ L, BallCut (D.perm (r++l) u) l r f L := by
  classical
  obtain ⟨L, i⟩ := h.rim_frame
  let p (s : SeparatingCut.Slot S) := decide (s.port.body ⊆ f.inside)
  let l := D.slots.filter fun s => !p s; let r := D.slots.filter p
  have u : List.Perm D.slots (r++l) := by
    exact (List.filter_append_perm p D.slots).symm
  refine ⟨l, r, u, L, h.subset_interior, rfl, ?_, ?_, i⟩
  · rintro x d; obtain ⟨s, e, v⟩ := (mem_bodies _).mp d
    exact (of_decide_eq_true (show p s = true from (List.mem_filter.mp e).2)) v
  apply Set.disjoint_left.mpr; rintro x d v
  obtain ⟨s, e, v⟩ := (mem_bodies _).mp v; obtain ⟨w, j⟩ := List.mem_filter.mp e
  exact Set.disjoint_left.mp ((h.separates_inputs _ w).resolve_left (fun k => by simp [p, k] at j))
    d v

theorem invariant_inside (w : m.SupportedIn f.inside) (a : RespectsLocalRelations F) :
    F (D.push m p) = F D := by
  obtain ⟨l, r, t, L, b⟩ := h.exists_insertion
  obtain ⟨s, u⟩ := SignedPerm.of_perm SeparatingCut.Slot.h t
  have v :=
    RespectsLocalRelations.graded_perm (F := fun x => F (x.push m p))
      (RespectsLocalRelations.push p a) (x := D) (y := D.perm _ t) u rfl
  rw [v, RespectsLocalRelations.invariant_inside p a w b]; exact (a.graded_perm (x := D) (y := D.perm _ t) u rfl).symm

end FitsBall

variable (W : Region.Filling P)

theorem invariant_of_local_relations (u : ∀ x ∈ P.freeRegion, ∃ f : EmbeddedBall S.orientation,
      FitsBall W f ∧ x ∈ f.inside)
    (v : m.IsotopicIn P.freeRegion) (a : RespectsLocalRelations F) : F (W.push m v.within) =
      F W := by
 let U : Set (Set S.X):= {X | ∃ f, FitsBall W f ∧ X=f.inside}
 have t := Fragmentation.factors_of_isotopic U (fun x i => by
    obtain ⟨f, v, m⟩ := u x i; exact ⟨f.inside, ⟨f, v, rfl⟩, f.inside_open, m⟩) v
 have h : ∀ m : PositiveDiffeomorph S, Fragmentation.Factors U m → ∃ d : m.SupportedIn P.freeRegion,
    ∀ g : Region.Filling P → M, RespectsLocalRelations g → g (W.push m d) = g W := by
   intro m r; induction r with
   | refl => exact ⟨fun x _=> EventuallyEq.rfl,fun g _=>congrArg g (Filling.push_refl ..)⟩
   | of_support X i n p =>
     obtain ⟨f, w, rfl⟩ := i; refine ⟨p.mono (f.inside_sub.trans w.subset_interior), fun g h => FitsBall.invariant_inside _ w p h⟩
   | trans i j v w =>
     obtain ⟨d, h⟩ := v; obtain ⟨D, H⟩ := w
     refine ⟨d.trans D, fun g p => ?_⟩
     rw [push_trans _ _ d W D]
     exact (h _ (p.push D)).trans (H _ p)
 exact h m t|>.choose_spec F a

end

end OAI.Geometry.Skein.RelativeIsotopy.LocalRelations

namespace OAI.Geometry.Skein.RelativeIsotopy.LocalRelations.Points

open scoped ContDiff _root_.Manifold _root_.Topology Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading BallSplitting SeparatingCut
open Sector Sector.Region Sector.Region.Filling
noncomputable section

open DiskLabels BallSplitting.Substitution
variable {S : Ambient} {P : Region S} (F : Region.Filling P)
variable {s : SeparatingCut.Slot S} (i : s ∈ F.slots)
include i

private lemma disjoint {g : SeparatingCut.Slot S} (h : g ∈ F.slots) (j : s ≠ g) :
    Disjoint s.port.body g.port.body := by
  obtain ⟨a, b⟩ := List.mem_iff_get.mp i; obtain ⟨x, y⟩ := List.mem_iff_get.mp h
  let l := F.slots; let f := l.get
  have H : (List.ofFn f).Pairwise SeparatingCut.Slot.Apart := by rw [List.ofFn_get]; exact F.apart
  have t : a ≠ x := fun v => j ((b.symm.trans (congrArg f v)).trans y)
  subst s g; exact (t.lt_or_gt.elim (fun t => List.pairwise_ofFn.mp H t) (fun t => (List.pairwise_ofFn.mp H t).symm))

private lemma rim_frame (x : S.X) (h : x ∈ s.port.boundary) :
    F.frame=ᶠ[𝓝 x] (s.link.cone.pushforward s.port.chart).frame := by
  obtain ⟨x, k, rfl⟩ := h; let g := s.port; have h := g.disk_subset_source (Metric.sphere_subset_closedBall k)
  apply (s.port.chart.eventually_iff_comp h).mpr; have e:x≠0:= fun e=> by simp [e,unitSphere] at k
  filter_upwards [(F.matchSlots _ i).collar x (Metric.sphere_subset_closedBall k) e,
      g.chart.open_source.mem_nhds h] with y h u
  apply ContinuousLinearMap.ext; intro w; obtain ⟨v, rfl⟩ := (g.chart.tangentIso u).surjective w
  exact (DFunLike.congr_fun h v).trans (s.link.cone.pushforward_frame_apply g.chart u v).symm

lemma exists_enlargement :
    ∃ f : EmbeddedBall S.orientation, FitsBall F f ∧ s.port.body ⊆ f.inside := by
 classical
 let g := s.port
 let L := F.slots.filter (·≠s)
 have c (a : SeparatingCut.Slot S) : a∈ L ↔ a ∈ F.slots ∧ a≠s := by simp [L]
 let Y := P.freeRegion \ bodies L
 have e : IsOpen Y := P.freeRegion_open.sdiff (bodies_closed L)
 have u : g.body ⊆ Y := fun x p => ⟨F.slots_in i p, fun h => by
    obtain ⟨v, t, h⟩ := (mem_bodies _).1 h; exact Set.disjoint_left.mp (disjoint F i (c v|>.mp t).1 (Ne.symm (c v|>.mp t).2)) p h⟩
 obtain ⟨ε, d, a⟩ := IsotopySupport.exists_larger_ball g e u
 -- Uniform over the compact cut.
 let C := interior (Set.ofPred (fun x => F.frame x = (s.link.cone.pushforward g.chart).frame x))
 have A : g.boundary ⊆ C := fun x h => mem_interior_iff_mem_nhds.mpr (rim_frame F i x h)
 let Fm (p : ℝ × ThreeSphere) : AmbientSpace := Real.exp p.1 • (p.2 : AmbientSpace)
 have t : ∀ᶠ z in 𝓝 (0 : ℝ), ∀ y : ThreeSphere, g.chart (Fm (z, y)) ∈ C := by
    refine tube_around (p := fun p => g.chart (Fm p) ∈ C) fun x => ?_
    have h := A (mem_image_of_mem g.chart x.prop)
    have v : Fm (0,x)=x.val:= by simp [Fm]
    have p : Fm (0, x) ∈ g.chart.source :=
      v.symm ▸ g.disk_subset_source (Metric.sphere_subset_closedBall x.prop)
    exact ((g.chart.continuousAt p).comp (show ContinuousAt Fm (0,
            x) from (Real.continuous_exp.comp continuous_fst|>.smul
            (continuous_subtype_val.comp continuous_snd)).continuousAt)).eventually
      (isOpen_interior.mem_nhds (show g.chart (Fm (0, x)) ∈ C from v.symm ▸ h))
 have j :=
   Real.continuous_exp.continuousAt.eventually (gt_mem_nhds (show Real.exp 0 <
         ε from (by rwa [Real.exp_zero])))
 obtain ⟨v, l, j, t⟩ :=
   Filter.nonempty_of_mem (inter_mem (self_mem_nhdsWithin : Ioi (0 : ℝ)∈𝓝[>] 0)
       (mem_nhdsWithin_of_mem_nhds (inter_mem j t)))
 have h : (roundPort v).body ⊆ g.chart.source ∩ g.chart ⁻¹' Y := by rw [body_roundPort]; exact (Metric.closedBall_subset_closedBall (le_of_lt j)).trans a
 let f := (roundPort v).place g.chart g.preserves_orientation (h.trans inter_subset_left)
 have E : f.body⊆Y := by rw [show f.body=g.chart '' (roundPort v).body from EmbeddedBall.place_body ..]; exact image_subset_iff.mpr (h.trans inter_subset_right)
 have q : g.body⊆ f.inside := by rw [show f.inside=g.chart '' (roundPort v).inside from EmbeddedBall.place_inside ..]; rw [inside_roundPort]; exact image_mono (Metric.closedBall_subset_ball (Real.one_lt_exp_iff.mpr l))
 refine ⟨f, ⟨E.trans sdiff_subset, fun a p => ?_, ?fits⟩, q⟩
 · by_cases y : a = s; subst a; exact Or.inl q
   exact Or.inr (Set.disjoint_left.mpr (fun x h k => (E h).2 ((mem_bodies L).mpr
           ⟨_, c a|>.mpr ⟨p, y⟩, k⟩)))
 case fits =>
   use s.link; have i : s.link.cone.pushforward f.chart = s.link.cone.pushforward g.chart := by
     rw [show f.chart = (ofLinearEquiv (radialDilation v)).trans g.chart from rfl,
         ← FramedSubmanifold.pushforward_pushforward, BallSplitting.cone_invariant_under_scaling]
   rw [i]
   rintro _ ⟨x, p, rfl⟩; exact mem_interior_iff_mem_nhds.mp (t ⟨x, p⟩)

omit i
-- Positive chart at a specified point (shrink to an open subset first).
private theorem exists_positive_chart (x : S.X) (V : Set S.X) (u : IsOpen V) (k : x ∈ V) :
    ∃ c : Manifold.SmoothChart AmbientSpace S.X, x ∈ c.source ∧ c.source ⊆ V ∧
      S.orientation.PreservesOrientation ℬ c := by
 let g := ofChartAt AmbientSpace S.X x; have a : x ∈ g.source := mem_ofChartAt_source ..
 obtain ⟨d, h⟩ := exists_negative_det AmbientSpace
 have h :
     ∃ c : Manifold.SmoothChart AmbientSpace S.X, x ∈ c.source ∧ S.orientation.positive c x := by
   by_cases v : S.orientation.positive g x
   · exact ⟨_, a, v⟩
   exact ⟨g.trans (ofLinearEquiv d), ⟨a, trivial⟩,
       (S.orientation.positive_trans_negative_det_iff g x a d h).mpr v⟩
 obtain ⟨c, i, s⟩ := h
 obtain ⟨W, t, e, m⟩ := mem_nhds_iff.mp ((S.orientation.local_const c x i).mono fun _ h => h.mpr s)
 let f := c.restrSource (V ∩ W) (u.inter e)
 exact ⟨f, ⟨i, k, m⟩, fun x i => i.2.1, S.orientation.chart_preservesOrientation f
     (fun x u => (S.orientation.positive_congr u.1 u (EventuallyEq.refl ..)).1 (t u.2.2))⟩

private lemma frame_pullback (c : Manifold.SmoothChart AmbientSpace S.X) {x : S.X}
    (u : x ∈ c.source) (g : S.orientation.PreservesOrientation ℬ c)
    (p : IsOpen c.target) (y : x ∈ F.sheet.support) : ∃ f : EmbeddedBall ℬ, c x ∈ f.inside ∧ ∃ w :
      f.body ⊆ c.target,
       ∀ z ∈ (f.place c.symm (S.orientation.preservesOrientation_symm g) w).boundary,
         F.frame=ᶠ[𝓝 z] (unknot.cone.pushforward (f.place c.symm
             (S.orientation.preservesOrientation_symm g) w).chart).frame := by
 obtain ⟨B, i, e⟩ :=
   FramedBall.exists_ball_at p (c.mem_target u) ((F.sheet.mem_pushforward_apply c u).mpr y)
 let v := B.place c.symm (S.orientation.preservesOrientation_symm g) i.body_subset
 have t : unknot.cone.pushforward v.chart = (unknot.cone.pushforward B.chart).pushforward c.symm :=
   (FramedSubmanifold.pushforward_pushforward ..).symm
 refine ⟨B, e ▸ (mem_image_of_mem B.chart (show (0 : AmbientSpace) ∈ disk 4 from by simp [disk])),
     i.body_subset, ?_⟩
 change ∀ z ∈ v.boundary, _; rw [t]
 intro z h; rw [show v.boundary = c.symm '' B.boundary from EmbeddedBall.place_boundary ..] at h
 obtain ⟨z, h, rfl⟩ := h; have w : z ∈ c.target := i.body_subset (B.boundary_sub h)
 apply (c.symm.eventually_iff_comp w).mpr; filter_upwards [i.frame_eq_cone z h, c.open_target.mem_nhds w] with x p t
 apply ContinuousLinearMap.ext; intro u; obtain ⟨u, rfl⟩ := (c.symm.tangentIso t).surjective u
 exact (show F.frame (c.symm x) _ = (F.sheet.pushforward c).frame x u from by rw [F.sheet.pushforward_frame _ t]; rfl).trans ((DFunLike.congr_fun p u).trans ((unknot.cone.pushforward B.chart).pushforward_frame_apply c.symm t u).symm)

private lemma exists_ball_in (U : Set S.X) (p : IsOpen U) (x : S.X) (i : x ∈ U) :
    ∃ B : EmbeddedBall S.orientation, B.body ⊆ U ∧ x ∈ B.inside := by
 obtain ⟨c, d, f, qg⟩ := exists_positive_chart x U p i
 let g := (ProductCharts.translate AmbientSpace (c x)).toPartialDiffeomorph
 have t : ℬ.PreservesOrientation ℬ g := ℬ.chart_preservesOrientation _ (fun t i => by
   change 0 < (g.tangent _).det; rw [tangent, mfderiv_eq_fderiv, show (g : AmbientSpace→AmbientSpace) = (fun y => id y+c x) from rfl, fderiv_add_const, fderiv_id, show (ContinuousLinearMap.id ℝ AmbientSpace).det = 1 from LinearMap.det_id]; norm_num)
 let P := g.trans c.symm; have o : g 0 = c x := zero_add _; have q : 0 ∈ P.source := ⟨trivial, (show g (0 : AmbientSpace) ∈ c.target from o.symm ▸ c.mem_target d)⟩
 obtain ⟨ε, a, h⟩ := Metric.mem_nhds_iff.mp (P.open_source.mem_nhds q)
 obtain ⟨s, p, j⟩ := exists_between a
 have k : (roundPort (Real.log s)).body ⊆ P.source:= by rw [body_roundPort,Real.exp_log p]; exact (Metric.closedBall_subset_ball j).trans h
 let B :=
   (roundPort (Real.log s)).place P (ℬ.preservesOrientation_comp t
       (S.orientation.preservesOrientation_symm qg)) k
 refine ⟨B, fun x p => ?_, ⟨0, by simp [disk], ?_⟩⟩
 · obtain ⟨y, k, rfl⟩ := p; exact f (c.symm.mem_target (B.disk_subset_source k).2.2)
 change c.symm (g ((roundPort _).chart 0)) = x
 simp only [roundPort_apply, radialDilation_apply, smul_zero, o, c.symm_apply_apply d]

lemma exists_fitting_ball (x : S.X) (p : x ∈ P.freeRegion) (v : x ∉ bodies F.slots) :
    ∃ f : EmbeddedBall S.orientation, FitsBall F f ∧ x ∈ f.inside := by
  let K := P.freeRegion \ bodies F.slots; let U : IsOpen K := P.freeRegion_open.sdiff (bodies_closed F.slots)
  have separ (f : EmbeddedBall S.orientation) (h : f.body ⊆ K) (L : FramedLink)
      (i : ∀ x ∈ f.boundary, F.frame=ᶠ[𝓝 x] (L.cone.pushforward f.chart).frame) :
      FitsBall F f :=
    ⟨h.trans sdiff_subset, fun a v => Or.inr (Set.disjoint_left.mpr fun x u t => (h u).2
          ((mem_bodies _).mpr ⟨_, v, t⟩)), L, i⟩
  by_cases q : x ∈ F.sheet.support
  · obtain ⟨c, d, f, g⟩ := exists_positive_chart x K U ⟨p, v⟩
    obtain ⟨B, b, w, s⟩ := frame_pullback F c d g c.open_target q
    let L := B.place c.symm (S.orientation.preservesOrientation_symm g) w
    have l:x∈L.inside:= by rw [show L.inside=c.symm '' B.inside from EmbeddedBall.place_inside ..]; exact ⟨_,b,c.symm_apply_apply d⟩
    exact ⟨L, separ L (fun x p => by rw [show L.body = c.symm '' B.body from EmbeddedBall.place_body ..] at p; obtain ⟨v, i, rfl⟩ := p; exact f (c.mem_source (w i))) _ s, l⟩
  let V := K\ (F.sheet.support∩ F.puncturedRegion)
  have o : IsOpen V := U.sdiff F.bound.isClosed
  have d : ∀ x ∈ V, F.frame x = 0 :=
    fun x t => F.sheet.frame_zero_off_support x fun v => t.2 ⟨v, P.freeRegion_subset t.1.1,
        mt (@holes_subset _ F.slots x) t.1.2⟩
  obtain ⟨B, f, w⟩ := exists_ball_in V o x ⟨⟨p, v⟩, fun x => q x.1⟩
  refine ⟨B, separ B (f.trans sdiff_subset) FramedLink.empty (fun x i => ?_), w⟩
  rw [FramedLink.empty_cone, FramedSubmanifold.pushforward_empty]; exact (o.eventually_mem (f (B.boundary_sub i))).mono fun x v => d x v

theorem invariant_of_isotopy {M : Type*} [AddCommGroup M] [Module ℂ M] {x : Region.Filling P→ M}
    (a : RespectsLocalRelations x) (m : PositiveDiffeomorph S) (p : m.IsotopicIn P.freeRegion) :
    x (F.push m p.within) = x F := by
 refine invariant_of_local_relations F (fun x i => ?_) p a
 by_cases y : x ∈ bodies F.slots; swap; exact exists_fitting_ball F x i y
 obtain ⟨s, i, w⟩ := (mem_bodies _).mp y; obtain ⟨f, t, h⟩ := exists_enlargement F i; exact ⟨f, t, h w⟩

end

end OAI.Geometry.Skein.RelativeIsotopy.LocalRelations.Points
