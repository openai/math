import OAI.Geometry.Skein.BallOperations.BinaryDrawings
import OAI.Geometry.Skein.BallSubstitution

/-!
Supported isotopies shrink labeled drawings into opposite half-balls. Substitution preserves their
evaluations.
-/

namespace OAI.Geometry.Skein.BallOperations.Substitution

open scoped ContDiff _root_.Manifold _root_.Topology Function BigOperators
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open DiskReading

variable {L K : FramedLink} {n : ℕ} {l : Fin n → FramedLink}
    (d : BallDiagram (fun _ : Fin 1 => L) K)

def plug (b : BallDiagram l L) : BallDiagram l K :=
    d.graft b (Equiv.sumEmpty (Fin n) (Fin 0))

@[simp] lemma plug_ball (b : BallDiagram l L) (i) :
    (plug d b).ball i = (d.ball 0).nested (b.ball i) (b.interior i) := rfl

lemma exterior_frame (b : BallDiagram l L) {x} (h : x ∉ (d.ball 0).inside) :
    (plug d b).surface.frame =ᶠ[𝓝 x] d.surface.frame := d.toPuncturedSurface.merge_outside b h

lemma interior_frame (b : BallDiagram l L) {x} (h : x ∈ (d.ball 0).body) :
    (plug d b).surface.frame =ᶠ[𝓝 x] (b.surface.pushforward (d.ball 0).chart).frame :=
      d.toPuncturedSurface.merge_inside b h

variable {H : BallOperations}

def plugLabeled (b : IndexedFilling H L) : IndexedFilling H K :=
  ⟨b.n, b.link, b.deg, plug d b.ball, b.labels⟩

def parentDrawing (j : Bidegree) (x : H.Label L j) : IndexedFilling H K :=
  ⟨1, fun _ => L, fun _ => j, d, fun _ => x⟩

@[simp] lemma inputs (b : IndexedFilling H L) :
    (plugLabeled d b).list.holes = b.children (d.ball 0) := rfl

def graft (b : IndexedFilling H L) :
    (parentDrawing d b.degree (H.enclose b.ball b.deg b.labels)).list.Substitution
      (plugLabeled d b).list where
  L := L
  u := b
  t := d.ball 0
  l := []
  r := []
  first := rfl
  second := by rw [List.nil_append,List.append_nil,inputs]; exact List.forall₂_refl _
  within := fun _ h => ((interior_frame d b.ball ((d.ball 0).inside_sub h)).self_of_nhds).symm
  unchange := fun _ h => ((exterior_frame d b.ball h).self_of_nhds).symm

lemma evaluation_plug (c : EvaluationLaws H) (b : IndexedFilling H L) :
    (plugLabeled d b).list.evaluation = (parentDrawing d b.degree
        (H.enclose b.ball b.deg b.labels)).list.evaluation :=
  (c.substitute (graft d b)).symm

-- Axial identity is enough for our simultaneous contraction.
theorem evaluation_cylinder_plug (c : EvaluationLaws H) (u : ℝ) (l : u < 0)
    (d : BallDiagram (fun _ : Fin 1 => L) L) (p : d.ball 0 = roundPort u) (g : d.surface = L.cone)
    (b : IndexedFilling H L) :
    (plugLabeled d b).list.evaluation = b.list.evaluation := by
  rw [evaluation_plug d c]
  exact (c.id u _ _ (H.enclose b.ball b.deg b.labels) l (by
    change [(⟨d.ball 0, L, b.degree, H.enclose b.ball b.deg b.labels⟩ : Slot H)] = _; rw [p]; rfl) g).trans (Filling.evaluation_list b).symm

lemma cone_scale (t : ℝ) : L.cone.pushforward (roundPort t).chart = L.cone := by
  apply FramedSubmanifold.ext_frame; funext x
  obtain ⟨x, rfl⟩ := (radialDilation t).surjective x
  ext v : 1
  obtain ⟨v, rfl⟩ := (radialDilation t).surjective v
  have k :=
    FramedSubmanifold.pushforward_frame_apply L.cone (ofLinearEquiv (radialDilation t))
      (x := x) trivial v
  rw [tangent_ofLinearEquiv] at k
  exact k.trans (DFunLike.congr_fun (cyl_pull L t x) v).symm

lemma move_of_frame {X Y : FramedSubmanifold AmbientSpace AmbientSpace 2}
    (e : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace AmbientSpace AmbientSpace) {x}
      (h : x ∈ e.source) (i : X.frame x = Y.frame x) :
    (X.pushforward e).frame (e x) = (Y.pushforward e).frame (e x) := by
  ext w : 1
  obtain ⟨w, rfl⟩ := (e.tangentIso h).surjective w
  rw [tangentIso_apply, X.pushforward_frame_apply _ h, Y.pushforward_frame_apply _ h, i]

-- If the new port is central, the inserted sheet is just the globally dilated one, not merely
-- *near* the closed ball.
theorem sheet_shrink (t : ℝ) (d : BallDiagram (fun _ : Fin 1 => L) L)
    (p : d.ball 0 = roundPort t) (g : d.surface = L.cone)
    (b : BallDiagram l L) : (plug d b).surface = b.surface.pushforward (roundPort t).chart := by
  refine FramedSubmanifold.ext_frame _ _ (funext fun x => ?_)
  obtain ⟨x, rfl⟩ := (radialDilation t).surjective x
  by_cases i : x ∈ disk 4
  · rw [←p]; exact (interior_frame d b (p.symm ▸ mem_image_of_mem (roundPort t).chart (Metric.ball_subset_closedBall i))).self_of_nhds
  have z : radialDilation t x ∉ (d.ball 0).inside := by
    rw [p]; exact mt (((roundPort t).pre_inside (z := x) trivial).mp) i
  rw [(exterior_frame d b z).self_of_nhds, g]
  exact ((move_of_frame (roundPort t).chart trivial ((b.outer_collar x i).self_of_nhds)).trans
    (congrArg (fun s : FramedSubmanifold AmbientSpace AmbientSpace 2 => s.frame (radialDilation t x)) (cone_scale (L := L) t))).symm

end

end OAI.Geometry.Skein.BallOperations.Substitution

namespace OAI.Geometry.Skein.BallOperations.Packing

open scoped ContDiff _root_.Manifold _root_.Topology Function BigOperators
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open DiskReading
open ArityExtension (DiskIsotopy)
open CompactIsotopy (CompactlyIsotopic RelIsotopic localized_rel_tails FixesOn TracksIn)

variable {d e : DiskIsotopy}

def SupportedIn (d : DiskIsotopy) (S : Set AmbientSpace) :=
  IsCompact S ∧ S ⊆ disk 4 ∧ IsotopySupport.SupportedIsotopy.FixesOn d.isotopy Sᶜ

lemma SupportedIn.step_mem_disk {S x} (h : SupportedIn d S) (v : x ∈ disk 4) (t) :
    d.isotopy.step t x ∈ disk 4 := by
  by_contra n
  have i := h.2.2 t (d.isotopy.step t x) (mt (fun z => h.2.1 z) n)
  exact n (((d.isotopy.step t).injective i).symm ▸ v)

lemma exists_agreeing_motion {H : BallOperations} {L : FramedLink} (s : DiskReading.Filling H L)
    {S U : Set AmbientSpace} (h : SupportedIn d S) (p : IsOpen U)
    (q : ∀ x ∈ s.sheet.support, x ∈ U)
    (r : ∀ l ∈ s.holes, l.port.body ⊆ U)
    (y : ∀ t, MapsTo (d.isotopy.step t) U U) :
    ∃ e : DiskIsotopy, CompactlyIsotopic e.diffeo (disk 4∩U) ∧
      (∀ x ∈ s.sheet.support, (e.diffeo : AmbientSpace→AmbientSpace)=ᶠ[𝓝 x] d.diffeo) ∧
      (∀ l ∈ s.holes, ∀ x ∈ l.port.body, (e.diffeo : AmbientSpace→AmbientSpace)=ᶠ[𝓝 x]
          d.diffeo) := by
  let V := ⋃ l ∈ s.holes, l.port.body
  let W := s.sheet.support ∩ (slotInteriors s.holes)ᶜ ∩ closedDisk 4
  let T := V ∪ (W ∩ S)
  have i (x) (v : x ∈ V) : x ∈ disk 4 ∩ U := by
    obtain ⟨l, a, b⟩ := mem_iUnion₂.mp v
    exact ⟨s.valid.fits l a b, r l a b⟩

  have k : IsCompact T := (s.holes.finite_toSet.isCompact_biUnion (fun (l : Slot H) _ =>
    l.port.body_compact)).union (s.valid.compact.inter_right h.1.isClosed)
  have seen : T ⊆ disk 4 ∩ U := by
    rintro x (u|u)
    exact i x u
    exact ⟨h.2.1 u.2, q _ u.1.1.1⟩
  have path : TracksIn d.isotopy T (disk 4 ∩ U) := fun t _ x u =>
    ⟨h.step_mem_disk (seen u).1 t, y t (seen u).2⟩
  have tail : s.sheet.support \ T ⊆ interior Sᶜ := by
    rw [h.1.isClosed.isOpen_compl.interior_eq]
    intro x u z
    apply u.2
    by_cases a : x ∈ slotInteriors s.holes
    · obtain ⟨l, t, i⟩ := slotInteriors_mem.mp a
      exact Or.inl (mem_iUnion₂.mpr ⟨l, t, l.port.inside_sub i⟩)
    exact Or.inr ⟨⟨⟨u.1, a⟩, Metric.ball_subset_closedBall (h.2.1 z)⟩, z⟩
  obtain ⟨g, b, t⟩ := localized_rel_tails d.isotopy k (Metric.isOpen_ball.inter p) path
    s.sheet.support tail (fun f _ x i => h.2.2 f x i)

  have b' := b.compactlyIsotopic
  obtain ⟨A, F, m, r', w⟩ := b'.mono inter_subset_left
  refine ⟨⟨g, b'.preserves_orientation ℬ, F, fun x v => ?_⟩, b', fun x j => t _ (Or.inl j),
      fun l a x i => t _ (Or.inr (Or.inl (mem_iUnion₂.mpr ⟨l, a, i⟩)))⟩
  filter_upwards [m.isClosed.isOpen_compl.mem_nhds (show x ∈ Aᶜ from mt (fun l => r' l) v)] with y f
    t
  exact w t y f

lemma push_eq_of_agreement (a : FramedSubmanifold AmbientSpace AmbientSpace 2)
    (h : ∀ x ∈ a.support, (e.diffeo : AmbientSpace→AmbientSpace)=ᶠ[𝓝 x] d.diffeo) :
    a.pushforward e.diffeo.toPartialDiffeomorph = a.pushforward d.diffeo.toPartialDiffeomorph := by
  apply FramedSubmanifold.ext
  · ext y
    rw [FramedSubmanifold.pushforward_diff_support, FramedSubmanifold.pushforward_diff_support]
    exact ⟨fun ⟨x, u, v⟩ => ⟨x, u, (h x u).self_of_nhds.symm.trans v⟩,
      fun ⟨x, u, v⟩ => ⟨x, u, (h x u).self_of_nhds.trans v⟩⟩
  rintro _ ⟨x, ⟨hx, ha⟩, rfl⟩
  ext v : 1
  obtain ⟨v, rfl⟩ := (e.diffeo.toPartialDiffeomorph.tangentIso hx).surjective v
  rw [tangentIso_apply, a.pushforward_frame_apply _ hx v,
      tangent_congr _ d.diffeo.toPartialDiffeomorph (h x ha),
    show e.diffeo.toPartialDiffeomorph x = d.diffeo.toPartialDiffeomorph x from (h x ha).self_of_nhds]
  exact (a.pushforward_frame_apply _ (by trivial) v).symm

/-- Moving sums of frames. -/
lemma push_add (d : DiskIsotopy) {x y z : FramedSubmanifold AmbientSpace AmbientSpace 2}
    (i : x.frame + y.frame = z.frame) :
    (x.pushforward d.diffeo.toPartialDiffeomorph).frame +
      (y.pushforward d.diffeo.toPartialDiffeomorph).frame =
      (z.pushforward d.diffeo.toPartialDiffeomorph).frame := by
  funext p
  rw [Pi.add_apply, x.pushforward_frame _ (by trivial), y.pushforward_frame _ (by trivial),
    z.pushforward_frame _ (by trivial),←i]
  rfl

lemma push_eq_of_fixed (e : DiskIsotopy) (a : FramedSubmanifold AmbientSpace AmbientSpace 2)
    {U : Set AmbientSpace} (h : CompactlyIsotopic e.diffeo U) (g : ∀ x ∈ a.support, x ∉ U) :
    a.pushforward e.diffeo.toPartialDiffeomorph = a :=
  (push_eq_of_agreement (d := DiskIsotopy.refl) a (fun x i => h.fixedNear (g x i))).trans
    a.pushforward_refl

lemma pushInput_congr {H : BallOperations} (x : Slot H)
    (h : ∀ y ∈ x.port.body, (e.diffeo : AmbientSpace→AmbientSpace)=ᶠ[𝓝 y] d.diffeo) :
    (Filling.shift x e.diffeo e.oriented).Same (Filling.shift x d.diffeo d.oriented) := by
  refine ⟨rfl, fun y i => ?_⟩
  exact ((x.port.chart.continuousAt (x.port.disk_subset_source i)).eventually
    (h _ (mem_image_of_mem _ i)))

lemma pushInput_fixed {H : BallOperations} (x : Slot H) (e : DiskIsotopy)
    (h : ∀ y ∈ x.port.body, (e.diffeo : AmbientSpace→AmbientSpace)=ᶠ[𝓝 y] id) :
    (Filling.shift x e.diffeo e.oriented).Same x := by
  refine ⟨rfl, fun y i => ?_⟩
  exact ((x.port.chart.continuousAt (x.port.disk_subset_source i)).eventually
    (h _ (mem_image_of_mem _ i)))

open SeparatingCut (TimeProductModel positive_step smoothInterpolate towards)
open OAI.Geometry.Manifold (exists_smooth_cutoff)

theorem exists_inward_motion (u : AmbientSpace) : ∃ d : DiskIsotopy, (∃ S, SupportedIn d S) ∧
    ∀ (q : AmbientSpace →L[ℝ] ℝ), q u < 0 →
      (∀ t x, q (d.isotopy.step t x) ≤ q x) ∧ q (d.diffeo 0) < 0 := by
  let D := Metric.ball (0 : AmbientSpace) (1/2)
  obtain ⟨ρ, m, y, f, g⟩ :=
    Manifold.exists_smooth_cutoff (𝓡 4) (s := Dᶜ) Metric.isOpen_ball.isClosed_compl
    (isClosed_singleton (X := AmbientSpace)) (show Disjoint Dᶜ {0} by simp [D])
  let r := fun x : ℝ×AmbientSpace => x.2 + (x.1*ρ x.2) • u
  have t : ContMDiff (TimeProductModel AmbientSpace) (𝓡 4) ∞ r := by
    exact contMDiff_snd.add ((contMDiff_fst.mul (m.comp contMDiff_snd)).smul contMDiff_const)

  let C := Metric.closedBall (0 : AmbientSpace) (1/2)
  have i : C ⊆ disk 4 := Metric.closedBall_subset_ball (by norm_num)
  have hr := CompactIsotopy.SmallDeformation.realize (K := C) (t := 0) (isCompact_closedBall _ _)
    (fun _ => Eventually.of_forall t) (by simp [r])
    (fun s x k => by rw [show r _ = x+(s*ρ x)•u from rfl, (f _ (mt (fun h => Metric.ball_subset_closedBall h) k)).self_of_nhds];simp)
  obtain ⟨s, d, l, p, z, k⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
    (hr.filter_mono nhdsWithin_le_nhds)).exists
  have hp := positive_step ℬ p 1
  rw[p.ends] at hp
  refine ⟨⟨l, hp, p, fun _ v => Eventually.mono
    (Metric.isClosed_closedBall.isOpen_compl.mem_nhds (mt (fun x => i x) v))
    fun _ c _ => z _ _ c⟩, ⟨C, isCompact_closedBall _ _, i, z⟩, ?_⟩
  intro q w
  have j (t x): q (p.step t x)=q x+(smoothInterpolate 0 s t *ρ x)*q u := by simp only [k,r,map_add,map_smul,smul_eq_mul]
  refine ⟨fun t x => (j t x).trans_le (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg ?_ (y x).1) w.le)), ?_⟩
  · dsimp [smoothInterpolate, towards]; simpa only [sub_zero, zero_add] using (mul_nonneg (SeparatingCut.transition_mem t).1 d.le)
  change q (l 0) < 0
  rw [← p.ends, j 1 0, SeparatingCut.smoothInterpolate_one, (g _ rfl).self_of_nhds, map_zero,
      mul_one, zero_add]
  exact mul_neg_of_pos_of_neg d w

end

end OAI.Geometry.Skein.BallOperations.Packing

namespace OAI.Geometry.Skein.BallOperations.Packing

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open DiskReading Axioms
open CompactIsotopy (CompactlyIsotopic)
open ArityExtension (DiskIsotopy)

variable {H : BallOperations} {K A B L : FramedLink} {q r : Axioms.Normal}
  {s s' : DiskReading.Filling H A} {t t' : DiskReading.Filling H B}

structure InHalfBall (q : Axioms.Normal) (s : DiskReading.Filling H A) : Prop where
  inputs p (_ : p ∈ s.holes) : OnOneSide q p.port
  sheet : Separated q s.sheet

lemma InHalfBall.negative_on_interiors (b : InHalfBall q s) {x} (i : x ∈ slotInteriors s.holes) :
    q x < 0 := by
  obtain ⟨p, v, h⟩ := slotInteriors_mem.mp i
  exact b.inputs _ v _ (p.port.inside_sub h)

lemma inHalfBall_of_drawing {s : IndexedFilling H A} (b : SupportedOnSide q s.ball) :
    InHalfBall q s.list :=
  ⟨fun _ h => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact b.inputs i, b.sheet⟩

namespace InHalfBall
variable (w : InHalfBall q s) (u : InHalfBall (-q) t) (e : RimSplit q K A B)

def join : DiskReading.Filling H K where
  holes := s.holes ++ t.holes
  sheet := w.sheet.union u.sheet
  valid := {
    apart := List.pairwise_append.mpr ⟨s.valid.apart, t.valid.apart, fun p i k y =>
      disjoint_left.mpr (fun x l r => not_both_negative (w.inputs p i x l) (u.inputs k y x r))⟩
    fits p h := (List.mem_append.mp h).elim (s.valid.fits p) (t.valid.fits p)
    matching p h := by
      rcases List.mem_append.mp h with i|i
      · exact Slot.Matches.congr _ (s.valid.matching _ i)
          (fun x h => (u.sheet.by_left (w.inputs p i _ h)).symm)
      exact Slot.Matches.congr _ (t.valid.matching _ i)
        (fun x h => (w.sheet.by_right (u.inputs p i _ h)).symm)
    outerCollar x h := by
      rw [←e.cone_add]; exact EventuallyEq.add (s.valid.outerCollar x h) (t.valid.outerCollar x h)
    compact := by
      convert s.valid.compact.union t.valid.compact using 1
      rw [w.sheet.support u.sheet _ rfl, slotInteriors_append]; ext x
      have i : x ∈ s.sheet.support → x ∉ slotInteriors t.holes := fun p h =>
        not_both_negative (w.sheet _ p) (u.negative_on_interiors h)
      have j : x ∈ t.sheet.support → x ∉ slotInteriors s.holes := fun p h =>
        not_both_negative (w.negative_on_interiors h) (u.sheet _ p)
      simp only [mem_union, mem_inter_iff, mem_compl_iff]; tauto }

lemma script_ext (f f' : DiskReading.Filling H K) (i : f.holes = f'.holes)
    (h : f.sheet.frame = f'.sheet.frame) :
    f = f' :=
  Filling.ext i (FramedSubmanifold.ext_frame _ _ h)

lemma join_eq (d : DiskReading.Filling H K) (h : d.holes = s.holes ++ t.holes)
    (v : d.sheet.frame = s.sheet.frame+t.sheet.frame) :
    join w u e = d := script_ext _ _ h.symm v.symm

lemma inHalfBall_join (k : InHalfBall r s) (g : InHalfBall r t) : InHalfBall r (w.join u e) :=
  ⟨fun p i => (List.mem_append.mp i).elim (k.inputs p) (g.inputs p),
    fun x h => by
      rw [join, w.sheet.support u.sheet _ rfl] at h
      exact h.elim (fun h => k.sheet _ h) (fun h => g.sheet _ h)⟩

def graft_left (a : InHalfBall q s') (h : s.Substitution s') :
    (join w u e).Substitution (join a u e) where
  L := h.L
  u := h.u
  t := h.t
  l := h.l
  r := h.r ++ t.holes
  first := by
    change s.holes++_=_; rw [h.first,List.append_assoc]; rfl
  second := by
    rw [←List.append_assoc (h.u.children _), ←List.append_assoc]
    exact List.rel_append h.second (List.forall₂_refl _)
  unchange := fun _ i => congrArg (·+_) (h.unchange i)
  within := fun x i => by
    refine (h.within i).trans ?_
    change s'.sheet.frame x = s'.sheet.frame x+t.sheet.frame x
    rw [t.sheet.frame_zero_off_support x (fun l => ?_), add_zero]
    exact not_both_negative (w.inputs (h.u.parent h.t) (by simp [h.first]) x (h.t.inside_sub i)) (u.sheet x l)

def graft_right (b : InHalfBall (-q) t') (h : t.Substitution t') :
    (join w u e).Substitution (join w b e) where
  L := h.L
  u := h.u
  t := h.t
  l := s.holes ++ h.l
  r := h.r
  first := by
    change _ ++ t.holes = _; rw [h.first,List.append_assoc]
  second := by rw [List.append_assoc]; exact List.rel_append (List.forall₂_refl _) h.second
  unchange := fun _ i => congrArg (_+·) (h.unchange i)
  within := fun x i => by
    refine (h.within i).trans ?_
    change t'.sheet.frame x = s.sheet.frame x+t'.sheet.frame x
    rw [s.sheet.frame_zero_off_support x (fun l => ?_), zero_add]
    exact not_both_negative (w.sheet x l) (u.inputs (h.u.parent h.t) (by simp[h.first]) x (h.t.inside_sub i))

end InHalfBall

variable (d : DiskIsotopy)

private lemma forall₂_map {A B : Type} {R : A→B→Prop} {f g : Slot H→_} (l : List (Slot H))
    (h : ∀ y ∈ l, R (f y) (g y)) : List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (h a (by simp)) (ih fun y i => h y (by simp [i]))

def pushDrawing (s : IndexedFilling H A) : IndexedFilling H A :=
  ⟨s.n, s.link, s.deg, Movement.pushDrawing d s.ball, s.labels⟩

def pushScript (s : DiskReading.Filling H A) := (pushDrawing d s.toIndexed).list

@[simp] theorem pushScript_list (s : IndexedFilling H A) :
    pushScript d s.list = (pushDrawing d s).list := by
  simp only [pushScript, Filling.list_toIndexed]

@[simp] theorem pushScript_inputs (s : DiskReading.Filling H A) :
    (pushScript d s).holes = s.holes.map (fun y => Filling.shift y d.diffeo d.oriented) := by
  conv_rhs => rw [←s.toIndexed_list]
  rw [IndexedFilling.list, List.map_ofFn]
  rfl

@[simp] theorem pushScript_sheet (s : DiskReading.Filling H A) :
    (pushScript d s).sheet = s.sheet.pushforward d.diffeo.toPartialDiffeomorph := rfl

def motion_pushScript (s : DiskReading.Filling H A) : s.Isotopy (pushScript d s) :=
  ⟨d.diffeo, d.oriented, d.isotopy, d.supported, by rw [pushScript_inputs]; exact List.forall₂_refl _, rfl⟩

lemma evaluation_pushScript (s : DiskReading.Filling H A) (h : EvaluationLaws H) :
    (pushScript d s).evaluation = s.evaluation :=
  (h.isotopy (motion_pushScript d s)).symm

variable {d}

set_option backward.isDefEq.respectTransparency false in
lemma InHalfBall.push (w : InHalfBall q s) (h : ∀ x∈{x|q x<0}, q (d.diffeo x)<0) : InHalfBall q (pushScript d s) where
  inputs u i := by
    rw [pushScript_inputs] at i
    obtain ⟨y, v, rfl⟩ := List.mem_map.mp i
    unfold OnOneSide
    simp only [Filling.shift, Slot.rechart_port, EmbeddedBall.place_body]
    rintro _ ⟨x, i, rfl⟩; exact h _ (w.inputs y v x i)
  sheet := by
    intro x v
    rw [pushScript_sheet, FramedSubmanifold.pushforward_diff_support] at v
    obtain ⟨x, v, rfl⟩ := v; exact h _ (w.sheet x v)

variable (a : InHalfBall q s) (b : InHalfBall (-q) t) (e : RimSplit q K A B)

lemma motion_left {S : Set AmbientSpace} (h : SupportedIn d S) (y : ∀ t x, q (d.isotopy.step t x) ≤
      q x)
    (b' : InHalfBall q (pushScript d s)) :
    Nonempty ((a.join b e).Isotopy (b'.join b e)) := by
  let U:={x|q x < 0}
  obtain ⟨f, g, k, l⟩ := exists_agreeing_motion (U := U) s h (isOpen_Iio.preimage q.continuous)
    (fun x h => a.sheet x h) (fun _ i x v => a.inputs _ i x v)
    (fun t x i => (y t x).trans_lt (show q x < 0 from i))
  replace g := g.mono inter_subset_right
  refine ⟨f.diffeo, f.oriented, f.isotopy, f.supported, ?_, ?_⟩
  · change List.Forall₂ _ ((s.holes++t.holes).map _) ((pushScript d s).holes++t.holes)
    rw [List.map_append, pushScript_inputs]
    refine List.rel_append (forall₂_map _ fun y i => pushInput_congr y (l y i)) ?_
    have w := forall₂_map t.holes (f := fun y => Filling.shift y f.diffeo f.oriented) (g := id)
      (fun y i => pushInput_fixed y f (fun x v => g.fixedNear (fun h => not_both_negative (show q x < 0 from h) (b.inputs y i x v))))
    simpa only [List.map_id] using w
  apply FramedSubmanifold.ext_frame
  rw [← push_add f (rfl : s.sheet.frame+t.sheet.frame = (a.join b e).sheet.frame),
    push_eq_of_agreement s.sheet k, push_eq_of_fixed f t.sheet g (fun x v y => not_both_negative (show q x < 0 from y) (b.sheet x v))]
  rfl

lemma motion_right {S : Set AmbientSpace} (h : SupportedIn d S)
    (y : ∀ t x, (-q) (d.isotopy.step t x) ≤ (-q) x)
    (b' : InHalfBall (-q) (pushScript d t)) :
    Nonempty ((a.join b e).Isotopy (a.join b' e)) := by
  obtain ⟨w⟩ := motion_left b (show InHalfBall (- -q) s from (neg_neg q).symm ▸ a) e.swap h y b'
  refine ⟨w.e, w.positive, w.move, w.fixed_off_disk, ?_, ?_⟩
  · have i := w.slots
    change List.Forall₂ _ ((t.holes++s.holes).map _) ((pushScript d t).holes++s.holes) at i
    rw [pushScript_inputs, List.map_append] at i
    have x := List.forall₂_take_append _ _ _ i
    have y := List.forall₂_drop_append _ _ _ i
    change List.Forall₂ _ ((s.holes++t.holes).map _) (s.holes++(pushScript d t).holes)
    rw [pushScript_inputs, List.map_append]
    apply List.rel_append <;> first | simpa using y | simpa using x
  apply FramedSubmanifold.ext_frame
  have h := w.transportsSheet
  rw [← show (b.join ((neg_neg q).symm ▸ a) e.swap).sheet =
      (a.join b e).sheet from FramedSubmanifold.ext_frame _ _
      (add_comm t.sheet.frame s.sheet.frame)]
  rw [h]
  exact add_comm _ _

end

end OAI.Geometry.Skein.BallOperations.Packing

namespace OAI.Geometry.Skein.BallOperations.Packing

open scoped ContDiff _root_.Topology _root_.Manifold DirectSum Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open DiskReading Axioms
open ArityExtension (Normal DiskIsotopy)

variable {L K R A B : FramedLink} {q : Axioms.Normal} {t : ℝ} {H : BallOperations}

/-- Common-time displacement, with isotopy pointing into the cut. -/
structure InwardMotion (t : ℝ) (q : Axioms.Normal) where
  motion : DiskIsotopy
  nonincreasing (s x) : q (motion.isotopy.step s x) ≤ q x
  moved_negative (x) (_ : x ∈ (roundPort t).body) : q (motion.diffeo x) < 0
  supported : ∃ S, SupportedIn motion S

lemma InwardMotion.end_nonincreasing {t} (s : InwardMotion t q) (x) :
    q (s.motion.diffeo x) ≤ q x := by
  rw [←s.motion.isotopy.ends]; exact s.nonincreasing 1 x

def InwardMotion.toHalfBallMotion (s : InwardMotion t q) (h : t < 0) : HalfBallMotion q :=
  ⟨s.motion, s.end_nonincreasing, t, h, s.moved_negative⟩

structure OpposedMotions (q : Axioms.Normal) where
  logRadius : ℝ
  logRadius_neg : logRadius < 0
  left : InwardMotion logRadius q
  right : InwardMotion logRadius (-q)

namespace InwardMotion

lemma eventually_exists_for_motion {d : DiskIsotopy} (c : ∃ S, SupportedIn d S)
    (p : ∀ s x, q (d.isotopy.step s x) ≤ q x) (j : q (d.diffeo 0) < 0) :
    ∀ᶠ t in atBot, ∃ s : InwardMotion t q, s.motion = d := by
  obtain ⟨r, h, k⟩ :=
    Metric.mem_nhds_iff.mp ((q.continuous.comp d.diffeo.continuous).continuousAt.eventually
    (Iio_mem_nhds j))
  filter_upwards [Real.tendsto_exp_atBot.eventually (gt_mem_nhds h)] with t i
  exact ⟨⟨d, p, fun x a => k (Metric.closedBall_subset_ball i (body_roundPort t ▸ a)), c⟩, rfl⟩

lemma eventually_exists (h : q ≠ 0) : ∀ᶠ t in atBot, Nonempty (InwardMotion t q) := by
  obtain ⟨u, _, b⟩ := ArityExtension.halfDisk_nonempty q h
  obtain ⟨d, c, y⟩ := exists_inward_motion u
  obtain ⟨p, i⟩ := y q b
  filter_upwards [eventually_exists_for_motion c p i] with t ⟨s, _⟩ using ⟨s⟩

end InwardMotion

def opposedMotions (h : q ≠ 0) : OpposedMotions q := by
  apply Classical.choice
  obtain ⟨t, v, ⟨x⟩, ⟨y⟩⟩ :=
    ((eventually_lt_atBot (0 : ℝ)).and ((InwardMotion.eventually_exists h).and
    (InwardMotion.eventually_exists (neg_ne_zero.mpr h)))).exists
  exact ⟨⟨t, v, x, y⟩⟩

open Substitution

section scale
variable {t : ℝ} (h : t < 0) {s : DiskReading.Filling H L} {u : DiskReading.Filling H R}

private abbrev scaling (t : ℝ) : Filling.DiskDiffeomorph := (radialDilation t).toDiffeomorph

def shrinkInput (p : Slot H) (t) := Filling.shift p (scaling t) (dilation_positive t)

def shrink (h : t < 0) (s : DiskReading.Filling H L) :=
  (plugLabeled (cylinder L t h) s.toIndexed).list

@[simp] lemma shrink_list {d : IndexedFilling H L} :
    shrink h d.list = (plugLabeled (cylinder L t h) d).list := by
  rw [shrink, Filling.list_toIndexed]

@[simp] lemma shrink_inputs : (shrink h s).holes = s.holes.map (shrinkInput · t) := by
  rw [shrink, Substitution.inputs]
  conv_rhs => rw [←s.toIndexed_list]
  rw [IndexedFilling.list, List.map_ofFn]; rfl

@[simp] lemma shrink_sheet : (shrink h s).sheet = s.sheet.pushforward (roundPort t).chart :=
  Substitution.sheet_shrink t _ rfl rfl s.toIndexed.ball

lemma shrink_evaluation (c : EvaluationLaws H) : (shrink h s).evaluation = s.evaluation := by
  rw (occs := .pos [2]) [←s.toIndexed_list]; exact Substitution.evaluation_cylinder_plug c t h _ rfl rfl s.toIndexed

lemma InHalfBall.shrink (a : InHalfBall q s) : InHalfBall q (shrink h s) where
  inputs p i := by
    rw [shrink_inputs] at i
    obtain ⟨u, li, rfl⟩ := List.mem_map.mp i
    unfold OnOneSide
    simp only [shrinkInput, Filling.shift, Slot.rechart_port]; erw [EmbeddedBall.place_body]
    rintro _ ⟨y, b, rfl⟩
    change q (radialDilation t y) < 0
    rw [radialDilation_apply, map_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) (a.inputs _ li _ b)
  sheet := by
    intro x l; rw [shrink_sheet] at l
    obtain ⟨y, ⟨_, b⟩, rfl⟩ := l
    rw [roundPort_apply, radialDilation_apply, map_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) (a.sheet _ b)

lemma InHalfBall.shrink_join (a : InHalfBall q s) (b : InHalfBall (-q) u) (e : RimSplit q K L R) :
    Packing.shrink h (a.join b e) = (a.shrink h).join (b.shrink h) e := by
  symm; apply InHalfBall.join_eq (a.shrink h) (b.shrink h)
  · rw [shrink_inputs, shrink_inputs, shrink_inputs]; exact List.map_append ..
  funext x
  rw [shrink_sheet, shrink_sheet, shrink_sheet, FramedSubmanifold.pushforward_frame _
      (roundPort t).chart (by trivial), Pi.add_apply,
    FramedSubmanifold.pushforward_frame _ (roundPort t).chart (by trivial),FramedSubmanifold.pushforward_frame _ (roundPort t).chart (by trivial)]
  rfl

end scale

namespace InwardMotion
variable (w : InwardMotion t q) (h : t < 0)

abbrev cylinder (w : InwardMotion t q) (L : FramedLink) (h : t < 0) :=
  (w.toHalfBallMotion h).cylinder L

def place (s : DiskReading.Filling H L) := pushScript w.motion (Packing.shrink h s)

private lemma place_inputs (s : IndexedFilling H L) :
    (place w h s.list).holes = s.children ((w.cylinder L h).ball 0) := by
  rw [place, pushScript_inputs, shrink_list, Substitution.inputs]
  unfold IndexedFilling.children
  rw [List.map_ofFn]; congr 1
  funext x

  refine congrArg ((s.slot x).rechart) ?_
  have port {p q : EmbeddedBall ℬ} (h : p.chart.toPartialEquiv = q.chart.toPartialEquiv) :
      p = q := by
    cases p; cases q; rename_i g _ _ l _ _; cases g; cases l; cases h; rfl
  apply port
  exact PartialEquiv.trans_assoc (s.ball.ball x).chart.toPartialEquiv
    (roundPort t).chart.toPartialEquiv w.motion.diffeo.toPartialDiffeomorph.toPartialEquiv

private lemma place_frame (s : IndexedFilling H L) :
    (place w h s.list).sheet = s.list.sheet.pushforward ((w.cylinder L h).ball 0).chart := by
  rw [place, pushScript_sheet, shrink_sheet, FramedSubmanifold.pushforward_pushforward]
  rfl

private lemma cylinder_sheet :
  (w.cylinder L h).surface = L.cone.pushforward ((w.cylinder L h).ball 0).chart := by
  change L.cone.pushforward _ = L.cone.pushforward ((roundPort t).chart.trans
      w.motion.diffeo.toPartialDiffeomorph)
  rw [←FramedSubmanifold.pushforward_pushforward, Substitution.cone_scale]; rfl

lemma place_eq_plug (s : IndexedFilling H L) :
    place w h s.list = (plugLabeled (w.cylinder L h) s).list := by
  apply InHalfBall.script_ext
  · rw [place_inputs, Substitution.inputs]
  funext x
  change _ = (Substitution.plug _ _).surface.frame x
  rw [place_frame]
  obtain ⟨y, rfl⟩ := (scaling t|>.trans w.motion.diffeo).surjective x
  let p := (w.cylinder L h).ball 0
  by_cases i : y ∈ disk 4
  · exact ((interior_frame _ _ (p.inside_sub (mem_image_of_mem _ i))).self_of_nhds).symm
  have v : (scaling t|>.trans w.motion.diffeo) y ∉ p.inside :=
    mt ((p.pre_inside (z := y) (show y ∈ p.chart.source from ⟨trivial, trivial⟩)).mp) i
  have j :
      (s.list.sheet.pushforward p.chart).frame (p.chart y) = (L.cone.pushforward p.chart).frame
        (p.chart y) :=
    move_of_frame _ ⟨trivial, trivial⟩ ((s.list.valid.outerCollar _ i).self_of_nhds)
  unfold p at j
  rw [←cylinder_sheet] at j
  exact j.trans ((exterior_frame _ _ v).self_of_nhds).symm

variable {s : DiskReading.Filling H A}

lemma inHalfBall_place (i : InHalfBall q s) : InHalfBall q (place w h s) :=
  (i.shrink h).push fun x y => (w.end_nonincreasing x).trans_lt (show q x < 0 from y)

def labeledCylinder (s : DiskReading.Filling H A) :=
  (parentDrawing (w.cylinder A h) s.degree s.label).list

lemma inHalfBall_cylinder (s : DiskReading.Filling H A) (e : RimSplit q K A B) :
    InHalfBall q (labeledCylinder w h s) :=
  inHalfBall_of_drawing ((w.toHalfBallMotion h).supportedOnSide e)

lemma graft_place (s : DiskReading.Filling H A) :
    Nonempty ((labeledCylinder w h s).Substitution (place w h s)) := by
  suffices ∀ d : IndexedFilling H A,
      Nonempty ((labeledCylinder w h d.list).Substitution (place w h d.list)) by simpa only [s.toIndexed_list] using this s.toIndexed
  intro d
  rw [place_eq_plug]
  unfold labeledCylinder Filling.label DiskReading.Filling.degree
  rw [Filling.list_toIndexed]
  exact ⟨Substitution.graft _ _⟩

end InwardMotion

variable {s : DiskReading.Filling H A} {u : DiskReading.Filling H B}
    (d : OpposedMotions q) (e : RimSplit q K A B)

lemma joinedEvaluation (c : EvaluationLaws H) (x : InHalfBall q s) (y : InHalfBall (-q) u) :
    (x.join y e).evaluation = ((d.left.inHalfBall_cylinder d.logRadius_neg s e).join
      (d.right.inHalfBall_cylinder d.logRadius_neg u e.swap) e).evaluation := by
  let a := d.left.inHalfBall_place d.logRadius_neg x
  let b := d.right.inHalfBall_place d.logRadius_neg y
  let h := d.logRadius_neg

  rw [←shrink_evaluation h c, InHalfBall.shrink_join]
  calc
    _ = (a.join (y.shrink h) e).evaluation := c.isotopy (motion_left _ _ _ d.left.supported.choose_spec d.left.nonincreasing a |>.some)
    _ = (a.join b e).evaluation := c.isotopy (motion_right _ _ _ d.right.supported.choose_spec d.right.nonincreasing b |>.some)
    _ = (a.join (d.right.inHalfBall_cylinder h u e.swap) e).evaluation := (c.substitute (InHalfBall.graft_right a _ _ b (d.right.graft_place h u).some)).symm
    _ = ((d.left.inHalfBall_cylinder h s e).join (d.right.inHalfBall_cylinder h u e.swap) e).evaluation := (c.substitute (InHalfBall.graft_left _ _ _ a (d.left.graft_place h s).some)).symm

end

end OAI.Geometry.Skein.BallOperations.Packing
