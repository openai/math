import OAI.Geometry.FramedLink.CrossingResolution
import OAI.Geometry.FramedLink.StrandClosure

/-!
Strand charts in a based oriented box close a braid by matching its end germs to the exterior
strands.
-/

/-! ## Closing through-braids via a common exterior -/

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

structure BasedBox (M : Manifold.Collars.OrientedManifold 3) (x : M.X) where
  box : C(BoxCoord, M.X)
  field : OrientedBox M box
  leads : PathClass x (box 0)

variable {M : Manifold.Collars.OrientedManifold 3} {x : M.X}

namespace BasedBox

variable (v : BasedBox M x)

def strandChart (k : ℝ → DiskVec) : NormalChart ℝ M := curry (strandTube v.box k)

lemma axis_strandChart (k) (t) :
    axis (v.strandChart k) t = v.box (k t, t) :=
  congrArg v.box (toBoxCoord_zero t)

lemma strandChart_germ {k k' : ℝ → DiskVec} {t}
    (e : k =ᶠ[𝓝 t] k') : v.strandChart k =ᶠ[𝓝 t] v.strandChart k' := by
  filter_upwards [e] with y h
  funext z
  dsimp [strandChart, strandTube, toBoxCoord]
  rw [h]

lemma orientedAt {k} (s : ContDiff ℝ ∞ k) (t) : OrientedAt line (v.strandChart k) t :=
  (v.field.strandTube s t).positive

private def endpointCoord (d : DiskVec) (t : ℝ) :=
  toBoxCoord (fun _ => d) (t+0, 0)

private lemma endpointCoord_val (d) (t) : endpointCoord d t = (d, t) := by
  simp [endpointCoord, toBoxCoord_zero]

private def radialClass (d : DiskVec) (t : ℝ) : PathClass (v.box 0) (v.box (endpointCoord d t)) :=
  (Path.Homotopic.Quotient.mk (Path.segment 0 (endpointCoord d t))).map v.box

def endpoint (d : DiskVec) (t : ℝ) : BasedEnd M x where
  chart y := v.strandChart (fun _ => d) (t+y)
  path := v.leads.trans (v.radialClass d t)

lemma endpoint_foot (d t y) :
    (v.endpoint d t).chart y = v.strandChart (fun _ => d) (t+y) := rfl

lemma axis_endpoint (d t) :
    axis (v.endpoint d t).chart 0 = v.box (d, t) :=
  congrArg v.box (endpointCoord_val d t)

private lemma mapsPathClass_radialClass (d t) :
    MapsPathClass v.box 0 (d, t) (v.radialClass d t) := by
  have h : MapsPathClass v.box 0 (endpointCoord d t) (v.radialClass d t) :=
    ⟨_, (RepresentsPath.mk _).map v.box⟩
  nth_rw 1 [← endpointCoord_val]
  exact h

lemma mapsPathClass_endpoint (d t d' t') : MapsPathClass v.box (d, t) (d', t')
    (basepointChange (v.endpoint d t) (.refl _) (v.endpoint d' t')) := by
  let a := v.endpoint d t
  let b := v.endpoint d' t'
  let f := (v.radialClass d t).symm.trans (v.radialClass d' t')
  have e : a.path.trans f = b.path := by
    simp [a, b, f, endpoint, Path.Homotopic.Quotient.trans_assoc]
  have k : basepointChange a (.refl _) b = f := by
    unfold basepointChange
    rw [← e]
    simp
  rw [k]
  exact (v.mapsPathClass_radialClass d t).symm.trans (v.mapsPathClass_radialClass d' t')

def standardAlong (a b : ℝ) (H : NormalChart ℝ M) : FrameCondition M :=
  fun w => ∀ t ∈ Icc a b, StandardFrameAt line w H t

def arcRange (a b : ℝ) (H : NormalChart ℝ M) :=
  axis H '' Ioc a b

def fieldSet :=
  v.box '' ({d : DiskVec | ‖d‖ ≤ 2} ×ˢ Ioc (-2) 2)

variable {ι : Type}

/-- A system of common exteriors. -/
structure DisjointArcs (feet : ι → DiskVec) (g : ι → PathClass x x)
    (F : ι → NormalChart ℝ M) : Prop where
  framedArc (i) : FramedArc (v.endpoint (feet i) 2) (g i) (v.endpoint (feet i) (-2))
    (arcRange 2 10 (F i)) (standardAlong 2 10 (F i)) 2 10 (F i)
  separate {i j} : i ≠ j → Disjoint (arcRange 2 10 (F i)) (arcRange 2 10 (F j))
  avoid (i) : Disjoint (arcRange 2 10 (F i)) v.fieldSet

variable {feet : ι → DiskVec} {σ : ι → ι} {k : ι → ℝ → DiskVec}
  {g : ι → PathClass x x} {F : ι → NormalChart ℝ M}

lemma strandChart_framedArc (h : Braid feet σ k) (i) :
    FramedArc (v.endpoint (feet i) (-2)) (.refl _) (v.endpoint (feet (σ i)) 2)
      (arcRange (-2) 2 (v.strandChart (k i))) (standardAlong (-2) 2 (v.strandChart (k i))) (-2) 2
        (v.strandChart (k i)) where
  lt := by norm_num
  orientedAt t _ := v.orientedAt (h.smooth i) t
  start := by
    simp only [endpoint_foot, add_sub_cancel]
    exact v.strandChart_germ (h.left i (-2) (by norm_num))
  stop := by
    simp only [endpoint_foot, add_sub_cancel]
    exact v.strandChart_germ (h.right i 2 (by norm_num))
  representsPath := by
    rw [show axis (v.strandChart (k i)) ∘ FramedLink.interpolate (-2) 2 = v.box ∘
        (fun t => (k i (FramedLink.interpolate (-2) 2 t), FramedLink.interpolate (-2) 2 t)) from
      funext fun t => v.axis_strandChart _ _]
    apply (v.mapsPathClass_endpoint ..).representsPath
    · exact ((h.smooth i).continuous.comp (interpolate_ct ..)).prodMk (interpolate_ct ..)
    · simp only [interpolate_start, (h.left i (-2) (by norm_num)).self_of_nhds]
    · simp only [interpolate_stop, (h.right i 2 (by norm_num)).self_of_nhds]
  bij := by
    refine InjOn.bijOn_image fun _ _ _ _ e => ?_
    rw [axis_strandChart, axis_strandChart] at e
    exact congrArg Prod.snd (v.field.inj e)
  standardFrameAt _ := id

lemma strandChart_subset (h : Braid feet σ k) (i) :
    arcRange (-2) 2 (v.strandChart (k i)) ⊆ v.fieldSet := by
  rintro _ ⟨t, ht, rfl⟩
  rw [axis_strandChart]
  exact ⟨(k i t, t), ⟨(h.bound i t).le.trans (by norm_num), ht⟩, rfl⟩

lemma strandChart_disjoint (h : Braid feet σ k) {i j} (ne : i ≠ j) :
    Disjoint (arcRange (-2) 2 (v.strandChart (k i))) (arcRange (-2) 2 (v.strandChart (k j))) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨t, _, rfl⟩ ⟨u, _, e⟩
  rw [axis_strandChart, axis_strandChart] at e
  obtain ⟨e, rfl⟩ := Prod.mk.inj (v.field.inj e)
  exact ne (h.sep _ e.symm)

structure BraidClosure (F : ι → NormalChart ℝ M) (k : ι → ℝ → DiskVec)
    (w : Frame M.toOpenManifold) :
    Prop where
  supp : Skein.TangleCategory.support w = ⋃ i, arcRange 2 10 (F i) ∪ arcRange (-2) 2 (v.strandChart (k i))
  standardAlongArc (i) : standardAlong 2 10 (F i) w
  standardAlongStrandChart (i) : standardAlong (-2) 2 (v.strandChart (k i)) w

variable {v} {w : Frame M.toOpenManifold}

lemma DisjointArcs.braidClosure (a : v.DisjointArcs feet g F) (h : Braid feet σ k) {l}
    (c : Cycles σ l) :
    ∃ w, v.BraidClosure F k w ∧ RepresentsLink M w (l.map fun word => ⟨x, productLoop g word⟩) := by
  have d (i j) := (a.avoid i).mono_right (v.strandChart_subset h j)
  let S i := arcRange 2 10 (F i) ∪ arcRange (-2) 2 (v.strandChart (k i))
  let L i : FrameCondition M :=
    fun w => standardAlong 2 10 (F i) w ∧ standardAlong (-2) 2 (v.strandChart (k i)) w
  let p i := v.endpoint (feet i) 2
  have step (i) : Joins (p i) (g i) (p (σ i)) (S i) (L i) := by
    have k' := (a.framedArc i).joins.append (v.strandChart_framedArc h i).joins (d i i)
    rw [Path.Homotopic.Quotient.trans_refl] at k'
    exact k'
  have dj : Pairwise (Function.onFun Disjoint S) :=
    fun i j n => disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨a.separate n, d i j⟩,
       disjoint_union_right.mpr ⟨(d j i).symm, v.strandChart_disjoint h n⟩⟩
  obtain ⟨w, t, s, lw⟩ := Joins.exists_closure_by_cycles step dj c
  exact ⟨w, ⟨s, fun i => (lw i).1, fun i => (lw i).2⟩, t⟩

lemma BraidClosure.standardStrands (cw : v.BraidClosure F k w) (a : v.DisjointArcs feet g F)
    (h : Braid feet σ k) :
    StandardStrands M 2 v.box w k where
  through i t ht := v.field.through (h.smooth i) t
    (cw.standardAlongStrandChart i t (Ioo_subset_Icc_self (abs_lt.mp ht)))
  off z hz n := by
    apply zero_of_off (w := pullFrame smoothBox v.box w) (x := z)
    intro bad
    have hz' := (v.field.localDiffeoAt z).supp_iff.mp bad
    rw [cw.supp] at hz'
    obtain ⟨i,out|leg⟩ := mem_iUnion.mp hz'
    · exact disjoint_left.mp (a.avoid i) out
        ⟨z, ⟨hz.1.le, Ioo_subset_Ioc_self (abs_lt.mp hz.2)⟩, rfl⟩
    obtain ⟨t, _, e⟩ := leg
    rw [axis_strandChart] at e
    obtain rfl := v.field.inj e
    exact n i rfl

end BasedBox

variable {ι : Type} {feet : ι → DiskVec} {σ σ' : ι → ι}
    {k k' : ι → ℝ → DiskVec}

lemma Braid.feet_inj (h : Braid feet σ k) : Injective feet := by
  intro i j e
  apply h.sep (-1)
  exact (h.left i _ le_rfl).self_of_nhds.trans
    (e.trans (h.left j _ le_rfl).self_of_nhds.symm)

lemma Braid.inj (h : Braid feet σ k) : Injective σ := by
  intro i j e
  apply h.sep 1
  exact (h.right i _ le_rfl).self_of_nhds.trans
    ((congrArg feet e).trans (h.right j _ le_rfl).self_of_nhds.symm)

lemma Braid.shared [Finite ι] (h : Braid feet σ k) (h' : Braid feet σ' k')
    (i) {t : ℝ} (ht : 1 ≤ |t|) : ∃ j, k i =ᶠ[𝓝 t] k' j := by
  rcases le_abs.mp ht with t1|t1
  · obtain ⟨j, e⟩ := Finite.surjective_of_injective h'.inj (σ i)
    exact ⟨j, ((h.right i t t1).and (h'.right j t t1)).mono fun _ p =>
      p.1.trans ((congrArg feet e.symm).trans p.2.symm)⟩
  · have e : t ≤ -1 := by linarith
    exact ⟨i, ((h.left i t e).and (h'.left i t e)).mono fun _ p => p.1.trans p.2.symm⟩

namespace BasedBox
variable [Finite ι] {v : BasedBox M x} {g : ι → PathClass x x} {F : ι → NormalChart ℝ M}
    {w w' : Frame M.toOpenManifold}

lemma BraidClosure.match (cw : v.BraidClosure F k w) (cw' : v.BraidClosure F k' w')
    (a : v.DisjointArcs feet g F) (h : Braid feet σ k) (h' : Braid feet σ' k')
    {y} (hy : y ∉ v.box '' cube 1) (mem : y ∈ Skein.TangleCategory.support w) :
    w y = w' y := by
  rw [cw.supp] at mem
  obtain ⟨i,out|leg⟩ := mem_iUnion.mp mem
  · obtain ⟨t, ht, rfl⟩ := out
    have d := Ioc_subset_Icc_self ht
    exact ((a.framedArc i).orientedAt t d).match (cw.standardAlongArc i t d) (cw'.standardAlongArc i t d)
  obtain ⟨t, ht, rfl⟩ := leg
  have high : 1 ≤ |t| :=
    le_of_not_gt fun low => hy ⟨(k i t, t), ⟨h.bound i t, low⟩, (v.axis_strandChart _ _).symm⟩
  obtain ⟨j, e⟩ := h.shared h' i high
  have d := Ioc_subset_Icc_self ht
  exact (v.orientedAt (h.smooth i) t).match (cw.standardAlongStrandChart i t d)
    ((cw'.standardAlongStrandChart j t d).germ (v.strandChart_germ e.symm))

lemma BraidClosure.eqOn (cw : v.BraidClosure F k w) (cw' : v.BraidClosure F k' w')
    (a : v.DisjointArcs feet g F) (h : Braid feet σ k) (h' : Braid feet σ' k') :
    EqOn w w' (v.box '' cube 1)ᶜ := by
  intro y hy
  by_cases e : y ∈ Skein.TangleCategory.support w
  · exact cw.match cw' a h h' hy e
  by_cases e' : y ∈ Skein.TangleCategory.support w'
  · exact (cw'.match cw a h' h hy e').symm
  rw [zero_of_off e, zero_of_off e']

lemma DisjointArcs.close {κ : Type} {ρ : κ → ι → ι} {j : κ → ι → ℝ → DiskVec}
    {l : κ → List (List ι)} (a : v.DisjointArcs feet g F)
    (h : ∀ c, Braid feet (ρ c) (j c)) (cy : ∀ c, Cycles (ρ c) (l c)) :
    ∃ w : κ → Frame M.toOpenManifold,
      (∀ c, StandardStrands M 2 v.box (w c) (j c)) ∧
      (∀ c c', EqOn (w c) (w c') (v.box '' cube 1)ᶜ) ∧
      ∀ c, RepresentsLink M (w c) ((l c).map fun word => ⟨x, productLoop g word⟩) := by
  choose w cw tells using fun c => a.braidClosure (h c) (cy c)
  exact ⟨w, fun c => (cw c).standardStrands a (h c),
    fun c c' => (cw c).eqOn (cw c') a (h c) (h c'), tells⟩

end BasedBox

end

end OAI.Geometry.FramedLink
