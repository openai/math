module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonPose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Layout

/-!
# Stages for the critical calculation

A laid-out family of fully critical stars. Operations taking the
pane, sublists of spokes, or changing the rectangular base. We
include some notation for working with arbitrary auxiliary twists
in such a window.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical

open P2 BSD.Bound WX

variable {C : Context} {W : WX C}

/-- Critical stage. -/
structure Stage (W : WX C) where
  p : W.Pose
  X : W.α → Ribbon
  h : p.Lays X
  crit (a) : (X a).Critical

section
variable (d : W.T)

/-- Width at a coordinate. -/
def width : W.I → W.Depth := d.twist.width

/-- Rectangular. -/
def Flat : Prop := d.leg = 0 ∧ d.twist.seam = 0


lemma Flat.eq {d : W.T} (h : Flat d) :
    d = LegTwist.rectangle d.twist.pole :=
  LegTwist.ext (Twist.ext rfl h.2) h.1

lemma flat_rectangle (b : W.I → W.P) : Flat (W := W) (LegTwist.rectangle b) := ⟨rfl,rfl⟩

lemma Flat.zero : Flat (W := W) 0 := ⟨rfl,rfl⟩

lemma Flat.add {d e : W.T} (h : Flat d) (g : Flat e) : Flat (d+e) := by
  simp [Flat,h.1,h.2,g.1,g.2]

lemma Flat.sub {d e : W.T} (h : Flat d) (g : Flat e) : Flat (d-e) := by
  simp [Flat,h.1,h.2,g.1,g.2]

@[simp] lemma width_zero (i) : width (W := W) 0 i = 0 := by simp [width]
@[simp] lemma width_add (e i) : width (d+e) i = width d i + width e i := by simp [width]
@[simp] lemma width_sub (e i) : width (d-e) i = width d i - width e i := by simp [width]
@[simp] lemma width_rectangle (b : W.I → W.P) (i) :
    width (W := W) (LegTwist.rectangle b) i = mass (b i) := by simp [width]

lemma Flat.width_eq {d : W.T} (h : Flat d) (i) :
    width d i = mass (d.twist.pole i) :=
  (congrArg (fun d => width d i) h.eq).trans (width_rectangle ..)

end


open SharedCat

namespace Stage

variable (S : Stage W)

abbrev r := S.p.root
abbrev l := S.p.nodes
abbrev cut := S.h.cut
abbrev w := S.h.box.w
abbrev base := S.h.twist
def len (i : W.I) : W.Depth := mass (S.h.seam i)
def need : W.Depth := ⟨_, (S.h.ctrl.margin C).add S.h.ctrl.buffer⟩

lemma passive (a) : (S.X a).Passive := (S.crit a).passive (S.h.valid a)

lemma nr {i} (hi : i ∈ S.l) : i ≠ S.r := S.p.ne_root hi

lemma in_star {i} (hi : i ∈ S.l) (a) :
    W.k a i ∈ (S.X a).leaves := (S.h.mem_leaves a i).mpr hi

lemma width_base_apply (i a) :
    width S.base i a = (S.X a).width (W.k a i) := by
  rw [base,Sample.twist,width_rectangle]
  rfl

lemma flat_base : Flat S.base := flat_rectangle _

lemma base_nonneg {i} (hi : i ≠ S.r) : 0 ≤ width S.base i :=
  fun a => by
    rw [width_base_apply]
    exact S.passive a _ (by rw [← S.h.root]; exact (W.k a).injective.ne hi)

lemma len_nonneg (i) : 0 ≤ S.len i := map_nonneg _ (S.h.seam_nonneg i)

lemma len_apply {i} (hi : i ∈ S.l) (a) :
    S.len i a = ((S.X a).star.spoke (W.k a i)).mass := by
  change mass (S.h.seam i a) = _
  rw [S.h.seam_apply hi a]

  rfl

lemma base_leaf {i} (hi : i ∈ S.l) : width S.base i = S.len i :=
  Ctrl.ext (funext fun a => by
    rw [width_base_apply, S.crit a _ (S.in_star hi a), S.len_apply hi])

lemma width_cut {i} (hi : i ∈ S.l) :
    width (S.cut i).val i = S.len i := by
  simp [cut,width,len,S.p.ne_root hi]

lemma width_cut_out {i j} (hi : j ≠ i) (hr : j ≠ S.r) :
    width (S.cut i).val j = 0 := by
  simp [cut,width,hi,show j ≠ S.p.root from hr]

lemma leg_cut (i) : (S.cut i).val.leg = 0 := rfl


lemma need_nonneg : 0 ≤ S.need :=
  fun a => add_nonneg ((S.X a).margin_nonneg C) ((S.X a).buffer_nonneg)

lemma need_apply (a) : S.need a = (S.X a).margin C + (S.X a).buffer := rfl

lemma high (P : W.Cap) :
    S.h.wireBox.High P ↔ S.need - width S.base S.r ≤ P.deg := by
  have e : S.need - width S.base S.r = S.h.wireBox.ceil :=
    Ctrl.ext (funext fun a => by
      rw [Ctrl.sub_apply,width_base_apply,S.h.root]
      rfl)
  rw [e]


/-- The pane. -/
@[instance_reducible]
def pane : Stage W where
  p := .point S.r
  X a := (S.X a).pane
  h := S.h.pane S.passive
  crit _ := Ribbon.critical_pane _

lemma need_pane : S.pane.need ≤ S.need :=
  fun a => add_le_add le_rfl <| le_trans (by simp [Ribbon.buffer,pane]) ((S.X a).buffer_nonneg)



lemma nodup {ks} (hp : List.Subperm ks S.l) : ks.Nodup := by
  obtain ⟨_,e,m⟩ := hp
  exact e.nodup_iff.mp (S.p.nodup_nodes.sublist m)

lemma singleton {i} (hi : i ∈ S.l) : [i].Subperm S.l :=
  (List.singleton_sublist.mpr hi).subperm

section

variable {ks : List W.I}

/-- Keep an ordered subset of spokes. -/
@[instance_reducible]
def trim (hp : ks.Subperm S.l) : Stage W where
  p := ⟨S.r,ks,List.nodup_cons.mpr
    ⟨fun g => S.p.root_notMem_nodes (hp.subset g), S.nodup hp⟩⟩
  X a := (S.X a).keep (W.k a '' {i | i ∈ ks})
  crit a := (S.crit a).keep _
  h := by
    let f := S.h.keep_of {i | i ∈ ks} (fun a => W.k a '' {i | i ∈ ks})
      (fun a i _ => by simp)
      (fun a _ hi _ => S.passive a _ ((S.X a).mem_leaves.mp hi).2)
    refine ⟨f.toSample, f.change rfl ?_⟩
    ext i
    rw [NodePose.mem_leaves_keep]
    exact ⟨And.right,fun hi => ⟨hp.subset hi,hi⟩⟩

lemma need_trim (hp : ks.Subperm S.l) : (S.trim hp).need ≤ S.need :=
  fun a => add_le_add le_rfl ((S.X a).buffer_keep_le _)

lemma trim_cut (hp : ks.Subperm S.l) {i} (hi : i ∈ ks) :
    (S.trim hp).cut i = S.cut i :=
  (S.trim hp).h.cut_eq S.h hi (hp.subset hi) (fun _ => rfl) (fun _ => rfl)

lemma trim_ps (hp : ks.Subperm S.l) :
    (S.trim hp).h.box.ps = ks.map S.cut :=
  List.map_inj_left.mpr (fun _ => S.trim_cut hp)


lemma trim_len (hp : ks.Subperm S.l) {i} (hi : i ∈ ks) :
    (S.trim hp).len i = S.len i := by
  rw [← (S.trim hp).base_leaf hi, ← S.base_leaf (hp.subset hi)]
  rfl

end


/-- Critical widths at all the stage leaves, and passive elsewhere. -/
structure Strip (d : W.T) : Prop where
  flat : Flat d
  leaf : ∀ i ∈ S.l, width d i = S.len i
  pos : ∀ i, i ≠ S.r → 0 ≤ width d i

lemma strip_base : S.Strip S.base :=
  ⟨S.flat_base,fun _ => S.base_leaf,fun _ => S.base_nonneg⟩


@[instance_reducible]
def draft (d : W.T) (a : W.α) : Ribbon :=
  { S.X a with
    base := Function.extend (W.k a)
      (fun i => d.twist.pole i a) (fun _ => C.R.ref) }

lemma draft_base (d a i) :
    (S.draft d a).base (W.k a i) = d.twist.pole i a :=
  (W.k a).injective.extend_apply (fun j => d.twist.pole j a) (fun _ => C.R.ref) i

lemma draft_out (d a) {y} (hy : y ∉ W.range a) :
    (S.draft d a).base y = C.R.ref :=
  Function.extend_apply' (fun j => d.twist.pole j a) (fun _ => C.R.ref) _ hy


namespace Strip
variable {S} {d : W.T} (h : S.Strip d)
include h

lemma draft_width (a i) :
    (S.draft d a).width (W.k a i) = width d i a := by
  rw [Ribbon.width,draft_base,h.flat.width_eq]
  rfl

lemma draft_leaf {a y} (hy : y ∈ (S.X a).leaves) :
    (S.draft d a).width y = (S.X a).width y := by
  rw [← S.h.leaves a] at hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy
  rw [h.draft_width,h.leaf i hi,← S.width_base_apply,S.base_leaf hi]


lemma lays : S.p.Lays (S.draft d) := by
  have ax a : (S.draft d a).axes C ⊆ W.range a :=
    fun _ hy => hy.elim (fun hh => S.h.face a hh)
      (fun e => by_contradiction fun hy => e (S.draft_out d a hy))
  let g := S.h.geo
  refine ⟨Sample.make ⟨?_,g.edges,g.coeff,g.scale,g.inv_scale⟩ ?_ S.h.weight ax,
    S.h.toFits.of_star (fun _ => rfl)⟩
  · refine Controlled.select
      (x := fun i : Option W.I => fun z => i.elim C.R.ref (fun j => d.twist.pole j z.1)) ?_ ?_
    · rintro (_|i)
      · exact Controlled.const _ _
      · exact (d.twist.pole i).controlled.reindex Prod.fst (.refl _)
    · rintro ⟨a,y⟩
      by_cases hy : y ∈ W.range a
      · obtain ⟨i,rfl⟩ := hy
        exact ⟨some i,(S.draft_base ..).symm⟩
      · exact ⟨none,(S.draft_out _ _ hy).symm⟩
  · intro a
    let v := S.h.valid a
    refine ⟨(W.block a).finite.subset (ax a),(ax a).trans (W.block a).subset,
      v.arithmetic,fun y hy => ?_,v.pos⟩
    by_cases hx : y ∈ W.range a
    · obtain ⟨i,rfl⟩ := hx
      rw [h.draft_width]
      exact h.pos i (fun e => hy ((S.h.mem_face a i).mpr (.inl e))) a
    · rw [Ribbon.width,draft_out _ _ _ hx]
      simpa [Realization.ref] using C.R.b_pos.le


/-- Rebase the stage. -/
@[instance_reducible]
def move : Stage W where
  p := S.p
  X := S.draft d
  h := h.lays
  crit a _ hy := (h.draft_leaf hy).trans (S.crit a _ hy)


lemma base : h.move.base = d := by
  have e : h.move.h.toSample.base = d.twist.pole := funext fun i =>
    Ctrl.ext (funext fun a => S.draft_base d a i)
  rw [Stage.base,Sample.twist,e]
  exact h.flat.eq.symm

lemma ps : h.move.h.box.ps = S.h.box.ps := rfl

lemma need : h.move.need = S.need := by
  apply Ctrl.ext
  funext a
  have eb : (S.draft d a).buffer = (S.X a).buffer :=
    Finset.sum_congr rfl (fun y hy => by rw [h.draft_leaf hy]; rfl)
  rw [need_apply,need_apply]
  exact congrArg _ eb

end Strip

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical
