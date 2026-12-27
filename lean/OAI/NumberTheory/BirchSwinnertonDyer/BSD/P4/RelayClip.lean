module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Basic

/-!
# Restricting to finite horizon

`Packet.clip` restricts the active summands to span-bounded times;
it preserves the ambient objects.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P4

variable {C : Type*} [Category* C] [Preadditive C]

/-- Multiply each sector action by the action on `u`. -/
def PartialSectorProj.mask {ι : Type*} {I : Finset ι} {X : C}
    (p : PartialSectorProj I X) {u} (hu : IsSector I u) :
    PartialSectorProj I X where
  cut s := p.cut s ≫ p.cut u
  empty := by rw [p.empty, zero_comp]
  inter hs ht := by
    rw [p.inter hs ht, Category.assoc, Category.assoc, p.commute_assoc hu ht, p.idem hu]
  compl hs := by rw [p.compl hs, Preadditive.sub_comp]

namespace Relay
open SharedCat

variable {I J : Face} {j : ℕ} {s t : Set Times} {lo hi H : ℝ}

/-- Times that can contribute to a removal. -/
def eligible (lo hi : ℝ) (_e : Adds j I J) : Set Times :=
  ⋃ r ∈ I, chamber J r ∩ {t | t j - t r ∈ Set.Icc lo hi}

lemma sector_eligible (lo hi : ℝ) (e : Adds j I J) :
    IsSector J (eligible lo hi e) :=
  .biUnion fun _ hr => (sector_chamber ..).inter (.Icc e.mem (e.subset hr) _ _)

namespace Ops
variable (R : Ops C)

@[reassoc] lemma cut_comm (hs : IsSector I s) (ht : IsSector I t) :
    R.cut I s ≫ R.cut I t = R.cut I t ≫ R.cut I s :=
  (R.proj I).commute hs ht

@[reassoc] lemma unit_cut (hs : IsSector I s) :
    R.unit I ≫ R.cut I s = R.cut I s :=
  (R.proj I).univ_comp hs

@[reassoc] lemma cut_mul (hs : IsSector I s) (ht : IsSector I t) :
    R.cut I s ≫ R.cut I t = R.cut I (s ∩ t) :=
  ((R.proj I).inter hs ht).symm

def spanProj (H : ℝ) (I : Face) := R.cut I (spanCut I H)

@[reassoc] lemma unit_span (H : ℝ) (I : Face) :
    R.unit I ≫ R.spanProj H I = R.spanProj H I :=
  R.unit_cut (sector_spanCut ..)

@[reassoc] lemma span_unit (H : ℝ) (I : Face) :
    R.spanProj H I ≫ R.unit I = R.spanProj H I :=
  (R.proj I).comp_univ (sector_spanCut ..)

@[reassoc] lemma span_cut (H : ℝ) (hs : IsSector I s) :
    R.spanProj H I ≫ R.cut I s = R.cut I s ≫ R.spanProj H I :=
  R.cut_comm (sector_spanCut ..) hs

@[reassoc] lemma span_span {H' : ℝ} (h : H ≤ H') (I : Face) :
    R.spanProj H' I ≫ R.spanProj H I = R.spanProj H I :=
  (R.proj I).comp_of_superset (sector_spanCut ..) (sector_spanCut ..) (spanCut_mono h)

@[reassoc] lemma span_cut_span (H : ℝ) (hs : IsSector I s) :
    R.spanProj H I ≫ R.cut I s ≫ R.spanProj H I = R.cut I s ≫ R.spanProj H I := by
  rw [R.span_cut_assoc _ hs, R.span_span le_rfl]

@[instance_reducible] def masked (H : ℝ) : Ops C where
  X := R.X
  proj I := (R.proj I).mask (sector_spanCut I H)
  ins e := R.ins e ≫ R.spanProj H _
  rm e := R.rm e ≫ R.spanProj H _

lemma masked_ins (e : Adds j I J) :
    (R.masked H).ins e = R.ins e ≫ R.spanProj H J := rfl

lemma masked_rm (e : Adds j I J) :
    (R.masked H).rm e = R.rm e ≫ R.spanProj H I := rfl

lemma masked_cut :
    (R.masked H).cut I s = R.cut I s ≫ R.spanProj H I := rfl

lemma masked_unit (I : Face) : (R.masked H).unit I = R.spanProj H I := R.unit_span H I

lemma masked_root (I : Face) (r : ℕ) :
    (R.masked H).root I r = R.root I r ≫ R.spanProj H I := rfl

lemma masked_leaf (e : Adds j I J) :
    (R.masked H).leaf e = R.leaf e ≫ R.spanProj H J := by
  rw [leaf, masked_ins, masked_cut, Category.assoc,
    R.span_cut_span H (sector_chamber ..).compl, leaf, Category.assoc]

end Ops

namespace Packet

variable {R R' : Packet C}

@[reassoc] lemma Window.eligible_rm (w : R.Window lo hi) (e : Adds j I J) :
    R.cut J (eligible lo hi e) ≫ R.rm e = R.rm e := by
  refine R.ext_src R.void (R.unit_cut_assoc (sector_eligible ..) _)
    (R.unit_rm e) fun r hr => ?_
  unfold Ops.root
  rw [R.cut_comm_assoc (sector_chamber ..) (sector_eligible ..)]

  change _ ≫ R.root J r ≫ R.rm e = R.root J r ≫ R.rm e
  rcases e.mem_iff.mp hr with rfl|hr'
  · rw [R.root_rm_zero, comp_zero]
  rw [← w e hr']
  unfold Ops.root
  rw [R.cut_mul_assoc (sector_chamber ..) (.Icc e.mem hr _ _),
      R.cut_mul_assoc (sector_eligible ..) ((sector_chamber ..).inter (.Icc e.mem hr _ _)),
      Set.inter_eq_self_of_subset_right]
  exact fun _ h => Set.mem_iUnion₂.mpr ⟨r,hr',h⟩

@[reassoc] lemma span_ins_span (R : Packet C) (H : ℝ) (e : Adds j I J) :
    R.spanProj H I ≫ R.ins e ≫ R.spanProj H J = R.ins e ≫ R.spanProj H J := by
  unfold Ops.spanProj
  rw [R.cut_ins_assoc e (sector_spanCut ..),
      R.cut_mul ((sector_spanCut ..).mono e.subset) (sector_spanCut ..),
      Set.inter_eq_self_of_subset_right (spanCut_restrict e.subset)]

@[reassoc] lemma Window.span_rm (w : R.Window lo hi) (le : hi ≤ H) (e : Adds j I J) :
    R.spanProj H J ≫ R.rm e = R.rm e ≫ R.spanProj H I := by
  unfold Ops.spanProj
  rw [← R.cut_rm e (sector_spanCut ..), ← w.eligible_rm e,
      R.cut_mul_assoc (sector_spanCut ..) (sector_eligible ..),
      R.cut_mul_assoc ((sector_spanCut ..).mono e.subset) (sector_eligible ..)]
  suffices spanCut J H ∩ eligible lo hi e = spanCut I H ∩ eligible lo hi e by rw [this]
  ext t
  exact and_congr_left fun h => by
    obtain ⟨r,hr,hc₁,_,h₂⟩ := Set.mem_iUnion₂.mp h
    exact spanCut_add e hc₁ hr (h₂.trans le)

@[reassoc] lemma Window.span_rm_span (w : R.Window lo hi) (le : hi ≤ H) (e : Adds j I J) :
    R.spanProj H J ≫ R.rm e ≫ R.spanProj H I = R.rm e ≫ R.spanProj H I := by
  rw [w.span_rm_assoc le e, R.span_span le_rfl]

@[reassoc] lemma span_leaf_span (R : Packet C) (H : ℝ) (e : Adds j I J) :
    R.spanProj H I ≫ R.leaf e ≫ R.spanProj H J = R.leaf e ≫ R.spanProj H J := by
  rw [Ops.leaf, Category.assoc, ← R.span_cut _ (sector_chamber ..).compl, R.span_ins_span_assoc]

variable (R) (b : Scale) (w : R.Window b.lo b.hi)

/-- Restrict to summands of span through the given horizon. -/
@[instance_reducible] def clip (w : R.Window b.lo b.hi) : Packet C where
  toOps := R.masked b.horizon
  void := by
    rw [Ops.masked_unit, ← R.unit_span, R.void, zero_comp]
  unit_ins e := by rw [Ops.masked_unit, Ops.masked_ins, R.span_ins_span]
  unit_rm e := by rw [Ops.masked_unit, Ops.masked_rm, w.span_rm_span b.hi_le]
  cut_ins e hs := by
    rw [Ops.masked_ins, Ops.masked_cut, Ops.masked_cut, Category.assoc,
      Category.assoc, R.span_ins_span, R.span_cut_span _ (hs.mono e.subset), R.cut_ins_assoc e hs]

  cut_rm e hs := by
    rw [Ops.masked_rm, Ops.masked_cut, Ops.masked_cut, Category.assoc,
      Category.assoc, w.span_rm_span b.hi_le, R.span_cut_span _ hs, R.cut_rm_assoc e hs]
  root_rm_zero e := by
    rw [Ops.masked_root, Ops.masked_rm, Category.assoc, w.span_rm_span b.hi_le,
      R.root_rm_zero_assoc, zero_comp]
  retract e := by
    rw [Ops.masked_leaf, Ops.masked_rm, Ops.masked_unit, Category.assoc,
      w.span_rm_span b.hi_le, R.retract_assoc, R.unit_span]
  ins_ins e e' f f' := by
    simp only [Ops.masked_ins, Category.assoc, R.span_ins_span, R.ins_ins_assoc e e' f f']
  rm_rm e e' f f' := by
    simp only [Ops.masked_rm, Category.assoc, w.span_rm_span b.hi_le, R.rm_rm_assoc e e' f f']
  leaf_rm e e' f f' := by
    simp only [Ops.masked_rm, Ops.masked_leaf, Category.assoc, w.span_rm_span b.hi_le,
      R.span_leaf_span, R.leaf_rm_assoc e e' f f']

lemma clip_cut (I : Face) (s : Set Times) :
    (R.clip b w).cut I s = R.cut I s ≫ R.spanProj b.horizon I := rfl

lemma clip_unit (I : Face) : (R.clip b w).unit I = R.spanProj b.horizon I :=
  R.masked_unit I

lemma clip_root (I : Face) (r : ℕ) :
    (R.clip b w).root I r = R.root I r ≫ R.spanProj b.horizon I := rfl

lemma clip_ins (e : Adds j I J) :
    (R.clip b w).ins e = R.ins e ≫ R.spanProj b.horizon J := rfl

lemma clip_rm (e : Adds j I J) :
    (R.clip b w).rm e = R.rm e ≫ R.spanProj b.horizon I := rfl

lemma clip_fits : (R.clip b w).FitsRange b where
  window e hr := by
    rw [clip_root, clip_cut, clip_rm, Category.assoc, Category.assoc,
      w.span_rm_span b.hi_le,
      R.span_cut_assoc _ (.Icc e.mem (e.subset hr) _ _), w.span_rm_span b.hi_le]
    simpa only [Category.assoc, w.span_rm_span b.hi_le] using congrArg (· ≫ R.spanProj b.horizon _) (w e hr)
  horizon I := by
    rw [clip_cut, clip_unit]
    exact R.span_span le_rfl _

@[instance_reducible] def clipMap : R.Map (R.clip b w) where
  f := R.spanProj b.horizon
  cut_f hs := (R.span_cut_span _ hs).symm
  ins_f e := (R.span_ins_span _ e).symm
  rm_f e := (w.span_rm_span b.hi_le e).symm


variable {R}

@[reassoc] lemma Map.span_f (m : R.Map R') (H : ℝ) (I : Face) :
    R.spanProj H I ≫ m.f I = m.f I ≫ R'.spanProj H I :=
  m.cut_f (sector_spanCut ..)

@[instance_reducible] def Map.clip (m : R.Map R') (w' : R'.Window b.lo b.hi) :
    (R.clip b w).Map (R'.clip b w') where
  f := m.f
  cut_f hs := by rw [clip_cut, clip_cut, Category.assoc, m.span_f, m.cut_f_assoc hs]
  ins_f e := by rw [clip_ins, clip_ins, Category.assoc, m.span_f, m.ins_f_assoc]
  rm_f e := by rw [clip_rm, clip_rm, Category.assoc, m.span_f, m.rm_f_assoc]

/-- Each face is complete with respect to the cuts at increasing spans. -/
structure SpanComplete (R : Packet C) (H : ℝ) : Prop where
  ext : ∀ {I} {T : C} (f g : T ⟶ R.X I),
    (∀ n : ℕ, f ≫ R.spanProj (H+n) I = g ≫ R.spanProj (H+n) I) → f = g
  lift : ∀ {I} {T : C} (f : ℕ → (T ⟶ R.X I)),
    (∀ n m : ℕ, n ≤ m → f m ≫ R.spanProj (H+n) I = f n) →
      ∃ g, ∀ n : ℕ, g ≫ R.spanProj (H+n) I = f n


/-- A cube diagram with objects the ambient objects, whose edges project
to packet insertions. This is kept flexible both to allow definitional
equality to independently specified diagrams, and to make the interface
uniform before or after clipping. -/
structure Driver (R : Packet C) where
  map : ∀ {I J : Face}, (I ⟶ J) → (R.X I ⟶ R.X J)
  map_id : ∀ I, map (𝟙 I) = 𝟙 _
  map_comp : ∀ {I J K} (f : I ⟶ J) (g : J ⟶ K), map (f ≫ g) = map f ≫ map g
  edge : ∀ {j I J} (e : Adds j I J), map e.hom ≫ R.unit J = R.ins e

@[instance_reducible] def Driver.diagram (d : R.Driver) : Face ⥤ C where
  obj := R.X
  map := d.map
  map_id := d.map_id
  map_comp := d.map_comp

@[reassoc] lemma Driver.map_edge (d : R.Driver) (e : Adds j I J) :
    d.diagram.map e.hom ≫ R.unit J = R.ins e := d.edge e

@[reassoc] lemma Driver.map_edge_full (d : R.Driver) (h : R.Full) (e : Adds j I J) :
    d.diagram.map e.hom = R.ins e := by
  rw [← d.map_edge e, h J]
  exact (Category.comp_id _).symm

@[instance_reducible] def Driver.clip (d : R.Driver) :
    (R.clip b w).Driver where
  map := d.map
  map_id := d.map_id
  map_comp := d.map_comp
  edge e := by
    rw [clip_unit, clip_ins, ← d.edge e, Category.assoc, R.unit_span]


@[instance_reducible] def driver (R : Packet C) : R.Driver where
  map := R.cube.map
  map_id := R.cube.map_id
  map_comp := R.cube.map_comp
  edge e := by rw [R.cube_map e, R.ins_unit]

example (d : R.Driver) : (d.clip b w).diagram = d.diagram := rfl

example : R.driver.diagram = R.cube := rfl

end Packet
end Relay
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
