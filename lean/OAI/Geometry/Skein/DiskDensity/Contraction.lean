import OAI.Geometry.Skein.DiskDensity.Layouts

/-!
Repeated contraction of input slots acts on a placement family and its underlying frame.
-/

/-! Compress all slots, preserving grid admissibility. -/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder

open _root_.CategoryTheory TransverseSlice

variable {ι : Type} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {P Q : Topology.Prism}
  {D : Type} {X : D → Manifold.Collars.OrientedManifold 2}
  {e : P → Cylinder.Boundary h Y} {p : P} {t : ℝ} {K U : Set ℝ}
  {s : Slots h ι} {a : Layout P X Y}

abbrev Slots.Labels (s : Slots h ι) := ∀ i, DecoratedTangle (s.sig i)

lemma act_rib {d : Cylinder.Boundary h Y} (z : DecoratedTangle d.signature) :
    pullFrame (cylinder Y) bandIncl z.flat.field.frame = z.tangle.w :=
  congrArg (fun w => w.tangle.w) z.flat_decoratedTangle

namespace PlacementFamily

variable (f : DiskDensity.PlacementFamily s P e)

lemma placement_here (p : P) (i x) :
    LocalDiffeoAt (Inner (s.chamber i)) (infiniteCylinder Y) (f.placement p i) x :=
  (bandIncl_here _).comp (place_here ((f.op p).placements i) x)

def rewire (p : P) (c : s.Labels) : DiskDensity.Frame Y :=
  ((f.op p).insert c).flat.field.frame

lemma rewire_label (p : P) : f.rewire p s.label = f.frame p := rfl

lemma read_rewire (p : P) (c : s.Labels) (i : ι) :
    pullFrame (Inner (s.chamber i)) (f.placement p i) (f.rewire p c) = (c i).tangle.w := by
  funext x
  refine ((place_here ((f.op p).placements i) x).smoothAt.pullFrame_comp (bandIncl_here _).smoothAt
    (f.rewire p c)).symm.trans ?_
  erw [rewire, act_rib]
  exact congrFun (congrArg Field.frame ((f.op p).pull_insert c i)) x

lemma read_frame (p : P) (i : ι) :
    pullFrame (Inner (s.chamber i)) (f.placement p i) (f.frame p) = (s.label i).tangle.w :=
      f.read_rewire ..

lemma off_rewire {z} (off : z ∉ f.slotRegion p) (c c' : s.Labels) :
    f.rewire p c z = f.rewire p c' z := by
  rcases le_or_gt z.2 (-1) with h|l
  · exact congrArg Fiber.frame ((((f.op p).insert c).flat.west z h).trans
      (((f.op p).insert c').flat.west z h).symm)
  rcases le_or_gt 1 z.2 with h|r
  · exact congrArg Fiber.frame ((((f.op p).insert c).flat.east z h).trans
      (((f.op p).insert c').flat.east z h).symm)
  let y : (cylinder Y).X := (z.1, ⟨z.2, l, r⟩)
  refine (bandIncl_here y).cancel.mp ?_
  rw [rewire, rewire, act_rib, act_rib]
  refine congrArg Fiber.frame ((f.op p).insert_eq_off c c' ?_)
  intro hy
  obtain ⟨i, x, h⟩ := mem_iUnion.mp hy
  exact off ⟨i, x, congrArg bandIncl h⟩

lemma eq_rewire (c c' : s.Labels) (z)
    (h : ∀ i x, f.placement p i x = z → (c i).field x = (c' i).field x) :
    f.rewire p c z = f.rewire p c' z := by
  by_cases hz : z ∈ f.slotRegion p
  · obtain ⟨i, x, rfl⟩ := hz
    rw [← (f.placement_here p i x).cancel, read_rewire, read_rewire]
    exact congrArg Fiber.frame (h i x rfl)
  exact f.off_rewire hz c c'

lemma frame_eq {w w' : DiskDensity.Frame Y}
    (h : ∀ i, pullFrame (Inner (s.chamber i)) (f.placement p i) w =
      pullFrame (Inner (s.chamber i)) (f.placement p i) w')
    (off : ∀ z ∉ f.slotRegion p, w z = w' z) :
    w = w' := by
  funext z
  by_cases hz : z ∈ f.slotRegion p
  · obtain ⟨i, x, rfl⟩ := hz
    exact (f.placement_here p i x).cancel.mp (congrFun (h i) x)
  exact off z hz

end PlacementFamily

variable {f g : DiskDensity.PlacementFamily s P e} {J : Set ℝ}

structure Closer (f g : DiskDensity.PlacementFamily s P e) : Prop where
  field (p : P) : g.slotRegion p ⊆ f.slotRegion p
  off {p : P} {z} : z ∉ f.slotRegion p → f.frame p z = g.frame p z

namespace Closer

lemma refl (f : DiskDensity.PlacementFamily s P e) : Closer f f :=
  ⟨fun _ => Subset.rfl, fun _ => rfl⟩

lemma trans {k : DiskDensity.PlacementFamily s P e} (h : Closer f g) (j : Closer g k) :
    Closer f k :=
  ⟨fun _ => (j.field _).trans (h.field _),
    fun off => (h.off off).trans (j.off (fun m => off (h.field _ m)))⟩

lemma contents (h : Closer f g) (p : P) :
    g.contents p ⊆ f.contents p := by
  rintro z (hw|hf)
  · by_cases hf : z ∈ f.slotRegion p
    · exact .inr hf
    · exact .inl (fun e => hw ((h.off hf).symm.trans e))
  exact .inr (h.field _ hf)

lemma avoidsSlots (h : Closer f g) (c : AvoidsSlots f p K) : AvoidsSlots g p K :=
  fun _ hz => c _ (h.field p hz)

lemma same (h : Closer f g) (c : AvoidsSlots f p K) :
    SameOn (f.frame p) (g.frame p) K :=
  fun _ ht _ => h.off (fun hz => c _ hz ht)

lemma straight (h : Closer f g) (c : AvoidsSlots f p K) (st : DiskDensity.Straight (f.frame p) K) :
    DiskDensity.Straight (g.frame p) K := st.congr (h.same c)

lemma uniformSeparation (h : Closer f g) (c : UniformSeparation a f) : UniformSeparation a g :=
  c.mono fun _ k p t gap => h.avoidsSlots (k p t gap)

lemma compatibleExcept (h : Closer f g) (c : CompatibleExcept a f J)
    (near : ∀ᶠ ε in widths, ∀ p t, a.Gap p t →
      SameOn (f.frame p) (g.frame p) (strip t ε)) :
    CompatibleExcept a g J where
  packs r hr p z ht hz := c.packs r hr p z ht (h.contents p hz)
  avoids p z hz := c.avoids p z (h.field p hz)
  transverse p t gap :=
    let ⟨_, hε, k⟩ := widths_exists near
    (c.transverse p t gap).congr (k p t gap t (strip_self hε))
  straight := by
    filter_upwards [c.straight, near] with _ st k p t gap hj
    exact (st p t gap hj).congr (k p t gap)

end Closer

lemma compact_prism (P : Topology.Prism) : IsCompact (univ : Set P) :=
  letI := isCompact_iff_compactSpace.mp P.cell.compact
  isCompact_univ

lemma CompatibleExcept.clearance (c : CompatibleExcept a f J) (i : ι) {C : Set (s.space i)}
    (hc : IsCompact C) :
    ∀ᶠ ε in widths, ∀ p t, a.Gap p t → ∀ x ∈ C, (f.placement p i x).2 ∉ strip t ε := by
  obtain ⟨δ, hδ, d⟩ := (((compact_prism P).prod hc).image
    (continuous_fst.prodMk (f.ct_placement i).snd)).exists_thickening_subset_open
      a.closed_gap.isOpen_compl (by
        rintro _ ⟨⟨p, x⟩, _, rfl⟩
        exact c.avoids _ _ (f.placement_in p i x))

  filter_upwards [widths_small hδ] with ε hε p t gap x hx hd
  refine d (a := (p, t)) (Metric.mem_thickening_iff.mpr
    ⟨(p, (f.placement p i x).2), ⟨(p, x), ⟨trivial, hx⟩, rfl⟩, ?_⟩) gap
  simpa [Prod.dist_eq, hδ, dist_comm t] using (Metric.mem_ball.mp hd).trans hε

lemma act_agree {M : Manifold.Collars.CollaredPiece 2} {b : P → Background h M}
    {c c' : ∀ p, DecoratedTangle (b p)}
    (hc : DecoratedTanglePlot c) (hc' : DecoratedTanglePlot c') :
    ∀ᶠ x in cocompact M.inside.X, ∀ p, (c p).field x = (c' p).field x :=
  plotFilter_uniform (((act_plotFilter.mp hc).and (act_plotFilter.mp hc')).mono fun _ h => h.1.agree
      h.2)

lemma CompatibleExcept.near_rewire [Finite ι] (h : CompatibleExcept a f J) (c : P → s.Labels)
    (hc : ∀ i, DecoratedTanglePlot (fun p => c p i)) :
    ∀ᶠ ε in widths, ∀ p t, a.Gap p t →
      SameOn (f.frame p) (f.rewire p (c p)) (strip t ε) := by
  have r : ∀ᶠ ε in widths, ∀ i p t, a.Gap p t → ∀ x,
      (f.placement p i x).2 ∈ strip t ε →
      (s.label i).field x = (c p i).field x := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨_, hk, hk'⟩ := mem_cocompact.mp (act_agree (.const (s.label i)) (hc i))

    filter_upwards [h.clearance i hk] with _ d p t gap x hx
    exact hk' (fun m => d p t gap x m hx) p
  filter_upwards [r] with _ d p t gap z hz y
  exact f.eq_rewire s.label _ _ (fun i x e => d i p t gap x (by rw [e]; exact hz))

structure SlotContraction {M : Manifold.Collars.CollaredPiece 2} (b : Background h M) where
  homotopy (t : Topology.Prism.interval) : Insertion (fun _ : Unit => b) b
  start : homotopy 0 = Insertion.unit _ ()
  pp : InsertionPlot homotopy
  tip : M.inside.X
  fix : ((homotopy 1).placements ()).f tip = tip
  bounded : ∃ K, IsCompact K ∧ range ((homotopy 1).placements ()).f ⊆ K
  shrinks (U : Set M.inside.X) : U ∈ 𝓝 tip →
    ∀ᶠ n : ℕ in atTop, ∀ x, (((homotopy 1).placements ()).f)^[n] x ∈ U

abbrev SlotContractions (s : Slots h ι) := ∀ i, SlotContraction (s.sig i)

lemma unit_splitter (ι : Type) : InputPartition (fun (i : ι) (_ : Unit) => i) :=
  ⟨by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl, fun i => ⟨⟨i, ()⟩, rfl⟩⟩

namespace SlotContractions

variable (C : SlotContractions s)

def mapLabels (t : Topology.Prism.interval) (c : s.Labels) : s.Labels :=
  fun i => ((C i).homotopy t).insert (fun _ => c i)

def embed (t : Topology.Prism.interval) (i : ι) : s.space i → s.space i :=
  (((C i).homotopy t).placements ()).f

lemma mapLabels_zero (c : s.Labels) : C.mapLabels 0 c = c := by
  funext i
  unfold mapLabels; rw [SlotContraction.start]; rfl

lemma mapLabels_pp (t : P ⟶ Topology.Prism.interval) (i : ι) (c : s.Labels) :
    DecoratedTanglePlot (fun p => C.mapLabels (t p) c i) :=
  ((C i).pp.reindex (Topology.Prism.piecewiseLinear t)).insert_plot (fun _ _ => c i)
    (fun _ => .const _)

end SlotContractions

variable [Finite ι]

namespace PlacementFamily

variable (f) (C : SlotContractions s)

def rescale (t : P ⟶ Topology.Prism.interval) : DiskDensity.PlacementFamily s P e where
  op p := (f.op p).subst s.sig (unit_splitter _) (fun i => (C i).homotopy (t p))
  plotwiseRegular := f.plotwiseRegular.subst _ _ _ (fun i => (C i).pp.reindex (Topology.Prism.piecewiseLinear t))

lemma rescale_e (t : P ⟶ Topology.Prism.interval) (p : P) (i : ι) :
    ((f.rescale C t).op p).placements i =
      (((C i).homotopy (t p)).placements ()).comp ((f.op p).placements i) :=
  (f.op p).placements_subst _ (unit_splitter _) _ i ()

lemma rescale_placement (t : P ⟶ Topology.Prism.interval) (p : P) (i : ι) (x) :
    (f.rescale C t).placement p i x = f.placement p i (C.embed (t p) i x) := by
  unfold placement; rw [rescale_e]; rfl

lemma rescale_zero : f.rescale C (Topology.Prism.const P 0) = f := by
  refine ext (fun p => Insertion.insertionSample_ext ?_ s.label ?_)
  · funext i
    rw [rescale_e]
    change ((((C i).homotopy 0).placements ()).comp _) = _
    rw [SlotContraction.start]; rfl
  · exact congrArg (f.op p).insert (C.mapLabels_zero _)

lemma closer_rescale (t : P ⟶ Topology.Prism.interval) :
    Closer f (f.rescale C t) where
  field p := by
    rintro _ ⟨i, x, rfl⟩
    rw [rescale_placement]
    exact f.placement_in ..
  off {p _} hn := f.off_rewire hn s.label (C.mapLabels (t p) s.label)

def contract := f.rescale C (Topology.Prism.const P 1)

def iterate (n : ℕ) : DiskDensity.PlacementFamily s P e :=
  (fun x : DiskDensity.PlacementFamily s P e => x.contract C)^[n] f

lemma iterate_succ (n : ℕ) :
    f.iterate C (n+1) = (f.iterate C n).contract C :=
  iterate_succ_apply' (fun x : DiskDensity.PlacementFamily s P e => x.contract C) n f

lemma iterate_add (m n : ℕ) :
    f.iterate C (m+n) = (f.iterate C m).iterate C n := by
  rw [Nat.add_comm]
  exact iterate_add_apply (fun x : DiskDensity.PlacementFamily s P e => x.contract C) n m f

lemma pull_contract (r : Q ⟶ P) :
    (f.contract C).pull r = (f.pull r).contract C :=
  rfl

lemma pull_iterate (n : ℕ) (r : Q ⟶ P) :
    (f.iterate C n).pull r = (f.pull r).iterate C n := by
  induction n with
  | zero => rfl
  | succ n hi => rw [iterate_succ,pull_contract,hi,iterate_succ]

lemma closer_contract : Closer f (f.contract C) := f.closer_rescale ..

lemma closer (n : ℕ) : Closer f (f.iterate C n) := by
  induction n with
  | zero => exact .refl _
  | succ n hi =>
    rw [iterate_succ]
    exact hi.trans (closer_contract ..)

lemma closer_iterate {m n : ℕ} (le : m ≤ n) :
    Closer (f.iterate C m) (f.iterate C n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [iterate_add]
  exact closer ..

lemma contract_placement (p : P) (i : ι) (x) :
    (f.contract C).placement p i x = f.placement p i (C.embed 1 i x) :=
  f.rescale_placement C (Topology.Prism.const P 1) p i x

lemma iterate_placement (n : ℕ) (p : P) (i : ι) (x) :
    (f.iterate C n).placement p i x = f.placement p i ((C.embed 1 i)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n hi => rw [iterate_succ,contract_placement,hi,iterate_succ_apply]

def tip (p : P) (i : ι) := f.placement p i (C i).tip

omit [Finite ι] in
lemma tip_slotRegion (p : P) (i : ι) : f.tip C p i ∈ f.slotRegion p :=
  f.placement_in ..

lemma iterate_shrinks {R : Y.X × ℝ → Prop}
    (h : ∀ i, ∀ᶠ z in 𝓝 (f.tip C p i), R z) :
    ∀ᶠ v in atTop ×ˢ 𝓝 p, ∀ z ∈ (f.iterate C v.1).slotRegion v.2, R z := by
  suffices r : ∀ᶠ v in atTop ×ˢ 𝓝 p, ∀ i x, R ((f.iterate C v.1).placement v.2 i x) by
    refine r.mono fun _ s => ?_
    rintro _ ⟨i, x, rfl⟩
    exact s i x
  refine eventually_all.mpr fun i => ?_
  obtain ⟨A, hA, B, hB, k⟩ := mem_nhds_prod_iff.mp
    (((f.ct_placement i).tendsto (p, (C i).tip)).eventually (h i))
  filter_upwards [prod_mem_prod ((C i).shrinks B hB) hA] with v hv x
  rw [iterate_placement]
  exact @k (v.2, (C.embed 1 i)^[v.1] x) ⟨hv.2, hv.1 x⟩

lemma bound_slotRegion :
    ∃ A : Set (Y.X × ℝ), IsCompact A ∧ A ⊆ Prod.snd ⁻¹' Band ∧
      ∀ p, (f.contract C).slotRegion p ⊆ A := by
  choose K hK hK' using fun i => (C i).bounded
  refine ⟨_, isCompact_iUnion
    (fun i => ((compact_prism P).prod (hK i)).image (f.ct_placement i)), ?_, ?_⟩
  · refine iUnion_subset fun i => ?_
    rintro _ ⟨z, _, rfl⟩
    exact f.placement_height ..
  · rintro p _ ⟨i, x, rfl⟩
    rw [contract_placement]
    exact mem_iUnion.mpr ⟨i, (p, C.embed 1 i x), ⟨trivial, hK' i ⟨x, rfl⟩⟩, rfl⟩

lemma bound_critical :
    ∃ A : Set (Y.X × ℝ), IsCompact A ∧ A ⊆ Prod.snd ⁻¹' Band ∧
      ∀ n p x, x ∉ A → TransverseSlice.Regular Y.toOpenManifold ((f.iterate C n).frame p) x := by
  obtain ⟨_, ha, ia, a⟩ := f.small_critical
  obtain ⟨_, hb, ib, b⟩ := (f.contract C).small_critical
  obtain ⟨_, hc, ic, c⟩ := f.bound_slotRegion C
  refine ⟨_, (ha.union hb).union hc, union_subset (union_subset ia ib) ic, fun n p x hx => ?_⟩
  rcases n with _|n
  · exact a p x (fun m => hx (.inl (.inl m)))

  · refine (b p x (fun m => hx (.inl (.inr m)))).congr ?_
    exact (f.closer_iterate C (show 1 ≤ n+1 by omega)).off
      (fun m => hx (.inr (c _ m)))

end PlacementFamily

variable (C : SlotContractions s)

lemma CompatibleExcept.roll (h : CompatibleExcept a f J) (t : P ⟶ Topology.Prism.interval) :
    CompatibleExcept a (f.rescale C t) J :=
  (f.closer_rescale C t).compatibleExcept h
    (h.near_rewire _ (fun i => C.mapLabels_pp t i s.label))

lemma CompatibleExcept.turn (h : CompatibleExcept a f J) : CompatibleExcept a (f.contract C) J :=
  h.roll C (Topology.Prism.const P 1)

lemma CompatibleExcept.iterate (h : CompatibleExcept a f J) (n : ℕ) :
    CompatibleExcept a (f.iterate C n) J := by
  induction n with
  | zero => exact h
  | succ _ hi => rw [PlacementFamily.iterate_succ]; exact hi.turn C

lemma CompatibleExcept.uniformSeparation_turn (h : CompatibleExcept a f J) :
    UniformSeparation a (f.contract C) := by
  suffices r : ∀ᶠ ε in widths, ∀ i p t, a.Gap p t →
      ∀ x, ((f.contract C).placement p i x).2 ∉ strip t ε by
    refine r.mono ?_
    rintro _ k p t gap _ ⟨i, x, rfl⟩
    exact k i p t gap x
  refine eventually_all.mpr fun i => ?_
  obtain ⟨_, hk, j⟩ := (C i).bounded
  filter_upwards [h.clearance i hk] with ε d p t gap x
  rw [PlacementFamily.contract_placement]
  exact d _ _ gap _ (j ⟨x, rfl⟩)

def SliceFiniteIterates (f : DiskDensity.PlacementFamily s P e) :=
  ∀ n p, SliceFinite ((f.iterate C n).frame p)

def Admits (a : Layout P X Y) (f : DiskDensity.PlacementFamily s P e) :=
  CompatibleAwayFromSeams a f ∧ UniformSeparation a f

def Eventual (a : Layout P X Y) (f : DiskDensity.PlacementFamily s P e) :=
  ∀ᶠ n in atTop, Admits a (f.iterate C n)

omit [Finite ι] in
lemma Admits.pull (h : Admits a f) (r : Q ⟶ P) :
    Admits (a.pull r) (f.pull r) := ⟨h.1.pull r, h.2.pull r⟩

lemma Admits.iterate (h : Admits a f) (n : ℕ) :
    Admits a (f.iterate C n) :=
  ⟨h.1.iterate C n, (f.closer C n).uniformSeparation h.2⟩

lemma Admits.eventual (h : Admits a f) : Eventual C a f :=
  .of_forall (h.iterate C)

variable {C}

lemma SliceFiniteIterates.iterate (h : SliceFiniteIterates C f) (n : ℕ) :
    SliceFiniteIterates C (f.iterate C n) := by
  intro m; rw [← PlacementFamily.iterate_add]; exact h _

lemma SliceFiniteIterates.pull (h : SliceFiniteIterates C f) (r : Q ⟶ P) :
    SliceFiniteIterates C (f.pull r) := by
  intro n; rw [← PlacementFamily.pull_iterate]; exact fun p => h n (r p)

lemma Eventual.pull (h : Eventual C a f) (r : Q ⟶ P) :
    Eventual C (a.pull r) (f.pull r) := by
  filter_upwards [h] with n hn
  rw [← PlacementFamily.pull_iterate]
  exact hn.pull _

lemma Eventual.iterate (n : ℕ) : Eventual C a (f.iterate C n) ↔ Eventual C a f := by
  unfold Eventual
  nth_rw 2 [← map_add_atTop_eq_nat n]
  rw [eventually_map]
  simp only [← PlacementFamily.iterate_add, Nat.add_comm n]

end

end OAI.Geometry.Skein.DiskDensity
