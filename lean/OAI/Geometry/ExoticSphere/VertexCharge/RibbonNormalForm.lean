import OAI.Geometry.ExoticSphere.VertexCharge.PeripheralCollars

/-!
A central ribbon and stacks on the peripheral collars assemble a normal form for vertex objects.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open Decomposition Skein.FramedFamily Skein.FramedCurve Skein.TorusSlopes
open Manifold.Gluing Manifold.Cutting Manifold.Surface Manifold.TorusGluing
open Set Function Filter _root_.Topology

abbrev SlotRibbon := Ribbon thickenedTorus.toOpenManifold

namespace VertexModel

variable {Y : Manifold.Collars.OrientedManifold 3} {b : Bool} (T : VertexModel Y b) {flag : Bool}

def AvoidsCollar (i : Free b) (x : Ribbon Y.toOpenManifold) : Prop :=
  Disjoint x.s (range (T.collarPlacement i).f)

def Central (x : Ribbon Y.toOpenManifold) : Prop := ∀ i, T.AvoidsCollar i x

variable {T} {i : Free b} {x y : Ribbon Y.toOpenManifold} {s : SlotRibbon}

lemma AvoidsCollar.disjoint (h : T.AvoidsCollar i x) :
    Disjoint x.s (s.place (T.collarPlacement i)).s :=
  Disjoint.mono_right (image_subset_range _ _) h

lemma avoidsCollar_empty : T.AvoidsCollar i (Ribbon.empty _) :=
  Set.disjoint_left.mpr (fun _ h => h.elim)

lemma avoidsCollar_union {d} :
    T.AvoidsCollar i (x.union y d) ↔ T.AvoidsCollar i x ∧ T.AvoidsCollar i y :=
  disjoint_union_left

lemma avoidsCollar_of_ne {j} (e : i ≠ j) :
    T.AvoidsCollar i (s.place (T.collarPlacement j)) :=
  (T.collarPlacement_disjoint e.symm).mono_left (image_subset_range _ _)

lemma central_union {d} : T.Central (x.union y d) ↔ T.Central x ∧ T.Central y := by
  simp only [Central, avoidsCollar_union, forall_and]

lemma central_empty : T.Central (Ribbon.empty _) := fun _ => avoidsCollar_empty

lemma central_tube {h} (x : Ribbon diskBundle.toOpenManifold) :
    T.Central (x.place (T.tube h)) :=
  fun i => (T.collarPlacement_tube i h).symm.mono_left (image_subset_range _ _)

lemma central_base {x : Ribbon pantsBundle.toOpenManifold} :
    T.Central (x.place T.base) ↔
      ∀ (i : Free b) (q) (_ : q ∈ x.s), 1 ≤ Pages.PlanarCurves.depth i.val q.2.val := by
  constructor
  · intro h i q hq
    exact not_lt.mp fun d => Set.disjoint_left.mp (h i)
      ⟨q, hq, rfl⟩ ((T.mem_collarPlacement i q).mpr d)
  intro h i
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨q, hq, rfl⟩ g
  exact ((T.mem_collarPlacement i q).mp g).not_ge (h i q hq)

variable (T) (f : Free b → SlotRibbon)

lemma peripheralRibbon_sep : Ribbon.PairwiseDisjoint (fun i => (f i).place (T.collarPlacement i)) :=
  fun _ _ e => (avoidsCollar_of_ne (Ne.symm e)).disjoint

def peripheralRibbon : Ribbon Y.toOpenManifold := Ribbon.many _ (T.peripheralRibbon_sep f)

lemma mem_peripheralRibbon {p} :
    p ∈ (T.peripheralRibbon f).s ↔ ∃ i, p ∈ ((f i).place (T.collarPlacement i)).s :=
  mem_iUnion

lemma peripheralRibbon_graph :
    (T.peripheralRibbon f).penGraph = ⋃ i, ((f i).place (T.collarPlacement i)).penGraph :=
      Ribbon.graph_many

lemma peripheralRibbon_empty :
    T.peripheralRibbon (fun _ => Ribbon.empty _) = Ribbon.empty _ :=
  Ribbon.graph_inj (by
    rw [peripheralRibbon_graph, Ribbon.graph_empty, iUnion_eq_empty]
    exact fun i => (congrArg Ribbon.penGraph (Ribbon.place_empty (T.collarPlacement i))).trans Ribbon.graph_empty)

lemma in_peripheralRibbon {p} :
    (T.collarPlacement i).f p ∈ (T.peripheralRibbon f).s ↔ p ∈ (f i).s := by
  rw [mem_peripheralRibbon]
  refine ⟨?_, fun h => ⟨i, p, h, rfl⟩⟩
  rintro ⟨j, h⟩
  by_cases e : i = j
  · subst j
    exact ((T.collarPlacement i).inj.mem_set_image).mp h
  exact (Set.disjoint_left.mp (avoidsCollar_of_ne e) h ⟨_, rfl⟩).elim

lemma peripheralRibbon_avoidsCollar (h : f i = Ribbon.empty _) :
    T.AvoidsCollar i (T.peripheralRibbon f) :=
  Set.disjoint_right.mpr (by
    rintro _ ⟨p, rfl⟩ g
    rw [T.in_peripheralRibbon f, h] at g; exact g)

variable {T}

lemma Central.peripheralRibbon (h : T.Central x) : Disjoint x.s (T.peripheralRibbon f).s :=
  Set.disjoint_left.mpr fun _ a b =>
    let ⟨i, c⟩ := (T.mem_peripheralRibbon f).mp b
    Set.disjoint_left.mp (h i).disjoint a c

variable (T)

def assemble (x : Ribbon Y.toOpenManifold) (h : T.Central x) : Ribbon Y.toOpenManifold :=
  x.union (T.peripheralRibbon f) (h.peripheralRibbon f)

lemma assemble_graph {h} :
    (T.assemble f x h).penGraph = x.penGraph ∪ (T.peripheralRibbon f).penGraph := Ribbon.graph_union

lemma assemble_empty {h} :
    T.assemble (fun _ => Ribbon.empty _) x h = x :=
  Ribbon.graph_inj (by rw [assemble_graph, peripheralRibbon_empty, Ribbon.graph_empty, union_empty])

lemma assemble_avoidsCollar (hf : f i = Ribbon.empty _) {h} : T.AvoidsCollar i (T.assemble f x h) :=
  avoidsCollar_union.mpr ⟨h i, T.peripheralRibbon_avoidsCollar f hf⟩

lemma in_assemble {h} {p} :
    (T.collarPlacement i).f p ∈ (T.assemble f x h).s ↔ p ∈ (f i).s := by
  rw [assemble, Ribbon.union_s, mem_union, T.in_peripheralRibbon]
  exact or_iff_right (Set.disjoint_right.mp (h i) ⟨_, rfl⟩)

variable {T f}

lemma assemble_append {g : Free b → SlotRibbon} {h : T.Central x}
    (same : ∀ j, j ≠ i → g j = f j)
    {d} (e : g i = (f i).union s d) :
    ∃ d', T.assemble g x h = (T.assemble f x h).union (s.place (T.collarPlacement i)) d' := by
  refine ⟨Set.disjoint_right.mpr ?_, Ribbon.graph_inj ?_⟩
  · rintro _ ⟨p, a, rfl⟩ b
    exact Set.disjoint_right.mp d a ((T.in_assemble f).mp b)
  rw [Ribbon.graph_union, assemble_graph, assemble_graph, peripheralRibbon_graph,
      peripheralRibbon_graph, union_assoc]
  congr 1
  have m :
      ((g i).place (T.collarPlacement i)).penGraph = ((f i).place (T.collarPlacement i)).penGraph ∪
      (s.place (T.collarPlacement i)).penGraph := by rw [e, Ribbon.place_union, Ribbon.graph_union]
  refine subset_antisymm (iUnion_subset fun j => ?_) (union_subset
    (iUnion_subset fun j => subset_trans ?_ (subset_iUnion _ j))
    (subset_trans ?_ (subset_iUnion _ i)))
  · by_cases hj : j = i
    · subst j; rw [m]; exact union_subset_union (fun _ h => mem_iUnion_of_mem i h) subset_rfl
    rw [same j hj]
    exact fun _ h => Or.inl (mem_iUnion_of_mem j h)
  · by_cases hj : j = i
    · subst j; rw [m]; exact subset_union_left
    rw [same j hj]
  · rw [m]; exact subset_union_right

lemma assemble_add {g : Free b → SlotRibbon} {h : T.Central x}
    (same : ∀ j, j ≠ i → g j = f j)
    (empty : f i = Ribbon.empty _) :
    ∃ d, T.assemble g x h = (T.assemble f x h).union ((g i).place (T.collarPlacement i)) d := by
  have d : Disjoint (f i).s (g i).s := by rw [empty]; exact Set.disjoint_left.mpr fun _ h => h.elim
  have e : g i = (f i).union (g i) d :=
    Ribbon.graph_inj (by rw [Ribbon.graph_union, empty, Ribbon.graph_empty, empty_union])
  exact assemble_append same e

variable (T)

def tail (flag : Bool) (h : flag = true → b = true) : Ribbon Y.toOpenManifold :=
  if f : flag = true then Skein.SolidTorus.axis.place (T.tube (h f)) else Ribbon.empty _

lemma tail_true {h} : T.tail true h = Skein.SolidTorus.axis.place (T.tube (h rfl)) := rfl

lemma tail_false {h} : T.tail false h = Ribbon.empty _ := rfl

lemma tail_central {h} : T.Central (T.tail flag h) := by
  cases flag
  · exact central_empty
  · exact central_tube _

lemma tail_bypass {h} : Disjoint (T.tail flag h).s (range T.base.f) := by
  cases flag
  · exact Set.disjoint_left.mpr fun _ g => g.elim
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨⟨z, p⟩, g, rfl⟩
  have : p = diskCenter := by
    rw [Skein.SolidTorus.axis, Skein.SolidTorus.axisAt_s] at g
    exact g
  subst p
  exact T.bypass _ _

lemma tail_base {h} (x : Ribbon pantsBundle.toOpenManifold) :
    Disjoint (T.tail flag h).s (x.place T.base).s :=
  T.tail_bypass.mono_right (image_subset_range _ _)

abbrev PointConfiguration := DirectedPoints (Pages.PlanarCurves.page 2)

/-- Optional tail and central regulars. -/
def CentralRibbons (flag : Bool) (x : Ribbon Y.toOpenManifold) : Prop :=
  T.Central x ∧
  ∃ h, ∃ R : PointConfiguration, x = (T.tail flag h).union (R.ribbon.place T.base) (T.tail_base _)

def NormalForm (flag : Bool) (y : Ribbon Y.toOpenManifold) : Prop :=
  ∃ x, ∃ e : T.CentralRibbons flag x, ∃ a : Free b → OrderedSlopes,
    y = T.assemble (fun i => (a i).link) x e.1

lemma centralRibbons_tail {h} : T.CentralRibbons flag (T.tail flag h) :=
  ⟨T.tail_central, h, DirectedPoints.empty, Ribbon.graph_inj (by
    rw [Ribbon.graph_union, DirectedPoints.ribbon_empty, Ribbon.place_empty, Ribbon.graph_empty, union_empty])⟩

lemma centralRibbons_empty : T.CentralRibbons false (Ribbon.empty _) :=
  T.centralRibbons_tail (h := by simp)

lemma centralRibbons_wreath {h : b = true} {a : OrderedSlopes} (ha : hasCableSlope a) :
    T.CentralRibbons flag ((Skein.SolidTorus.coreWithLayers flag a).place (T.tube h)) := by
  obtain ⟨R, e, -⟩ := T.hasCableSlope_directedPoints h ha
  refine ⟨central_tube _, fun _ => h, R, Ribbon.graph_inj ?_⟩
  cases flag
  · rw [Skein.SolidTorus.coreWithLayers_false, Ribbon.graph_union, e, tail_false,
        Ribbon.graph_empty, empty_union]
  · rw [Skein.SolidTorus.coreWithLayers_true, Ribbon.place_union, Ribbon.graph_union,
        Ribbon.graph_union, tail_true, e]

variable {T}

lemma CentralRibbons.assemble (e : T.CentralRibbons flag x) (a : Free b → OrderedSlopes) :
    T.NormalForm flag (T.assemble (fun i => (a i).link) x e.1) :=
  ⟨_, e, a, rfl⟩

lemma CentralRibbons.normalForm (e : T.CentralRibbons flag x) : T.NormalForm flag x :=
  ⟨_, e, fun _ => OrderedSlopes.nil, by beta_reduce; rw [OrderedSlopes.link_nil, T.assemble_empty]⟩

lemma normalForm_empty (T : VertexModel Y b) : T.NormalForm false (Ribbon.empty _) :=
  T.centralRibbons_empty.normalForm

abbrev Earlier (T : VertexModel Y b) (i : Free b) (x : Ribbon Y.toOpenManifold) (s : SlotRibbon) :=
  ∀ p, (T.collarPlacement i).f p ∈ x.s → ∀ q ∈ s.s, p.2 < q.2

abbrev Later (T : VertexModel Y b) (i : Free b) (x : Ribbon Y.toOpenManifold) (s : SlotRibbon) :=
  ∀ p, (T.collarPlacement i).f p ∈ x.s → ∀ q ∈ s.s, q.2 < p.2

lemma NormalForm.join (w : T.NormalForm flag y) (a : OrderedSlopes)
    (h : T.Earlier i y a.link ∨ T.Later i y a.link) :
    ∃ d, T.NormalForm flag (y.union (a.link.place (T.collarPlacement i)) d) := by
  obtain ⟨x, e, f, rfl⟩ := w
  have spot (t : OrderedSlopes) (p : FramedSlope) (hp : p ∈ t.framedSlopes) :=
    t.mem_link.mpr ⟨p, hp, p.point_mem 1⟩
  obtain ⟨g, d, m⟩ : ∃ g : OrderedSlopes, ∃ d, g.link = (f i).link.union a.link d := by
    rcases h with h | h
    · have p : (f i).Before a := fun p hp q hq =>
        h _ ((T.in_assemble _).mpr (spot _ p hp)) _ (spot _ q hq)
      exact ⟨_, _, OrderedSlopes.link_join p⟩
    · have p : a.Before (f i) := fun q hq p hp =>
        h _ ((T.in_assemble _).mpr (spot _ p hp)) _ (spot _ q hq)
      exact ⟨_, _, (OrderedSlopes.link_join p).trans (Ribbon.union_swap _)⟩
  let f' := update f i g
  obtain ⟨d', k⟩ := assemble_append (f := fun j => (f j).link) (h := e.1)
    (g := fun j => (f' j).link)
    (fun j h => congrArg _ (update_of_ne h _ _))
    ((congrArg OrderedSlopes.link (update_self ..)).trans m)
  exact ⟨d', k ▸ e.assemble f'⟩

end VertexModel

end VertexCharge

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open Decomposition Skein.FramedFamily Skein.FramedCurve Skein.TorusSlopes
open Manifold.Gluing Manifold.Cutting Manifold.Surface Manifold.TorusGluing
open Set Function Filter _root_.Topology

private lemma isPreconnected_of_union_inter {X : Type} [TopologicalSpace X] {A B : Set X}
    (a : IsOpen A) (b : IsOpen B) (u : IsPreconnected (A ∪ B))
    (i : IsPreconnected (A ∩ B)) : IsPreconnected A := by
  intro S T s t c e f
  by_contra n
  have both : ∀ {S T}, IsOpen S → IsOpen T → A ⊆ S ∪ T →
      (A ∩ S).Nonempty → (A ∩ T).Nonempty →
      ¬ (A ∩ (S ∩ T)).Nonempty → ((A ∩ B) ∩ T).Nonempty := by
    rintro S T s t c ⟨x, hx, xs⟩ ⟨y, hy, yt⟩ n
    obtain ⟨z, -, g, hz, zt⟩ := u ((A ∩ S) ∪ B) (A ∩ T)
      ((a.inter s).union b) (a.inter t)
      (by
        rintro w (hw|hw)
        · rcases c hw with h|h
          · exact Or.inl (Or.inl ⟨hw, h⟩)
          · exact Or.inr ⟨hw, h⟩
        · exact Or.inl (Or.inr hw))
      ⟨x, Or.inl hx, Or.inl ⟨hx, xs⟩⟩ ⟨y, Or.inl hy, hy, yt⟩
    exact ⟨z, ⟨hz, g.resolve_left fun h => n ⟨z, hz, h.2, zt⟩⟩, zt⟩
  obtain ⟨z, hz, st⟩ := i S T s t (inter_subset_left.trans c)
    (both t s (by rwa [union_comm]) f e (by rwa [inter_comm T])) (both s t c e f n)
  exact n ⟨z, hz.1, st⟩

section

open Pages.PlanarCurves

variable {n : ℕ}

lemma page_preconn (n : ℕ) : IsPreconnected (univ : Set (page n).X) := by
  have i : IsInducing (Subtype.val : (page n).X → ℂ) := ⟨rfl⟩
  rw [← i.isPreconnected_image, image_univ, Subtype.range_coe]
  exact ((finite_punctures n).countable.isConnected_compl_of_one_lt_rank
    (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num)).isPreconnected

def peripheralRegion (l : Set (Option (Fin n))) (d : ℝ) : Set (page n).X :=
  {x | ∀ i ∈ l, d < depth i x.val}

lemma open_peripheralRegion (l : Set (Option (Fin n))) (d : ℝ) : IsOpen (peripheralRegion l d) := by
  simp only [peripheralRegion, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const ((depth_continuous i).comp continuous_subtype_val)

lemma peripheralRegion_preconn (hn : n ≤ 3) (l : Set (Option (Fin n))) {d : ℝ}
    (hd : d ∈ Ioo 0 8) : IsPreconnected (peripheralRegion l d) := by
  induction l, l.toFinite using Set.Finite.induction_on with
  | empty => simpa [peripheralRegion] using page_preconn n
  | @insert i l hi _ ih =>
    let A := peripheralRegion (insert i l) d
    let B : Set (page n).X := {x | depth i x.val < 8}
    have o : IsOpen B :=
      isOpen_lt ((depth_continuous i).comp continuous_subtype_val) continuous_const
    have sub : B ⊆ peripheralRegion l d := by
      intro x hx j hj
      by_contra! h
      change depth i x.val < 8 at hx
      exact hi ((depth_unique hn (h.trans hd.2.le) hx.le) ▸ hj)
    have a {x} : x ∈ A ↔ d < depth i x.val ∧ x ∈ peripheralRegion l d := by simp [A, peripheralRegion]
    have e : A ∪ B = peripheralRegion l d := by
      refine subset_antisymm (union_subset (fun _ h => (a.mp h).2) sub) ?_
      intro x h
      rcases lt_or_ge d (depth i x.val) with h'|h'
      · exact Or.inl (a.mpr ⟨h', h⟩)
      · exact Or.inr (h'.trans_lt hd.2)
    have k (p : Circle × ℝ) (hp : p ∈ univ ×ˢ Ioo d 8) : p.2 ∈ Ioc 0 8 :=
      ⟨hd.1.trans hp.2.1, hp.2.2.le⟩
    have s : A ∩ B = cuff i '' (univ ×ˢ Ioo d 8) := by
      apply subset_antisymm
      · rintro x ⟨hx, g⟩
        obtain ⟨θ, eq⟩ := exists_collar_coordinate hn i x (le_of_lt g)
        exact ⟨(θ, depth i x.val), ⟨trivial, (a.mp hx).1, g⟩, eq⟩
      · rintro _ ⟨p, hp, rfl⟩
        have t := (depth_cuff hn i (k p hp)).symm ▸ hp.2
        exact ⟨a.mpr ⟨t.1, sub t.2⟩, t.2⟩
    apply isPreconnected_of_union_inter (A := A) (open_peripheralRegion ..) o (by rwa [e])
    rw [s]
    exact (isPreconnected_univ.prod isPreconnected_Ioo).image _
      (fun p hp => ((positiveAt_cuff hn i (k p hp)).regular.contMDiffAt.continuousAt.continuousWithinAt))

end

namespace VertexModel
variable {Y : Manifold.Collars.OrientedManifold 3} {b : Bool} (T : VertexModel Y b) {flag : Bool}

private abbrev freeBoundary (b : Bool) (d : ℝ) :=
  peripheralRegion (range (Subtype.val : Free b → Label)) d

def assembleStacks (flag : Bool) (h : flag = true → b = true) (a : Free b → OrderedSlopes) :=
  T.assemble (fun i => (a i).link) (T.tail flag h) T.tail_central

lemma assembleStacks_false {h} (a : Free b → OrderedSlopes) :
    T.assembleStacks false h a = T.peripheralRibbon (fun i => (a i).link) :=
  Ribbon.graph_inj
    (by rw [assembleStacks, assemble_graph, tail_false, Ribbon.graph_empty, empty_union])

private local instance : NoMinOrder Band :=
  inferInstanceAs (NoMinOrder (Ioo (-1 : ℝ) 1))

variable {T} {y : Ribbon Y.toOpenManifold}

lemma NormalForm.stow (w : T.NormalForm flag y) :
    ∃ h a, Ribbon.Isotopic y (T.assembleStacks flag h a) := by
  let i : Free b := ⟨some 0, by simp⟩
  obtain ⟨z, ⟨hc, u, R, e⟩, a, rfl⟩ := w
  obtain ⟨l, hl⟩ : ∃ l : Band, ∀ j, (a j).Fits (Ici l) := by
    let S := ⋃ j, FramedSlope.height '' {p | p ∈ (a j).framedSlopes}
    have k : S.Finite := finite_iUnion fun j =>
      ((a j).framedSlopes.finite_toSet).image _
    obtain ⟨l, hl⟩ := k.bddBelow
    exact ⟨l, fun j p h => hl (mem_iUnion.mpr ⟨j, p, h, rfl⟩)⟩
  have v : OrderedSlopes.Valid (List.replicate R.card firstSlope) := by
    intro p h
    rw [(List.mem_replicate.mp h).2]
    rfl
  obtain ⟨s, sp, f⟩ := v.fill (I := Iio l) isOpen_Iio nonempty_Iio
  have sv : vertical s := by
    intro p hp
    have hp' : p.slope ∈ s.slopes := List.mem_map.mpr ⟨_, hp, rfl⟩
    rw [sp] at hp'
    exact Or.inl (List.mem_replicate.mp hp').2
  have before : s.Before (a i) :=
    fun _ pg _ qg => lt_of_lt_of_le (f _ pg) (hl i _ qg)
  obtain ⟨S, se, n⟩ := T.collarPlacement_directedPoints i sv
  have n' : R.card = S.card := by
    have := congrArg List.length sp
    simpa [OrderedSlopes.slopes, n] using this.symm
  let d := (collarDepth l).val
  let U := freeBoundary b d
  have hd : d < 1 := (collarDepth l).property.2
  have cu := peripheralRegion_preconn (n := 2) (by decide) (range (Subtype.val : Free b → Label))
    (d := d) ⟨(collarDepth l).property.1, hd.trans (by norm_num)⟩
  have rp : R.points ⊆ U := by
    rw [e, central_union, central_base] at hc
    rintro p g _ ⟨j, rfl⟩
    exact hd.trans_le (hc.2 j (1, p) (by rw [DirectedPoints.ribbon_s]; exact g))
  have sq : S.points ⊆ U := by
    rintro p g _ ⟨j, rfl⟩
    have a : T.base.f (1, p) ∈ (S.ribbon.place T.base).s :=
      ⟨_, by rw [DirectedPoints.ribbon_s]; exact g, rfl⟩
    rw [← se] at a
    obtain ⟨q, hq, e⟩ := a
    have k : Pages.PlanarCurves.depth i.val p.val = (collarDepth q.2).val :=
      T.collarPlacement_depth i e.symm
    by_contra! nd
    have eq : j = i := Subtype.ext (Pages.PlanarCurves.depth_unique (by decide)
      (nd.trans (hd.le.trans (by norm_num)))
      (k.le.trans ((collarDepth q.2).property.2.le.trans (by norm_num))))
    rw [eq, k] at nd
    exact (collarDepth_strict (show q.2 < l from (OrderedSlopes.fits_iff.mp f) hq)).not_ge nd
  let P := T.assembleStacks flag u a
  have m : Ribbon.IsotopicIn (fun r => Disjoint P.s r.s)
      (R.ribbon.place T.base) (S.ribbon.place T.base) := by
    refine (DirectedPoints.moveIn (open_peripheralRegion ..) cu n' rp sq).image
      (fun _ _ p _ => (placeHere T.base p).immersionAt) (fun _ _ => T.base.inj.injOn) ?_
    intro x g
    refine disjoint_union_left.mpr ⟨T.tail_base x, Set.disjoint_left.mpr ?_⟩
    rintro _ b' ⟨q, hq, rfl⟩
    obtain ⟨j, p, hp, e⟩ := (T.mem_peripheralRibbon _).mp b'
    have k := g hq j.val ⟨_, rfl⟩
    rw [T.collarPlacement_depth j e.symm] at k
    exact k.not_ge (collarDepth_strict.antitone
      (show l ≤ p.2 from OrderedSlopes.fits_iff.mp (hl j) hp))
  have step : Ribbon.Isotopic (T.assemble (fun j => (a j).link) z hc)
      (P.union (S.ribbon.place T.base) m.stop) := by
    have k : T.assemble (fun j => (a j).link) z hc = P.union (R.ribbon.place T.base) m.start := by
      apply Ribbon.graph_inj
      rw [assemble_graph, Ribbon.graph_union, e, Ribbon.graph_union]
      dsimp only [P, assembleStacks]
      rw [assemble_graph, union_right_comm]
    rw [k]
    exact (m.fan P (fun _ h => h) (H := fun _ => True) (fun _ _ => trivial)).isotopic
  let a' := update a i (s.join (a i) before)
  obtain ⟨d, k⟩ := assemble_append (i := i) (f := fun j => (a j).link)
    (h := T.tail_central (h := u)) (g := fun j => (a' j).link)
    (fun j hj => congrArg _ (update_of_ne hj _ _))
    ((congrArg OrderedSlopes.link (update_self ..)).trans
      ((OrderedSlopes.link_join before).trans (Ribbon.union_swap _)))
  refine ⟨u, a', ?_⟩
  rw [assembleStacks, k]
  exact (show P.union (S.ribbon.place T.base) m.stop =
      P.union (s.link.place (T.collarPlacement i)) d by
    apply Ribbon.graph_inj
    rw [Ribbon.graph_union, Ribbon.graph_union, se]) ▸ step

def restrict (f : Free b → SlotRibbon) (l : Finset (Free b)) (i : Free b) :=
  if i ∈ l then f i else Ribbon.empty _

lemma restrict_empty (f : Free b → SlotRibbon) : restrict f ∅ = fun _ => Ribbon.empty _ := by
  funext; simp [restrict]

lemma restrict_univ (f : Free b → SlotRibbon) : restrict f Finset.univ = f := by
  funext; simp [restrict]

lemma restrict_out {l : Finset (Free b)} {i} (hi : i ∉ l) {f : Free b → SlotRibbon} :
    restrict f l i = Ribbon.empty _ := ite_eq_right hi

lemma restrict_step {l : Finset (Free b)} {i} (hi : i ∉ l)
    (f : Free b → SlotRibbon) {x} (h : T.Central x) :
    ∃ d, T.assemble (restrict f (insert i l)) x h =
      (T.assemble (restrict f l) x h).union ((f i).place (T.collarPlacement i)) d := by
  have hs : Disjoint (restrict f l i).s (f i).s := by
    rw [restrict_out hi]
    exact Set.disjoint_left.mpr fun _ g => g.elim
  refine assemble_append (fun j hj => by simp [restrict, hj])
    (d := hs) (Ribbon.graph_inj ?_)
  rw [Ribbon.graph_union, restrict_out hi, Ribbon.graph_empty, empty_union]
  simp [restrict]

lemma assembleStacks_vertical {a : Free b → OrderedSlopes} (v : ∀ i, vertical (a i))
    {h} : ∃ R : PointConfiguration, T.assembleStacks false h a = R.ribbon.place T.base := by
  let f := fun i => (a i).link
  suffices s : ∀ l, ∃ R : PointConfiguration,
      T.assemble (restrict f l) (T.tail false h) T.tail_central = R.ribbon.place T.base by
    simpa only [restrict_univ, assembleStacks, f] using s Finset.univ
  intro l
  induction l using Finset.induction with
  | empty =>
    exact ⟨DirectedPoints.empty, by rw [restrict_empty, assemble_empty, tail_false, DirectedPoints.ribbon_empty, Ribbon.place_empty]⟩
  | @insert i l hi ih =>
    obtain ⟨R, e⟩ := ih
    obtain ⟨S, g, -⟩ := T.collarPlacement_directedPoints i (v i)
    change (f i).place (T.collarPlacement i) = _ at g
    obtain ⟨d, k⟩ := restrict_step hi f (T.tail_central (h := h))
    have sep : Disjoint R.ribbon.s S.ribbon.s := by
      rw [e, g] at d
      exact Set.disjoint_left.mpr fun _ p q => Set.disjoint_left.mp d ⟨_, p, rfl⟩ ⟨_, q, rfl⟩
    exact ⟨R.join S (DirectedPoints.disjoint.mp sep), Ribbon.graph_inj (by
      rw [k, Ribbon.graph_union, e, g, DirectedPoints.ribbon_join, Ribbon.place_union, Ribbon.graph_union])⟩

def erase (f : Free b → SlotRibbon) (i : Free b) :=
  update f i (Ribbon.empty _)

lemma erase_avoidsCollar (f : Free b → SlotRibbon) (i) {x} (h : T.Central x) :
    T.AvoidsCollar i (T.assemble (erase f i) x h) :=
  T.assemble_avoidsCollar _ (update_self ..)

lemma assemble_knit (f : Free b → SlotRibbon) (i) {x} (h : T.Central x)
    {g} (same : ∀ j, j ≠ i → g j = f j) :
    T.assemble g x h =
      (T.assemble (erase f i) x h).union ((g i).place (T.collarPlacement i))
        (erase_avoidsCollar f i h |>.disjoint) :=
  (assemble_add (fun j hj => ((same j hj).trans (update_of_ne hj _ _).symm))
    (update_self ..)).choose_spec

lemma assemble_update (f : Free b → SlotRibbon) (i) {x} (h : T.Central x) (z : SlotRibbon) :
    T.assemble (update f i z) x h =
      (T.assemble (erase f i) x h).union (z.place (T.collarPlacement i))
        (erase_avoidsCollar f i h |>.disjoint) :=
  Ribbon.graph_inj (by
    rw [assemble_knit f i h (fun _ hj => update_of_ne hj _ _)]; simp)

lemma assemble_split (f : Free b → SlotRibbon) (i) {x} (h : T.Central x) :
    T.assemble f x h =
      (T.assemble (erase f i) x h).union ((f i).place (T.collarPlacement i))
        (erase_avoidsCollar f i h |>.disjoint) :=
  assemble_knit _ _ _ (fun _ _ => rfl)

/-- Coordinate-by-coordinate reduction. -/
lemma reduce_all {ι : Type} [DecidableEq ι] [Finite ι] {X : ι → Type*}
    (p : ∀ i, X i → Prop) (q : ((i : ι) → X i) → Prop)
    (base : ∀ f, (∀ i, p i (f i)) → q f)
    (step : ∀ f i, (∀ x, p i x → q (update f i x)) → q f)
    (f) : q f := by
  let := Fintype.ofFinite ι
  suffices e : ∀ l : Finset ι, (∀ i ∉ l, p i (f i)) → q f by
    exact e Finset.univ (by simp)
  intro l
  induction l using Finset.induction generalizing f with
  | empty => exact fun h => base _ (fun i => h i (by simp))
  | @insert i l _ ih =>
    refine fun h => step f i fun x hx => ih _ fun j hj => ?_
    by_cases e : j = i
    · subst j; rw [update_self]; exact hx
    · rw [update_of_ne e]
      exact h _ (by simp [e, hj])

lemma AvoidsCollar.add_motion {i x} (c : T.AvoidsCollar i x) {p q : SlotRibbon}
    (m : Ribbon.Isotopic p q) :
    Ribbon.Isotopic (x.union (p.place (T.collarPlacement i)) c.disjoint)
      (x.union (q.place (T.collarPlacement i)) c.disjoint) := by
  have k : Ribbon.IsotopicIn (fun y => Disjoint x.s y.s)
      (p.place (T.collarPlacement i)) (q.place (T.collarPlacement i)) :=
    m.any.image (fun _ _ y _ => (placeHere (T.collarPlacement i) y).immersionAt)
      (fun _ _ => (T.collarPlacement i).inj.injOn)
      (fun _ _ => c.disjoint)
  exact (k.fan x (fun _ h => h) (H := fun _ => True) (fun _ _ => trivial)).isotopic

lemma assemble_move {f g : Free b → SlotRibbon} {x} (h : T.Central x)
    (m : ∀ i, Ribbon.Isotopic (f i) (g i)) : Ribbon.Isotopic (T.assemble f x h)
      (T.assemble g x h) := by
  refine reduce_all (fun i y => y = g i)
    (fun f => (∀ i, Ribbon.Isotopic (f i) (g i)) → Ribbon.Isotopic (T.assemble f x h) (T.assemble g x h))
    (fun f e _ => (funext e : f = g) ▸ Ribbon.Isotopic.refl _) ?_ f m
  intro k i ih mk
  refine Ribbon.Isotopic.trans ?_ (ih (g i) rfl (fun j => ?_))
  · rw [assemble_update, assemble_split k i h]
    exact (erase_avoidsCollar k i h).add_motion (mk i)
  · by_cases e : j = i
    · subst j; rw [update_self]; exact Ribbon.Isotopic.refl _
    · rw [update_of_ne e]; exact mk _

lemma assembleStacks_slide {a a' : Free b → OrderedSlopes} {h}
    (e : ∀ i, (a i).slopes = (a' i).slopes) :
    Ribbon.Isotopic (T.assembleStacks flag h a) (T.assembleStacks flag h a') :=
  assemble_move _ (fun i => OrderedSlopes.slide_all (e i))

end VertexModel
end VertexCharge

end

end OAI.Geometry.ExoticSphere
