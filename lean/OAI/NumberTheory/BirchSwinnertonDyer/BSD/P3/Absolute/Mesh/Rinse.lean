module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mesh.Pair


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open Radial SharedCat
open scoped Classical
universe v u
variable {I : Type}

namespace Mesh
open Shape FM
variable [Fintype I]
variable {C : Type u} [Category.{v} C] [Abelian C]
variable [SubobjectComplete C] [LengthInf C] {L : C}
variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

variable {M : Mesh I L}
variable {q : Shape I} {P : I → Band}
variable {e d : Edge I} {i j z : I} {b : ℝ}
variable {f g : L ⟶ L} {u : El L}
variable {S T U : Finset I}

structure Cutting (M : Mesh I L) where
  q : Shape I
  P : I → Band
  S : Finset I
  inj : M.steps.Injects
  card : 7 ≤ Fintype.card I
  align : ∀ i ∈ S, i ∈ q.active ∧ q.lo i = (P i).lo

namespace Cutting

variable (r : Cutting M)

abbrev Q := M.box r.q

def low (i) := M.paint (r.q.zone ⊓ stripe r.P i)

def comb (T) := M.paint (r.q.zone ⊓ tail r.P T)

abbrev null (T) := M.rel (widths r.P) T r.Q

lemma Q_height : r.Q ≤ M.highPart (total r.q.lo) :=
  M.box_paint fun _ h => total_mono (Shape.lo_le h)

lemma low_le : r.low i ≤ r.Q :=
  (M.paint_mono inf_le_left).trans M.paint_zone.le

lemma comb_le : r.comb T ≤ r.Q :=
  (M.paint_mono inf_le_left).trans M.paint_zone.le

lemma comb_tail : r.comb T ≤ M.paint (tail r.P T) :=
  M.paint_mono inf_le_right

lemma comb_anti (l : T ⊆ U) : r.comb U ≤ r.comb T :=
  M.paint_mono (inf_le_inf_left _ fun _ h => mem_tail.mpr fun i hi j hj =>
    mem_tail.mp h i (l hi) j (l hj))

lemma null_mono (l : T ⊆ U) : r.null T ≤ r.null U :=
  M.rel_mono l (fun _ _ => le_rfl) le_rfl

lemma disjoint (k : z ∉ T) : Disjoint (r.comb T) (r.null T) :=
  (M.tail_disjoint r.inj k r.P).mono r.comb_tail M.rel_clique

lemma comb_pair (e : Edge I) :
    r.comb {e.i,e.j} = r.low e.i ⊔ r.low e.j := by
  rw [comb, tail_pair, inf_sup_left, M.paint_sup]
  rfl

include r in
lemma spare (h : T.card ≤ 4) : ∃ z, z ∉ T := by
  by_contra! k
  have := Finset.card_le_card
    (show Finset.univ ⊆ T from fun _ _ => k _)
  rw [Finset.card_univ] at this
  exact (by decide : ¬ 7 ≤ 4) ((r.card.trans this).trans h)

include r in
lemma pair_spare (e : Edge I) : ∃ z, z ∉ ({e.i,e.j} : Finset I) :=
  r.spare (by simp [e.ne])

/-! ## Reductions -/

/-- Properties maintained in the course of any number of pair
reductions within T. -/
structure Rinse (T : Finset I) (f : L ⟶ L) : Prop where
  fix {u : El L} (hu : u ∈ r.comb r.S) : ap f u = u
  above {b : ℝ} {u : El L} (hu : u ∈ r.Q ⊓ M.highPart b) :
    u - ap f u ∈ M.rel (widths r.P) T (r.Q ⊓ M.highPart b)
  keeps {i : I} (hi : i ∈ r.S) : Keeps f (r.low i)
  stripe {i : I} {u : El L} (hi : i ∈ r.S) (hu : u ∈ r.low i) :
    u - ap f u ∈ r.null (r.S.erase i)

/-- ... plus reaching the target on those vertices. -/
structure Sweeps (T : Finset I) (f : L ⟶ L) : Prop extends r.Rinse T f where
  lands {u : El L} (hu : u ∈ r.Q) : ap f u ∈ r.comb T

lemma rinse_id (T) : r.Rinse T (𝟙 _) := by
  constructor <;> simp [Keeps]

variable {r}

lemma Rinse.stay (h : r.Rinse T f) : Keeps f (r.Q ⊓ M.highPart b) := by
  intro u hu
  rw [← sub_sub_cancel u (ap f u)]
  exact Subobject.sub_mem _ hu (mem_of_le M.rel_le (h.above hu))

lemma Rinse.neutral (h : r.Rinse T f) (hu : u ∈ r.Q) :
    u - ap f u ∈ r.null T := by
  unfold null
  rw [← inf_eq_left.mpr r.Q_height]
  exact h.above (by rwa [inf_eq_left.mpr r.Q_height])

lemma Rinse.box (h : r.Rinse T f) : Keeps f r.Q := by
  rw [← inf_eq_left.mpr r.Q_height]
  exact h.stay

lemma Rinse.mono (h : r.Rinse T f) (l : T ⊆ U) : r.Rinse U f :=
  { h with above := fun hu => mem_of_le (M.rel_mono l (fun _ _ => le_rfl) le_rfl) (h.above hu) }

lemma Rinse.comp (h : r.Rinse T f) (k : r.Rinse T g) : r.Rinse T (f ≫ g) where
  fix hu := by rw [ap_comp,h.fix hu,k.fix hu]
  above hu := by
    rw [ap_comp, ← sub_add_sub_cancel _ (ap f _)]
    exact Subobject.add_mem _ (h.above hu) (k.above (h.stay hu))
  keeps hi := (h.keeps hi).comp (k.keeps hi)
  stripe hi hu := by
    rw [ap_comp, ← sub_add_sub_cancel _ (ap f _)]
    exact Subobject.add_mem _ (h.stripe hi hu) (k.stripe hi (h.keeps hi hu))

lemma Sweeps.after (k : r.Sweeps T g) (h : r.Rinse T f) : r.Sweeps T (f ≫ g) where
  toRinse := h.comp k.toRinse
  lands hu := by
    rw [ap_comp]
    exact k.lands (h.box hu)

lemma edge_in (he : e ∈ edges T) : ({e.i,e.j} : Finset I) ⊆ T :=
  Finset.insert_subset (mem_edges.mp he).1
    (Finset.singleton_subset_iff.mpr (mem_edges.mp he).2)

lemma Rinse.keeps_pair (h : r.Rinse T f) (he : e ∈ edges r.S) :
    Keeps f (r.comb {e.i,e.j}) := by
  rw [r.comb_pair]
  obtain ⟨hi,hj⟩ := mem_edges.mp he
  exact (h.keeps hi).sup (h.keeps hj)

lemma edges_mono (h : T ⊆ U) : edges T ⊆ edges U := by
  intro e he
  obtain ⟨hi,hj⟩ := mem_edges.mp he
  exact mem_edges.mpr ⟨h hi,h hj⟩

/-! ## Pair reduction -/

variable (r)

lemma pair_cover
    (lit : q.Lit e)
    (hi : q.lo e.i = (r.P e.i).lo)
    (hj : q.lo e.j = (r.P e.j).lo)
    (l : q ≤ r.q) :
    M.box q ≤ M.box q ⊓ r.comb {e.i,e.j} ⊔ r.null {e.i,e.j} := by
  obtain ⟨z,hz⟩ := r.pair_spare e
  simp at hz
  refine (M.cross_box r.inj (show e.Away z from hz) lit hi hj).trans
    (sup_le_sup (le_inf ?_ ?_) ?_)
  · exact (M.paint_mono inf_le_left).trans M.paint_zone.le
  · rw [comb,tail_pair]
    exact M.paint_mono (inf_le_inf (zone_mono l) le_rfl)
  · unfold null
    rw [rel_pair]
    exact inf_le_inf (M.mono l) le_rfl

lemma spectator_cover (he : e ∈ edges r.S) (hi : i ∈ r.S) (away : e.Away i) :
    r.low i ≤ r.low i ⊓ r.comb {e.i,e.j} ⊔ r.null {e.i,e.j} := by
  have p := r.align i hi
  have a := r.align _ (mem_edges.mp he).1
  have b := r.align _ (mem_edges.mp he).2
  have l : r.q.Lit e := ⟨a.1,b.1⟩
  have k : M.box (r.q.front i (r.P i).pos) = r.low i := by
    rw [← M.paint_zone,zone_front p.1,p.2]
    rfl
  rw [← k]
  apply r.pair_cover (l.front away _) _ _ (front_le p.1 _)
  · rw [lo_front,a.2]
  · rw [lo_front,b.2]

lemma endpoint (h : ¬ e.Away i) : r.low i ≤ r.comb {e.i,e.j} := by
  rw [comb_pair]
  by_cases l : i = e.i
  · rw [l]; exact le_sup_left
  rw [show i = e.j from not_ne_iff.mp (fun k => h ⟨l,k⟩)]
  exact le_sup_right

lemma pair_parts (he : e ∈ edges r.S) :
    Parts r.Q (r.comb {e.i,e.j}) (r.null {e.i,e.j}) := by
  have a := r.align _ (mem_edges.mp he).1
  have b := r.align _ (mem_edges.mp he).2
  obtain ⟨z,hz⟩ := r.pair_spare e
  exact Parts.mk' r.comb_le M.rel_le
    ((r.pair_cover ⟨a.1,b.1⟩ a.2 b.2 le_rfl).trans (sup_le_sup inf_le_right le_rfl))
    (r.disjoint hz)

theorem pair (he : e ∈ edges r.S) : ∃ f, r.Sweeps {e.i,e.j} f := by
  let T : Finset I := {e.i,e.j}
  have p : Parts r.Q (r.comb T) (r.null T) := r.pair_parts he
  have s := M.paint_parts r.q.zone
  rw [M.paint_zone] at s
  have c := Parts.top_iff.mp (s.trans p)
  let f := Subobject.splitProj c
  have split (v w : El L) (hv : v ∈ r.comb T) (hw : w ∈ r.null T) :
      ap f (v+w) = v :=
    split_eq c hv (by rw [add_sub_cancel_left]; exact mem_of_le le_sup_left hw)
  have neutral {u} (hu : u ∈ r.Q) : u - ap f u ∈ r.null T := by
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_sup.mp (mem_of_le p.cover hu)
    rwa [split _ _ hv hw,add_sub_cancel_left]
  refine ⟨f,{
    lands := fun _ => split_mem c _
    fix := fun hu => (split_fixed c).mpr (mem_of_le (r.comb_anti (edge_in he)) hu)
    above := ?_
    keeps := ?_
    stripe := ?_
  }⟩
  · intro b u v
    obtain ⟨hu,hv⟩ := mem_inf.mp v
    have d := neutral hu
    change _ ∈ M.rel _ {e.i,e.j} _ at d
    rw [rel_pair] at d ⊢
    obtain ⟨dq,dk⟩ := mem_inf.mp d
    refine mem_inf.mpr ⟨mem_inf.mpr ⟨dq,(M.highPart b).sub_mem hv ?_⟩,dk⟩
    obtain ⟨z,hz⟩ := r.pair_spare e
    apply mem_of_le (M.tail_injects r.inj hz r.P b)
    refine mem_inf.mpr ⟨mem_of_le r.comb_tail (split_mem c _),?_⟩
    rw [← sub_sub_cancel u (ap f u)]
    exact Subobject.sub_mem _ (mem_of_le le_sup_right hv)
      (mem_of_le (M.rel_clique.trans le_sup_left) (neutral hu))
  · intro i hi u hu
    by_cases k : e.Away i
    · obtain ⟨v,hv,w,hw,rfl⟩ := mem_sup.mp (mem_of_le (r.spectator_cover he hi k) hu)
      rw [split _ _ (mem_inf.mp hv).2 hw]
      exact (mem_inf.mp hv).1
    · have g : ap f u = u := (split_fixed c).mpr (mem_of_le (r.endpoint k) hu)
      rwa [g]
  · intro i u _ hu
    by_cases k : e.Away i
    · refine mem_of_le (r.null_mono ?_) (neutral (mem_of_le r.low_le hu))
      exact edge_in (mem_edges.mpr
        ⟨Finset.mem_erase.mpr ⟨k.1.symm,(mem_edges.mp he).1⟩,
         Finset.mem_erase.mpr ⟨k.2.symm,(mem_edges.mp he).2⟩⟩)
    · have g : ap f u = u := (split_fixed c).mpr (mem_of_le (r.endpoint k) hu)
      simp [g]

/-- Sweep through all pairs. -/
theorem sweep (l : T ⊆ r.S) : ∃ f, r.Sweeps T f := by
  have aux (E : Finset (Edge I)) (k : E ⊆ edges T) :
      ∃ f, r.Rinse T f ∧ ∀ e ∈ E, ∀ u ∈ r.Q, ap f u ∈ r.comb {e.i,e.j} := by
    induction E using Finset.induction with
    | empty => exact ⟨_,r.rinse_id T,by simp⟩
    | @insert e E _ ih =>
      have he := k (Finset.mem_insert_self ..)
      obtain ⟨f,hf,p⟩ := ih ((Finset.subset_insert ..).trans k)
      obtain ⟨g,hg⟩ := r.pair (edges_mono l he)
      refine ⟨f ≫ g,hf.comp (hg.toRinse.mono (edge_in he)),?_⟩
      intro d hd u hu
      rw [ap_comp]
      rcases Finset.mem_insert.mp hd with rfl|m
      · exact hg.lands (hf.box hu)
      · exact hg.toRinse.keeps_pair (edges_mono l (k hd)) (p d m u hu)
  obtain ⟨f,hf,p⟩ := aux (edges T) Finset.Subset.rfl
  refine ⟨f,hf,?_⟩
  intro u hu
  rw [comb,M.paint_inf,M.paint_zone,mem_inf]
  refine ⟨hf.box hu,?_⟩
  rw [tail,M.paint_finset_inf,mem_finset_inf]
  intro e he
  rw [← tail_pair _ e]
  exact mem_of_le r.comb_tail (p e he u hu)

/-! ## Confluence -/

variable {r}

lemma Sweeps.kill_proper (h : r.Sweeps T g) (k : z ∉ T) (hu : u ∈ r.null T) :
    ap g u = 0 := by
  have hq := mem_of_le M.rel_le hu
  apply disjoint_zero (r.disjoint k) (h.lands hq)
  rw [← sub_sub_cancel u (ap g u)]
  exact (r.null T).sub_mem hu (h.neutral hq)

lemma Sweeps.low_unique (h : r.Sweeps r.S f) (k : r.Sweeps r.S g)
    (hi : i ∈ r.S) (hu : u ∈ r.low i) :
    ap f u = ap g u := by
  have hq := mem_of_le r.low_le hu
  refine sub_eq_zero.mp (disjoint_zero (r.disjoint (Finset.notMem_erase i r.S))
    (mem_of_le (r.comb_anti (Finset.erase_subset _ _))
      (Subobject.sub_mem _ (h.lands hq) (k.lands hq))) ?_)
  rw [← sub_sub_sub_cancel_left _ _ u]
  exact Subobject.sub_mem _ (k.stripe hi hu) (h.stripe hi hu)

lemma Sweeps.pair_unique (h : r.Sweeps r.S f) (k : r.Sweeps r.S g)
    (he : e ∈ edges r.S) (hu : u ∈ r.comb {e.i,e.j}) :
    ap f u = ap g u := by
  rw [comb_pair] at hu
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_sup.mp hu
  obtain ⟨hi,hj⟩ := mem_edges.mp he
  rw [map_add, map_add, h.low_unique k hi hv, h.low_unique k hj hw]

/-- After one step, insert a sweep on a proper subface containing
that edge. Doesn't change output; initial step is then redundant. -/
lemma Sweeps.insert {a : L ⟶ L} (h : r.Sweeps r.S f)
    (l : T ⊆ r.S) (k : z ∉ T) (he : e ∈ edges T)
    (ha : r.Sweeps {e.i,e.j} a) (hg : r.Sweeps T g) (hu : u ∈ r.Q) :
    ap f (ap a u) = ap f (ap g u) := by
  have d := hg.kill_proper k (mem_of_le (r.null_mono (edge_in he)) (ha.neutral hu))
  rw [map_sub,sub_eq_zero] at d
  rw [h.pair_unique (h.after (hg.toRinse.mono l)) (edges_mono l he) (ha.lands hu),
    ap_comp,← d]

/-- Diamond: to compare two first steps, use the subface they span. -/
lemma Sweeps.diamond {a : L ⟶ L} (h : r.Sweeps r.S f)
    (he : e ∈ edges r.S) (hd : d ∈ edges r.S)
    (ha : r.Sweeps {e.i,e.j} a) (hg : r.Sweeps {d.i,d.j} g) (hu : u ∈ r.Q) :
    ap f (ap a u) = ap f (ap g u) := by
  let T : Finset I := {e.i,e.j} ∪ {d.i,d.j}
  have l : T ⊆ r.S := Finset.union_subset (edge_in he) (edge_in hd)
  obtain ⟨z,k⟩ : ∃ z, z ∉ T :=
    r.spare ((Finset.card_union_le ..).trans (by simp [e.ne,d.ne]))
  obtain ⟨w,hw⟩ := r.sweep l
  rw [h.insert (e := e) l k (by simp [T]) ha hw hu,
      h.insert (e := d) l k (by simp [T]) hg hw hu]

variable (r)

/-- Thus if we apply one step then a sweep, we kill *all* relations.
(Check on each edge by starting with that edge.) -/
theorem normal :
    ∃ f, r.Sweeps r.S f ∧ r.null r.S ≤ kernelSubobject f := by
  obtain ⟨f,h⟩ := r.sweep Finset.Subset.rfl
  by_cases k : (edges r.S).Nonempty
  · obtain ⟨e,he⟩ := k
    obtain ⟨a,ha⟩ := r.pair he
    refine ⟨a ≫ f,h.after (ha.toRinse.mono (edge_in he)),Finset.sup_le fun d hd => ?_⟩
    obtain ⟨g,hg⟩ := r.pair hd
    obtain ⟨z,k⟩ := r.pair_spare d
    rw [← rel_pair]
    refine FM.le_iff.mpr fun {u} hu => ?_
    rw [mem_kernelSubobject,ap_comp,h.diamond he hd ha hg (mem_of_le M.rel_le hu),
        hg.kill_proper k hu,map_zero]
  · exact ⟨f,h,Finset.sup_le fun d hd => (k ⟨d,hd⟩).elim⟩

theorem local_injects :
    r.comb r.S ⊓ (r.null r.S ⊔ M.highPart b) ≤ M.highPart b := by
  obtain ⟨f,h,k⟩ := r.normal
  refine FM.le_iff.mpr fun {u} hu => ?_
  obtain ⟨t,l⟩ := mem_inf.mp hu
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_sup.mp l
  have hq : w ∈ r.Q := by
    rw [← add_sub_cancel_left v w]
    exact r.Q.sub_mem (mem_of_le r.comb_le t) (mem_of_le M.rel_le hv)
  rw [← h.fix t,map_add,(mem_kernelSubobject ..).mp (mem_of_le k hv),zero_add]
  exact (mem_inf.mp (h.stay (mem_inf.mpr ⟨hq,hw⟩))).2

lemma span :
    r.Q ⊓ M.highPart b ≤ r.comb r.S ⊓ M.highPart b ⊔
      M.rel (widths r.P) r.S (r.Q ⊓ M.highPart b) := by
  obtain ⟨_,h⟩ := r.sweep Finset.Subset.rfl
  exact FM.le_iff.mpr fun hu => mem_sup.mpr
    ⟨_,mem_inf.mpr ⟨h.lands (mem_inf.mp hu).1,(mem_inf.mp (h.stay hu)).2⟩,
      _,h.above hu,add_sub_cancel ..⟩

end Cutting
end Mesh
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
