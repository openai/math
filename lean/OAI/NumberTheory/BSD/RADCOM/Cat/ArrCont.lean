module
public import OAI.NumberTheory.BSD.RADCOM.Cat.ArrMetric
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Arr
public import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Continuity and completeness of arrows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Filter OAI.NumberTheory.HeckeWeil.AR Set Topology

variable {C : Sheet} [C.Length] {X Y Z : C.Ob} {U V : C.Cut} {f g f' g' : C.Arr}


namespace Arr

lemma dist_eq (p : f.Par g) : dist f g = len (f - g) := by
  rw [dist_eq_graph p, dist_graph p]
  ring

lemma dist_zero (h : f :ₒ X ⟶ Y) : dist f (X.zero Y) = len f := by
  have p : f.Par (X.zero Y) := ⟨h.src,h.tgt⟩
  have : f - X.zero Y = f := by
    refine ext rfl rfl fun x ↦ ?_
    rw [sub_apply p]; simp
  rw [dist_eq p, this]

lemma dist_comp_right_le (p : f.Par f') (g : C.Arr) :
    dist (f ⊚ g) (f' ⊚ g) ≤ dist f f' := by
  have : (f - f') ⊚ g = f ⊚ g - f' ⊚ g := add_comp (show f.Par (-f') from p) g
  rw [dist_eq (show (f ⊚ g).Par (f' ⊚ g) from ⟨rfl,p.tgt⟩), ← this, dist_eq p]
  apply len_comp_le_left

lemma dist_comp_left_le (f : C.Arr) (q : g.Par g') :
    dist (f ⊚ g) (f ⊚ g') ≤ dist g g' := by
  have : f ⊚ (g - g') = f ⊚ g - f ⊚ g' := by
    change f ⊚ (g + -g') = f ⊚ g + -(f ⊚ g')
    rw [comp_add f (show g.Par (-g') from q), comp_neg]
  rw [dist_eq (show (f ⊚ g).Par (f ⊚ g') from ⟨q.src,rfl⟩), ← this, dist_eq q]
  apply len_comp_le_right

lemma dist_comp_le (p : f.Par f') (q : g.Par g') :
    dist (f ⊚ g) (f' ⊚ g') ≤ dist f f' + dist g g' :=
  (dist_triangle _ _ _).trans (add_le_add (dist_comp_right_le p g) (dist_comp_left_le f' q))

lemma dist_add_le (p : f.Par f') (q : g.Par g') :
    dist (f + g) (f' + g') ≤ dist f f' + dist g g' := by
  have p' : (f + g).Par (f' + g') := ⟨p.src,p.tgt⟩
  have aux (a b : C.Arr) (x) : (a + b) x = a x + a.tgt.id (b (a.src.id x)) := rfl
  have : (f + g) - (f' + g') = (f - f') + (g - g') := by
    refine ext rfl rfl fun x ↦ ?_
    rw [sub_apply p', aux, aux, aux, sub_apply p, sub_apply q, map_sub,
      src_sub, tgt_sub, p.src, p.tgt]
    exact add_sub_add_comm ..
  rw [dist_eq p', this, dist_eq p, dist_eq q]
  apply len_add_le

lemma dist_neg (p : f.Par f') : dist (-f) (-f') = dist f f' := by
  have p' : (-f).Par (-f') := ⟨p.src,p.tgt⟩
  have : -f - -f' = -(f - f') := by
    refine ext rfl rfl fun x ↦ ?_
    rw [sub_apply p', neg_apply, neg_apply, neg_apply, sub_apply p, neg_sub_neg, neg_sub]
  rw [dist_eq p', this, len_neg, dist_eq p]

lemma dist_sub_le (p : f.Par f') (q : g.Par g') :
    dist (f - g) (f' - g') ≤ dist f f' + dist g g' := by
  rw [← dist_neg q]
  exact dist_add_le p ⟨q.src,q.tgt⟩

private lemma gap_le_dist (p : f.Par g) (h : U ≤ f.src.full)
    (ha : ∀ x ∈ U, f x = g x → x ∈ V) :
    gap U V ≤ dist f g := by
  have h' : U ⊓ (f-g).ker ≤ V := by
    rintro x ⟨hx,hx'⟩
    have := (mem_ker.mp hx').2
    rw [sub_apply p, sub_eq_zero] at this
    exact ha _ hx this
  calc
    _ ≤ gap U (U ⊓ (f-g).ker) := gap_anti_right _ h'
    _ = gap U (f-g).ker := by rw [gap_eq, gap_eq, ← inf_assoc, inf_idem]
    _ ≤ gap (f-g).src.full (f-g).ker := gap_mono_left h _
    _ = _ := by
      rw [gap_eq, inf_of_le_right (ker_le_full _), dist_eq p, Ob.len_full]
      exact sub_eq_iff_eq_add.mpr (f-g).len_add_ker.symm

lemma gap_map_le_dist (p : f.Par g) (U) : gap (f.map U) (g.map U) ≤ dist f g := by
  rw [← f.map_inf_src, f.gap_map inf_le_right]
  refine gap_le_dist p inf_le_right (fun x hx e ↦ mem_comap.mpr ⟨hx.2, ?_⟩)
  rw [e]
  exact g.mem_map_of_mem hx.1

lemma gap_comap_le_dist (p : f.Par g) (U) : gap (f.comap U) (g.comap U) ≤ dist f g := by
  refine gap_le_dist p (comap_le_full ..) ?_
  intro x hx e
  rw [mem_comap, ← e, ← p.src]
  exact hx

lemma dist_map_le_double (p : f.Par g) (U) :
    dist (f.map U) (g.map U) ≤ 2 * dist f g := by
  rw [two_mul]
  exact add_le_add (gap_map_le_dist p U) ((gap_map_le_dist p.symm U).trans_eq (dist_comm _ _))

lemma dist_map_le_add (p : f.Par g) (U V) :
    dist (f.map U) (g.map V) ≤ 2 * dist f g + dist U V :=
  (dist_triangle _ _ _).trans (add_le_add (dist_map_le_double p U) (g.dist_map_le U V))

lemma dist_comap_le_double (p : f.Par g) (U) :
    dist (f.comap U) (g.comap U) ≤ 2 * dist f g := by
  rw [two_mul]
  exact add_le_add (gap_comap_le_dist p U) ((gap_comap_le_dist p.symm U).trans_eq (dist_comm _ _))

lemma dist_comap_le_add (p : f.Par g) (U V) :
    dist (f.comap U) (g.comap V) ≤ 2 * dist f g + dist U V :=
  (dist_triangle _ _ _).trans (add_le_add (dist_comap_le_double p U) (g.dist_comap_le U V))

lemma continuous_of_dist_bound {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β]
    {u : α → β} (d : α → α → ℝ) (hc : ∀ x, Continuous (d x)) (hz : ∀ x, d x x = 0)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, dist (u y) (u x) ≤ d x y) : Continuous u := by
  refine continuous_iff_continuousAt.mpr fun x ↦ tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) (h x) ?_)
  simpa only [hz] using (hc x).tendsto x

private lemma cont2 {op : C.Arr → C.Arr → C.Arr}
    (h : ∀ {f f' g g' : C.Arr}, f.Par f' → g.Par g' →
      dist (op f g) (op f' g') ≤ dist f f' + dist g g') :
    Continuous fun p : C.Arr × C.Arr ↦ op p.1 p.2 := by
  refine continuous_of_dist_bound (fun x y ↦ dist y.1 x.1 + dist y.2 x.2)
    (by fun_prop) (by simp) (fun x ↦ ?_)
  filter_upwards [(continuous_fst.tendsto x).eventually (eventually_par _),
    (continuous_snd.tendsto x).eventually (eventually_par _)] with _ hf hg using h hf hg

instance : ContinuousAdd C.Arr := ⟨cont2 dist_add_le⟩
instance : ContinuousSub C.Arr := ⟨cont2 dist_sub_le⟩
instance : ContinuousNeg C.Arr :=
  ⟨continuous_of_dist_bound (fun x y ↦ dist y x) (by fun_prop) (fun x ↦ dist_self _)
    (fun x ↦ (eventually_par x).mono fun _ p ↦ (dist_neg p).le)⟩

@[fun_prop] lemma continuous_comp :
    Continuous fun x : C.Arr × C.Arr ↦ x.1 ⊚ x.2 := cont2 dist_comp_le

private lemma contcut {op : C.Arr → C.Cut → C.Cut}
    (h : ∀ {f g : C.Arr}, f.Par g → ∀ U V,
      dist (op f U) (op g V) ≤ 2 * dist f g + dist U V) :
    Continuous fun p : C.Arr × C.Cut ↦ op p.1 p.2 :=
  continuous_of_dist_bound (fun x y ↦ 2 * dist y.1 x.1 + dist y.2 x.2)
    (by fun_prop) (by simp) (fun x ↦ ((continuous_fst.tendsto x).eventually
      (eventually_par _)).mono fun _ p ↦ h p _ _)

@[fun_prop] lemma continuous_map₂ :
    Continuous fun x : C.Arr × C.Cut ↦ x.1.map x.2 := contcut dist_map_le_add

@[fun_prop] lemma continuous_comap₂ :
    Continuous fun x : C.Arr × C.Cut ↦ x.1.comap x.2 := contcut dist_comap_le_add

lemma continuous_of_par {α : Type*} [TopologicalSpace α] {u : C.Arr → α}
    (h : ∀ {f g : C.Arr}, f.Par g → u f = u g) : Continuous u :=
  continuous_iff_continuousAt.mpr fun f ↦ tendsto_const_nhds.congr'
    ((eventually_par f).mono fun _ p ↦ (h p).symm)

@[fun_prop] lemma continuous_ker : Continuous (ker : C.Arr → _) := by
  change Continuous (fun f : C.Arr ↦ f.comap ⊥)
  fun_prop

@[fun_prop] lemma continuous_im : Continuous (im : C.Arr → _) := by
  change Continuous (fun f : C.Arr ↦ f.map f.src.full)
  exact continuous_map₂.comp (continuous_id.prodMk
    (continuous_of_par <| fun p ↦ congrArg Ob.full p.src))

instance : ContinuousLen C.Arr := ⟨(continuous_len (L := C.Cut)).comp continuous_im⟩

@[fun_prop] lemma continuous_src [TopologicalSpace C.Ob] : Continuous (src : C.Arr → _) :=
  continuous_of_par fun p ↦ p.src

@[fun_prop] lemma continuous_tgt [TopologicalSpace C.Ob] : Continuous (tgt : C.Arr → _) :=
  continuous_of_par fun p ↦ p.tgt


private lemma cont_pairAux {u : C.Arr × C.Arr → C.Arr}
    (h : ∀ x y, x.1.Par y.1 → x.2.Par y.2 → u x = u y) : Continuous u := by
  refine continuous_iff_continuousAt.mpr fun x ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [(continuous_fst.tendsto x).eventually (eventually_par _),
    (continuous_snd.tendsto x).eventually (eventually_par _)] with y hf hg using
    (h y x hf hg).symm

@[fun_prop] lemma continuous_pair :
    Continuous fun x : C.Arr × C.Arr ↦ x.1.pair x.2 :=
  (continuous_comp.comp ((cont_pairAux fun _ _ hf hg ↦
    congrArg₂ Ob.inl hf.tgt hg.tgt).prodMk continuous_fst)).add
  (continuous_comp.comp ((cont_pairAux fun _ _ hf hg ↦
    congrArg₂ Ob.inr hf.tgt hg.tgt).prodMk continuous_snd))

private lemma cont_lr :
    Continuous fun x : C.Arr × C.Arr ↦
      (x.1 ⊚ x.1.src.fst x.2.src, x.2 ⊚ x.1.src.snd x.2.src) :=
  (continuous_comp.comp (continuous_fst.prodMk (cont_pairAux fun _ _ hf hg ↦
    congrArg₂ Ob.fst hf.src hg.src))).prodMk
  (continuous_comp.comp (continuous_snd.prodMk (cont_pairAux fun _ _ hf hg ↦
    congrArg₂ Ob.snd hf.src hg.src)))

@[fun_prop] lemma continuous_copair :
    Continuous fun x : C.Arr × C.Arr ↦ x.1.copair x.2 :=
  continuous_add.comp cont_lr

@[fun_prop] lemma continuous_plus :
    Continuous fun x : C.Arr × C.Arr ↦ x.1 ⊞ x.2 :=
  continuous_pair.comp cont_lr

lemma tendsto_iff {ι : Type*} {u : ι → C.Arr} {l : Filter ι} {a : C.Arr} :
    Tendsto u l (𝓝 a) ↔
    (∀ᶠ i in l, (u i).Par a) ∧ Tendsto (fun i ↦ (u i).graph) l (𝓝 a.graph) := by
  refine ⟨fun h ↦ ⟨h.eventually (eventually_par _), (continuous_graph.tendsto _).comp h⟩, ?_⟩
  rintro ⟨h,g⟩
  rw [tendsto_iff_dist_tendsto_zero] at g ⊢
  have ht := g.div_const 2
  rw [zero_div] at ht
  exact ht.congr' (h.mono fun _ p ↦ (dist_eq_graph p).symm)

end Arr

lemma Ob.isClosed_isGraph [C.Ranked] (X Y : C.Ob) :
    IsClosed {U | X.IsGraph Y U} := by
  have h := (isClosed_le continuous_id (continuous_const (y := (X ⊞ Y).full))).inter
    ((isClosed_eq (X.fst Y).continuous_map (continuous_const (y := X.full))).inter
      (isClosed_eq (X.inr Y).continuous_comap (continuous_const (y := ⊥))))
  convert h using 1
  ext
  exact ⟨fun h ↦ ⟨h.le_full,h.total,h.single⟩, fun h ↦ ⟨h.1,h.2.1,h.2.2⟩⟩

lemma Ob.isComplete_isGraph [C.Complete] (X Y : C.Ob) :
    IsComplete {U | X.IsGraph Y U} :=
  Cut.isComplete ⟨_, fun _ h ↦ Ob.IsGraph.le_full h⟩ (X.isClosed_isGraph Y)

instance [C.Complete] : CompleteSpace C.Arr where
  complete {l} hl := by
    obtain ⟨hne,h⟩ := Metric.cauchy_iff.mp hl
    obtain ⟨t,ht,ht'⟩ := h 1 zero_lt_one
    obtain ⟨f,hf⟩ := Filter.nonempty_of_mem ht
    have hp : ∀ᶠ g in l, g :ₒ f.src ⟶ f.tgt :=
      eventually_of_mem ht fun g hg ↦ Arr.par_of_dist_lt (ht' g hg f hf)
    obtain ⟨U,hU,lim⟩ := Ob.isComplete_isGraph f.src f.tgt _
      (hl.map Arr.lipschitz_graph.uniformContinuous)
      (le_principal_iff.mpr (hp.mono fun _ h ↦ h.isGraph))
    obtain ⟨g,hg,rfl⟩ := Ob.isGraph_iff.mp hU
    exact ⟨g, tendsto_id'.mp (Arr.tendsto_iff.mpr ⟨hp.mono (fun _ h ↦ h.par hg), lim⟩)⟩

namespace Ob.Hom

instance [C.Complete] : CompleteSpace (X.Hom Y) :=
  isometry_arr.isUniformInducing.completeSpace
    isClosedEmbedding_arr.isClosed_range.isComplete

instance : ContinuousAdd (X.Hom Y) where
  continuous_add := isClosedEmbedding_arr.isInducing.continuous_iff.mpr
    ((continuous_arr.comp continuous_fst).add (continuous_arr.comp continuous_snd))

instance : ContinuousNeg (X.Hom Y) where
  continuous_neg := isClosedEmbedding_arr.isInducing.continuous_iff.mpr continuous_arr.neg

instance : IsTopologicalAddGroup (X.Hom Y) where

@[fun_prop] lemma continuous_comp :
    Continuous fun p : Y.Hom Z × X.Hom Y ↦ p.1.comp p.2 :=
  isClosedEmbedding_arr.isInducing.continuous_iff.mpr
    (Arr.continuous_comp.comp
      ((continuous_arr.comp continuous_fst).prodMk (continuous_arr.comp continuous_snd)))

instance : IsTopologicalRing (X.Hom X) where
  continuous_mul := continuous_comp

lemma dist_zero (f : X.Hom Y) : dist f 0 = len f.arr := Arr.dist_zero f.on

lemma dist_eq (f g : X.Hom Y) : dist f g = len (f - g).arr := Arr.dist_eq (f.par g)

end Ob.Hom
end OAI.NumberTheory.BSD.RADCOM.Sheet
