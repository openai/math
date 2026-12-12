import OAI.Geometry.DifferentialTopology.Surgery.NearbyLoops
import OAI.Topology.SmoothArcs

/-!
Use homotopies of strips to enlarge a region with trivial loop transport along a connected graph of
immersed arcs.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Topology.EmbeddedArc Manifold.LocalDiffeomorphism
open scoped ContDiff unitInterval

variable {X : Type} [TopologicalSpace X]
variable {U V S N : Set X}

abbrev clamp (r : ℝ) : Time := projIcc (0 : ℝ) 1 zero_le_one r

lemma exists_pathSquare {f g : Time→X} (a : KillsLoops U N) (s : N ⊆ U)
   (u : ContinuousInto f N)(v : ContinuousInto g N)(e : f 0 = g 0)(w : f 1 = g 1) :
   ∃V, PathSquare U f g V :=
   SameTransport.pathSquare (fun _ h => TrivialOnLoops.path_independent (h.mono s) (a _ h) u v e w)
     (u.mono s) (v.mono s) e w

variable {a b : ℝ} {f : ℝ→X}

lemma fill_strip (h : a < b)
    (q : KillsLoops U N)(s : N ⊆ U)
    (c : ContinuousOn f (Icc a b))(m : MapsTo f (Icc a b) N)
    (p : JoinedIn V (f a) (f b))
    (l : V ⊆ N) :
  ∃g : ℝ×ℝ→ X,
    ContinuousOn g (interval ×ˢ Icc a b) ∧ MapsTo g (interval ×ˢ Icc a b) U ∧
    (∀t ∈ Icc a b, g (0, t) = f t ∧ g (1, t) ∈ V) ∧
    (∀x ∈ interval, g (x, a) = f a ∧ g (x, b) = f b) := by
 let j : Time→ℝ := fun x => a+x.val*(b-a)

 have d : 0 < b-a := sub_pos.mpr h
 have u : ContinuousInto (f ∘ j) N := by
   have r (x:Time):j x∈ Icc a b:=by dsimp[j];constructor<;>nlinarith[x.prop.1,x.prop.2]
   exact ⟨c.comp_continuous (by unfold j;fun_prop) r, fun x => m (r x)⟩
 obtain ⟨k, e⟩ := p
 obtain ⟨G, g⟩ := exists_pathSquare q s u
    (ContinuousInto.mk k.continuous (fun x => l (e x))) (by simp[j]) (by simp[j])

 let w r := clamp ((r-a)/(b-a))
 have v{r}(m : r ∈ Icc a b) : j (w r) = r := by
   have z : (r-a)/(b-a) ∈ interval := ⟨div_nonneg (sub_nonneg.mpr m.1) d.le,
      (div_le_one d).mpr (sub_le_sub_right m.2 _)⟩
   dsimp only[j, w, clamp];rw [projIcc_of_mem _ z]
   show a+(r-a)/(b-a)*(b-a) = r
   rw [div_mul_cancel₀ _ d.ne'];abel
 have t : Continuous w:=by dsimp[w,clamp];exact continuous_projIcc.comp (by fun_prop)

 refine ⟨(fun z => G (clamp z.1, w z.2)), (g.continuous.comp
       (continuous_projIcc.prodMap t)).continuousOn,
      fun _ _ => g.mem _, ?_, ?_⟩
 · intro x p; simpa [g.left, g.right, v p] using (e (w x))
 intro x p
 simp[w, div_self d.ne', g.start, g.finish, j]

variable {r : ℝ} {P T : Set ℝ}

abbrev paramRange (r : ℝ) := Icc (0 : ℝ) r

def HomotopyOnStrip (U V : Set X) (f : ℝ→X) (r : ℝ) (P T : Set ℝ) : Prop :=
   ∃g : ℝ×ℝ→X, ContinuousOn g (interval×ˢparamRange r) ∧ MapsTo g (interval×ˢparamRange r) U ∧
    (∀t ∈ paramRange r, g (0, t) = f t) ∧ (∀x ∈ interval, ∀t ∈ P, g (x, t) = f t) ∧
    ∀t ∈ paramRange r, g (1, t) ∈ V ∨ (t ∉ T ∧ f t ∉ V)

lemma extend_over_gap (h : a < b)
   (c : ContinuousOn f (Icc a b))(m : MapsTo f (Icc a b) N)
   (p : JoinedIn V (f a) (f b))
   (l : V ⊆ N)(q : KillsLoops U N)(s : N ⊆ U)
   (d : a ∈ P)(e : b ∈ P)(u : Disjoint P (Ioo a b))
   (v : HomotopyOnStrip U V f r P T) : HomotopyOnStrip U V f r P (Ioo a b ∪ T) := by
 classical
 obtain ⟨g, w, z, z₀, z₁⟩ := fill_strip h q s c m p l
 obtain ⟨F, j, t, x₀, x₁, x₂⟩ := v
 let K := Prod.snd (α := ℝ) ⁻¹' Ioo a b
 have o : IsOpen K := isOpen_Ioo.preimage continuous_snd
 have n : closure K ⊆ Prod.snd ⁻¹' Icc a b :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self)
       (isClosed_Icc.preimage continuous_snd)

 refine ⟨K.piecewise g F,
    ContinuousOn.piecewise ?_ (w.mono fun _ v => ⟨v.1.1, n v.2⟩) (j.mono inter_subset_left), ?_, ?_, ?_, ?_⟩
 · rw [o.frontier_eq]
   rintro ⟨x, y⟩ ⟨⟨k, _⟩, b', k'⟩
   obtain rfl | rfl : y=a∨y=b :=by
     obtain ⟨u, v⟩ := n b'
     by_contra! t; exact k' ⟨lt_of_le_of_ne u (Ne.symm t.1), lt_of_le_of_ne v t.2⟩
   · exact (z₁ x k).1.trans (x₁ _ k _ d).symm
   exact (z₁ x k).2.trans (x₁ _ k _ e).symm
 · exact fun a b => by
      by_cases e : a ∈ K
      · rw[piecewise_eq_of_mem _ _ _ e]; exact z ⟨b.1, Ioo_subset_Icc_self e⟩
      rw[piecewise_eq_of_notMem _ _ _ e];exact t b
 · intro y y'
   by_cases r : (0, y) ∈ K
   · rw[piecewise_eq_of_mem _ _ _ r]; exact (z₀ _ (Ioo_subset_Icc_self r)).1
   rw[piecewise_eq_of_notMem _ _ _ r];exact x₀ y y'
 · intro x r t s
   rw[piecewise_eq_of_notMem _ _ _ (show (x, t) ∉ K from disjoint_left.mp u s)]
   exact x₁ _ r _ s

 intro y s
 by_cases a : (1, y) ∈ K
 · rw[piecewise_eq_of_mem _ _ _ a];exact Or.inl (z₀ _ (Ioo_subset_Icc_self a)).2
 rw[piecewise_eq_of_notMem _ _ _ a]
 exact (x₂ _ s).imp id fun m => ⟨fun r => m.1 (r.resolve_left a), m.2⟩

def gaps (P:Set ℝ):Set (ℝ×ℝ):={z|z.1<z.2∧z.1∈P ∧z.2∈P ∧Disjoint P (Ioo z.1 z.2)}

lemma covered_by_gaps (p : IsCompact P) (d : 0 ∈ P) (h : r ∈ P) :
   paramRange r\P⊆⋃z ∈ gaps P, Ioo z.1 z.2 := by
 rintro x ⟨⟨l, u⟩, n⟩
 obtain ⟨a, e, v⟩ := (p.inter_right (isClosed_Iic (a := x))).exists_isMaxOn ⟨0, d, l⟩
     (continuous_id (X := ℝ)).continuousOn
 obtain ⟨b, f, w⟩ := (p.inter_right (isClosed_Ici (a := x))).exists_isMinOn ⟨r, h, u⟩
     (continuous_id (X := ℝ)).continuousOn

 have s : a < x := lt_of_le_of_ne e.2 fun m => n (m ▸ e.1)
 have t : x < b := lt_of_le_of_ne f.2 fun m => n (m.symm ▸ f.1)
 refine mem_iUnion₂.mpr ⟨(a, b), ⟨s.trans t, e.1, f.1, disjoint_left.mpr ?_⟩, s, t⟩
 intro y y' z
 rcases le_total y x with q|q
 · exact z.1.not_ge (v ⟨y', q⟩)
 exact z.2.not_ge (w ⟨y', q⟩)

lemma extend_across_gaps (p : IsCompact P) (d : 0 ∈ P) (h : r ∈ P) (t : P ⊆ paramRange r)
   (q : KillsLoops U N)(s : N ⊆ U)
   (c : ContinuousOn f (paramRange r))(m : MapsTo f (paramRange r) N)
   (o : IsOpen V)(a : MapsTo f P V) (r' : V ⊆ N)(connected : ∀x ∈ P, ∀y ∈ P,
       JoinedIn V (f x) (f y)) :
  ∃F : ℝ×ℝ→X, ContinuousOn F (interval×ˢparamRange r) ∧ MapsTo F (interval×ˢparamRange r) U ∧
    (∀t ∈ paramRange r, F (0, t) = f t ∧ F (1, t) ∈ V) ∧ (∀x ∈ interval, ∀t ∈ P, F (x, t) =
        f t) := by
 have k : IsCompact (paramRange r\ (f ⁻¹' V)) := by
   apply isCompact_Icc.of_isClosed_subset
      (c.preimage_isClosed_of_isClosed isClosed_Icc o.isClosed_compl) inter_subset_left
 obtain ⟨S, y, b, e⟩ := k.elim_finite_subcover_image
    (b := gaps P) (c := fun i => Ioo i.1 i.2) (fun _ _ => isOpen_Ioo)
    (fun _ w => covered_by_gaps p d h ⟨w.1, mt (fun u => a u) w.2⟩)

 have u : HomotopyOnStrip U V f r P (⋃i ∈ S, Ioo i.1 i.2) := by
   clear e; induction S, b using Set.Finite.induction_on with
   | empty =>
     refine ⟨fun z => f z.2, c.comp continuous_snd.continuousOn (fun _ y => y.2),
         fun _ y => s (m y.2),
        fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => ?_⟩
     simp;exact em _
   | @insert i S _ _ ih=>
     obtain ⟨w, z₁, z₂, z₃⟩ := y (mem_insert i S)
     have l : Icc i.1 i.2 ⊆ paramRange r := Icc_subset_Icc (t z₁).1 (t z₂).2
     rw [biUnion_insert]
     exact extend_over_gap w (c.mono l) (m.mono_left l)
        (connected _ z₁ _ z₂) r' q s z₁ z₂ z₃ (ih ((subset_insert _ _).trans y))

 obtain ⟨F, c, m, l, r', z⟩ := u
 refine ⟨_, c, m, fun x p => ⟨l _ p, ?_⟩, r'⟩
 exact (z _ p).resolve_right fun u => u.1 (e ⟨p, u.2⟩)

def fold (x : ℝ) : ℝ := min x (2-x)

lemma fold_torusParam {x : ℝ} (u : x ∈ interval) : fold x = x := min_eq_left (by linarith[u.2])

lemma fold_mem {x : ℝ} (u : x ∈ paramRange 2) : fold x ∈ interval := by
 refine ⟨le_min u.1 (by linarith[u.2]), min_le_iff.mpr ?_⟩
 by_cases d : x ≤ 1;exact Or.inl d
 exact Or.inr (by linarith)

theorem exists_relative_extension [T2Space X][LocallyPathConnectedSpace X]
   {K : Set X}
   (q : KillsLoops U N)(s : N ⊆ U)
   (c : ContinuousOn f interval)(m : MapsTo f interval N)
   (o : IsOpen N)(v : IsOpen V)(e : K ⊆ N ∩ V)
   (j : IsCompact K)(b : IsPreconnected K)
   (h : f 0 ∈ K) :
   ∃ F : ℝ×ℝ→X, ContinuousOn F square ∧ MapsTo F square U ∧
      EqOn F (f ∘ Prod.snd) (fixedLocus (interval ∩ f ⁻¹' K)) ∧
      MapsTo F finalEdge V := by

 obtain ⟨W, g, l, d⟩ := joinedIn_nhds b (o.inter v) e
 let L := N ∩ V
 let f' := f ∘ fold
 have u : ContinuousOn f' (paramRange 2) := c.comp (by unfold fold;fun_prop) (fun _ t => fold_mem t)
 have a := u.preimage_isClosed_of_isClosed isClosed_Icc j.isClosed

 obtain ⟨G, z, n, w, y⟩ := extend_across_gaps
    (isCompact_Icc.of_isClosed_subset a inter_subset_left)
    (show _ by simpa [paramRange, f', fold]) (show _ by norm_num[paramRange, f', fold, h])
    inter_subset_left q s u (m.comp (fun x h => fold_mem h)) (o.inter v)
      (fun _ u => e u.2) inter_subset_left (fun _ u _ v => d _ (l u.2) _ (l v.2))
 have R : interval ⊆ paramRange 2 := Icc_subset_Icc le_rfl (by norm_num)
 refine ⟨G, z.mono (prod_mono_right R), n.mono_left (prod_mono_right R), ?_, ?_⟩
 · rintro ⟨x,t⟩ (⟨p,k⟩|⟨p,k⟩)
   · change x = 0 at p
     subst x;simpa [f', fold_torusParam k] using (w _ (R k)).1
   exact Eq.trans (y x p t ⟨R k.1, by simpa [f', fold_torusParam k.1] using k.2⟩)
     (by simp[f', fold_torusParam k.1])
 rintro ⟨x, t⟩ ⟨u, p⟩; obtain rfl : x = 1 := u
 exact (w t (R p)).2.2

end

end OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood

namespace OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Topology.EmbeddedArc Manifold.LocalDiffeomorphism
open scoped ContDiff unitInterval

variable {E : Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][Nontrivial E]
variable {U K N S T : Set E} {x y a : E} {f : ℝ→E}

structure ConnectedGraph(U N : Set E) (a : E) (K : Set E) : Prop where
  graph : ContractibleArcGraph U a K
  subset : K ⊆ N
  preconnected : IsPreconnected K

structure TrivialNeighborhood(U N : Set E) : Prop where
   killsLoops : KillsLoops U N
   subset : N ⊆ U
   isOpen : IsOpen N
   preconnected : IsPreconnected N

variable (w : TrivialNeighborhood U N)
include w
omit [Nontrivial E] in
lemma ConnectedGraph.join
    (r : ConnectedGraph U N a K)
    (c : IsRegular f)(s : MapsTo f interval N)(t : f 0 ∈ K) :
     ConnectedGraph U N a (K∪trace f) := by
 let P := interval ∩ f ⁻¹' K
 have p : IsCompact P := isCompact_Icc.of_isClosed_subset
    (c.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc r.graph.compact.isClosed) inter_subset_left
 have u : ContractibleArcGraph U a (K∪trace f) :=
   ContractibleArcGraph.attach P p inter_subset_left r.graph c
    (fun x m y => m.2 ⟨m.1, y⟩)
    (fun _ o e => exists_relative_extension w.killsLoops w.subset c.continuousOn s w.isOpen o (subset_inter r.subset e)
       r.graph.compact r.preconnected t)

 exact ⟨u, union_subset r.subset (mapsTo_iff_image_subset.mp s),
    r.preconnected.union _ t (mem_image_of_mem _ zero_mem_interval)
     (isPreconnected_Icc.image _ c.continuousOn)⟩

omit w [Nontrivial E] [FiniteDimensional ℝ E] in
lemma embedded_line (v : x ≠ y) : IsRegular (AffineMap.lineMap (k := ℝ) x y) := by
 refine ⟨fun _ _ => SmoothNear.of_contDiff ?_, fun r _ => ?_,
     (AffineMap.lineMap_injective _ v).injOn⟩
 · change ContDiff ℝ ∞ (fun x : ℝ => _)
   simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
   fun_prop
 change deriv (fun r : ℝ => _) _ ≠ 0
 simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
 rw[(((hasDerivAt_id' r).smul_const (y-x)).add_const _).deriv]
 rw[one_smul]
 exact sub_ne_zero.mpr v.symm

omit w in
abbrev ExtensibleAt(U N : Set E) (a : E) (x y : E) : Prop :=
   ∀(K), ConnectedGraph U N a K → x ∈ K→ ∃L, ConnectedGraph U N a L ∧ K ⊆ L ∧ y ∈ L

omit [Nontrivial E] in
lemma extensible_segment (h : MapsTo (AffineMap.lineMap (k := ℝ) x y) interval N) :
    ExtensibleAt U N a x y := by
 intro K r c
 by_cases e : x = y
 · subst y;exact ⟨K, r, .rfl, c⟩
 exact ⟨_, r.join w (embedded_line e) h (by simpa), subset_union_left, Or.inr
     ⟨_,show 1∈interval by norm_num[interval],AffineMap.lineMap_apply_one ..⟩⟩

omit [Nontrivial E] in
lemma ConnectedGraph.extends_to_point (r : ConnectedGraph U N a K) (e : y ∈ N) :
    ∃L, ConnectedGraph U N a L ∧ K ⊆ L ∧ y ∈ L := by
 have v (x) (c : x ∈ N) : ∀ᶠy in 𝓝[N] x, ExtensibleAt U N a x y ∧ ExtensibleAt U N a y x := by
    obtain ⟨δ, p, b⟩ := Metric.isOpen_iff.mp w.isOpen x c
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x p)]
       with y t using ⟨extensible_segment w (((convex_ball x δ).mapsTo_lineMap (mem_ball_self p) t).mono_right b),
           extensible_segment w (((convex_ball x δ).mapsTo_lineMap t (mem_ball_self p)).mono_right b)⟩

 exact w.preconnected.induction₂' (ExtensibleAt U N a) v
    (fun x y z _ _ _ u t K r m =>
      let ⟨L, f, c, k⟩ := u K r m
      let ⟨A, l, s, a⟩ := t L f k
      ⟨_, l, c.trans s, a⟩)
    (r.subset r.graph.base_mem) e _ r r.graph.base_mem

omit w

def Absorbs (U N S : Set E) : Prop :=
 ∀{a : E}{K}, ConnectedGraph U N a K → ∃L, ConnectedGraph U N a L ∧ K∪S ⊆ L

omit [Nontrivial E] in
lemma closedOverlapAnnulus_arc (w : TrivialNeighborhood U N) (c : IsRegular f)
    (v : MapsTo f interval N) :
    Absorbs U N (trace f) := by
 intro a K r
 obtain ⟨L, h, k, b⟩ := r.extends_to_point w (v zero_mem_interval)
 exact ⟨_, h.join w c v b, union_subset_union k .rfl⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma Absorbs.mono (t : Absorbs U N S) (q : T ⊆ S) : Absorbs U N T := by
 intro a k y;obtain ⟨L, h, b⟩ := t y
 exact ⟨_, h, (union_subset_union .rfl q).trans b⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma Absorbs.union (t : Absorbs U N S) (q : Absorbs U N T) : Absorbs U N (S∪T) := by
 intro a k y
 obtain ⟨L, h, b⟩ := t y
 obtain ⟨R, j, w⟩ := q h
 exact ⟨_, j, (union_assoc k S T) ▸ (union_subset_union b (Subset.rfl (s := T))).trans w⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma Absorbs.many {ι : Type} {L : Set ι} {S : ι→Set E}
    (f : L.Finite)(v : ∀i ∈ L, Absorbs U N (S i)) : Absorbs U N (⋃ i ∈ L, S i) := by
 induction L, f using Finite.induction_on with
 | empty =>
    intro a k y;exact ⟨k, y, by simp⟩
 | @insert i L _ _ ih =>
    rw [biUnion_insert];exact Absorbs.union (v i (mem_insert ..))
        (ih fun _ h => v _ (mem_insert_of_mem _ h))

/-- Subsets that can be included in a movable graph. -/
def Absorbable (S : Set E) : Prop :=
   ∀{U N : Set E}, TrivialNeighborhood U N→S ⊆ N→Absorbs U N S

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma Absorbable.union (h : Absorbable S) (d : Absorbable T) : Absorbable (S∪T) :=
  fun z k => Absorbs.union (h z (subset_union_left.trans k)) (d z (subset_union_right.trans k))

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma Absorbable.many {ι : Type}[Finite ι] {S : ι→Set E}
   (v : ∀i, Absorbable (S i)) : Absorbable (⋃i, S i) := fun k r =>
     by rw [←biUnion_univ]; exact Absorbs.many finite_univ (fun i _=>v i k ((subset_iUnion _ _).trans r))

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem Absorbable.exists_containing_graph (h : Absorbable S) (w : TrivialNeighborhood U N)
    (a : x ∈ N) (v : S ⊆ N) :
   ∃L, ContractibleArcGraph U x L ∧ S ⊆ L ∧ L ⊆ N := by
 obtain ⟨L, g, r⟩ :=
   h w v (ConnectedGraph.mk (.singleton (w.subset a)) (singleton_subset_iff.mpr a)
       isPreconnected_singleton)
 exact ⟨_, g.graph, subset_union_right.trans r, g.subset⟩

end

end OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood

namespace OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Topology.EmbeddedArc Manifold.LocalDiffeomorphism
open scoped ContDiff unitInterval

variable {E : Type}[NormedAddCommGroup E][NormedSpace ℝ E]
variable {U A S B L R : Set E}

/-- Move a set with support near the portion to be displaced. -/
structure CompressesTo(A S : Set E) : Prop where
 compact : IsCompact A
 compact_target : IsCompact S
 subset : S ⊆ A
 compress {O W : Set E} (o : IsOpen O) (w : IsOpen W) (h : S ⊆ W) (j : A\S ⊆ O) :
   ∃q : AmbientDiffeo E, q.SupportedIn O ∧ MapsTo q A W

lemma CompressesTo.refl (k : IsCompact A) : CompressesTo A A :=
 ⟨k, k, .rfl, fun _ _ h _ => ⟨_, AmbientDiffeo.supportedIn_refl, h⟩⟩

lemma CompressesTo.second (a : CompressesTo A L) (b : CompressesTo B R)
   (S : Set E)(s : IsCompact S)(p : S ⊆ L)
   (e : A∩B ⊆ L)
   (l : L ⊆ S ∪ B)
   (v : S∩B ⊆ R) :
    CompressesTo (A∪B) (S∪R) := by
 refine ⟨a.compact.union b.compact, s.union b.compact_target, union_subset_union
     (p.trans a.subset) b.subset, ?_⟩
 intro O W o w h j

 have u : B\R ⊆ O\S := fun x d =>
    let k : x ∉ S := fun r => d.2 (v ⟨r, d.1⟩)
    ⟨j ⟨Or.inr d.1, fun h => d.2 (h.resolve_left k)⟩, k⟩
 obtain ⟨z, y, f⟩ := b.compress (o.sdiff s.isClosed) w (subset_union_right.trans h) u
 have m : L ⊆ z ⁻¹' W := l.trans (union_subset
     (fun x t => show z x ∈ W by rw[y.fixes_compl _ (fun h => h.2 t)]; exact h (Or.inl t))
     f)
 have d : A\L ⊆ O\B := fun x r =>
    let t : x ∉ B := fun g => r.2 (e ⟨r.1, g⟩)
    ⟨j ⟨Or.inl r.1, fun h => r.2 (p (h.resolve_right (mt (fun e => b.subset e) t)))⟩, t⟩
 obtain ⟨g, n, k⟩ := a.compress (o.sdiff b.compact.isClosed) (w.preimage z.toHomeo.continuous) m d
 refine ⟨_, (n.mono sdiff_subset).trans (y.mono sdiff_subset), MapsTo.union k
     (fun x j=>show z (g x)∈W by rw[n.fixes_compl _ (fun h=>h.2 j)]; exact f j) ⟩

lemma CompressesTo.union (a : CompressesTo A L) (b : CompressesTo B R) (e : A∩B ⊆ L) (f : A∩B ⊆ R) :
   CompressesTo (A∪B) (L∪R) :=
   a.second b L a.compact_target .rfl e subset_union_left
     ((inter_subset_inter_left _ a.subset).trans f)

lemma CompressesTo.many {ι : Type}[Finite ι] {S T : ι→Set E}
   (a : ∀i, CompressesTo (S i) (T i))
   (d : ∀i j, i ≠ j→S i∩S j ⊆ T i) :
    CompressesTo (⋃i, S i) (⋃i, T i) := by
 suffices q:∀F:Set ι,F.Finite→CompressesTo (⋃i∈F,S i) (⋃i∈F,T i) by simpa using q univ finite_univ
 intro F f;induction F, f using Finite.induction_on with
 | empty=>simpa using CompressesTo.refl (isCompact_empty (X:=E))
 | @insert i F u _ w=>
   rw[biUnion_insert, biUnion_insert]
   apply (a i).union w
   · intro x k
     obtain ⟨j, s, v⟩ := mem_iUnion₂.mp k.2
     exact d i j (fun x => u (x ▸ s)) ⟨k.1, v⟩
   intro x k
   obtain ⟨j, s, v⟩ := mem_iUnion₂.mp k.2
   exact mem_iUnion₂.mpr ⟨j, s, d j i (fun x => u (x ▸ s)) ⟨v, k.1⟩⟩

theorem thickens_trivial_region [FiniteDimensional ℝ E][Nontrivial E]
    (p : CompressesTo A S)(b : Absorbable S)
    (h : KillsNearbyLoops U A) (n : IsConnected A) : HasArcSpine U A := by
   obtain ⟨W, o, t, v, q⟩ := h
   refine ⟨p.compact, t.trans v, ?_⟩
   intro V m k
   obtain ⟨x, a⟩ := n.1
   have y := n.2.subset_connectedComponentIn a (subset_inter t k)
   have l : TrivialNeighborhood U (connectedComponentIn (W ∩ V) x) :=
      ⟨q.mono .rfl ((connectedComponentIn_subset _ _).trans inter_subset_left),
        (connectedComponentIn_subset _ _).trans (inter_subset_left.trans v),
        (o.inter m).connectedComponentIn, isPreconnected_connectedComponentIn⟩
   obtain ⟨L, c, z, s⟩ := b.exists_containing_graph l (y a) (p.subset.trans y)
   exact ⟨_, _, c, s.trans ((connectedComponentIn_subset _ _).trans inter_subset_right),
      fun _ w h => p.compress m w (z.trans h) (sdiff_subset.trans k)⟩

end

end OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood

namespace OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Topology.EmbeddedArc Manifold.LocalDiffeomorphism
open scoped ContDiff unitInterval

variable {E : Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
variable {f : ℝ→E} {x : ℝ}

lemma deriv_ne_zero (a : ImmersionAt f x) : SmoothNear f x ∧ deriv f x ≠ 0 := by
 obtain ⟨g, h, j, u⟩ := a.smoothLeftInverseAt
 have m : SmoothNear f x := smoothAt_euclidean_iff.mp h
 have r : SmoothNear g (f x) := smoothAt_euclidean_iff.mp j
 have d := (r.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    (m.contDiffAt.differentiableAt (by simp)).hasDerivAt

 refine ⟨m, fun v => ?_⟩
 have e := d.deriv
 rw[u.deriv_eq, v, map_zero, deriv_id] at e
 exact one_ne_zero e

variable {U N : Set E} {t a b : ℝ}
variable {W : Set ℝ}

variable [Nontrivial E]

omit [Nontrivial E] in
lemma Absorbs.locally_absorbs_image
    (q : TrivialNeighborhood U N)
    {S : Set ℝ} (o : IsOpen S)(v : t ∈ S)
    (p : InjectiveImmersionOn f S)(n : MapsTo f S N) :
    ∃V∈𝓝 t, Absorbs U N (f '' V) := by
 obtain ⟨δ, d, e⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds v)
 let a := t-δ; let b := t+δ
 have l : a < t := sub_lt_self _ d
 have r : t < b := lt_add_of_pos_right _ d
 let h := (AffineMap.lineMap (k := ℝ) a b)
 have ha := l.trans r
 have k : h '' interval = closedBall t δ := by
   rw[Real.closedBall_eq_Icc, ← segment_eq_Icc ha.le]
   exact (segment_eq_image_lineMap ℝ a b).symm
 have u : MapsTo h interval S := image_subset_iff.mp (k ▸ e)
 have jr : Topology.EmbeddedArc.IsRegular ⇑h := embedded_line ha.ne

 have w x m := deriv_ne_zero (p.immersionAt _ (u (x := x) m))
 have c : IsRegular (f ∘ h) := by
    refine ⟨fun x m => (jr.smoothNear _ m).comp (w x m).1, ?_, p.inj.comp jr.injOn u⟩
    intro x j
    rw[deriv.scomp, smul_ne_zero_iff]
    exact ⟨jr.deriv_ne_zero x j, (w x j).2⟩
    · exact (w x j).1.contDiffAt.differentiableAt (by simp)
    exact (jr.smoothNear x j).contDiffAt.differentiableAt (by simp)
 exact ⟨_, k ▸ closedBall_mem_nhds t d, show Absorbs U N (f '' (h '' interval)) by
     rw [←image_comp];exact closedOverlapAnnulus_arc q c (n.comp u)⟩

def LocallyImmersed (f : ℝ→E) (W : Set ℝ) :=
  ∀x ∈ W, ∃g, ImmersionAt g x ∧ f=ᶠ[𝓝[W]x]g

omit [Nontrivial E] in
theorem absorbable_image (k : IsCompact W) (h : LocallyImmersed f W) : Absorbable (f '' W) := by
 intro U N q t
 have r(x : W) : ∃V∈𝓝 x.val, Absorbs U N (f '' (W ∩ V)) := by
    obtain ⟨g, b, e⟩ := h x x.prop
    have u : g⁻¹' N∈𝓝 x.val :=
      (b.smoothAt.cont.eventually (q.isOpen.eventually_mem (show g x.val ∈ N from
        t ⟨_, x.prop, e.eq_of_nhdsWithin x.prop⟩)))
    obtain ⟨L, l, m, p⟩ := b.singleton.exists_open_extension isCompact_singleton
    have z := l.inter (isOpen_interior (s := g⁻¹' N))
    obtain ⟨S, v, d⟩ :=
      Absorbs.locally_absorbs_image q z ⟨m rfl, mem_interior_iff_mem_nhds.mpr u⟩
        (p.mono inter_subset_left)
         (inter_subset_right.trans interior_subset)
    obtain ⟨Y, y, w⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp e
    refine ⟨S∩Y, inter_mem v y, d.mono ?_⟩
    rintro _ ⟨x, h, rfl⟩
    exact ⟨_, h.2.1, (w ⟨h.2.2, h.1⟩).symm⟩

 choose V y z using r
 obtain ⟨B, b⟩ := k.elim_finite_subcover (interior ∘ V)
     (fun _ => isOpen_interior)
     (fun x h => mem_iUnion.mpr ⟨⟨_, h⟩, mem_interior_iff_mem_nhds.mpr (y ⟨_, h⟩)⟩)
 apply Absorbs.mono (Absorbs.many B.finite_toSet (fun i _ => z i))
 rintro _ ⟨x, h, rfl⟩
 obtain ⟨i, t, v⟩ := mem_iUnion₂.mp (b h)
 exact mem_iUnion₂.mpr ⟨i, t, x, ⟨h, interior_subset v⟩, rfl⟩

end

end OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood
