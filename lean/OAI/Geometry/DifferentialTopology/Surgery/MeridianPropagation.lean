import OAI.Geometry.DifferentialTopology.Surgery.BranchPropagation

/-!
Propagate triviality of meridians along regular sheets, across branching points and off finite
exceptional sets.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

lemma regularAt_complexMk (t : RealPlane) : RegularAt Complex.equivRealProdCLM.symm t :=
  SmoothInverseAt.regularAt (g := Complex.equivRealProdCLM)
   ⟨⟨SmoothAt.lin Complex.equivRealProdCLM.symm.toContinuousLinearMap _,
       SmoothAt.lin Complex.equivRealProdCLM.toContinuousLinearMap _, Eventually.of_forall (by simp)⟩,
       Eventually.of_forall (fun _ => ContinuousLinearEquiv.symm_apply_apply ..)⟩

variable {A U V W B L : Set ComplexPlanePair} {x : ComplexPlanePair}

lemma RegularSheetAt.exists_complementPatch
    (s : RegularSheetAt W x)
    (a : A∈𝓝 x)(l : L∈𝓝 x) :
    ∃M, x ∈ M ∧ IsNormalPatch (A\W) M ∧ M ⊆ L := by

 obtain ⟨f, ⟨z, _⟩, rfl, t, rfl, e⟩ := s
 let y : RealPlane := Complex.equivRealProdCLM z
 let j := Prod.map Complex.equivRealProdCLM.symm Complex.equivRealProdCLM.symm
 have w : j (y, 0) = (z, 0) := Prod.ext (ContinuousLinearEquiv.symm_apply_apply ..) (map_zero _)
 have r : RegularAt j (y, 0) := (regularAt_complexMk _).prodMap (regularAt_complexMk _)
 have v := r.compWith (w.symm ▸ t)
 have m : ∀ᶠq in 𝓝 (y, 0), (f∘j) q ∉ A\W ↔ q.2 = 0 := by
    filter_upwards[r.smoothAt.cont.eventually (w.symm ▸ e),
       v.smoothAt.cont.eventually (show ∀ᶠp in 𝓝 (f (j (y, 0))), p ∈ A from congrArg f w ▸ a)] with q t h
    exact ((not_congr (and_iff_right h)).trans not_not).trans
       (t.trans <| map_eq_zero_iff _ Complex.equivRealProdCLM.symm.injective)
 obtain ⟨C, D, u, k, b⟩ :=
   normalDiskChart_of_chart v m ((congrArg f w).symm ▸ l : L∈𝓝 (f (j (y, 0))))
 exact ⟨patchImage (f∘j) C D, ⟨(y, 0), ⟨mem_of_mem_nhds u, k.zero_mem⟩, congrArg f w⟩,
     k.isNormalPatch, b⟩

lemma RegularSheetAt.exists_localWall (s : RegularSheetAt W x) (a : A∈𝓝 x) :
    HasNormalPatch (A\W) x := by
  obtain ⟨_, m, w, -⟩ := s.exists_complementPatch a a
  exact ⟨_, m, w⟩

def TrivialMeridiansAt (A W : Set ComplexPlanePair) (x : ComplexPlanePair) : Prop :=
    RegularSheetAt W x ∧ x ∈ A ∧
    ∀{D : Type}[Group D]{H : (Time→ComplexPlanePair)→D}, PathCharacter (A\W) H→ LocallyTrivial
      (A\W) H x

lemma TrivialMeridiansAt.exists_trivial_nhds (g : TrivialMeridiansAt A W x) (o : IsOpen A)
    (u : IsOpen (A\W)) :
    ∃N∈𝓝 x, KillsNearbyLoops (A\W) (N\W) := by
 obtain ⟨M, p, l, v⟩ := g.1.exists_complementPatch (o.mem_nhds g.2.1) (o.mem_nhds g.2.1)
 refine ⟨M, l.isOpen.mem_nhds p, A\W∩M, u.inter l.isOpen,
    fun _ y => ⟨⟨v y.1, y.2⟩, y.1⟩, inter_subset_left, ?_⟩
 intro _ _ _ h
 exact l.trivialOnLoops h p (fun n => n.2 g.1.mem) (g.2.2 h)

variable {D : Type}[Group D] {H : (Time→ComplexPlanePair)→D}

lemma LocallyTrivial.mono (t : LocallyTrivial U H x) (s : A ⊆ U) : LocallyTrivial A H x := by
 obtain ⟨a, n, h⟩ := t
 exact ⟨a, n, fun i => h (i.mono (inter_subset_inter_left _ s))⟩

lemma TrivialMeridiansAt.propagate
    (o : IsOpen A)
    (c : IsPreconnected V)(v : V ⊆ A∩regularSheetLocus W)
    (t : x ∈ V)(g : TrivialMeridiansAt A W x) :
    ∀y ∈ V, TrivialMeridiansAt A W y := by
 intro y m
 exact ⟨(v m).2, (v m).1, fun h =>
    locallyTrivial_along c (fun z u => ⟨RegularSheetAt.exists_localWall (v u).2 (o.mem_nhds (v u).1),
     fun j => j.2 (regularLocus_subset (v u).2)⟩) h t (g.2.2 h) _ m⟩

lemma thinComplement_regularLocus
    (o : IsOpen A)(v : IsOpen (A\W))
    (d : SmoothDimLE 1 ((A∩W)\regularSheetLocus W)) :
    ThinComplement (A\W) A (regularSheetLocus W) := by
 refine ⟨v, o, sdiff_subset, ?_, 1, d.subset (by grind), ?_⟩
 · intro y n a
   obtain ⟨m, z, b⟩ := RegularSheetAt.exists_localWall a (o.mem_nhds n.1)
   exact b.normalCoordinate z (fun j => j.2 (regularLocus_subset a))
 intro _ _
 rw[complexPlanePair_localDim];decide

lemma boundsIn_of_meridians (o : IsOpen A) (v : IsOpen (A\W))
    (d : SmoothDimLE 1 ((A∩W)\regularSheetLocus W))
    (g : ∀x ∈ A∩regularSheetLocus W, TrivialMeridiansAt A W x) :
    PreservesFillings (A\W) A := by
 refine ⟨sdiff_subset, fun f m a => ⟨m, fun _ h => mem_singleton_iff.mp
    (null_loop_transport_mem h (thinComplement_regularLocus o v d) multiplicative_one ?_ m.circleParam rfl (by simp [circleLoop]) a.trivialTransport)⟩⟩
 intro f z n w
 obtain ⟨_, q⟩ := w.exists_normal
 have y := (g _ ⟨n.2, n.1⟩).2.2 h
 exact (y.eventually_meridian_eq_one w.smoothAt w.isolated).mono fun _ e _ _=>by simp[e]

lemma killsLoops_of_meridians
    (u : IsOpen (A\W)) {M : Set ComplexPlanePair}
    (n : IsOpen M)(l : M ⊆ A)(q : KillsLoops M M)
    (g : ∀x ∈ M∩W, TrivialMeridiansAt A W x) :
   KillsLoops (A\W) (M\W) := by
 intro D _ H h
 have v:IsOpen (M\W):=by rw[show M\W=M∩(A\W) by grind]; exact n.inter u
 have d : SmoothDimLE 1 ((M∩W)\regularSheetLocus W) :=
   SmoothDimLE.empty.subset (fun _ y => (y.2 (g _ y.1).1).elim)
 intro p; exact trivialOnLoops_of_meridians (h.mono (sdiff_subset_sdiff_left l)) (thinComplement_regularLocus n v d) q
    (fun _ m t => LocallyTrivial.mono ((g _ ⟨m.1, regularLocus_subset t⟩).2.2 h) (sdiff_subset_sdiff_left l))

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {N K : Set ComplexPlanePair} {z : ComplexPlanePair} {χ : ChartMap}

lemma killsLoops_of_starConvex (s : InjectiveRegularOn χ K) (g : IsOpen K) (x : z ∈ K)
    (t : StarConvex ℝ z K) :
   KillsLoops (χ '' K) (χ '' K) := by
 obtain ⟨e, rfl, rfl⟩ := s.exists_partialHomeomorph g
 rw[e.image_source_eq_target]
 intro _ _ _ h p i l
 rw[←show ↑e ∘ (↑e.symm ∘ p) = p from funext fun t => e.right_inv (i.mem t)]
 exact h.homotopy_invariance ((homotopicOn_of_starConvex t).swap.compWith e.continuousOn e.mapsTo)
      (i.comp_right e.symm.continuousOn e.symm.mapsTo) (congr_arg e.symm l) (h.const _ (e.mapsTo x))

/-- Closure of the third sheet at a branch. -/
def closedPage:Set ComplexPlanePair:= {z|z.1.im=0 ∧ z.2.im=0 ∧ 0≤z.2.re}

lemma isClosed_page : IsClosed closedPage :=
   ((isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const (show Continuous (fun z:ComplexPlanePair=>z.2.re) from by fun_prop))))

lemma starConvex_diff_closedPage {K : Set ComplexPlanePair} (n : K ∈ 𝓝 0) (v : Convex ℝ K) :
    ∃x ∈ K\closedPage, StarConvex ℝ x (K\closedPage) := by
 let L (r : ℝ) : ComplexPlanePair := (0, -↑r)
 have e : Tendsto L (𝓝[>] 0) (𝓝 0) := by
   simpa[L, show (0, 0) = (0 : ComplexPlanePair) from rfl] using ((show Continuous L from by unfold L;fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
 obtain ⟨r, m, h⟩ := ((show ∀ᶠr in 𝓝[>]0, L r ∈ K from e n).and self_mem_nhdsWithin).exists
 have p : r > 0 := h
 have t : L r ∉ closedPage := fun h => by
   have := h.2.2
   simp[L, p.not_ge] at this
 refine ⟨_, ⟨m, t⟩, fun y j a b w q u => ⟨v m j.1 w q u, ?_⟩⟩
 by_cases k : b = 0
 · have :a=1:=by linarith
   rwa [k, this, one_smul, zero_smul, add_zero]
 have b' := lt_of_le_of_ne q (Ne.symm k)
 intro i
 apply j.2
 obtain ⟨l, z, d⟩ := i
 simp [L] at l z d
 constructor
 · exact l.resolve_left k
 exact ⟨z.resolve_left k, by nlinarith⟩

variable {W A : Set ComplexPlanePair}

lemma meridians_trivial_near_branch
    (u : IsOpen (A\W))
    (c : A∈𝓝 (χ 0))
    (a : RegularAt χ 0)
    (e : ∀ᶠz in 𝓝 0, z ∈ closedPage→χ z ∈ W)
    (h : ∀ᶠz in 𝓝 0, z ∉ closedPage→χ z ∈ W→TrivialMeridiansAt A W (χ z)) :
     ∀ᶠz in 𝓝 (χ 0), z ∈ regularSheetLocus W→ TrivialMeridiansAt A W z := by
  obtain ⟨P, n, i⟩ := a.toImmersionAt.inj
  obtain ⟨r, p, w⟩ := Metric.mem_nhds_iff.mp ((show ∀ᶠz in 𝓝 0, z ∈ P from n).and
     (a.eventually.and ((a.smoothAt.cont.eventually (p := fun z => z ∈ A) c).and (e.and h))))
  let C := ball (0 : ComplexPlanePair) r
  have s : InjectiveRegularOn χ C := ⟨fun _ y => (w y).2.1, i.mono (fun _ m => (w m).1)⟩
  obtain ⟨x, m, j⟩ :=
    starConvex_diff_closedPage (ball_mem_nhds _ p) (convex_ball (0 : ComplexPlanePair) _)
  let L := χ '' (C\closedPage)
  have o := isOpen_ball (x := (0 : ComplexPlanePair)) (ε := r) |>.sdiff isClosed_page
  have g : IsOpen L := by
    obtain ⟨v, t, d⟩ := (s.mono sdiff_subset).exists_partialHomeomorph o
    unfold L; rw[←d, ←t, v.image_source_eq_target];exact v.open_target

  have f : KillsLoops (A\W) (L\W) := killsLoops_of_meridians u g (image_subset_iff.mpr fun _ h =>
    (w h.1).2.2.1) (killsLoops_of_starConvex (s.mono sdiff_subset) o m j) (by
      rintro _ ⟨⟨z, q, rfl⟩, d⟩
      exact (w q.1).2.2.2.2 q.2 d)
  let H := χ '' C
  have b : IsOpen H := by
    obtain ⟨v, t, d⟩ := s.exists_partialHomeomorph isOpen_ball
    unfold H; rw[←d, ←t, v.image_source_eq_target];exact v.open_target
  have r : (A\W)∩H ⊆ L\W := by
    rintro _ ⟨t, z, m, rfl⟩
    exact ⟨⟨_, ⟨m, fun h => t.2 ((w m).2.2.2.1 h)⟩, rfl⟩, t.2⟩
  filter_upwards[b.eventually_mem (mem_image_of_mem χ (mem_ball_self p)), c] with z m a h
  exact ⟨h, a, fun j => ⟨_, b.mem_nhds m, fun i => f _ j (i.mono r)⟩⟩

lemma BranchChart.first (e:BranchChart W χ) :
    ∀ᶠz in 𝓝 0, z ∈ openPlane→RegularSheetAt W (χ z) := by
  filter_upwards[e.regularAt.eventually, eventually_eventually_nhds.mpr e.local_eq] with z a l t
  refine ⟨_, _, rfl, a, t.1, ?_⟩
  have c:ContinuousAt (fun z:ComplexPlanePair=>z.1.im) z:=by fun_prop
  filter_upwards[l, c.eventually_ne t.2] with y q r
  exact q.trans (or_iff_left (fun h => r h.1))

lemma BranchChart.regularAt_off_axis (e : BranchChart W χ) :
    ∀ᶠz in 𝓝 0, z ∈ thirdPage→RegularSheetAt W (χ z) := by
  let j(u : ComplexPlanePair) : ComplexPlanePair :=
    (complexMk u.1.re u.2.re, complexMk u.1.im u.2.im)
  have c(u):SmoothAt j u:=by unfold j;fun_prop
  have swap(u) : j (j u) = u := Prod.ext (by simp[j, complexMk_pair]) (by simp[j, complexMk_pair])
  have p(u) : RegularAt j u :=
    SmoothLeftInverseAt.immersionAt (f := j) (g := j) ⟨c u, c _,
        Eventually.of_forall swap⟩ |>.regular_of_dim (by simp)
  filter_upwards[e.regularAt.eventually, eventually_eventually_nhds.mpr e.local_eq] with z a l t
  refine ⟨χ∘j, j z, congr_arg χ (swap z), (p _).compWith (swap z ▸ a), by simp[j, t.1, t.2.1], ?_⟩
  have h:ContinuousAt (fun q:ComplexPlanePair=>q.1.im) (j z):=by fun_prop
  filter_upwards [(c _).cont.eventually ((swap z).symm ▸ l), h.tendsto (Ioi_mem_nhds t.2.2)]
       with y r g
  change 0 < y.1.im at g
  refine r.trans ⟨?_, fun v => Or.inr (by simp [thirdPage, j, v, g])⟩
  rintro (u | ⟨u,v,_⟩)
  · exact ((g).ne' <| congr_arg Complex.re (show (j y).2=0 from u)).elim
  exact Complex.ext u v

lemma closedPage_subset : closedPage ⊆ sheets := by
 rintro z ⟨u, v, t⟩
 rcases t.eq_or_lt with t|t
 · exact Or.inl (Complex.ext t.symm v)
 exact Or.inr ⟨u, v, t⟩

lemma sheets_diff_page : sheets\closedPage ⊆ openPlane := by
 rintro z ⟨m, k⟩
 rcases m with t|⟨q,w,t⟩
 · exact ⟨t, fun l => k ⟨l, congr_arg Complex.im t, le_of_eq (congr_arg Complex.re t).symm⟩⟩
 exact (k ⟨q, w, t.le⟩).elim

lemma BranchChart.propagates
    (a : BranchChart W χ)
    (v : A∈𝓝 (χ 0))
    (u : IsOpen (A\W))
    (h : ∀ᶠz in 𝓝 0, z ∈ openPlane → TrivialMeridiansAt A W (χ z)) :
     ∀ᶠz in 𝓝 0, z ∈ thirdPage→ TrivialMeridiansAt A W (χ z) := by
 have k := meridians_trivial_near_branch u v a.regularAt
     (a.local_eq.mono fun _ r t => r.mpr (closedPage_subset t))
     (h.mp (a.local_eq.mono fun _ r d m n=>d <| sheets_diff_page ⟨r.mp n,m⟩))
 exact a.regularAt_off_axis.mp ((a.regularAt.smoothAt.cont.eventually k).mono fun _ g j x => g
     (j x))

lemma frequently_thirdPage : ∃ᶠz in 𝓝 0, z ∈ thirdPage := by
 let L (r : ℝ) : ComplexPlanePair := (0,↑r)
 have e : Tendsto L (𝓝[>] 0) (𝓝 0) := by
   simpa[L, show (0, 0) = (0 : ComplexPlanePair) from rfl] using ((show Continuous L from by unfold L;fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
 exact e.frequently (((show ∀ᶠr in 𝓝[>]0, (0 : ℝ) < r from self_mem_nhdsWithin).mono
    fun _ i => (show L _ ∈ thirdPage from ⟨rfl, rfl, i⟩)).frequently)

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Propagate triviality of meridians. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {A W V : Set ComplexPlanePair}

def trivialMeridianLocus (A W:Set ComplexPlanePair):Set ComplexPlanePair:={x|TrivialMeridiansAt A W x}

lemma propagates_trivialMeridianLocus (o : IsOpen A) (u : IsOpen (A\W)) (l : W ⊆ A) :
    PropagatesAcrossBranches W (trivialMeridianLocus A W) := by
 refine ⟨fun _ x => x.1, ?_, ?_⟩
 · intro x d
   obtain ⟨M, m, w⟩ := RegularSheetAt.exists_localWall d (o.mem_nhds (l (regularLocus_subset d)))
   filter_upwards[w.isOpen.eventually_mem m] with y e v
   have f : x ∉ A\W := fun i => i.2 (regularLocus_subset d)
   have g : y ∉ A\W := fun i => i.2 (regularLocus_subset v)
   exact ⟨fun a=>⟨v,l (regularLocus_subset v),fun h=> (w.trivial_iff h e g).mpr <|
      (w.trivial_iff h m f).mp (a.2.2 h)⟩,
      fun a=>⟨d,l (regularLocus_subset d),fun h=>(w.trivial_iff h m f).mpr <|
        (w.trivial_iff h e g).mp (a.2.2 h)⟩⟩
 intro χ a h
 have n:=a.propagates (o.mem_nhds (l (a.local_eq.self_of_nhds.mpr <| Or.inl rfl))) u h
 exact (frequently_thirdPage.and_eventually n).mono fun _ i => ⟨i.1, i.2 i.1⟩

namespace GropeFamily
variable {I : Type} {G : GropeFamily I V}

lemma Propagation.preservesFillings
    (b : Propagation G W)(o : IsOpen A)(u : IsOpen (A\W))(l : W ⊆ A)
    (g : ∀i, (trivialMeridianLocus A W∩(G i).collar.openCollar).Nonempty) :
    PreservesFillings (A\W) A := by
  have h := b.eq_regularLocus (propagates_trivialMeridianLocus o u l) g
  refine boundsIn_of_meridians o u ?_ (fun _ x => h.symm ▸ x.2 : ∀x ∈ A∩regularSheetLocus W,
      x ∈ trivialMeridianLocus A W)
  rw[←h]
  exact (b.propagates (propagates_trivialMeridianLocus o u l) g).subset
    (sdiff_subset_sdiff_left inter_subset_right)

lemma propagates_near_loop {g : FramedLoop}
   (l:CollarGerm g W {z|1≤‖z‖})(r:g.image⊆A)
   (o : IsOpen A)(u : IsOpen (A\W)) :
    ∃t : UnitCircle, ∀ᶠx in 𝓝 (g.circle t), x ∈ regularSheetLocus W→TrivialMeridiansAt A W x := by
 let χ := branchCoords∘(fun x : ComplexPlanePair => -x)
 have c : RegularAt χ 0 :=
   (RegularAt.lin (ContinuousLinearEquiv.neg ℝ) (0 : ComplexPlanePair)).compWith
      (show RegularAt branchCoords (- (0 : ComplexPlanePair)) from by simpa using branchCoords_regularAt)
 have z:χ 0=rootParam circleMidpoint:=by simp [χ]
 have a : RegularAt (g.chart∘χ) 0 := c.compWith (g.regular.regularAt _ (z ▸ rootParam_rootCircle _))
 have q : ∀ᶠy in 𝓝 0, (g.chart ∘ χ) y ∈ W ↔ y ∈ closedPage := by
   have h:ContinuousAt (fun z:ComplexPlanePair=>1-(-z).2.re) 0:=by fun_prop
   filter_upwards[c.smoothAt.cont.eventually <| l _ (z ▸ rootParam_rootCircle _),
      h.tendsto (Ioi_mem_nhds (a:=0) (by simp))] with y d t
   rw[comp_apply, d]
   simp only [zeroSection, mem_prod, χ, comp_apply, mem_ofPred_eq, branchCoords_norm
       (show 0 < 1-(-y).2.re from t),
      show (branchCoords (-y)).2 = complexMk (-y).1.im (-y).2.im from rfl]
   simp [closedPage, Complex.ext_iff, and_comm, and_assoc]
 have e : (g.chart ∘ χ) 0 = g.circle circleMidpoint := congr_arg g.chart z
 exact ⟨circleMidpoint, e ▸ meridians_trivial_near_branch u
     (o.mem_nhds (r (e ▸ g.circle_mem circleMidpoint))) a
   (q.mono fun _ t => t.mpr)
   (q.mono fun _ t n h => (n (t.mp h)).elim)⟩

lemma Disjoint.preservesFillings_of_leaves [Finite I] (b : G.Disjoint) (o : IsOpen A)
    (u : IsOpen (A\G.support)) (v : G.support ⊆ A)
    (l : ∀i, (G i).grope.HasStages []) :
   PreservesFillings (A\G.support) A := by
 apply b.propagation.preservesFillings o u v
 intro i
 have h:CollarGerm (G i).collar.root G.support {z|1≤‖z‖}:= (G i).collar.agrees.coincide fun x m=> by
   have t:(G i).grope.support=(G i).collar.root.image:=calc
       _ = (G i).grope.root.image := by rw[Grope.eq_leaf (l i)];rfl
       _ = _ := (G i).root_agrees.Z_eq
   have r := (b.propagationData.agrees_near_collar i _ ((G i).collar.contains m))
   rw[t, union_eq_self_of_subset_right (G i).collar.contains] at r; exact r
 obtain ⟨t, w⟩ := propagates_near_loop h
    (((G i).collar.contains.trans (G i).collar_subset |>.trans (G.grope_subset i)).trans v) o u
 obtain ⟨x, m, v⟩ := (((G i).collar.outer t).and_eventually w).exists
 exact ⟨x, v (b.propagation.collars_regular i m), m⟩

end GropeFamily

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

lemma TrivialTransport.compact {X : Type}[TopologicalSpace X] {U : Set X} {p : Time→X}
    (m : ContinuousInto p U)(l : p 1 = p 0)(d : TrivialTransport U p) :
    ∃K, IsCompact K ∧ K ⊆ U ∧ TrivialTransport K p := by
 obtain ⟨f, c, rfl⟩ := factor_loop_through_circle m.continuous l
 have b : BoundsIn U (f ∘ sphereIsometry realCircleIsometry) := by
    refine ⟨⟨c.comp (continuous_iff_continuousAt.mpr fun _ => (smoothAt_sphereIsometry _ _).cont),
          ?_⟩, d⟩
    intro t
    obtain ⟨_, rfl⟩ := paramLoop_surj t
    exact m.mem _
 obtain ⟨_, k, u, a⟩ := b.compact
 exact ⟨_, k, u, a.trivialTransport⟩

variable {V W A K U : Set ComplexPlanePair} {x : ComplexPlanePair}

structure MeridianFilling (V W : Set ComplexPlanePair) (x : ComplexPlanePair)
    (K : Set ComplexPlanePair) :
    Prop where
 regular : RegularSheetAt W x
 mem : x ∈ K
 compact : IsCompact K
 killsNearbyLoops : KillsNearbyLoops V K
 meets : K∩W ⊆ {x}
 killsLocalLoops : KillsLocalLoops W K x

lemma trivialMeridiansAt_protectedMeridian (g : TrivialMeridiansAt A W x) (o : IsOpen A)
  {N : Set ComplexPlanePair}(n : N∈𝓝 x) :
   ∃μ S p, ProtectedMeridian (A\W) μ x S p ∧ NormalCoordinate (A\W) μ x ∧ S ⊆ N∩A ∧
     TrivialTransport (A\W) p := by
 obtain ⟨M, y, t, s⟩ :=
   g.1.exists_complementPatch (o.mem_nhds g.2.1) (inter_mem n (o.mem_nhds g.2.1))
 have a : x ∉ A\W := fun h => h.2 g.1.mem
 obtain ⟨μ, b⟩ := t.normalCoordinate y a
 obtain ⟨_, _, l, d⟩ := b.protectedMeridian (complexPlanePair_localDim x) (t.isOpen.mem_nhds y)
 exact ⟨_, _, _, l, b, d.trans s,
   fun _ h => t.trivialOnLoops h y a (g.2.2 h) (l.supported.mono (inter_subset_inter_right _ d)) l.loop.symm⟩

lemma KillsLocalLoops.of_inter {P : Set ComplexPlanePair}
   (a : ∀T, IsOpen T→K ⊆ T→ T ⊆ P→ ∃N∈𝓝 x, KillsNearbyLoops (T\W) (N\W))
   (i : K ⊆ P)(o : IsOpen P) :
    KillsLocalLoops W K x := by
 intro T h l
 obtain ⟨_, j, w⟩ := a _ (h.inter o) (subset_inter l i) inter_subset_right
 exact ⟨_, j, w.mono Subset.rfl (sdiff_subset_sdiff_left inter_subset_left)⟩

lemma isOpen_diff_of_subset
    {X : Type}[TopologicalSpace X]{V U W : Set X}
    (p : IsOpen (V\W))(s : IsOpen U)(t : U ⊆ V) : IsOpen (U\W) := by
   convert s.inter p;grind

lemma TrivialMeridiansAt.exists_filling
    (g : TrivialMeridiansAt A W x)(t : A ⊆ V)(o : IsOpen A)(u : IsOpen (A\W))
    (w : KillsLoops V A) :
    ∃K ⊆ A, MeridianFilling V W x K := by
 obtain ⟨μ, S, p, d, m, i, a⟩ := trivialMeridiansAt_protectedMeridian g o (o.mem_nhds g.2.1)
 obtain ⟨K, c, l, b⟩ := a.compact (d.supported.mono inter_subset_left) d.loop
 have e : S∪K ⊆ A := union_subset (i.trans inter_subset_left) (l.trans sdiff_subset)
 refine ⟨_, e,
    g.1, Or.inl d.mem, d.compact.union c, ⟨_, o, e, t, w⟩, ?_, KillsLocalLoops.of_inter ?_ e o⟩
 · rintro y ⟨(h|h),z⟩
   · exact not_not.mp fun j => (d.punctured_subset ⟨h, j⟩).2 z
   exact ((l h).2 z).elim

 intro Q h v q
 have n := h.mem_nhds (v (Or.inl d.mem))
 have r : NormalCoordinate (Q\W) μ x := by
    refine ⟨m.smoothAt, m.surjectiveDeriv, m.zero, ?_⟩
    filter_upwards[m.outside_iff, n] with _ e t
    exact Iff.trans (not_congr ((and_iff_right t).trans (and_iff_right (q t)).symm)) e
 apply TrivialMeridiansAt.exists_trivial_nhds _ h (isOpen_diff_of_subset u h q)
 exact ⟨g.1, v (Or.inl d.mem), fun z => d.generates (Q\W) (fun _ t => ⟨v (Or.inl t.1),
         (d.punctured_subset t).2⟩)
     r z <| b _ (z.mono (fun _ t=>⟨v (Or.inr t), (l t).2⟩))⟩

lemma KillsLocalLoops.trivialMeridiansAt
   (f : KillsLocalLoops W K x)
   (s : RegularSheetAt W x)
   (o : IsOpen A)(v : x ∈ A)(k : K ⊆ A) :
    TrivialMeridiansAt A W x := by
  obtain ⟨L, n, _, _, u, _, q⟩ := f _ o k
  exact ⟨s, v, fun h => ⟨_, n,
     fun {_} i => q _ h (i.mono (fun _ l => u ⟨l.2, l.1.2⟩))⟩⟩

lemma MeridianFilling.trivialMeridiansAt (t : MeridianFilling V W x K) (o : IsOpen A) (i : K ⊆ A) :
    TrivialMeridiansAt A W x :=
   t.killsLocalLoops.trivialMeridiansAt t.regular o (i t.mem) i

lemma KillsLocalLoops.congr
   (f : KillsLocalLoops W K x)(k : x ∈ K)
   (h : AgreeNear K W U) :
   KillsLocalLoops U K x := by
 obtain ⟨P, w, r, j⟩ := mem_nhdsSet_iff_exists.mp (mem_nhdsSet_iff_forall.mpr h)
 intro T o m
 obtain ⟨N, n, l⟩ := f (P∩T) (w.inter o) (subset_inter r m)
 exact ⟨N∩P,inter_mem n (w.mem_nhds <| r k),l.mono
    (fun _ t => ⟨t.1.1, mt ((j t.1.2).mpr) t.2⟩)
    (fun _ t => ⟨t.1.2, mt ((j t.1.1).mp) t.2⟩)⟩

lemma MeridianFilling.congrOn
    (d : MeridianFilling V W x K)
    (a : AgreeNear K W U) : MeridianFilling V U x K :=
   ⟨d.regular.congr (a _ d.mem), d.mem, d.compact, d.killsNearbyLoops,
     fun _ y => d.meets ⟨y.1, (a _ y.1).self_of_nhds.mp y.2⟩, d.killsLocalLoops.congr d.mem a⟩

lemma MeridianFilling.union {L : Set ComplexPlanePair}
   (d : MeridianFilling V W x K)
   (a : L ⊆ W)(c : IsCompact L)(u : KillsNearbyLoops V L) :
    KillsNearbyLoops V (L∪K) := by
 refine KillsNearbyLoops.union c d.compact (Subsingleton.isPreconnected ?_) u d.killsNearbyLoops
 exact subsingleton_singleton.anti (fun _ m => d.meets ⟨m.2, a m.1⟩)

lemma KillsNearbyLoops.exists_openNeighborhood
   (a : KillsNearbyLoops V K)(o : IsOpen A)(v : K ⊆ A) :
   ∃N ⊆ A, IsOpen N ∧ K ⊆ N ∧ N ⊆ V ∧ KillsLoops V N := by
  obtain ⟨R, w, i, u, j⟩ := a
  exact ⟨_, inter_subset_left, o.inter w, subset_inter v i, inter_subset_right.trans u,
        j.mono Subset.rfl inter_subset_right⟩

def HasMeridianFilling (V W A : Set ComplexPlanePair) (x : ComplexPlanePair) : Prop :=
  ∃K ⊆ A, MeridianFilling V W x K

lemma HasMeridianFilling.propagate_along {L : Set ComplexPlanePair}
    (o : IsOpen A)(p : IsOpen (V\W))
    (t : HasMeridianFilling V W A x)
    (l : L ⊆ A)(g : L ⊆ regularSheetLocus W)(c : IsCompact L)(u : KillsNearbyLoops V L)
    (h : IsPreconnected L)(i : x ∈ L) :
    ∀y ∈ L, HasMeridianFilling V W A y := by
 obtain ⟨K, m, k⟩ := t
 obtain ⟨N, n, a, b, v, e⟩ := (k.union (g.trans regularLocus_subset) c u).exists_openNeighborhood o
    (union_subset l m)
 intro y r
 obtain ⟨_, z, w⟩ := ((k.trivialMeridiansAt a (subset_union_right.trans b)).propagate a h
    (subset_inter (subset_union_left.trans b) g) i y r).exists_filling v a (isOpen_diff_of_subset p a v) e
 exact ⟨_, z.trans n, w⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def RegularPatch (W P : Set ComplexPlanePair) : Prop := P ⊆ regularSheetLocus W ∧ AgreeNear P P W

variable {V W U P N : Set ComplexPlanePair} {x : ComplexPlanePair}

lemma exists_loop_trivial_nhds (v : V∈𝓝 x) : ∃N∈𝓝 x, KillsNearbyLoops V N := by
 obtain ⟨r, q, y⟩ := Metric.mem_nhds_iff.mp v
 exact ⟨_, ball_mem_nhds _ q, _, isOpen_ball, Subset.rfl, y,
    KillsLoops.mono (convex_killsLoops (convex_ball _ _)) y .rfl⟩

/-- Arbitrarily small path-connected open patches of a sheet. -/
lemma RegularSheetAt.exists_pathConnected_patch (a : RegularSheetAt W x) (v : V∈𝓝 x) (n : N∈𝓝 x) :
   ∃P, RegularPatch W P ∧ x ∈ P ∧ P ⊆ N ∧ KillsNearbyLoops V P ∧
    ∀F : Set ComplexPlanePair, F.Finite→IsPathConnected (P\F) := by
 obtain ⟨f, ⟨z, t⟩, rfl, A, e, d⟩ := a
 cases show t = 0 from e
 obtain ⟨K, k, b⟩ := exists_loop_trivial_nhds v
 obtain ⟨L, l, h⟩ := A.toImmersionAt.inj
 obtain ⟨r, p, h'⟩ :=
   Metric.mem_nhds_iff.mp (A.eventually.and ((eventually_eventually_nhds.mpr d).and
    (inter_mem l (A.smoothAt.cont.eventually (p := fun x => x ∈ K∩N) (inter_mem k n)))))
 let D := ball z r
 have sub(u:ℂ): (u,0)∈ball (z,(0:ℂ)) r ↔ u∈D:=by simp [D,Prod.dist_eq]
 have m : MapsTo (coreDisk f) D (K∩N) := fun u i => (h' ((sub _).mpr i)).2.2.2

 let P := coreDisk f '' D
 have reg : P ⊆ regularSheetLocus W := by
   rintro _ ⟨y, q, rfl⟩
   have a := h' ((sub _).mpr q)
   exact ⟨_, _, rfl, a.1, rfl, a.2.1⟩
 refine ⟨P, ⟨reg, ?_⟩, ⟨_, mem_ball_self p, rfl⟩,
    (image_subset_iff.mpr m).trans inter_subset_right,
    b.mono_source ((image_subset_iff.mpr m).trans inter_subset_left), ?_⟩
 · rintro _ ⟨y, q, rfl⟩
   have w := (sub _).mpr q
   filter_upwards [(h' w).1.image_mem_nhds (isOpen_ball.mem_nhds w)]
   rintro _ ⟨⟨u, v⟩, l, rfl⟩
   refine ⟨fun t => ?_, fun t => regularLocus_subset (reg t)⟩
   cases show v = 0 from (h' l).2.1.self_of_nhds.mp t
   exact ⟨_, (sub _).mp l, rfl⟩
 intro F a
 let T := D∩coreDisk f ⁻¹' F
 have q : T.Finite := (a.subset (image_subset_iff.mpr fun _ (m : _ ∈ T) => m.2)).of_finite_image
    (fun _ y _ z e => Prod.mk.inj (h (h' ((sub _).mpr y.1)).2.2.1 (h' ((sub _).mpr z.1)).2.2.1 e) |>.1)
 unfold P;rw[←image_sdiff_preimage, show D\coreDisk f ⁻¹' F = D\T by unfold T;grind]
 exact ((OAI.Geometry.DifferentialTopology.smoothDimLE_of_countable
       q.countable).isPathConnected_diff (t := 0) plane_localDim (by decide) isOpen_ball
    ((convex_ball _ _).isConnected ⟨_, mem_ball_self p⟩)).image'
    (fun y t => ((immersionAt_firstAxis y).smoothAt.compWith (h' ((sub _).mpr t.1)).1.smoothAt).cont.continuousWithinAt)

lemma HasMeridianFilling.propagate
    (p : IsOpen (V\W))
    (o : IsOpen U)
    (d : IsPathConnected P)
    (r : P ⊆ regularSheetLocus W)(c : P ⊆ U)(w : KillsNearbyLoops V P)
    (m : x ∈ P)(t : HasMeridianFilling V W U x) :
   ∀y ∈ P, HasMeridianFilling V W U y := by
 intro y n
 obtain ⟨f, g⟩ := d.joinedIn x m y n
 have b := range_subset_iff.mpr g
 exact t.propagate_along o p (b.trans c) (b.trans r)
    (isCompact_range f.continuous) (w.mono_source b)
    (isPreconnected_range f.continuous)
    ⟨_, f.source⟩ _ ⟨_, f.target⟩

lemma RegularPatch.frequently_off_finite
    {F : Set ComplexPlanePair}(l : F.Finite)
    (p : RegularPatch W P)(m : x ∈ P) :
    ∃ᶠy in 𝓝 x, y ∈ P\F :=
   ((RegularSheetAt.frequently_off_curve (p.1 m)
         (OAI.Geometry.DifferentialTopology.smoothDimLE_of_countable l.countable)).and_eventually
       (p.2 _ m)).mono
      fun _ h => ⟨h.2.mp (regularLocus_subset h.1.1), h.1.2⟩

lemma HasMeridianFilling.propagate_off_finite
    (v : IsOpen V)(p : IsOpen (V\W))(s : W ⊆ V)
    (o : IsOpen U)
    {F : Set ComplexPlanePair}(l : F.Finite)
    (u : regularSheetLocus W\F ⊆ U)
    (b : IsPreconnected P)
    (r : P ⊆ regularSheetLocus W)
    (m : x ∈ P\F)
    (t : HasMeridianFilling V W U x) :
    ∀y ∈ P\F, HasMeridianFilling V W U y := by
 let I x := ∃ᶠy in 𝓝 x, y ∈ regularSheetLocus W\F ∧ HasMeridianFilling V W U y
 have clause {N : Set ComplexPlanePair} (a : RegularPatch W N)(w : KillsNearbyLoops V N)(j :
       IsPathConnected (N\F))
      (z)(g : z ∈ N) : I z ↔ ∀y ∈ N\F, HasMeridianFilling V W U y := by
   refine ⟨?_, fun h => (a.frequently_off_finite l g).mono fun _ d => ⟨⟨a.1 d.1, d.2⟩, h _ d⟩⟩
   intro h
   obtain ⟨e, ⟨⟨d, k⟩, h⟩, n⟩ := (h.and_eventually (a.2 _ g)).exists
   exact h.propagate p o j (sdiff_subset.trans a.1)
      ((sdiff_subset_sdiff_left a.1).trans u)
      (w.mono_source sdiff_subset) ⟨n.mp (regularLocus_subset d), k⟩
 have patch(z)(d : z ∈ P) :
     ∃N, RegularPatch W N ∧ z ∈ N ∧ KillsNearbyLoops V N ∧ IsPathConnected (N\F) := by
    obtain ⟨_,a,w,-,c,h⟩:=RegularSheetAt.exists_pathConnected_patch (r d) (v.mem_nhds <| s <| regularLocus_subset (r d)) univ_mem
    exact ⟨_, a, w, c, h _ l⟩
 have g : I x := by
   obtain ⟨_, a, n, c, h⟩ := patch x m.1
   exact (clause a c h _ n).mpr (t.propagate p o h (sdiff_subset.trans a.1)
      ((sdiff_subset_sdiff_left a.1).trans u)
      (c.mono_source sdiff_subset) ⟨n, m.2⟩)
 intro y n
 obtain ⟨_, a, i, c, h⟩ := patch y n.1
 refine (clause a c h y i).mp ?_ y ⟨i, n.2⟩
 refine (b.induction₂' (fun x y => I x ↔ I y) ?_
   (fun _ _ _ _ _ _ => Iff.trans) m.1 n.1).mp g
 intro z d
 obtain ⟨_, a, i, c, h⟩ := patch z d
 filter_upwards[self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
       (a.2 _ i)] with _ t b
 have w := (clause a c h z i).trans (clause a c h _ (b.mp (regularLocus_subset (r t)))).symm
 exact ⟨w, w.symm⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
