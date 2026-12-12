import OAI.Geometry.DifferentialTopology.Surgery.FingerArcs

/-!
Choose disjoint finger arcs for a finite family of path tests and extend group-valued transport
across accessible subsets.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {U V R B P L : Set X} {T : Set (Time→X)} {d : ChordRequest U R B}
 {p q : ℝ→X}{y z g : FingerModel→X}

omit [SmoothRetract X] [TopologicalSpace X] in
lemma restrictTime_cast {p : ℝ→X} {s : ℝ} (i : s ∈ Ioo (0 : ℝ) 1)
 (d : MapsTo (restrictTime p) innerTimes U) : p s ∈ U :=
 d (x := ⟨s, i.1.le, i.2.le⟩) i

lemma EndChart.isolates_curve {A : Set X} {Z : Set FingerModel} {e : ℝ}
    (a : EndChart U A g e Z)(n : IsClosed L)
    (i : ThickeningAt g p e) (u : g (e, 0) ∉ L) (e' : e = 0 ∨ e = 1) :
    ∀ᶠt in 𝓝 e, MeetsOnlyAtEndpoints p ((V \ U)∪L) t := by
 filter_upwards [i.restrict_zero, a.meets_at_endpoint, i.immersionAt.smoothAt.cont.eventually
   (n.isOpen_compl.eventually_mem (show p e ∈ Lᶜ from i.apply_zero ▸ u))] with t j w l m
 rcases m with m|m
 · have : t = e := w.1 (show g (t, 0) ∉ U from j.symm ▸ m.2)
   exact this.symm ▸ e'
 · exact (l m).elim

lemma RoutedArc.mapsTo (k : RoutedArc d p) (m : FingerData U V R B P T)
   (i : p 0 ∈ d.startPatch)(j : p 1 ∈ d.endPatch) : MapsTo p timeInterval V := by
 intro x t
 rcases eq_or_lt_of_le t.1 with e|e
 · subst x; exact (m.left_subset (d.left.subset i)).1
 rcases eq_or_lt_of_le t.2 with e|w
 · subst x; exact (m.right_subset (d.right.subset j)).1
 exact m.subset (restrictTime_cast ⟨e, w⟩ k.regularChord.mapsTo_interior)

omit [SmoothRetract X] [TopologicalSpace X] in lemma interior_avoids {M:Set X}(i:∀t∈timeInterval,MeetsOnlyAtEndpoints p M t)(y:Time)(j:y∈innerTimes):p y.val∉M:=
 fun z => (i _ y.prop z).elim (show y.val ≠ 0 from (show 0 < y.val from j.1).ne')
    (show y.val ≠ 1 from (show y.val < 1 from j.2).ne)

lemma ChordRequest.exists_embedded_arc (m : FingerData U V R B P T)
   (l : EndChart U d.startPatch y 0 fixedPlane)(r : EndChart U d.endPatch z 1 movingPlane)
   (e : y (0, 0) ≠ z (1, 0))
   (c : IsClosed L)(f : SmoothDimLE 2 L)
   (i : y (0, 0) ∉ L)(j : z (1, 0) ∉ L) :
 ∃p : ℝ→X, RoutedArc d p ∧ ThickeningAt y p 0 ∧ ThickeningAt z p 1 ∧
   InjectiveImmersionOn p timeInterval ∧
    MapsTo p timeInterval Lᶜ := by
 obtain ⟨q, u, v, w⟩ := d.exists_thickened_arc l r
 have g := arc_position u.continuousOn v.immersionAt w.immersionAt
   (by rwa[←v.apply_zero, ←w.apply_zero]) m.dim (by decide)
   (m.dim_compl.union f) (by decide)
   (l.isolates_curve c v i (.inl rfl)) (r.isolates_curve c w j (.inr rfl))

 have t := compactOpenNhds_open isCompact_Icc Subset.rfl m.isOpen_ambient
          (u.mapsTo m (v.apply_zero ▸ l.mem) (w.apply_zero ▸ r.mem))
 have s :
     Tendsto restrictTime (compactOpenNhds timeInterval q) (compactOpenNhds univ
         (restrictTime q)) :=
   tendsto_precomp _
    (by exact continuous_subtype_val.continuousOn) (fun x _ => x.prop)
 obtain ⟨p, ⟨a, b, k, d'⟩, h, n⟩ := (g.and_eventually
    (t.and (s.eventually (ChordRequest.Realizes.near u.realizes u.regularChord m.isOpen_domain)))).exists
 have B:=v.first b.symm
 have D:=w.first k.symm
 have P : AdmissibleChord U (restrictTime p) :=
   ⟨a.cont.domRestrict,show p 0∉U by rw[b.self_of_nhds];exact u.regularChord.start,
     show p 1∉U by rw[k.self_of_nhds];exact u.regularChord.finish,
     fun {x} z => by_contra fun o => interior_avoids d' x z (.inl ⟨h x.prop, o⟩)⟩
 refine ⟨p, ⟨a.cont, ⟨P, ⟨_, show p 0 ∈ d.startPatch from B.apply_zero ▸ l.mem, d.left.chart⟩,
         ⟨_, show p 1 ∈ d.endPatch from D.apply_zero ▸ r.mem, d.right.chart⟩⟩,
       n P⟩, B, D, a, ?_⟩
 intro x w y
 rcases d' _ w (.inr y) with rfl|rfl
 · exact i (B.apply_zero.symm ▸ y)
 · exact j (D.apply_zero.symm ▸ y)

lemma RoutedArc.eventually_admissible (m : FingerData U V R B P T)
 (k : RoutedArc d p)(l : ∀t ∈ timeInterval, p t ∉ P)
 (e : ∀t ∈ timeInterval, ThickeningAt g p t)
 (i : EndChart U d.startPatch g 0 fixedPlane) (j : EndChart U d.endPatch g 1 movingPlane) :
   ∀x ∈ fingerAxis, ∀ᶠz in 𝓝 x, AdmissibleFingerPoint U V R B P g z := by
 rintro ⟨t, w⟩ ⟨u, r⟩
 obtain rfl : w = 0 := r
 change t ∈ timeInterval at u
 have h : ContinuousAt g (t, 0) := (e _ u).regularAt.smoothAt.cont
 have a : ∀ᶠp : FingerModel in 𝓝 (t, 0), (p ∈ fixedPlane→t = 0) ∧ (p ∈ movingPlane→t = 1) := by
    simp only[fixedPlane, movingPlane, mem_ofPred_eq]
    have k (w : ℝ) : ∀ᶠp : FingerModel in 𝓝 (t, 0), p.1 = w→t = w := by
       by_cases i : t = w
       · exact .of_forall fun _ _ => i
       exact (continuous_fst.continuousAt.eventually (eventually_ne_nhds i)).mono
            fun _ m n => (m n).elim
    exact ((k 0).and (k 1)).mono fun _ m => ⟨fun j => m.1 j.1, fun j => m.2 j.1⟩
 rcases u.1.eq_or_lt with y|y

 · subst t
   filter_upwards [a, i.model_eq, h.eventually (d.left.chart.isOpen.eventually_mem i.mem)]
     with _ b c z
   have t := d.left.subset z
   exact ⟨m.left_subset t, c.trans (by simp[show _ from mt b.2 zero_ne_one]),
      fun _ => t, fun w => (zero_ne_one (b.2 w)).elim⟩
 rcases u.2.eq_or_lt with z|z
 · subst t
   filter_upwards [a, j.model_eq, h.eventually (d.right.chart.isOpen.eventually_mem j.mem)]
     with _ b c z
   have t := d.right.subset z
   exact ⟨m.right_subset t, c.trans (by simp[show _ from mt b.1 one_ne_zero]),
     fun w => (one_ne_zero (b.1 w)).elim, fun _ => t⟩
 have x : g (t, 0) ∈ U\P :=
   (e _ u).apply_zero.symm ▸ ⟨restrictTime_cast ⟨y, z⟩ k.regularChord.mapsTo_interior, l _ u⟩
 filter_upwards [a, h.eventually ((m.isOpen_domain.sdiff m.isClosed_protected).eventually_mem
       x)] with _ v t'
 have c := mt v.1 y.ne'
 have d := mt v.2 z.ne
 exact ⟨⟨m.subset t'.1, t'.2⟩, by simp[t'.1, c, d], fun w => (c w).elim, fun w => (d w).elim⟩

lemma ChordRequest.exists_fingerArc (d : ChordRequest U R B)
 (m : FingerData U V R B P T)
 (c : IsClosed L)(l : SmoothDimLE 1 L)(s : (L\U).Finite) :
 ∃g, FingerArc U V R B P g ∧ d.Realizes (axisPath g) ∧ Disjoint (axisImage g) L := by
 classical
 have a := d.left.chart
 have b := d.right.chart
 obtain ⟨x, i, r⟩ := (a.many d.left.nonempty).exists_notMem_finset s.toFinset
 obtain ⟨x', j, t⟩ := (b.many d.right.nonempty).exists_notMem_finset (insert x s.toFinset)
 obtain ⟨y, n, rfl⟩ := a.endChart i.1 i.2 initialCoords_endCoordinates
 obtain ⟨z, o, rfl⟩ := b.endChart j.1 j.2 displacedCoords_endCoordinates
 simp only[Finset.mem_insert, Set.Finite.mem_toFinset, not_or] at r t
 obtain ⟨p, w, v, k, h, q⟩ :=
   d.exists_embedded_arc m n o (Ne.symm t.1) (m.isClosed_protected.union c)
      (m.dim_protected.union (l.mono (by decide)))
      (fun e => e.elim (m.left_subset (d.left.subset i.1)).2 (fun u => r ⟨u, i.2⟩))
      (fun e => e.elim (m.right_subset (d.right.subset j.1)).2 (fun u => t.2 ⟨u, j.2⟩))
 have e:HasDimension X (1+finrank ℝ NormalSlice):=by simpa[NormalSlice,RealPlane] using m.dim
 obtain ⟨N, d', g, h', f, u⟩ := h.interpolate_thickenings e v k negIdentity_neg

 have E : axisPath g = restrictTime p := funext fun t => (h' _ t.prop).apply_zero
 refine ⟨g, ⟨thickeningAt_injectiveRegularOn h' h.inj,
     w.eventually_admissible m (fun x z r => q z (.inl r)) h' (n.congr f) ((o.tip d').congr u),
     by rw[E];exact w.regularChord⟩,
     by rw [E];exact w.realizes,?_⟩
 rw[axisImage_eq_range, E, Set.disjoint_left]
 exact fun _ ⟨t, e⟩ u => q t.prop (.inr (by
   exact show restrictTime p t ∈ L from e.symm ▸ u))

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {U V R B P : Set X} {T : Set (Time→X)}

lemma FingerData.disjoint_axes (m : FingerData U V R B P T)
 (D : Set (ChordRequest U R B))(d : D.Finite) :
 ∃g : ChordRequest U R B→FingerModel→X,
   (∀j ∈ D, FingerArc U V R B P (g j) ∧ j.Realizes (axisPath (g j))) ∧
    D.PairwiseDisjoint (axisImage ∘ g) := by
 classical
 induction D, d using Set.Finite.induction_on with
 | empty => exact ⟨fun j _=>j.path 0,by simp,by simp [Set.PairwiseDisjoint]⟩
 | @insert a S i s ih =>
   obtain ⟨g, u, v⟩ := ih
   let L:=⋃j ∈ S, axisImage (g j)
   obtain ⟨p, n, e, k⟩ := a.exists_fingerArc m
          (L := L)
          (s.isClosed_biUnion fun j h => (u j h).1.compact.isClosed)
          (smoothDimLE_biUnion s.countable fun j h => axisImage_smoothDimLE (u j h).1.regular)
          (by simp only[L, iUnion_sdiff]; exact s.biUnion fun j h => (u j h).1.finite_boundary)
   refine ⟨update g a p, ?_, ?_⟩
   · rintro j (rfl|b)
     · rw [update_self]; exact ⟨n, e⟩
     · rw[update_of_ne (ne_of_mem_of_not_mem b i)];exact u _ b

   rw[pairwiseDisjoint_insert]
   constructor
   · intro j h l m b
     change Disjoint (axisImage (update g a p j)) (axisImage (update g a p l))
     rw[update_of_ne (ne_of_mem_of_not_mem h i), update_of_ne (ne_of_mem_of_not_mem m i)]
     exact v h m b
   · simp only[L, disjoint_iUnion_right] at k
     intro j _ b
     simpa[b.symm] using k j ‹_›

variable {I : Type}

structure FingerSystem (U V R B P : Set X) (z : I→FingerChart X) : Prop where
 adapted : ∀i, (z i).Adapted U V R B P
 disjoint : Pairwise fun i j => Disjoint (z i).image (z j).image

def ChordsKillPaths (U : Set X) (z : I→FingerChart X) (T : Set (Time→X)) :=
  ∀ {G : Type} [Group G] (H : (Time→X)→G), PathCharacter U H→
    (∀i, ChordCommutes U H (z i).axis)→∀p ∈ T, H p = 1

lemma FingerData.exists_fingerSystem (m : FingerData U V R B P T) :
 ∃J : Type, Finite J ∧ ∃z : J→FingerChart X,
      FingerSystem U V R B P z ∧ ChordsKillPaths U z T := by
 obtain ⟨d, s⟩ := m.finite_tests
 obtain ⟨g, v, w⟩ := m.disjoint_axes (↑d) d.finite_toSet
 have e : (↑d : Set _).PairwiseDisjoint fun r => 𝓝ˢ (axisImage (g r)) :=
   fun x i y j n => disjoint_nhdsSet_nhdsSet
       (v x i).1.compact.isClosed (v y j).1.compact.isClosed (w i j n)
 obtain ⟨t, a, c⟩ := e.exists_mem_filter d.finite_toSet
 choose z b h l using fun i:↥d =>
     (v i.val i.prop).1.exists_chart (a i.val)
 refine ⟨↥d, inferInstance, z, ⟨h, ?_⟩, ?_⟩

 · exact fun i j n => Disjoint.mono (l _) (l _) (c i.prop j.prop (Subtype.coe_injective.ne n))
 · exact fun H k u => s H k (fun r i =>
       (v r i).2 H k (by simpa only[FingerChart.axis,b] using u ⟨r,i⟩))

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type}
 [TopologicalSpace X]
variable {U : Set X} {G : Type} [Group G] {H : (Time → X) → G}

structure AccessibleSubset (U V : Set X) : Prop where
 subset : U ⊆ V
 exists_path : ∀ x ∈ V, ∃p : Time→X, ContinuousInto p V ∧ p 0 = x ∧ p 1 ∈ U
 replacement : ∀p : Time→X, ContinuousInto p V→p 0 ∈ U→p 1 ∈ U→
   ∃d, ContinuousInto d U ∧ d 0 = p 0 ∧ d 1 = p 1 ∧ SameTransport V d p

variable {V : Set X} {p : Time→X}

def ConnectingPaths (U V : Set X) (d : X→Time→X) : Prop :=
   ∀x ∈ V, ContinuousInto (d x) V ∧ d x 0 = x ∧ d x 1 ∈ U ∧ (x ∈ U →d x = fun _ => x)

structure TransportReplacement (U V : Set X) (d : X→Time→X)
      (p q : Time→X) : Prop where
  supported : ContinuousInto q U
  start : q 0 = d (p 0) 1
  finish : q 1 = d (p 1) 1
  transport : ∀ {K : Type}[Group K] (F : (Time→X)→K), PathCharacter V F →
      F q = (F (d (p 0)))⁻¹ * F p * F (d (p 1))

lemma AccessibleSubset.exists_choice (t : AccessibleSubset U V) : ∃d, ConnectingPaths U V d := by
 classical
 simp only[ConnectingPaths]
 have u : ∀ x : X, ∃p : Time→X,
    x ∈ V→ContinuousInto p V ∧ p 0 = x ∧ p 1 ∈ U ∧ (x ∈ U→p = fun _ => x) := by
  intro x
  by_cases a : x ∈ V
  · by_cases b : x ∈ U
    · exact ⟨fun _ => x, fun _ => ⟨.const a, rfl, b, fun _ => rfl⟩⟩
    obtain ⟨d, p, w, z⟩ := t.exists_path _ a
    exact ⟨d, fun _ => ⟨p, w, z, fun i => (b i).elim⟩⟩
  exact ⟨fun _ => x, fun i => (a i).elim⟩
 choose d h using u
 exact ⟨d, h⟩

variable {d : X→Time→X}

lemma AccessibleSubset.exists_replacement (t : AccessibleSubset U V) (a : ConnectingPaths U V d)
    (i : ContinuousInto p V) : ∃q, TransportReplacement U V d p q := by
 obtain ⟨l, j, e, _⟩ := a _ (i.mem 0)
 obtain ⟨r, s, n, _⟩ := a _ (i.mem 1)
 have w := l.comp_left unitInterval.continuous_symm
 let x := p|>+d (p 1)
 have v := i.concat r s.symm
 have y:(d (p 0) ∘unitInterval.symm) 1=x 0:=by simpa [x] using j
 have z := w.concat v y
 obtain ⟨q, m, b, c, f⟩ := t.replacement _ z (by simpa using! e) (by simpa using! n)
 refine ⟨q, m, by simpa using! b, by simpa using! c, ?_⟩
 intro G _ H h
 rw [f H h, h.map_concat w v y, h.map_concat i r s.symm, h.map_reverse l, mul_assoc]

structure KillsNullLoops (U V : Set X) (H : (Time→X)→G) : Prop where
 kills : ∀ {p}, ContinuousInto p U→p 0 = p 1→TrivialTransport V p→H p = 1

variable {q : Time→X}

lemma KillsNullLoops.sameTransport (a : KillsNullLoops U V H) (h : PathCharacter U H)
    (t : U ⊆ V)(i : ContinuousInto p U)(j : ContinuousInto q U)(l : p 0 = q 0)(r : p 1 = q 1)
    (m : SameTransport V p q) : H p = H q := by
  have y := j.comp_left unitInterval.continuous_symm
  have w := i.concat y (by simpa using r)
  have e := a.kills w (by simpa using l) (fun K k => by
      rw[k.map_concat (i.mono t) (y.mono t) (by simpa using r),k.map_reverse (j.mono t),m K k,mul_inv_cancel])
  rwa [h.map_concat i y (by simpa using r), h.map_reverse j, mul_inv_eq_one] at e

variable {z : Time→X}

lemma TransportReplacement.self (t : U ⊆ V) (a : ConnectingPaths U V d)
   (i : ContinuousInto p U) : TransportReplacement U V d p p := by
 obtain ⟨_, _, _, l⟩ := a _ (t (i.mem 0))
 obtain ⟨_, _, _, r⟩ := a _ (t (i.mem 1))
 specialize l (i.mem _)
 specialize r (i.mem _)
 exact ⟨i,by rw[l],by rw [r],fun _ h=>by
       rw [l, r, h.const _ (t (i.mem 0)), h.const _ (t (i.mem 1)), inv_one, one_mul, mul_one]⟩

lemma TransportReplacement.transport_const (t : KillsNullLoops U V H)
   (x : ContinuousInto p V)
   {b}(e : p = fun _ => b)
   (i : TransportReplacement U V d p q) :
   H q = 1 := by
   subst p
   exact t.kills i.supported (i.start.trans i.finish.symm) (fun F h => by
      rw [i.transport F h, h.const b (x.mem 0), mul_one, inv_mul_cancel])

lemma TransportReplacement.transport_eq (t : KillsNullLoops U V H) (h : PathCharacter U H)
   (v : U ⊆ V)
   (i : TransportReplacement U V d p q) (j : TransportReplacement U V d p z) :
    H q = H z := t.sameTransport h v i.supported j.supported (i.start.trans j.start.symm)
      (i.finish.trans j.finish.symm) (fun F b => (i.transport F b).trans (j.transport F b).symm)

lemma replacement_square
  (t : KillsNullLoops U V H)(h : PathCharacter U H) (v : U ⊆ V)
  {s : Time×Time→X} (i : ContinuousInto s V)
  {o m e f : Time→X}
  (a : TransportReplacement U V d (fun t => s (t, 0)) o)
  (b : TransportReplacement U V d (fun t => s (1, t)) m)
  (c : TransportReplacement U V d (fun t => s (0, t)) e)
  (l : TransportReplacement U V d (fun t => s (t, 1)) f) :
   H o*H m = H e*H f := by
   have j : o 1 = m 0 := a.finish.trans b.start.symm
   have k : e 1 = f 0 := c.finish.trans l.start.symm
   rw[←h.map_concat a.supported b.supported j, ←h.map_concat c.supported l.supported k]
   refine t.sameTransport h v (a.supported.concat b.supported j) (c.supported.concat l.supported k)
      (by simpa using a.start.trans c.start.symm)
      (by simpa using b.finish.trans l.finish.symm) ?_
   intro K _ J w
   rw [w.map_concat (a.supported.mono v) (b.supported.mono v) j, w.map_concat (c.supported.mono v)
       (l.supported.mono v) k]
   rw [a.transport J w, b.transport J w, c.transport J w, l.transport J w]
   simp only [mul_assoc]
   rw[mul_inv_cancel_left, mul_inv_cancel_left]
   exact congrArg ((J (d (s (0, 0))))⁻¹ * ·) (by rw [←mul_assoc, w.square i, mul_assoc])

structure AgreesOnPaths (U : Set X) (H J : (Time→X)→G) : Prop where
 eq_on_paths : ∀{p}, ContinuousInto p U→J p = H p

lemma AccessibleSubset.extend
 (t : AccessibleSubset U V)(h : PathCharacter U H)(l : KillsNullLoops U V H) :
 ∃J : (Time→X)→G, PathCharacter V J ∧ AgreesOnPaths U H J := by
 classical
 obtain ⟨d, a⟩ := t.exists_choice
 have w : ∀p : Time→X, ∃q, ContinuousInto p V→TransportReplacement U V d p q := by
    intro p;by_cases i : ContinuousInto p V
    · obtain ⟨q, m⟩ := t.exists_replacement a i
      exact ⟨q, fun _ => m⟩
    exact ⟨p, fun j => (i j).elim⟩
 choose x y using w
 refine ⟨H∘x, ⟨fun b c => show H (x _) = _ from (y _ (.const c)).transport_const l (.const c) rfl,
       ?_⟩,
    ⟨fun i => (y _ (i.mono t.subset)).transport_eq l h t.subset (.self t.subset a i)⟩⟩
 intro s i
 refine replacement_square l h t.subset i (y _ ?_) (y _ ?_) (y _ ?_) (y _ ?_)
 exact i.comp_left (show Continuous (fun r => (r, 0)) by fun_prop)
 exact i.comp_left (show Continuous (fun r => (1, r)) by fun_prop)
 exact i.comp_left (show Continuous (fun r => (0, r)) by fun_prop)
 exact i.comp_left (show Continuous (fun r => (r, 1)) by fun_prop)

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Avoiding a set of codimension three. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [Group G] {H : (Time → X) → G}

lemma avoided_time {n m : ℕ} {R : Set X} {p : Time→X}
  (d : HasDimension X m)(v : IsOpen U)
  (f : SmoothDimLE n R)(i : 1+n < m)
  (b : ContinuousInto p U)
  (j : p 0 ∉ R)(l : p 1 ∉ R) :
  ∃q, ContinuousInto q (U\R) ∧ q 0 = p 0 ∧ q 1 = p 1 ∧ SameTransport U q p := by
  have c : ContinuousOn (p∘clampTime) timeInterval :=
    (b.continuous.comp continuous_projIcc).continuousOn
  have x (t:Time):clampTime t.val=t:=by simp [clampTime]
  have w : MapsTo (p∘clampTime) timeInterval U := fun _ _ => b.mem _
  obtain ⟨u, ⟨r, a, t, z⟩, e⟩ :=
    ((smooth_path_avoiding f d i v c w (by simpa [clampTime]) (by simpa[clampTime])).and_eventually
       (eventually_interpolate_mapsTo isCompact_Icc (I := timeInterval) isCompact_Icc c v w)).exists
  have m : ContinuousOn u timeInterval := fun _ p => (r _ p).cont.continuousWithinAt
  let q := fun y : Time => u y.val
  refine ⟨q, ⟨m.comp_continuous continuous_subtype_val (fun y => y.prop), fun y => z y.prop⟩,
    a.trans (congr_arg p (x 0)), t.trans (congr_arg p (x 1)), ?_⟩
  intro G _ F h
  have k :=
    h.square (ContinuousInto.comp_right (show ContinuousInto (fun y : Time×Time => (y.2.val,
            y.1.val)) (timeInterval×ˢtimeInterval) from
      ⟨by fun_prop,fun y=>⟨y.2.prop,y.1.prop⟩⟩) (e m).1 (e m).2)
  simp only[comp_apply, show ((0 : Time).val : ℝ) = 0 from rfl, show ((1 : Time).val : ℝ) =
      1 from rfl,
     interpolateMaps_zero, interpolateMaps_one, x, interpolateMaps_eq a.symm, interpolateMaps_eq t.symm,
     h.const _ (b.mem _), mul_one, one_mul] at k
  exact k.symm

variable {R : Set X} {n m : ℕ}

lemma accessible_of_dim_lt (d : HasDimension X m) (w : IsOpen U)
   (f : SmoothDimLE n R)(i : 1+n < m) :
   AccessibleSubset (U\R) U := by
   refine ⟨sdiff_subset, ?_, fun p b j l => avoided_time d w f i b j.2 l.2⟩
   intro x u
   obtain ⟨z, j, l⟩ := f.point d (by omega) (w.pathComponentIn x)
         ⟨x, JoinedIn.refl u⟩
   have r : JoinedIn U x z := j
   exact ⟨_, ⟨r.somePath.continuous, r.somePath_mem⟩,
     r.somePath.source, r.somePath.target.symm ▸ (show z ∈ U\R from ⟨r.target_mem, l⟩)⟩

theorem extend_pathCharacter
 (d : HasDimension X m) (f : SmoothDimLE n R)(i : 2+n < m)
 (w : IsOpen U)(s : IsOpen (U\R)) (h : PathCharacter (U\R) H) :
 ∃J, PathCharacter U J ∧ AgreesOnPaths (U\R) H J := by
   apply (accessible_of_dim_lt d w f (by omega)).extend h
   constructor
   intro p b e a
   refine mem_singleton_iff.mp (null_loop_transport_mem h (R:=∅)
         ⟨s, w, sdiff_subset, fun _ _ j => j.elim, n,
          f.subset (fun _ j => not_not.mp fun x => j.1.2 ⟨j.1.1, x⟩),
          fun x _ => (d x).symm ▸ i⟩
       multiplicative_one (fun j => j.1.elim) b rfl e.symm a)

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Stable commutation tests for chords missing a given closed set. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

def AgreeOff (U Z D : Set X) : Prop := U∩Dᶜ = Z∩Dᶜ

variable {U V W D Z : Set X}
 {G : Type}[Group G]{H J : (Time→X)→G}{f : Time→X}

omit [TopologicalSpace X] [SmoothRetract X] in
lemma AgreeOff.mem_iff (e : AgreeOff U Z D) {x : X}
 (i : x ∉ D) : x ∈ U ↔ x ∈ Z :=
 ⟨fun w => (show x ∈ Z∩Dᶜ from e ▸ ⟨w, i⟩).1,
   fun w => (show x ∈ U∩Dᶜ from e.symm ▸ ⟨w, i⟩).1⟩

omit [TopologicalSpace X] [SmoothRetract X] in
lemma AgreeOff.set {A : Set X} (e : AgreeOff U Z D) (d : Disjoint A D) :
 U∩A = Z∩A := Set.ext fun _ =>
   ⟨fun p => ⟨(e.mem_iff (fun j => disjoint_left.mp d p.2 j)).1 p.1, p.2⟩,
    fun p => ⟨(e.mem_iff (fun j => disjoint_left.mp d p.2 j)).2 p.1, p.2⟩⟩

omit [SmoothRetract X] [TopologicalSpace X] in lemma AgreeOff.free (e:AgreeOff U Z D)(d:D⊆V):
 AgreeOff U Z V := e.set (disjoint_compl_left.mono_right d)

omit [TopologicalSpace X] [SmoothRetract X] in lemma agreeOff_mono
   (i : ∀x, x ∉ D→(x ∈ U ↔ x ∈ Z)) : AgreeOff U Z D :=
 Set.ext fun _ => ⟨fun a => ⟨(i _ a.2).1 a.1, a.2⟩, fun a => ⟨(i _ a.2).2 a.1, a.2⟩⟩

lemma IsNormalPatch.adjust (m : IsNormalPatch U W)
    (e : AgreeOff U Z D)(d : Disjoint W D) :
   IsNormalPatch Z W := by
 obtain ⟨a, b, f, t, rfl⟩ := m
 refine ⟨a, b, f, ⟨t.isOpen_left, t.isOpen_right, t.convex_left, t.convex_right, t.zero_mem,
       t.regular, ?_⟩, rfl⟩
 exact fun _ i =>
      (not_congr (e.mem_iff (fun u => disjoint_left.mp d (mem_image_of_mem _ i) u))).symm.trans
         (t.outside_iff _ i)

structure CommutatorTest.SupportedIn (w : CommutatorTest X) (U : Set X) : Prop where
 path : ContinuousInto w.path U
 left_subset : w.left ⊆ U
 right_subset : w.right ⊆ U

omit [SmoothRetract X] in lemma AgreesOnPaths.tests {w:CommutatorTest X}
 (a : AgreesOnPaths U H J)
 (m : w.SupportedIn U)(i : w.tests H) : w.tests J := by
 constructor
 rintro _ _ ⟨_, s, c, d, rfl⟩ ⟨_, t, e, f, rfl⟩
 rw[a.eq_on_paths m.path, a.eq_on_paths (s.mono m.left_subset), a.eq_on_paths
     (t.mono m.right_subset)]
 exact i.commute ⟨_, s, c, d, rfl⟩ ⟨_, t, e, f, rfl⟩

/-- Use a fixed commutation test for all exteriors modified in a prescribed region. -/
structure StableTest (U L D : Set X) (f : Time→X) (y : CommutatorTest X) : Prop where
 supported : y.SupportedIn (U\L)
 applies : ∀{Z}, AgreeOff U Z D → AdmissibleChord Z f → ∀{G : Type}[Group G](H : (Time→X)→G),
    PathCharacter Z H→(ChordCommutes Z H f ↔ y.tests H)

def subpathTest (U A B : Set X) (f : Time→X) (a b : Time) : CommutatorTest X :=
   ⟨f ∘ subinterval a b, U∩A, U∩B⟩

variable {L A B : Set X}

lemma stableTest_of_subpathTest (c : AdmissibleChord U f) (v : ∀t, f t ∉ L)
 (l : IsNormalPatch U A)(r : IsNormalPatch U B)
 (n : L ⊆ D)
 (d : Disjoint A D)(e : Disjoint B D)
 {a b : Time}
 (i : EndpointSegment A f 0 a)(j : EndpointSegment B f 1 b) :
 StableTest U L D f (subpathTest U A B f a b) := by
 refine ⟨⟨?_, fun _ p => ⟨p.1, fun z => disjoint_left.mp d p.2 (n z)⟩,
           fun _ p => ⟨p.1, fun z => disjoint_left.mp e p.2 (n z)⟩⟩, ?_⟩
 · have t := c.supported_segment i.interior j.interior
   exact ⟨t.continuous, fun _ => ⟨t.mem _, v _⟩⟩
 intro Z u m G _ H h
 rw[chordCommutes_iff (l.adjust u d) (r.adjust u e) i j h m, segmentCommutes_def, ←u.set d,
     ←u.set e]
 unfold CommutatorTest.tests subpathTest
 simp

lemma regularChord_stableTest (c : RegularChord U f)
 (l : IsClosed L)
 (v : ∀t, f t ∉ L) :
 ∃D∈𝓝ˢ L, ∃y, StableTest U L D f y := by
 obtain ⟨E, h, D, i, m⟩ := Filter.disjoint_iff.mp (disjoint_nhdsSet_nhdsSet
     (isCompact_range c.continuous).isClosed l
     (disjoint_left.mpr (by rintro _ ⟨_,rfl⟩; exact v _)))
 obtain ⟨A, a, n⟩ := c.initial_patch
 obtain ⟨B, b, t⟩ := c.terminal_patch
 obtain ⟨_, r, x, y⟩ := n.shrink a c.start (mem_nhdsSet_iff_forall.mp h _ ⟨_, rfl⟩)
 obtain ⟨_, u, z, w⟩ := t.shrink b c.finish (mem_nhdsSet_iff_forall.mp h _ ⟨_, rfl⟩)
 exact ⟨D, i,
    (projectTangent_near c.continuous (r.isOpen.mem_nhds x)).exists.elim fun _ p =>
    (projectTangent_near c.continuous (u.isOpen.mem_nhds z)).exists.elim fun _ q =>
      ⟨_, stableTest_of_subpathTest c.toAdmissibleChord v r u (subset_of_mem_nhdsSet i)
          (m.mono_left y) (m.mono_left w) p q⟩⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
