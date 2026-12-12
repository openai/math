import OAI.Geometry.DifferentialTopology.Surgery.SphereExtensions

/-!
A potential for group-valued path transport detects triviality on loops. Extend this criterion to
neighborhoods of compact sets.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type}
 [TopologicalSpace X]

variable {U : Set X} {G : Type} [Group G] {H : (Time → X) → G}

variable {p q : Time → X}

def TransportPotential (U : Set X) (H : (Time → X) → G) (g : X → G) :=
   ∀ {p}, ContinuousInto p U → g (p 0) * H p = g (p 1)

lemma TrivialOnLoops.path_independent (h : PathCharacter U H) (d : TrivialOnLoops H U)
   (a : ContinuousInto p U) (b : ContinuousInto q U)
   (e : p 0 = q 0) (f : p 1 = q 1) :
 H p = H q := by
 let v := q ∘ unitInterval.symm
 have j : ContinuousInto v U := b.comp_left unitInterval.continuous_symm
 have t := d (a.concat j (by simp [v, f])) (by simp [v, e])
 rw [h.map_concat a j, h.map_reverse b, mul_inv_eq_one] at t
 · exact t
 simp [v, f]

lemma ContinuousInto.joinedIn (a : ContinuousInto p U) : JoinedIn U (p 0) (p 1) :=
  ⟨toPath a, a.mem⟩

private def choosePotential (C : Set X) (e : C.Nonempty) := e.some

private lemma exists_pathComponent_rep :
    ∃ g : X → X, (∀ x ∈ U, JoinedIn U (g x) x) ∧
       (∀ x y, JoinedIn U x y → g x = g y) := by
 classical
 have j (x : X) (m : x ∈ U) : (pathComponentIn U x).Nonempty := ⟨x, JoinedIn.refl m⟩
 let g := fun x => if e : x ∈ U then choosePotential _ (j x e) else x
 refine ⟨g, ?_, ?_⟩
 · intro x e
   rw [show g x = _ from dite_eq_left e]
   exact JoinedIn.symm (j x e).some_mem
 intro x y l
 simp only [g, dite_eq_left l.source_mem, dite_eq_left l.target_mem]
 congr! 1
 exact pathComponentIn_congr l.symm

lemma TrivialOnLoops.exists_potential (h : PathCharacter U H) (d : TrivialOnLoops H U) :
    ∃ g, TransportPotential U H g := by
 classical
 obtain ⟨j, w, f⟩ := exists_pathComponent_rep (U := U)
 choose P r using w
 let g x := if i : x ∈ U then H (P x i) else 1
 refine ⟨g, ?_⟩
 intro p a
 let k := P (p 0) (a.mem _)
 let l := P (p 1) (a.mem _)
 have u : ContinuousInto k U := ⟨k.continuous, r (p 0) _⟩
 simp only [g, dite_eq_left (a.mem _)]
 exact (h.map_concat u a k.target).symm.trans (d.path_independent h (u.concat a k.target)
    ⟨l.continuous, r (p 1) _⟩ (by rw [loopJoin_zero, k.source, l.source]; exact f _ _ a.joinedIn)
    (by rw [loopJoin_one];symm; exact l.target))

lemma TransportPotential.of_local (h : PathCharacter U H)
    {g : X → G} {V : Set X} (v : V ⊆ U)
    (d : ∀ x ∈ V, ∃ S ∈ 𝓝 x, TransportPotential S H g) : TransportPotential V H g := by
 intro p a
 have j := a.mono v
 let r t := H (p ∘ subinterval 0 t) * (g (p t))⁻¹
 have i : IsLocallyConstant r := by
   rw [IsLocallyConstant.iff_eventually_eq]
   intro x
   obtain ⟨s, m, w⟩ := d _ (a.mem x)
   have n : ∀ᶠ t in 𝓝 x, ∀ z : Time, p (subinterval x t z) ∈ s :=
      OAI.Topology.Compactness.eventually_forall_of_prod_nhds (isCompact_univ (X := Time)) (q := fun t z => p (subinterval x t z) ∈ s) (fun z _ =>
       ((a.continuous.comp (by fun_prop : Continuous (fun v : Time × Time => subinterval x v.1 v.2))).continuousAt.eventually (by simpa using m))) |>.mono fun _ q z => q z trivial
   filter_upwards [n] with y u
   have l := w (p := p ∘ subinterval x y) ⟨a.continuous.comp (by fun_prop), u⟩
   rw [comp_apply, comp_apply, subinterval_l, subinterval_r] at l
   dsimp only [r]; rw [← h.subinterval_concat j 0 x y, ← l, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
 have e := i.apply_eq_of_preconnectedSpace 1 0
 simp only [r, comp_def, subinterval_unit, subinterval_self, h.const _ (j.mem _), one_mul] at e
 exact mul_inv_eq_one.mp (by rw [mul_assoc, e, mul_inv_cancel])

lemma TransportPotential.eq_const_mul {A B : Set X} {f g : X → G}
   (a : TransportPotential A H f) (b : TransportPotential B H g)
   {x y} (s : JoinedIn (A ∩ B) x y) :
   f y = (f x * (g x)⁻¹) * g y := by
 obtain ⟨u, t⟩ := s
 have m := a (p:=⇑u) ⟨u.continuous, fun z => (t z).1⟩
 have n := b (p:=⇑u) ⟨u.continuous, fun z => (t z).2⟩
 rw [u.source, u.target] at m n
 rw [←m, ←n, mul_assoc, inv_mul_cancel_left]

lemma TransportPotential.killsLoops {A : Set X} {g : X → G} (a : TransportPotential A H g) :
    TrivialOnLoops H A := by
 intro p b c
 exact mul_left_cancel ((a b).trans (by rw [←c, mul_one]))

theorem TrivialOnLoops.union {A B P Q : Set X}
   (h : PathCharacter U H)
   (ta : A ⊆ U) (tb : B ⊆ U) (l : TrivialOnLoops H A) (m : TrivialOnLoops H B)
   (p : IsOpen P) (q : IsOpen Q) (k : P ⊆ A) (n : Q ⊆ B)
   (w : ∀ x ∈ P ∩ Q, ∀ y ∈ P ∩ Q, JoinedIn (A ∩ B) x y) :
 TrivialOnLoops H (P ∪ Q) := by
 classical
 obtain ⟨f, a⟩ := l.exists_potential (h.mono ta)
 obtain ⟨g, b⟩ := m.exists_potential (h.mono tb)
 obtain ⟨v, t⟩ : ∃ v, ∀ y ∈ P ∩ Q, f y = v * g y := by
    by_cases y : (P ∩ Q).Nonempty
    · exact ⟨_, fun _ e => a.eq_const_mul b (w _ y.some_mem _ e)⟩
    exact ⟨1, fun _ e => (y ⟨_, e⟩).elim⟩
 let j x := if x ∈ P then f x else v * g x
 have u {x} (m : x ∈ P) : j x = f x := ite_eq_left m
 have r {x} (m : x ∈ Q) : j x = v*g x := by
    by_cases y : x ∈ P
    · exact (u y).trans (t _ ⟨y, m⟩)
    exact ite_eq_right y
 apply TransportPotential.killsLoops
 refine TransportPotential.of_local h (g := j)
   (union_subset (k.trans ta) (n.trans tb)) ?_
 rintro x (e|e)
 · refine ⟨P, p.mem_nhds e, ?_⟩
   intro c d; rw [u (d.mem _), u (d.mem _), a (d.mono k)]
 refine ⟨Q, q.mem_nhds e, ?_⟩
 intro c d
 rw [r (d.mem _), r (d.mem _), mul_assoc, b (d.mono n)]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type}
 [TopologicalSpace X]

variable {K L W U : Set X}

lemma exists_nhds_inter_subset [T2Space X]
   (k : IsCompact K) (l : IsCompact L)
   (w : IsOpen W) (t : K∩L ⊆ W) :
    ∃ P Q, IsOpen P ∧ IsOpen Q ∧ K ⊆ P ∧ L ⊆ Q ∧ P∩Q ⊆ W := by
 obtain ⟨P, Q, i, j, r, s, d⟩ := SeparatedNhds.of_isCompact_isCompact_isClosed k
    (l.diff w) (l.diff w).isClosed (disjoint_left.mpr fun _ a b => b.2 (t ⟨a, b.1⟩))
 refine ⟨P, Q ∪ W, i, j.union w, r, ?_, ?_⟩
 · intro x e; by_cases a : x ∈ W
   · exact Or.inr a
   exact .inl (s ⟨e, a⟩)
 rintro x ⟨a,b | c⟩
 · exact (disjoint_left.mp d a b).elim
 exact c

lemma joinedIn_nhds [LocallyPathConnectedSpace X]
   (k : IsPreconnected K) (o : IsOpen U) (w : K ⊆ U) :
 ∃ W, IsOpen W ∧ K ⊆ W ∧ ∀ x ∈ W, ∀ y ∈ W, JoinedIn U x y := by
 rcases K.eq_empty_or_nonempty with e|⟨x,v⟩
 · exact ⟨∅, by simp [e]⟩
 exact ⟨_, o.pathComponentIn x, fun y i =>
     k.induction₂' (JoinedIn U) (fun y j =>
       (eventually_nhdsWithin_of_eventually_nhds
        (o.pathComponentIn y |>.eventually_mem (show y ∈ _ from JoinedIn.refl (w j))))
          |>.mono fun _ t => ⟨t, JoinedIn.symm t⟩)
       (by intros;exact JoinedIn.trans ‹_› ‹_›) v i, fun _ n _ t => (JoinedIn.symm n).trans t⟩

def KillsNearbyLoops (V K : Set X) :=
 ∃ A, IsOpen A ∧ K ⊆ A ∧ A ⊆ V ∧ KillsLoops V A

lemma KillsNearbyLoops.union [T2Space X] [LocallyPathConnectedSpace X]
   (k : IsCompact K) (l : IsCompact L) (m : IsPreconnected (K∩L))
   (b : KillsNearbyLoops U K) (c : KillsNearbyLoops U L) :
   KillsNearbyLoops U (K ∪ L) := by
 obtain ⟨A, r, i, b, a⟩ := b
 obtain ⟨B, s, j, c, e⟩ := c
 obtain ⟨W, o, v, t⟩ := joinedIn_nhds m (r.inter s) (inter_subset_inter i j)
 obtain ⟨P, Q, d, d', k, l, w⟩ := exists_nhds_inter_subset k l o v
 exact ⟨_, (r.inter d).union (s.inter d'),
    union_subset_union (subset_inter i k) (subset_inter j l),
    union_subset (inter_subset_left.trans b) (inter_subset_left.trans c),
    fun H h => TrivialOnLoops.union h b c (a H h) (e H h) (r.inter d) (s.inter d')
      inter_subset_left inter_subset_left (fun _ i _ j =>
      t _ (w ⟨i.1.2, i.2.2⟩) _ (w ⟨j.1.2, j.2.2⟩))⟩

lemma homotopic_on_nhds [SmoothRetract X] {f : X → X}
    (d : ∀ x ∈ K, f x = x) (a : Continuous f) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ HomotopicOn id f U univ := by
 let V := {x | ∀t∈ timeInterval, SmoothAt interpolationMap ((t,x),f x)}
 have i {x} (m : x ∈ K) : x ∈ interior V := by
    apply mem_interior_iff_mem_nhds.mpr
    apply (OAI.Topology.Compactness.eventually_forall_of_prod_nhds isCompact_Icc)
    intro t e
    have s : Continuous (fun p : X × ℝ => ((p.2,p.1),f p.1)) := by fun_prop
    exact (s.tendsto (x, t)).eventually (SmoothAt.eventually (by dsimp; rw [d x m];exact interpolate_smoothAt ..))
 refine ⟨_, isOpen_interior, fun _ m => i m, interpolateMaps id f, ⟨?_, mapsTo_univ _ _, ?_,
       ?_, by simp⟩⟩
 · intro z v
   exact (SmoothAt.cont (interior_subset v.2 z.1 v.1) |>.comp
      (f:=fun p : ℝ × X => ((p.1,p.2),f p.2)) (by fun_prop)).continuousWithinAt
 · exact fun x _ => interpolate_zero ..
 exact fun x _ => interpolate_one ..

variable {Y : Type}
 [TopologicalSpace Y]

variable {f g : Y → X} {S : Set Y} {p : Time → Y}
    {G : Type} [Group G] {H : (Time → X) → G}

lemma PathCharacter.homotopy_invariance (h : PathCharacter U H) (w : HomotopicOn f g S U)
    (a : ContinuousInto p S) (e : p 0 = p 1) (j : H (g ∘ p) = 1) :
     H (f ∘ p) = 1 := by
 obtain ⟨v, t⟩ := w
 have m := h.square (p := fun z => v (z.1.val, p z.2))
    ⟨t.cont.comp_continuous (f := fun z : Time × Time => (z.1.val, p z.2))
      (continuous_subtype_val.comp continuous_fst |>.prodMk (a.continuous.comp continuous_snd))
       (fun z => ⟨z.1.prop, a.mem _⟩),
       fun z => t.maps (x := (z.1.val, p z.2)) ⟨z.1.prop, a.mem _⟩
         ⟩
 have f₁ (r) : v ((1 : Time).val, p r) = g (p r) := t.right (a.mem r)
 have f₀ (r) : v ((0 : Time).val, p r) = f (p r) := t.left (a.mem r)
 unfold comp at j
 simp only [e, f₀, f₁, j, mul_one] at m
 exact mul_right_cancel ((m).symm.trans (one_mul _).symm)

lemma KillsNearbyLoops.of_simplyConnected [SmoothRetract X] {r : X → Y} (a : Continuous f)
   (b : Continuous r) (e : LeftInverse r f)
   (t : ExtendsSpheres Y 2) : KillsNearbyLoops univ (range f) := by
 obtain ⟨V, o, i, w⟩ := homotopic_on_nhds (K := range f) (f := f ∘ r)
    (by rintro _ ⟨x, rfl⟩; exact congr_arg _ (e x)) (a.comp b)
 refine ⟨V, o, i, subset_univ _, ?_⟩
 intro G _ H h p c l
 exact h.homotopy_invariance (p := p) w c l (t.trivialTransport (b.comp c.continuous)
     (congr_arg r l) _
     (h.pullback a.continuousOn (mapsTo_univ f _)))

lemma KillsNearbyLoops.simplyConnected (a : KillsNearbyLoops (univ : Set X) univ) :
    ExtendsSpheres X 2 := by
 obtain ⟨_, _, i, d, j⟩ := a
 exact KillsLoops.fill (j.mono (subset_univ _) i)

end

end OAI.Geometry.DifferentialTopology.Surgery
