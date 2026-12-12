import OAI.Geometry.DifferentialTopology.Surgery.NormalDiskCharts

/-!
In a normal disk chart the transport around a small meridian is locally constant up to the sign of
the normal coordinates.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [Group G] {H : (Time → X) → G}

variable {W V : Set X} {x y : X} {f : RealPlane×RealPlane→X} {A B : Set RealPlane}

lemma IsNormalPatch.joinedIn (m : IsNormalPatch U W)
   (a : x ∈ U∩W)(b : y ∈ U∩W) :
   JoinedIn (U∩W) x y := by
   obtain ⟨A, B, f, n, rfl⟩ := m
   obtain ⟨q, p⟩ := n.inverseDiskChart
   have t := p.inv_mapsTo a
   have v := p.inv_mapsTo b
   have w : IsPathConnected (puncturedProduct A B) :=
     (n.convex_left.isPathConnected ⟨_, t.1⟩).prod
       (SmoothDimLE.isPathConnected_diff (OAI.Geometry.DifferentialTopology.smoothDimLE_of_countable (countable_singleton (0 : RealPlane)) (n := 0))
         (m := 2) realPlane_d (by decide) n.isOpen_right
         ⟨⟨_, n.zero_mem⟩, n.convex_right.isPreconnected⟩)
   have z := ((w.joinedIn _ t _ v).map (n.regular.cont.mono puncturedProduct_sub)).mono
        (image_subset_iff.mpr n.image)
   rwa[(p.inverse_symm x a.2).toSmoothLeftInverseAt.left_apply,
       (p.inverse_symm _ b.2).toSmoothLeftInverseAt.left_apply] at z

lemma NormalDiskChart.many (n : NormalDiskChart f U A B) (u : A.Nonempty) :
    (patchImage f A B \ U).Infinite := by
   let h := fun y => f (y, 0)
   have j : InjOn h A :=
     fun x i y j e => congr_arg Prod.fst (n.regular.inj ⟨i, n.zero_mem⟩ ⟨j, n.zero_mem⟩ e)
   obtain ⟨x, r⟩ := u
   refine ((infinite_of_mem_nhds x (n.isOpen_left.mem_nhds r)).image j).mono ?_
   rintro _ ⟨w, r, rfl⟩
   exact ⟨⟨_, ⟨r, n.zero_mem⟩, rfl⟩, (n.outside_iff _ ⟨r, n.zero_mem⟩).2 rfl⟩

lemma IsNormalPatch.many (n : IsNormalPatch U W) (a : W.Nonempty) :
    (W\U).Infinite := by
   obtain ⟨A, B, f, m, rfl⟩ := n
   obtain ⟨_, ⟨_, t, _⟩⟩ := a
   exact m.many ⟨_, t.1⟩

variable {z : RealPlane}

lemma normalDiskChart_of_chart (a : RegularAt f (z, 0))
    (e : ∀ᶠq in 𝓝 (z, 0), f q ∉ U ↔ q.2 = 0)
    (v : V∈𝓝 (f (z, 0))) :
    ∃A B, A∈𝓝 z ∧ NormalDiskChart f U A B ∧ patchImage f A B ⊆ V := by
  obtain ⟨P, r, j⟩ := a.toImmersionAt.inj
  obtain ⟨u, n, i⟩ :=
    Metric.mem_nhds_iff.mp ((a.eventually.and (show ∀ᶠt in 𝓝 (z, 0), t ∈ P from r)).and
     (e.and (a.smoothAt.cont.eventually v)))
  have w : ball z u ×ˢ ball (0 : RealPlane) u ⊆ ball (z, 0) u := fun _ t => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff];exact t
  refine ⟨_, _, ball_mem_nhds z n, ⟨isOpen_ball, isOpen_ball, convex_ball _ _, convex_ball 0 u,
    mem_ball_self n, ⟨fun x m => (i (w m)).1.1, j.mono (fun _ m => (i (w m)).1.2)⟩,
    fun _ m => (i (w m)).2.1⟩, image_subset_iff.2 fun _ m => (i (w m)).2.2⟩

lemma IsNormalPatch.shrink (m : IsNormalPatch U W) (u : x ∈ W) (h : x ∉ U) (v : V∈𝓝 x) :
   ∃T, IsNormalPatch U T ∧ x ∈ T ∧ T ⊆ V := by
  obtain ⟨A, B, f, n, rfl⟩ := m
  obtain ⟨⟨z, w⟩, i, rfl⟩ := u
  obtain rfl : w = 0 := (n.outside_iff _ i).1 h
  obtain ⟨C, D, r, s, a⟩ := normalDiskChart_of_chart (n.regular.regularAt _ i)
     ((show ∀ᶠq in 𝓝 (z, 0), q ∈ A×ˢB from (n.isOpen_left.prod n.isOpen_right).mem_nhds i).mono fun w j => n.outside_iff w j)
     v
  exact ⟨_, s.isNormalPatch, ⟨_, ⟨mem_of_mem_nhds r, s.zero_mem⟩, rfl⟩, a⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [Group G] {H : (Time → X) → G}

omit [SmoothRetract X] in
structure LocalContraction (U W : Set X) (x : X) (g : X×Time→X) : Prop where
 continuousOn : ContinuousOn g (W×ˢuniv)
 mapsTo : ∀x ∈ U∩W, ∀ t, t ≠ 0→g (x, t) ∈ U∩W
 at_one : ∀y ∈ W, g (y, 1) = y
 fixed : ∀t, g (x, t) = x
 at_zero : ∀y ∈ W, g (y, 0) = x

lemma subinterval_ne {t : Time} (a : t ≠ 0) (s : Time) : subinterval 1 t s ≠ 0 := by
   suffices w : 0 < (subinterval 1 t s).val from ne_of_gt w
   have w : 0 < t.val := lt_of_le_of_ne t.prop.1 (Ne.symm (Subtype.coe_injective.ne a))
   exact convex_Ioi (𝕜 := ℝ) (0 : ℝ) zero_lt_one w (sub_nonneg.mpr s.prop.2) s.prop.1 (by ring)

variable {W V : Set X} {x : X} {g : X×Time→X}

omit [SmoothRetract X] in
lemma LocalContraction.exists_uniform_time (n : LocalContraction U W x g) (c : V∈𝓝 x)
    {p : Time→X}(i : ContinuousInto p (U∩W)) :
    ∃t : Time, t ≠ 0 ∧ ∀s, g (p s, t) ∈ V := by
    have l := i.continuous
    have w : Continuous (fun z : Time×Time => g (p z.2, z.1)) := n.continuousOn.comp_continuous
        (l.comp continuous_snd |>.prodMk continuous_fst) fun _ => ⟨(i.mem _).2, trivial⟩
    have k :=
      OAI.Topology.Compactness.eventually_forall_of_prod_nhds (isCompact_univ (X := Time))
        (y := (0 : Time)) (q := fun t s => g (p s, t) ∈ V)
      (fun s _ => (w.tendsto (0, s)).eventually (by dsimp;rw [n.at_zero _ (i.mem _).2];exact c))
    obtain ⟨t, u, v⟩ := ((show ∀ᶠt in 𝓝[≠](0 : Time), t ≠ 0 from self_mem_nhdsWithin).and
       (k.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨t, u, fun s => v s trivial⟩

omit [SmoothRetract X] in
lemma LocalContraction.reduce (n : LocalContraction U W x g) (c : V∈𝓝 x)
    (h : PathCharacter U H)
    {b : X}(w : ∀t, g (b, t) ∈ V) :
    transportValues (U∩W) H b b ⊆ transportValues (U∩V) H b b := by
   rintro _ ⟨p, i, rfl, e, rfl⟩
   obtain ⟨t, v, d⟩ := n.exists_uniform_time c i
   let m : Time×Time→X := fun z => g (p z.1, subinterval 1 t z.2)
   have z := i.continuous
   have a : ContinuousInto m U :=
       ⟨n.continuousOn.comp_continuous
         (show Continuous (fun z : Time×Time => (p z.1, subinterval 1 t z.2)) by fun_prop)
         (fun _ => ⟨(i.mem _).2, trivial⟩), fun _ => (n.mapsTo _ (i.mem _) _ (subinterval_ne v _)).1⟩
   have j : ContinuousInto (fun s => m (s, 1)) (U∩V) :=
       ⟨a.continuous.comp (by fun_prop), fun s => ⟨a.mem _, by simpa[m] using d s⟩⟩
   have b : ContinuousInto (fun s => m (0, s)) (U∩V) :=
       ⟨a.continuous.comp (by fun_prop), fun _ => ⟨a.mem _, w _⟩⟩
   have l := h.square a
   have x := j.mem_transportSet (H := H)
   change _ ∈ transportValues _ _ (m (0, 1)) (m (1, 1)) at x
   have p0 (s):m (s,0)=p s:=by simp[m,n.at_one _ (i.mem s).2]
   have p1 (s):m (1,s)=m (0,s):=by simp[m,e]
   rw [p1] at x
   have y := (h.mono inter_subset_left).conj_mem b.mem_transportSet x
   simp only[p0, p1] at l
   rw [MulAut.conj_apply, ←l, mul_inv_cancel_right, p0] at y
   exact y

omit [SmoothRetract X] in
lemma LocalContraction.local_transport_subset (n : LocalContraction U W x g) (c : V∈𝓝 x)
   (h : PathCharacter U H)(r : x ∈ W) :
   ∀ᶠb in 𝓝 x, transportValues (U∩W) H b b ⊆ transportValues (U∩V) H b b := by
   have w :=
     OAI.Topology.Compactness.eventually_forall_of_prod_nhdsWithin (isCompact_univ (X := Time))
       (m := 𝓝[W] x) (p := fun b t => g (b, t) ∈ V)

   · specialize w (fun t i => by
        rw[←nhdsWithin_prod_eq]
        exact (n.continuousOn _ ⟨r,i⟩).eventually (show ∀ᶠ y in 𝓝 (g (x,t)), y∈V by rw[n.fixed];exact c))
     refine (eventually_nhdsWithin_iff.mp w).mono (fun b i m j => ?_)
     refine n.reduce c h (fun t => i ?_ t trivial) j
     obtain ⟨p, v, h', -⟩ := j
     exact h' ▸ (v.mem _).2

variable {A B : Set RealPlane} {q : X→RealPlane×RealPlane} {f : RealPlane×RealPlane→X}

lemma InverseDiskChart.localContraction (n : InverseDiskChart f U A B q) (d : x ∈ patchImage f A B)
  (w : x ∉ U) : ∃g, LocalContraction U (patchImage f A B) x g := by
 let y : X×Time→RealPlane×RealPlane := fun z => (1-z.2.val) • q x+z.2.val • q z.1
 have v : MapsTo y (patchImage f A B ×ˢ univ) (A×ˢB) := fun z i =>
    n.convex_left.prod n.convex_right (n.maps_back _ d) (n.maps_back _ i.1) (sub_nonneg.mpr z.2.prop.2)
      z.2.prop.1 (by ring)
 have c : ContinuousOn y (patchImage f A B ×ˢuniv) := by
    have l : ContinuousOn (q∘Prod.fst) (patchImage f A B×ˢ(univ : Set Time)) := ContinuousOn.comp
      (t := patchImage f A B) (fun x m => (n.inverse_symm x m).smoothAt.cont.continuousWithinAt)
      continuousOn_fst fun _ m => m.1
    exact (continuousOn_const.sub (continuous_subtype_val.comp continuous_snd).continuousOn).smul
        continuousOn_const |>.add ((continuous_subtype_val.comp continuous_snd).continuousOn.smul l)
 refine ⟨f ∘ y,n.regular.cont.comp c v,?_,fun b m=>by simp[y,(n.inverse_symm b m).toSmoothLeftInverseAt.left_apply],
        ?_,fun _ _=> by simp[y,(n.inverse_symm _ d).toSmoothLeftInverseAt.left_apply]⟩
 · intro z i t u
   have r : (q z).2 ≠ 0 := fun a => (n.mem_iff i.2).mpr a i.1
   have p : (y (z, t)).2 ≠ 0 := by
      have : t.val ≠ 0 := Subtype.coe_injective.ne u
      simpa [y, (n.mem_iff d).mp w] using smul_ne_zero this r
   have b : y (z, t) ∈ A×ˢB := v ⟨i.2, trivial⟩
   exact ⟨not_not.mp (mt (n.outside_iff _ b).mp p), mem_image_of_mem f b⟩
 intro t
 simp[y, ←add_smul, (n.inverse_symm _ d).toSmoothLeftInverseAt.left_apply]

lemma IsNormalPatch.local_transport_subset (m : IsNormalPatch U W) (h : PathCharacter U H)
  (i : x ∈ W)(w : x ∉ U) (c : V∈𝓝 x) :
   ∀ᶠb in 𝓝 x, transportValues (U∩W) H b b ⊆ transportValues (U∩V) H b b := by
  obtain ⟨_, _, f, n, rfl⟩ := m
  obtain ⟨q, k⟩ := n.inverseDiskChart
  exact (k.localContraction i w).choose_spec.local_transport_subset c h i

def LocallyTrivial (U : Set X) (H : (Time→X)→G) (x : X) := ∃V∈𝓝 x, TrivialOnLoops H (U∩V)

variable {d : RealPlane}

lemma NormalDiskChart.local_meridians (n : NormalDiskChart f U A B) (c : d ∈ A)
   (j : V∈𝓝 (f (d, 0))) :
   ∀ᶠr in 𝓝[>]0, ContinuousInto (Surgery.transverseSlice f d ∘ squareLoop 0 r) (U∩V) := by
   have y := n.normalSlice_mapsTo c
   have w : ContinuousAt (Surgery.transverseSlice f d) 0 :=
     (n.regular.regularAt _ ⟨c, n.zero_mem⟩).smoothAt.cont.comp
      (continuous_const.prodMk continuous_id).continuousAt
   have b := inter_mem (puncture_nhds (n.isOpen_right.mem_nhds n.zero_mem))
     (mem_nhdsWithin_of_mem_nhds (w.tendsto j))
   exact (squareLoop_small b).mono fun _ i => i.comp_right (y.1.mono inter_subset_left)
       fun _ v => ⟨(y.2 v.1).1, v.2⟩

lemma IsNormalPatch.trivialOnLoops (m : IsNormalPatch U W) (h : PathCharacter U H)
   (c : x ∈ W)(u : x ∉ U)(k : LocallyTrivial U H x) : TrivialOnLoops H (U∩W) := by
   obtain ⟨A, B, f, n, rfl⟩ := m
   obtain ⟨⟨y, z⟩, p, rfl⟩ := c
   have e : z = 0 := (n.outside_iff _ p).mp u
   subst z
   obtain ⟨V, b, t⟩ := k
   intro p'
   exact n.trivialOnLoops p.1 h <| (n.local_meridians p.1 b |>.mono fun _ i=> t i (by simp [squareLoop_closed])).frequently

lemma IsNormalPatch.trivial_iff (m : IsNormalPatch U W) (h : PathCharacter U H)
   (c : x ∈ W)(u : x ∉ U) : LocallyTrivial U H x ↔ TrivialOnLoops H (U∩W) :=
   ⟨fun k => m.trivialOnLoops h c u k, fun z => ⟨_, m.isOpen.mem_nhds c, z⟩⟩

variable {p : RealPlane→X} {z : RealPlane}

lemma LocallyTrivial.eventually_meridian_eq_one (k : LocallyTrivial U H (p z)) (s : SmoothAt p z)
 (i : ∀ᶠy in 𝓝 z, p y ∉ U→y = z) :
  ∀ᶠr in 𝓝[>]0, H (p∘squareLoop z r) = 1 :=
  let ⟨_, t, k'⟩ := k
  (squareLoop_in_exterior s t i).mono fun _ w => k' w (by simp [squareLoop_closed])

lemma InverseDiskChart.locallyTrivial (m : InverseDiskChart f U A B q)
   (h : PathCharacter U H)(i : p z ∈ patchImage f A B)(c : p z ∉ U)
   (s : SmoothAt p z) (a : RegularAt ((Prod.snd ∘ q)∘p) z)
   (d : ∃ᶠr in 𝓝[>]0, H (p∘squareLoop z r) = 1) :
   LocallyTrivial U H (p z) := by
   obtain w := (m.maps_back _ i)
   refine ⟨patchImage f A B, m.toNormalDiskChart.isNormalPatch.isOpen.mem_nhds i,
       m.toNormalDiskChart.trivialOnLoops w.1 h ?_⟩
   exact (d.and_eventually (m.transport_sign w.1 i c s a h)).mono fun r j => by
      obtain ⟨t, _, e⟩ := j.2
      have k := (map_eq_one_iff (MulAut.conj t) (MulAut.conj t).injective).mp (e.symm.trans j.1)
      rcases Int.units_eq_one_or (detSign (ambientDeriv ((Prod.snd∘q)∘p) z)) with l|l <;>
         rw[l] at k <;> simpa using k

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Consistent orientations along a sheet. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [CommGroup G] {H : (Time → X) → G}

variable {μ : X→RealPlane} {x : X}

lemma NormalCoordinate.square_chart (a : NormalCoordinate U μ x) (d : localDim x = 4) :
 ∃k : X→RealPlane, RegularAt (fun y => (k y, μ y)) x := by
 obtain ⟨l, n⟩ := a.surjectiveDeriv.exists_kernel_chart a.smoothAt
 have w := n.dim_eq
 rw[localDim_split, realPlane_d _, localDim_low, d] at w

 let e := ContinuousLinearEquiv.ofFinrankEq (F := RealPlane)
     (show _ = finrank ℝ RealPlane from (add_left_cancel (a := 2) (by rw[←w];simp[RealPlane])))
 have i : RegularAt (fun p : RealPlane×_ => (e p.2, p.1)) (μ x, l x) :=
    ((SmoothInverseAt.id (μ x)).regularAt.prodMap (RegularAt.lin e _)).compWith
       (SmoothInverseAt.regularAt (f := Prod.swap) (g := Prod.swap)
          ⟨⟨by unfold Prod.swap;fun_prop, by unfold Prod.swap;fun_prop, .of_forall fun _ => rfl⟩,
              .of_forall fun _ => rfl⟩)
 exact ⟨e∘l, n.compWith i⟩

lemma NormalCoordinate.exists_inverseChart (a : NormalCoordinate U μ x) (d : localDim x = 4) :
 ∃(k : X→RealPlane)(f : RealPlane×RealPlane→X)(A B : Set RealPlane),
   x ∈ patchImage f A B ∧ InverseDiskChart f U A B (fun y => (k y, μ y)) := by
 obtain ⟨k, n⟩ := a.square_chart d
 let q := fun y => (k y, μ y)
 obtain ⟨f, v⟩ := n.smoothInverseAt
 have e : q x = (k x, 0) := Prod.ext rfl a.zero
 have s : SmoothInverseAt f q (k x, 0) := e ▸ v.flip
 have r :=
   (v.smooth_inverse.cont.eventually (show ∀ᶠt in 𝓝 (f (q x)), t ∉ U ↔ μ t =
         0 from v.left_apply.symm ▸ a.outside_iff)).and
       v.flip.left
 have w : ∀ᶠp in 𝓝 (k x, 0), f p ∉ U ↔ p.2 = 0 := by
   rw [←e]
   exact r.mono fun y j => j.1.trans (iff_of_eq
     (congr_arg (·=0) (show μ (f y) = y.2 from congr_arg Prod.snd j.2)))

 obtain ⟨u, b, h⟩ := Metric.mem_nhds_iff.mp (w.and s.eventually)
 let A := ball (k x) u
 let B := ball (0 : RealPlane) u
 have y : A×ˢB ⊆ ball (k x, 0) u := fun z t => by
    rw[mem_ball, Prod.dist_eq, max_lt_iff];exact t
 have S : InjectiveRegularOn f (A×ˢB) :=
   ⟨fun _ t => (h (y t)).2.regularAt, fun _ t _ i e =>
     (h (y t)).2.left_apply.symm.trans ((congr_arg q e).trans (h (y i)).2.left_apply)⟩
 exact ⟨k, f, A, B, ⟨(k x, 0), ⟨mem_ball_self b, mem_ball_self b⟩, e ▸ v.left_apply⟩,
       ⟨isOpen_ball, isOpen_ball, convex_ball .., convex_ball .., mem_ball_self b, S, fun _ i => (h (y i)).1⟩,
       (by rintro _ ⟨z, i, rfl⟩;change q (f z) ∈ _;rw[(h (y i)).2.left_apply];exact i),
       fun _ i => (h (y i)).2,
       (by rintro _ ⟨_,i,rfl⟩;exact (h (y i)).2.flip)⟩

def SignedMeridians (μ : X→RealPlane) (H : (Time→X)→G) (x : X) (g : G) :=
 ∀{f : RealPlane→X}{z}, f z = x→ SmoothAt f z→RegularAt (μ∘f) z→
   ∀ᶠr in 𝓝[>]0, H (f∘squareLoop z r) = g ^ (detSign (ambientDeriv (μ∘f) z) : ℤ)

variable {g l : G}

lemma NormalCoordinate.exists_localSection (a : NormalCoordinate U μ x) :
 ∃f : RealPlane→X, f 0 = x ∧ SmoothLeftInverseAt f μ 0 := by
 obtain ⟨f, s, n⟩ := a.surjectiveDeriv.exists_local_section a.smoothAt
 rw[a.zero] at s n
 exact ⟨f, s, n⟩

lemma SignedMeridians.ray {f : RealPlane→X}
 (h : SignedMeridians μ H x g)(e : f 0 = x)(m : SmoothLeftInverseAt f μ 0) :
 ∀ᶠr in 𝓝[>]0, H (f∘squareLoop 0 r) = g := by
 have t := h e m.smoothAt ((SmoothInverseAt.id _).regularAt.congr m.left)
 have v : ambientDeriv (μ∘f) 0 = (1 : RealPlane→L[ℝ] RealPlane) :=
    (ambientDeriv_congr m.left).trans (tangentProj_euclidean _)
 rwa [v, detSign_one, Units.val_one, zpow_one] at t

lemma SignedMeridians.unique (a : NormalCoordinate U μ x) (c : SignedMeridians μ H x g)
    (d : SignedMeridians μ H x l) :
    g = l := by
 obtain ⟨f, w, q⟩ := a.exists_localSection
 obtain ⟨_, p, t⟩ := ((c.ray w q).and (d.ray w q)).exists
 exact p.symm.trans t

lemma NormalCoordinate.locally_constant_meridian (a : NormalCoordinate U μ x)
    (h : PathCharacter U H) (d : localDim x = 4) :
    ∃g, ∀ᶠy in 𝓝 x, y ∉ U→SignedMeridians μ H y g := by
 obtain ⟨k, p, A, B, ix, m⟩ := a.exists_inverseChart d
 obtain ⟨z, u, w⟩ := ix
 let b := transverseSlice p z.1
 have t := m.toNormalDiskChart.normalSlice_mapsTo u.1
 have r := squareLoop_conjugate (h.pullback t.1 (MapsTo.mono t.2 Subset.rfl inter_subset_left))
      (puncture_nhds (m.isOpen_right.mem_nhds m.zero_mem))
 obtain ⟨v, e⟩ := r.exists
 have y : ∀ᶠu in 𝓝 x, u ∈ patchImage p A B := m.toNormalDiskChart.isNormalPatch.isOpen.mem_nhds
      ⟨z, u, w⟩

 refine ⟨H (b∘squareLoop 0 v), ?_⟩
 filter_upwards [y] with x j n f s l c r'
 subst x
 filter_upwards[e, m.transport_sign u.1 j n c r' h] with w d a
 obtain ⟨_, -, o⟩ := d
 obtain ⟨_, -, p⟩ := a
 simp only[MulAut.conj_apply, mul_inv_cancel_comm] at p o
 rw[p, ←o]
 rfl

lemma NormalCoordinate.notMem (a : NormalCoordinate U μ x) : x ∉ U :=
  a.outside_iff.self_of_nhds.2 a.zero

lemma meridians_constant {S : Set X}
 (p : IsPreconnected S)
 (a : ∀x ∈ S, NormalCoordinate U μ x)
 (d : HasDimension X 4)
 (h : PathCharacter U H) : ∃g, ∀x ∈ S, SignedMeridians μ H x g := by
   by_cases y : S.Nonempty
   swap
   · rw[Set.not_nonempty_iff_eq_empty.mp y];exact ⟨1, by simp⟩
   obtain ⟨x, i⟩ := y
   obtain ⟨b, r⟩ := (a x i).locally_constant_meridian h (d _)
   refine ⟨b, fun y j => ?_⟩
   refine p.induction₂' (fun x y => SignedMeridians μ H x b→SignedMeridians μ H y b)
     ?_ (fun _ _ _ _ _ _ X Y t => Y (X t)) i j
     (r.self_of_nhds (a x i).notMem)

   intro y j
   obtain ⟨q, v⟩ := (a y j).locally_constant_meridian h (d _)
   filter_upwards[v.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z t u
   have w1 : SignedMeridians μ H y q := v.self_of_nhds (a y j).notMem
   have w2 : SignedMeridians μ H z q := t (a z u).notMem
   exact ⟨fun n => SignedMeridians.unique (a _ j) w1 n ▸ w2, fun n => SignedMeridians.unique
       (a _ u) w2 n ▸ w1⟩

lemma SignedMeridians.locallyTrivial (a : NormalCoordinate U μ x) (d : localDim x = 4)
   (h : PathCharacter U H)(t : SignedMeridians μ H x 1) : LocallyTrivial U H x := by
 obtain ⟨_, _, _, _, i, m⟩ := a.exists_inverseChart d
 obtain ⟨f, y, q⟩ := a.exists_localSection
 subst x
 exact m.locallyTrivial h i a.notMem q.smoothAt
    ((SmoothInverseAt.id (0 : RealPlane)).regularAt.congr q.left)
    (SignedMeridians.ray t rfl q).frequently

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Protected transverse square. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}[TopologicalSpace X][SmoothRetract X]
/-- A transverse square with a marked loop. -/
structure ProtectedMeridian (U : Set X) (μ : X→RealPlane) (x : X) (S : Set X) (p : Time→X) :
    Prop where

 mem : x ∈ S
 punctured_subset : S \ {x} ⊆ U
 compact : IsCompact S
 dim_le : SmoothDimLE 2 S
 supported : ContinuousInto p (U∩S)
 loop : p 1 = p 0
 generates :
   ∀V, S \ {x} ⊆ V → NormalCoordinate V μ x →
   ∀{G : Type}[Group G]{H : (Time→X)→G}, PathCharacter V H→H p = 1→ LocallyTrivial V H x

variable {U : Set X} {x : X} {μ : X→RealPlane} {W : Set X}

lemma NormalCoordinate.protectedMeridian (a : NormalCoordinate U μ x) (d : localDim x = 4)
    (i : W∈𝓝 x) :
   ∃S p, ProtectedMeridian U μ x S p ∧ S ⊆ W := by
 obtain ⟨f, y, b⟩ := a.exists_localSection
 subst x
 obtain ⟨r, h, t⟩ := nhds_basis_closedBall.mem_iff.mp
   (b.smoothAt.eventually.and ((b.smoothAt.cont.eventually (a.outside_iff.and i)).and b.left))

 let A := closedBall (0 : RealPlane) r
 let S := f '' A
 let L := A \ {0}

 have s z (u : z ∈ A) : f z ∉ U ↔ z = 0 := (t u).2.1.1.trans (iff_of_eq
       (congr_arg (·=0) (show μ (f z) = z from (t u).2.2)))
 have c : ContinuousOn f A := fun _ n => (t n).1.cont.continuousWithinAt
 have v : MapsTo f L (U∩S) := fun z m =>
     ⟨not_not.mp fun u => m.2 ((s z m.1).mp u),
       ⟨_, m.1, rfl⟩⟩

 have j :
     InteriorPunctures L {0} (radiusRange (0 : RealPlane).1 r h)
       (radiusRange (0 : RealPlane).2 r h) := by
    constructor
    · simp[rectInterior, interior_eq_ball, h]
    rw[rect_ball]
    exact fun _ p => ⟨p.1, by simpa using p.2⟩

 have e := contour_crop 0 h
 have a₁: ContinuousInto (squareLoop 0 r) L:=by rw [squareLoop,e];exact j.supported_boundary.supported_boundary
 refine ⟨S, f ∘ squareLoop 0 r,
    ⟨⟨0, mem_closedBall_self h.le, rfl⟩,
      ?_,
      (isCompact_closedBall ..).image_of_continuousOn c,
      smoothDimLE_source _ (fun _ u => (t u).1) (fun z _ => le_of_eq (realPlane_d z)),
      a₁.comp_right (c.mono sdiff_subset) v,
      congr_arg f (squareLoop_closed _), ?_⟩,
      image_subset_iff.mpr fun _ u => (t u).2.1.2⟩

 · rintro _ ⟨⟨z, m, rfl⟩, u⟩
   exact (v ⟨m, fun w => u (congr_arg f (mem_singleton_iff.mp w))⟩).1
 intro V v₂ w G _ H k l
 have n := k.pullback (c.mono (sdiff_subset (t := {0}))) (show MapsTo f L V from fun z u =>
     v₂ ⟨(v u).2, fun e => a.notMem (e ▸ (v u).1)⟩)
 obtain ⟨_, _, _, _, u, p⟩ := w.exists_inverseChart d
 refine p.locallyTrivial k u w.notMem b.smoothAt ((DifferentialTopology.RegularAt.id _).congr
     b.left)
    (Eventually.frequently ?_)
 filter_upwards[self_mem_nhdsWithin, (eventually_le_nhds h).filter_mono nhdsWithin_le_nhds]
    with t (ht : 0 < t) v
 obtain ⟨g, _, m⟩ := contour_transportValues n j t ht
    (by rw[rect_ball];exact closedBall_subset_closedBall v)
 rw [←contour_val n j.supported_boundary, ←e] at m
 exact (MulAut.conj g).injective (m.symm.trans (l.trans (map_one _).symm))

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Additive reading of a rectangle relation. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [CommGroup G] {H : (Time → X) → G}

omit [SmoothRetract X] in lemma boundary_eq_prod_meridians
  {x y : OrientedInterval}{K : Finset RealPlane} {n : RealPlane→G}{f : RealPlane→X}
  (h : PathCharacter U H)(c : ContinuousOn f (rect x y))
  (p : InteriorPunctures (f ⁻¹' U) K x y)
  (a : ∀z ∈ K, ∀ᶠr in 𝓝[>]0, H (f∘squareLoop z r) = n z) :
  H (f ∘ contour x y)=∏z ∈ K, n z := by
   have t : UnionProduct K (fun L => {∏z ∈ L, n z}) :=
      ⟨by simp, fun _ _ j l r => by simp[Finset.prod_union j, mem_singleton_iff.mp l, mem_singleton_iff.mp r]⟩
   have w: f (lowerLeft x y)∈U:=by rw[←contour_zero];exact p.supported_boundary.supported_boundary.mem 0
   have u := boundary_transport_in_product h c p t (fun z i => (a z i).mono fun _ v _ _ => by
      simp [MulAut.conj_apply, mul_inv_cancel_comm, v]) _ (h.one_mem w)
   simpa using u

lemma killsLoops_near {x : X} (o : U∈𝓝 x) :
 ∃W∈𝓝 x, KillsLoops U W := by
 let g : ℝ×X→X := fun p => interpolate p.1 x p.2
 have l(t : ℝ) : SmoothAt g (t, x) := by
   exact (SmoothAt.fst (t, x) |>.mk (SmoothAt.away _ x) |>.mk (SmoothAt.snd _)).compWith
     (interpolate_smoothAt _ _)
 have v : ∀ᶠy in 𝓝 x, ∀t ∈ timeInterval, SmoothAt g (t, y) ∧ g (t, y) ∈ U :=
    (OAI.Topology.Compactness.eventually_forall_of_prod_nhds isCompact_Icc) (fun t _ => ((continuous_swap.tendsto (x, t)).eventually)
       ((l t).eventually.and ((l t).cont.eventually (by rw [show g (t,x)=x by simp [g]];exact (show ∀ᶠp in 𝓝 x,p∈U from o)))))
 obtain ⟨W, d, s⟩ := v.exists_mem
 have z : DifferentialTopology.HomotopicOn (fun _ => x) id W U :=
    ⟨g, ⟨fun a i => (s _ i.2 _ i.1).1.cont.continuousWithinAt,
       fun _ i=>(s _ i.2 _ i.1).2,by simp [EqOn,g],by simp [EqOn,g],by simp⟩⟩
 refine ⟨W, d, fun {_ _} _ h _ i e => ?_⟩
 obtain ⟨a, _, j⟩ := HomotopicOn.conjugate h z.swap i e.symm
 simpa[comp_def, h.const _ (mem_of_mem_nhds o)] using j

lemma prod_meridians_eq_one
  {K : Finset RealPlane} {n : RealPlane→G}{f : RealPlane→X}{x : X}
  (h : PathCharacter U H)(c : Continuous f)
  (p : ∀x, x ∈ K ↔ f x ∉ U)
  (t : Tendsto f (cocompact RealPlane) (𝓝 x))(i : U∈𝓝 x)
  (a : ∀z ∈ K, ∀ᶠr in 𝓝[>]0, H (f∘squareLoop z r) = n z) :
  (∏z ∈ K, n z) = 1 := by
  obtain ⟨W, w, q⟩ := killsLoops_near i
  obtain ⟨T, l, b⟩ := mem_cocompact.mp (t w)
  let A := T∪(K : Set RealPlane)
  obtain ⟨u, j⟩ := ((l.union K.finite_toSet.isCompact).isBounded.subset_ball (0 : RealPlane))
  let r := max u 1
  have y : 0 < r := zero_lt_one.trans_le (le_max_right ..)
  let z := radiusRange 0 r y
  have m : A ⊆ rectInterior z z := fun x k => by
    have L := ball_subset_ball (le_max_left u 1) (j k)
    rw[mem_ball, Prod.dist_eq, max_lt_iff] at L
    simpa only [rectInterior, z, interior_eq_ball] using (show x ∈ ball (0 : ℝ) r×ˢ ball
        (0 : ℝ) r from L)

  have g : InteriorPunctures (f ⁻¹' U) K z z :=
    ⟨fun _ n => m (.inr n), fun _ n => not_not.mp (mt (p _).2 n.2)⟩
  rw [←boundary_eq_prod_meridians h c.continuousOn g a]
  exact q H h ((contour_rectBoundary z z).comp_right c.continuousOn
       (fun _ n => b (fun i => n.2 (m (.inl i)))))
       (by simp[contour_zero, contour_one])

end

end OAI.Geometry.DifferentialTopology.Surgery
