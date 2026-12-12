import OAI.Geometry.Skein.ArityExtension.SeparatingCuts

/-!
Contracting loops in a punctured chart lets us fix marked points throughout an isotopy and factor
the motion away from a separating wall.
-/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open SeparatingCut.Radial
variable (P : AmbientBall S) (d t : Normal)

def modelWalls := closedDisk 4 ∩ {v:AmbientSpace|d v=0 ∨ t v=0}

lemma image_modelWalls :
    P.chart '' modelWalls d t = wall P d ∪ wall P t := by
  ext x
  rcases em (x∈P.body) with (⟨x,h,rfl⟩|g)
  · rw[P.chart.injOn_source.mem_image_iff (show modelWalls d t ⊆
          P.chart.source from inter_subset_left.trans P.disk_subset_source)
        (P.disk_subset_source h)]
    have j : P.chart x ∈ P.body := mem_image_of_mem P.chart h
    simp [wall, height, j, modelWalls, h]; erw [P.chart.symm_apply_apply (P.disk_subset_source h)]
  exact iff_of_false (mt (fun w => image_mono (s := modelWalls d t) inter_subset_left w) g)
    (mt (fun w => union_subset (s := wall P d) inter_subset_left (t := wall P t) inter_subset_left w) g)

lemma isClosed_image_modelWalls : IsClosed (P.chart '' modelWalls d t) :=
  image_modelWalls P d t ▸ isClosed_wall.union isClosed_wall

lemma smul_mem_modelWalls {d t : Normal} {z : AmbientSpace} {r : ℝ} (h : r ∈ Icc (0 : ℝ) 1)
    (v : z ∈ modelWalls d t) :
    r•z ∈ modelWalls d t := ⟨scale_mem h v.1, by cases v.2 <;> simp [map_smul, *]⟩

namespace WallContraction

def ContractsRel (P : AmbientBall S) (d t : Normal) (A : Set S.X) (k : ℝ → ℝ) : Prop :=
  ∃ γ : SmoothFamily S, γ.step 0 = PositiveDiffeomorph.refl S ∧
    (∀ x ∈ A, ∀ᶠ y in 𝓝 x, ∀ s, (γ.step s).f y = y) ∧
    (∀ s, k s ∈ Icc (0 : ℝ) 1) ∧
    ∀ s v, v ∈ modelWalls d t → (γ.step s).f (P.chart v) = P.chart (k s • v)

lemma exists_contraction (A) (ho : IsClosed A) (ha : Disjoint A (P.chart '' modelWalls d t)) :
    ∃ k, k 1 < 1 ∧ ContractsRel P d t A k := by
  have u : Disjoint (A ∪ P.chart.targetᶜ) (P.chart '' modelWalls d t) :=
    Set.disjoint_union_left.mpr ⟨ha, Set.disjoint_left.mpr fun _ j v => j (P.body_sub_target (image_mono inter_subset_left v))⟩
  obtain ⟨χ, h, _, e, f⟩ :=
    Manifold.exists_smooth_cutoff (𝓡 4) (ho.union P.chart.open_target.isClosed_compl)
    (isClosed_image_modelWalls P d t) u
  have q := FamilyInverse.exists_local_route (shrink_sm P h (fun x hx => e x (Or.inr hx)))
    (shrink_thru P χ)
  obtain ⟨z, ⟨a, b⟩, γ, c, r⟩ :=
    ((show ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT zero_lt_one).and
    (q.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨fun s => 1-smoothInterpolate 0 z s, ?_, γ, c, ?_, ?_, ?_⟩
  · simp only [smoothInterpolate_one]; exact sub_lt_self _ a
  · intro x hx
    filter_upwards [e x (Or.inl hx)] with y g s
    exact (r s y).trans (shrink_eq P χ _ g)
  · intro s
    obtain ⟨v, w⟩ := transition_mem s
    simp only [smoothInterpolate, towards, sub_zero, zero_add, mem_Icc]
    constructor <;> nlinarith
  · intro s v j
    have l := (f _ (mem_image_of_mem _ j)).self_of_nhds
    rw [r]
    simp [Radial.shrink, P.chart.mem_target (P.disk_subset_source j.1), P.disk_subset_source j.1,
        scaled, l]

variable {P d t} {k : ℝ → ℝ} {A}

lemma ContractsRel.pow (h : ContractsRel P d t A k) (n : ℕ) :
    ContractsRel P d t A (fun s => k s ^ n) := by
  induction n with
  | zero =>
    refine ⟨SmoothFamily.still (PositiveDiffeomorph.refl S), rfl,
        fun _ _ => Eventually.of_forall fun _ _ => rfl,
      by simp, fun s v _ => by simp only [pow_zero,one_smul]; rfl⟩
  | succ n ih =>
    obtain ⟨γ, g, e, u, r⟩ := h
    obtain ⟨β, b, e', u', r'⟩ := ih
    refine ⟨γ.trans β, by simp [SmoothFamily.trans, g, b], ?_, ?_, ?_⟩
    · intro x j
      filter_upwards [e x j, e' x j] with y v w s
      show (β.step s).f ((γ.step s).f y) = y
      rw [v, w]
    · intro s
      exact ⟨pow_nonneg (u s).1 _, pow_le_one₀ (u s).1 (u s).2⟩
    · intro s v j
      show (β.step s).f ((γ.step s).f (P.chart v)) = P.chart (k s ^ n.succ • v)
      rw [r s v j, r' s _ (smul_mem_modelWalls (u s) j), smul_smul, pow_succ]

/-- Route supported away from A, compressing a port. -/
lemma exists_contraction_into {U} (hA : IsClosed A) (ha : Disjoint A (P.chart '' modelWalls d t))
    (hu : U ∈ 𝓝 (P.chart 0)) :
    ∃ γ : SmoothFamily S, γ.step 0 = PositiveDiffeomorph.refl S ∧
      (∀ x ∈ A, ∀ᶠ y in 𝓝 x, ∀ s, (γ.step s).f y = y) ∧
      (∀ s, MapsTo (γ.step s).f (P.chart '' modelWalls d t) (P.chart '' modelWalls d t)) ∧
        MapsTo (γ.step 1).f (P.chart '' modelWalls d t) U := by
  obtain ⟨k, l, h⟩ := exists_contraction P d t A hA ha
  obtain ⟨δ, d, v⟩ := Metric.mem_nhds_iff.mp
    ((P.chart.continuousAt (P.disk_subset_source (by simp [closedDisk]))).preimage_mem_nhds hu)
  obtain ⟨n, f⟩ := exists_pow_lt_of_lt_one d l
  obtain ⟨γ, c, u, r, q⟩ := h.pow n
  refine ⟨γ, c, u, ?_, ?_⟩
  · rintro s _ ⟨x, j, rfl⟩
    rw [q s x j]
    exact mem_image_of_mem _ (smul_mem_modelWalls (r s) j)
  · rintro _ ⟨x, j, rfl⟩
    rw [q _ x j]
    exact v (by simpa using (norm_scale (r 1).1 j.1).trans_lt f)

end WallContraction

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

namespace RelativeIsotopy
open BallIsotopy BallIsotopy.LoopContraction CoreLoop
open scoped unitInterval
variable {U : Set S.X}
    {x : S.X} {u : ℝ → S.X}

private lemma exists_smooth_contraction (D : GlobalRadialChart S) (sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ u)
    (z : u 0 = x) (w : u 1 = x)
    (p : range u ⊆ D.region) :
    ∃ f, IsSmoothContraction x u f ∧ range f ⊆ D.region := by
  have t : x ∈ D.chart.target := p ⟨0, z⟩
  let g (q : Plane) := D.chart.symm (u (reparam q.2))
  let y := D.chart.symm x
  let l := fun q : Plane => D.chart (g q + q.1 • (y - g q))
  have h : ContDiff ℝ ∞ (fun q : Plane => g q + q.1 • (y - g q)) := by
    have v : ContDiff ℝ ∞ g := by
      apply ContMDiff.contDiff
      exact fun r => (D.chart.symm.contMDiffAt (p (mem_range_self (reparam r.2)))).comp r
        (sm.comp (contDiff_reparam.comp contDiff_snd).contMDiff).contMDiffAt
    exact v.add (contDiff_fst.smul (contDiff_const.sub v))
  have v : ContMDiff 𝓘(ℝ, Plane) (𝓡 4) ∞ l :=
    fun r => (D.chart.contMDiffAt (D.source_eq.symm ▸ trivial)).comp _ h.contMDiff.contMDiffAt
  refine ⟨l, ⟨v, ?_, ?_, ?_, ?_⟩, range_subset_iff.mpr fun _ => D.chart.mem_target
      (D.source_eq.symm ▸ trivial)⟩
  · intro s; unfold l g; rw[show (0, s).1 = (0 : ℝ) from rfl, zero_smul, add_zero]; exact D.chart.apply_symm_apply (p (mem_range_self _))
  · intro s; unfold l y; rw[show (1, s).1 = (1 : ℝ) from rfl, one_smul, add_sub_cancel, D.chart.apply_symm_apply t]
  · intro s; unfold l y g; dsimp only; rw [reparam_zero, z, sub_self, smul_zero, add_zero, D.chart.apply_symm_apply t]
  intro s; unfold l y g; dsimp only; rw [reparam_one, w, sub_self, smul_zero, add_zero, D.chart.apply_symm_apply t]

private lemma exists_outside_range {f : Plane→S.X} (sm : ContMDiff 𝓘(ℝ, Plane) (𝓡 4) ∞ f) {y : S.X}
    {p : S.X → Prop} (v : ∀ᶠ z in 𝓝 y, p z) :
    ∃ z, p z ∧ z ∉ range f := by
  let a := ofChartAt AmbientSpace S.X y
  have i : y ∈ a.source := mem_ofChartAt_source _ _ _
  let X := f ⁻¹' a.source
  have h : dimH ((a∘f) '' X) < Module.finrank ℝ AmbientSpace := by
    refine lt_of_le_of_lt ((dimH_image_le_of_locally_lipschitzOn ?_).trans
      ((dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank Plane))) ?_
    · intro x m
      obtain ⟨c, r, e, s⟩ := (((a.contMDiffAt (x := f x) m).comp _ (sm x)).contDiffAt.of_le
        (by simp : (1:WithTop ℕ∞)≤∞)).exists_lipschitzOnWith
      exact ⟨c, r, nhdsWithin_le_nhds e, s⟩
    norm_num [AmbientSpace, Euclidean, Plane, Module.finrank_prod]
  have g := dense_compl_of_dimH_lt_finrank h
  have m := a.mem_target i
  have b :=
    (a.open_target.eventually_mem m).and ((a.symm.continuousAt m).eventually
        ((a.symm_apply_apply i).symm ▸ v))
  let U := {z|z∈a.target ∧ p (a.symm z)}
  obtain ⟨q, n, r⟩ := g.exists_mem_open isOpen_interior
    (show (interior U).Nonempty from ⟨_, mem_interior_iff_mem_nhds.mpr b⟩)
  obtain ⟨u, l⟩ := (show q ∈ U from interior_subset r)
  refine ⟨_, l, ?_⟩
  rintro ⟨z, e⟩
  exact n ⟨z, show f z ∈ a.source from e.symm ▸ a.mem_source u, (congrArg a e).trans
      (a.apply_symm_apply u)⟩

theorem exists_contraction_avoiding_finite (D : GlobalRadialChart S) (p : range u ⊆ D.region)
    (sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ u) (z : u 0 = x) (w : u 1 = x)
    (P : Finset S.X) (r : Disjoint (range u) (P : Set S.X)) (a : (P : Set S.X) ⊆ D.region) :
    ∃ f, IsSmoothContraction x u f ∧ Disjoint (range f) (P : Set S.X) ∧ range f ⊆ D.region := by
  classical
  induction P using Finset.induction_on with
  | empty => obtain ⟨f,g,h⟩ := exists_smooth_contraction D sm z w p; exact ⟨f,g,by simp,h⟩
  | @insert y P n ih =>
    rw [Finset.coe_insert] at a r ⊢
    obtain ⟨f, g, i, z'⟩ := ih (r.mono_right (subset_insert ..)) ((subset_insert ..).trans a)
    let T := u '' Icc 0 1
    have t : x ∈ T := ⟨_, by simp, z⟩
    let W := (T∪(P : Set S.X))ᶜ
    have o : IsOpen W :=
      ((isCompact_Icc.image sm.continuous).union P.finite_toSet.isCompact).isClosed.isOpen_compl
    have b : y ∈ W := fun j => j.elim (fun b =>
        disjoint_right.mp r (mem_insert ..) (image_subset_range u _ b)) n
    obtain ⟨q, ⟨m, d, e⟩, l⟩ :=
      exists_outside_range g.contMDiff (eventually_exists_move (o.inter D.isOpen_region)
          ⟨b, a (mem_insert ..)⟩)
    have h {z} (r : z ∈ T) : m.f.symm z = z := d.within.symm.apply (fun x => x.1 (Or.inl r))
    refine ⟨_, ⟨m.f.symm.contMDiff.comp g.contMDiff, fun t => (congrArg m.f.symm
            (g.initial t)).trans
      (h (mem_image_of_mem _ (transition_mem _))), fun s => (congrArg m.f.symm (g.terminal s)).trans (h t),
      fun s => (congrArg m.f.symm (g.start s)).trans (h t),
      fun s => (congrArg m.f.symm (g.finish s)).trans (h t)⟩, ?_, range_subset_iff.mpr (fun _ => d.within.symm.mapsTo inter_subset_right (z' (mem_range_self _)))⟩
    apply disjoint_right.mpr; rintro p (rfl|k) ⟨z,v⟩
    · exact l ⟨_, (m.f.apply_symm_apply _).symm.trans ((congrArg m.f v).trans e)⟩
    exact disjoint_right.mp i k ⟨_, (m.f.apply_symm_apply _).symm.trans
      ((congrArg m.f v).trans (d.within.apply (fun x => x.1 (Or.inr k))))⟩

variable {f : Plane → S.X} {m : PositiveDiffeomorph S} {P : Finset S.X}

def SupportedIn (γ : SmoothFamily S) (U : Set S.X) := ∀ x ∉ U, ∀ᶠ y in 𝓝 x, ∀ t, (γ.step t).f y = y

private def Tracks (U : Set S.X) (x : S.X) (P : Finset S.X) (m : PositiveDiffeomorph S)
    (f : ℝ→S.X) :
    Prop :=
  ∃ γ : SmoothFamily S, γ.step 0 = PositiveDiffeomorph.refl S ∧ γ.step 1 = m ∧
    SupportedIn γ U ∧ ∀ t, EqOn (γ.step t).f id (P : Set S.X) ∧ (γ.step t).f x = f t

abbrev loop (f : Plane→S.X) (s : ℝ) := fun t => f (s, reparam t)

private lemma tracks_transport {b c : ℝ} (γ : SmoothFamily S)
    (i : γ.step 0 = PositiveDiffeomorph.refl S) (d : γ.step 1 = PositiveDiffeomorph.refl S)
    (fix : ∀ t, EqOn (γ.step t).f id (P : Set S.X))
    (r : SupportedIn γ U) (a : ∀ t, (γ.step t).f (loop f b t) = loop f c t)
    (t : Tracks U x P m (loop f b)) : Tracks U x P m (loop f c) := by
  obtain ⟨q, e, j, n, v⟩ := t
  refine ⟨q.trans γ, ?_, ?_, ?_, fun t => ⟨fun z u => ?_, ?_⟩⟩
  · unfold SmoothFamily.trans; dsimp; rw [i, e, PositiveDiffeomorph.trans_refl]
  · unfold SmoothFamily.trans; dsimp; rw [d, j, PositiveDiffeomorph.trans_refl]
  · intro x p; filter_upwards [n x p, r x p] with y m k t
    change (γ.step t).f ((q.step t).f y) = _
    rw [m, k]
  · change (γ.step t).f ((q.step t).f z) = _
    rw [(v t).1 u]; exact fix t u
  change (γ.step t).f ((q.step t).f x) = _
  rw [(v t).2]; exact a t

private lemma tracks_iff {b c : ℝ} (γ : SmoothFamily S)
    (i : γ.step 0 = PositiveDiffeomorph.refl S) (d : γ.step 1 = PositiveDiffeomorph.refl S)
    (fix : ∀ t, EqOn (γ.step t).f id (P : Set S.X))
    (r : SupportedIn γ U) (a : ∀ t, (γ.step t).f (loop f b t) = loop f c t) :
    Tracks U x P m (loop f b) ↔ Tracks U x P m (loop f c) := by
  refine ⟨tracks_transport γ i d fix r a, tracks_transport γ.symm ?_ ?_ ?_ ?_ ?_⟩
  · change (γ.step 0).symm = _; rw [i]; rfl
  · change (γ.step 1).symm = _; rw [d]; rfl
  · intro t z u; exact ((congrArg (γ.step t).f.symm (fix t u)).symm.trans ((γ.step t).f.symm_apply_apply z))
  · intro x p; filter_upwards [r x p] with y h t; exact (congrArg (γ.step t).f.symm (h t)).symm.trans (Diffeomorph.symm_apply_apply ..)
  intro t; rw [← a]; exact Diffeomorph.symm_apply_apply ..

private lemma locallyConstant_tracks (o : IsOpen U) (k : range f ⊆ U)
    (s : IsSmoothContraction x u f) (q : Disjoint (range f) (P : Set S.X)) :
    IsLocallyConstant (fun a => Tracks U x P m (loop f a)) := by
  let := Nonempty.intro x
  obtain ⟨_,e,p,v,j⟩ := exists_embedding_euclidean_of_compact («I»:=𝓡 4) (M:=S.X)
  let r : Manifold.SmoothEuclideanEmbedding (P := AmbientSpace) e := ⟨v.isEmbedding, p, j⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  let t (y : ℝ×I) := e (f (y.1, y.2.val))-e (f (a, y.2.val))
  have g : Continuous t := by unfold t; have := s.contMDiff.continuous; have := p.continuous; fun_prop
  let C := f '' (({a} : Set ℝ) ×ˢ Icc 0 1)
  have c' : C ⊆ (P : Set S.X)ᶜ := fun _ k => disjoint_left.mp q (image_subset_range _ _ k)
  obtain ⟨ε, H, M⟩ :=
    Translation.exists_supported_isotopy r (P.finite_toSet.isClosed.isOpen_compl.inter o)
    ((isCompact_singleton.prod isCompact_Icc).image s.contMDiff.continuous).isClosed (subset_inter c' ((image_subset_range ..).trans k))
  filter_upwards [tube_around (p := fun z => ‖t z‖ < ε)
      (fun _ => (isOpen_lt g.norm continuous_const).eventually_mem
    (show ‖t (a,_)‖ < _ from by simp [t,H]))] with b h
  let k (w : ℝ) := t (b, reparamUnit w)
  have l (c : ℝ) : ContDiff ℝ ∞ (fun t => (c, reparam t)) := contDiff_const.prodMk contDiff_reparam
  have i : ContDiff ℝ ∞ k :=
    (((p.comp s.contMDiff).comp (l b).contMDiff).sub ((p.comp s.contMDiff).comp (l a).contMDiff)).contDiff
  have z : k 0=0 := by simp [k,t,reparamUnit,s.start]
  have w : k 1=0 := by simp [k,t,reparamUnit,s.finish]
  obtain ⟨γ, R, L, O⟩ := M k i z (fun s => h (reparamUnit s))
  refine propext (tracks_iff γ (R _ z) (R _ w)
    (fun _ _ m => (L _ (fun p => p.1 m)).self_of_nhds _) (fun x p => L _ (fun b => p b.2)) (fun z => ?_)).symm
  rw [O _ (mem_image_of_mem _ (show (a, reparam z) ∈ _ from ⟨rfl, transition_mem _⟩))]
  simp [k, t, reparamUnit, loop]

theorem isotopicRel_of_fixed_finite (D : GlobalRadialChart S)
    (p : m.IsotopicIn D.region) {P : Set S.X} (h : P.Finite) (i : EqOn m.f id P)
      (t : P ⊆ D.region) :
    Fragmentation.IsotopicRel m D.region P := by
  classical
  induction P, h using Set.Finite.induction_on with
  | empty =>
    obtain ⟨γ, z, e, v⟩ := exists_supported_isotopy p
    exact ⟨_, z, e, v, fun _ _ => False.elim⟩
  | @insert x P n h ih =>
    obtain ⟨γ, z, e, v, d⟩ := ih (i.mono (subset_insert ..)) ((subset_insert ..).trans t)
    let u (t : ℝ) := (γ.step t).f x
    let Q := h.toFinset
    have a : (Q : Set S.X) = P := h.coe_toFinset
    have c : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ u := γ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
    have k : Disjoint (range u) (Q : Set S.X) := by
      rw [a]
      apply disjoint_right.mpr
      rintro y l ⟨t, w⟩
      exact n (((γ.step t).f.injective (w.trans (d t l).symm)).symm ▸ l)
    have r : range u ⊆ D.region :=
      range_subset_iff.mpr fun s => PositiveDiffeomorph.SupportedIn.mapsTo (m := γ.step s)
        (A := D.region) (fun x h => (v _ h).mono fun _ y => y _) Subset.rfl (t (mem_insert ..))
    obtain ⟨f, s, t, i⟩ := exists_contraction_avoiding_finite D r c (x := x) (by unfold u; rw [z]; rfl)
      (by unfold u; rw [e]; exact i (Or.inl rfl)) Q k (a ▸ (subset_insert ..).trans t)
    have b : Tracks D.region x Q m (loop f 0) := by
      refine ⟨γ.reparam _ (contDiff_reparam.comp contDiff_reparam), ?_, ?_,
          fun x h => (v x h).mono (fun _ l _ => l _), fun t => ⟨a.symm ▸ d _, (s.initial _).symm⟩⟩
      · unfold SmoothFamily.reparam; dsimp; rw [reparam_zero, reparam_zero, z]
      unfold SmoothFamily.reparam; dsimp; rw [reparam_one, reparam_one, e]
    obtain ⟨r, g, w, h, l⟩ :=
      (locallyConstant_tracks D.isOpen_region i s t (m := m)).apply_eq_of_preconnectedSpace 0 1 ▸ b
    refine ⟨_,g,w,h,?_⟩; intro t y p; rcases p with rfl|p
    · exact (l _).2.trans (s.terminal _)
    exact (l t).1 (a.symm ▸ p)

end RelativeIsotopy

end

end OAI.Geometry.Skein.ArityExtension

/-! ## Deforming through the wall -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open BallIsotopy BallIsotopy.Fragmentation
variable {m n : PositiveDiffeomorph S} {x : S.X} {U V P E : Set S.X}
namespace IsotopicRel

lemma mono (h : Fragmentation.IsotopicRel m U P) (u : U ⊆ V) (e : E ⊆ P) :
    Fragmentation.IsotopicRel m V E := by
  obtain ⟨γ, z, t, d, q⟩ := h
  exact ⟨_, z, t, fun x k => d x (mt (fun a => u a) k), fun t => (q t).mono e⟩

lemma refl : Fragmentation.IsotopicRel (PositiveDiffeomorph.refl S) U P :=
  ⟨SmoothFamily.still (PositiveDiffeomorph.refl S), rfl, rfl,
      fun _ _ => Eventually.of_forall fun _ _ => rfl, fun _ _ _ => rfl⟩

lemma trans (u : Fragmentation.IsotopicRel m U P) (e : Fragmentation.IsotopicRel n U P) :
    Fragmentation.IsotopicRel (m.trans n) U P := by
  obtain ⟨γ, z, g, d, q⟩ := u; obtain ⟨δ, t, i, r, j⟩ := e
  refine ⟨γ.trans δ,by change (γ.step 0).trans _ = _; rw[z,t,PositiveDiffeomorph.trans_refl],
    by change (γ.step 1).trans _ = _; rw[g,i],?_,fun t x h=>?_⟩
  · intro x k
    filter_upwards [d x k, r x k] with y a b t
    exact (congrArg (δ.step t).f (a t)).trans (b t)
  exact (congrArg (δ.step t).f (q t h)).trans (j t h)

lemma conjugate (t : Fragmentation.IsotopicRel n (m.f ⁻¹' U) P) (v : EqOn m.f id P) :
    Fragmentation.IsotopicRel ((m.symm.trans n).trans m) U P := by

  obtain ⟨γ, h, g, t, d⟩ := t
  let ζ := ((SmoothFamily.still m.symm).trans γ).trans (.still m)
  refine ⟨ζ, ?_, ?_, ?_, ?_⟩
  · unfold ζ SmoothFamily.trans SmoothFamily.still; dsimp only; rw [h]; simp
  · unfold ζ SmoothFamily.trans; dsimp only; rw [g]; rfl
  · intro x q
    have u : m.f.symm x∉m.f ⁻¹' U := by simpa
    filter_upwards [(m.f.symm.continuous.tendsto x).eventually (t _ u)] with y l z
    exact (congrArg m.f (l z)).trans (Diffeomorph.apply_symm_apply ..)
  intro t y p
  have i : m.f.symm y ∈ P :=
    ((congrArg m.f.symm (v p)).symm.trans (Diffeomorph.symm_apply_apply ..)).symm ▸ p
  exact (congrArg m.f (d t i)).trans (Diffeomorph.apply_symm_apply ..)

lemma factors_away_from_point (h : IsOpen U) (v : IsOpen V) (d : V ⊆ U) (z : x ∈ V)
    (e : Fragmentation.IsotopicRel m U (insert x P)) :
    ∃ a b : PositiveDiffeomorph S, a.trans b = m ∧
      Fragmentation.IsotopicRel a (U\{x}) (insert x P) ∧ Fragmentation.IsotopicRel b V
        (insert x P) := by
  let Q := insert x P
  let good (m : PositiveDiffeomorph S) := ∃ a b : PositiveDiffeomorph S, a.trans b = m ∧
    Fragmentation.IsotopicRel a (U\{x}) Q ∧ Fragmentation.IsotopicRel b V Q
  have u:(U\{x})∪V=U :=by ext y; exact ⟨fun k=>union_subset sdiff_subset d k, fun k=> (em (y=x)).elim (fun i=>Or.inr (i ▸ z)) (fun i=>Or.inl ⟨k,i⟩)⟩

  refine Fragmentation.holdsForIsotopies_union (good := good) ⟨_, _,
      PositiveDiffeomorph.trans_refl _, IsotopicRel.refl, IsotopicRel.refl⟩ ?_
    (h.sdiff isClosed_singleton)
    v (fun p => ⟨_, _, PositiveDiffeomorph.trans_refl _, p, IsotopicRel.refl⟩) (P := Q)
    (fun p => ⟨_, _, PositiveDiffeomorph.refl_trans _, IsotopicRel.refl, p⟩) (by rw[u]; exact e)
  rintro _ _ ⟨a, b, rfl, s, t⟩ ⟨p, q, rfl, i, j⟩
  exact ⟨a.trans ((b.trans p).trans b.symm),b.trans q, by simp [PositiveDiffeomorph.trans_assoc];rw[←PositiveDiffeomorph.trans_assoc b.symm b q]; simp,
    trans s (conjugate (mono i (by
      rintro y ⟨r, w⟩
      exact And.intro (t.symm.compactlyIsotopic.within.mapsTo d r) (fun g =>
        w (b.symm.f.injective ((show b.symm.f y = x from g).trans (t.symm.eqOn (mem_insert ..)).symm)))) Subset.rfl)
      (t.symm.eqOn)), trans t j⟩

end IsotopicRel

theorem exists_isotopy_off_wall {a f : AmbientBall S} {q : Normal} (V : Set S.X) (v : IsOpen V)
    (r : IsPreconnected V) (h : V ⊆ f.inside)
    (d : Disjoint V P) (b : wall a q ⊆ V)
    (k : P.Finite) (p : P ⊆ f.inside) (e : m.IsotopicIn f.inside)
    (u : MapsTo m.f (wall a q) V) (i : EqOn m.f id P) :
    ∃ n : PositiveDiffeomorph S, n.IsotopicIn V ∧ Fragmentation.IsotopicRel (m.trans n)
      (f.inside\wall a q) P := by
  let x := a.chart 0
  have w:wall a q=a.chart '' modelWalls q q := by rw [image_modelWalls,union_self]
  have l : x ∈ wall a q := w ▸ mem_image_of_mem _ (by simp [modelWalls, closedDisk])

  obtain ⟨m₀, r, g⟩ := exists_move_of_isPreconnected r (u l) (b l) v Subset.rfl
  obtain ⟨D, t⟩ := exists_chart_interior f
  have e :=
    RelativeIsotopy.isotopicRel_of_fixed_finite D (show (m.trans m₀).IsotopicIn _ from t ▸ e.trans
        (r.mono h)) (k.insert x)
    (by
      intro y j
      rcases j with rfl|j; exact g
      exact (congrArg m₀.f (i j)).trans (r.within.apply (disjoint_right.mp d j)))
    (t ▸ insert_subset_iff.mpr ⟨h (b l), p⟩)
  obtain ⟨m₁, m₂, y, z, d₂⟩ := IsotopicRel.factors_away_from_point f.inside_open v h (b l) (t ▸ e)
  obtain ⟨γ, g, j, j₀, c⟩ := z
  let B:={y|∀ t,(γ.step t).f y=y}
  have d' : interior B∈𝓝 x :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (j₀ x (fun k => k.2 rfl)))
  let U := V∩(m.f ⁻¹' V)
  obtain ⟨α, o, s, -, n⟩ :=
    WallContraction.exists_contraction_into (P := a)
      ((show IsOpen U from v.inter (v.preimage m.f.continuous)).isClosed_compl)
    (disjoint_compl_left.mono_right (w ▸ subset_inter b u)) d'
  let b := α.step 1
  have v' : b.IsotopicIn V := (SmoothFamily.isotopicIn o s).mono inter_subset_left
  have t : EqOn b.f id P := fun _ k => v'.within.apply (disjoint_right.mp d k)
  have s' := ((SmoothFamily.isotopicIn o s).mono inter_subset_right)

  let W := f.inside \ wall a q
  have k : Fragmentation.IsotopicRel m₁ (b.symm.f ⁻¹' W) P := by
    refine ⟨γ, g, j, ?_, fun t => (c t).mono (subset_insert ..)⟩
    intro x h'
    by_cases k : x ∈ f.inside
    · have i : b.f.symm x ∈ wall a q := by_contra fun l =>
        h' ⟨v'.symm.within.mapsTo h k, l⟩
      have h : x ∈ interior B := b.f.apply_symm_apply x ▸ n (w ▸ i)
      exact mem_interior_iff_mem_nhds.mp h
    exact j₀ x (fun r => k r.1)
  refine ⟨_, (((compactlyIsotopic_conjugate s').trans r).trans d₂.compactlyIsotopic.symm).trans
      v'.symm, ?_⟩
  have p':m.trans (m₀.trans m₂.symm)=m₁ := by rw [← PositiveDiffeomorph.trans_assoc,←y];simp [PositiveDiffeomorph.trans_assoc]
  suffices Fragmentation.IsotopicRel ((b.symm.symm.trans m₁).trans b.symm) W P by
    simp [W, ←p', PositiveDiffeomorph.trans_assoc] at this
    simpa [show b.symm.symm = b from rfl, b, conjugateMove, ← PositiveDiffeomorph.trans_assoc] using this
  exact IsotopicRel.conjugate k fun _ k => v'.symm.within.apply (disjoint_right.mp d k)

end

end OAI.Geometry.Skein.ArityExtension
