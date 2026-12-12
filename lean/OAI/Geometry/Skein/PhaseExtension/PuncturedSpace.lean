import OAI.Topology.HermitianLine.Degree

/-!
Off a finite subset of Euclidean four-space, a line bundle admits a section with prescribed behavior
at infinity. A continuous phase equal to one near infinity admits a logarithm vanishing there.
-/

namespace OAI.Geometry.Skein.PhaseExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Set Filter Function _root_.Topology
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open scoped unitInterval
open TopologicalSpace

abbrev E4 := EuclideanSpace ℝ (Fin 4)

abbrev UnitSphere := Metric.sphere (0 : E4) 1

abbrev Punctured := ({0}ᶜ : Set E4)

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X]

lemma dim4 : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin

lemma unitSphere_log {u : UnitSphere → Circle} (hu : Continuous u) :
    ∃ a, Continuous a ∧ Circle.exp ∘ a = u := by
  have : Subsingleton (Hc UnitSphere 1) := vanish_sphere (by rw [dim4]; decide)
  obtain ⟨a, ha, -, e⟩ :=
    phase_eq_zero.mp (Subsingleton.elim (phase u hu (by simp [EventuallyEq])) 0)
  exact ⟨a, ha, e⟩

lemma exists_section_sphere {L : Line UnitSphere} (h : L.LocallyTrivial) : ∃ u, L.IsSection u := by
  have : Subsingleton (Hc UnitSphere 2) := vanish_sphere (by rw [dim4]; decide)
  obtain ⟨u, hu, -⟩ :=
    lineClass_eq_zero.mp (Subsingleton.elim (lineClass L h (by simp [Line.CompactlySupported])) 0)
  exact ⟨u, hu⟩

lemma norm_pos (v : Punctured) : 0 < ‖v.val‖ := norm_pos_iff.mpr v.property

def normalize (v : Punctured) : UnitSphere := ⟨‖v.val‖⁻¹ • v.val, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_pos v).ne']⟩

lemma continuous_normalize : Continuous normalize :=
  (continuous_subtype_val.norm.inv₀ (fun v => (norm_pos v).ne') |>.smul
      continuous_subtype_val).subtype_mk _

def sphereInclusion (v : UnitSphere) : Punctured := ⟨v.val, by
    intro h
    exact zero_ne_one ((norm_zero (E := E4)).symm.trans
      ((congrArg norm h).symm.trans (by simp)))⟩

lemma continuous_sphereInclusion : Continuous sphereInclusion := continuous_subtype_val.subtype_mk _

def radial (v : I × Punctured) : Punctured := ⟨((1-v.1.val) * ‖v.2.val‖⁻¹ + v.1.val) • v.2.val, by
    have hz := inv_pos.mpr (norm_pos v.2)
    exact smul_ne_zero (by rcases v.1.property with ⟨_,h⟩; rcases h.lt_or_eq with h|h <;> nlinarith) v.2.property⟩

lemma continuous_radial : Continuous radial := by
  unfold radial; fun_prop (disch := exact fun x => (norm_pos x.2).ne')

lemma radial_zero : radial ∘ Prod.mk 0 = sphereInclusion ∘ normalize := by
  ext; simp [radial, normalize, sphereInclusion]

lemma radial_one : radial ∘ Prod.mk 1 = id := by
  ext; simp [radial]

lemma punctured_log {u : Punctured → Circle} (hu : Continuous u) :
    ∃ a, Continuous a ∧ Circle.exp ∘ a = u := by
  obtain ⟨a, ha, e⟩ := unitSphere_log (hu.comp continuous_sphereInclusion)
  let f : C(I × Punctured, Circle) := ⟨_, hu.comp continuous_radial⟩
  let g : C(Punctured, ℝ) := ⟨_, ha.comp continuous_normalize⟩
  have h (x) : f (0, x) = Circle.exp (g x) :=
    (congrArg u (congrFun radial_zero x)).trans (congrFun e.symm _)
  have c := Circle.isCoveringMap_exp
  exact ⟨_, (c.liftHomotopy f g h).continuous.comp (continuous_const
        (y := 1) |>.prodMk continuous_id),
    funext fun x => (congrFun (c.liftHomotopy_lifts _ _ h) (1, x)).trans (congrArg u (congrFun radial_one x))⟩

lemma exists_section_punctured {L : Line Punctured} (h : L.LocallyTrivial) :
    ∃ u, L.IsSection u := by
  obtain ⟨u, hu⟩ := exists_section_sphere (h.pull continuous_sphereInclusion)
  have i := slice_closed (X := Punctured) (0 : I)
  have t : ((L.pull radial).pull (Prod.mk 0)).IsSection (u ∘ normalize) := by
    rw [← L.pull_comp _ i.continuous, radial_zero, L.pull_comp _ continuous_normalize]
    exact hu.pull continuous_normalize
  obtain ⟨v, hv, -⟩ := (h.pull continuous_radial).homotopy i.isClosed_range mem_range_self
    (by rintro s _ ⟨x, rfl⟩; exact ⟨x, by simp⟩)
    ((Line.pull_has_iff i.isEmbedding _ (u ∘ normalize ∘ Prod.snd)).mp t)
  have c := (slice_closed (X := Punctured) (1 : I)).continuous
  have h' := hv.pull c
  rw [← L.pull_comp _ c, radial_one, L.pull_id] at h'
  exact ⟨_, h'⟩

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
lemma insert_mem_nhds {x : X} {U : Set X} (s : U ∈ 𝓝[≠] x) : insert x U ∈ 𝓝 x := by
  filter_upwards [eventually_nhdsWithin_iff.mp s] with y hy
  by_cases y = x
  · exact .inl ‹_›
  exact .inr (hy ‹_›)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
lemma exists_punctured_chart (e : X ≃ₜ E4) (x : X) {U : Set X} (o : U ∈ 𝓝 x) :
    ∃ f : Punctured → X, IsOpenEmbedding f ∧ range f ⊆ U \ {x} ∧ range f ∈ 𝓝[≠] x := by
  obtain ⟨r, rp, h⟩ := Metric.mem_nhds_iff.mp ((e.symm.continuous.tendsto (e x)).eventually
    (show ∀ᶠ y in 𝓝 (e.symm (e x)), y ∈ U by simpa))
  let b := ball (e x) r rp
  let t : Metric.ball (e x) r := ⟨e x, Metric.mem_ball_self rp⟩
  let j := (Homeomorph.addRight (b.symm t)).trans b
  let g := e.symm ∘ Subtype.val ∘ j
  have ig := e.symm.isOpenEmbedding.comp
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp j.isOpenEmbedding)
  have z : g 0 = x := by simp [g,j,t]
  refine ⟨g ∘ Subtype.val, ig.comp (isOpen_compl_singleton.isOpenEmbedding_subtypeVal), ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨h (j v).property, fun h => v.property (ig.injective (Eq.trans h z.symm))⟩
  · refine mem_of_superset (inter_mem_nhdsWithin _ (ig.isOpen_range.mem_nhds ⟨0, z⟩)) ?_
    rintro _ ⟨w, ⟨v, rfl⟩⟩
    exact ⟨⟨v, fun l => w ((congrArg g l).trans z)⟩, rfl⟩

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
lemma extend_bundle_across_finite (e : X ≃ₜ E4) {F : Set X} (fin : F.Finite) {L : Line X}
    (h : L.LocallyTrivialOn Fᶜ) : ∃ M : Line X, M.LocallyTrivial ∧ L.EqOn M Fᶜ := by
  classical
  induction F, fin using Set.Finite.induction_on generalizing L with
  | empty => exact ⟨L,by simpa using h,.refl _ _⟩
  | @insert x F n fin ih =>
    obtain ⟨j, ij, s, near⟩ := exists_punctured_chart e x (fin.isClosed.isOpen_compl.mem_nhds n)
    have s' : range j ⊆ (insert x F)ᶜ :=
      fun _ k h => h.elim (s k).2 (s k).1
    obtain ⟨u, hu⟩ := exists_section_punctured (h.pull ij.continuous.continuousOn
      (fun v (_ : v ∈ univ) => s' (mem_range_self v)))
    let v := Function.extend j u 1
    have hv : L.SectionOn v (range j) := by
      apply (Line.pull_has_iff ij.isEmbedding ..).mp
      rwa [show v ∘ j = u from funext (ij.injective.extend_apply _ _)]
    let M : Line X := fun y => if y = x then (Line.of v).val y else L.val y
    have a : L.EqOn M (insert x F)ᶜ := by
      intro y hy
      exact congrArg (restrictGerm _ y) (show M.val y = L.val y from ite_eq_right
          (fun t => hy (.inl t))).symm
    have b : M.SectionOn v (insert x (range j)) := by
      rintro y (rfl|t)
      · exact congrArg (restrictGerm _ y) (show M.val y = (Line.of v).val y from ite_eq_left
            rfl).symm
      exact ((hv.matched (a.mono s')).at_of_mem (ij.isOpen_range.mem_nhds t)).within _
    have c : M.LocallyTrivialOn Fᶜ := by
      apply Line.LocallyTrivialOn.loc
      intro y hy
      by_cases k : y = x
      · subst y
        exact ⟨_, mem_nhdsWithin_of_mem_nhds (insert_mem_nhds near), b.locallyTrivialOn⟩
      · exact ⟨_, mem_nhdsWithin_of_mem_nhds
          ((fin.insert x).isClosed.isOpen_compl.mem_nhds (fun m => m.elim k hy)), h.matched a⟩
    obtain ⟨N, hN, r⟩ := ih c
    exact ⟨N, hN, a.trans (r.mono (compl_subset_compl.mpr (subset_insert ..)))⟩

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
lemma log_on_range {Y : Type} [TopologicalSpace Y] {u : X → Circle}
    {f : Y → X} (i : IsEmbedding f) {a : Y → ℝ} (ha : Continuous a)
    (e : Circle.exp ∘ a = u ∘ f) :
    ∃ b : X → ℝ, ContinuousOn b (range f) ∧ EqOn (Circle.exp ∘ b) u (range f) := by
  let b := extend f a 0
  have h : b ∘ f = a := funext (i.injective.extend_apply _ _)
  refine ⟨b, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [ContinuousWithinAt, ← i.map_nhds_eq]
    exact tendsto_map'_iff.mpr ((show Continuous (b ∘ f) by rwa [h]).tendsto x)
  · rintro _ ⟨x, rfl⟩
    exact (congrArg Circle.exp (congrFun h x)).trans (congrFun e _)

omit [SecondCountableTopology X] in
lemma exists_log_off_finite (e : X ≃ₜ E4) {F : Set X} (fin : F.Finite) {u : X → Circle}
    (h : ContinuousOn u Fᶜ) (ut : u =ᶠ[cocompact X] 1) :
    ∃ a : X → ℝ, ContinuousOn a Fᶜ ∧ EqOn (Circle.exp ∘ a) u Fᶜ ∧ a =ᶠ[cocompact X] 0 := by
  classical
  induction F, fin using Set.Finite.induction_on generalizing u with
  | empty =>
    have : Subsingleton (Hc X 1) := vanish_homeo e (vanish_vector (by rw [dim4]; decide))
    obtain ⟨a, ca, at', ea⟩ :=
      phase_eq_zero.mp (Subsingleton.elim (phase u (by simpa using h) ut) 0)
    exact ⟨a, ca.continuousOn, fun _ _ => congrFun ea _, at'⟩
  | @insert x F n fin ih =>
    obtain ⟨j, ij, s, near⟩ := exists_punctured_chart e x (fin.isClosed.isOpen_compl.mem_nhds n)
    have hj : Continuous (u ∘ j) := h.comp_continuous ij.continuous fun v m =>
      let p := s (mem_range_self v)
      m.elim p.2 p.1
    obtain ⟨a, ca, ea⟩ := punctured_log hj
    obtain ⟨b, cb, eb⟩ := log_on_range ij.isEmbedding ca ea
    have xi := mem_interior_iff_mem_nhds.mpr (insert_mem_nhds near)
    obtain ⟨K, ck, ix, KU⟩ := exists_compact_between isCompact_singleton isOpen_interior
      (singleton_subset_iff.mpr xi)
    obtain ⟨C, cc, xc, CK⟩ := exists_compact_between isCompact_singleton isOpen_interior ix
    obtain ⟨f, o, z, -, -⟩ :=
      exists_continuous_one_zero_of_isCompact cc isOpen_interior.isClosed_compl
      (disjoint_compl_right.mono_left CK)
    obtain ⟨t, ht⟩ := Circle.exp_surjective (u x)
    let d y := if y = x then t else f y * b y
    have r {y} (k : y ∈ K) (n : y ≠ x) : y ∈ range j :=
      (interior_subset (KU k)).resolve_left n
    have dz : EqOn d 0 Kᶜ := by
      intro y hy
      simp [d, show y ≠ x from fun n => hy (interior_subset (ix n)),
          z (compl_subset_compl.mpr interior_subset hy)]
    have dt : d =ᶠ[cocompact X] 0 := tail_of ck dz
    have cd (y) (n : y ≠ x) : ContinuousAt d y := by
      by_cases k : y ∈ K
      · have bc := cb.continuousAt (ij.isOpen_range.mem_nhds (r k n))
        exact (f.continuous.continuousAt.mul bc).congr (by
          filter_upwards [isOpen_compl_singleton.mem_nhds n] with _ n using (ite_eq_right n).symm)
      · exact continuousAt_const.congr (by
          filter_upwards [ck.isClosed.isOpen_compl.mem_nhds k] with _ k using (dz k).symm)
    let v := u / (Circle.exp ∘ d)
    have cv : ContinuousOn v Fᶜ := by
      intro y hy
      by_cases n : y = x
      · subst y
        refine (continuousAt_const (y := 1) |>.congr ?_).continuousWithinAt
        filter_upwards [mem_interior_iff_mem_nhds.mp (xc rfl)] with y yc
        symm
        apply div_eq_one.mpr
        by_cases n : y = x
        · simp [n, d, ht]
        · simp [d, n, o yc]; exact (eb (r (interior_subset (CK yc)) n)).symm
      refine (ContinuousAt.div' ?_ (Circle.exp.continuous.continuousAt.comp
            (cd y n))).continuousWithinAt
      exact h.continuousAt ((fin.insert x).isClosed.isOpen_compl.mem_nhds (fun m => m.elim n hy))
    have vt : v =ᶠ[cocompact X] 1 := by
      filter_upwards [ut, dt] with y uy dy
      simp [v, uy, dy]
    obtain ⟨p, cp, ep, pt⟩ := ih cv vt
    have st := compl_subset_compl.mpr (subset_insert x F)
    refine ⟨p+d, (cp.mono st).add (fun y hy => (cd y (fun n => hy (.inl n))).continuousWithinAt),
      ?_, by simpa using pt.add dt⟩
    intro y hy
    rw [comp_apply, Pi.add_apply, Circle.exp_add, show Circle.exp (p y) = v y from ep (st hy)]
    exact div_mul_cancel ..

omit [SecondCountableTopology X] in
lemma exists_compact_log (e : X ≃ₜ E4) {F : Set X} (fin : F.Finite) {u : X → Circle}
    (h : ContinuousOn u Fᶜ) (ut : u =ᶠ[cocompact X] 1) :
    ∃ a : X → ℝ, ContinuousOn a Fᶜ ∧ Circle.exp ∘ a = u ∧ a =ᶠ[cocompact X] 0 := by
  classical
  obtain ⟨p, cp, ep, pt⟩ := exists_log_off_finite e fin h ut
  choose v hv using fun x => Circle.exp_surjective (u x)
  refine ⟨F.piecewise v p, cp.congr (fun _ hx => ite_eq_right hx), ?_, EventuallyEq.trans ?_ pt⟩
  · funext x
    by_cases n : x ∈ F
    · simp [n, hv]
    · simp [n]; exact ep n
  · exact tail_of fin.isCompact fun _ n => ite_eq_right n

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
lemma extend_section_from_infinity (e : X ≃ₜ E4) {F : Set X} (fin : F.Finite) {L : Line X}
    (h : L.LocallyTrivialOn Fᶜ) {u : X → Circle} (tail : ∀ᶠ x in cocompact X, L.SectionAt u x) :
    ∃ v, L.SectionOn v Fᶜ ∧ v =ᶠ[cocompact X] u := by
  obtain ⟨M, m, r⟩ := extend_bundle_across_finite e fin h
  have : Subsingleton (Hc X 2) := vanish_homeo e (vanish_vector (by rw [dim4]; decide))
  have t : (M / Line.of u).CompactlySupported := by
    obtain ⟨K, ck, k⟩ := mem_cocompact.mp tail
    have w : L.SectionOn u Kᶜ := fun _ hx => (show L.SectionAt u _ from k hx).within _
    have d : M.EqOn (Line.of u) (F ∪ K)ᶜ :=
      (r.symm.mono (compl_subset_compl.mpr subset_union_left)).trans
        ((Line.on_iff_eqOn.mp w).symm.mono (compl_subset_compl.mpr subset_union_right))
    exact Line.CompactlySupported.of_compact (fin.isCompact.union ck) (by
      simpa using d.div (Line.EqOn.refl (Line.of u) _))
  obtain ⟨v, p, vt⟩ :=
    lineClass_eq_zero.mp (Subsingleton.elim (lineClass _ (m.div (Line.locallyTrivial_of u)) t) 0)
  have q : M.IsSection (v * u) := by simpa using p.mul (Line.has_of u)
  exact ⟨_, (q.on _).matched r.symm, by simpa using vt.mul (EventuallyEq.refl _ u)⟩

lemma glue_sections {S A B : Set X}
    (ca : IsClosed A) (cb : IsClosed B) (cover : A ∪ B = univ)
    {i : UnitSphere → X} (ci : IsEmbedding i) (rim : range i = A ∩ B) (inc : range i ⊆ S)
    {L : Line X} {u v : X → Circle} (g : L.SectionOn u S) (h : L.SectionOn v (A ∩ S)) :
    ∃ w, L.SectionOn w S ∧ EqOn w v A := by
  classical
  have inc' : range i ⊆ A ∩ S := subset_inter (rim ▸ inter_subset_left) inc
  have t := (h.continuous (g.mono inter_subset_right)).comp_continuous ci.continuous
    (fun x => inc' (mem_range_self x))
  obtain ⟨a, j, e⟩ := unitSphere_log t
  obtain ⟨b, k, e⟩ := log_on_range ci j e
  obtain ⟨d, l, p⟩ := Line.extend_cont (rim ▸ ca.inter cb) k
  let z := (Circle.exp ∘ d) * u
  let w := A.piecewise v z
  have vw : EqOn w v A := fun _ x => ite_eq_left x
  have wz : EqOn w z B := by
    intro x hx
    by_cases n : x ∈ A
    · have m : x ∈ range i := rim ▸ ⟨n, hx⟩
      rw [vw n]
      change _ = Circle.exp (d x) * _
      rw [p m, show Circle.exp (b x) = v x / u x from e m, div_mul_cancel]
    exact ite_eq_right n
  refine ⟨w, ?_, vw⟩
  have zu : L.SectionOn z S := by
    simpa only [one_mul] using
      (Line.on_one.mpr (Circle.exp.continuous.comp l).continuousOn).mul g
  let p := (Subtype.val : S → X)
  have ga := (h.congr (vw.mono inter_subset_left)).pull continuous_subtype_val.continuousOn
    (show MapsTo p (p ⁻¹' A) (A ∩ S) from fun x h => ⟨h, x.property⟩)
  have gb := ((zu.mono (inter_subset_right (s := B))).congr (wz.mono inter_subset_left)).pull
    continuous_subtype_val.continuousOn
    (show MapsTo p (p ⁻¹' B) (B ∩ S) from fun x h => ⟨h, x.property⟩)
  have gw := ga.union gb (ca.preimage continuous_subtype_val) (cb.preimage continuous_subtype_val)
  rw [← preimage_union, cover, preimage_univ, Line.on_univ] at gw
  simpa using (Line.pull_has_iff IsEmbedding.subtypeVal L w).mp gw

end

end OAI.Geometry.Skein.PhaseExtension
