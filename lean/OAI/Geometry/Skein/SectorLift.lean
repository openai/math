import OAI.Geometry.Skein.VacuumGeneration

/-!
Circle bundles over a solid sector are trivial, and boundary phases extend to give a phased filling.
-/

/-!
## Circle valued Čech data on the angular carrier

Not on the *whole torus* band.
-/

namespace OAI.Geometry.Skein.SectorLift

open Function Set Filter Metric
open scoped _root_.Topology
noncomputable section

open SeparatingCut OAI.Topology.LocalSections

private def semicircle (a : ℂ) := sphere (0 : ℂ) 1 ∩ {x | 0 ≤ inner ℝ a x}

private lemma isClosed_semicircle (a) : IsClosed (semicircle a) :=
  isClosed_sphere.inter (isClosed_le continuous_const (continuous_const.inner continuous_id))

private lemma trivialBundles_semicircle {a : ℂ} (ha : ‖a‖ = 1) :
    AllTrivial (semicircle a) Circle := by
  intro F
  let p := fun z : ℂ × ℝ => max 0 (min z.2 1)
  let e := fun z => p z • a + (1 - p z) • z.1
  let B : Set (ℂ × ℝ) := semicircle a ×ˢ univ
  have h (z) : 0 ≤ p z ∧ p z ≤ 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have i (z) (g : z ∈ B) : p z ≤ inner ℝ a (e z) := by
    rw [show e z = p z • a + (1 - p z) • z.1 from rfl, inner_add_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq, ha, one_pow, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (h z).2) g.1.2)
  have j (z) (g : z ∈ B) : e z ≠ 0 := by
    intro u
    have b := i z g
    rw [u, inner_zero_right] at b
    rw [show e z = p z • a + (1 - p z) • z.1 from rfl, le_antisymm b (h z).1,
      zero_smul, sub_zero, one_smul, zero_add] at u
    exact @ne_zero_of_mem_unit_sphere ℂ _ ⟨z.1, g.1.1⟩ u
  let H := NormedSpace.normalize ∘ e
  have w : MapsTo H B (semicircle a) := by
    intro z g
    refine ⟨mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (j z g)), ?_⟩
    change 0 ≤ inner ℝ a (‖e z‖⁻¹ • e z)
    rw [inner_smul_right]
    exact mul_nonneg (by positivity) ((h z).1.trans (i z g))
  have ce : Continuous e := by unfold e p; fun_prop
  have c : ContinuousOn H B :=
    (ce.norm.continuousOn.inv₀ fun _ g => norm_ne_zero_iff.mpr (j _ g)).smul ce.continuousOn
  have k : IsCompact (semicircle a) :=
    (isCompact_sphere 0 _).of_isClosed_subset (isClosed_semicircle _) inter_subset_left
  have easy : F.TrivialAlong (fun z => H (z, 1)) (semicircle a) :=
    (F.trivialAlong_const a).congr (fun _ _ => by
      simp [H, e, p, NormedSpace.normalize_eq_self_of_norm_eq_one ha])
  refine F.trivialAlong_id.mp ((F.along_homotopy c w k (r := 1) (s := 0) easy).congr ?_)
  intro x z
  simp [H, e, p, NormedSpace.normalize_eq_self_of_norm_eq_one
    (mem_sphere_zero_iff_norm.mp z.1)]

private theorem trivialBundles_unitSphere : AllTrivial (sphere (0 : ℂ) 1) Circle := by
  let A := semicircle 1
  let B := semicircle (-1)
  have e : sphere (0 : ℂ) 1 = A ∪ B := by
    refine Subset.antisymm ?_ (union_subset inter_subset_left inter_subset_left)
    intro x hx
    rcases le_total 0 (inner ℝ (1 : ℂ) x) with j|j
    · exact .inl ⟨hx, j⟩
    exact .inr ⟨hx, show 0 ≤ inner ℝ (-1 : ℂ) x by rw [inner_neg_left];exact neg_nonneg.mpr j⟩
  have d : (A ∩ B).Finite := by
    refine ((finite_singleton (-Complex.I)).insert Complex.I).subset ?_
    intro z hz
    have m : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz.1.1
    have r : inner ℝ (1 : ℂ) z = 0 := by
      have k : 0 ≤ inner ℝ (-(1 : ℂ)) z := hz.2.2
      rw [inner_neg_left] at k
      exact le_antisymm (neg_nonneg.mp k) hz.1.2
    have u : z.re = 0 := by simpa [Complex.inner] using r
    have l := Complex.sq_norm z
    rw [m, Complex.normSq_apply, u] at l
    by_cases g : 0 ≤ z.im
    · apply mem_insert_iff.mpr
      left
      apply Complex.ext
      · simp [u]
      simpa using (show z.im = 1 by nlinarith)
    apply mem_insert_iff.mpr
    right
    apply mem_singleton_iff.mpr
    apply Complex.ext
    · simp [u]
    simpa using (show z.im = -1 by nlinarith)
  have l : Phases.HasCircleLogs (A ∩ B) := by
    intro u _
    exact ⟨fun z => Complex.arg (u z), d.continuousOn _, fun z _ => (Circle.exp_arg (u z)).symm⟩
  rw [e]
  exact (trivialBundles_semicircle (by simp)).union (isClosed_semicircle _) (isClosed_semicircle _)
    (trivialBundles_semicircle (by simp)) (extends_circle l d.isClosed)

/-- Triviality of the `Frames` used for splitting over the model retract. -/
theorem trivialBundles_circle : AllTrivial (univ : Set Circle) Circle := by
  classical
  let f : ℂ → Circle := fun z => if h : z ∈ sphere (0 : ℂ) 1 then ⟨z, h⟩ else 1
  have i (x : Circle) : f (x : ℂ) = x := dite_eq_left x.2
  have j : ContinuousOn f (sphere (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_id (X := Circle)).congr (fun x => (i x).symm)
  exact trivialBundles_unitSphere.of_retract j (mapsTo_univ _ _) continuous_subtype_val.continuousOn
    (fun x _ => (x : Circle).2) (fun x _ => i x)

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- Every circle bundle in the port-splitting sense admits a section on the carrier of a partial
angular band. -/
theorem trivialBundles_circle_prod_closedBall :
    AllTrivial ((univ : Set Circle) ×ˢ closedBall (0 : E) 1) Circle := by
  intro F
  let A := (univ : Set Circle) ×ˢ closedBall (0 : E) 1
  let H := fun x : (Circle × E) × ℝ => (x.1.1, max 0 (min x.2 1) • x.1.2)
  have i : MapsTo H (A ×ˢ univ) A := by
    intro x hx
    refine ⟨trivial, mem_closedBall_zero_iff.mpr ?_⟩
    change ‖max 0 (min x.2 1) • x.1.2‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (max_le (by norm_num) (min_le_right _ _))).trans
      (mem_closedBall_zero_iff.mp hx.1.2)
  let f := fun x : Circle => (x, (0 : E))
  have w : Continuous H := by unfold H; fun_prop
  have q : Continuous f := continuous_id.prodMk continuous_const
  have n : MapsTo f univ A := fun z _ => ⟨trivial, by change (0 : E) ∈ _; simp⟩
  have k : F.TrivialAlong (f ∘ Prod.fst) A :=
    (trivialBundles_circle (F.pull q.continuousOn n)).pull.comp
    continuous_fst.continuousOn (mapsTo_univ _ _)
  have y : F.TrivialAlong (fun x => H (x,0)) A := k.congr fun x _ => by simp [H,f]
  exact F.trivialAlong_id.mp ((F.along_homotopy w.continuousOn i
    (isCompact_univ.prod (isCompact_closedBall _ _)) (s := 1) y).congr
    (fun x _ => by simp [H]))

end

end OAI.Geometry.Skein.SectorLift

namespace OAI.Geometry.Skein.SectorLift

open Function Set Filter Metric
open scoped _root_.Topology
noncomputable section

open SeparatingCut OAI.Topology.LocalSections SeparatingCut.Phases

section normed
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma map_ne_zero (L : E ≃L[ℝ] F) {x : E} (hx : x ∈ sphere (0 : E) 1) : L x ≠ 0 :=
  fun hy => @ne_zero_of_mem_unit_sphere E _ ⟨x, hx⟩ (L.injective (hy.trans L.map_zero.symm))

open NormedSpace

private lemma continuousOn_normalize_comp (L : E ≃L[ℝ] F) :
    ContinuousOn (NormedSpace.normalize ∘ L) (sphere (0 : E) 1) :=
  (L.continuous.norm.continuousOn.inv₀ fun _ g => norm_ne_zero_iff.mpr (map_ne_zero L g)).smul
    L.continuous.continuousOn

private lemma mapsTo_normalize_comp (L : E ≃L[ℝ] F) : MapsTo (NormedSpace.normalize ∘ L)
    (sphere (0 : E) 1) (sphere (0 : F) 1) := fun _ i =>
  mem_sphere_zero_iff_norm.mpr (norm_normalize (map_ne_zero L i))

variable [FiniteDimensional ℝ E] (p : 3 ≤ Module.finrank ℝ E)
include p

private lemma hasLogarithms_sphere : HasCircleLogs (sphere (0 : E) 1) := by
  let L := ContinuousLinearEquiv.ofFinrankEq
    (show Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) by simp)
  refine (AllTrivial.of_retract (sphere_expKernel (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (by simpa using p))
    (continuousOn_normalize_comp L.symm) (mapsTo_normalize_comp L.symm) (continuousOn_normalize_comp L) (mapsTo_normalize_comp L) ?_).logs
  intro x i
  change NormedSpace.normalize (L.symm (‖L x‖⁻¹ • L x)) = x
  rw [L.symm.map_smul, L.symm_apply_apply, normalize_smul_of_pos
      (inv_pos.mpr (norm_pos_iff.mpr (map_ne_zero L i))) x,
    normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp i)]

end normed

section family
variable {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y] {A : Set Y} (p : A.Nonempty)
variable (w : IsCompact A) (h : IsPreconnected A) (l : HasCircleLogs A)
include w h l

/-- Parametric lift of normalized boundary windings, giving a function on *the whole ambient
space* continuous on the product of the carriers. -/
theorem exists_family_log (f : T × Y → Circle) (c : ContinuousOn f ((univ : Set T) ×ˢ A))
    (s : Y) (hs : s ∈ A) (e : ∀ t, f (t, s) = 1) :
    ∃ g : T × Y → ℝ, ContinuousOn g ((univ : Set T) ×ˢ A) ∧
        EqOn (Circle.exp ∘ g) f ((univ : Set T) ×ˢ A) := by
  have lift (t : T) :
      ∃ g : Y → ℝ, ContinuousOn g A ∧ (∀ y ∈ A, Circle.exp (g y) = f (t, y)) ∧ g s = 0 := by
    obtain ⟨b, d, k⟩ :=
      l (f ∘ fun y => (t, y)) (c.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y m => ⟨trivial, m⟩))
    refine ⟨fun y => b y-b s, d.sub continuousOn_const, fun y m => ?_, sub_self _⟩
    rw [Circle.exp_sub, show Circle.exp (b y) = f (t, y) from (k m).symm,
      show Circle.exp (b s) = 1 from (k hs).symm.trans (e t), div_one]
  choose B b good base using lift
  let Z := (univ : Set T) ×ˢ A
  let G (x : T × Y) := B x.1 x.2
  refine ⟨G, ?_, fun x i => good x.1 x.2 i.2⟩
  rintro ⟨t, y⟩ ⟨-, m⟩
  let d (x : T × Y) := f x / f (t, x.2)
  let D := fun x => (d x : ℂ)
  have v : ContinuousOn d Z := c.div' (c.comp (continuous_const.prodMk continuous_snd).continuousOn
      (fun x i => ⟨trivial, i.2⟩))
  have cc : ContinuousOn D Z := continuous_subtype_val.comp_continuousOn v

  let k (x : T × A) := ((x.1, (x.2 : Y)) : T × Y)
  have co : Continuous (D ∘ k) := continuousOn_univ.mp (cc.comp
    ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn : ContinuousOn k _)
    (fun x _ => ⟨trivial, x.2.prop⟩))
  let S := (D ∘ k) ⁻¹' Complex.slitPlane
  let := isCompact_iff_compactSpace.mp w
  have sub : ({t} : Set T) ×ˢ (univ : Set A) ⊆ S := by
    rintro ⟨x, z⟩ ⟨(rfl : x = t), -⟩
    simp [S, D, k, d]
  obtain ⟨u, V, Uo, -, h₁, h₂, h₃⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_univ (X := A))
    (Complex.isOpen_slitPlane.preimage co) sub
  have wg {x z} (a : x ∈ u) (b : z ∈ A) : D (x, z) ∈ Complex.slitPlane := h₃
    (show (x, (⟨z, b⟩ : A)) ∈ u ×ˢ V from ⟨a, h₂ trivial⟩)
  let R := fun x : T × Y => Complex.arg (D x) + B t x.2
  have in_u : t ∈ u := h₁ rfl
  have cr : ContinuousWithinAt R Z (t, y) :=
    ((Complex.continuousAt_arg (wg in_u m)).comp_continuousWithinAt
    (cc (t, y) ⟨trivial, m⟩)).add ((b t y m).comp continuousWithinAt_snd (fun x i => i.2))
  have eq {x} (a : x ∈ u) (z) (kz : z ∈ A) : B x z = R (x, z) := by
    have j : ContinuousOn (fun w => R (x, w)) A := ContinuousOn.add (fun w n =>
      (Complex.continuousAt_arg (x := (D ∘ fun w : Y => (x, w)) w) (wg a n)).comp_continuousWithinAt (f := (D ∘ fun w : Y => (x, w)))
        ((cc.comp ((continuous_const.prodMk continuous_id).continuousOn :
          ContinuousOn (fun w : Y => (x, w)) A) (fun w n => ⟨trivial, n⟩)) w n)) (b t)
    refine Circle.isCoveringMap_exp.eqOn_of_comp_eqOn h (b x) j ?_ hs ?_ kz
    · intro w n
      change Circle.exp (B x w) = Circle.exp (Complex.arg _ + B t w)
      rw [good x w n, Circle.exp_add, show Circle.exp (Complex.arg _) =
          d (x, w) from Circle.exp_arg _, good t w n]
      exact (div_mul_cancel ..).symm
    simp [base, R, D, d, e]
  refine cr.congr_of_eventuallyEq ?_ (eq in_u _ m)
  filter_upwards [(continuous_fst.continuousWithinAt : ContinuousWithinAt Prod.fst Z
        (t, y)).eventually (Uo.eventually_mem in_u), self_mem_nhdsWithin] with q hu k
  exact eq hu q.2 k.2

end family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (p : 3 ≤ Module.finrank ℝ E)
include p

theorem extends_circle_prod_sphere : Extends ((univ : Set Circle) ×ˢ sphere (0 : E) 1) Circle := by
  intro f c
  let A := sphere (0 : E) 1
  let T := (univ : Set Circle) ×ˢ A
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (show 0 < _ by omega)
  obtain ⟨s, hs⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := (1 : ℝ))).mpr zero_le_one
  let a (x : Circle × E) := f (x.1, s)
  have v : Continuous a := continuousOn_univ.mp (c.comp
    ((continuous_fst.prodMk continuous_const).continuousOn :
      ContinuousOn (fun x : Circle × E => (x.1, s)) univ) (fun _ _ => ⟨trivial, hs⟩))
  obtain ⟨g, j, k⟩ := exists_family_log (T := Circle) (A := A) (isCompact_sphere (0 : E) _)
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by omega)) (0 : E) 1) (hasLogarithms_sphere p) (f/a)
    (c.div' v.continuousOn) s hs (fun t => by simp [a])
  obtain ⟨r, d⟩ :=
    ContinuousMap.exists_restrict_eq (isClosed_univ.prod (isClosed_sphere (x := (0 : E))
          (ε := (1 : ℝ))))
    ⟨T.domRestrict g, j.domRestrict⟩
  refine ⟨(Circle.exp ∘ r) * a, (Circle.exp.continuous.comp r.continuous).mul v, fun x i => ?_⟩
  change f x = Circle.exp (r x) * a x
  rw [show r x = g x from DFunLike.congr_fun d ⟨x, i⟩, show Circle.exp (g x) = f x / a x from k i,
      div_mul_cancel]

end

end OAI.Geometry.Skein.SectorLift

/-! Phase selection on a `Region`. -/

namespace OAI.Geometry.Skein.SectorLift

open Function Set Filter
open scoped _root_.Topology
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases Sector

section germ
variable {X : Type} [TopologicalSpace X] [NormalSpace X] {s t : Set X}

theorem extend_germ (f : X → Circle) (hs : IsClosed s) (ht : IsClosed t) (sub : s ⊆ t)
    (ct : ∀ x ∈ s, ∀ᶠ y in 𝓝[t] x, ContinuousWithinAt f t y)
    (ex : ∀ p : X → Circle, ContinuousOn p s → ∃ g : X → Circle, ContinuousOn g t ∧ EqOn p g s) :
    ∃ g : X → Circle, ContinuousOn g t ∧ ∀ x ∈ s, g=ᶠ[𝓝 x] f := by
  classical
  obtain ⟨g, i, k⟩ := ex f (fun _ m => ((ct _ m).self_of_nhdsWithin (sub m)).mono sub)
  let q := f / g
  let z := fun x => (q x : ℂ)
  have eta (x) (m : x∈s) : z x ∈ Complex.slitPlane := by simp [z,q,k m]
  let r := {x | x∈t → z x ∈ Complex.slitPlane ∧ ContinuousWithinAt z t x}
  have ins : s ⊆ interior r := by
    intro x a
    apply mem_interior_iff_mem_nhds.mpr
    apply eventually_nhdsWithin_iff.mp
    have w : ∀ᶠ y in 𝓝[t] x, ContinuousWithinAt z t y := by
      filter_upwards [ct _ a, self_mem_nhdsWithin] with y m n
      exact (continuous_subtype_val.continuousAt.comp_continuousWithinAt
          (m.div' (i _ n)) : ContinuousWithinAt z t y)
    exact (((w.self_of_nhdsWithin (sub a)).eventually (Complex.isOpen_slitPlane.eventually_mem
            (eta x a))).and w)
  obtain ⟨o, U, H, V⟩ := normal_exists_closure_subset hs isOpen_interior ins
  let K := closure o ∩ t
  have hr (x) (a : x ∈ K) : z x ∈ Complex.slitPlane ∧ ContinuousWithinAt z t x := interior_subset
    (s := r) (V a.1) a.2
  let b := Complex.arg ∘ z
  have c : ContinuousOn b K :=
    fun x a => (Complex.continuousAt_arg (hr _ a).1).comp_continuousWithinAt
    ((hr _ a).2.mono inter_subset_right)
  obtain ⟨m, bx⟩ := ContinuousMap.exists_restrict_eq (isClosed_closure.inter ht)
    ⟨K.domRestrict b, c.domRestrict⟩
  let F := (Circle.exp ∘ m) * g
  refine ⟨t.piecewise F f, ((Circle.exp.continuous.comp m.continuous).continuousOn.mul i).congr
    (Set.piecewise_eqOn ..), ?_⟩
  intro x h
  filter_upwards [U.mem_nhds (H h)] with y j
  by_cases a : y ∈ t
  · have k : y ∈ K := ⟨subset_closure j, a⟩
    rw [Set.piecewise_eq_of_mem _ _ _ a]
    change Circle.exp (m y) * g y = f y
    rw [show m y = b y from DFunLike.congr_fun bx ⟨_, k⟩, show Circle.exp (b y) =
        q y from Circle.exp_arg (q y)]
    exact div_mul_cancel ..
  exact Set.piecewise_eq_of_notMem _ _ _ a

end germ

variable {S : Ambient} {A : Region S}

private lemma phaseAt_congr {p q : FramedSubmanifold AmbientSpace S.X 2} {t : Set S.X} {u} {x}
    (e : p.frame=ᶠ[𝓝 x] q.frame) (a : PhaseAt p t u x) : PhaseAt q t u x := by
  have w {x} (e : p.frame x = q.frame x) : x ∈ p.support ↔ x ∈ q.support := by
    rw [← FramedSubmanifold.frame_ne, ← FramedSubmanifold.frame_ne, e]
  refine ⟨fun h => a.off (mt (w e.self_of_nhds).mp h), fun h n g =>
      a.on_sheet ((w e.self_of_nhds).mpr h) ?_⟩
  refine ⟨g.smooth, g.tangent.trans e.self_of_nhds.symm, ?_⟩
  filter_upwards [e.filter_mono nhdsWithin_le_nhds, g.vanish] with y i j using j ∘ (w i).mp

private lemma ground_near_edge (D : A.Filling) {x} (hx : x ∈ A.edge) :
    ∀ᶠ y in 𝓝 x, D.puncturedRegion∈𝓝[A.carrier] y ∧ (y ∈ A.carrier → y ∈ D.puncturedRegion) := by
  have c := (bodies_closed D.slots).isOpen_compl
  have m : x ∈ (bodies D.slots)ᶜ := fun i => hx.2 (D.bodies i)
  filter_upwards [c.mem_nhds m] with y h
  refine ⟨?_, fun i => ⟨i, mt (fun u => holes_subset _ u) h⟩⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (c.mem_nhds h), self_mem_nhdsWithin] with z k n
  exact ⟨n, mt (fun u => holes_subset _ u) k⟩

theorem exists_phaseCorrection (ex : ∀ p : S.X → Circle, ContinuousOn p A.edge →
      ∃ g : S.X → Circle, ContinuousOn g A.carrier ∧ EqOn p g A.edge)
    (C : A.PhasedFilling) {D : A.Filling} {u} (hu : PhaseOn D.sheet D.puncturedRegion u) :
    ∃ v, ContinuousOn v A.carrier ∧ ∀ x ∈ A.edge, v*u =ᶠ[𝓝 x] A.boundaryPhase x := by
  let f := C.phaseFn / u
  have ct : ∀ x ∈ A.edge, ∀ᶠ y in 𝓝[A.carrier] x, ContinuousWithinAt f A.carrier y := by
    intro x hx
    apply eventually_nhdsWithin_iff.mpr
    have w := (C.underlying.collar x hx).trans (D.collar x hx).symm
    filter_upwards [w.eventually_nhds, ground_near_edge C.underlying hx,
        ground_near_edge D hx] with y e i j m
    exact (phaseAt_congr e ((C.phase (i.2 m)).nearer i.1)).ratio ((hu (j.2 m)).nearer j.1)
  obtain ⟨g, i, k⟩ := extend_germ f A.edge_closed A.closed A.edge_subset ct ex
  exact ⟨g, i, fun x m => (show g * u =ᶠ[𝓝 x] C.phaseFn by
      filter_upwards [k x m] with y r
      exact (congrArg (· * u y) r).trans (div_mul_cancel ..)).trans (C.boundary_eq x m)⟩

theorem exists_phasedFilling (hs : Topology.LocalSections.AllTrivial A.carrier Circle)
    (ex : ∀ p : S.X → Circle, ContinuousOn p A.edge →
      ∃ g : S.X → Circle, ContinuousOn g A.carrier ∧ EqOn p g A.edge)
    (h : Nonempty A.PhasedFilling) (D : A.Filling) : ∃ R : A.PhasedFilling, R.underlying = D := by
  obtain ⟨C⟩ := h
  obtain ⟨u, hu⟩ := phase_of_split ((PuncturedDisk.punctured_allTrivial A.closed hs D.apart
    (fun _ k => (D.slots_in k).trans A.freeRegion_subset)).splits) D.bound.isClosed
  obtain ⟨g, i, k⟩ := exists_phaseCorrection ex C hu
  exact ⟨⟨D, g*u, hu.twist (i.mono sdiff_subset), k⟩, rfl⟩

end

end OAI.Geometry.Skein.SectorLift

namespace OAI.Geometry.Skein.SectorLift

open Function Set Filter Metric Manifold.PartialDiffeomorph
open scoped _root_.Topology
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases Sector
open Sector.Meridian Sector.Meridian.Transport Sector.Meridian.Arc Sector.Region
  Sector.Region.Filling
open scoped Sector.Meridian Sector.Meridian.Arc

private abbrev SectorFiber := ℝ × Euclidean 2

variable (U : Arc)

private def halfLength := (U.hi-U.lo)/2

private lemma halfLength_pos : 0 < halfLength U := div_pos (sub_pos.mpr U.pos) (by norm_num)

private lemma mem_closedInterval {t : ℝ} : U.mid + halfLength U * t ∈ U.extent ↔ |t| ≤ 1 := by
  change _ ≤ _ ∧ _ ≤ _ ↔ _
  rw [show U.lo = U.mid - halfLength U from by unfold Arc.mid halfLength; ring,
      show U.hi = U.mid + halfLength U from by unfold Arc.mid halfLength; ring,abs_le]
  have hp := halfLength_pos U
  constructor
  · rintro ⟨v, w⟩
    exact ⟨(mul_le_mul_iff_right₀ hp).mp (show halfLength U * (-1) ≤ halfLength U * t by linarith),
      (mul_le_mul_iff_right₀ hp).mp (show halfLength U * t ≤ halfLength U * 1 by linarith)⟩
  rintro ⟨v, w⟩
  constructor <;> nlinarith

private lemma mem_openInterval {t : ℝ} : U.mid + halfLength U * t ∈ U.interiorInterval ↔ |t| < 1 := by
  change _ < _ ∧ _ < _ ↔ _
  rw [show U.lo = U.mid - halfLength U from by unfold Arc.mid halfLength; ring,
      show U.hi = U.mid + halfLength U from by unfold Arc.mid halfLength; ring,abs_lt]
  have hp := halfLength_pos U
  constructor
  · rintro ⟨v, w⟩
    constructor <;> nlinarith
  rintro ⟨v, w⟩
  constructor <;> nlinarith

variable {S : Ambient} (T : FramedTube S.X) {R : ℝ} (p : 0 < R) (h : R < 1)

private abbrev closedTube := (univ : Set Circle) ×ˢ closedBall (0 : SectorFiber) 1

private abbrev openTube := (univ : Set Circle) ×ˢ ball (0 : SectorFiber) 1

private def rescale : Circle × SectorFiber ≃ₜ ℝ × OpenSolidTorus where
  toFun x := (U.mid + halfLength U * x.2.1, x.1, R • x.2.2)
  invFun x := (x.2.1, (x.1-U.mid) / halfLength U, R⁻¹ • x.2.2)
  left_inv x := by
    ext : 1
    · rfl
    apply Prod.ext <;> simp [p.ne', (halfLength_pos U).ne', mul_comm (halfLength U)]
  right_inv x := by
    ext : 1
    · field_simp [(halfLength_pos U).ne']
      ring
    apply Prod.ext <;> simp [p.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

include p

private lemma rescale_mem_closed (x) :
    rescale U p x ∈ U.extent ×ˢ Meridian.closedTube R ↔ x ∈ closedTube := by
  rw [Set.mem_prod, Set.mem_prod]
  change _ + halfLength U * _ ∈ U.extent ∧ R • x.2.2 ∈ closedBall (0 : Euclidean 2) R ↔ _
  rw [mem_closedInterval, mem_closedBall_zero_iff, mem_closedBall_zero_iff, Prod.norm_def,
      Real.norm_eq_abs,
    max_le_iff, norm_smul, Real.norm_eq_abs, abs_of_pos p, and_iff_right (mem_univ x.1)]
  exact and_congr_right fun _ => by constructor <;> intro hh <;> nlinarith

private lemma rescale_mem_open (x) :
    rescale U p x ∈ U.interiorInterval ×ˢ Meridian.openTube R ↔ x ∈ openTube := by
  rw [Set.mem_prod, Set.mem_prod]
  change _ + halfLength U * _ ∈ U.interiorInterval ∧ R • x.2.2 ∈ ball (0 : Euclidean 2) R ↔ _
  rw [mem_openInterval, mem_ball_zero_iff, mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs,
    max_lt_iff, norm_smul, Real.norm_eq_abs, abs_of_pos p, and_iff_right (mem_univ x.1)]
  exact and_congr_right fun _ => by constructor <;> intro hh <;> nlinarith

private def chartMap := U.path T ∘ (rescale U p)

private def chartInv := (rescale U p).symm ∘ (U.path T).symm

private lemma chartMap_images :
    U.closedSector T R = chartMap U T p '' SectorLift.closedTube ∧ U.openSector T R =
      chartMap U T p '' openTube := by
  have ext (b : Set (ℝ×OpenSolidTorus)) (k) (w : ∀ x : Circle × SectorFiber, rescale U p x ∈ b ↔ x ∈
        k) :
      U.path T '' b = chartMap U T p '' k := by
    rw [chartMap, image_comp]
    have a : rescale U p '' k = b := by
      apply Subset.antisymm
      · exact image_subset_iff.mpr fun x u => (w x).mpr u
      rintro x hx; obtain ⟨z, rfl⟩ := (rescale U p).surjective x
      exact mem_image_of_mem _ ((w _).mp hx)
    rw [a]
  rw [closedSector_eq_image, AxisChart.floor_charts]
  exact ⟨ext _ _ (rescale_mem_closed U p), ext _ _ (rescale_mem_open U p)⟩

private abbrev tubeBoundary := (univ : Set Circle) ×ˢ sphere (0 : SectorFiber) 1

omit p in
private lemma closedTube_diff_openTube :
    SectorLift.closedTube \ SectorLift.openTube = tubeBoundary := by
  ext x; constructor
  · intro y
    refine ⟨trivial, le_antisymm y.1.2 (not_lt.mp ?_)⟩
    exact fun h => y.2 ⟨trivial, h⟩
  intro y
  refine ⟨⟨trivial, le_of_eq y.2⟩, fun p => ?_⟩
  exact p.2.ne y.2

variable (D D' : PhasedBoundaryLink R)
local notation "A" => U.phasedSector T h D D'
include p h
private lemma continuousOn_chartMap : ContinuousOn (chartMap U T p) closedTube :=
  (U.path T).continuousOn.comp
  (rescale U p).continuous.continuousOn
  (fun x e => U.path_source T h ((rescale_mem_closed U p x).mpr e))

private lemma chartInv_chartMap {x} (e : x ∈ SectorLift.closedTube) :
    chartInv U T p (chartMap U T p x) = x := by
  rw [chartInv, chartMap, comp_apply, comp_apply, (U.path T).symm_apply_apply
    (U.path_source T h ((rescale_mem_closed U p x).mpr e)), Homeomorph.symm_apply_apply]

private lemma edge_eq_image : (A).edge = chartMap U T p '' tubeBoundary := by
  change _ \ _ = _; rw [show (A).carrier = _ from (chartMap_images U T p).1, show (A).freeRegion = _ from (chartMap_images U T p).2,
      ← closedTube_diff_openTube]
  have i : InjOn (chartMap U T p) closedTube :=
    ((show LeftInvOn (chartInv U T p) (chartMap U T p) SectorLift.closedTube from
    fun _ e => chartInv_chartMap U T p h e)).injOn
  rw [i.image_sdiff_subset (Set.prod_mono Subset.rfl ball_subset_closedBall)]

private lemma trivialBundles_wall :
    Topology.LocalSections.AllTrivial (U.closedSector T R) Circle := by
  rw [(chartMap_images U T p).1]
  have w : chartMap U T p '' SectorLift.closedTube ⊆ (U.path T).target :=
    image_subset_iff.mpr fun x v =>
    (U.path T).mem_target (U.path_source T h ((rescale_mem_closed U p x).mpr v))
  refine (trivialBundles_circle_prod_closedBall SectorFiber).of_retract
    (continuousOn_chartMap U T p h) (fun _ i => mem_image_of_mem _ i)
    (show ContinuousOn (chartInv U T p) _ from (rescale U p).symm.continuous.comp_continuousOn
      ((U.path T).symm.continuousOn.mono w)) (fun x hx => ?_) ?_
  · obtain ⟨q, s, rfl⟩ := hx; rwa [chartInv_chartMap U T p h s]
  rintro x ⟨q, s, rfl⟩; exact congrArg (chartMap U T p) (chartInv_chartMap U T p h s)

-- Use extension to ambient Euclidean space. After mapping back only need it on the carrier.
private theorem extend_from_edge (f : S.X → Circle) (v : ContinuousOn f (A).edge) :
      ∃ g : S.X → Circle, ContinuousOn g (A).carrier ∧ EqOn f g (A).edge := by
  have w : tubeBoundary ⊆ closedTube := Set.prod_mono Subset.rfl Metric.sphere_subset_closedBall
  rw [edge_eq_image U T p h] at v
  obtain ⟨g, i, k⟩ :=
    extends_circle_prod_sphere (show 3 ≤ Module.finrank ℝ
        SectorFiber by simp [SectorFiber, Euclidean])
    (f ∘ chartMap U T p) (v.comp ((continuousOn_chartMap U T p h).mono w) (fun _ m => mem_image_of_mem _ m))
  rw [show (A).edge = _ from edge_eq_image U T p h D D', show (A).carrier =
      U.closedSector T R from rfl, U.closedSector_eq_image]
  refine ⟨g ∘ chartInv U T p, i.comp_continuousOn ((rescale U p).symm.continuous.comp_continuousOn
    ((U.path T).symm.continuousOn.mono (image_subset_iff.mpr fun x i =>
      (U.path T).mem_target (U.path_source T h i)))), ?_⟩
  rintro x ⟨q, m, rfl⟩
  rw [Function.comp_apply, chartInv_chartMap U T p h (w m)]
  exact k m

theorem exists_sectorLift (e : Nonempty (A).PhasedFilling) (x : (A).Filling) :
    ∃ F : (A).PhasedFilling, F.underlying = x :=
  exists_phasedFilling («A»:=A) (trivialBundles_wall U T p h) (extend_from_edge U T p h D D') e x

theorem exists_profileLift (x : Region.Filling (U.phasedSector T h D D)) :
    ∃ F : Region.PhasedFilling (U.phasedSector T h D D), F.underlying = x :=
  exists_sectorLift U T p h D D ⟨D.sectorId T h U⟩ x

end

end OAI.Geometry.Skein.SectorLift
