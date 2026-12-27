module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Boarding.Reach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Boarding.Coordinates
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UniformComponents
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Itineraries using the universal cover
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Boarding
open CategoryTheory Filter
open Common TruncPath
open scoped Topology Analytic unitInterval

variable {D : Desk}

/-!
## Traversing a local disk
-/

section

open Metric AlgebraicGeometry

variable {S : Sheet D.XΩ} {G : Sheet D.XΩ → Prop} {f : S.V ⟶ Plane}
  {ψ : ℂ → D.Pose} {c : ℂ} {r J : ℝ}

/-- A pose field is lifted to a sheet over a disk,
with coordinate `f` the disk parameter and `z` Lipschitz in it. -/
def Fit (S : Sheet D.XΩ) (f : S.V ⟶ Plane)
    (ψ : ℂ → D.Pose) (c : ℂ) (r J : ℝ) (γ : ArchSector) : Prop :=
  ∃ g : ℂ → S.V.pt (em γ), ContinuousOn g (closedBall c r) ∧
    (∀ x ∈ closedBall c r, (ψ x).proj = D.project S.φ γ (g x) ∧ f.app _ (g x) = x) ∧
    ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r,
      @dist ℂ _ (S.z.app _ (g x) : ℂ) (S.z.app _ (g y) : ℂ) ≤ J * dist x y

lemma sheet_fp (S : Sheet D.XΩ) : S.V.FP :=
  have := Sch.Aff.scheme S.V
  have := plane_lft S.z
  Sch.fp_of_ft _

lemma plane_aff : Plane.Aff := inferInstanceAs (GS.Ga Ω).Aff

lemma plane_fp : Plane.FP := by
  have := plane_aff
  have := Sch.Aff.scheme Plane
  have : LocallyOfFiniteType Plane.scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType (GS.Ga Ω).scheme.hom)
  exact Sch.fp_of_ft _

lemma algebraic_reversion {Y : Sch Ω} (hY : Y.FP) (j : S.V ⟶ Y)
    [LocallyQuasiFinite j.scheme.left] {γ : ArchSector}
    (x : S.V.pt (em γ)) (w : Y.pts Ω) (e : j.app _ x = Y.geometric (em γ) w) :
    ∃ y : S.V.pts Ω, j.onPts Ω y = w ∧ S.V.geometric (em γ) y = x :=
  have := (sheet_fp S).lfp
  have := hY.lfp
  Sch.descends_finite_fiber j w (Sch.finite_fiber_pt j (sheet_fp S) hY _ w) _ x e

variable [IsFinite f.scheme.left]

private lemma uniform (f : S.V ⟶ Plane) [IsFinite f.scheme.left] :
    ∃ N : ℕ, ∀ w : Set Ω, w.Finite →
      (f.onPts Ω ⁻¹' w).Finite ∧ (f.onPts Ω ⁻¹' w).ncard ≤ N * w.ncard := by
  obtain ⟨N, h⟩ := Sch.exists_bound_fiber f (sheet_fp S) plane_fp
  refine ⟨N, fun w hw => ?_⟩
  induction w, hw using Set.Finite.induction_on with
  | empty => simp
  | @insert x w hx hw ih =>
    have hx' : (f.onPts Ω ⁻¹' {x}).Finite := Sch.finite_fiber_pt f (sheet_fp S) plane_fp (.id Ω) x
    rw [Set.ncard_insert_of_notMem hx hw, ←Set.singleton_union, Set.preimage_union,
      Nat.add_comm _ 1, mul_add, mul_one]
    exact ⟨hx'.union ih.1, (Set.ncard_union_le ..).trans
      (Nat.add_le_add (by rw [←Nat.card_coe_set_eq]; exact h Ω (.id Ω) x) ih.2)⟩

private def one (S : Sheet D.XΩ) (z : Set (S.V.pts Ω)) (safe : Safe z)
    (K : Set D.Pose) (hc : IsCompact K) : Plan D where
  ι := Unit
  sheet _ := S
  zone _ := z
  safe _ := safe
  K := K
  compact := hc

private lemma palette
    {z : Set (S.V.pts Ω)} (safe : Safe z) {K : Set D.Pose} (hc : IsCompact K)
    {s : Set (S.V.pts Ω)} (sub : s ⊆ z) (fin : s.Finite)
    {N n : ℕ} (card : s.ncard ≤ N*n^2) {C : ℝ} (hC : (N:ℝ)^2 ≤ C) :
    ∃ p : Set (Leg (one S z safe K hc)), Tiny p n C ∧
      ∀ {γ r x y a b}, x ∈ K → y ∈ K → a ∈ s → b ∈ s →
        Step D S γ a b r x y → Hop γ p r x y := by
  let l (v : s × s) : Leg (one S z safe K hc) :=
    ⟨(), ⟨v.1.val, sub v.1.property⟩, ⟨v.2.val, sub v.2.property⟩⟩
  have := fin.to_subtype
  refine ⟨l '' Set.univ, ⟨Set.finite_univ.image _, ?_⟩,
    fun {γ r x y a b} hx hy ha hb step =>
      ⟨hx, hy, l (⟨a, ha⟩, ⟨b, hb⟩), ⟨_, Set.mem_univ _, rfl⟩, step⟩⟩
  have bound : (Set.univ : Set (s × s)).ncard ≤ N^2 * n^4 := by
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_coe_set_eq]
    exact (Nat.mul_le_mul card card).trans (by apply le_of_eq; ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by positivity))
  exact_mod_cast (Set.ncard_image_le (f := l)).trans bound

private lemma Fit.step {γ : ArchSector} (fit : Fit S f ψ c r J γ)
    (cont : ContinuousOn ψ (closedBall c r)) (hJ : 0 ≤ J)
    {x y : ℂ} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r)
    {w : Set Ω} (mx : x ∈ em γ '' w) (my : y ∈ em γ '' w) :
    ∃ a b, f.onPts Ω a ∈ w ∧ f.onPts Ω b ∈ w ∧
      Step D S γ a b (J * dist x y) (ψ x) (ψ y) := by
  obtain ⟨g, cg, e, d⟩ := fit
  have lift (x : ℂ) (hx : x ∈ closedBall c r) (mx : x ∈ em γ '' w) :
      ∃ a : S.V.pts Ω, f.onPts Ω a ∈ w ∧ S.V.geometric (em γ) a = g x := by
    obtain ⟨z, hz, rfl⟩ := mx
    obtain ⟨a, ha, eq⟩ := algebraic_reversion plane_fp f _ z (e _ hx).2
    exact ⟨a, ha.symm ▸ hz, eq⟩
  obtain ⟨a, ha, ea⟩ := lift x hx mx
  obtain ⟨b, hb, eb⟩ := lift y hy my
  let p := Path.segment x y
  have sub (t) : p t ∈ closedBall c r := (convex_closedBall ..).mapsTo_lineMap hx hy t.2
  refine ⟨a, b, ha, hb, g ∘ p, ⟨cg.comp_continuous p.continuous sub,
    (congrArg g p.source).trans ea.symm, (congrArg g p.target).trans eb.symm, ?_⟩,
    ⟨⟨_, cont.comp_continuous p.continuous sub⟩, congrArg ψ p.source, congrArg ψ p.target⟩,
    fun t => (e _ (sub t)).1⟩
  intro t u
  refine (d _ (sub t) _ (sub u)).trans (mul_le_mul_of_nonneg_left ?_ hJ)
  unfold p
  rw [Path.segment_apply, Path.segment_apply, dist_lineMap_lineMap, Real.dist_eq]
  exact mul_le_of_le_one_left dist_nonneg (abs_sub_le_iff.mpr
    ⟨by linarith [t.2.2, u.2.1], by linarith [u.2.2, t.2.1]⟩)

lemma around_disk {γ : ArchSector}
    (fit : ∀ᶠ τ in 𝓝 γ, Fit S f ψ c r J τ)
    (cont : ContinuousOn ψ (closedBall c r))
    (hr : 0 < r) (hJ : 0 ≤ J) (good : G S)
    {x y : ℂ} (hx : x ∈ closedBall c (r/2)) (hy : y ∈ closedBall c (r/2))
    (ax : x ∈ Set.range (em γ)) (ay : y ∈ Set.range (em γ)) :
    Around G γ (ψ x) (ψ y) := by
  obtain ⟨X, rfl⟩ := ax
  obtain ⟨Y, rfl⟩ := ay
  obtain ⟨b, L, hL, chain⟩ := chain_grid hr hx hy
  have small := fit.and ((near_em γ X).and (near_em γ Y))
  let e : Set Ω := {X, Y}
  have he : e.Finite := (Set.finite_singleton _).insert _
  have := plane_aff
  let z : Set (S.V.pts Ω) := f.onPts Ω ⁻¹' (e ∪ ⋃ n, grid b n)
  have safe : Safe z := Safe.preimage (Y := Plane)
    ((Safe.of_finite (X := Plane) he).union grid_safe) f
  have hc := (isCompact_closedBall c r).image_of_continuousOn cont
  obtain ⟨N, hN⟩ := uniform f
  let M := N * (e.ncard + 1)
  let C := (M:ℝ)^2 + J * L + 1
  refine ⟨_, small, one S z safe _ hc, fun _ => good, C, by unfold C; positivity, ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually chain]
    with k hchain
  let n : ℕ := 2^k
  have hn : 0 < n := by unfold n; positivity
  let w := e ∪ grid b n
  obtain ⟨fin, card⟩ := hN w (he.union (grid_finite hn).1)
  have card' : N * w.ncard ≤ M*n^2 := by
    unfold M
    rw [Nat.mul_assoc, add_mul, one_mul]
    refine Nat.mul_le_mul_left _ ((Set.ncard_union_le ..).trans (Nat.add_le_add
      (Nat.le_mul_of_pos_right _ (by positivity)) (grid_finite hn).2))
  have sub : f.onPts Ω ⁻¹' w ⊆ z :=
    Set.preimage_mono (Set.union_subset_union_right _ (Set.subset_iUnion _ n))
  obtain ⟨p, tiny, intro⟩ := palette safe hc sub fin (card.trans card')
    (show (M:ℝ)^2 ≤ C by unfold C; linarith [mul_nonneg hJ hL.le])
  refine ⟨p, tiny, ?_⟩
  rintro τ ⟨fit, x, y⟩
  obtain ⟨u, X0, Yn, mem, d⟩ := hchain τ
  have m (i) (hi : i ≤ n) : u i ∈ em τ '' w := by
    rcases (mem i hi).2 with eq|eq|⟨v, hv, eq⟩
    · exact ⟨X, Or.inl (.inl rfl), (eq.trans x).symm⟩
    · exact ⟨Y, Or.inl (.inr rfl), (eq.trans y).symm⟩
    · exact ⟨v, Or.inr hv, eq⟩
  refine ⟨ψ ∘ u, congrArg ψ X0, congrArg ψ Yn, fun i hi => ?_⟩
  obtain ⟨a, b, ha, hb, step⟩ := fit.step cont hJ (mem i hi.le).1 (mem _ hi).1 (m i hi.le) (m _ hi)
  refine intro ⟨_, (mem _ hi.le).1, rfl⟩ ⟨_, (mem _ hi).1, rfl⟩ ha hb (step_mono step ?_)
  refine (mul_le_mul_of_nonneg_left (d i hi) hJ).trans ?_
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by unfold C; linarith [sq_nonneg (M:ℝ)]) (by positivity)

end

/-!
## A well-positioned disk
-/

section

open Metric AlgebraicGeometry

variable {γ : ArchSector}

/-- Use z analytically as the first local coordinate. Of the two summands
with difference z, at least one then has nonzero derivative. -/
private lemma chart (S : Sheet D.XΩ) (v : S.V.pt (em γ)) :
    ∃ (f : S.V ⟶ Plane) (e : OpenPartialHomeomorph ℂ (S.V.pt (em γ))),
      IsFinite f.scheme.left ∧ v ∈ e.target ∧
      (∀ x ∈ e.source, f.app _ (e x) = x) ∧
      ∃ d : ℂ, HasStrictDerivAt (F := ℂ) (fun x => (S.z.app _ (e x) : ℂ)) d (e.symm v) := by
  let Z : S.V.pt (em γ) → ℂ := S.z.app _
  have l : IsLocalHomeomorph Z := by
    exact (congrArg (fun t => @IsLocalHomeomorph _ ℂ _ t Z)
      (GS.Ga.pointTopology_eq (em γ))).mp (S.z.isLocalHomeomorph_app _)
  obtain ⟨i, m, eq⟩ := l v
  have han : S.V.AnalyticPtAt i.symm (i v) := by
    refine S.z.analyticPtAt_of_etale (i.symm.continuousAt (i.map_source m))
      ((GS.Ga.analyticPtAt_iff _).mpr (analyticAt_id.congr ?_))
    filter_upwards [i.open_target.mem_nhds (i.map_source m)] with x hx
    exact ((congrFun eq _).trans (i.right_inv hx)).symm
  let a := i v
  let F (f : S.V ⟶ Plane) (z : ℂ) : ℂ := f.app _ (i.symm z)
  have ha (f) : AnalyticAt ℂ (F f) a := (GS.Ga.analyticPtAt_iff _).mp (han.app f)
  have exists_f : ∃ f : S.V ⟶ Plane, IsFinite f.scheme.left ∧ deriv (F f) a ≠ 0 := by
    obtain ⟨g, h, fg, fh, diff⟩ := split S.z (S.z.pullFun hor)
    have de : F (screen h) - F (screen g) =ᶠ[𝓝 a] id := by
      filter_upwards [i.open_target.mem_nhds (i.map_source m)] with x hx
      change S.V.eval (i.symm x) h - S.V.eval (i.symm x) g = x
      rw [←map_sub, diff, Sch.eval_pullFun, eval_hor]
      exact (congrFun eq _).trans (i.right_inv hx)
    have d := de.deriv_eq
    rw [deriv_sub (ha _).differentiableAt (ha _).differentiableAt, deriv_id] at d
    by_cases z : deriv (F (screen g)) a = 0
    · rw [z, sub_zero] at d
      exact ⟨_, screen_finite fh, d ▸ one_ne_zero⟩
    · exact ⟨_, screen_finite fg, z⟩
  obtain ⟨f, fin, nz⟩ := exists_f
  have d := (ha f).hasStrictDerivAt
  have d' := d.hasStrictFDerivAt_equiv nz
  let j := d'.toOpenPartialHomeomorph _
  let e := (i.trans j).symm
  have me : v ∈ e.target := ⟨m, d'.mem_toOpenPartialHomeomorph_source⟩
  refine ⟨f, e, fin, me, fun x hx => j.right_inv hx.1, ?_⟩
  have dj : HasStrictDerivAt j.symm (deriv (F f) a)⁻¹ (e.symm v) := d.to_localInverse nz
  refine ⟨_, dj.congr_of_eventuallyEq ?_⟩
  filter_upwards [e.open_source.mem_nhds (e.map_target me)] with x hx
  exact ((congrFun eq _).trans (i.right_inv hx.2)).symm

private lemma to_fixed {S : Sheet D.XΩ}
    {B : Type} {l : Filter B} {c d : B → ArchSector}
    (h : ∀ z, ∀ᶠ i in l, em (c i) z = em (d i) z)
    {A : Sch D.k} (ha : A.FP) (F : S.V ⟶ A.bc D.toΩ) :
    ∀ᶠ i in l, ∀ (e : S.V.Close (em (c i)) (em (d i))) x y,
      F.app _ x = A.transport (D.fixed (c i)).symm y →
      F.app _ (slide e x) = A.transport (D.fixed (d i)).symm y := by
  have hb := ha.bc D.toΩ
  filter_upwards [slide_bc h ha D.fixed, hb.eventually_close h,
    slide_nat h (sheet_fp S) hb F] with τ a j n e x y eq
  exact (n e j x).trans ((congrArg _ eq).trans (a j y))

private lemma scalar_slide {S : Sheet D.XΩ} (γ : ArchSector) (f : S.V ⟶ Plane) :
    ∀ᶠ τ in 𝓝 γ, ∀ (e : S.V.Close (em γ) (em τ)) x, f.app _ (slide e x) = (f.app _ x : ℂ) := by
  let A := (GS.Ga D.k).space
  have : LocallyOfFiniteType A.scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType (GS.Ga D.k).scheme.hom)
  have : QuasiCompact A.scheme.hom :=
    inferInstanceAs (QuasiCompact (GS.Ga D.k).scheme.hom)
  have ha : A.FP := Sch.fp_of_ft _
  let F : S.V ⟶ A.bc D.toΩ := {app := f.app, naturality := f.naturality}
  filter_upwards [to_fixed (near_em γ) ha F] with τ n e x
  exact n e x (f.app _ x) rfl

private lemma drift {S : Sheet D.XΩ} {f : S.V ⟶ Plane} {ψ c r J}
    (h : Fit S f ψ c r J γ) :
    ∀ᶠ τ in 𝓝 γ, Fit S f ψ c r J τ := by
  obtain ⟨g, cg, eq, d⟩ := h
  filter_upwards [scalar_slide γ f, scalar_slide γ S.z,
    (sheet_fp S).eventually_close (near_em γ),
    D.project_slide (near_em γ) (sheet_fp S) S.φ] with τ ef ez e p
  refine ⟨_, (slide e).continuous.comp_continuousOn cg,
    fun x hx => ⟨(eq _ hx).1.trans (p e _).symm, (ef e _).trans (eq _ hx).2⟩, ?_⟩
  intro x hx y hy
  rw [Function.comp_apply, Function.comp_apply, ez, ez]
  exact d _ hx _ hy

/-- Well-positioned window through the chosen point. -/
lemma disk (S : Sheet D.XΩ) {u : D.Pose} (v : S.V.pt (em γ))
    (hv : u.proj = D.project S.φ γ v) :
    ∃ (f : S.V ⟶ Plane) (ψ : OpenPartialHomeomorph ℂ D.Pose) (r J : ℝ),
      IsFinite f.scheme.left ∧ 0 < r ∧ 0 ≤ J ∧ u ∈ ψ.target ∧
      closedBall (ψ.symm u) r ⊆ ψ.source ∧
      ∀ᶠ τ in 𝓝 γ, Fit S f ψ (ψ.symm u) r J τ := by
  obtain ⟨f, e, fin, v', fe, d, hd⟩ := chart S v
  obtain ⟨q, hq, eq⟩ := D.pose_cover.isCoveringMap.isLocalHomeomorph u
  have l : IsLocalHomeomorph (D.project S.φ γ) :=
    (D.sect γ).symm.isLocalHomeomorph.comp (S.φ.isLocalHomeomorph_app _)
  obtain ⟨p, hp, ep⟩ := l v
  have pu : q u = p v := (congrFun eq u).symm.trans (hv.trans (congrFun ep v))
  have pv : p.symm (q u) = v := by rw [pu, p.left_inv hp]
  let ψ := e.trans (p.trans q.symm)
  have m : u ∈ ψ.target :=
    ⟨⟨hq, show q u ∈ p.target from pu.symm ▸ p.map_source hp⟩,
      show p.symm (q u) ∈ e.target from pv.symm ▸ v'⟩
  have c : ψ.symm u = e.symm v := congrArg _ pv
  rw [←c] at hd
  obtain ⟨J, w, n, d⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r, rpos, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ψ.open_source.mem_nhds (ψ.map_target m)) n)
  refine ⟨f, ψ, r, J, fin, rpos, J.2, m, fun _ h => (sub h).1, drift
    ⟨e, e.continuousOn.mono (fun _ h => (sub h).1.1),
      fun x hx => ⟨?_, fe _ (sub hx).1.1⟩,
      fun _ hx _ hy => d.dist_le_mul _ (sub hx).2 _ (sub hy).2⟩⟩
  exact (congrFun eq _).trans
    ((q.right_inv (sub hx).1.2.2).trans (congrFun ep _).symm)

end

/-!
## Traversing by good windows
-/

section

open Metric AlgebraicGeometry

variable {γ : ArchSector}

private def Land (γ : ArchSector) (u : D.Pose) : Prop :=
  ∃ x, u.proj = D.spot γ x

private lemma fit_test
    {S : Sheet D.XΩ} {f : S.V ⟶ Plane} [IsFinite f.scheme.left]
    {ψ c r J} (fit : Fit S f ψ c r J γ)
    {x : ℂ} (hx : x ∈ closedBall c r) :
    Land γ (ψ x) ↔ x ∈ Set.range (em γ) := by
  obtain ⟨g, _, e, _⟩ := fit
  obtain ⟨p, t⟩ := e x hx
  constructor
  · rintro ⟨y, hy⟩
    have := Sch.locallyQuasiFinite_of_etale S.φ.scheme.left
    obtain ⟨a, _, ha⟩ := algebraic_reversion D.fp S.φ (g x) y
      (by rw [←D.sect_project, ←p, hy, D.sect_spot])
    rw [←ha] at t
    exact ⟨_, (f.naturality (em γ) rfl a).symm.trans t⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨a, _, ha⟩ := algebraic_reversion plane_fp f _ z t
    exact ⟨S.φ.onPts Ω a, by rw [p, ←ha, D.project_geometric]⟩

private lemma dense_scalar (γ : ArchSector) : DenseRange (em γ) := by
  refine Metric.denseRange_iff.mpr fun x r hr => ?_
  obtain ⟨b, h⟩ := exists_nat_gt ‖x‖
  have hp : 0 < b := by exact_mod_cast lt_of_le_of_lt (norm_nonneg _) h
  obtain ⟨n, hn, small⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat (2 * b * Real.pi)).eventually
      (gt_mem_nhds hr))).exists
  obtain ⟨w, _, d⟩ := grid_near γ hn (z := x) hp (by linarith)
  exact ⟨w, dist_comm x _ ▸ d.trans_lt small⟩

variable {G : Sheet D.XΩ → Prop}
  (cover : ∀ x, ∃ S, G S ∧ ∃ v, S.φ.onPts Ω v = x)
include cover

private lemma extend_cover (γ : ArchSector) (u : D.Pose) :
    ∃ S, G S ∧ ∃ v, u.proj = D.project S.φ γ v := by
  have := D.fp.lfp
  have := LocallyOfFiniteType.jacobsonSpace D.XΩ.scheme.hom
  let x := D.sect γ u.proj
  obtain ⟨y, mem, closed⟩ := nonempty_inter_closedPoints
    ((Set.singleton_nonempty (D.XΩ.support x)).mono subset_closure)
    isClosed_closure.isLocallyClosed
  rw [←Sch.range_support] at closed
  obtain ⟨p, rfl⟩ := closed
  obtain ⟨S, h, v, rfl⟩ := cover p
  obtain ⟨w, e⟩ := (Sch.range_app_ac S.φ x).mpr
    ((specializes_iff_mem_closure.mpr mem).mem_open S.φ.scheme.left.isOpenMap.isOpen_range
      ⟨_, (Sch.support_app _ v).symm⟩)
  exact ⟨S, h, w, (D.sect γ).injective (by rw [D.sect_project, e])⟩

private lemma near (γ : ArchSector) (u : D.Pose) :
    (∀ t ∈ 𝓝 u, ∃ v ∈ t, Land γ v) ∧
    ∃ U ∈ 𝓝 u, ∀ x ∈ U, ∀ y ∈ U, Land γ x → Land γ y → Around G γ x y := by
  obtain ⟨S, h, v, e⟩ := extend_cover cover γ u
  obtain ⟨f, ψ, r, J, fin, hr, hj, m, sub, fit⟩ := disk S v e
  have b := ψ.map_nhds_eq (ψ.map_target m)
  rw [ψ.right_inv m] at b
  constructor
  · intro t ht
    rw [←b] at ht
    obtain ⟨x, ⟨m1, m2⟩, a⟩ := mem_closure_iff_nhds.mp (dense_scalar γ (ψ.symm u)) _
      (inter_mem (mem_map.mp ht) (closedBall_mem_nhds _ hr))
    exact ⟨ψ x, m1, (fit_test fit.self_of_nhds m2).mpr a⟩
  · refine ⟨_, b ▸ image_mem_map (closedBall_mem_nhds _ (half_pos hr)), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ax ay
    have alg z (hz : z ∈ closedBall (ψ.symm u) (r/2)) :=
      fit_test fit.self_of_nhds (closedBall_subset_closedBall (half_le_self hr.le) hz)
    exact around_disk fit (ψ.continuousOn.mono sub) hr hj h hx hy
      ((alg x hx).mp ax) ((alg y hy).mp ay)

private lemma chain (u v : D.Pose) (hu : Land γ u) (hv : Land γ v) :
    Around G γ u v := by
  let R (x y : D.Pose) :=
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ a ∈ U, ∀ b ∈ V, Land γ a → Land γ b → Around G γ a b
  suffices R u v by
    obtain ⟨U, hU, V, hV, h⟩ := this
    exact h _ (mem_of_mem_nhds hU) _ (mem_of_mem_nhds hV) hu hv
  refine PreconnectedSpace.induction₂' R (fun x => ?_) ⟨?_⟩ u v
  · obtain ⟨U, hU, h⟩ := (near cover γ x).2
    filter_upwards [eventually_eventually_nhds.mpr hU] with y hy
    exact ⟨⟨U, hU, U, hy, h⟩, ⟨U, hy, U, hU, h⟩⟩
  · rintro x y z ⟨U, hU, V, hV, h⟩ ⟨S, hS, T, hT, g⟩
    obtain ⟨w, ⟨m1, m2⟩, l⟩ := (near cover γ y).1 _ (inter_mem hV hS)
    exact ⟨U, hU, T, hT, fun a ha b hb la lb =>
      (h a ha w m1 la l).trans (g w m2 b hb l lb)⟩

theorem itinerary (p : D.Way) :
    ∃ P : Plan D, (∀ i, G (P.sheet i)) ∧
    ∃ c : ℝ, 1 ≤ c ∧ ∀ s, 0 ≤ s → Nonempty (Layout P p c s) :=
  dispatch G (reach_univ fun γ =>
    chain cover _ _ ⟨_, D.root_spot γ⟩ ⟨_, D.tip_spot p γ⟩)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Boarding
