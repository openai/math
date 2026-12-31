module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Meter
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspConstruct
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp

open scoped Names

open_stabilization_methods

/-!
# Reading cusp data: cube bounds and stability

First part: the moving-jet reads. Second part: playback bounds and stability,
`Soundcheck.make_playback` (the mixed-regularity estimate) and
`Soundcheck.make_secant` (compatibility of on-shell secant limits). See
also the explanations at the start of that part.

# Cube bounds on moving-jet reads

Read spacetime functions at the moving tip, in parameter cubes and
temporal cube norms; budgets allowed. The regularity loss is the read
order plus parameter and temporal cube dimensions. Also derives
corresponding tangent estimates.

Entry points, all in `GaugeRead`:

* `lens`, `dlens`, `lens_focus`, `dlens_focus` for bounds on lenses and
  tangents.
* `view`, `dview` for views; no dependence on s.
* `like`, `like_point` for stability under perturbations.
* `visit_edge`, `visit_tangent` for use on secants.
* `Sq` and `Swing` abbreviate normed-space cube bounds (the latter,
  oscillation, ignores constants).
* `TimeTest` bundles a temporal test box to use in flattening.
* `Site` is a bundle for evaluating on a cube moving in time.
  Used at a merge with a temporal test box.

Techniques:
* For cube bounds on `F(u, x)`, linear in `u`, it suffices to estimate
  with the linear input `u` held constant on the cube, assuming bounds
  for that input in a box gauge.
* Flatten temporal cube axes with parameter cube axes when estimating
  mixed regularity.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.Ultra.UPar

section
open SmoothBranching SmoothBranching.Cusp

open Branching.Ultra SmoothBranching.Ultra Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame Filter Set
open SmoothBranching.Gauge (ofNorm)
open SmoothBranching.Ground (Iso Span)
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Fast

namespace GaugeRead
open SmoothBranching.Extensions

variable {b : Budget} {B : Hy Box} {r s : Hy ℝ}

section
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]

/-- Apply a cube of linear maps; reduce to testing on constant inputs. -/
lemma apply_box (hd : b.PowClosed B.dim)
    {p : Hy (Gauge E)} {q : Hy (Gauge F)}
    (hp : EvValid p) (hq : EvValid q)
    (L : HC (E →ₗ[ℝ] F)) {x : HC E} (hx : x ≲g[b, p.box B] r)
    (h : ∀ y : Hy E, y ≲g[b, p] r → L y ≲g[b, q.box B] s) :
    L x ≲g[b, q.box B] s := by
  refine hq.box_bilinear_coeff (L := fun (l : E →ₗ[ℝ] F) y => l y) hd
    (.of_forall ⟨fun _ _ _ => rfl, fun _ => map_add _⟩)
    (.of_forall (fun a c l y => by simp [mul_smul, smul_comm c a])) ?_
  intro s t hs ht _ m n hm hn
  let y : Hy E := B.coeff t (cshift n x)
  refine (((h y ((hx.box_shift hp hn).coeff ht)).box_shift hq hm).coeff hs).congr ?_
  apply Ev.of_forall
  intro _
  symm
  change LinearMap.applyₗ y (B.coeff s (cshift m L)) = _
  rw [Box.coeff, map_smul, map_cdif]
  rfl

end

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma validN : EvValid (ofNorm (E := E)) := Ev.of_forall Gauge.ofNorm_valid

/-- Shorthand for box bound of norm. -/
abbrev Sq (b : Budget) (B : Hy Box) (x : HC E) (r : Hy ℝ) :=
  x ≲g[b, ofNorm.box B] r

namespace Sq

variable {x y : HC E} {z : HC F}

lemma zero : Sq (E := E) b B 0 r := (validN.box _).zero

lemma add (hx : Sq b B x r) (hy : Sq b B y r) : Sq b B (x + y) r :=
  (validN.box _).add hx hy

lemma sum {ι : Type} (t : Finset ι) (f : HC (ι → E))
    (h : ∀ i ∈ t, Sq b B (f i) r) : Sq b B (∑ i ∈ t, f i) r := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma clm (hx : Sq b B x r) (L : E →L[ℝ] F) : Sq b B (L x) r :=
  hx.box_map validN L.toLinearMap fun z hz =>
    gbound_ofNorm_iff.mpr (.trans
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm z)))
      ((Budget.Bound.const _).mul_left (gbound_ofNorm_iff.mp hz)))

open ContinuousLinearMap

lemma prod (hx : Sq b B x r) (hz : Sq b B z r) : Sq b B (x, z) r :=
  ((hx.clm (inl ..)).add (hz.clm (inr ..))).box_congr
    (.of_forall (fun _ => by simp))

lemma pi {ι : Type} [Fintype ι] [DecidableEq ι] {f : HC (ι → E)}
    (h : ∀ i, Sq b B (f i) r) : Sq b B f r := by
  refine (sum Finset.univ (fun i => single ℝ _ i (f i))
    (fun i _ => (h i).clm _)).box_congr (.of_forall (fun _ => ?_))
  exact Finset.univ_sum_single f

lemma smul (hx : Sq b B x 1) {c : HC ℝ} (hc : Sq b B c r)
    (hd : b.PowClosed B.dim) :
    Sq b B (c • x) r := by
  have h := validN.box_smul_left hd hc hx
  simpa only [mul_one] using h

lemma clm_apply {f : HC (E →L[ℝ] F)} (hf : Sq b B f 1) (hx : Sq b B x r)
    (hd : b.PowClosed B.dim) :
    Sq b B (f x) r :=
  gbound_box_of_N (.trans
    (.of_le (.of_forall (Box.N_nonneg ..)) (.of_forall (B.N_clm_apply_le ..)))
    ((hf.box_N hd).mul_left (hx.box_N hd)))

end Sq

variable {T : Set ℝ} {k : ℕ} {u : HC (Ground E)}

lemma iso [CompleteSpace E] (hT : Span T)
    (hd : Ev (B.dim ≤ k)) (hu : u ≲g[b, (Iso k T).box B] r)
    {z : HC (V 4)} (hz : Ev (B.At (z 0 ∈ T))) (ho : B.osc z ≲[b] 1) :
    Sq b B (u.uncurry z) r := by
  let L (x : V 4) : Ground E →ₗ[ℝ] E :=
    {toFun := fun f => f.uncurry x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  have hs := Ground.convex_slab hT.convex
  refine apply_box ((Budget.PowClosed.const _).of_le hd) Ground.Iso_evValid validN (L z) hu fun f hf =>
    gbound_box_of_N (x := f.uncurry z)
      (cube_of_affine_on (.of_forall (fun [UIdx] => @hs)) (.of_forall (.inr ⟨hs, hT.interior_slab_nonempty⟩))
        (.of_forall one_pos) ?_ (.const _) hd hz ho)
  change f.uncurry ≲g[b, ofNorm.cube k {z : V 4 | z 0 ∈ T}] r at hf
  intro C y hd _ ha hy
  exact gbound_ofNorm_iff.mp ((hf.cube_box validN hd ha hy).coeff .subset_fin_rfl)

/-! ## Oscillation -/

abbrev Swing (b : Budget) (B : Hy Box) (x : HC E) := B.osc x ≲[b] 1

variable {x : HC E}

lemma Sq.swing (hx : Sq b B x 1) (hd : b.PowClosed B.dim) : Swing b B x :=
  .trans (.of_le (.of_forall (Box.osc_nonneg ..)) (.of_forall (Box.osc_le_N ..))) (hx.box_N hd)

namespace Swing

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma prod (hx : Swing b B x) {y : HC F} (hy : Swing b B y) :
    Swing b B (x, y) :=
  .trans (.of_le (.of_forall (Box.osc_nonneg ..)) (.of_forall (Box.osc_prodMk_le ..))) (hx.add hy)

lemma clm (hx : Swing b B x) (L : E →L[ℝ] F) : Swing b B (L x) :=
  .trans (.of_le (.of_forall (Box.osc_nonneg ..)) (.of_forall (Box.osc_clm_le ..)))
    ((Budget.Bound.const _).mul_left hx)

omit [NormedSpace ℝ E]
lemma affine (hd : b.PowClosed B.dim) (hx : Ev (B.Aff 1 x)) : Swing b B x :=
  osc_affine hd.cast hx

lemma crop (hx : Swing b B x) {C : Hy Box} (hc : Ev (B.Block C)) :
    Swing b C (B.crop x) :=
  .trans (.of_le (.of_forall (Box.osc_nonneg ..)) (hc.mono fun h => (h.osc_crop _).le)) hx

end Swing

/-! ## Higher derivatives -/

variable {R : Hy ℝ → Hy ℝ → Prop}

lemma box_pd
    (hT : Span T) (hu : GBound R ((Iso (k + 1) T).box B) u r)
    (hc : Ev (B.At (u.Class 1 T))) (i) :
    GBound R ((Iso k T).box B) (Ground.curry (pd i u.uncurry)) r := by
  refine (hu.box_iso_derivSlice hc (.of_forall hT) i).box_iso_congr ?_
  filter_upwards [hc] with _ h
  intro _ hv t ht
  funext x
  exact (Ground.uncurry_tx ..).symm.trans (Ground.uncurry_derivSlice_eq
    (((h hv) _ ht x).differentiableAt (by decide)) i)

lemma box_pds
    (hT : Span T) (l : List (Fin 4))
    (hu : GBound R ((Iso (k + l.length) T).box B) u r)
    (hc : Ev (B.At (u.Class l.length T))) :
    GBound R ((Iso k T).box B) (Ground.curry (pds l u.uncurry)) r := by
  induction l generalizing k with
  | nil =>
    simp only [pds_nil, Ground.curry_uncurry]
    exact hu
  | cons i l ih =>
    have cd := box_pd hT (ih (k := k + 1)
      (hu.box_iso_of_le (by simp; omega)) (hc.mono fun h _ hv => (h hv).of_le (by simp)))
    simp only [Ground.uncurry_curry] at cd
    refine cd ?_ i
    filter_upwards [hc] with _ h
    intro _ hv t ht x
    simp only [Ground.uncurry_curry]
    exact ((h hv) _ ht x).pds l (by simp [add_comm])

lemma iso_jar [CompleteSpace E] {n : ℕ}
    (hT : Span T) (hd : Ev (B.dim ≤ k))
    (hu : u ≲g[b, (Iso (k + n) T).box B] r)
    (hc : Ev (B.At (u.Class n T)))
    {z : HC (V 4)} (hz : Ev (B.At (z 0 ∈ T))) (ho : Swing b B z) :
    Sq b B (jar n u.uncurry z) r := by
  refine Sq.pi fun i => ?_
  have hlen : i.val.toList.length ≤ n := by simpa using Taylor.mem_through.mp i.property
  have h := iso hT hd (box_pds hT i.val.toList (hu.box_iso_of_le (by omega))
    (hc.mono fun h _ hv => (h hv).of_le hlen)) hz ho
  simp only [Ground.uncurry_curry] at h
  exact h

lemma Sq.step (hd : b.PowClosed B.dim) {n} {a : HC (Jar (Fin 4) (n + 1) E)} {v : HC (V 4)}
    (ha : Sq b B a 1) (hv : Sq b B v r) :
    Sq b B (a.step v) r :=
  Sq.sum _ (fun i => v i • Jar.up i a) fun i _ =>
    (ha.clm (Jar.up i)).smul (hv.clm (ContinuousLinearMap.proj i)) hd

lemma iso_fd [CompleteSpace E]
    (hT : Span T) (hd : Ev (B.dim ≤ k))
    (hu : u ≲g[b, (Iso (k + 1) T).box B] 1)
    (hc : Ev (B.At (u.Class 1 T)))
    {z v : HC (V 4)} (hz : Ev (B.At (z 0 ∈ T))) (ho : Swing b B z)
    (hv : Sq b B v r) :
    Sq b B (fderiv ℝ u.uncurry z v) r := by
  simp only [fderiv_apply_eq_sum_pd]
  refine Sq.sum _ (fun i => v i • pd i u.uncurry z) fun i _ => ?_
  have h := iso hT hd (box_pd hT hu hc i) hz ho
  simp only [Ground.uncurry_curry] at h
  exact h.smul (hv.clm (ContinuousLinearMap.proj i)) ((Budget.PowClosed.const _).of_le hd)

/-! ## Testing temporal bounds -/

/-- Auxiliary temporal box for flattening a temporal-regularity bound. -/
structure TimeTest (B C : Hy Box) (T : Set ℝ) (k : ℕ) (t : HC ℝ) : Prop where
  disjoint : Ev (Disjoint B.axes C.axes)
  dim : Ev (C.dim ≤ k)
  affine : Ev (C.Aff 1 t)
  inside : Ev (C.At (t ∈ T))

namespace TimeTest

variable {C : Hy Box} {t : HC ℝ} {f : HC (ℝ → E)}

/-- Synthesis side. -/
lemma bound
    (h : ∀ (C : Hy Box) (t : HC ℝ), TimeTest B C T k t →
      Sq b (B.merge C) (B.crop f (C.crop t)) r) :
    f ≲g[b, (ofNorm.cube k T).box B] r :=
  validN.flatten_iff.mpr fun _ hd hk _ ha hs => h _ _ ⟨hd, hk, ha, hs⟩

variable (a : TimeTest B C T k t)
include a

/-- Testing side. -/
lemma test (h : f ≲g[b, (ofNorm.cube k T).box B] r) :
    Sq b (B.merge C) (B.crop f (C.crop t)) r :=
  h.flatten validN a.disjoint a.dim a.affine a.inside

lemma swing : Swing b (B.merge C) (C.crop t) :=
  (Swing.affine ((Budget.PowClosed.const _).of_le a.dim) a.affine).crop
    (a.disjoint.mono Box.block_merge_right)

lemma mem : Ev ((B.merge C).At (C.crop t ∈ T)) :=
  a.inside.mono fun h _ _ => Box.crop_at h

lemma merged {d : ℕ} (hd : Ev (B.dim ≤ d)) : Ev ((B.merge C).dim ≤ k + d) := by
  filter_upwards [a.disjoint, a.dim, hd] with _ ha hk hd
  rw [Box.dim_merge ha]
  omega

end TimeTest

/-! ## Reads at the tip -/

variable {θ : Turf} {i v : HC (Input θ)} {t : HC ℝ}

def aim (θ : Turf) : Slots θ →L[ℝ] V 3 :=
  (((Slot.lin_X 0).mk' _).toContinuousLinearMap).comp (ContinuousLinearMap.fst ℝ _ _)

def zip : (ℝ × V 3) →L[ℝ] V 4 where
  toFun p := tx p.1 p.2
  map_add' := map_add (txCLE 3)
  map_smul' := map_smul (txCLE 3)
  cont := (txCLE 3).continuous

lemma Sq.tx {t : HC ℝ} {x : HC (V 3)}
    (ht : Sq b B t r) (hx : Sq b B x r) : Sq b B (SmoothBranching.tx t x) r :=
  (ht.prod hx).clm zip

lemma Swing.tx {t : HC ℝ} {x : HC (V 3)}
    (ht : Swing b B t) (hx : Swing b B x) : Swing b B (SmoothBranching.tx t x) :=
  (ht.prod hx).clm zip

@[simp] lemma aim_apply (q : Slots θ) : aim θ q = q.frame.X 0 := rfl

lemma tangent_tip (hv : Sq b B (v.q t) r) : Sq b B ((v.frame t).pt 0) r := by
  have h := hv.clm (aim θ)
  simp only [aim_apply] at h
  exact Sq.zero.tx h

structure Site (b : Budget) (B : Hy Box) (T : Set ℝ) (k : ℕ) (i : HC (Input θ)) (t : HC ℝ)
    : Prop where
  span : Span T
  dim : Ev (B.dim ≤ k)
  swing : Swing b B t
  mem : Ev (B.At (t ∈ T))
  r : Sq b B i.r 1
  q : Sq b B (i.q t) 1

namespace Site

variable (a : Site b B T k i t)
include a

lemma pow : b.PowClosed B.dim := (Budget.PowClosed.const _).of_le a.dim

lemma tip : Swing b B (i.tip t) := by
  have h := a.q.clm (aim θ)
  simp only [aim_apply] at h
  exact a.swing.tx (h.swing a.pow)

lemma view (hu : i.u ≲g[b, (Iso k T).box B] 1) : Sq b B (i.view t) 1 :=
  a.r.prod (a.q.prod (iso a.span a.dim hu a.mem a.tip))

lemma dview (hu : i.u ≲g[b, (Iso (k + 1) T).box B] 1)
    (hi : Ev (B.At (i.u.Class 1 T)))
    (hr : Sq b B v.r s) (hq : Sq b B (v.q t) s)
    (hv : v.u ≲g[b, (Iso k T).box B] s) :
    Sq b B (i.dview v t) s :=
  hr.prod (hq.prod ((iso a.span a.dim hv a.mem a.tip).add
    (iso_fd a.span a.dim hu hi a.mem a.tip (tangent_tip hq))))

variable {n : ℕ}

lemma look
    (hv : Load b B T (k + n) v s) (hc : Ev (B.At (v.Class n T))) :
    Sq b B (jar n v.g (i.tip t)) s :=
  iso_jar a.span a.dim (hv.s.box_iso_prod hv.u)
    (hc.mono fun h _ hv _ ht x => (((h hv).s) _ ht x).prodMk ((h hv).u _ ht x))
    a.mem a.tip

lemma lens (hi : Load b B T (k + n) i 1) (hc : Ev (B.At (i.Class n T))) :
    Sq b B (i.lens n t) 1 :=
  a.r.prod (a.q.prod (a.look hi hc))

lemma dlens (hi : Load b B T (k + (n + 1)) i 1) (hc : Ev (B.At (i.Class (n + 1) T)))
    (hv : Load b B T (k + n) v s) (hd : Ev (B.At (v.Class n T)))
    (hq : Sq b B (v.q t) s) :
    Sq b B (i.dlens v n t) s :=
  Sq.prod hv.r (hq.prod ((a.look hv hd).add
    (Sq.step a.pow (a.look hi hc) (tangent_tip hq))))

end Site

variable {C : Hy Box} {d n : ℕ}

lemma left : Ev (B.Block (B.merge C)) := .of_forall (Box.block_merge_left ..)

lemma crop_at {p : HC Prop} (h : Ev (B.At p)) :
    Ev (C.At (B.crop p)) :=
  h.mono fun h _ _ => Box.crop_at h

lemma crop_load (h : Load b B T k i r) :
    Load b (B.merge C) T k (B.crop i) r :=
  ⟨h.r.box_crop validN left, h.s.box_crop Ground.Iso_evValid left,
    h.u.box_crop Ground.Iso_evValid left⟩

lemma TimeTest.project {α : Type} {j : HC α}
    (a : TimeTest B C T k t) (f : α → ℝ → E)
    (h : f j ≲g[b, (ofNorm.cube k T).box B] r) :
    Sq b (B.merge C) (f (B.crop j) (C.crop t)) r :=
  a.test (f := f j) h

lemma TimeTest.site {m} (a : TimeTest B C T k t) (hT : Span T) (hd : Ev (B.dim ≤ d))
    (h : PlaysBound b B T m k i 1) :
    Site b (B.merge C) T (k + d) (B.crop i) (C.crop t) :=
  ⟨hT, a.merged hd, a.swing, a.mem, h.r.box_crop validN left, a.project Input.q h.q⟩

variable (hT : Span T) (hd : Ev (B.dim ≤ d))
include hT hd

lemma view (hi : PlaysBound b B T (k + d) k i 1) :
    i.view ≲g[b, (ofNorm.cube k T).box B] 1 :=
  TimeTest.bound fun _ _ a =>
    (a.site hT hd hi).view (hi.u.box_crop Ground.Iso_evValid left)

lemma dview (hi : PlaysBound b B T (k + d + 1) k i 1)
    (hc : Ev (B.At (i.u.Class 1 T)))
    (hv : PlaysBound b B T (k + d) k v r) :
    i.dview v ≲g[b, (ofNorm.cube k T).box B] r :=
  TimeTest.bound fun _ _ a =>
    (a.site hT hd hi).dview (v := B.crop v) (hi.u.box_crop Ground.Iso_evValid left)
      (crop_at hc) (hv.r.box_crop validN left) (a.project Input.q hv.q)
      (hv.u.box_crop Ground.Iso_evValid left)

lemma lens (hi : Sized b B T (k + d + n) k i 1)
    (hc : Ev (B.At (i.Class n T))) :
    i.lens n ≲g[b, (ofNorm.cube k T).box B] 1 :=
  TimeTest.bound fun _ _ a =>
    (a.site hT hd hi.playsBound).lens (crop_load hi.toLoad) (crop_at hc)

lemma dlens (hi : Sized b B T (k + d + (n + 1)) k i 1)
    (hc : Ev (B.At (i.Class (n + 1) T)))
    (hv : Sized b B T (k + d + n) k v r)
    (hd' : Ev (B.At (v.Class n T))) :
    i.dlens v n ≲g[b, (ofNorm.cube k T).box B] r :=
  TimeTest.bound fun _ _ a =>
    (a.site hT hd hi.playsBound).dlens (crop_load hi.toLoad) (crop_at hc)
      (crop_load hv.toLoad) (crop_at hd') (a.project Input.q hv.q)

omit hT hd

lemma margin (hθ : θ.Valid) :
    θ.B + (focus θ + 1) ≤ buffer θ := by
  unfold focus buffer N
  upar at hθ.tower

lemma lens_focus {θ : Turf} (hθ : θ.Valid) {b : Budget} {B : Hy Box}
    (hd : Ev (B.dim ≤ θ.B)) {T : Set ℝ} (hT : Span T)
    {k : ℕ} {i : HC (Input θ)}
    (hi : Ev (B.At (i.Class (buffer θ) T)))
    (hb : Sized b B T (k + buffer θ) k i 1) :
    i.lens (focus θ) ≲g[b, (ofNorm.cube k T).box B] 1 :=
  have := margin hθ
  lens hT hd (hb.of_le (by omega) le_rfl)
    (hi.mono fun h _ hv => (h hv).of_le (by omega))

lemma dlens_focus {θ : Turf} (hθ : θ.Valid) {b : Budget} {B : Hy Box}
    (hd : Ev (B.dim ≤ θ.B)) {T : Set ℝ} (hT : Span T)
    {k : ℕ} {i v : HC (Input θ)}
    (hi : Ev (B.At (i.Class (buffer θ) T)))
    (hb : Sized b B T (k + buffer θ) k i 1)
    (hv : Ev (B.At (v.Class (buffer θ) T)))
    {c : Hy ℝ} (hc : Sized b B T (k + buffer θ) k v c) :
    i.dlens v (focus θ) ≲g[b, (ofNorm.cube k T).box B] c :=
  have := margin hθ
  dlens hT hd (hb.of_le (by omega) le_rfl)
    (hi.mono fun h _ hv => (h hv).of_le (by omega))
    (hc.of_le (by omega) le_rfl)
    (hv.mono fun h _ hv => (h hv).of_le (by omega))

end GaugeRead

/-! ## Stability of reads under small perturbations -/

namespace GaugeRead

open scoped Topology
variable {E : Type} [NormedAddCommGroup E] {x y : Hy E} {x₀ : E}

lemma near_iff : Near (𝓝 x₀) x ↔ ‖x - x₀‖ ≺₀ 1 := by
  simp only [near_nhds_iff, dist_eq_norm, little_one_iff]

lemma beside (hy : Near (𝓝 x₀) y) (h : ‖x - y‖ ≺₀ 1) : Near (𝓝 x₀) x := by
  have h' : Near (𝓝 0) (x - y) := near_iff.mpr (by simpa)
  simpa only [zero_add, sub_add_cancel] using h'.add hy

lemma tiny_sub (hx : Near (𝓝 x₀) x) (hy : Near (𝓝 x₀) y) : ‖x - y‖ ≺₀ 1 := by
  simpa only [sub_self, sub_zero] using near_iff.mp (hx.sub hy)

lemma tiny (h : x ≺₀g[ofNorm] 1) : ‖x‖ ≺₀ 1 :=
  Budget.little_base.mp (gbound_ofNorm_iff.mp h)

variable [NormedSpace ℝ E] {T : Set ℝ} {k : ℕ} {z : Hy (V 4)} {p : V 4}

lemma tiny_pds (hT : Span T) {u : Hy (Ground E)}
    (hc : Ev (u.Class k T)) (hu : u ≺₀g[Iso k T] 1)
    {l : List (Fin 4)} (hlen : l.length ≤ k) (hz : Ev (z 0 ∈ T)) :
    ‖pds l u.uncurry z‖ ≺₀ 1 := by
  have h := (box_pds (k := 0) hT l
    ((hu.iso_of_le (by omega)).const_box Ground.Iso_evValid (Box.unit ∅))
    (hc.mono fun h _ _ => h.of_le hlen)).of_const_box
  change (Ground.curry (pds l u.uncurry)).uncurry ≺₀g[ofNorm.cube 0 {z : V 4 | z 0 ∈ T}] 1 at h
  simp only [Ground.uncurry_curry] at h
  exact tiny (h.cube_apply hz)

lemma near_jar (hT : Span T) {f : Ground E} {u : Hy (Ground E)}
    (hf : f.Class k T) (hu : Ev (u.Class k T))
    (hh : u - f ≺₀g[Iso k T] 1)
    {n} (hn : n ≤ k) (hp : p 0 ∈ T)
    (hz : Ev (z 0 ∈ T)) (ht : Near (𝓝 p) z) :
    Near (𝓝 (jar n f.uncurry p)) (jar n u.uncurry z) := by
  have hd : ContDiffAt ℝ (0 + n : ℕ) f.uncurry p := (hf.of_le (by omega)).at hp
  have h₁ := ht.map_nhds (Jar.cd hd).continuousAt
  have h₂ : Near (𝓝 0) (jar n (u - f).uncurry z) := by
    refine near_pi.mpr fun i => near_iff.mpr ?_
    have hlen : i.val.toList.length ≤ n := by simpa using Taylor.mem_through.mp i.property
    simpa [jar] using tiny_pds hT (hu.mono fun h => h.sub hf) hh (hlen.trans hn) hz
  rw [← zero_add (jar n f.uncurry p)]
  refine (h₂.add h₁).congr ?_
  filter_upwards [hu, hz] with _ hu hz
  rw [← Jar.jar_add (((hu.sub hf).of_le hn).at hz) ((hf.of_le hn).at hz)]
  simp [Ground.uncurry]
  rfl

variable {θ : Turf} {i v : Input θ} {j w : Hy (Input θ)} {t : Hy ℝ} {t₀ : ℝ}

/-- Perturbing reads: field convergence in gauges. At hyper-time
approaching a fixed time, ask slots approach their fixed values. -/
structure Around (T : Set ℝ) (i : Input θ) (t₀ : ℝ)
    (j : Hy (Input θ)) (t : Hy ℝ) : Prop where
  span : Span T
  mem₀ : t₀ ∈ T
  mem : Ev (t ∈ T)
  clock : Near (𝓝 t₀) t
  reg₀ : i.Class (buffer θ) T
  reg : Ev (j.Class (buffer θ) T)
  s : j.s - i.s ≺₀g[Iso (buffer θ) T] 1
  u : j.u - i.u ≺₀g[Iso (buffer θ) T] 1
  r : Near (𝓝 i.r) j.r
  q : Near (𝓝 (i.q t₀)) (j.q t)

namespace Around

variable (a : Around T i t₀ j t)
include a

lemma move {d : Hy ℝ} {d₀} (h : Near (𝓝 d₀) d) :
    Near (𝓝 ((i.frame t₀).pt d₀)) ((j.frame t).pt d) :=
  (h.prodMk (a.q.map_nhds (aim θ).continuous.continuousAt)).map_nhds
    zip.continuous.continuousAt

lemma tip : Near (𝓝 (i.tip t₀)) (j.tip t) := a.move a.clock

lemma peek (hp : p 0 ∈ T) (hz : Ev (z 0 ∈ T)) (ht : Near (𝓝 p) z)
    (hk : k ≤ buffer θ) :
    Near (𝓝 (jar k i.g p)) (jar k j.g z) :=
  near_jar (f := fun t x => (i.s t x, i.u t x))
    (u := fun t x => (j.s t x, j.u t x))
    a.span (fun _ ht x => (a.reg₀.s _ ht x).prodMk (a.reg₀.u _ ht x))
    (a.reg.mono fun h _ ht x => (h.s _ ht x).prodMk (h.u _ ht x))
    (a.s.iso_prod a.u) hk hp hz ht

lemma lens (hk : k ≤ buffer θ) :
    Near (𝓝 (i.lens k t₀)) (j.lens k t) :=
  a.r.prodMk (a.q.prodMk (a.peek a.mem₀ a.mem a.tip hk))

lemma dlens (b : Around T v t₀ w t) (hk : k + 1 ≤ buffer θ) :
    Near (𝓝 (i.dlens v k t₀)) (j.dlens w k t) := by
  have cd : ContDiff ℝ 0 (fun z : Jar (Fin 4) (k + 1) Aux × V 4 => z.1.step z.2) :=
    contDiff_iff_contDiffAt.mpr fun _ => Jar.cd_step contDiffAt_fst contDiffAt_snd
  exact b.r.prodMk (b.q.prodMk ((b.peek a.mem₀ a.mem a.tip (by omega)).add
    (((a.peek a.mem₀ a.mem a.tip hk).prodMk (b.move (.const 0))).map_nhds cd.continuous.continuousAt)))

end Around

lemma like_point (hT : Span T) (hi : Raw T i) (hj : Ev (j.Class (buffer θ) T))
    (hr : ‖j.r - i.r‖ ≺₀ 1)
    (hs : j.s - i.s ≺₀g[Iso (buffer θ) T] 1)
    (hu : j.u - i.u ≺₀g[Iso (buffer θ) T] 1)
    (ht : Ev (t ∈ T)) (ht' : ∃ a ∈ T, Near (𝓝 a) t)
    (hq : ‖j.q t - i.q t‖ ≺₀ 1) :
    ‖j.lens (focus θ) t - i.lens (focus θ) t‖ ≺₀ 1 := by
  obtain ⟨t₀, hm, ht'⟩ := ht'
  have c := hi.qclass.of_le (show 0 ≤ _ by omega) _ hm
  have a : Around T i t₀ j t :=
    ⟨hT, hm, ht, ht', hi.reg, hj, hs, hu, near_iff.mpr hr,
      beside (ht'.map_nhds c.continuousAt) hq⟩
  have he : focus θ ≤ buffer θ := by unfold focus buffer; omega
  exact tiny_sub (a.lens he) (ht'.map_nhds
    (Input.cd_lens ((hi.reg.of_le (by omega)).tip hm) c).continuousAt)

lemma like {θ : Turf} (_hθ : θ.Valid) {T : Set ℝ} (hT : Span T) (hTc : IsCompact T)
    {i : Input θ} (hi : Raw T i) {x : Hy (Input θ)} (hx : Ev (Raw T x))
    (hh : Hush T (x - i)) :
    Like T x i :=
  fun _ ht => like_point hT hi (hx.mono Raw.reg) hh.r hh.s hh.u ht
    (hTc.exists_near ht) (tiny (hh.q.cube_apply ht))

/-! ## Stability on chords -/

def edge {E : Type} [AddCommGroup E] [Module ℝ E] (x y : E) (d c : ℝ) :=
  x + c • (d⁻¹ • (y - x))

lemma tiny_edge {E : Type} [AddCommGroup E] [Module ℝ E] {x y z : Hy E}
    {p : Hy (Gauge E)} (hp : EvValid p)
    (hx : x - z ≺₀g[p] 1) (hy : y - z ≺₀g[p] 1)
    {d c : Hy ℝ} (hd : Ev (0 < d)) (hc : Ev (c ∈ Icc 0 d)) :
    edge x y d c - z ≺₀g[p] 1 := by
  have hm : c * d⁻¹ ≲[.base] 1 := by
    refine .of_abs_le ?_
    filter_upwards [hd, hc] with _ hd hc
    rw [← div_eq_mul_inv, abs_of_nonneg (div_nonneg hc.1 hd.le), abs_one]
    exact div_le_one_of_le₀ hc.2 hd.le
  have hy := hp.smul hm (hp.sub hy hx)
  simp only [one_mul, mul_smul, sub_sub_sub_cancel_right] at hy
  exact (hp.add hx hy).congr (.of_forall (by intro _; exact sub_add_eq_add_sub ..))

structure Visit (T : Set ℝ) (i : Input θ) (j : Hy (Input θ)) : Prop where
  span : Span T
  raw : Raw T i
  current : Ev (Raw T j)
  hush : Hush T (j - i)

lemma raw_add (hi : Raw T i) (hv : Raw T v) : Raw T (i + v) :=
  ⟨hi.reg.add hv.reg, fun _ ht => (hi.qclass _ ht).add (hv.qclass _ ht)⟩

lemma raw_smul (hi : Raw T i) (c : ℝ) : Raw T (c • i) :=
  ⟨hi.reg.smul c, fun _ ht => contDiffAt_const.smul (hi.qclass _ ht)⟩

lemma raw_sub (hi : Raw T i) (hv : Raw T v) : Raw T (i - v) := by
  simpa [sub_eq_add_neg] using raw_add hi (raw_smul hv (-1))

lemma visit_tangent (hT : Span T) {x y : Hy (Input θ)} {d : Hy ℝ}
    (h : Chord T i v x y d) :
    Visit T v (d⁻¹ • (y - x)) :=
  ⟨hT, h.vraw, (h.yraw.and h.xraw).mono fun p => raw_smul (raw_sub p.1 p.2) _, h.hush⟩

lemma visit_edge (hT : Span T) {x y : Hy (Input θ)} {d : Hy ℝ}
    (h : Chord T i v x y d) {c : Hy ℝ} (hc : Ev (c ∈ Icc 0 d)) :
    Visit T i (edge x y d c) where
  span := hT
  raw := h.raw
  current := (h.xraw.and (visit_tangent hT h).current).mono fun p => raw_add p.1 (raw_smul p.2 _)
  hush := {
    r := tiny (tiny_edge (x := x.r) (y := y.r) (z := i.r) validN
      (gbound_ofNorm_iff.mpr (Budget.little_base.mpr h.hush_x.r))
      (gbound_ofNorm_iff.mpr (Budget.little_base.mpr h.hush_y.r)) h.pos hc)
    s := tiny_edge (x := x.s) (y := y.s) (z := i.s) Ground.Iso_evValid h.hush_x.s h.hush_y.s h.pos hc
    u := tiny_edge (x := x.u) (y := y.u) (z := i.u) Ground.Iso_evValid h.hush_x.u h.hush_y.u h.pos hc
    q := tiny_edge (x := x.q) (y := y.q) (z := i.q) (validN.cube ..) h.hush_x.q h.hush_y.q h.pos hc
  }

open SmoothBranching.Gauge in
lemma temporal_deriv (hT : Span T) {f : ℝ → E} {r}
    (hc : ∀ t ∈ T, ContDiffAt ℝ 1 f t)
    (hf : ofNorm.cube (k + 1) T f r) :
    ofNorm.cube k T (deriv f) r := by
  have h : ContDiffOn ℝ 1 f T := fun _ ht => (hc _ ht).contDiffWithinAt
  have hd : ofNorm.cube k T (fderivWithin ℝ f T) r := by
    refine cube_ofNorm_iff.mpr ⟨hf.1, ?_⟩
    simpa only [div_one] using (cube_ofNorm_iff.mp hf).2.derivWithin
      zero_lt_one zero_lt_one (.inr ⟨hT.convex, hT.interior_nonempty⟩)
      (h.differentiableOn (by decide))
      (h.continuousOn_fderivWithin hT.uniqueDiffOn le_rfl)
  rw [← one_mul r]
  refine cube_congr (cube_map (ContinuousLinearMap.apply ℝ E (1 : ℝ))
    ⟨zero_le_one, ?_⟩ hd) (fun t ht => ?_)
  · intro L _ hL
    exact (L.le_opNorm _).trans (by rw [norm_one, mul_one, one_mul]; exact hL)
  · rw [fderivWithin_eq_fderiv (hT.uniqueDiffOn t ht)
      ((hc t ht).differentiableAt (by decide))]
    rfl

lemma diffq (hi : Raw T i) {t} (ht : t ∈ T) : DifferentiableAt ℝ i.q t :=
  (hi.qclass _ ht).differentiableAt (by decide)

lemma Visit.deriv (h : Visit T i j) (ht : t₀ ∈ T) :
    Near (𝓝 (_root_.deriv i.q t₀)) (_root_.deriv j.q t₀) := by
  have hx : (_root_.deriv (j.q - i.q)) ≺₀g[ofNorm.cube 1 T] 1 := by
    refine h.hush.q.map ?_
    filter_upwards [h.current] with _ hh
    exact fun _ => temporal_deriv h.span
      (fun _ ht => ((raw_sub hh h.raw).qclass _ ht).of_le (by decide))
  refine near_iff.mpr (tiny ((hx.cube_apply (.of_forall ht)).congr ?_))
  exact h.current.mono fun hh => deriv_sub (diffq hh ht) (diffq h.raw ht)

lemma Visit.around (h : Visit T i j) (ht : t₀ ∈ T) : Around T i t₀ j t₀ :=
  ⟨h.span, ht, .of_forall ht, .const _, h.raw.reg, h.current.mono Raw.reg, h.hush.s, h.hush.u,
    near_iff.mpr h.hush.r, near_iff.mpr (tiny (h.hush.q.cube_apply (.of_forall ht)))⟩

end GaugeRead

end

/-!
# Playback bounds and stability

Proofs of `PlaybackAPI` and `SecantAPI`, mixed cube estimates and
stability at a reference for difference quotients, respectively.

Mixed estimates use the finite-variable representation: mixed cube
bounds for `view` and `dview`, together with ordinary smooth bounds for
`emit` in its sample variable (paying for the total box dimension at a
flattened box). The tape variable is linear, so in testing a box we can
hold it fixed throughout the box if we allow any tested tape to the same
bill. Linearity for the derivative in sample variables can be extended
over the full space of tapes.

For stability use convergence of reads and a mean value argument on
the segment in input and tape variables. This allows working purely
with first variations, both for the waveform and its first time
derivative. Also treats stability for the slot-field evaluations,
allowing passage to the variational equation.
-/

section
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame Filter Set Branching.Ultra SmoothBranching.Ultra GaugeRead
open SmoothBranching.Gauge (ofNorm)
open SmoothBranching.Ground (Span Iso Rg)
open Branching.EAlg SmoothBranching.EAlg
open scoped Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Fast

namespace Soundcheck

variable {θ : Turf} {P cut η R : ℝ} {k : ℕ}

lemma tapeV : EvValid (Cusp.tape θ P η R) := Ev.of_forall (tape_valid ..)

structure Tune (θ : Turf) (P : ℝ) : Prop where
  valid : θ.Valid
  period : 0 < P

variable [Engine] [EmitAPI]

lemma cd (h : Tune θ P) {z : Sample θ} (hw : z.2.Well cut) (p) :
    ContDiffAt ℝ 3 (emit θ cut P p) z :=
  EmitAPI.cd h.valid h.period (plays_three h.valid P p) hw z.1

def D (cut P : ℝ) (z : Sample θ) :=
  (Build.Deriv z).comp (emit θ cut P)

lemma D_eq (h : Tune θ P) {z : Sample θ} (hw : z.2.Well cut) (p) :
    D cut P z p = fderiv ℝ (emit θ cut P p) z :=
  Build.Deriv_eq ((cd h hw p).differentiableAt (by decide))

lemma jet (h : Tune θ P) (hR : 0 < R) (hk : Reach θ k η)
    {w : View θ} (hw : w.Well cut)
    {z : Hy (Sample θ)} (hz : Near (𝓝 w) z.2)
    {b : Budget} (ht : Real.exp (η * |z.1 0|) ≲[b] 1)
    {p : Hy (ℤ → Page)} {c : Hy ℝ}
    (hp : p ≲g[b, Cusp.tape θ P η R] c) :
    JetAt b k c (emit θ cut P p) z := by
  have ho : IsOpen {w : View θ | w.Well cut} :=
    isOpen_iff_mem_nhds.mpr (fun _ => View.Well.eventually)
  obtain ⟨K, hK, hKw, hK'⟩ := exists_compact_subset ho hw
  obtain ⟨C, hC⟩ := EmitAPI.bound h.valid h.period hR hK (fun _ hy => hK' hy) hk
  obtain ⟨_, hp, hc⟩ := hp
  refine JetAt.of_bound (((Budget.Bound.const C).mul_left ht).mul_left hc) ?_
  filter_upwards [hp, hz.mem (mem_interior_iff_mem_nhds.mp hKw)] with _ hp hz
  exact ⟨EmitAPI.cd h.valid h.period (plays hp hR hk) (hK' hz) z.1,
    jnorm_le_iff.mpr (hC _ hz z.1 _ _ hp)⟩

/-! ## Box estimates for samples -/

omit [Engine] [EmitAPI] in
lemma bounded_exp (η : ℝ) {t : Hy ℝ} {t₀ : ℝ} (ht : Near (𝓝 t₀) t)
    {b : Budget} :
    Real.exp (η * |t|) ≲[b] 1 := by
  obtain ⟨C, _, h⟩ := (ht.map_nhds (f := fun t => Real.exp (η * |t|)) (by fun_prop)).bounded
  exact .trans (.of_abs_le (h.mono fun h => h.le.trans (le_abs_self _))) (.const C)

structure Concert (b : Budget) (B : Hy Box) (T : Set ℝ) (P cut η R : ℝ)
    (z : HC (Sample θ)) : Prop extends Tune θ P where
  pos : 0 < R
  window : Window η T
  swing : Swing b B z
  time : Ev (B.At (z.1 0 ∈ T))
  views : ∃ H : Set (View θ), IsCompact H ∧ (∀ w ∈ H, w.Well cut) ∧
    Ev (B.At (z.2 ∈ H))

variable {b : Budget} {B : Hy Box} {T : Set ℝ} {c : Hy ℝ}

omit [Engine] [EmitAPI] in
lemma sample_box {E F X : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hd : b.PowClosed B.dim) {p : Hy (Gauge E)} (hp : EvValid p)
    (L : E →ₗ[ℝ] X → F) (z : HC X) {x : HC E}
    (hx : x ≲g[b, p.box B] c)
    (h : ∀ y : Hy E, y ≲g[b, p] c → Sq b B (L y z) c) :
    Sq b B (L x z) c :=
  apply_box (x := x) hd hp validN ((LinearMap.proj z).comp L) hx h

omit [Engine] [EmitAPI] in
lemma sample_fd {E F X : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hd : Ev (B.dim ≤ k)) {p : Hy (Gauge E)} (hp : EvValid p)
    (L : E →ₗ[ℝ] X → F) {z : HC X} (hz : Swing b B z) {x : HC E}
    (hx : x ≲g[b, p.box B] c)
    (hL : Ev (B.At (∀ x, DifferentiableAt ℝ (L x) z)))
    (h : ∀ y : Hy E, y ≲g[b, p] c → ∀ a : Hy (Finset ℕ), Ev (a ⊆ B.axes) →
      ∀ w : Hy X, ‖w - vertex a z‖ ≺[b] 1 → JetAt b (k + 1) c (L y) w) :
    Sq b B (fderiv ℝ (L x) z) c := by
  let D : HC (E →ₗ[ℝ] X →L[ℝ] F) := (Build.Deriv z).comp L
  have e (x : HC E) : Ev (B.At (D x = fderiv ℝ (L x) z)) :=
    hL.mono fun h _ hv => Build.Deriv_eq (h hv _)
  refine (apply_box (s := c) ((Budget.PowClosed.const _).of_le hd) hp validN D hx
    (fun y hy => ?_)).box_congr (e x)
  exact (gbound_box_of_N (cube_of_jet_near (fun a ha w he => (h y hy a ha w he).fderiv)
    (.const k) hd hz)).box_congr ((e y).mono fun h _ hv => (h hv).symm)

namespace Concert

variable {z : HC (Sample θ)} (h : Concert b B T P cut η R z)
include h

omit [Engine] [EmitAPI] in
lemma well : Ev (B.At (z.2.Well cut)) := by
  obtain ⟨_, _, hw, hz⟩ := h.views
  exact hz.mono fun hz _ hv => hw _ (hz hv)

lemma test (hk : Reach θ k η)
    {p : Hy (ℤ → Page)} (hp : p ≲g[b, Cusp.tape θ P η R] c)
    (a : Hy (Finset ℕ)) (ha : Ev (a ⊆ B.axes))
    (y : Hy (Sample θ)) (he : ‖y - vertex a z‖ ≺[b] 1) :
    JetAt b k c (emit θ cut P p) y := by
  obtain ⟨H, hH, hW, hz⟩ := h.views
  have e : Near (𝓝 0) (y - vertex a z) :=
    near_iff.mpr (by simpa using he.strict.little)
  obtain ⟨w, hw, hw'⟩ := hH.exists_near (x := (vertex a z).2)
    ((hz.and ha).mono fun p => p.1.vertex p.2)
  have en : Near (𝓝 0) (y.2 - (vertex a z).2) := e.snd
  have hw' : Near (𝓝 w) y.2 := by simpa using en.add hw'
  refine jet h.toTune h.pos hk (hW _ hw) hw' ?_ hp
  rcases h.window with e | ht
  · simp only [e, zero_mul, Real.exp_zero]; exact .rfl
  obtain ⟨t, _, ht⟩ := ht.isCompact_closure.exists_near (x := (vertex a z).1 0)
    ((h.time.and ha).mono fun p => subset_closure (p.1.vertex p.2))
  have e₁ : Near (𝓝 0) (y.1 0 - (vertex a z).1 0) := e.fst.apply 0
  exact bounded_exp _ (t₀ := t) (by simpa using e₁.add ht)

variable {p : HC (ℤ → Page)}

lemma emit_sq (hd : Ev (B.dim ≤ k)) (hk : Reach θ k η)
    (hp : p ≲g[b, (Cusp.tape θ P η R).box B] c) :
    Sq b B (emit θ cut P p z) c :=
  sample_box ((Budget.PowClosed.const _).of_le hd) tapeV
    (emit θ cut P) z hp fun _ hy =>
      gbound_box_of_N (cube_of_jet_near (h.test hk hy) (.const k) hd h.swing)

lemma fd_sq (hd : Ev (B.dim ≤ k)) (hk : Reach θ (k + 1) η)
    (hp : p ≲g[b, (Cusp.tape θ P η R).box B] c) :
    Sq b B (fderiv ℝ (emit θ cut P p) z) c :=
  sample_fd hd tapeV (emit θ cut P) h.swing hp
    (h.well.mono fun hw _ hv x => (cd h.toTune (hw hv) x).differentiableAt (by decide))
    (fun _ => h.test hk)

end Concert

/-! ## Flattening time and space axes -/

/-- Test on a cube with extra axes. -/
structure Stage (b : Budget) (B D : Hy Box) (T : Set ℝ) (k n : ℕ)
    (t : HC ℝ) (x : HC (V 3)) : Prop where
  block : Ev (B.Block D)
  mem : Ev (D.At (t ∈ T))
  dim : Ev (D.dim ≤ n)
  swing : Swing b D (tx t x)
  test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HC (ℝ → E)} {c : Hy ℝ} :
    f ≲g[b, (ofNorm.cube k T).box B] c → Sq b D (B.crop f t) c

variable {D' : Hy Box} {n l d : ℕ} {t : HC ℝ} {x : HC (V 3)}

section
omit [Engine] [EmitAPI]

private lemma crop_crop {α : Type} (B C : Box) (z : Cu α) [CIdx] :
    (B.merge C).crop (B.crop z) = B.crop z := by
  rw [Box.crop, Box.vertex_crop, Finset.inter_assoc,
    Finset.inter_eq_right.mpr (B.block_merge_left C).axes]
  rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma stage_rg {u : HC (Ground E)} (hd : Ev (B.dim ≤ d))
    {j} (hj : j ≤ k) (hl : l + j + d ≤ n)
    (h : ∀ (D : Hy Box) (t : HC ℝ) (x : HC (V 3)), Stage b B D T k n t x →
      Sq b D (B.crop u t x) c) :
    u ≲g[b, (Rg l j T).box B] c := by
  refine (validN.cube ..).flatten_iff.mpr fun C hc hj' t ha ht =>
    validN.flatten_iff.mpr fun S hs hl' x hx _ => ?_
  let M : Hy Box := B.merge C
  let D : Hy Box := M.merge S
  let t' : HC ℝ := M.crop (C.crop t)
  have a : TimeTest B C T j t := ⟨hc, hj', ha, ht⟩
  refine (h D t' (S.crop x) ?_).congr ?_
  swap
  · apply Ev.of_forall
    intro _
    funext
    exact congrArg (fun u : Ground _ => u t' (S.crop x)) (crop_crop B C u).symm
  constructor
  · apply Ev.of_forall
    intro _
    have h₁ := B.block_merge_left C
    have h₂ := M.block_merge_left S
    exact ⟨h₁.axes.trans h₂.axes, fun i hi => (h₂.len _ (h₁.axes hi)).trans (h₁.len i hi)⟩
  · exact crop_at a.mem
  · filter_upwards [hs, hl', a.merged hd] with _ hs hl' hd
    change ((B.merge C).merge S).dim ≤ _
    rw [Box.dim_merge hs]
    omega
  · exact (a.swing.crop left).tx
      ((Swing.affine ((Budget.PowClosed.const _).of_le hl') hx).crop
        (hs.mono Box.block_merge_right))
  · intro E _ _ f c hf
    have a : TimeTest B C T k t := ⟨hc, hj'.mono fun h => h.trans hj, ha, ht⟩
    refine ((a.test hf).box_crop validN left).congr (.of_forall ?_)
    intro _
    funext
    exact congrFun (crop_crop B C f) t'

lemma stage {u : HC (Ground E)} (hd : Ev (B.dim ≤ d))
    (h : ∀ (D : Hy Box) (t : HC ℝ) (x : HC (V 3)), Stage b B D T k (l + k + d) t x →
      Sq b D (B.crop u t x) c) :
    u ≲g[b, (Rg l k T).box B] c ∧ u ≲g[b, (Iso k T).box B] c := by
  refine ⟨stage_rg hd le_rfl le_rfl h, ?_⟩
  simp only [← Ground.IsoOn_univ]
  exact GBound.box_isoOn_of_rg fun _ _ _ => stage_rg hd (by omega) (by omega) h

end

variable {i v : HC (Input θ)} {p dp : HC (ℤ → Page)}

namespace Stage

variable (a : Stage b B D' T k n t x) (h : Tune θ P)
variable (hR : 0 < R) (hw : Window η T)
variable (hi : Visor B T cut i)
variable (hv : i.view ≲g[b, (ofNorm.cube k T).box B] 1)
include a

omit [Engine] [EmitAPI] in
lemma pow : b.PowClosed D'.dim := (Budget.PowClosed.const _).of_le a.dim

include h hR hw hi hv

omit [Engine] [EmitAPI] in
lemma concert :
    Concert b D' T P cut η R (tx t x, B.crop i.view t) := by
  obtain ⟨H, hH, hW, hi⟩ := hi
  refine ⟨h, hR, hw, a.swing.prod ((a.test hv).swing a.pow), a.mem, H, hH, hW, ?_⟩
  filter_upwards [hi, a.mem] with _ hi ht
  exact fun _ hv => Box.crop_at hi t (ht hv)

lemma play (hk : Reach θ n η)
    (hp : p ≲g[b, (Cusp.tape θ P η R).box B] c) :
    Sq b D' (B.crop (i.play cut P p) t x) c :=
  ((a.concert h hR hw hi hv).emit_sq a.dim hk (hp.box_crop tapeV a.block)).box_congr
    (.of_forall (fun _ => (EmitAPI.play (B.crop i) cut P (B.crop p) t x).symm))

lemma dplay (hk : Reach θ (n + 1) η)
    (hd : i.dview v ≲g[b, (ofNorm.cube k T).box B] c)
    (hp : p ≲g[b, (Cusp.tape θ P η R).box B] 1)
    (hdp : dp ≲g[b, (Cusp.tape θ P η R).box B] c) :
    Sq b D' (B.crop (i.dplay v cut P p dp) t x) c := by
  have s := a.concert h hR hw hi hv
  have hf := s.fd_sq a.dim hk (hp.box_crop tapeV a.block)
  have hd := hf.clm_apply (Sq.zero.prod (a.test hd)) a.pow
  refine (hd.add (s.emit_sq a.dim (hk.mono (by omega)) (hdp.box_crop tapeV a.block))).box_congr ?_
  filter_upwards [s.well] with _ hw
  exact fun _ hv => (EmitAPI.dplay h.valid h.period (B.crop p) (B.crop dp)
    (i := B.crop i) (v := B.crop v) (t := t) (hw hv) x).symm

end Stage

theorem make_playback : PlaybackAPI where
  play {_} hθ {_ _ _} hT {_ _ _ _} hP hR hw {_ _ _} hd hk {_} hi hb {_ _} hp :=
    stage hd fun _ _ _ a => a.play ⟨hθ, hP⟩ hR hw hi (GaugeRead.view hT hd hb) hk hp
  dplay {_} hθ {_ _ _} hT {_ _ _ _} hP hR hw {_ _ _} hd hk {_ _} hi hu hb {_} hv {_ _} hp hdp :=
    stage hd fun _ _ _ a => a.dplay ⟨hθ, hP⟩ hR hw hi
      (GaugeRead.view hT hd ⟨hb.r, hb.u.box_iso_of_le (by omega), hb.q⟩)
      hk (GaugeRead.dview hT hd hb hu hv) hp hdp

end Soundcheck
namespace Soundcheck

/-! ## Stability along secants -/

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma edge_header {f : E → F} {x y : E} {d c : ℝ} {u : F}
    (h : HasDerivAt (fun s : ℝ => f (edge x y d c + s • (d⁻¹ • (y - x)))) u 0) :
    HasDerivAt (fun t => f (edge x y d t)) u c := by
  have hh : HasDerivAt (fun t => t - c) 1 c := (hasDerivAt_id' c).sub_const c
  have h := h.scomp_of_eq c hh (sub_self c).symm
  have e (t : ℝ) : c + (t - c) = t := by abel
  simpa only [Function.comp_def, edge, add_assoc, ← add_smul, e, one_smul] using h

private lemma edge_mvt {x y : E} {d ε : ℝ} (hd : 0 < d) {f : E → F} {g : E → E → F} {u : F}
    (h : ∀ c ∈ Icc 0 d, HasDerivAt (fun t => f (edge x y d t))
      (g (edge x y d c) (d⁻¹ • (y - x))) c ∧ ‖g (edge x y d c) (d⁻¹ • (y - x)) - u‖ ≤ ε) :
    ‖d⁻¹ • (f y - f x) - u‖ ≤ ε := by
  let G (t : ℝ) := f (edge x y d t) - t • u
  have ha t (ht : t ∈ Icc 0 d) : HasDerivAt G (g (edge x y d t) (d⁻¹ • (y - x)) - u) t :=
    (h t ht).1.sub (by simpa using (hasDerivAt_id' t).smul_const u)
  rw [← mul_le_mul_iff_right₀ (show 0 < ‖d‖ by simpa [abs_of_pos hd]), ← norm_smul,
    smul_sub, smul_inv_smul₀ hd.ne']
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (ha t ht).hasDerivWithinAt)
    (fun t ht => (h t (Ico_subset_Icc_self ht)).2)
    d (right_mem_Icc.mpr hd.le)
  simpa [G, edge, smul_sub, smul_inv_smul₀ hd.ne', sub_right_comm,
    Real.norm_eq_abs, abs_of_pos hd, mul_comm d] using hh

lemma secant_bound {x y : Hy E} {d : Hy ℝ}
    (hd : Ev (0 < d)) (f : E → F) (g : E → E → F) {u : F}
    (h : ∀ c : Hy ℝ, Ev (c ∈ Icc 0 d) →
      let z : Hy E := edge x y d c
      let v : Hy E := d⁻¹ • (y - x)
      Ev (HasDerivAt (fun a : ℝ => f (z + a • v)) (g z v) 0) ∧ Near (𝓝 u) (g z v)) :
    ‖d⁻¹ • (f y - f x) - u‖ ≺₀ 1 := by
  intro ε he
  have ha : Ev (∀ c ∈ Icc 0 d, HasDerivAt (fun t => f (edge x y d t))
      (g (edge x y d c) (d⁻¹ • (y - x))) c ∧ ‖g (edge x y d c) (d⁻¹ • (y - x)) - u‖ ≤ ε) := by
    refine ev_forall.mpr fun c => ev_imp.mpr fun hc => ?_
    obtain ⟨h₁, h₂⟩ := h c hc
    exact ev_and.mpr ⟨h₁.mono edge_header, by simpa using near_iff.mp h₂ he⟩
  filter_upwards [hd, ha] with _ hd ha
  simpa using edge_mvt hd ha

end

variable {θ : Turf} {T : Set ℝ} {t : ℝ} {i v : Input θ} {j w : Hy (Input θ)}

lemma plenty (h : θ.Valid) : max 3 (depth θ + 1) ≤ buffer θ := by
  refine max_le ?_ ?_ <;> unfold buffer <;> try unfold depth
  all_goals unfold N; upar at h.tower

lemma near_view (a : Visit T i j) (ht : t ∈ T) :
    Near (𝓝 (i.view t)) (j.view t) := by
  have h : Near (𝓝 (i.lens 0 t).view) (j.lens 0 t).view :=
    ((a.around ht).lens (by omega)).map_nhds Lens.viewL.continuous.continuousAt
  simpa using h

lemma raw_cd (h : Raw T v) {k} (hk : k ≤ buffer θ) (ht : t ∈ T) :
    ContDiffAt ℝ k v.g (i.tip t) :=
  ((h.reg.of_le hk).s.at ht).prodMk ((h.reg.of_le hk).u.at ht)

section
variable [Engine] [LocatorAPI]

lemma field_D (hθ : θ.Valid) (hf : i.Fine T) (ht : t ∈ T)
    (a : Visit T i j) (g : Visit T v w) :
    Ev (HasDerivAt (fun c : ℝ => (j + c • w).field t) (j.dfield w t) 0) ∧
      Near (𝓝 (i.dfield v t)) (j.dfield w t) := by
  have := plenty hθ
  constructor
  · filter_upwards [(near_view a ht).mem (hf.view ht).eventually, a.current, g.current]
      with _ hh hi hv
    exact Input.field_var hθ hh (raw_cd hi (by omega) ht) (raw_cd hv (by omega) ht)
  · rw [LocatorAPI.dfield (raw_cd g.raw (by omega) ht)]
    have hfd : ContinuousAt (fderiv ℝ cook) (i.lens (depth θ) t) :=
      (LocatorAPI.smooth hθ (hf.lens ht)).continuousAt_fderiv (by decide)
    refine ((((a.around ht).lens (by omega)).map_nhds hfd).clm_apply
      ((a.around ht).dlens (g.around ht) (by omega))).congr ?_
    exact g.current.mono fun hv => (LocatorAPI.dfield (raw_cd hv (by omega) ht)).symm

variable {x y : Hy (Input θ)} {d : Hy ℝ}

lemma field_bound (hθ : θ.Valid) (hT : Span T) (hf : i.Fine T)
    (hc : Chord T i v x y d) (ht : t ∈ T) :
    ‖d⁻¹ • (y.field t - x.field t) - i.dfield v t‖ ≺₀ 1 :=
  secant_bound hc.pos (fun j : Input θ => j.field t) (fun j w => j.dfield w t)
    fun _ he => field_D hθ hf ht (visit_edge hT hc he) (visit_tangent hT hc)

lemma dlaw (hθ : θ.Valid) (hT : Span T) (hf : i.Fine T)
    (hc : Chord T i v x y d)
    (hx : Ev (x.Law T)) (hy : Ev (y.Law T)) :
    i.DLaw v T := by
  intro t ht
  have h := near_iff.mpr (field_bound hθ hT hf hc ht)
  rw [h.eq_of_eq ((visit_tangent hT hc).deriv ht) ?_]
  · exact (diffq hc.vraw ht).hasDerivAt
  · filter_upwards [hx, hy] with _ hx hy
    exact (((hy t ht).sub (hx t ht)).const_smul _).deriv.symm

end

variable {P cut : ℝ} [Engine] [EmitAPI]

omit [Engine] [EmitAPI] in
lemma cd_one (hθ : θ.Valid) (hi : Raw T i) (ht : t ∈ T) (j : Input θ) :
    ContDiffAt ℝ 1 i.g (j.tip t) :=
  raw_cd (k := 1) hi (by have := plenty hθ; omega) ht

omit [Engine] [EmitAPI] in
lemma cd_two (hθ : θ.Valid) (hi : Raw T i) (ht : t ∈ T) (j : Input θ) :
    ContDiffAt ℝ 2 i.g (j.tip t) :=
  raw_cd (k := 2) hi (by have := plenty hθ; omega) ht

omit [Engine] [EmitAPI] in
lemma speed_var (hθ : θ.Valid)
    (hi : Raw T i) (hv : Raw T v) (ht : t ∈ T) :
    HasDerivAt (fun c : ℝ => (i + c • v).speed t) (i.dspeed v t) 0 := by
  have hd : HasDerivAt (fun c : ℝ => deriv (i + c • v).q t) (deriv v.q t) 0 := by
    have e (c : ℝ) : deriv (i + c • v).q t = deriv i.q t + c • deriv v.q t :=
      ((diffq hi ht).hasDerivAt.add ((diffq hv ht).hasDerivAt.const_smul c)).deriv
    simp_rw [e]
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (deriv v.q t)).const_add (deriv i.q t)
  have hg := Input.lens_var (n := 1) (cd_two hθ hi ht i) (cd_one hθ hv ht i)
  have ha := ((Lens.cd_track.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt _ (hg.prodMk hd)
  simp only [zero_smul, add_zero] at ha
  exact (hasDerivAt_const ..).prodMk ha

lemma dt_D (h : Tune θ P)
    (hi : Raw T i) (hv : Raw T v) (ht : t ∈ T)
    (hw : (i.view t).Well cut) (p q : ℤ → Page) (z) :
    HasDerivAt (fun c : ℝ => ((i + c • v).play cut P (p + c • q)).dt t z)
      ((i.dplay v cut P p q).dt t z) 0 := by
  rw [Input.dplay_dt h.valid h.period hw (cd_two h.valid hi ht i)
      (cd_one h.valid hv ht i) (diffq hi ht) (diffq hv ht)]
  let f (c : ℝ) := (i + c • v).sample t z
  let g (c : ℝ) := (i + c • v).speed t
  have hf : HasDerivAt f (i.delta v t) 0 :=
    (hasDerivAt_const ..).prodMk (Input.view_var
      ((cd_one h.valid hi ht i).snd.differentiableAt (by decide))
      (cd_one h.valid hv ht i).snd.continuousAt)
  have hg : HasDerivAt g (i.dspeed v t) 0 := speed_var h.valid hi hv ht
  have ef : f 0 = i.sample t z := by simp [f]
  have eg : g 0 = i.speed t := by simp [g]
  have hw₀ : (f 0).2.Well cut := ef.symm ▸ hw
  have hd a := ((((cd h hw₀ a).fderiv_right (m := 2) le_rfl).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt _ hf).clm_apply hg
  have hs := (cd h hw₀ p).isSymmSndFDerivAt (by simp; decide)
  have hdr := (hd p).add ((hasDerivAt_id' (0 : ℝ)).smul (hd q))
  simp only [zero_smul, zero_add, one_smul] at hdr
  rw [← ef, ← eg, hs.eq]
  apply hdr.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.snd.eventually hw₀.eventually] with c hw
  have hc := raw_add hi (raw_smul hv c)
  rw [Input.play_dt h.valid h.period hw (cd_one h.valid hc ht _) (diffq hc ht)]
  change fderiv ℝ (emit θ cut P (p + c • q)) (f c) (g c) =
    fderiv ℝ (emit θ cut P p) (f c) (g c) + c • fderiv ℝ (emit θ cut P q) (f c) (g c)
  rw [← D_eq h hw, ← D_eq h hw, ← D_eq h hw, map_add, map_smul]
  rfl

/-! ## Convergence along the edge -/

section
omit [Engine] [EmitAPI]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {z : E} {z' : Hy E} {f : E → F} {g : Hy (E → F)} {c : Hy ℝ}

/-- A jet perturbation at moving points. -/
structure Perturb (k : ℕ) (z : E) (z' : Hy E) (f : E → F) (g : Hy (E → F))
    (c : Hy ℝ) : Prop where
  near : Near (𝓝 z) z'
  cd : ContDiffAt ℝ k f z
  jet : JetAt .base k c (g - f) z'
  small : c ≺₀ 1

lemma Perturb.val (h : Perturb k z z' f g c) : Near (𝓝 (f z)) (g z') :=
  beside (h.near.map_nhds h.cd.continuousAt)
    ((Budget.bound_base.mp h.jet.val).trans_little h.small)

lemma Perturb.fd (h : Perturb (k + 1) z z' f g c) :
    Perturb k z z' (fderiv ℝ f) (fderiv ℝ g) c := by
  refine ⟨h.near, h.cd.fderiv_right (by simp), h.jet.fderiv.congr ?_, h.small⟩
  filter_upwards [h.jet.cd, h.near.mem (h.cd.eventually (by simp))] with _ hg hf
  filter_upwards [hg.eventually (by simp), hf.eventually (by simp)] with x hg hf
  have a := fderiv_add (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp))
  rw [sub_add_cancel] at a
  rw [Pi.sub_apply, a, add_sub_cancel_right]

end

variable {R η : ℝ} {p dp : ℤ → Page} {q r : Hy (ℤ → Page)}

lemma perturb (h : Tune θ P) (hR : 0 < R) (he : η ≤ 0.001)
    {z : Sample θ} (hw : z.2.Well cut) {z' : Hy (Sample θ)} (hz : Near (𝓝 z) z')
    (hq : q - p ≺₀g[Cusp.tape θ P η R] 1) :
    ∃ c : Hy ℝ, Perturb 2 z z' (emit θ cut P p) (emit θ cut P q) c := by
  obtain ⟨c, hq, hc⟩ := hq
  have hk : Reach θ 2 0.001 := by
    constructor
    · norm_num
    · exact le_rfl
    · upar at h.valid.tower
  refine ⟨c, hz, (cd h hw p).of_le (by decide), ?_, Budget.little_base.mp hc⟩
  simp only [← map_sub]
  exact jet h hR hk hw hz.snd (bounded_exp _ (hz.fst.apply 0))
    ⟨c, hq.mono (fun h => tape_mono h hR le_rfl he), .rfl⟩

omit [Engine] [EmitAPI] in
lemma delta_view (hθ : θ.Valid)
    (hi : Raw T i) (hv : Raw T v) (ht : t ∈ T) :
    i.delta v t = (0, (i.dlens v 0 t).view) := by
  rw [Input.view_dlens (n := 0) (cd_one hθ hi ht i)
    ((cd_one hθ hv ht i).of_le (by decide))]
  rfl

omit [Engine] [EmitAPI] in
lemma delta (hθ : θ.Valid) (a : Visit T i j) (g : Visit T v w) (ht : t ∈ T) :
    Near (𝓝 (i.delta v t)) (j.delta w t) := by
  rw [delta_view hθ a.raw g.raw ht]
  refine ((Near.const 0).prodMk (((a.around ht).dlens (g.around ht)
    (by have := plenty hθ; omega)).map_nhds Lens.viewL.continuous.continuousAt)).congr ?_
  filter_upwards [a.current, g.current] with _ hi hv
  exact (delta_view hθ hi hv ht).symm

omit [Engine] [EmitAPI] in
lemma speed (hθ : θ.Valid) (a : Visit T i j) (g : Visit T v w) (ht : t ∈ T) :
    Near (𝓝 (i.speed t)) (j.speed t) ∧
      Near (𝓝 (i.dspeed v t)) (j.dspeed w t) := by
  have := plenty hθ
  have h := ((a.around ht).lens (k := 1) (by omega)).prodMk (a.deriv ht)
  have k := ((a.around ht).dlens (g.around ht) (k := 1) (by omega)).prodMk (g.deriv ht)
  exact ⟨(Near.const _).prodMk
      (h.map_nhds (Lens.cd_track (k := 1)).continuous.continuousAt),
    (Near.const _).prodMk ((h.map_nhds
      ((Lens.cd_track (k := 1)).contDiffAt.continuousAt_fderiv one_ne_zero)).clm_apply k)⟩

lemma dplay_eq (h : Tune θ P)
    (hw : (i.view t).Well cut) (p dp z) :
    i.dplay v cut P p dp t z =
      fderiv ℝ (emit θ cut P p) (i.sample t z) (i.delta v t)+
      emit θ cut P dp (i.sample t z) :=
  EmitAPI.dplay h.valid h.period p dp hw z

lemma stability (h : Tune θ P) (hR : 0 < R) (he : η ≤ 0.001)
    (hw : (i.view t).Well cut)
    (a : Visit T i j) (g : Visit T v w) (ht : t ∈ T)
    (hq : q - p ≺₀g[Cusp.tape θ P η R] 1)
    (hr : r - dp ≺₀g[Cusp.tape θ P η R] 1)
    (z : V 3) :
    Near (𝓝 (i.dplay v cut P p dp t z)) (j.dplay w cut P q r t z) ∧
    Near (𝓝 ((i.dplay v cut P p dp).dt t z)) ((j.dplay w cut P q r).dt t z) := by
  have e := near_view a ht
  have ez : Near (𝓝 (i.sample t z)) (j.sample t z) := (Near.const _).prodMk e
  obtain ⟨_, u⟩ := perturb h hR he (z := i.sample t z) hw ez hq
  obtain ⟨_, w'⟩ := perturb h hR he (z := i.sample t z) hw ez hr
  have δ := delta h.valid a g ht
  obtain ⟨s, ds⟩ := speed h.valid a g ht
  constructor
  · rw [dplay_eq h hw]
    exact ((u.fd.val.clm_apply δ).add w'.val).congr
      ((e.mem hw.eventually).mono fun hw => (dplay_eq h hw ..).symm)
  · rw [Input.dplay_dt h.valid h.period hw
      (cd_two h.valid a.raw ht i) (cd_one h.valid g.raw ht i)
      (diffq a.raw ht) (diffq g.raw ht)]
    refine ((((u.fd.fd.val.clm_apply s).clm_apply δ).add (u.fd.val.clm_apply ds)).add
      (w'.fd.val.clm_apply s)).congr ?_
    filter_upwards [e.mem hw.eventually, a.current, g.current] with _ hw hi hv
    exact (Input.dplay_dt h.valid h.period hw
      (cd_two h.valid hi ht j) (cd_one h.valid hv ht j) (diffq hi ht) (diffq hv ht) ..).symm

abbrev Score (θ : Turf) := Input θ × (ℤ → Page)

def check (cut P t : ℝ) (z : V 3) (a : Score θ) :=
  let f := a.1.play cut P a.2
  (f t z, f.dt t z)

def dcheck (cut P t : ℝ) (z : V 3) (a b : Score θ) :=
  let f := a.1.dplay b.1 cut P a.2 b.2
  (f t z, f.dt t z)

lemma dcheck_D (h : Tune θ P) (hR : 0 < R) (he : η ≤ 0.001)
    (hw : (i.view t).Well cut)
    (a : Visit T i j) (g : Visit T v w) (ht : t ∈ T)
    (hq : q - p ≺₀g[Cusp.tape θ P η R] 1)
    (hr : r - dp ≺₀g[Cusp.tape θ P η R] 1)
    (z : V 3) :
    Ev (HasDerivAt (fun s : ℝ => check cut P t z ((j, q) + s • (w, r)))
      (dcheck cut P t z (j, q) (w, r)) 0) ∧
    Near (𝓝 (dcheck cut P t z (i, p) (v, dp)))
      (dcheck cut P t z (j, q) (w, r)) := by
  constructor
  · filter_upwards [a.current, g.current, (near_view a ht).mem hw.eventually] with _ hi hv hw
    exact (Input.play_var h.valid h.period hw
      ((cd_one h.valid hi ht j).snd.differentiableAt one_ne_zero)
      (cd_one h.valid hv ht j).snd.continuousAt q r z).prodMk
      (dt_D h hi hv ht hw q r z)
  · obtain ⟨s, u⟩ := stability h hR he hw a g ht hq hr z
    exact s.prodMk u

theorem make_secant [LocatorAPI] : SecantAPI where
  like := like
  field {_} hθ {_} hT {_ _} hi {_ _ _} hc {_} ht := field_bound hθ hT hi hc ht
  dlaw {_} hθ {_} hT {_ _} hi {_ _ _} hc := dlaw hθ hT hi hc
  play {θ} hθ {_} hT {P cut _ _} hP hR he {i v} hw {x y d} hc {p dp px py} hp {t} ht z := by
    have h := secant_bound (x := (x, px)) (y := (y, py)) hc.pos
      (check cut P t z) (dcheck cut P t z) (u := dcheck cut P t z (i, p) (v, dp))
      (fun c hc' =>
        dcheck_D ⟨hθ, hP⟩ hR he (hw.view ht)
          (visit_edge hT hc hc') (visit_tangent hT hc) ht
          (tiny_edge tapeV hp.hx hp.hy hc.pos hc') hp.hush z)
    exact ⟨near_iff.mp (near_iff.mpr h).fst, near_iff.mp (near_iff.mpr h).snd⟩

end Soundcheck
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.Soundcheck.make_playback
  Stabilization.Branching.Cusp.Soundcheck.make_secant

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp
