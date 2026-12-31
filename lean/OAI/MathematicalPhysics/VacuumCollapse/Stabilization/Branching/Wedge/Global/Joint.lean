module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Global.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeJet
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Global

open scoped Names

open_stabilization_methods

/-!
# Passing to joint jets

Two convenient closure rules.

* Rewrite the PDE to get high time derivatives on an open set with pointwise
  spatial control. We use tiny rectangular neighborhoods and anisotropic cube norms.
* Interpolate on the final "targeting" cones. Spatial differences, flat on a
  sub-dip and with high spatial norms, vanish rapidly in the dip scale there. This
  recovers smooth differences even with just polynomial control of their joint jets.

We also record some utilities on partial jet operations for ground fields.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Wedge
open Set Filter Branching.Stab SmoothBranching.Stab Branching.Ultra SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ

open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

sb_fix_matrix

namespace Joint

open Branching.Ground SmoothBranching.Ground
open scoped Topology
local notation "cube" => Gauge.ofNorm.cube
local notation:max "cost" b:arg => GBound (Budget.Bound b)

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {b : Budget} {k j : ℕ} {A : Hy ℝ}

section

omit [FiniteDimensional ℝ E]
variable {S : Hy (Set E)} {f : Hy (E → F)}

omit [FiniteDimensional ℝ F] in
lemma cube_cost (hc : Ev (Convex ℝ S)) (hf : ∀ x : Hy E, Ev (x ∈ S) → JetAt b k A f x) :
    cost b (cube k S) f A :=
  (EvValid.cube_box_iff (.of_forall Gauge.ofNorm_valid)).mpr fun _ hd _ ha hx =>
    let hs : b.PowClosed k := .const k
    (gbound_box_ofNorm_iff (hs.of_le hd)).mpr
      (cube_of_jet_on hc hf hs hd hx (osc_affine (hs.of_le hd).cast ha))

lemma cost_jet {x : Hy E} (hf : cost b (cube k S) f A) (hx : Ev (S ∈ 𝓝 x)) (hj : j < k) :
    JetAt b j A f x := by
  obtain ⟨M,hf,hm⟩ := hf
  refine .of_bound hm ?_
  filter_upwards [hf,hx] with i hf hx
  have ha := (Gauge.cube_ofNorm_iff.mp hf).2
  have cd := ((ha.mono interior_subset).contDiffOn zero_lt_one zero_lt_one
    (Or.inl isOpen_interior) hj).contDiffAt (interior_mem_nhds.mpr hx)
  exact ⟨cd, ha.jnorm_le zero_lt_one hx cd hj.le⟩

end

variable {T : Hy (Set ℝ)} {X : Hy (Set (V 3))}

omit [FiniteDimensional ℝ E] in
private lemma nv : EvValid (Gauge.ofNorm (E := E)) := .of_forall Gauge.ofNorm_valid

omit [FiniteDimensional ℝ F] in
lemma compose {u : Hy (Ground E)} (hu : cost b (RgOn k j T X) u 1)
    {H : E → F} (hh : ContDiff ℝ ∞ H)
    (h : ∀ (t : Hy ℝ) (x : Hy (V 3)), Ev (t ∈ T) → Ev (x ∈ X) → ‖u t x‖ ≲ 1) :
    cost b (RgOn k j T X) (fun t x => H (u t x)) 1 := by
  obtain ⟨C, hC, _, hc⟩ := Budget.base.uniform (· ∈ T ×ˢ X) (fun z => ‖u z.1 z.2‖) (fun _ => 1)
    (fun _ hz => Budget.bound_base.mpr (h _ _ (hz.mono fun hz => hz.1) (hz.mono fun hz => hz.2)))
  obtain ⟨M,hm'⟩ := bound_one_iff.mp hC
  apply ((nv.cube ..).cube_box_iff).mpr
  intro c hd t ha ht
  apply nv.flatten_iff.mpr
  intro e hs hk x hax hx
  have hi := (hu.cube_box (nv.cube ..) hd ha ht).flatten nv hs hk hax hx
  have hm : Ev ((c.merge e).dim ≤ j + k) := by
    filter_upwards [hs, hd, hk] with i hs hd hk
    rw [Box.dim_merge hs]; exact Nat.add_le_add hd hk
  have hp := (Budget.PowClosed.const (b := b) _).of_le hm
  rw [gbound_box_ofNorm_iff hp] at hi ⊢
  refine cube_of_contDiffAt (x := u (c.crop t) (e.crop x)) (isCompact_closedBall 0 M)
    (fun _ _ => hh.contDiffAt.of_le (by exact_mod_cast le_top (α := ℕ∞))) hm ?_ ?_
  · filter_upwards [hm',hc,ht,hx] with i hM hc ht hx
    intro ci _
    let : CIdx := ci
    change u (c.crop t) (e.crop x) ∈ Metric.closedBall 0 M
    rw [Metric.mem_closedBall, dist_zero_right]
    simp only [abs_norm, abs_one, mul_one] at hc
    exact le_trans (hc (c.crop t, e.crop x) ⟨Box.crop_at ht, Box.crop_at hx⟩) ((le_abs_self _).trans hM)
  · exact (b.of_bound (Bound.of_le (.of_forall (Box.osc_nonneg ..))
      (.of_forall (Box.osc_le_N ..)))).trans hi

abbrev square (T : Set ℝ) (X : Set (V 3)) : Set (V 4) :=
  {z | z 0 ∈ T ∧ sp z ∈ X}

lemma mem_square {T : Set ℝ} {X : Set (V 3)} {t x}
    (ht : t ∈ T) (hx : x ∈ X) : tx t x ∈ square T X :=
  ⟨by simpa using ht, by simpa using hx⟩

lemma square_convex {T : Set ℝ} {X : Set (V 3)}
    (ht : Convex ℝ T) (hx : Convex ℝ X) : Convex ℝ (square T X) := by
  intro x fx y fy a b ha hb hab
  exact ⟨ht fx.1 fy.1 ha hb hab, hx fx.2 fy.2 ha hb hab⟩

omit [FiniteDimensional ℝ E] in
lemma mixed_cost {f : Hy (Ground E)} (ht : Ev (Convex ℝ T)) (hx : Ev (Convex ℝ X))
    (hf : ∀ z : Hy (V 4), Ev (z ∈ square T X) → JetAt b (k+j) A f.uncurry z) :
    cost b (RgOn k j T X) f A :=
  let h : cost b (IsoOn (k+j) T X) f A :=
    cube_cost (filter_all _ => square_convex ¡ht ¡hx) hf
  h.isoOn_rg le_rfl

omit [FiniteDimensional ℝ E] in
lemma mixed_zero {f : Hy (Ground E)} (hx : Ev (Convex ℝ X))
    (hf : ∀ (t : Hy ℝ), Ev (t ∈ T) → ∀ (x : Hy (V 3)), Ev (x ∈ X) →
      JetAt b k A (f t) x) :
    cost b (RgOn k 0 T X) f A :=
  .cube_zero_of_apply (nv.cube ..) fun _ ht => cube_cost hx (hf _ ht)

lemma square_exists {z : V 4} {D : Set (V 4)} (hz : D ∈ 𝓝 z) :
    ∃ T X, square T X ∈ 𝓝 z ∧ square T X ⊆ D ∧ Span T ∧ IsOpen X ∧ Convex ℝ X := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hz
  have hb : square (Metric.ball (z 0) r) (Metric.ball (sp z) r) = Metric.ball z r := by
    ext y
    have h := dist_tx (y 0) (z 0) (sp y) (sp z)
    simp at h
    simp [square, h]
  refine ⟨_, _, hb.symm ▸ Metric.ball_mem_nhds z hr, hb.symm ▸ hs,
    ⟨convex_ball .., ?_⟩, Metric.isOpen_ball, convex_ball ..⟩
  refine ⟨_, Metric.mem_ball_self hr, z 0 + r/2, ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
variable [RegAPI]

/-- High joint jets from high spatial estimates and a smooth acceleration law,
locally (so the domain can incorporate a time normalization). -/
lemma upgrade {D : Hy (Set (V 4))} {z : Hy (V 4)} (hz : Ev (D ∈ 𝓝 z))
    {u : Hy (Ground E)} {q : Hy (Ground F)}
    {H : F × Jet2 E → E} (hh : ContDiff ℝ ∞ H)
    (eqn : Ev (EqOn u.dt.dt.uncurry (fun x => H (q.uncurry x, u.j2x.uncurry x)) D))
    (spatial : ∀ (t : Hy ℝ) (x : Hy (V 3)), Ev (tx t x ∈ D) →
      AllJetAt b 1 (u t) x ∧ AllJetAt b 1 (u.dt t) x)
    (params : ∀ x : Hy (V 4), Ev (x ∈ D) → AllJetAt b 1 q.uncurry x)
    (low : ∀ x : Hy (V 4), Ev (x ∈ D) → ‖(q.uncurry x, u.j2x.uncurry x)‖ ≲ 1)
    (cd : Ev (∀ x ∈ D, ContDiffAt ℝ 2 u.uncurry x)) :
    AllJetAt b 1 u.uncurry z := by
  obtain ⟨T, h⟩ := ev_exists.mp (hz.mono square_exists)
  obtain ⟨X, h⟩ := ev_exists.mp h
  obtain ⟨hz, h⟩ := ev_and.mp h
  obtain ⟨hs, h⟩ := ev_and.mp h
  obtain ⟨ht, h⟩ := ev_and.mp h
  obtain ⟨hx, hc⟩ := ev_and.mp h
  have hu : Ev (u.ClassOn 2 T X) := by
    filter_upwards [cd,hs] with i cd hs t h₁ x h₂
    exact_mod_cast cd _ (hs (mem_square h₁ h₂))
  have sub {t : Hy ℝ} {x : Hy (V 3)} (ht : Ev (t ∈ T)) (hx : Ev (x ∈ X)) :
      Ev (tx t x ∈ D) := filter_all _ => (¡hs) (mem_square ¡ht ¡hx)
  let P j := ∀ k, cost b (RgOn k j T X) u 1 ∧ cost b (RgOn k j T X) u.dt 1
  have zero : P 0 := fun k =>
    ⟨mixed_zero hc fun _ ht _ hx => (spatial _ _ (sub ht hx)).1 k,
     mixed_zero hc fun _ ht _ hx => (spatial _ _ (sub ht hx)).2 k⟩
  have all (j : ℕ) : P j := by
    induction j with
    | zero => exact zero
    | succ j ih =>
      intro k
      refine ⟨(zero k).1.rgOn_of_dt (ih k).2 (hu.mono fun h => h.of_le (by decide)) ht,
        (zero k).2.rgOn_of_dt ?_ (hu.mono fun h => h.dt) ht⟩
      have g := (ih (k+2)).1.rgOn_j2x (ih (k+1)).2 hu hx
      have f : cost b (RgOn k j T X) q 1 :=
        mixed_cost (ht.mono fun h => h.convex) hc fun _ h =>
          params _ (filter_all _ => (¡hs) ¡h) _
      refine (compose (f.rgOn_prod g) hh ?_).rgOn_congr ?_
      · intro _ _ ht hx
        simpa using low _ (sub ht hx)
      · filter_upwards [eqn,hs] with i he hs t ht x hx
        simpa using (he (hs (mem_square ht hx))).symm
  intro n
  exact cost_jet ((all (n+1) (n+1)).1.rgOn_iso) hz (Nat.lt_succ_self n)

/-- Taking partial jets needs only spatial estimates on a single slice. -/
lemma spatial_j2x {S : Hy (Set (V 3))} {x : Hy (V 3)} (hx : Ev (S ∈ 𝓝 x))
    {u : Hy (Ground E)} {t : Hy ℝ}
    (cd : Ev (∀ y ∈ S, ContDiffAt ℝ 2 u.uncurry (tx t y)))
    (spatial : ∀ y : Hy (V 3), Ev (y ∈ S) →
      JetAt b (k+3) A (u t) y ∧ JetAt b (k+2) A (u.dt t) y) :
    JetAt b k A (u.j2x t) x := by
  obtain ⟨r, hr⟩ := ev_exists.mp (hx.mono fun hx => Metric.mem_nhds_iff.mp hx)
  let Y : Hy (Set (V 3)) := Metric.ball x r
  have hc : Ev (Convex ℝ Y) := .of_forall (fun [UIdx] => convex_ball ..)
  have hu : Ev (u.ClassOn 2 {t} Y) := by
    filter_upwards [hr,cd] with i hr h s hs y hy
    obtain rfl := mem_singleton_iff.mp hs
    exact_mod_cast h _ (hr.2 hy)
  have sp' (s : Hy ℝ) (he : Ev (s ∈ ({t} : Set ℝ))) (y : Hy (V 3)) (hy : Ev (y ∈ Y)) :
      JetAt b (k+3) A (u s) y ∧ JetAt b (k+2) A (u.dt s) y :=
    let h := spatial y (filter_all _ => (¡hr).2 ¡hy)
    ⟨h.1.congr (he.mono fun he => by rw [mem_singleton_iff.mp he]),
     h.2.congr (he.mono fun he => by rw [mem_singleton_iff.mp he])⟩

  have h : cost b (RgOn (k+1) 0 {t} Y) u.j2x A :=
    (mixed_zero hc (fun s he y hy => (sp' s he y hy).1)).rgOn_j2x
      (mixed_zero hc (fun s he y hy => (sp' s he y hy).2)) hu (.of_forall Metric.isOpen_ball)
  exact cost_jet (h.cube_apply (.of_forall rfl)) (hr.mono fun hr =>
    Metric.ball_mem_nhds _ hr.1) (Nat.lt_succ_self k)

omit [RegAPI]

variable {u : Hy (Ground E)} {z : Hy (V 4)}

omit [FiniteDimensional ℝ E] in
lemma joint_j2 (h : JetAt b (k+2) A u.uncurry z) : JetAt b k A u.j2.uncurry z := by
  simp only [uncurry_j2]
  exact ((h.of_le (.of_forall (Nat.le_add_right ..))).prodMk
    (JetAt.pi (p := grad u.uncurry) fun i =>
      (h.pd i).of_le (.of_forall (Nat.le_succ _)))).prodMk
    (JetAt.pi (p := hess u.uncurry) fun i =>
      JetAt.pi (p := fun x => hess u.uncurry x i) fun j => (h.pd j).pd i)

lemma joint_j2x (h : JetAt b (k+2) A u.uncurry z) : JetAt b k A u.j2x.uncurry z :=
  (joint_j2 h).map noTT.toContinuousLinearMap

omit [FiniteDimensional ℝ E] in
lemma joint_dt (h : JetAt b (k+1) A u.uncurry z) : JetAt b k A u.dt.uncurry z := by
  refine (h.fderiv.map (ContinuousLinearMap.apply ℝ E (tx 1 0))).congr ?_
  filter_upwards [h.cd] with i hi
  exact (hi.eventually (by simp)).mono fun _ hg => (dt_eq_fderiv (hg.differentiableAt (by simp)))

/-! ### Flatness from contact in a slice -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma taylor {x y : E} {f : E → F} {M D : ℝ}
    (hf : ContDiff ℝ j f) (hz : f =ᶠ[𝓝 y] 0)
    (hm : 0 ≤ M) (hb : ∀ z, jnorm j f z ≤ M)
    (r : ℕ) (hk : k + r ≤ j) (hx : dist x y ≤ D) :
    jnorm k f x ≤ M * D^r := by
  have hd : 0 ≤ D := dist_nonneg.trans hx
  induction r generalizing k x with
  | zero =>
    rw [pow_zero,mul_one]
    exact (jnorm_mono hk).trans (hb x)
  | succ r ih =>
    refine jnorm_le_iff.mpr fun i hi => ?_
    have hij : (i : ℕ∞ω) < j := Nat.cast_lt.mpr (by omega)
    have he : iteratedFDeriv ℝ i f y = 0 := by
      rw [(hz.iteratedFDeriv ℝ i).eq_of_nhds]
      simp
    rw [pow_succ, ← mul_assoc, ← sub_zero (iteratedFDeriv ℝ i f x), ← he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (show ‖x-y‖ ≤ D by rwa [← dist_eq_norm]) (by positivity))
    apply (convex_closedBall y D).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => hf.differentiable_iteratedFDeriv hij z) _ (Metric.mem_closedBall_self hd) hx
    intro z hz
    rw [norm_fderiv_iteratedFDeriv]
    exact (iteratedFDeriv_le_jnorm le_rfl).trans (ih (by omega) hz)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma taylor_jet {x y : Hy E} {d : Hy ℝ} {f : Hy (E → F)}
    (hf : Jets j A univ f) (hz : Ev (f =ᶠ[𝓝 y] 0)) (hd : dist x y ≲ d)
    (r : ℕ) (hk : k + r ≤ j) :
    JetAt .base k (A * d^r) f x := by
  obtain ⟨C,hc,hp,h⟩ := jetAt_uniform .base (· ∈ (@univ E)) (fun _ => j)
    (fun _ => A) (fun _ => f) id hf
  refine .of_bound (B := C * |A| * dist x y ^ r)
    ((hc.mul_left (.abs (.refl A))).mul (Budget.bound_base.mpr (hd.pow r))) ?_
  filter_upwards [hz,h,hp] with i hz h hp
  exact ⟨(h x trivial).1.of_le (Nat.cast_le.mpr (by omega)),
    taylor (contDiff_iff_contDiffAt.mpr (fun z => (h z trivial).1)) hz
      (by positivity) (fun z => (h z trivial).2) r hk le_rfl⟩
end Joint

/-! ### Geometry and targeting -/

variable {θ : Turf} {τ : Hy (Take θ)}

namespace Rig

variable (D : Rig θ)

abbrev Space (τ : Hy (Take θ)) : Prop := Ev (Shape D.s τ D.M D.ε D.C)
abbrev domain (τ : Take θ) := full τ D.M
abbrev beneath (τ : Take θ) := low τ D.M

abbrev catchment (τ : Take θ) := D.beneath τ D.M.d₀

structure Target (τ : Hy (Take θ)) (d : Hy ℝ) (Y : Hy (Set (V 4))) : Prop where
  shape : D.Space τ
  band : Ev (d ∈ D.band)
  roomy : Ev (Roomy D.ε Y)
  low : Ev (Y ⊆ D.beneath τ d)
  close (t : Hy ℝ) (y : Hy (V 3)) (hy : Ev (y ∈ slice Y t)) :
    ∃ p : Hy (V 3), Ev (p ∈ slice (D.catchment τ) t) ∧ dist y p ≲ d

variable {D} {d : Hy ℝ} {Y : Hy (Set (V 4))}

lemma On.space {I : Type} [Fintype I] {l : Hy (LCField I)} (h : D.On τ l) : D.Space τ :=
  h.ok.mono fun h => h.toShape

namespace Space

variable (h : D.Space τ)
include h

lemma pos : 0 < D.ε := ev_const.mp (h.mono fun h => h.pos)

lemma roomy : Ev (Roomy D.ε (D.domain τ)) := h.mono fun h => h.roomy

lemma catch_mem : D.M.d₀ ∈ D.band := ⟨ev_const.mp (h.mono fun h => h.dp), le_rfl⟩

lemma band_small (hd : Ev (d ∈ D.band)) : d ≲ 1 :=
  Bound.of_le (hd.mono fun h => h.1.le) (filter_all _ => (¡hd).2.trans (¡h).small.le)

lemma catch_open : Ev (IsOpen (D.catchment τ)) :=
  filter_all _ => ((¡h).roomy_low h.catch_mem).isOpen

lemma roomy_high (hd : Ev (d ∈ D.band)) : Ev (Roomy D.ε (D.dip τ d)) :=
  filter_all _ => (¡h).roomy_high ¡hd

lemma dip_subset : Ev (D.dip τ d ⊆ D.domain τ) := h.mono fun h => h.high_full

lemma target {z : Hy (V 4)} (hz : Ev (z ∈ D.domain τ)) :
    ∃ (d : Hy ℝ) (Y : Hy (Set (V 4))), D.Target τ d Y ∧ Ev (z ∈ Y) := by
  obtain ⟨d, hd⟩ := ev_exists.mp ((h.and hz).mono fun hz => hz.1.cover hz.2)
  obtain ⟨hd,hY⟩ := ev_and.mp hd
  obtain ⟨Y,hY⟩ := ev_exists.mp hY
  obtain ⟨hr,hY⟩ := ev_and.mp hY
  obtain ⟨hz,hY⟩ := ev_and.mp hY
  obtain ⟨hs,hc⟩ := ev_and.mp hY
  refine ⟨d, Y, ⟨h, hd, hr, hs, ?_⟩, hz⟩
  intro t y hy
  obtain ⟨p,hp⟩ := ev_exists.mp ((hc.and hy).mono fun hy => hy.1 (tx t y) hy.2)
  refine ⟨sp p, ?_, ?_⟩
  · filter_upwards [hp] with i hp
    have he : p 0 = t := by simpa using hp.2.1
    simpa [slice, ← he] using hp.1
  · refine Bound.of_at (C := D.C * (128 * D.M.Z)) ?_
    filter_upwards [hp,hd] with i hp hd
    rw [abs_of_nonneg dist_nonneg, abs_of_pos hd.1, dist_comm, dist_eq_norm]
    simpa using hp.2.2

end Space

namespace Target

variable (h : D.Target τ d Y)
include h

lemma dip : Ev (Y ⊆ D.dip τ d) :=
  filter_all _ => (¡h.low).trans (¡h.shape).low_high

lemma subset : Ev (Y ⊆ D.domain τ) :=
  filter_all _ => (¡h.dip).trans (¡h.shape).high_full

lemma flat [MoldStencilAPI]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Hy (V 3 → E)} {A t : Hy ℝ} {j k : ℕ}
    (hf : Jets j A (slice (D.domain τ) t) f)
    (hz : Ev (EqOn f 0 (slice (D.catchment τ) t)))
    (r : ℕ) (hk : k+r+8 ≤ j) :
    Jets k (A * d^r) (slice Y t) f := by
  have hr := h.shape.roomy
  have hu := Jets.wrap h.shape.pos hr (hf.of_le hk)
  intro y hy
  obtain ⟨p, hp, hd⟩ := h.close t y hy
  refine (Joint.taylor_jet hu ?_ hd r le_rfl).congr ?_
  · filter_upwards [h.shape, h.shape.catch_open, hp,hz] with i g ho hp hz
    exact ((slice_open ho _).eventually_mem hp).mono fun _ hx =>
      (wrap_eq h.shape.pos g.roomy t _ (g.low_full hx)).trans (hz hx)
  · filter_upwards [hr,h.subset,hy] with i hr hs hy
    have hx : y ∈ slice (D.domain τ) t := hs hy
    exact ((slice_open hr.isOpen _).eventually_mem hx).mono fun _ hx =>
      (wrap_eq h.shape.pos hr t f hx).symm

end Target

end Rig

namespace Joint

open Metric
open scoped Topology

private def inward (y : V 4) := -tx 0 (sp y)

private def center (ε r : ℝ) (y : V 4) := y + (r / ε) • inward y

private lemma center_norm {Y : Set (V 4)} {ε : ℝ} (h : Roomy ε Y)
    {y} (hy : y ∈ Y) (r : ℝ) :
    ‖y - center ε r y‖ ≤ |r / ε| := by
  have hi : ‖inward y‖ ≤ 1 := by
    rw [inward, norm_neg, norm_tx]
    exact max_le (by norm_num) ((norm_le_rad _).trans
      ((h.small (subset_closure hy)).trans (by norm_num)))
  rw [center, norm_sub_rev, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hi

abbrev lane (Y : Set (V 4)) (y : V 4) : Set (V 4) :=
  Y ∩ {z | |z 0 - y 0| < 1}

private lemma center_lane {Y : Set (V 4)} {ε : ℝ} (hp : 0 < ε) (h : Roomy ε Y)
    {y} (hy : y ∈ Y) {r : ℝ} (hr : 0 < r) (hs : r ≤ min (ε*ε) 1) :
    ball (center ε r y) r ∪ segment ℝ (center ε r y) y ⊆ lane Y y := by
  let t := r / ε
  have ht : 0 < t := div_pos hr hp
  have hl : t ≤ ε := (div_le_iff₀ hp).mpr (le_min_iff.mp hs).1
  let x := center ε r y
  have hx : x 0 = y 0 := by simp [x, center, inward]
  refine union_subset ?_ ?_
  · intro z hz
    have hg : ‖z - x‖ < r := by rwa [← dist_eq_norm]
    let v := inward y + t⁻¹ • (z-x)
    have hv : ‖v + tx 0 (sp y)‖ ≤ ε := by
      rw [show v + tx 0 (sp y) = t⁻¹ • (z-x) by simp [v, inward, add_comm], norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      exact (inv_mul_le_iff₀ ht).mpr (by simpa [t,hp.ne'] using hg.le)
    have he : y + t • v = z := by
      rw [show v = inward y + _ from rfl,
        smul_add, smul_inv_smul₀ ht.ne', ← add_assoc]
      change x + (z-x) = _
      abel
    refine ⟨he ▸ h.cone (subset_closure hy) hv ⟨ht,hl⟩, ?_⟩
    change |z 0 - y 0| < 1
    rw [← hx]
    exact lt_of_le_of_lt (norm_le_pi_norm (z-x) 0)
      (hg.trans_le (le_min_iff.mp hs).2)
  · rw [segment_symm, segment_eq_image']
    rintro z ⟨a,ha,rfl⟩
    change y + a • (y + t • inward y - y) ∈ lane Y y
    rw [add_sub_cancel_left, smul_smul]
    refine ⟨?_, by simp [inward]⟩
    rcases ha.1.eq_or_lt with rfl | hpos
    · simpa
    exact h.cone (subset_closure hy) (by simp [inward]; exact hp.le)
      ⟨mul_pos hpos ht, (mul_le_of_le_one_left ht.le ha.2).trans hl⟩

lemma lane_cone {ε : ℝ} {Y : Hy (Set (V 4))} (hp : 0 < ε) (h : Ev (Roomy ε Y))
    {y : Hy (V 4)} (hy : Ev (y ∈ Y)) (b : Budget) :
    InterpCone b (fun z => Ev (z ∈ lane Y y)) y 1 where
  mem := hy.mono fun hy => ⟨hy, by simp⟩
  sub r ht hr := by
    refine ⟨center ε r y, b.of_bound (Bound.of_at ε⁻¹ ?_), ?_⟩
    · filter_upwards [h,hy] with i h hy
      simpa only [abs_norm, abs_mul,abs_inv, abs_of_pos hp, div_eq_inv_mul] using center_norm h hy r
    · have hl : r ≺ 1 := fun he => ht (b.of_bound he)
      have hs := hl.lt_mul (show 0 < min (ε*ε) 1 by positivity)
      simp only [abs_one,mul_one] at hs
      exact fun z hz => filter_all _ =>
        center_lane hp ¡h ¡hy ¡hr ((le_abs_self _).trans (¡hs).le) ¡hz

private lemma huge_inv {d : Hy ℝ} (hp : Ev (0 < d)) (ht : d ≺ 1) : Huge 0 d⁻¹ := by
  intro c hc
  obtain ⟨a,he⟩ := std_zero_iff.mp hc
  apply not_not.mp
  rw [← ev_not]
  intro h
  apply ht
  refine Bound.of_at a ?_
  filter_upwards [hp,he,h] with i hp he h
  rw [he, not_lt, ← one_div, div_le_iff₀ hp] at h
  rwa [abs_one, abs_of_pos hp]

private lemma super {d x a : Hy ℝ} (hp : Ev (0 < d)) (ha : Ev (0 < a)) (ht : d ≺ 1)
    (h : ∀ r : ℕ, x ≲ a * d^r) :
    x ≺[Budget.poly 0 d⁻¹] a := by
  have hu := huge_inv hp ht
  apply hu.strict_poly_iff.mpr
  intro c hc
  obtain ⟨v,he⟩ := std_zero_iff.mp hc
  obtain ⟨n,hn⟩ := exists_nat_gt v
  obtain ⟨C,hC,h⟩ := h (n+1)
  filter_upwards [he, hp, ha, hu.one_lt, hu.const_lt C, h] with i he hp ha hv hs h
  rw [he, abs_of_pos ha]
  rw [abs_of_pos (by positivity : 0 < a * d^(n+1))] at h
  calc
    _ ≤ (d⁻¹ : ℝ) ^ (n : ℝ) * (C * (a * d^(n+1))) := by gcongr; exact hv.le
    _ < (d⁻¹ : ℝ) ^ (n : ℝ) * (d⁻¹ * (a * d^(n+1))) := by gcongr
    _ = _ := by rw [Real.rpow_natCast,pow_succ, inv_pow]; field_simp

private lemma little {x y : Hy ℝ} {b : Budget} (h : x ≺₀[b] y) : x ≲[Budget.base] y := by
  apply Budget.bound_base.mpr
  rcases h with h | h
  · exact (Bound.of_ev_eq h).trans Bound.zero
  · exact (bound_total _ _).resolve_right fun g => h (b.of_bound g)

/-- Super-polynomial smallness beats polynomial control of all-jets. -/
lemma recover {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {z : Hy (V 4)} {Y : Hy (Set (V 4))} {ε : ℝ} {a d : Hy ℝ}
    (hε : 0 < ε) (hr : Ev (Roomy ε Y)) (hz : Ev (z ∈ Y))
    (ha : Ev (0 < a)) (hd : Ev (0 < d))
    (high : ∀ b : Budget, (1 ≲[b] d) →
      ∀ y : Hy (V 4), Ev (y ∈ lane Y z) → AllJetAt b a f y)
    (low : ∀ y : Hy (V 4), Ev (y ∈ lane Y z) → ∀ r : ℕ, ‖f y‖ ≲ a * d^r) :
    AllJetAt .base a f z := by
  have hc := lane_cone hε hr hz
  by_cases ht : 1 ≲ d
  · exact high _ (Budget.bound_base.mpr ht) _ (hc .base).mem
  have hu := huge_inv hd ht
  let b := Budget.poly 0 d⁻¹
  have hb : 1 ≲[b] d := by
    refine hu.bound_poly_iff.mpr ⟨1, .const _, ?_⟩
    filter_upwards [hd] with i hp
    rw [abs_one, Real.rpow_one, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
  intro k
  exact ⟨(high b hb _ (hc b).mem k).cd, little ((hc b).jnorm_little (.const (k+1))
    (fun y hy => (super hd ha ht (low y hy)).little)
    (fun y hy => high b hb y hy (k+1)) (.of_forall (Nat.lt_succ_self k)))⟩

end Joint

namespace Rig.Space

open Joint

theorem finish [MoldStencilAPI]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Rig θ} (h : D.Space τ) {A : Hy (ℝ → ℝ)} {f : Hy (Ground E)}
    (ha : Steady A) (contact : Ev (EqOn f.uncurry 0 (D.catchment τ)))
    (high : ∀ d : Hy ℝ, Ev (d ∈ D.band) → ∀ b : Budget, (1 ≲[b] d) →
      WSmooth b (D.beneath τ d) A f.uncurry)
    (spatial : ∀ (j : ℕ) (t : Hy ℝ), Jets j (A t) (slice (D.domain τ) t) (f t)) :
    WSmooth .base (D.domain τ) A f.uncurry := by
  intro z hz
  obtain ⟨d,Y,hY,hz⟩ := h.target hz
  have ratio (y : Hy (V 4)) (hy : Ev (y ∈ lane Y z)) : A (y 0) ≲ A (z 0) :=
    ha.ratio _ _ (Bound.of_abs_le (hy.mono fun hy => hy.2.le.trans (le_abs_self _)))
  refine recover h.pos hY.roomy hz (ha.pos.mono fun h => h _) (hY.band.mono fun h => h.1)
    (fun b hb y hy => ?_) ?_
  · exact (high d hY.band b hb y (filter_all _ => (¡hY.low) (¡hy).1)).mono
      (b.of_bound (ratio y hy))
  · intro y hy r
    have he (t : Hy ℝ) : Ev (EqOn (f t) 0 (slice (D.catchment τ) t)) :=
      contact.mono (fun h _ hx => by simpa using h hx)
    have hm : Ev (sp y ∈ slice Y (y 0)) :=
      hy.mono fun h => by simpa [slice] using h.1
    exact (Budget.bound_base.mp (hY.flat (spatial _ _) (he _) r
      (k := 0) le_rfl _ hm).val).trans ((ratio y hy).mul .rfl)

end Rig.Space

/-! ### Utility for playing ground fields with variable amplitude -/

open Branching.Ground SmoothBranching.Ground Branching.Micro SmoothBranching.Micro

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def OnAir (k : ℕ) (A : Hy (ℝ → ℝ)) (D : Hy (Set (V 4))) (u : Hy (Ground E)) : Prop :=
  ∀ x : Hy (V 4), Ev (x ∈ D) → JetAt .base k (A (x 0)) u.uncurry x

variable {A : Hy (ℝ → ℝ)} {k : ℕ} {D : Hy (Set (V 4))} {u : Hy (Ground E)}

namespace OnAir

lemma all (h : OnAir k A univ u) (x : Hy (V 4)) : JetAt .base k (A (x 0)) u.uncurry x :=
  h x (.of_forall trivial)

lemma spatial (h : OnAir k A D u) (t : Hy ℝ) : Jets k (A t) (slice D t) (u t) :=
  fun x hx => by simpa using jet_slice (h (tx t x) hx)

lemma of_le {j} (h : OnAir k A D u) (hj : j ≤ k) : OnAir j A D u :=
  fun x hx => (h x hx).of_le (.of_forall hj)

lemma dt (h : OnAir (k+1) A D u) : OnAir k A D u.dt :=
  fun x hx => Joint.joint_dt (h x hx)

lemma cd (h : OnAir k A D u) : Ev (∀ x ∈ D, ContDiffAt ℝ k u.uncurry x) := by
  rw [ev_forall]
  exact fun x => ev_imp.mpr fun hx => (h x hx).cd

lemma class_all (h : OnAir k A univ u) : Ev (u.Class k univ) :=
  h.cd.mono fun h _ _ _ => h _ trivial
lemma restrict (h : OnAir k A univ u) : OnAir k A D u :=
  fun x _ => h.all x

lemma add {v : Hy (Ground E)} (h : OnAir k A D u) (g : OnAir k A D v) :
    OnAir k A D (u + v) :=
  fun x hx => (h x hx).add (g x hx)

lemma sub {v : Hy (Ground E)} (h : OnAir k A D u) (g : OnAir k A D v) :
    OnAir k A D (u - v) :=
  fun x hx => (h x hx).sub (g x hx)

lemma extension [FiniteDimensional ℝ E] [MoldStencilAPI] (h : OnAir (k+8) A D u)
    (ha : Steady A) {ε} (hp : 0 < ε) (hr : Ev (Roomy ε D)) :
    ∃ v : Hy (Ground E), OnAir k A univ v ∧ Ev (EqOn v.uncurry u.uncurry D) ∧
      Ev (v.Per univ) := by
  let v : Hy (Ground E) := fun t x => dress ε 1 D u.uncurry (tx t x)
  have eq : Ev (v.uncurry = dress ε 1 D u.uncurry) := .of_forall (by intro; ext; simp [v, uncurry])
  refine ⟨v, ?_, filter_all _ => by rw [¡eq]; exact ((¡hr).dress_stats hp zero_lt_one).eqOn _,
    hr.mono fun h t _ => (h.dress_stats hp zero_lt_one).per _ t⟩
  intro x _
  refine (jet_dress hp zero_lt_one (.of_forall le_rfl) hr (f := u.uncurry) ?_).congr
    (eq.mono fun eq => eq ▸ by rfl)
  intro y hy
  refine (h y (hy.mono fun h => h.1)).mono (Budget.bound_base.mpr (ha.ratio _ _ ?_))
  exact Bound.of_abs_le (hy.mono fun h => h.2.le.trans (le_abs_self _))

variable {I : Type} [Fintype I] {u : Hy (Field I)}

lemma sheets (h : OnAir (k+1) A D u) (t : Hy ℝ) :
    Sheets k (A t) (slice D t) (u.pair t) :=
  ⟨(h.of_le (Nat.le_succ _)).spatial t, h.dt.spatial t⟩

lemma play [TorBoxAPI] (h : OnAir 21 A univ u) (ha : Steady A) (hp : Ev (u.Per univ)) :
    Ev (Rig.Playable u) := by
  have hc := (h.of_le (show 2 ≤ 21 by decide)).class_all
  have hv : EvValid (Phase.gauge (E := I → ℝ) 20) := .of_forall Phase.gauge_valid
  have pair (t : Hy ℝ) : GBound Budget.base.Bound (Phase.gauge 20) (u.pair t) (A t) :=
    ((torGauge_evValid _).prod_iff (torGauge_evValid _)).mpr
      ⟨(GBound.tor_of_jetAt (hp.mono fun h => h _ trivial)
        (fun _ => (h.sheets (k := 20) t).1 _ (.of_forall trivial))).tor_of_le (by norm_num),
       (GBound.tor_of_jetAt (filter_all _ =>
        (¡hp).dt ((¡hc).of_le (by decide)) .univ _ trivial)
        (fun _ => (h.sheets (k := 20) t).2 _ (.of_forall trivial))).tor_of_le (by norm_num)⟩
  obtain ⟨C, _, pos, hw⟩ := hv.uniform (fun _ => True) _ _ (fun t _ => pair t)
  filter_upwards [hc, hw, pos, ha.cont] with i hc hw hp ha
  refine ⟨hc, fun a b => ?_⟩
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc a b) ha.continuousOn
  exact ⟨C * |M|, mul_nonneg hp.le (abs_nonneg _),
    (hc.mono (subset_univ _)).of_le (by decide),
    fun t ht => Phase.gauge_valid.mono (hw t trivial)
      (mul_le_mul_of_nonneg_left ((hM t ht).trans (le_abs_self _)) hp.le)⟩

end OnAir

omit [NormedSpace ℝ E] in
lemma per_sub {v : Ground E} {u : Ground E} (hu : u.Per univ) (hv : v.Per univ) :
    (u-v).Per univ :=
  fun t _ x g => congrArg₂ (· - ·) (hu t trivial x g) (hv t trivial x g)

lemma pair_sub {u v : Ground E} (hu : u.Class 1 univ) (hv : v.Class 1 univ) (t : ℝ) :
    (u - v).pair t = u.pair t - v.pair t := Prod.ext rfl (hu.dt_sub hv trivial)

namespace Sheets

variable {I : Type} [Fintype I] {c : Hy ℝ} {s : Hy (Set (V 3))} {x y : Hy (Pair I)}

lemma of_le {j} (h : Sheets k c s x) (hj : j ≤ k) : Sheets j c s x :=
  ⟨h.1.of_le hj, h.2.of_le hj⟩

lemma mono {d : Hy ℝ} (h : Sheets k c s x) (hc : c ≲ d) : Sheets k d s x :=
  ⟨h.1.mono (Budget.bound_base.mpr hc), h.2.mono (Budget.bound_base.mpr hc)⟩

lemma subset (h : Sheets k c s x) {s' : Hy (Set (V 3))} (hs : Ev (s' ⊆ s)) :
    Sheets k c s' x :=
  ⟨h.1.subset hs, h.2.subset hs⟩

lemma zero : Sheets k c s (0 : Hy (Pair I)) := ⟨Jets.zero, Jets.zero⟩

lemma add (h : Sheets k c s x) (g : Sheets k c s y) : Sheets k c s (x+y) :=
  ⟨h.1.add g.1, h.2.add g.2⟩

lemma sub (h : Sheets k c s x) (g : Sheets k c s y) : Sheets k c s (x-y) :=
  ⟨h.1.sub g.1, h.2.sub g.2⟩
lemma change (h : Sheets k c s x) (he : Ev (x = y)) :
    Sheets k c s y :=
  ⟨fun _ hx => (h.1 _ hx).congr (he.mono fun he => (congrArg Prod.fst he.symm).eventuallyEq),
   fun _ hx => (h.2 _ hx).congr (he.mono fun he => (congrArg Prod.snd he.symm).eventuallyEq)⟩

lemma j2x [RegAPI] {u : Hy (Field I)} {t : Hy ℝ}
    (h : Sheets (k+3) c s (u.pair t)) (ho : Ev (IsOpen s)) (hu : Ev (u.Class 2 univ)) :
    Jets k c s (u.j2x t) :=
  fun _ hx => Joint.spatial_j2x (filter_all _ => (¡ho).mem_nhds ¡hx)
    (hu.mono fun h => by intro _ _; exact_mod_cast h t trivial _)
    (fun _ hx => ⟨h.1 _ hx, h.2.of_le (Nat.le_succ _) _ hx⟩)

end Sheets

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Global
