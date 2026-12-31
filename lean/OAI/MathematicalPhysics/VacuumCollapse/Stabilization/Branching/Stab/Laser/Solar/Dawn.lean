module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Studio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Canon
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.ClipRad
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar

open scoped Names

open_stabilization_methods

/-!
# Surface bounds in the Laser campaign

Power first-jet convergence on a chamber, except possibly for derivative
concentrations guided by timelike axes through a collection of allowed
sites. Here we treat the immediate consequences and stability of these
bounds (cf Hm). The second half treats canonical extensions and
passage through a chamber-to-torus projection; see `Mirror`.
-/

set_option autoImplicit false

noncomputable section
@[expose] public section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow

section
open SmoothBranching.Ultra.Extensions
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Ha SmoothBranching.Ultra Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg _root_.Set _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

abbrev SkyField := Ground (Ten ℝ)

/-- Periodic regular field. -/
structure Loops (P : ℝ) (u : SkyField) : Prop where
  pos : 0 < P
  cd : ContDiff ℝ 2 u.uncurry
  periodic : Function.Periodic u P

/-- Also spatially periodic. -/
structure Tile (P : ℝ) (u : SkyField) : Prop extends Loops P u where
  per : ∀ t, Micro.TPer (u t)

/-- A first-jet bound on a periodic time slab.
`K` controls the slab of standard test points and
`D` the actual spatial domain. `bad` contains allowed burst sites. -/
def Surface (W : Scale) (P : ℝ) (K D : Set (V 3)) (bad : Set (V 4))
    (u₀ : SkyField) (u : Hy SkyField) : Prop :=
  ∀ p ∈ txProd (Icc 0 P) K,
    Clear W p (sp ⁻¹' D) u₀ u ∨
      (p ∈ bad ∧ Burst W p (sp ⁻¹' D) u₀ u)

/-- On the torus. -/
abbrev Sky (W : Scale) (P : ℝ) := Surface W P Ha.cube univ

variable {W : Scale} {p : V 4} {P : ℝ} {u₀ : SkyField} {u v : Hy SkyField}

section Small

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {b : Budget} {a : E} {x y z : Hy E}

def Thin (b : Budget) (x y : Hy E) : Prop := ‖x - y‖ ≺[b] 1

theorem Thin.small (h : Thin b x y) : ‖x - y‖ ≺[b] 1 := h

theorem Thin.symm (h : Thin b x y) : Thin b y x := by
  unfold Thin at *
  simpa only [norm_sub_rev] using h

theorem Thin.trans (h : Thin b x y) (h' : Thin b y z) : Thin b x z := by
  unfold Thin at *
  ugrow [h, h', show Ev (‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖) from .of_forall
    (norm_sub_le_norm_sub_add_norm_sub _ _ _)]

theorem Thin.of_eq (h : Ev (x = y)) : Thin b x y := by
  unfold Thin
  ugrow [show Ev (‖x - y‖ = 0) from h.mono fun e => by rw [e, sub_self, norm_zero]]

theorem Thin.refl : Thin b x x := .of_eq (.of_forall rfl)

theorem Thin.near (hy : Thin b x y) (h : Near (𝓝 a) y) : Near (𝓝 a) x := by
  apply h.trans_dist
  simpa only [near_zero_iff, dist_eq_norm] using hy.symm.small.strict

theorem near_norm (h : Near (𝓝 a) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C, -, e⟩ := h.bounded
  ugrow [e]

theorem Thin.fst {x y : Hy (E × F)} (h : Thin b x y) : Thin b x.1 y.1 := by
  unfold Thin at *
  ugrow [h, show Ev (‖x.1 - y.1‖ ≤ ‖x - y‖) from .of_forall (norm_fst_le (x - y))]

theorem Thin.snd {x y : Hy (E × F)} (h : Thin b x y) : Thin b x.2 y.2 := by
  unfold Thin at *
  ugrow [h, show Ev (‖x.2 - y.2‖ ≤ ‖x - y‖) from .of_forall (norm_snd_le (x - y))]

theorem Thin.prodMk {v w : Hy F} (h : Thin b x y) (h' : Thin b v w) :
    Thin b (x, v) (y, w) := by
  unfold Thin at *
  ugrow [h, h', show Ev (‖(x, v) - (y, w)‖ ≤ ‖x - y‖ + ‖v - w‖) from .of_forall
    (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))]

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Stability under smooth composition at a finite limit. -/
theorem Thin.comp (h : Thin b x y) (hy : Near (𝓝 a) y)
    {f : E → F} (hf : ContDiffAt ℝ 1 f a) :
    Thin b (f x) (f y) := by
  obtain ⟨K, s, hs, lip⟩ := hf.exists_lipschitzOnWith
  have e : Ev (‖f x - f y‖ ≤ K * ‖x - y‖) := by
    filter_upwards [(h.near hy).mem hs, hy.mem hs] with i hx hy
    exact lip.norm_sub_le hx hy
  unfold Thin at *
  ugrow [h, e]

end Small

theorem burst_radius {a : V 4 → Mat 4 4} {z : ℝ → V 3} (hz : ShockData.Normal a p z)
    {x : Hy (V 4)} (h : Near (𝓝 p) x) :
    Ev (0 < ShockData.r W.K z x) ∧ ShockData.r W.K z x ≲ 1 := by
  constructor
  · unfold ShockData.r
    filter_upwards [W.K_pos] with i hi
    positivity
  · have d := near_norm ((h.map_nhds (spCLM 3).continuous.continuousAt).sub
      ((h.map_nhds (continuous_apply 0).continuousAt).map_nhds hz.smooth.continuousAt))
    change ‖sp x - z (x 0)‖ ≲ 1 at d
    unfold ShockData.r
    ugrow [d, W.huge.one_lt]

section Patch

variable {D E : Hy (Set (V 4))}

theorem Clear.thin (h : Clear W p D u₀ u) {x : Hy (V 4)}
    (hx : Near (𝓝 p) x) (dx : Ev (x ∈ D)) :
    Thin W.sub (j1 u.uncurry x) (j1 u₀.uncurry x) :=
  h x hx dx

/-- Transfer a patch bound along an inclusion conditional on the halo. -/
theorem Clear.transfer (h : Clear W p D u₀ u)
    (e : ∀ x : Hy (V 4), Near (𝓝 p) x → Ev (x ∈ E) → Ev (x ∈ D) ∧
      Thin W.sub (j1 v.uncurry x) (j1 u.uncurry x)) :
    Clear W p E u₀ v := by
  intro x hx ex
  obtain ⟨dx, he⟩ := e x hx ex
  exact he.trans (h.thin hx dx)

theorem Burst.transfer (h : Burst W p D u₀ u)
    (e : ∀ x : Hy (V 4), Near (𝓝 p) x → Ev (x ∈ E) → Ev (x ∈ D) ∧
      Thin W.sub (j1 v.uncurry x) (j1 u.uncurry x)) :
    Burst W p E u₀ v := by
  obtain ⟨z, hz, b⟩ := h
  refine ⟨z, hz, fun x hx ex => ?_⟩
  obtain ⟨dx, he⟩ := e x hx ex
  obtain ⟨q, r⟩ := b x hx dx
  refine ⟨he.fst.trans q, ?_⟩
  have egrad : ‖grad v.uncurry x - grad u.uncurry x‖ ≺[W.sub] 1 := he.snd
  ugrow [r, egrad, (burst_radius (W := W) hz hx).2,
    show Ev (‖grad v.uncurry x - grad u₀.uncurry x‖ ≤
      ‖grad v.uncurry x - grad u.uncurry x‖ + ‖grad u.uncurry x - grad u₀.uncurry x‖)
      from .of_forall (norm_sub_le_norm_sub_add_norm_sub _ _ _)]

end Patch

section Surface

variable {K D : Set (V 3)} {bad : Set (V 4)}

theorem Surface.transfer (h : Surface W P K D bad u₀ u)
    (e : ∀ x : Hy (V 4), Ev (sp x ∈ D) →
      Thin W.sub (j1 v.uncurry x) (j1 u.uncurry x)) :
    Surface W P K D bad u₀ v := by
  intro p hp
  rcases h p hp with c | ⟨bp, b⟩
  · exact .inl (c.transfer fun x _ d => ⟨d, e x d⟩)
  · exact .inr ⟨bp, b.transfer fun x _ d => ⟨d, e x d⟩⟩

end Surface

section Period

variable {E : Type*}

theorem cycle_periodic {w : Ground E} (h : Function.Periodic w P) (n : ℤ) :
    Function.Periodic w.uncurry (tx (n • P) 0) := by
  intro x
  simp only [Ground.uncurry, Pi.add_apply, sp_add, sp_tx, add_zero]
  exact congrFun (h.zsmul n _) _

theorem lattice_periodic {w : Ground E} (h : Function.Periodic w P)
    (hp : ∀ t, Micro.TPer (w t)) (n : ℤ) (m : Micro.Λ 3) :
    Function.Periodic w.uncurry (tx (n • P) (Micro.grid m)) := by
  intro x
  simp only [Ground.uncurry, Pi.add_apply, sp_add, sp_tx]
  rw [hp]
  exact congrFun (h.zsmul n _) _

theorem j_periodic [NormedAddCommGroup E] [NormedSpace ℝ E] {w : V 4 → E} {d : V 4}
    (h : Function.Periodic w d) : Function.Periodic (j1 w) d := by
  intro x
  refine Prod.ext (h x) (funext fun i => ?_)
  change fderiv ℝ w (x + d) _ = _
  rw [← fderiv_comp_add_right, show (fun y => w (y + d)) = w from funext h]
  rfl

private theorem hops (hP : 0 < P) (t : ℝ) : ∃ n : ℤ, t - n • P ∈ Icc 0 P := by
  obtain ⟨n, hn⟩ := (existsUnique_sub_zsmul_mem_Ico hP t 0).exists
  exact ⟨n, by simpa using Ico_subset_Icc_self hn⟩

/-- Pull time back by a multiple of the period and take a standard part. -/
theorem backdate (hP : 0 < P) {K : Set (V 3)} (hK : IsCompact K)
    {x : Hy (V 4)} (hx : Ev (sp x ∈ K)) :
    ∃ p ∈ txProd (Icc 0 P) K, ∃ n : Hy ℤ,
      Near (𝓝 p) (x - tx (n • P) 0) := by
  have hh : Ev (∃ n : ℤ, x 0 - n • P ∈ Icc 0 P) := .of_forall (hops hP _)
  obtain ⟨n, hn⟩ := ev_exists.mp hh
  have hh : Ev (x - tx (n • P) 0 ∈ txProd (Icc 0 P) K) := by
    filter_upwards [hx, hn] with i hx hn
    exact ⟨hn, by simpa [sp_sub]⟩
  obtain ⟨p, hp, e⟩ := (isCompact_txProd isCompact_Icc hK).exists_near hh
  exact ⟨p, hp, n, e⟩

theorem Thin.restore {F : Type*} [NormedAddCommGroup F]
    {y z y' z' : Hy F} {b : Budget} (h : Thin b y z)
    (hy : Ev (y = y')) (hz : Ev (z = z')) :
    Thin b y' z' :=
  (Thin.of_eq hy).symm.trans (h.trans (.of_eq hz))

end Period

theorem uniform_power {E : Type*} [Nonempty E] {S : Hy (Set E)} {f : Hy (E → ℝ)}
    (h : ∀ x : Hy E, Ev (x ∈ S) → f x ≺[W.sub] 1) :
    ∃ δ : Hy ℝ, Ev (0 < δ) ∧ δ ≺[W.sub] 1 ∧ Ev (∀ x ∈ S, f x ≤ δ) := by
  obtain ⟨δ, pos, small, U, hU, e⟩ := W.power_near ⊤ S f fun x _ => h x
  refine ⟨δ, pos, small, ?_⟩
  filter_upwards [e] with i e x dx
  exact le_trans (le_abs_self _) (e x (by simp [mem_top.mp hU]) dx)

section Surface

variable {K D : Set (V 3)} {bad : Set (V 4)}

theorem Surface.away (h : Surface W P K D bad u₀ u)
    (h₀ : Loops P u₀) (hu : Ev (Loops P u)) (hK : IsCompact K)
    {x : Hy (V 4)} (kx : Ev (sp x ∈ K)) (dx : Ev (sp x ∈ D))
    (e : ∀ p ∈ txProd (Icc 0 P) K, ∀ n : Hy ℤ,
      Near (𝓝 p) (x - tx (n • P) 0) → p ∉ bad) :
    Thin W.sub (j1 u.uncurry x) (j1 u₀.uncurry x) := by
  obtain ⟨p, hp, n, hn⟩ := backdate h₀.pos hK kx
  have c := (h p hp).resolve_right fun b => e p hp n hn b.1
  refine (c.thin hn ?_).restore ?_ ?_
  · simpa [sp_sub]
  · exact hu.mono fun h => (j_periodic (cycle_periodic h.periodic n)).sub_eq _
  · exact .of_forall ((j_periodic (cycle_periodic h₀.periodic n)).sub_eq _)

theorem Surface.value (h : Surface W P K D bad u₀ u)
    (h₀ : Loops P u₀) (hu : Ev (Loops P u)) (hK : IsCompact K)
    {x : Hy (V 4)} (kx : Ev (sp x ∈ K)) (dx : Ev (sp x ∈ D)) :
    Thin W.sub (u.uncurry x) (u₀.uncurry x) := by
  obtain ⟨p, hp, n, hn⟩ := backdate h₀.pos hK kx
  have dx' : Ev (x - tx (n • P) 0 ∈ sp ⁻¹' D) := by simpa [sp_sub]
  have t : Thin W.sub (u.uncurry (x - tx (n • P) 0)) (u₀.uncurry (x - tx (n • P) 0)) := by
    rcases h p hp with c | ⟨-, _, -, b⟩
    · exact (c.thin hn dx').fst
    · exact (b _ hn dx').1
  refine t.restore (hu.mono fun h => ?_) (.of_forall ?_)
  · exact (cycle_periodic h.periodic n).sub_eq x
  · exact (cycle_periodic h₀.periodic n).sub_eq x

/-- No seam exception: value convergence holds even at a chamber rim,
by continuity from the interior. -/
theorem Surface.value_closure (h : Surface W P K D bad u₀ u)
    (h₀ : Loops P u₀) (hu : Ev (Loops P u)) (hK : IsCompact K)
    {x : Hy (V 4)} (hx : Ev (sp x ∈ closure (K ∩ D))) :
    Thin W.sub (u.uncurry x) (u₀.uncurry x) := by
  obtain ⟨δ, -, tiny, e⟩ := uniform_power (W := W) (S := sp ⁻¹' (K ∩ D))
    (f := fun x => ‖u.uncurry x - u₀.uncurry x‖)
    (fun _ hmem => h.value h₀ hu hK (hmem.mono fun a => a.1) (hmem.mono fun a => a.2))
  have le : Ev (‖u.uncurry x - u₀.uncurry x‖ ≤ δ) := by
    filter_upwards [hx, hu, e] with i hx hu e
    have cl := isClosed_le (hu.cd.continuous.sub h₀.cd.continuous).norm (continuous_const (y := δ))
    refine closure_minimal (fun _ h => e _ h) cl ?_
    change x ∈ closure (sp ⁻¹' (K ∩ D))
    have set : sp ⁻¹' (K ∩ D) = txProd univ (K ∩ D) := by ext; simp [txProd]
    rw [set, closure_txProd, closure_univ]
    exact ⟨trivial, hx⟩
  unfold Thin
  ugrow [le, tiny]

end Surface

/-! ## Studio persistence -/

structure Cooling (W : Scale) (P : ℝ) (K : Set (V 3)) (u₀ : SkyField) (u : Hy SkyField) : Prop where
  compact : IsCompact K
  reference : Loops P u₀
  value (x : Hy (V 4)) : Ev (sp x ∈ K) →
    Thin W.sub (u.uncurry x) (u₀.uncurry x)

theorem Surface.cooling {K D : Set (V 3)} {bad : Set (V 4)}
    (h : Surface W P K D bad u₀ u)
    (h₀ : Loops P u₀) (hu : Ev (Loops P u)) (hK : IsCompact K)
    (hcl : K ⊆ closure (K ∩ D)) :
    Cooling W P K u₀ u :=
  ⟨hK, h₀, fun _ hx => h.value_closure h₀ hu hK (hx.mono fun a => hcl a)⟩

namespace Cooling
open SmoothBranching.Cone.Extensions

variable {K : Set (V 3)}

theorem nearby (h : Cooling W P K u₀ u) {x : Hy (V 4)} (hx : Ev (sp x ∈ K))
    {n : Hy ℤ} (hp : Near (𝓝 p) (x - tx (n • P) 0)) :
    Near (𝓝 (u₀.uncurry p)) (u.uncurry x) := by
  refine (h.value x hx).near ((hp.map_nhds h.reference.cd.continuous.continuousAt).congr ?_)
  exact .of_forall ((cycle_periodic h.reference.periodic n).sub_eq x)

theorem safe (h : Cooling W P K u₀ u) {C : Set (Ten ℝ)}
    (hc : ∀ p ∈ txProd (Icc 0 P) K, C ∈ 𝓝 (u₀.uncurry p)) :
    Ev (∀ t x, x ∈ K → u t x ∈ C) := by
  refine ev_forall.mpr fun t => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have ex : Ev (sp (tx t x) ∈ K) := by simpa
  obtain ⟨p, hp, n, hn⟩ := backdate h.reference.pos h.compact ex
  simpa [Ground.uncurry] using (h.nearby ex hn).mem (hc p hp)

theorem good (h : Cooling W P K u₀ u)
    (hg : ∀ t x, x ∈ K → Reduced.Good (u₀ t x)) :
    Ev (∀ t x, x ∈ K → Reduced.Good (u t x)) :=
  h.safe fun _ hp => Reduced.isOpen_good.mem_nhds (hg _ _ hp.2)

private theorem sp_shift {R : V 3 → ℝ} (p : V 4) (t : ℝ) :
    grad (fun y : V 4 => R (sp y)) (p - tx t 0) =
      grad (fun y : V 4 => R (sp y)) p := by
  have per : Function.Periodic (fun y => R (sp y)) ((tx t 0) : V 4) := fun y => by
    simp [sp_add]
  exact congrArg Prod.snd ((j_periodic per).sub_eq p)

theorem outflow (h : Cooling W P K u₀ u)
    (hg : ∀ t x, x ∈ K → Reduced.Good (u₀ t x))
    {R : V 3 → ℝ} (hc : Continuous R)
    (hd : ∀ x, 0 < R x → ContDiffAt ℝ 1 R x)
    {a b : ℝ} (ha : 0 < a) (sub : R ⁻¹' Icc a b ⊆ K)
    (ho : ∀ z, R (sp z) ∈ Icc a b →
      (Cone.ofSlice (met u₀ z)).temporal (grad (fun y => R (sp y)) z)) :
    Ev (∀ z, R (sp z) ∈ Icc a b →
      (Cone.ofSlice (met u z)).temporal (grad (fun y => R (sp y)) z)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have hK := h.compact.of_isClosed_subset (isClosed_Icc.preimage hc) sub
  obtain ⟨p, hp, n, hn⟩ := backdate h.reference.pos hK hx
  have metnear : Near (𝓝 (met u₀ p)) (met u x) :=
    (h.nearby (hx.mono fun h => sub h) hn).map_nhds
      (Reduced.decode_cd (n := 0) contDiffAt_id).continuousAt
  have pg : Sliced (met u₀ p) := (Reduced.sliced_decode _).mpr (hg _ _ (sub hp.2))
  refine (metnear.tendsto.cone_ofSlice pg (.of_forall fun _ => Reduced.decode_sym _)
    ).eventually_temporal ?_ (ho p hp.2)
  have dp : ContDiffAt ℝ 1 (fun y => R (sp y)) p :=
    (hd _ (ha.trans_le hp.2.1)).comp p
      (spCLM 3).contDiff.contDiffAt
  exact ((hn.map_nhds (dp.grad (k := 0) (by simp)).continuousAt).congr
    (.of_forall (sp_shift _ _))).tendsto

theorem studioI (h : Cooling W P ki u₀ u) {s : Scene} {d : He.Damp} {k : ℕ∞} {z : ℝ}
    (hs : StudioI s d z u₀ k P) : Ev (StudioI s d z u k P) := by
  have out := h.outflow hs.good continuous_rad
    (fun _ hx => contDiffAt_rad (rad_pos_iff.mp hx))
    (by norm_num) (fun _ h => h.2) hs.out
  filter_upwards [h.good hs.good, out] with _ good out
  exact {hs with good := good, out := out}

theorem studioE {s : Setup} {r : ℝ} {ξ₀ : Ha.Slots ℝ} {ξ : Hy (Ha.Slots ℝ)}
    {k : ℕ∞} (h : Cooling W P (ke r) u₀ u)
    (hs : StudioE s ξ₀ r u₀ k P) (hv : Ev (s.Valid P ξ)) :
    Ev (StudioE s ξ r u k P) := by
  have r₁ : 0.140 ≤ r := (le_trans (by norm_num) hs.radius.1)
  have cd : ∀ x, 0 < radF x → ContDiffAt ℝ 1 radF x := fun _ _ =>
    (contDiff_radF.of_le (by simp)).contDiffAt
  have rim := h.outflow hs.good continuous_radF cd (by norm_num) (fun _ h => ⟨h.1, h.2.trans r₁⟩) hs.rim
  have edge := h.outflow hs.good continuous_radF cd (by norm_num)
    (fun _ h => ⟨le_trans (by norm_num) h.1, h.2⟩) hs.edge
  filter_upwards [h.good hs.good, rim, edge, hv] with _ good rim edge valid
  exact {hs with good := good, rim := rim, edge := edge, valid := valid}

end Cooling

/-! ## Chamber specializations -/

def innerI := {x : V 3 | rad x < 0.133}
def innerE (r : ℝ) := {x : V 3 | radF x ∈ Ioo 0.123 r}

def sunspots (west : Setup) (nodes : Set (V 4)) :=
  {p ∈ nodes | p ∉ west.locus ∧ rad (sp p) < 0.123}

theorem compactI : IsCompact ki := isCompact_rad_le _

theorem compactE (r : ℝ) : IsCompact (ke r) :=
  (isCompact_le_radF (by norm_num : (0:ℝ) < 0.123) (by norm_num)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_radF) (fun _ h => h.1)

theorem openI : IsOpen innerI := isOpen_lt continuous_rad continuous_const

theorem openE (r : ℝ) : IsOpen (innerE r) :=
  isOpen_Ioo.preimage continuous_radF

theorem innerI_sub : innerI ⊆ ki := fun _ h => (show rad _ < _ from h).le

theorem innerE_sub {r : ℝ} : innerE r ⊆ ke r :=
  fun _ h => Ioo_subset_Icc_self h

private theorem radial_closure {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {x : V 3}
    (hne : x ≠ 0) (hx : rad x ∈ Icc a b) {S : Set (V 3)} (hs : rad ⁻¹' Ioo a b ⊆ S) :
    x ∈ closure S := by
  have h : MapsTo (fun t => t • SmoothBranching.dir x) (Ioo a b) S := by
    intro t ht
    apply hs
    change rad (t • _) ∈ Ioo a b
    rwa [rad_smul, rad_dir hne, mul_one, abs_of_pos (ha.trans_lt ht.1)]
  rw [← rad_smul_dir x]
  exact h.closure (continuous_id.smul continuous_const) (by rwa [closure_Ioo hab.ne])

theorem closureI : ki ⊆ closure (ki ∩ innerI) := by
  rw [inter_eq_self_of_subset_right innerI_sub]
  intro x hx
  by_cases e : x = 0
  · exact subset_closure (by norm_num [e, innerI])
  exact radial_closure (a := 0) le_rfl (by norm_num) e ⟨rad_nonneg _, hx⟩ (fun _ h => h.2)

theorem closureE {r : ℝ} (hr : 0.18 < r) : ke r ⊆ closure (ke r ∩ innerE r) := by
  rw [inter_eq_self_of_subset_right innerE_sub]
  intro x hx
  have h : rad x ≤ rflip 0.123 := (le_radF_iff (by norm_num) (by norm_num)).mp hx.1
  rcases h.lt_or_eq with l | l
  · exact subset_closure ⟨(lt_radF_iff (by norm_num) (by norm_num)).mpr l, (radF_lt x).trans hr⟩
  · have pos : 0 < rad x := l.symm ▸ rflip_pos (by norm_num)
    exact radial_closure le_rfl (rflip_pos (by norm_num)) (rad_pos_iff.mp pos) ⟨pos.le, h⟩
      fun _ hy => ⟨(lt_radF_iff (by norm_num) (by norm_num)).mpr hy.2, (radF_lt _).trans hr⟩

variable {west : Setup} {nodes : Set (V 4)} {r : ℝ}

theorem fresh_iff :
    FreshI W P west nodes u₀ u ↔ Surface W P ki innerI (sunspots west nodes) u₀ u := by
  simp only [FreshI, Surface, sunspots, mem_ofPred_eq, and_assoc]
  rfl

theorem FreshI.surface (h : FreshI W P west nodes u₀ u) :
    Surface W P ki innerI (sunspots west nodes) u₀ u :=
  fresh_iff.mp h

theorem FreshI.cooling (h : FreshI W P west nodes u₀ u)
    (h₀ : Loops P u₀) (hu : Ev (Loops P u)) :
    Cooling W P ki u₀ u :=
  h.surface.cooling h₀ hu compactI closureI

theorem ClearE.surface (h : ClearE W P r u₀ u) :
    Surface W P (ke r) (innerE r) ∅ u₀ u :=
  fun _ hp => .inl (h _ hp)

theorem ClearE.cooling (h : ClearE W P r u₀ u)
    (hr : 0.18 < r) (h₀ : Loops P u₀) (hu : Ev (Loops P u)) :
    Cooling W P (ke r) u₀ u :=
  h.surface.cooling h₀ hu (compactE _) (closureE hr)

/-! ## Sky patches

Every standard spacetime point has the estimate from its fundamental slab
representative. Burst axes translate to match. -/

private theorem normal_move {a : V 4 → Mat 4 4} {t : ℝ} {x : V 3} {z : ℝ → V 3}
    (hp : Function.Periodic a (tx t x)) (hz : ShockData.Normal a (p - tx t x) z) :
    ShockData.Normal a p (fun s => z (s - t) + x) where
  center := by simpa [sp_sub, eq_sub_iff_add_eq] using hz.center
  smooth := (hz.smooth.comp (f := fun s => s - t) (p 0)
    (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const
  slope := by
    have ct : Tendsto (fun s => s - t) (𝓝 (p 0)) (𝓝 ((p - tx t x) 0)) :=
      (continuousAt_id.sub continuousAt_const).tendsto
    filter_upwards [ct.eventually hz.slope] with s h
    have : a (tx (s - t) (z (s - t))) = a (tx s (z (s - t) + x)) := by
      rw [← hp.sub_eq (tx s _), ← tx_sub, add_sub_cancel_right]
    rw [this] at h
    exact (h.comp_sub_const s t).add_const x

private theorem clear_move {t : ℝ} {x : V 3} (hp : Function.Periodic u₀.uncurry (tx t x))
    (hu : Ev (Function.Periodic u.uncurry (tx t x)))
    (c : Clear W (p - tx t x) univ u₀ u) :
    Clear W p univ u₀ u := by
  intro y hy _
  refine (c.thin (hy.sub (.const (tx t x))) (.of_forall (mem_univ _))).restore ?_ ?_
  · exact hu.mono fun h => (j_periodic h).sub_eq _
  · exact .of_forall ((j_periodic hp).sub_eq _)

private theorem burst_move {t : ℝ} {x : V 3} (hp : Function.Periodic u₀.uncurry (tx t x))
    (hu : Ev (Function.Periodic u.uncurry (tx t x)))
    (b : Burst W (p - tx t x) univ u₀ u) :
    Burst W p univ u₀ u := by
  obtain ⟨z, hz, h⟩ := b
  refine ⟨_, normal_move (hp.comp Reduced.psym) hz, fun y hy _ => ?_⟩
  obtain ⟨v, g⟩ := h _ (hy.sub (.const (tx t x))) (.of_forall (mem_univ _))
  constructor
  · exact Thin.restore v (hu.mono fun h => h.sub_eq _) (.of_forall (hp.sub_eq _))
  have eqn : Ev (ShockData.r W.K z (y - tx t x) *
      ‖grad u.uncurry (y - tx t x) - grad u₀.uncurry (y - tx t x)‖ =
      ShockData.r W.K (fun s => z (s - t) + x) y *
      ‖grad u.uncurry y - grad u₀.uncurry y‖) := by
    filter_upwards [hu] with i hu
    simp only [ShockData.r, sp_sub, sp_tx]
    congr 1
    · rw [sub_sub, add_comm x]
      rfl
    · change ‖(j1 u.uncurry _).2 - (j1 u₀.uncurry _).2‖ = _
      rw [(j_periodic hu).sub_eq, (j_periodic hp).sub_eq]
      rfl
  ugrow [g, eqn]

open Branching.Micro SmoothBranching.Micro

theorem cube_copy (x : V 3) : ∃ m : Λ 3, x - grid m ∈ Ha.cube := by
  obtain ⟨m, hm⟩ := exists_norm_add_grid_le x
  exact ⟨-m, by simpa [Ha.cube, Metric.mem_closedBall] using hm⟩

structure Dawn (W : Scale) (P : ℝ) (bad : Set (V 4))
    (u₀ : SkyField) (u : Hy SkyField) : Prop where
  base : Tile P u₀
  trial : Ev (Tile P u)
  sky : Sky W P bad u₀ u

namespace Dawn

variable {bad : Set (V 4)}

theorem patch (h : Dawn W P bad u₀ u) (p : V 4) :
    Clear W p univ u₀ u ∨
    ((∃ q ∈ bad, u₀.uncurry q = u₀.uncurry p) ∧ Burst W p univ u₀ u) := by
  obtain ⟨n, hn⟩ := hops h.base.pos (p 0)
  obtain ⟨m, hm⟩ := cube_copy (sp p)
  have hp : p - tx (n • P) (grid m) ∈ txProd (Icc 0 P) Ha.cube :=
    ⟨hn, by simpa [sp_sub]⟩
  have hr := lattice_periodic h.base.periodic h.base.per n m
  have hu : Ev (Function.Periodic u.uncurry (tx (n • P) (grid m))) :=
    h.trial.mono fun h => lattice_periodic h.periodic h.per n m
  rcases h.sky _ hp with c | ⟨badq, b⟩
  · exact .inl (clear_move hr hu c)
  · exact .inr ⟨⟨_, badq, hr.sub_eq _⟩, burst_move hr hu b⟩

theorem central (h : Dawn W P bad u₀ u) (p : V 4) (cp : sp p ∈ Ha.cube)
    (e : ∀ n : ℤ, p - tx (n • P) 0 ∉ bad) :
    Clear W p univ u₀ u := by
  obtain ⟨n, hn⟩ := hops h.base.pos (p 0)
  have hp : p - tx (n • P) 0 ∈ txProd (Icc 0 P) Ha.cube :=
    ⟨hn, by simpa [sp_sub]⟩
  exact clear_move (cycle_periodic h.base.periodic n)
    (h.trial.mono fun h => cycle_periodic h.periodic n)
    ((h.sky _ hp).resolve_right fun b => e n b.1)

theorem cloudless (h : Dawn W P ∅ u₀ u) (p : V 4) :
    Clear W p univ u₀ u :=
  (h.patch p).resolve_right fun ⟨⟨_, e, _⟩, _⟩ => e

theorem halo (h : Dawn W P bad u₀ u) {x : Hy (V 4)} (hx : Near (𝓝 p) x) :
    Thin W.sub (u.uncurry x) (u₀.uncurry x) := by
  rcases h.patch p with c | ⟨-, _, -, b⟩
  · exact (c.thin hx (.of_forall (mem_univ _))).fst
  · exact (b _ hx (.of_forall (mem_univ _))).1

theorem trial_loops (h : Dawn W P bad u₀ u) : Ev (Loops P u) :=
  h.trial.mono fun h => h.toLoops

end Dawn

theorem cube_compact : IsCompact Ha.cube := isCompact_closedBall ..

theorem return_home (hP : 0 < P) (x : Hy (V 4)) :
    ∃ p ∈ txProd (Icc 0 P) Ha.cube, ∃ n : Hy ℤ, ∃ m : Hy (Λ 3),
      Near (𝓝 p) (x - tx (n • P) (grid m)) := by
  obtain ⟨n, hn⟩ := ev_exists.mp
    (show Ev (∃ n : ℤ, x 0 - n • P ∈ Icc 0 P) from .of_forall (hops hP _))
  obtain ⟨m, hm⟩ := ev_exists.mp
    (show Ev (∃ m : Λ 3, sp x - grid m ∈ Ha.cube) from .of_forall (cube_copy _))
  have hh : Ev (x - tx (n • P) (grid m) ∈ txProd (Icc 0 P) Ha.cube) := by
    filter_upwards [hn, hm] with i hn hm
    exact ⟨hn, by simpa [sp_sub]⟩
  obtain ⟨p, hp, e⟩ := (isCompact_txProd isCompact_Icc cube_compact).exists_near hh
  exact ⟨p, hp, n, m, e⟩

namespace Dawn

variable {bad : Set (V 4)}

theorem thin (h : Dawn W P bad u₀ u) (x : Hy (V 4)) :
    Thin W.sub (u.uncurry x) (u₀.uncurry x) := by
  obtain ⟨p, -, n, m, e⟩ := return_home h.base.pos x
  exact (h.halo e).restore
    (h.trial.mono fun h => (lattice_periodic h.periodic h.per n m).sub_eq _)
    (.of_forall ((lattice_periodic h.base.periodic h.base.per n m).sub_eq _))

theorem finite (h : Dawn W P bad u₀ u) (x : Hy (V 4)) : ‖u.uncurry x‖ ≲ 1 := by
  obtain ⟨p, -, n, m, e⟩ := return_home h.base.pos x
  refine near_norm ((h.thin x).near ((e.map_nhds h.base.cd.continuous.continuousAt).congr ?_))
  exact .of_forall ((lattice_periodic h.base.periodic h.base.per n m).sub_eq _)

theorem cooling (h : Dawn W P bad u₀ u) {K : Set (V 3)} (hc : IsCompact K) :
    Cooling W P K u₀ u :=
  ⟨hc, h.base.toLoops, fun x _ => h.thin x⟩

theorem transfer (h : Dawn W P bad u₀ u) (hv : Ev (Tile P v))
    (e : ∀ x : Hy (V 4), Thin W.sub (j1 v.uncurry x) (j1 u.uncurry x)) :
    Dawn W P bad u₀ v :=
  ⟨h.base, hv, h.sky.transfer fun x _ => e x⟩

end Dawn

section Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open ContinuousLinearMap in
private theorem near_deriv {f : Hy (V 4 → E)} {g : V 4 → E} {x : Hy (V 4)}
    (h : Near (𝓝 (grad g p)) (grad f x)) :
    Near (𝓝 (fderiv ℝ g p)) (fderiv ℝ f x) := by
  let r : (Fin 4 → E) →L[ℝ] V 4 →L[ℝ] E :=
    ∑ i, ((smulRightL ℝ (V 4) E) (ContinuousLinearMap.proj i)).comp (ContinuousLinearMap.proj i)
  have re (f : V 4 → E) (x : V 4) : r (grad f x) = fderiv ℝ f x := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [r, sum_apply]
    exact (fderiv_apply_eq_sum_pd f x y).symm
  simpa only [re] using h.map_nhds r.continuous.continuousAt

private theorem zero_of_near {f : Hy (V 4 → E)} {g : V 4 → E} (hg : Continuous g)
    (hf : Ev (Continuous f))
    (h : ∀ x : Hy (V 4), Near (𝓝 p) x → Near (𝓝 (g p)) (f x)) :
    TendsCAt 0 uf @f g p := .zero ((tendsto_prod_near f _).mpr h)
  ((tendsto_fst.eventually hf).mono fun _ hx => hx.continuousAt)
  (.of_forall fun _ => hg.continuousAt)

private theorem one_of_near {f : Hy (V 4 → E)} {g : V 4 → E} (hg : ContDiff ℝ 2 g)
    (hf : Ev (ContDiff ℝ 2 f))
    (h : ∀ x : Hy (V 4), Near (𝓝 p) x → Near (𝓝 (j1 g p)) (j1 f x)) :
    TendsCAt 1 uf @f g p := by
  refine TendsCAt.succ (N := 0) ((tendsto_prod_near f _).mpr fun x hx => ?_)
    ((tendsto_fst.eventually hf).mono fun _ hx =>
      ((hx.differentiable (by decide)) _))
    (.of_forall fun _ => hg.differentiable (by decide) _)
    (zero_of_near (f := fderiv ℝ f)
      (hg.continuous_fderiv (by decide)) (hf.mono fun h => h.continuous_fderiv (by decide)) ?_)
  · exact (h x hx).map_nhds continuous_fst.continuousAt
  · intro x hx
    exact near_deriv ((h x hx).map_nhds continuous_snd.continuousAt)

variable {bad : Set (V 4)}

theorem Dawn.zero (h : Dawn W P bad u₀ u) :
    TendsCOn 0 uf (fun i => (@u i).uncurry) u₀.uncurry univ := by
  intro p _
  exact zero_of_near h.base.cd.continuous (h.trial.mono fun h => h.cd.continuous)
    (fun x hx => (h.thin x).near (hx.map_nhds h.base.cd.continuous.continuousAt))

theorem Dawn.zero_met (h : Dawn W P bad u₀ u) :
    TendsCOn 0 uf (fun i => met (@u i)) (met u₀) univ :=
  fun _ hp => (h.zero _ hp).post (Reduced.decode_cd contDiffAt_id)

theorem Dawn.one (h : Dawn W P bad u₀ u) (c : Clear W p univ u₀ u) :
    TendsCAt 1 uf (fun i => (@u i).uncurry) u₀.uncurry p :=
  one_of_near h.base.cd (h.trial.mono fun h => h.cd) fun _ hx =>
    (c.thin hx (.of_forall (mem_univ _))).near (hx.map_nhds
      (j1_cd (m := 1) h.base.cd.contDiffAt le_rfl).continuousAt)

end Limits

/-! ## Glint: stability of induced principal and affine fields

The same shock concentration bounds pass to smooth images and errors
affine in first derivatives. The proof homogenizes those errors, so it
requires only smoothness at finite arguments; this remains a power gain
even along the axis. The result yields local `ShockData.At` hypotheses,
both for linear wave estimates and for geodesic convergence.
-/

namespace Glint

local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "J" => Fin 4 → Ten ℝ

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Principal field. -/
def shine (A : G → M) (w : SkyField) : V 4 → M :=
  fun x => A (w.uncurry x)

def error (R : E × Jet1 G → F) (w : SkyField) (env : V 4 → E) : V 4 → F :=
  fun x => R (env x, j1 w.uncurry x)

variable {A : G → M} {R : E × Jet1 G → F}
  {env₀ : V 4 → E} {env : Hy (V 4 → E)}

/-- Hypotheses for transferring a patch estimate. -/
structure Smooth (A : G → M) (R : E × Jet1 G → F) (g : G) : Prop where
  jet : ContDiffAt ℝ 2 A g
  regular : ContDiff ℝ 1 R
  affine (e : E) (v : G) (d : J) (r : ℝ) :
    R (e, v, r • d) = r • R (e, v, d) + (1 - r) • R (e, v, 0)

def ap (A : G → M) (j : Jet1 G) :=
  fun i => fderiv ℝ A j.1 (j.2 i)

theorem ap_cd {j : Jet1 G} (h : ContDiffAt ℝ 2 A j.1) :
    ContDiffAt ℝ 1 (ap A) j := by
  refine contDiffAt_pi.mpr fun i => ?_
  exact ((h.fderiv_right (m := 1) le_rfl).fun_comp j contDiffAt_fst).clm_apply
    (contDiffAt_pi.mp contDiffAt_snd i)

theorem ap_eq (w : SkyField) (x : V 4) (r : ℝ)
    (ha : DifferentiableAt ℝ A (w.uncurry x))
    (hw : DifferentiableAt ℝ w.uncurry x) :
    ap A (w.uncurry x, r • grad w.uncurry x) = r • grad (shine A w) x := by
  funext i
  simp only [ap, Pi.smul_apply, map_smul, grad]
  rw [← pd_fun_comp ha hw]
  rfl

private def hom (R : E × Jet1 G → F) (z : ℝ × E × Jet1 G) :=
  R z.2 - (1 - z.1) • R (z.2.1, z.2.2.1, 0)

private theorem hom_cd (hr : ContDiff ℝ 1 R) :
    ContDiff ℝ 1 (hom R) :=
  (hr.comp contDiff_snd).sub ((contDiff_const.sub contDiff_fst).smul
    (hr.comp (contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk contDiff_const))))

private theorem hom_eq {g} (h : Smooth A R g) (w : SkyField) (x : V 4) (r : ℝ) (f : V 4 → E) :
    hom R (r, f x, w.uncurry x, r • grad w.uncurry x) =
      r • error R w f x := by
  simp only [hom, h.affine, add_sub_cancel_right]
  rfl

private theorem thin_smul {x y : Hy F} {b : Budget} {r : Hy ℝ} :
    Thin b (r • x) (r • y) ↔ r * ‖x - y‖ ≺[b] 1 := by
  unfold Thin
  simp only [← smul_sub, norm_smul, Real.norm_eq_abs]
  constructor <;> intro h <;> ugrow [h]

private theorem beam {bad} (h : Dawn W P bad u₀ u) (hs : Smooth A R (u₀.uncurry p))
    {x : Hy (V 4)} (hx : Near (𝓝 p) x)
    (hc : ContinuousAt env₀ p) (he : Thin W.sub (env x) (env₀ x))
    {r : Hy ℝ} {a : ℝ} (hr : Near (𝓝 a) r)
    (hd : r * ‖grad u.uncurry x - grad u₀.uncurry x‖ ≺[W.sub] 1) :
    ‖shine A u x - shine A u₀ x‖ ≺[W.sub] 1 ∧
    r * ‖grad (shine A u) x - grad (shine A u₀) x‖ ≺[W.sub] 1 ∧
    r * ‖error R u env x - error R u₀ env₀ x‖ ≺[W.sub] 1 := by
  have thin := h.thin x
  have nu := hx.map_nhds h.base.cd.continuous.continuousAt
  have nd := hr.smul (hx.map_nhds (h.base.cd.contDiffAt.grad (k := 1) le_rfl).continuousAt)
  have tiny := thin.prodMk (thin_smul.mpr hd)
  refine ⟨thin.comp nu (hs.jet.of_le (by decide)), thin_smul.mp ?_, thin_smul.mp ?_⟩
  · have ej := hs.jet.eventually (by decide)
    refine (tiny.comp (nu.prodMk nd) (ap_cd hs.jet)).restore ?_ ?_
    · filter_upwards [(thin.near nu).ev ej, h.trial] with i ha hu
      exact ap_eq _ _ _ (ha.differentiableAt (by decide)) (hu.cd.differentiable (by decide) _)
    · exact (nu.ev ej).mono fun ha => ap_eq _ _ _ (ha.differentiableAt (by decide))
        (h.base.cd.differentiable (by decide) _)
  · exact ((Thin.refl.prodMk (he.prodMk tiny)).comp
      (hr.prodMk ((hx.map_nhds hc).prodMk (nu.prodMk nd)))
      (hom_cd hs.regular).contDiffAt).restore (.of_forall (hom_eq hs _ _ _ _))
      (.of_forall (hom_eq hs _ _ _ _))

private theorem power_plain (t : Hy (V 4 → ℝ))
    (h : ∀ x : Hy (V 4), Near (𝓝 p) x → t x ≺[W.sub] 1) :
    ∃ U ∈ 𝓝 p, ∀ x : Hy (V 4), Ev (x ∈ U) → t x ≺ 1 := by
  obtain ⟨δ, -, tiny, U, hU, e⟩ := W.power_near (𝓝 p) univ t (fun x hx _ => h x hx)
  exact ⟨U, hU, fun x hx => by
    have le : Ev (|t x| ≤ δ) := by
      filter_upwards [e, hx] with i e hx using e x hx (mem_univ _)
    ugrow [tiny, le]⟩

omit [NormedSpace ℝ F] in
theorem reg_of_power {D : Hy (Set (V 4))} {a₀ : V 4 → M} {a : Hy (V 4 → M)}
    {err : Hy (V 4 → F)}
    (h : ∀ x : Hy (V 4), Near (𝓝 p) x →
      ‖a x - a₀ x‖ ≺[W.sub] 1 ∧ ‖grad a x - grad a₀ x‖ ≺[W.sub] 1 ∧
      ‖err x‖ ≺[W.sub] 1) :
    ShockData.Reg D a₀ a err p := by
  obtain ⟨U, U₀, u⟩ := power_plain (fun x => ‖a x - a₀ x‖) (fun x hx => (h x hx).1)
  obtain ⟨V, V₀, v⟩ := power_plain (fun x => ‖grad a x - grad a₀ x‖) (fun x hx => (h x hx).2.1)
  obtain ⟨S, S₀, s⟩ := power_plain (fun x => ‖err x‖) (fun x hx => (h x hx).2.2)
  exact ⟨_, inter_mem U₀ (inter_mem V₀ S₀), fun x hx _ =>
    ⟨u x (hx.mono fun h => h.1), v x (hx.mono fun h => h.2.1),
     s x (hx.mono fun h => h.2.2)⟩⟩

private theorem normal_congr {a a' : V 4 → M} (he : a =ᶠ[𝓝 p] a')
    {z : ℝ → V 3} (hz : ShockData.Normal a p z) :
    ShockData.Normal a' p z := by
  have tend : Tendsto (fun t => tx t (z t)) (𝓝 (p 0)) (𝓝 p) := by
    simpa [id, hz.center] using
      (continuousAt_id.tx hz.smooth.continuousAt).tendsto
  refine ⟨hz.center, hz.smooth, ?_⟩
  filter_upwards [hz.slope, tend.eventually he] with t ht he'
  rwa [← he']

private theorem radius_near {a : V 4 → M} {z : ℝ → V 3} (hz : ShockData.Normal a p z)
    {x : Hy (V 4)} (hx : Near (𝓝 p) x) :
    Near (𝓝 0) (ShockData.r W.K z x) := by
  have d := ((hx.map_nhds (spCLM 3).continuous.continuousAt).sub
      ((hx.map_nhds (continuous_apply 0).continuousAt).map_nhds hz.smooth.continuousAt)).norm
  change Near (𝓝 ‖sp p - z (p 0)‖) ‖sp x - z (x 0)‖ at d
  have k : Near (𝓝 0) W.K⁻¹ := near_zero_iff.mpr (by ugrow [W.huge.one_strict])
  rw [hz.center, sub_self, norm_zero] at d
  exact zero_add (0 : ℝ) ▸ k.add d

theorem glint {bad} (h : Dawn W P bad u₀ u) (hs : Smooth A R (u₀.uncurry p))
    (ha : ∀ q ∈ bad, Reduced.psym =ᶠ[𝓝 (u₀.uncurry q)] A)
    (hc : ContinuousAt env₀ p)
    (he : ∀ x : Hy (V 4), Near (𝓝 p) x → Thin W.sub (env x) (env₀ x))
    (D : Hy (Set (V 4))) :
    ShockData.At W D (shine A u₀) (shine A u) (error R u env - error R u₀ env₀) p := by
  rcases h.patch p with c | ⟨⟨q, hq, hqp⟩, z, hz, b⟩
  · left
    apply reg_of_power (W := W)
    intro x hx
    have d := (c.thin hx (.of_forall (mem_univ _))).snd.small
    have v := beam h hs hx hc (he x hx) (.const 1) (by simp only [one_mul]; exact d)
    simpa only [one_mul, Pi.sub_apply] using v
  · right
    refine ⟨z, normal_congr ?_ hz, fun x hx _ => ?_⟩
    · exact h.base.cd.continuous.continuousAt.tendsto.eventually (hqp ▸ ha q hq)
    · exact beam h hs hx hc (he x hx) (radius_near hz hx)
        (b x hx (.of_forall (mem_univ _))).2

end Glint

/-! ## Inputs for local geodesic limits -/

def patchGood (w : SkyField) := {p | Reduced.Good (w.uncurry p)}

theorem Loops.regular (h : Loops P u₀) (hp : p ∈ patchGood u₀) :
    Bichar.Regular (met u₀) p where
  cd := Reduced.decode_cd h.cd.contDiffAt
  sliced_near :=
    (h.cd.continuous.continuousAt.tendsto.eventually
      (Reduced.isOpen_good.eventually_mem hp)).mono fun _ h =>
        (Reduced.sliced_decode _).mpr h

namespace Dawn

variable {bad : Set (V 4)}

theorem baseLimit (h : Dawn W P bad u₀ u) :
    Bichar.BaseLimit uf (fun i => met (@u i)) (met u₀) (patchGood u₀) where
  op := Reduced.isOpen_good.preimage h.base.cd.continuous
  regular _ hp := h.base.regular hp
  eventually_regular p hp := by
    apply (eventually_prod_near (Bichar.Regular (met u))).mpr
    intro x hx
    have e := (h.thin x).near (hx.map_nhds h.base.cd.continuous.continuousAt)
    filter_upwards [h.trial, e.mem (Reduced.isOpen_good.mem_nhds hp)] with i hu g
    exact hu.regular g
  metric _ _ := h.zero_met _ (mem_univ _)

theorem psym_at (h : Dawn W P bad u₀ u) (hp : p ∈ patchGood u₀) (D) :
    ShockData.At W D (fun x => Reduced.psym (u₀.uncurry x))
      (fun x => Reduced.psym (u.uncurry x)) (fun _ => (0 : ℝ)) p := by
  have hs : Glint.Smooth Reduced.psym (fun _ : ℝ × _ => (0 : ℝ)) (u₀.uncurry p) :=
    ⟨Reduced.psym_cd contDiffAt_id hp, contDiff_const, by simp⟩
  have hh := Glint.glint h hs (fun _ _ => .rfl)
    (env₀ := 0) (env := 0) continuousAt_const (fun _ _ => .refl) D
  change ShockData.At _ _ _ _ (0 - (0 : V 4 → ℝ)) _ at hh
  simp only [sub_self] at hh
  exact hh

end Dawn

/-! ## Enlarging surfaces -/

theorem Surface.sky {K D : Set (V 3)} {bad : Set (V 4)}
    (h : Surface W P K D bad u₀ u) (ho : IsOpen D) (hs : D ⊆ K)
    (outside : ∀ p ∈ txProd (Icc 0 P) Ha.cube,
      sp p ∉ D → Clear W p univ u₀ u) :
    Sky W P bad u₀ u := by
  intro p hp
  by_cases d : sp p ∈ D
  · have e {x : Hy (V 4)} (hx : Near (𝓝 p) x) : Ev (sp x ∈ D) :=
      (hx.map_nhds (spCLM 3).continuous.continuousAt).mem (ho.mem_nhds d)
    rcases h p ⟨hp.1, hs d⟩ with c | ⟨bad, b⟩
    · exact .inl (c.transfer fun _ hx _ => ⟨e hx, .refl⟩)
    · exact .inr ⟨bad, b.transfer fun _ hx _ => ⟨e hx, .refl⟩⟩
  · exact .inl (outside p hp d)

theorem FreshI.transfer (h : FreshI W P west nodes u₀ u)
    (e : ∀ x : Hy (V 4), Ev (x ∈ westZone) →
      Thin W.sub (j1 v.uncurry x) (j1 u.uncurry x)) :
    FreshI W P west nodes u₀ v :=
  fresh_iff.mpr (h.surface.transfer e)

theorem chamber_germ {w w' : SkyField} (he : ∀ t x, x ∈ ki → w' t x = w t x)
    (hp : p ∈ westZone) :
    w'.uncurry =ᶠ[𝓝 p] w.uncurry :=
  ((spCLM 3).continuous.continuousAt.tendsto.eventually
    (openI.eventually_mem hp)).mono fun _ h => he _ _ (innerI_sub h)

theorem FreshI.change (h : FreshI W P west nodes u₀ u)
    (he : Ev (∀ t x, x ∈ ki → v t x = u t x)) :
    FreshI W P west nodes u₀ v := by
  refine h.transfer fun x hx => .of_eq ?_
  filter_upwards [he, hx] with i he hx using j1_congr (chamber_germ he hx)

end

/-!
# Through-the-mirror bounds

In the laser campaign we use canonical extensions from chambers to the
torus. We show that surface bounds (first jet) pass through these
extensions. We use logarithmic endpoint estimates for the canonical
projection, and a fixed mask justified by narrow stencil locality to
screen off all possible interior concentrations.
-/

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Ha SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground _root_.Set _root_.Filter Branching.Micro SmoothBranching.Micro
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Mirror

section Jet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Ground E}

theorem jet_le (f : V 4 → E) (x : V 4) :
    ‖WJ.j1 f x‖ ≤ jnorm 1 f x := by
  rw [Prod.norm_def]
  refine max_le (norm_le_jnorm 1 f x) ((pi_norm_le_iff_of_nonneg
    (jnorm_nonneg 1 f x)).mpr fun i => ?_)
  exact (norm_pd_le i f x).trans (fderiv_le_jnorm le_rfl)

theorem le_jet (f : V 4 → E) (x : V 4) :
    jnorm 1 f x ≤ 4 * ‖WJ.j1 f x‖ := by
  rw [jnorm_succ', jnorm_zero]
  refine max_le ((norm_fst_le (WJ.j1 f x)).trans
    (le_mul_of_one_le_left (norm_nonneg _) (by norm_num)))
    ((norm_fderiv_le_sum_pd ..).trans ?_)
  change ∑ i, ‖(WJ.j1 f x).2 i‖ ≤ _
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (norm_le_pi_norm (WJ.j1 f x).2 i).trans (norm_snd_le _)

private theorem jet_split (hc : u.Class 1 univ) (t x) {A : ℝ} (ha : 0 ≤ A) :
    ‖u.j1 t x‖ ≤ A ↔
      ‖u t x‖ ≤ A ∧ ‖u.dt t x‖ ≤ A ∧ ∀ i, ‖pd i (u t) x‖ ≤ A := by
  simp only [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg ha,
    hc.grad (mem_univ t)]
  rw [Fin.forall_fin_succ]
  simp only [derivSlice_succ]
  rfl

end Jet

def Canon {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (st : Stencil 3) (O : Set (V 3)) (u : Ground E) : Prop :=
  ∀ t, st.extendPhys O (u t) = u t

section Estimate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {u v : Ground E} {A B : ℝ} {st : Stencil 3} {O : Set (V 3)}

theorem Canon.sub (hu : Canon st O u) (hv : Canon st O v) :
    Canon st O (u - v) := fun t => by rw [Pi.sub_apply, map_sub, hu, hv]

variable [RegAPI]

private theorem qualified (hu : Iso 7 univ u B) (hp : u.Per univ) (t) :
    (torGauge (sob 5)).mem (u t) ∧ (torGauge (sob 5)).mem (u.dt t) := by
  obtain ⟨C, -, h⟩ := Rg_ws (E := E) 5
  have a : WS 5 1 univ u (C * B) := by
    simpa only [Nat.cast_ofNat] using h (Iso_rg (j := 1) hu le_rfl) hp
  have c : u.Class 6 univ := Iso_class hu isOpen_univ
  have b := ((WS_dt_iff (c.of_le (by decide)) Span.univ).mp a).2
  exact ⟨⟨_, WS_apply a (mem_univ _)⟩, ⟨_, WS_apply b (mem_univ _)⟩⟩

private theorem Canon.dt (ho : st.Inward O) (he : Canon st O u)
    (hu : Iso 7 univ u B) (hp : u.Per univ) :
    Canon st O u.dt := by
  have c : u.Class 6 univ := Iso_class hu isOpen_univ
  exact fun _ => dt_extendPhys ho Span.univ (c.of_le (by decide))
    (fun t _ => (qualified hu hp t).1) (fun t _ => he t)
    (mem_univ _) (qualified hu hp _).2 (fun _ _ => rfl)

omit [RegAPI] in
private theorem cascade {k : ℕ} (hu : Iso (k+1) univ u B) (t x) :
    jnorm k (u t) x ≤ B :=
  cube_jnorm (RgOn_apply (Iso_rg (j := 0) hu le_rfl) (mem_univ _)) isOpen_univ (mem_univ _)

/-- First-order logarithmic estimate in spacetime. -/
private theorem reflect [ParaExtraAPI] (ho : st.Inward O) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : Ground E} {A B}, 0 ≤ A → Canon st O u →
      Iso 7 univ u B → u.Per univ →
      (∀ t x, x ∈ O → ‖u.j1 t x‖ ≤ A) →
      ∀ t x (n : ℕ),
        ‖u.j1 t x‖ ≤ C * ((n + 1) * (3 * A) + (dyad n)⁻¹ * B) := by
  obtain ⟨C, cp, z⟩ := st.tame_zero (E := E)
  obtain ⟨D, dp, o⟩ := st.tame_one (E := E)
  rw [show (↑(3 : ℕ) : ℝ) + 2 = 5 by norm_num] at z o
  refine ⟨max C D, cp.trans_le (le_max_left ..), ?_⟩
  intro u A B ha can hu hp he t x n
  have high : u.Class 6 univ := Iso_class hu isOpen_univ
  have two : u.Class 2 univ := high.of_le (by decide)
  have one : u.Class 1 univ := two.of_le (by decide)
  have hd : Iso 6 univ u.dt B := Iso_derivSlice hu one .univ 0
  obtain ⟨qu, qd⟩ := qualified hu hp t
  have h y hy := (jet_split one t y ha).mp (he t y hy)
  have a3 := le_mul_of_one_le_left ha (by norm_num : (1 : ℝ) ≤ 3)
  have ha3 := ha.trans a3
  have g (y) (hy : y ∈ O) : ‖fderiv ℝ (u t) y‖ ≤ 3 * A := by
    apply (norm_fderiv_le_sum_pd ..).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (h y hy).2.2 i
  have dx := o ho qu (can t) (two.space (mem_univ _)).contDiffOn ha3 hu.1
    (fun y hy => (h y hy).1.trans a3) g
    (fun _ _ => (iteratedFDeriv_le_jnorm (by decide : 2 ≤ 6)).trans (cascade hu ..)) x
  have dt := z ho qd (can.dt ho hu hp t) (two.dt.space (mem_univ _)).contDiffOn ha3 hu.1
    (fun y hy => (h y hy).2.1.trans a3)
    (fun _ _ => (fderiv_le_jnorm (by decide : 1 ≤ 5)).trans (cascade hd ..)) x n
  have big : 3 * A ≤ (n + 1) * (3 * A) + (dyad n)⁻¹ * B :=
    (le_mul_of_one_le_left ha3 (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans
      (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (dyad_pos _).le) hu.1))

  have mp : 0 ≤ max C D := dp.le.trans (le_max_right ..)
  have nn := ha3.trans big
  exact (jet_split one t x (mul_nonneg mp nn)).mpr
    ⟨dx.1.trans (mul_le_mul (le_max_right ..) big ha3 mp),
     dt.trans (mul_le_mul_of_nonneg_right (le_max_left ..) nn),
     fun i => ((norm_pd_le i _ _).trans (dx.2 n)).trans
       (mul_le_mul_of_nonneg_right (le_max_right ..) nn)⟩
end Estimate

variable {W : Scale}

private theorem beat {r : Hy ℝ} (h : r ≲[W.poly] 1) :
    ∃ n : Hy ℕ, Nat.cast n ≲[W.sub] 1 ∧ (dyad n)⁻¹ * r ≺[W.sub] 1 := by
  obtain ⟨k, hk⟩ := W.poly_iff.mp h
  let c : ℝ := ↑(k + 1) / Real.log 2
  let n : Hy ℕ := ⌈c * Real.log W.K⌉₊
  have pl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have co : 0 ≤ c := by unfold c; positivity
  have sn : Ev ((↑n : ℝ) ≤ c * Real.log W.K + 1) :=
    W.log_pos.mono fun h => (Nat.ceil_lt_add_one (mul_nonneg co h.le)).le
  have dn : Ev (W.K ^ k * W.K ≤ dyad n) := by
    filter_upwards [W.K_pos] with i hi
    rw [← pow_succ, dyad, ← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    rw [← div_le_iff₀ pl, mul_div_right_comm]
    exact Nat.le_ceil _
  have pp : Ev (0 < W.K ^ k) := W.K_pos.mono fun h => pow_pos h _
  have nn : Ev ((0 : ℝ) ≤ n) := .of_forall (Nat.cast_nonneg _)
  exact ⟨n, by ugrow [nn, sn, W.huge.log_subpow], by ugrow [hk, dn, W.K_pos, pp, W.K_sub]⟩

section Mask

def mask {E : Type} [MulAction ℝ E] (χ : V 3 → ℝ) (u : Ground E) : Ground E :=
  fun t x => χ x • u t x

structure Mask (st : Stencil 3) (O : Set (V 3)) (χ : V 3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  per : TPer χ
  edge : ∃ U, st.Samples U Oᶜ ∧ ∀ x ∈ U, χ x = 1

theorem Mask.one {st : Stencil 3} {O : Set (V 3)} : Mask st O (fun _ => 1) :=
  ⟨contDiff_const, fun _ _ => rfl, univ, ⟨.univ, fun _ _ _ _ _ _ => trivial⟩, fun _ _ => rfl⟩

variable {χ : V 3 → ℝ} {st : Stencil 3} {O : Set (V 3)} {P : ℝ}

/-- Derivative bounds of a fixed periodic field. -/
theorem lattice_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {u : Ground E} (hc : ContDiff ℝ k u.uncurry)
    (hP : 0 < P) (hp : Function.Periodic u P) (hu : u.Per univ) :
    ∃ C, 0 < C ∧ ∀ x, jnorm k u.uncurry x ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_txProd (isCompact_Icc (a := 0) (b := P)) cube_compact
    ).bddAbove_image hc.continuous_jnorm.continuousOn
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..), fun x => ?_⟩
  obtain ⟨m, hm⟩ := cube_copy (sp x)
  obtain ⟨n, hn⟩ := (existsUnique_sub_zsmul_mem_Ico hP (x 0) 0).exists
  let a := tx (n • P) (grid m)
  have hx : x - a ∈ txProd (Icc 0 P) Ha.cube :=
    ⟨by simpa [a] using Ico_subset_Icc_self hn, by simpa [a, sp_sub]⟩
  have e : (fun y => u.uncurry (y + a)) = u.uncurry :=
    funext (lattice_periodic hp (fun t => hu t (mem_univ _)) n m)
  rw [← sub_add_cancel x a, ← jnorm_comp_add_right, e]
  exact (hC (mem_image_of_mem _ hx)).trans (le_max_right ..)

theorem lattice_iso {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {u : Ground E} (hc : ContDiff ℝ k u.uncurry)
    (hP : 0 < P) (hp : Function.Periodic u P) (hu : u.Per univ) :
    (Iso k univ).mem u := by
  obtain ⟨C, cp, h⟩ := lattice_bound hc hP hp hu
  exact ⟨C, (Iso_jnorm_iff .univ (fun _ _ _ => hc.contDiffAt)).mpr
    ⟨cp.le, fun _ _ => h _⟩⟩

namespace Mask

private theorem cd (h : Mask st O χ) (k : ℕ) : ContDiff ℝ k (χ ∘ sp) :=
  (h.smooth.of_le (WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞))))).comp (spCLM 3).contDiff

private theorem bd (h : Mask st O χ) (k : ℕ) :
    ∃ C, 0 < C ∧ ∀ x, jnorm k (χ ∘ sp) x ≤ C :=
  lattice_bound (u := fun _ => χ) (h.cd k) zero_lt_one (fun _ => rfl) (fun _ _ => h.per)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem iso [CompleteSpace E] (h : Mask st O χ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : Ground E} {B}, Iso (k + 1) univ u B →
      Iso k univ (mask χ u) (C * B) := by
  obtain ⟨D, dp, b⟩ := h.bd k
  refine ⟨2^k * D, by positivity, fun {u B} hb => ?_⟩
  have c (x : V 4) := (Iso_class hb isOpen_univ).at (z := x) (mem_univ _)
  have d : (mask χ u).Class k univ :=
    fun t _ x => (h.cd k).contDiffAt.smul (c _)
  refine (Iso_jnorm_iff .univ d).mpr
    ⟨mul_nonneg (by positivity) hb.1, fun x hx => ?_⟩
  exact (jnorm_smul (h.cd k).contDiffAt (c x)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (b _) (by positivity))
      (Iso_jnorm hb isOpen_univ hx) (jnorm_nonneg ..) (by positivity))

private theorem jet (h : Mask st O χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : Ground E}, u.Class 1 univ → ∀ x,
      ‖WJ.j1 (mask χ u).uncurry x‖ ≤ C * ‖WJ.j1 u.uncurry x‖ := by
  obtain ⟨D, dp, b⟩ := h.bd 1
  refine ⟨2^1 * D * 4, by positivity, fun {u} hc x => ?_⟩
  rw [mul_assoc _ 4]
  refine (jet_le ..).trans ((jnorm_smul (h.cd 1).contDiffAt
    (hc.at (z := x) (mem_univ _))).trans ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (b _) (by positivity))
    (le_jet ..) (jnorm_nonneg ..) (by positivity)

private theorem tile (h : Mask st O χ) {u : Ground E} (hp : u.Per univ) :
    (mask χ u).Per univ :=
  fun t ht x m => congrArg₂ (· • ·) (h.per x m) (hp t ht x m)

variable [FiniteDimensional ℝ E] [ParaPhysAPI] [RegAPI]

private theorem canon (h : Mask st O χ) {u : Ground E}
    (hu : (Iso 8 univ).mem u) (hp : u.Per univ)
    (hc : Canon st O u) : Canon st O (mask χ u) := by
  obtain ⟨U, s, edge⟩ := h.edge
  obtain ⟨B, hb⟩ := hu
  obtain ⟨_, -, iso⟩ := h.iso (E := E) 7
  intro t
  let w := mask χ u
  have hz : EqOn (w t - u t) 0 U := by
    intro x hx
    change χ x • u t x - _ = 0
    rw [edge x hx, one_smul, sub_self]
  have qu := (qualified (Iso_of_le hb (by decide)) hp t).1
  have qm := (qualified (iso hb) (h.tile hp) t).1
  have qe : (torGauge (sob 5)).mem (w t - u t) := by
    obtain ⟨_, m⟩ := qm
    obtain ⟨_, a⟩ := qu
    exact ⟨_, (torGauge_valid _).sub m a⟩
  simpa [hc t] using s.extendPhys_eq (by norm_num) qe hz

end Mask

end Mask

section Glass

variable {χ : V 3 → ℝ} {st : Stencil 3} {O : Set (V 3)} {P : ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Dark (W : Scale) (D : Set (V 3)) (u : Hy (Ground E)) : Prop :=
  ∀ x : Hy (V 4), Ev (sp x ∈ D) → ‖WJ.j1 u.uncurry x‖ ≺[W.sub] 1

variable {u : Hy (Ground E)}

private theorem Dark.uniform (hd : Dark W O u) :
    ∃ A : Hy ℝ, Ev (0 < A) ∧ A ≺[W.sub] 1 ∧
      Ev (∀ t x, x ∈ O → ‖u.j1 t x‖ ≤ A) := by
  obtain ⟨A, ha, b, c⟩ := uniform_power (S := sp ⁻¹' O)
    (f := fun x => ‖WJ.j1 u.uncurry x‖) hd
  refine ⟨A, ha, b, ?_⟩
  filter_upwards [c] with i c t x hx
  rw [← uncurry_tx u.j1, uncurry_j1]
  exact c _ (by simpa)

private theorem mask_germ (u : Ground E) {x : V 4} {a : ℝ}
    (e : χ =ᶠ[𝓝 (sp x)] fun _ => a) :
    (mask χ u).uncurry =ᶠ[𝓝 x] fun y => a • u.uncurry y :=
  ((spCLM 3).continuous.continuousAt.tendsto.eventually e).mono fun _ e =>
    congrArg (· • u.uncurry _) e

private theorem Mask.shade {D : Set (V 3)} (h : Mask st O χ)
    (hc : Ev (u.Class 1 univ))
    (hd : Dark W (D ∩ tsupport χ) u) :
    Dark W D (mask χ u) := by
  intro x hx
  by_cases s : Ev (sp x ∈ tsupport χ)
  · obtain ⟨C, -, b⟩ := h.jet (E := E)
    have e : Ev (‖WJ.j1 (mask χ u).uncurry x‖ ≤ C * ‖WJ.j1 u.uncurry x‖) :=
      hc.mono fun hc => b hc x
    ugrow [hd x (hx.and s), e]
  have e : Ev (‖WJ.j1 (mask χ u).uncurry x‖ = 0) := by
    filter_upwards [ev_not.mpr s] with i s
    rw [WJ.j1_congr (mask_germ u (a := 0)
      (notMem_tsupport_iff_eventuallyEq.mp s)), norm_eq_zero]
    simp only [zero_smul]
    exact Prod.ext rfl (funext fun _ => by simp [WJ.j1, grad, pd])
  ugrow [e]

private theorem Dark.copies {D : Set (V 3)} (hd : Dark W D u) (hp : Ev (u.Per univ))
    (hs : O ⊆ Ha.copies D) : Dark W O u := by
  intro x hx
  obtain ⟨m, hm⟩ := ev_exists.mp (hx.mono fun hx => hs hx)
  have dx : Ev (sp (x + tx 0 (grid m)) ∈ D) := by simpa [sp_add]
  have e : Ev (‖WJ.j1 u.uncurry (x + tx 0 (grid m))‖ = ‖WJ.j1 u.uncurry x‖) := by
    filter_upwards [hp] with i hp
    refine congrArg _ (j_periodic (fun y => ?_) x)

    simpa [Ground.uncurry, sp_add] using hp _ (mem_univ (y 0)) (sp y) m
  ugrow [e, hd _ dx]

variable [FiniteDimensional ℝ E] [RegAPI] [ParaExtraAPI]

/-- The power gain absorbs the logarithmic loss. -/
theorem Dark.reflect (hd : Dark W O u)
    (ho : st.Inward O) (hp : Ev (u.Per univ)) (can : Ev (Canon st O u))
    (hb : u ≲g[W.poly, Iso 7 univ] 1) :
    Dark W univ u := by
  obtain ⟨A, ha, tiny, low⟩ := hd.uniform
  obtain ⟨B, hi, poly⟩ := hb
  obtain ⟨n, hn, bn⟩ := beat poly
  obtain ⟨C, -, bound⟩ := Mirror.reflect (E := E) ho
  intro x _
  have e : Ev (‖WJ.j1 u.uncurry x‖ ≤ C * ((n + 1) * (3 * A) + (dyad n)⁻¹ * B)) := by
    filter_upwards [ha, can, hi, hp, low] with i ha can hi hp low
    rw [← uncurry_j1]
    exact bound ha.le can hi hp low ..
  ugrow [e, hn, bn, tiny]

variable [ParaPhysAPI]

theorem Mask.reflect {D : Set (V 3)} (h : Mask st O χ)
    (ho : st.Inward O) (hs : O ⊆ copies D)
    (hp : Ev (u.Per univ)) (can : Ev (Canon st O u))
    (hb : u ≲g[W.poly, Iso 8 univ] 1)
    (hd : Dark W (D ∩ tsupport χ) u) :
    Dark W univ (mask χ u) := by
  obtain ⟨B, hi, poly⟩ := hb
  have c : Ev (u.Class 1 univ) :=
    hi.mono fun hi => Iso_class (Iso_of_le hi (by decide)) isOpen_univ
  have per : Ev ((mask χ u).Per univ) := hp.mono fun hp => h.tile hp
  refine ((h.shade c hd).copies per hs).reflect ho per ?_ ?_
  · filter_upwards [hi, hp, can] with i hi hp can using h.canon ⟨_, hi⟩ hp can
  · obtain ⟨C, -, iso⟩ := h.iso (E := E) 7
    exact ⟨C * B, hi.mono fun hi => iso hi, by ugrow [poly]⟩

end Glass

end Mirror

/-! ## A global lattice bound -/

variable {W : Scale} {P : ℝ} {u₀ : SkyField} {u v : Hy SkyField}

/-- Crude high regularity for a periodic family. -/
structure Gyre (W : Scale) (P : ℝ) (k : ℕ) (u : Hy SkyField) : Prop where
  pos : 0 < P
  ample : 8 ≤ k
  periodic : Ev (Function.Periodic u P)
  per : Ev (u.Per univ)
  poly : u ≲g[W.poly, Iso k univ] 1

section Regularity

variable {E : Type} [NormedAddCommGroup E] {k j : ℕ}

theorem iso_reduce {u : Hy (Ground E)} {R : Hy ℝ → Hy ℝ → Prop}
    (h : GBound R (Iso k univ) u 1) (le : j ≤ k) :
    GBound R (Iso j univ) u 1 := by
  obtain ⟨_, a, b⟩ := h
  exact ⟨_, a.mono (fun h => Iso_of_le h le), b⟩

variable [NormedSpace ℝ E]

theorem iso_valid (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    EvValid (Iso (E := E) k univ) :=
  Ev.of_forall Iso_valid

theorem class_iff {u : Ground E} : u.Class k univ ↔ ContDiff ℝ k u.uncurry :=
  ⟨fun h => contDiff_iff_contDiffAt.mpr fun _ => h.at (mem_univ _),
   fun h _ _ _ => h.contDiffAt⟩

theorem iso_cd [CompleteSpace E] {u : Ground E} (hu : (Iso k univ).mem u) (le : j < k) :
    ContDiff ℝ j u.uncurry :=
  hu.elim fun _ h => class_iff.mp (Iso_class (Iso_of_le h le) isOpen_univ)

end Regularity

variable {k j : ℕ}

namespace Gyre

theorem of_le (h : Gyre W P k u) (le : j ≤ k) (ge : 8 ≤ j) : Gyre W P j u :=
  { h with ample := ge, poly := iso_reduce h.poly le }

theorem eight (h : Gyre W P k u) : Gyre W P 8 u :=
  h.of_le h.ample le_rfl

theorem cd (h : Gyre W P k u) (le : j < k) : Ev (ContDiff ℝ j u.uncurry) :=
  h.poly.mem.mono fun a => iso_cd a le

theorem loops (h : Gyre W P k u) : Ev (Loops P u) := by
  filter_upwards [h.periodic, h.eight.cd (by decide : 2 < 8)] with _ p c
  exact ⟨h.pos, c, p⟩

theorem tile (h : Gyre W P k u) : Ev (Tile P u) := by
  filter_upwards [h.loops, h.per] with _ hu hp
  exact ⟨hu, fun t => hp t (mem_univ _)⟩

theorem base (h : Gyre W P k u₀) : Tile P u₀ :=
  h.tile.exists_point.choose_spec

theorem sub (h : Gyre W P k u) (hv : Gyre W P k v) : Gyre W P k (u - v) where
  pos := h.pos
  ample := h.ample
  periodic := (h.periodic.and hv.periodic).mono fun b => b.1.sub b.2
  per := (h.per.and hv.per).mono fun b t ht => (b.1 t ht).sub (b.2 t ht)
  poly := (iso_valid _ _).sub h.poly hv.poly

theorem reference (ge : 8 ≤ k) (hP : 0 < P) (hp : Function.Periodic u₀ P)
    (hu : u₀.Per univ) (hi : (Iso k univ).mem u₀) :
    Gyre W P k u₀ := by
  obtain ⟨C, c⟩ := hi
  exact ⟨hP, ge, .of_forall hp, .of_forall hu, C, .of_forall c, by ugrow []⟩

theorem trial (h : Gyre W P k u) (hp : Ev (Function.Periodic v P)) (hv : Ev (v.Per univ))
    (e : v - u ≺₀g[W.poly, Iso k univ] 1) :
    Gyre W P k v :=
  ⟨h.pos, h.ample, hp, hv,
    ((iso_valid _ _).add e.bound h.poly).congr (.of_forall (sub_add_cancel ..))⟩

theorem jet_eq (h : Gyre W P k u) (hv : Gyre W P j v) (x : Hy (V 4)) :
    Ev (‖WJ.j1 (u - v).uncurry x‖ = ‖WJ.j1 u.uncurry x - WJ.j1 v.uncurry x‖) := by
  filter_upwards [h.loops, hv.loops] with i hu hv
  exact congrArg _ (j1_sub (hu.cd.differentiable (by decide) _)
    (hv.cd.differentiable (by decide) _))

end Gyre

namespace Mirror

/-! ## Lifting surfaces -/

variable {K D O : Set (V 3)} {bad : Set (V 4)} {st : Stencil 3} {χ : V 3 → ℝ}

theorem surface_dark (f : Surface W P K D bad u₀ u)
    (hK : IsCompact K) (sub : D ⊆ K) (sep : ∀ p ∈ bad, sp p ∉ tsupport χ)
    (h₀ : Gyre W P k u₀) (hu : Gyre W P j u) :
    Dark W (D ∩ tsupport χ) (u - u₀) := by
  intro x hx
  have q := f.away h₀.base.toLoops hu.loops hK
    (x := x) (hx.mono fun h => sub h.1) (hx.mono fun h => h.1) ?_
  · ugrow [q.small, hu.jet_eq h₀ x]
  · intro p _ n e hp
    apply sep p hp
    refine (isClosed_tsupport _).mem_of_tendsto
      (e.map_nhds (spCLM 3).continuous.continuousAt).tendsto ?_
    change Ev (sp (x - tx (n • P) 0) ∈ tsupport χ)
    exact hx.mono fun h => by simpa [sp_sub] using h.2

theorem clear_dark (h₀ : Gyre W P k u₀) (hu : Gyre W P j u)
    (d : Dark W univ (mask χ (u - u₀)))
    {p : V 4} (edge : χ =ᶠ[𝓝 (sp p)] fun _ => 1) :
    Clear W p univ u₀ u := by
  intro x hx _
  have e : Ev (‖WJ.j1 (mask χ (u - u₀)).uncurry x‖ = ‖WJ.j1 (u - u₀).uncurry x‖) := by
    filter_upwards [(hx.map_nhds (spCLM 3).continuous.continuousAt).ev
      (eventually_eventually_nhds.mpr edge)] with i ei
    rw [WJ.j1_congr (mask_germ _ (show χ =ᶠ[𝓝 (sp x)] fun _ => 1 from ei))]
    simp only [one_smul]
  ugrow [d x (.of_forall (mem_univ _)), e, hu.jet_eq h₀ x]

/-- Passing chamber bounds through the canonical extension, when all
potential concentrations are hidden behind a mask as above. -/
theorem Mask.dawn [RegAPI] [ParaExtraAPI] [ParaPhysAPI] (h : Mask st O χ)
    (ho : st.Inward O) (hs : O ⊆ copies D)
    (hK : IsCompact K) (op : IsOpen D) (sub : D ⊆ K)
    (sep : ∀ p ∈ bad, sp p ∉ tsupport χ)
    (edge : ∀ x ∈ Ha.cube, x ∉ D → χ =ᶠ[𝓝 x] fun _ => 1)
    (f : Surface W P K D bad u₀ u)
    (h₀ : Gyre W P k u₀) (hu : Gyre W P j u)
    (c₀ : Canon st O u₀) (cu : Ev (Canon st O u)) :
    Dawn W P bad u₀ u := by
  have g := hu.eight.sub h₀.eight
  have d := h.reflect ho hs g.per (cu.mono fun cu => cu.sub c₀) g.poly
    (surface_dark f hK sub sep h₀ hu)
  exact ⟨h₀.base, hu.tile, f.sky op sub fun p hp dp => clear_dark h₀ hu d (edge _ hp.2 dp)⟩

/-! ## The interior mask -/

open SmoothBranching.PDE

private def shadeI : V 3 → ℝ :=
  fun x => 1 - periodize (cutRad 0.125 0.130) x

private theorem shade_zero (x : V 3) (hx : 0.130 < ‖x‖) :
    cutRad 0.125 0.130 x = 0 :=
  cutRad_zero (by norm_num) (by norm_num) (hx.le.trans (norm_le_rad x))

private theorem buffer : ∀ x ∈ (ball 0.133)ᶜ,
    Metric.ball x 0.00001 ⊆ (closure (ball 0.131))ᶜ := by
  intro x hx y hy cy
  obtain ⟨z, hz, m, hm⟩ := mem_closure_iff.mp cy _ Metric.isOpen_ball hy
  apply hx
  refine ⟨m, ?_⟩
  change rad (x + _) < _
  rw [← sub_add_cancel x z, add_assoc]
  have d : rad (x - z) ≤ 2 * 0.00001 := (rad_le _).trans (mul_le_mul
    ((Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩)
    (by rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_ball.mp hz).le)
    (norm_nonneg _) (by norm_num))
  have r : rad (z + grid m) < 0.131 := hm
  exact ((rad_add_le ..).trans_lt (add_lt_add_of_le_of_lt d r)).trans (by norm_num)

private theorem shade_mask (h : ForBall st) : Mask st (ball 0.133) shadeI where
  smooth := contDiff_const.sub (contDiff_periodize (contDiff_cutRad ..)
    (by norm_num : (0.130 : ℝ) < 1 / 2) shade_zero)
  per x m := congrArg (1 - ·) (isPeriodic_periodize _ x m)
  edge := by
    refine ⟨_, h.1.samples ((h.2 0.131 ⟨by norm_num, by norm_num⟩).torOpen.exterior)
      buffer, ?_⟩
    intro x hx
    obtain ⟨m, hm⟩ := exists_reduce x
    have e : 0.131 ≤ rad (x + latt m) :=
      le_of_not_gt fun h => hx (subset_closure ⟨m, h⟩)
    rw [shadeI, periodize, hm, cutRad_zero (by norm_num) (by norm_num)
      ((by norm_num : (0.130 : ℝ) ≤ 0.131).trans e), sub_zero]

private theorem shade_sep (x : V 3) (hx : rad x < 0.123) : x ∉ tsupport shadeI := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [continuous_rad.continuousAt.eventually
    (gt_mem_nhds (hx.trans (by norm_num : (0.123 : ℝ) < 0.125)))] with y hy
  have yn := (norm_le_rad y).trans_lt hy
  rw [shadeI, periodize_eq _ (yn.trans (by norm_num)), cutRad_one (by norm_num)
    (by norm_num) (le_of_lt hy), sub_self]
  rfl

private theorem shade_edge (x : V 3) (hx : x ∈ Ha.cube) (d : x ∉ innerI) :
    shadeI =ᶠ[𝓝 x] fun _ => 1 := by
  have e : 0.130 < rad x := lt_of_lt_of_le (by norm_num) (not_lt.mp d)
  have n : ‖x‖ < 1 - 0.130 :=
    (mem_closedBall_zero_iff.mp hx).trans_lt (by norm_num)
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds e),
    continuous_norm.continuousAt.eventually (gt_mem_nhds n)] with y r yn
  rw [shadeI, periodize_eq' (hc := shade_zero) (by norm_num) yn, cutRad_zero (by norm_num)
    (by norm_num) (le_of_lt r), sub_zero]

end Mirror

open Mirror

section Chamber

variable [RegAPI] [ParaExtraAPI] [ParaPhysAPI]

theorem FreshI.dawn {west : Setup} {nodes : Set (V 4)}
    (h : FreshI W P west nodes u₀ u) (b : ForBall ballStencil)
    (h₀ : Gyre W P k u₀) (hu : Gyre W P j u)
    (c₀ : ∀ t, canonI (u₀ t) = u₀ t) (cu : Ev (∀ t, canonI (u t) = u t)) :
    Dawn W P (sunspots west nodes) u₀ u :=
  (shade_mask b).dawn (b.2 _ ⟨by norm_num, by norm_num⟩) Subset.rfl compactI openI innerI_sub
    (fun _ hp => shade_sep _ hp.2.2) shade_edge h.surface h₀ hu c₀ cu

theorem ClearE.dawn {r : ℝ} (h : ClearE W P r u₀ u) (b : ForBand bandStencil)
    (hr : r ∈ Icc 0.18 0.25) (h₀ : Gyre W P k u₀) (hu : Gyre W P j u)
    (c₀ : ∀ t, canonE r (u₀ t) = u₀ t) (cu : Ev (∀ t, canonE r (u t) = u t)) :
    Dawn W P ∅ u₀ u := by
  have hs : band r ⊆ copies (innerE r) := by
    intro x hx
    obtain ⟨k, _, eq⟩ := torRadF_cube x
    refine ⟨k, ?_⟩
    change radF _ ∈ Ioo _ _
    rwa [← eq]
  exact Mask.one.dawn (b.2 _ hr) hs (compactE _) (openE _) innerE_sub
    (by simp) (fun _ _ _ => .rfl) h.surface h₀ hu c₀ cu

end Chamber

/-! ## Suppressed perturbations

Two fields differing negligibly are interchangeable not only for Dawn,
but also for high-jet convergence at any prescribed point.
-/

section Deviations

structure Dimmed (W : Scale) (P : ℝ) (k : ℕ) (u v : Hy SkyField) : Prop where
  start : Gyre W P k u
  stop : Gyre W P k v
  diff : v - u ≺₀g[W.poly, Iso k univ] 1

theorem Gyre.dimmed (h : Gyre W P k u) (hp : Ev (Function.Periodic v P)) (hv : Ev (v.Per univ))
    (e : v - u ≺₀g[W.poly, Iso k univ] 1) : Dimmed W P k u v :=
  ⟨h, h.trial hp hv e, e⟩

theorem Thin.of_poly {E : Type*} [NormedAddCommGroup E] {x y : Hy E}
    (h : Thin W.poly x y) : Thin W.sub x y :=
  fun b => h (b.mono W.sub_le)

private theorem two_bound {u : SkyField} {B : ℝ} (h : Iso 3 univ u B) (x : V 4) :
    ‖WJ.j2 u.uncurry x‖ ≤ B := by
  rw [← uncurry_j2]
  exact Iso_eval (Iso_j2 (k := 1) h (Iso_class h isOpen_univ) .univ) (mem_univ _) _

theorem Gyre.two (h : Gyre W P k u) (x : Hy (V 4)) :
    ‖WJ.j2 u.uncurry x‖ ≲[W.poly] 1 := by
  obtain ⟨B, hb, big⟩ := iso_reduce h.eight.poly (by decide : 3 ≤ 8)
  ugrow [big, show Ev (‖WJ.j2 u.uncurry x‖ ≤ B) from hb.mono fun h => two_bound h x]

theorem Dimmed.two (h : Dimmed W P k u v) (x : Hy (V 4)) :
    Thin W.poly (WJ.j2 v.uncurry x) (WJ.j2 u.uncurry x) := by
  obtain ⟨δ, d, small⟩ := iso_reduce h.diff ((by decide : 3 ≤ 8).trans h.start.ample)
  have e : Ev (‖WJ.j2 v.uncurry x - WJ.j2 u.uncurry x‖ ≤ δ) := by
    filter_upwards [d, h.start.loops, h.stop.loops] with i d hu hv
    rw [← j2_sub hv.cd.contDiffAt hu.cd.contDiffAt]
    exact two_bound d x
  unfold Thin
  ugrow [small, e]

namespace Dimmed

theorem jet (h : Dimmed W P k u v) (x : Hy (V 4)) :
    Thin W.poly (WJ.j1 v.uncurry x) (WJ.j1 u.uncurry x) :=
  (h.two x).fst

theorem dawn (h : Dimmed W P k u v) {bad} (d : Dawn W P bad u₀ u) :
    Dawn W P bad u₀ v :=
  d.transfer h.stop.tile (fun x => (h.jet x).of_poly)

theorem fresh (h : Dimmed W P k u v) {west nodes} (f : FreshI W P west nodes u₀ u) :
    FreshI W P west nodes u₀ v :=
  f.transfer fun x _ => (h.jet x).of_poly

theorem tends (h : Dimmed W P k u v) {p : V 4} (lt : j < k)
    (t : TendsCAt j uf (fun i => (@u i).uncurry) u₀.uncurry p) :
    TendsCAt j uf (fun i => (@v i).uncurry) u₀.uncurry p := by
  obtain ⟨r, hr, small⟩ := iso_reduce h.diff lt
  have n : Near (𝓝 0) r := near_zero_iff.mpr (by ugrow [small])
  have d : TendsCAt j uf (fun i => (@v i - @u i).uncurry) 0 p := by
    apply TendsCAt.of_tendsto_jnorm
    · exact (tendsto_fst.eventually hr).mono fun _ e =>
        (Iso_class e isOpen_univ).at (mem_univ _)
    · exact squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..)
        ((tendsto_fst.eventually hr).mono fun _ e => Iso_jnorm e isOpen_univ (mem_univ _))
        (n.tendsto.comp tendsto_fst)
  exact (d.add t).congr (.of_forall fun _ => sub_add_cancel ..) (.of_forall fun _ => zero_add _)

end Dimmed

end Deviations

/-! ## Packages

For a chamber, one wants
1. the surface bound and enough periodic regularity,
2. its extension through the mirror,
3. the traces at sensors and through the closed chamber.

After passing to canonical representatives, (2) strengthens (1);
we keep both so as also to handle noncanonical negligible changes.
(3) already holds before canonicalization.
-/

abbrev reachOrder : ℕ := 500001

structure LoopPair (W : Scale) (P : ℝ) (u₀ : SkyField) (u : Hy SkyField) : Prop where
  base : Gyre W P reachOrder u₀
  actual : Gyre W P reachOrder u

structure WakeI (W : Scale) (P : ℝ) (west : Setup) (nodes : Set (V 4))
    (u₀ : SkyField) (u : Hy SkyField) : Prop extends LoopPair W P u₀ u where
  fresh : FreshI W P west nodes u₀ u

structure WakeE (W : Scale) (P r : ℝ)
    (u₀ : SkyField) (u : Hy SkyField) : Prop extends LoopPair W P u₀ u where
  radius : r ∈ Icc 0.193 0.202
  clear : ClearE W P r u₀ u

structure WakeFullI (W : Scale) (P : ℝ) (west : Setup) (nodes : Set (V 4))
    (u₀ : SkyField) (u : Hy SkyField) : Prop extends WakeI W P west nodes u₀ u where
  dawn : Dawn W P (sunspots west nodes) u₀ u

structure WakeFullE (W : Scale) (P r : ℝ)
    (u₀ : SkyField) (u : Hy SkyField) : Prop extends WakeE W P r u₀ u where
  dawn : Dawn W P ∅ u₀ u

structure WakeTrace (W : Scale) (P : ℝ) (K : Set (V 3)) (w : Setup)
    (u₀ : SkyField) (u : Hy SkyField) : Prop extends LoopPair W P u₀ u where
  cooling : Cooling W P K u₀ u
  supp : w.locus ⊆ sp ⁻¹' K
  touch (x : Hy (V 4)) : Ev (x ∈ w.locus) →
    Thin W.sub (u.j1.uncurry x) (u₀.j1.uncurry x)

variable {K : Set (V 3)} {west east : Setup} {nodes : Set (V 4)} {r : ℝ}

theorem LoopPair.loops (h : LoopPair W P u₀ u) : Loops P u₀ :=
  h.base.base.toLoops

theorem WakeI.cooling (h : WakeI W P west nodes u₀ u) :
    Cooling W P ki u₀ u :=
  h.fresh.cooling h.loops h.actual.loops

theorem WakeI.change (h : WakeI W P west nodes u₀ u)
    (g : Gyre W P reachOrder v)
    (he : Ev (∀ t x, x ∈ ki → v t x = u t x)) :
    WakeI W P west nodes u₀ v :=
  ⟨⟨h.base, g⟩, h.fresh.change he⟩

theorem WakeE.large (h : WakeE W P r u₀ u) : 0.184 < r :=
  lt_of_lt_of_le (by norm_num) h.radius.1

theorem WakeE.cooling (h : WakeE W P r u₀ u) :
    Cooling W P (ke r) u₀ u :=
  h.clear.cooling (lt_trans (by norm_num) h.large) h.loops h.actual.loops

section Lift

variable [RegAPI] [ParaExtraAPI] [ParaPhysAPI]

theorem WakeI.full (h : WakeI W P west nodes u₀ u) (b : ForBall ballStencil)
    (c₀ : ∀ t, canonI (u₀ t) = u₀ t) (cu : Ev (∀ t, canonI (u t) = u t)) :
    WakeFullI W P west nodes u₀ u :=
  ⟨h, h.fresh.dawn b h.base h.actual c₀ cu⟩

theorem WakeE.full (h : WakeE W P r u₀ u) (b : ForBand bandStencil)
    (c₀ : ∀ t, canonE r (u₀ t) = u₀ t) (cu : Ev (∀ t, canonE r (u t) = u t)) :
    WakeFullE W P r u₀ u :=
  ⟨h, h.clear.dawn b ⟨le_trans (by norm_num) h.radius.1, h.radius.2.trans (by norm_num)⟩
    h.base h.actual c₀ cu⟩

end Lift

theorem WakeFullI.dimmed (h : WakeFullI W P west nodes u₀ u)
    (d : Dimmed W P reachOrder u v) :
    WakeFullI W P west nodes u₀ v :=
  ⟨⟨⟨h.base, d.stop⟩, d.fresh h.fresh⟩, d.dawn h.dawn⟩

section Trace

variable {a : ℕ∞}

theorem WakeE.trace (h : WakeE W P r u₀ u) (e : east.RightE a P) :
    WakeTrace W P (ke r) east u₀ u := by
  have supp : east.locus ⊆ sp ⁻¹' innerE r :=
    fun _ hx => ⟨lt_trans (by norm_num) (e.supp hx).1, (e.supp hx).2.trans h.large⟩
  refine ⟨h.toLoopPair, h.cooling, fun _ hx => innerE_sub (supp hx), ?_⟩
  intro x hx
  have d : Ev (sp x ∈ innerE r) := hx.mono fun a => supp a
  simp only [uncurry_j1]
  exact h.clear.surface.away h.loops h.actual.loops (compactE _)
    (d.mono fun a => innerE_sub a) d (by simp)

theorem WakeI.trace_of_period (h : WakeI W P west nodes u₀ u) (e : west.RightI a P)
    (hc : IsClosed west.locus)
    (hp : ∀ (n : ℤ) x, x ∈ west.locus → x - tx (n • P) 0 ∈ west.locus) :
    WakeTrace W P ki west u₀ u := by
  have supp : west.locus ⊆ sp ⁻¹' innerI :=
    fun _ hx => lt_trans (e.supp hx) (by norm_num : (0.120 : ℝ) < 0.133)
  refine ⟨h.toLoopPair, h.cooling, fun _ hx => innerI_sub (supp hx), ?_⟩
  intro x hx
  have d : Ev (sp x ∈ innerI) := hx.mono fun a => supp a
  simp only [uncurry_j1]
  refine h.fresh.surface.away h.loops h.actual.loops compactI
    (d.mono fun a => innerI_sub a) d (fun p _ n hn b => b.2.1 ?_)
  exact hc.mem_of_tendsto hn.tendsto (hx.mono fun a => hp n x a)

end Trace

namespace WakeTrace

theorem value (h : WakeTrace W P K west u₀ u) (x : Hy (V 4)) :
    Ev (sp x ∈ K) → Thin W.sub (u.uncurry x) (u₀.uncurry x) :=
  h.cooling.value x

end WakeTrace

/-- A lattice field (e.g. reference) takes only finite jets. -/
theorem Tile.jet (h : Tile P u₀) (x : Hy (V 4)) :
    ∃ j, Near (𝓝 j) (u₀.j1.uncurry x) := by
  obtain ⟨p, -, n, m, e⟩ := return_home h.pos x
  simp only [uncurry_j1]
  refine ⟨_, (e.map_nhds (WJ.j1_cd (m := 1) h.cd.contDiffAt le_rfl).continuousAt).congr ?_⟩
  exact .of_forall ((j_periodic (lattice_periodic h.periodic h.per n m)).sub_eq _)

theorem Tile.value (h : Tile P u₀) (x : Hy (V 4)) :
    ∃ g, Near (𝓝 g) (u₀.uncurry x) := by
  obtain ⟨_, e⟩ := h.jet x
  exact ⟨_, e.map_nhds continuous_fst.continuousAt⟩

namespace WakeTrace

theorem metric (h : WakeTrace W P K west u₀ u) (x : Hy (V 4)) (hx : Ev (sp x ∈ K)) :
    Thin W.sub (met u x) (met u₀ x) := by
  obtain ⟨_, e⟩ := h.base.base.value x
  exact (h.value x hx).comp e (Reduced.decode_cd contDiffAt_id)

theorem cluster (h : WakeTrace W P K west u₀ u) (x : Hy (V 4)) (hx : Ev (sp x ∈ K)) :
    ∃ p ∈ txProd (Icc 0 P) K, Near (𝓝 (u₀.uncurry p)) (u.uncurry x) := by
  obtain ⟨p, hp, _, e⟩ := backdate h.loops.pos h.cooling.compact hx
  exact ⟨p, hp, h.cooling.nearby hx e⟩

theorem finite (h : WakeTrace W P K west u₀ u) (x : Hy (V 4)) (hx : Ev (x ∈ west.locus)) :
    ‖u.j1.uncurry x‖ ≲ 1 := by
  obtain ⟨_, e⟩ := h.base.base.jet x
  exact near_norm ((h.touch x hx).near e)

end WakeTrace

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar
