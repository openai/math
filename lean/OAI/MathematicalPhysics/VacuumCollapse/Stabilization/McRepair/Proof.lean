module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.McRepair.Incident
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.McRepair.WardJets
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.IVMcRepairDynamics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.McRepair

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Mc repair: assembly

## Guide to McRepair

See manuscript IV Mc's repair/realization of the probe. This is the
analytic interface between the fourth-slot chamber calculation and use
of obstruction diagnostics on actual physical vacuum families. We use
ordinary mixed derivatives at the base point (not divided by factorial).
Only slots with at most one derivative per leg are tested. Our topology
and estimates are in the zoom calculus. Key point about mixed errors:

* unmatched legs or low-frequency interactions may complicate the chamber
  field, but here we only need that the **reduced residual** has proper
  slots tinier than every power, and top slot at most inverse wavelength
  with subpower losses (the latter error is still useful for detecting a
  term of order inverse wavelength squared);
* ordinary smooth substitution preserves this pattern of errors for jets
  of polynomial size, provided the maps and centers are fixed before zoom.
  This avoids many special-purpose multi-variation estimates.

`Incident` says what the two lists of incoming linear fields are and
how they relate (expanding chamber list, physical list). `Stage.launches`
(in `Mixed.Proof`) derives this from beam conditions. `Probe` adds a
matched stable background and asks us to repair a chamber trial G
coinciding in the entrance zone with the affine chamber perturbation;
see `ShotBase`. This file proves `Probe.repair`, with the following modules.

* `SmoothOps`: the cutoff χ switches between depth .1275 and .1276.
  Write R = χ F(G), J = χ C(G) (reduced and constraint residual).
  We want to use smallness of R to deduce smallness of J. In the
  interior, Ward propagation gives

      L(G) J = drive(G) R,

  L the constraint machine. This works with our cut fields: R is
  needed only locally and the nonlocal sensors on J are deep in the
  chamber. Close to the entrance L is itself local in the argument J.
  So globally the LHS is a blend of the RHS and L(G) Q, Q any global
  extension of J from the entrance region.

* `WardJets`: if R and Q are small then so is L(G) J by substitution
  (these operators are smooth near background, including the feedback;
  see `SmoothOps` and basic estimates in `Cyclic`). Here we use that J
  itself is zero at center. At each successive slot, freeze L at the
  background to show L on that slot of J - Q is small, provided the
  latter difference is small in sub-slots. So the auxiliary machine
  estimate for supported data (`protect` in `Mixed.Proof`, using stability) gives
  smallness of J - Q and thus J in this slot. We can spend finitely many
  standard derivatives at each step.
* `Probe` verifies the inputs. R has small slots by trial hypotheses
  (at center we need the physical vacuum, below). And we can use as Q
  a two-sided cutoff of the constraint of the affine chamber trial.
  It is small by launch hypotheses: linear slots by linearized residual
  smallness, higher slots by disjointness — in given slot at given
  point there's some leg whose parameter doesn't locally affect the
  metric or constraint (deletion test, below).
* `Dynamics` and this file: to make the physical trial T we start
  with the physical affine trial and taper it into the decode of G.
  Now `grav` on T in the interior is represented via chamber stress,
  hence via small R and J (Ward). By the same comparison we also
  get base R = 0 as needed above. We extend stress from this region
  using a bounded linear operator between gauges (closed graph test
  in `Dynamics`). Thus `grav` has small slots there in physical coordinates.

The final estimate is small mixed physical residual. Inside we have the
Ward argument; farther out we need to exclude new interactions from the
patch. We check its effect on the physical vacuum equation in exterior
slots (including the patching zone):

* Singleton slots receive precisely the incident linearized residual.
* For a larger slot, pick a leg whose variable can be deleted without
  changing the physical residual locally. Outside the patch this uses
  physical disjointness. In the patching zone it uses chamber
  disjointness, compatibility of singleton fields, and the shot formula.

Retraction is then handled separately, using the smooth residual
representation in the retraction API. By smooth substitution again,
retraction of T differs from T by the same pattern of mixed errors.
This is where we use smoothness of retraction with independent
residual slot, near background with slot zero.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.FilterAll
open Stabilization.Branching

open Set Filter SmoothBranching.Cyl SmoothBranching.Render SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Rig SmoothBranching.Rig.Zoom Stabilization.Trial SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)
variable {m : ℕ}

@[expose] public section

/-- Matched physical and chamber base data, fixed before zoom. -/
structure Stage (p γ : Hy ℕ) (P : Hy ℝ) (g : Hy Tensor) (s : Hy Ha.Setup) (u : Hy U) :
    Prop where
  std_p : Std 2 p
  std_γ : Std 2 γ
  std_g : Std 2 g
  std_s : Std 2 s
  std_u : Std 2 u
  shift : Ev (P = Cyl.shift p)
  pos : Ev (0 < p)
  mem (k : ℕ) : Ev ((Phys p k).mem g)
  good : Ev (Cyl.Good g)
  vac : Ev (Vac 2 g)
  protected_stage (k : ℕ) : Ev (Protected γ P k s u)
  matching : Ev (∀ y, 0.123 ≤ radF (sp y) → Ha.met u y = geP g y)
  gauge : Ev ((s.expand 0).C u = 0)

/-- Input for repair. -/
structure Probe [Zoom] (p γ : Hy ℕ) (P : Hy ℝ) (g : Hy Tensor) (s : Hy Ha.Setup) (u : Hy U)
    (G : Hy (Space m → U)) (w : Hy (BeamList m U)) (r : Hy (BeamList m Tensor)) : Prop
    extends Stage p γ P g s u where
  launch : Launches p γ g (scene s) u w r
  quiet : Quiet γ (scene s) u w
  shot : ShotBase γ P (East.cell s u) w G

/-- Repair output. `G` is the chamber trial field; `t` a physical trial; `J` an
extension across the outer boundary of the constraint defect. -/
structure Repaired [Zoom] (p : Hy ℕ) (P : Hy ℝ) (g : Hy Tensor) (s : Hy Ha.Setup)
    (G : Hy (Space m → U)) (h : Hy (BeamList m Tensor))
    (t : Hy (Space m → Tensor)) (J : Hy (Space m → Ground (Vec ℝ))) : Prop where
  constraint : Ev (∀ a t' x, 0.128 ≤ torRadF x → J a t' x = (s.expand 0).C (G a) t' x)
  errs (j) (k : ℕ) : Errs (dirs j) (Ground.Cyclic P k) J
  center : Ev (t 0 = g)
  grows (j) (k : ℕ) : Grows (dirs j) (Phys p k) t
  inside : Ev (∀ a y, 0.128 ≤ radF (sp y) → geP (t a) y = Ha.met (G a) y)
  outside : Ev (∀ a x, x ∈ outside 0.1275 → t a x = (g + incident h a) x)
  retract (j) {d k : ℕ} {proj : Hy (Tensor → Tensor)} {fake : Hy (Tensor × Tensor → Tensor)}
      (hd : 5 ≤ d) (hfake : Std 2 fake)
      (hret : Ev (∀ᶠ g' in (Phys p k).around g, Retracts 2 p d k proj fake g')) :
    Errs (dirs j) (Phys p (k - loss d)) (fun a => proj (t a) - t a)

end

/-!
## Affine incident families

Mixed gauge derivatives and a deletion test.
-/

section

section Incident
variable {E : Type} [AddCommGroup E] [Module ℝ E]
  (w : Fin 4 → Fin m → E)

theorem incident_zero : incident w 0 = 0 := by
  simp [incident]

theorem incident_add (a b : Space m) :
    incident w (a+b) = incident w a + incident w b := by
  simp [incident, add_smul, Finset.sum_add_distrib]

theorem incident_smul (r : ℝ) (a : Space m) :
    incident w (r • a) = r • incident w a := by
  simp [incident, Finset.smul_sum, mul_smul]

theorem incident_dirs (j : Fin 4 → Fin m) (i : Fin 4) :
    incident w (dirs j i) = w i (j i) := by
  unfold incident dirs
  rw [Finset.sum_eq_single i, Pi.single_eq_same, Finset.sum_eq_single (j i)] <;>
    simp_all

variable {w} {p : Gauge E} (hp : p.Strong) (hw : ∀ i j, p.mem (w i j))
include hp hw

theorem lift :
    ∃ L : Space m →L[ℝ] hp.valid.Space, ∀ a, (L a).val = incident w a := by
  have h (a : Space m) : incident w a ∈ hp.valid.dom :=
    Submodule.sum_mem _ (fun _ _ => Submodule.sum_mem _
      (fun _ _ => hp.valid.smul_mem _ (hw ..)))
  let L : Space m →ₗ[ℝ] hp.valid.Space :=
    { toFun := fun a => ⟨_, h a⟩
      map_add' := fun _ _ => Gauge.Valid.Space.ext (incident_add ..)
      map_smul' := fun _ _ => Gauge.Valid.Space.ext (incident_smul ..) }
  exact ⟨L.toContinuousLinearMap, fun _ => rfl⟩

theorem cd_incident {d : ℕ} : p.CdAt d (incident w) 0 :=
  letI := hp.normed
  let ⟨L, hL⟩ := lift hp hw
  hp.of_lift L.contDiff.contDiffAt (.of_forall hL)

theorem slot_incident (j : Fin 4 → Fin m) (i) :
    p.mixG (dirs j) (incident w) 0 {i} = w i (j i) := by
  let := hp.normed
  obtain ⟨L, hL⟩ := lift hp hw
  rw [hp.mixG_lift (.of_forall hL), mixD_singleton, L.fderiv, hL, incident_dirs]

theorem slot_incident_other (j : Fin 4 → Fin m) {S : Finset (Fin 4)} (h : S.card ≠ 1) :
    p.mixG (dirs j) (incident w) 0 S = 0 := by
  rcases S.eq_empty_or_nonempty with rfl|hS
  · exact ((cd_incident hp hw (d := 0)).mixG_empty).trans (incident_zero _)
  let := hp.normed
  obtain ⟨L, hL⟩ := lift hp hw
  rw [hp.mixG_lift (.of_forall hL)]
  have aux {n : ℕ} (hn : 2 ≤ n) (a) : iteratedFDeriv ℝ n L 0 a = 0 := by
    cases n with
    | zero => omega
    | succ n =>
      rw [iteratedFDeriv_succ_apply_right]
      simp only [L.fderiv, iteratedFDeriv_const_of_ne (show n ≠ 0 by omega)]
      rfl
  rw [mixD, aux (by have := hS.card_pos; omega)]
  rfl

end Incident

theorem grows_incident [Zoom] {E : Type} [AddCommGroup E] [Module ℝ E]
    {w : Hy (Fin 4 → Fin m → E)} {p : Hy (Gauge E)}
    (hp : Ev p.Strong) (sp : Std 2 p) (hw : ∀ i j, w i j ≲g[poly, p] 1) (j) :
    Grows (dirs j) p (incident w) := by
  have hm : Ev (∀ i j, p.mem (w i j)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hw i j).mem
  refine ⟨filter_all _i => cd_incident ¡hp ¡hm, sp,
    (Std.const 0).congr (.of_forall (incident_zero w).symm), fun S => ?_⟩
  by_cases h : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    exact (hw i (j i)).congr (filter_all _i => (slot_incident ¡hp ¡hm j i).symm)
  · have v : EvValid p := hp.mono fun hp => hp.valid
    exact v.zero.congr (filter_all _i => (slot_incident_other ¡hp ¡hm j h).symm)

/-! ## Slot deletion -/

def muteLeg (j : Fin 4 → Fin m) (i : Fin 4) : Space m →L[ℝ] Space m :=
  let r : Space m →L[ℝ] Fin m → ℝ := ContinuousLinearMap.proj i
  let c : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (j i)
  ContinuousLinearMap.id ℝ (Space m) - (c.comp r).smulRight (dirs j i)

variable {j : Fin 4 → Fin m} {i : Fin 4}

theorem muteLeg_dir : muteLeg j i (dirs j i) = 0 := by
  change dirs j i - dirs j i i (j i) • dirs j i = _
  simp [dirs]

theorem incident_agree {E : Type} [AddCommGroup E] [Module ℝ E]
    (w : Fin 4 → Fin m → E) (a) :
    incident w a = incident w (muteLeg j i a) + a i (j i) • w i (j i) := by
  rw [← incident_dirs w j i, ← incident_smul, ← incident_add]
  exact congrArg (incident w) (sub_add_cancel ..).symm

/-- Delete one leg of a mixed slot: if the pointwise family doesn't notice,
the coefficient vanishes. -/
theorem mixD_vanish {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space m → E} {S : Finset (Fin 4)}
    (hf : ContDiffAt ℝ (4:ℕ) f 0) (hi : i ∈ S)
    (e : f =ᶠ[𝓝 0] fun a => f (muteLeg j i a)) :
    mixD (dirs j) f 0 S = 0 := by
  have hc : ContDiffAt ℝ S.card f (muteLeg j i 0) := by
    rw [map_zero]; exact hf.of_le (by exact_mod_cast card_le_four S)
  rw [mixD_congr e, mixD_pre _ hc]
  unfold mixD
  apply ContinuousMultilinearMap.map_coord_zero _ ((indices S).symm ⟨i, hi⟩)
  simp only [Equiv.apply_symm_apply, muteLeg_dir]

end

/-!
## Detecting mixed error by observations

Scalar version of mixed error and detection criterion when the gauge is a
supremum of observed sizes. Used with local jet evaluations, including a
smallness criterion for masked chamber fields.
-/

section
open scoped SmoothBranching.Ultra.Grow

section
variable [Zoom]

structure Fleck (S : Finset (Fin 4)) (x : Hy ℝ) : Prop where
  proper : S ≠ Finset.univ → x ≺₀[poly] 1
  bound : x ≲[subp] b⁻¹

variable {S : Finset (Fin 4)} {x y : Hy ℝ}

theorem Fleck.of_bound (h : Fleck S y) (e : x ≲[subp] y) : Fleck S x :=
  ⟨fun hs => GRel.pre (e.mono subp_poly) (h.proper hs), e.trans h.bound⟩

theorem Fleck.congr (h : Fleck S x) (e : Ev (x = y)) : Fleck S y :=
  h.of_bound (subp.of_bound (Bound.rfl.congr e (.of_forall rfl)))

theorem Fleck.zero : Fleck S 0 :=
  ⟨fun _ => GRel.zero, GRel.zero⟩

theorem Fleck.tiny [Early] (h : x ≺₀[poly] 1) : Fleck S x :=
  let hs : x ≺₀[subp] 1 := h.imp_right fun g e => g (e.mono subp_poly)
  ⟨fun _ => h, (GRel.bound hs).trans (by ugrow [b_tick])⟩

variable {E : Type} {p : Hy (Gauge E)} {z : Hy E}

theorem Fleck.of_error (h : Error p S z)
    (he : Ev (∀ {r}, p z r → x ≤ r)) (h0 : Ev (0 ≤ x)) :
    Fleck S x := by
  have aux {R : Hy ℝ → Hy ℝ → Prop} {d : Budget} [GRel R d] {A : Hy ℝ}
      (e : GBound R p z A) : R x A :=
    let ⟨_, hr, g⟩ := e
    GRel.pre (d.of_bound (.of_le h0 (filter_all _i => (¡he) ¡hr))) g
  exact ⟨fun hs => aux (h.proper hs), aux h.bound⟩

theorem error_detect {X : Type} [Nonempty X] (ok : Hy (X → Prop)) (read : Hy (X → ℝ))
    (hp : Ev (∀ {r : ℝ}, 0 ≤ r → (∀ i, ok i → read i ≤ r) → p z r))
    (h : ∀ i : Hy X, Ev (ok i) → Fleck S (read i)) :
    Error p S z := by
  have aux {R : Hy ℝ → Hy ℝ → Prop} {d : Budget} [GRel R d] {A : Hy ℝ}
      (e : ∀ i : Hy X, Ev (ok i) → R (read i) A) : GBound R p z A := by
    obtain ⟨C, g, pos, k⟩ := GRel.uniform ok read (fun _ => A) e
    refine ⟨_, ?_, GRel.scale g A⟩
    exact filter_all _i => (¡hp) (mul_nonneg (¡pos).le (abs_nonneg _))
      (fun i hi => (le_abs_self _).trans ((¡k) i hi))
  exact ⟨fun hs => aux fun i hi => (h i hi).proper hs, aux fun i hi => (h i hi).bound⟩

end

/-! ## Masked chamber fields -/

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Finset (Fin 4)} {v : Fin 4 → A} {φ : ℝ → ℝ} {k : ℕ}

theorem slot_cut {P : ℝ} {f : A → Ground E} (hf : (Cyclic P 0).CdAt 4 f 0) :
    mixMap₂ v (fun a => cut φ (f a)) 0 S = cut φ (mixMap₂ v f 0 S) := by
  funext t x
  exact mixD_clm ((plume φ t x) • ContinuousLinearMap.id ℝ E)
    ((hf.of_le (card_le_four S)).cyclic_contDiffAt t x)

theorem Mask.factor (hφ : Mask φ) (k : ℕ) :
    ∃ C : ℝ, ∀ (u : Ground E), u.Class k univ → ∀ z,
      jnorm k (cut φ u).uncurry z ≤ C * jnorm k u.uncurry z := by
  have p := hφ.profile.of_le (show (k:ℕ∞) ≤ ⊤ from le_top)
  obtain ⟨C, b⟩ := p.iso (plume_time _ _) zero_lt_one
  have hc : (plume φ).Class k univ := fun _ _ _ => p.cd.contDiffAt
  refine ⟨2^k * C, fun u hu z => (jnorm_smul (hc.at trivial) (hu.at trivial)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (((Iso_jnorm_iff .univ hc).mp b).2 z trivial) (by positivity)) (jnorm_nonneg ..)

variable [Zoom]

theorem Fleck.jnorm_congr {f g : Hy (V 4 → E)} {z : Hy (V 4)}
    (h : Fleck S (jnorm k f z)) (e : Ev (g =ᶠ[𝓝 z] f)) :
    Fleck S (jnorm k g z) :=
  h.congr (e.mono fun e => SmoothBranching.jnorm_congr e.symm)

theorem Fleck.jnorm_zero {g : Hy (V 4 → E)} {z : Hy (V 4)}
    (e : Ev (g =ᶠ[𝓝 z] 0)) : Fleck S (jnorm k g z) :=
  Fleck.zero.congr (e.mono fun e => by rw [SmoothBranching.jnorm_congr e, jnorm_zero_fun])

theorem Fleck.cut {u : Hy (Ground E)} {z : Hy (V 4)}
    (h : Fleck S (jnorm k u.uncurry z))
    (hφ : Mask φ) (hu : Ev (u.Class k univ)) :
    Fleck S (jnorm k (cut φ u).uncurry z) := by
  obtain ⟨C, hC⟩ := hφ.factor (E := E) k
  refine h.of_bound (subp.of_bound ?_)
  refine (.trans (.of_le (.of_forall (jnorm_nonneg ..))
    (filter_all _i => hC u ¡hu z)) ?_)
  ugrow []

variable [FiniteDimensional ℝ E] {P : Hy ℝ}

theorem Fleck.of_cyclic {u : Hy (Ground E)}
    (h : Error (Cyclic P (k+1)) S u) (z : Hy (V 4)) : Fleck S (jnorm k u.uncurry z) :=
  .of_error h (.of_forall (fun [_] {_} hu =>
    ((Iso_jnorm_iff .univ (cyclic_class ⟨_, hu⟩ (Nat.lt_succ_self k))).mp
      (cyclic_of_le hu (Nat.le_succ k)).2).2 z trivial))
    (.of_forall (jnorm_nonneg ..))

/-- To prove smallness after masking, check slotwise jet size (at any
standard order and any point) inside a region containing the mask's support. -/
theorem Runs.small_mask [Early] {f : Hy (A → Ground E)}
    (hf : Runs v P f) (hφ : Mask φ) (hp : Ev (0 < P))
    (hc : Ev (cut φ (f 0) = 0))
    (R : V 4 → Prop) (hR : ∀ z, ¬ R z → ∀ᶠ y in 𝓝 z, φ (depth y) = 0)
    (hs : ∀ S, S.Nonempty → ∀ (k : ℕ) (z : Hy (V 4)), Ev (R z) →
      Fleck S (jnorm k (Ground.uncurry (mixMap₂ v f 0 S)) z)) :
    Small v P (fun a => cut φ (f a)) := by
  have hg := hf.mask hφ hp
  refine hg.small hc (fun S hS k => ?_)
  refine error_detect (fun _ => True)
    (jnorm k (Ground.uncurry (mixMap₂ v (fun a => cut φ (f a)) 0 S))) ?_ (fun z _ => ?_)
  · filter_upwards [hg.slot_mem (k+1) S] with _ hm r hr h
    obtain ⟨a, b, _⟩ := cyclic_mem.mp hm
    exact ⟨⟨a, b⟩, (Iso_jnorm_iff .univ (cyclic_class hm (Nat.lt_succ_self k))).mpr
      ⟨hr, fun z _ => h z trivial⟩⟩
  · suffices h : Fleck S (jnorm k (cut φ (mixMap₂ v f 0 S)).uncurry z) from
      h.congr ((hf 0).cd.mono fun e => by rw [slot_cut e])
    by_cases hz : Ev (R z)
    · exact (hs S hS k z hz).cut hφ
        ((hf.slot_mem (k+1) S).mono fun h => cyclic_class h (Nat.lt_succ_self k))
    · apply Fleck.jnorm_zero
      filter_upwards [ev_not.mpr hz] with _ hz
      filter_upwards [hR z hz] with y hy
      rw [cut_uncurry, hy, zero_smul, Pi.zero_apply]

end

/-! ## Probes and chamber inputs -/

section

local notation "Z" => Ground (Vec ℝ)

def affine {E : Type} [AddCommGroup E] [Module ℝ E] (u : E) (w : BeamList m E) (a : Space m) : E :=
  u + incident w a

theorem affine_zero {E : Type} [AddCommGroup E] [Module ℝ E] (u : E) (w : BeamList m E) :
    affine u w 0 = u := by rw [affine, incident_zero, add_zero]

theorem slot_affine {E : Type} [AddCommGroup E] [Module ℝ E] {u : E} {w : BeamList m E}
    {p : Gauge E} (hp : p.Strong) (hu : p.mem u) (hw : ∀ i l, p.mem (w i l)) (j) (i) :
    p.mixG (dirs j) (affine u w) 0 {i} = w i (j i) := by
  unfold affine
  rw [(hp.cdAt_const hu).mixG_add (cd_incident hp hw) (card_le_four _),
      Gauge.mixG_const _ (Finset.singleton_nonempty i), slot_incident hp hw, zero_add]

def response (s : Ha.Setup) (u : U) (w : BeamList m U) (a : Space m) : Z :=
  cut μ ((scene s).C (affine u w a))

variable [Zoom]

namespace Probe

variable {p γ : Hy ℕ} {P : Hy ℝ} {g : Hy Tensor} {s : Hy Ha.Setup} {u : Hy U}
  {G : Hy (Space m → U)} {w : Hy (BeamList m U)} {r : Hy (BeamList m Tensor)}
  (h : Probe p γ P g s u G w r) (j : Fin 4 → Fin m)

include h

theorem stdP : Std 2 P := (h.std_p.map (fun p => Cyl.shift p)).congr (h.shift.mono fun e => e.symm)

theorem center : Ev (G 0 = u) := h.shot.center

theorem march_of {g' : Hy (Space m → U)}
    (e : Ev (g' 0 = u)) (r : Runs (dirs j) P g') : March γ P s (dirs j) g' :=
  ⟨h.stdP, h.std_s, fun k => by
    filter_upwards [e, h.protected_stage k] with _ e h
    rwa [e],
   filter_all _i => (¡e).symm ▸ ¡h.gauge, r⟩

theorem march : March γ P s (dirs j) G :=
  h.march_of j h.center (h.shot.grows j)

theorem w_bound (k i l) : w i l ≲g[poly, Cyclic P k] 1 :=
  let j₀ := fun _ : Fin 4 => l
  let path := h.shot.grows j₀ k
  (path.slot {i}).congr (filter_all _x =>
    ((¡path.cd).cyclic_mixG (card_le_four {i})).trans ¡(h.shot.single j₀ i))

theorem w_mem (k : ℕ) : Ev (∀ i l, (Cyclic P k).mem (w i l)) :=
  eventually_all.mpr fun i => eventually_all.mpr fun l => (h.w_bound k i l).mem

include j in
theorem room (k : ℕ) : Ev (Room γ P k s u) :=
  filter_all _i => ¡h.center ▸ ¡((h.march j).room k)

include j in
theorem u_mem (k : ℕ) : Ev ((Cyclic P k).mem u) :=
  filter_all _i => ¡h.center ▸ (¡(h.shot.grows j k).cd).mem

variable [Zoom.Early]

theorem march_affine : March γ P s (dirs j) (affine u w) :=
  h.march_of j (.of_forall (affine_zero u w)) fun k =>
    let a := h.shot.grows j k
    (Grows.const a.strong a.space h.std_u (h.u_mem j k)).add
      (grows_incident a.strong a.space (h.w_bound k) j)

theorem slot_affine_chamber (i) :
    Ev (mixMap₂ (dirs j) (affine u w) 0 {i} = w i (j i)) :=
  filter_all _x =>
    ((¡((h.march_affine j).runs 0).cd).cyclic_mixG (card_le_four _)).symm.trans
      (slot_affine cyclic_strong ¡(h.u_mem j 0) ¡(h.w_mem 0) j i)

omit h [Zoom] [Zoom.Early] in
theorem mix_chamber_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Fin 4 → Space m} {f g : Space m → Ground E} {S : Finset (Fin 4)}
    (e : f =ᶠ[𝓝 0] g) : mixMap₂ v f 0 S = mixMap₂ v g 0 S := by
  funext t x
  exact mixD_congr (e.fun_comp (fun z => z t x))

variable [ClipAPI]

omit [Zoom.Early] in
theorem slot_F (S) :
    Ev (mixMap₂ (dirs j) (fun a => (scene s).F (G a)) 0 S =
      mixMap₂ (dirs j) (fun a => (clip γ).eval (scene s) (G a)) 0 S) :=
  ((h.march j).near 0).mono fun e => mix_chamber_congr (e.mono fun _ h => h.eval.symm)

section Source

omit [Zoom.Early] in
theorem slot_F_singleton [Taylor.API] (i) :
    Ev (mixMap₂ (dirs j) (fun a => (scene s).F (G a)) 0 {i} =
      (clip γ).deval (scene s) u (w i (j i))) := by
  filter_upwards [h.room j 0, h.slot_F j {i}, h.shot.single j i, h.center, (h.shot.grows j 3).cd]
    with _ room e single center cd
  have mix := Taylor.API.mix_wave γ (room.shape (by norm_num)) room.periodic
  rw [e, mix.singleton ((cd.cyclic_Iso le_rfl).of_le (by decide)), single, center]

theorem source [Taylor.API] (hc : Ev (resid s u = 0)) :
    Small (dirs j) P (fun a => resid s (G a)) := by
  apply (h.march j).runs_F.small_mask χ_mask (h.march j).pos
    (filter_all _i => (¡h.center).symm ▸ ¡hc)
    (fun z => 0.1275 < depth z)
  · intro z hz
    have hz' : depth z < 0.12755 :=
      lt_of_le_of_lt (not_lt.mp hz) (by norm_num)
    exact (depth_lt hz').mono fun _ hy => χ_lo hy.le
  · intro S hs k z hz
    rcases (show 1 ≤ S.card from hs.card_pos).eq_or_lt with hs | hs
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs.symm
      exact (Fleck.tiny (h.quiet i (j i) k z hz)).congr
        ((h.slot_F_singleton j i).mono fun e => by rw [e])
    · refine Fleck.of_cyclic (P := P) ?_ z
      exact (h.shot.higher j S hs (k+1)).congr ((h.slot_F j S).mono fun e => e.symm)

end Source

section Boundary

omit h [Zoom] [Zoom.Early] [ClipAPI] in
theorem affine_agree {u : U} {w : BeamList m U} {j : Fin 4 → Fin m} {i}
    {z : V 4} (e : (w i (j i)).uncurry =ᶠ[𝓝 z] 0) (a) :
    (affine u w a).uncurry =ᶠ[𝓝 z] (affine u w (muteLeg j i a)).uncurry := by
  filter_upwards [e] with y ey
  rw [affine, incident_agree (j := j) (i := i) w a]
  change u.uncurry y + ((incident w (muteLeg j i a)).uncurry y +
    a i (j i) • (w i (j i)).uncurry y) = _
  rw [ey, Pi.zero_apply, smul_zero, add_zero]
  rfl

omit h [Zoom] [Zoom.Early] [ClipAPI] in
theorem slot_C_vanish {P : ℝ} {u : U} {w : BeamList m U} {s : Ha.Setup}
    {j : Fin 4 → Fin m} {i} {z : V 4}
    (hr : s.RightE 4 P)
    (hc : (Cyclic P 0).CdAt 4 (fun a => (scene s).C (affine u w a)) 0)
    (hz : depth z < 0.138) (e : (w i (j i)).uncurry =ᶠ[𝓝 z] 0)
    {S : Finset (Fin 4)} (hi : i ∈ S) :
    Ground.uncurry (mixMap₂ (dirs j) (fun a => (scene s).C (affine u w a)) 0 S) z = 0 :=
  mixD_vanish (hc.cyclic_contDiffAt (z 0) (sp z)) hi (.of_forall fun a =>
    Cfull_local hr _ hz (affine_agree e a))

theorem slot_C_high [Taylor.API] (S : Finset (Fin 4)) (hS : 1 < S.card) :
    Ev (∀ z, depth z < 0.131 →
      Ground.uncurry (mixMap₂ (dirs j) (fun a => (scene s).C (affine u w a)) 0 S) z = 0) := by
  obtain ⟨i, hi, i', hi', hne⟩ := Finset.one_lt_card.mp hS
  filter_upwards [h.launch.disjoint_c hne (j i) (j i'), h.room j 0,
    ((h.march_affine j).runs_C 0).cd] with _ dis room cd z hz
  have hz' := lt_trans hz (by norm_num : (0.131 : ℝ) < 0.138)
  exact (dis z hz).elim (fun e => slot_C_vanish room.right cd hz' e hi)
    (fun e => slot_C_vanish room.right cd hz' e hi')

theorem slot_C_singleton [Taylor.API] (i) :
    Ev (∀ z, depth z < 0.131 →
      Ground.uncurry (mixMap₂ (dirs j) (fun a => (scene s).C (affine u w a)) 0 {i}) z =
        ((clip γ).dlocalC (scene s) u (w i (j i))).uncurry z) := by
  have m₀ := h.march_affine j
  filter_upwards [m₀.near 0, m₀.room 0, (m₀.runs 3).cd, h.slot_affine_chamber j i]
    with _ e room cd single z hz
  have mix := Taylor.API.mix_gauge γ (room.shape (by norm_num)) room.periodic
  have e' : (fun a => (scene s).C (affine u w a)) =ᶠ[𝓝 0]
      (fun a => (clip γ).Cfull (scene s) (affine u w a)) :=
    e.mono fun _ h => h.C.symm
  rw [mix_chamber_congr e',
      mix.singleton ((cd.cyclic_Iso le_rfl).of_le (by decide)), single, affine_zero]
  exact dCfull_low room.right _ _ _ (lt_trans hz (by norm_num))

theorem boundary [Taylor.API] :
    Small (dirs j) P (response s u w) := by
  have m₀ := h.march_affine j
  apply m₀.runs_C.small_mask μ_mask m₀.pos
    (m₀.gauge.mono fun h => (congrArg (cut μ) h).trans cut_zero)
    (fun z => depth z ∈ Ioo 0.1275 0.131)
  · intro z hz
    rcases not_and_or.mp hz with hz|hz
    · have hz' : depth z < 0.12755 := lt_of_le_of_lt (not_lt.mp hz) (by norm_num)
      exact (depth_lt hz').mono fun _ hy =>
        (μ_lo (le_trans hy.le (by norm_num))).trans (χ_lo hy.le)
    · have hz' : 0.1305 < depth z := lt_of_lt_of_le (by norm_num) (not_lt.mp hz)
      exact (lt_depth hz').mono fun _ hy => μ_hi hy.le
  · intro S hs k z hz
    rcases (show 1 ≤ S.card from hs.card_pos).eq_or_lt with hs | hs
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs.symm
      apply (Fleck.tiny (h.launch.constraint i (j i) k z hz)).jnorm_congr
      filter_upwards [h.slot_C_singleton j i, hz] with _ e hz
      exact (depth_lt hz.2).mono e
    · apply Fleck.jnorm_zero
      filter_upwards [h.slot_C_high j S hs, hz] with _ e hz
      exact (depth_lt hz.2).mono e

end Boundary

omit [Zoom.Early] [ClipAPI] in
theorem exterior :
    Ev (∀ᶠ a in 𝓝 0, ∀ y, depth y < 0.130 →
      (G a).uncurry y = (affine u w a).uncurry y) :=
  h.shot.exterior.mono fun h => h.mono fun _ ha y hy =>
    (sub_eq_iff_eq_add'.mp (sub_eq_zero.mp (ha (y 0) (sp y) hy)))

theorem trace [Taylor.API] (hc : Ev (resid s u = 0)) :
    Trace γ P s (dirs j) G (response s u w) := by
  refine ⟨h.march j, h.source j hc, h.boundary j, ?_⟩
  filter_upwards [h.exterior, h.room j 0] with _ e room
  filter_upwards [e] with a ea y hy
  rw [response, joint, cut_uncurry, cut_uncurry, μ_lo hy.le]
  exact congrArg (_ • ·)
    (Cfull_local room.right _ (lt_trans hy (by norm_num)) ((depth_lt hy).mono ea))

end Probe

end

/-!
## Physical patch
-/

def trial (g : Tensor) (r : BeamList m Tensor) (G : Space m → U) (a : Space m) :=
  dress (G a) (affine g r a)

section Delete

variable {g : Tensor} {r : BeamList m Tensor} {u : U} {w : BeamList m U}
  {G : Space m → U} {j : Fin 4 → Fin m} {i : Fin 4} {x y : V 4}

theorem affine_mute (h : r i (j i) x = 0) (a : Space m) :
    affine g r a x = affine g r (muteLeg j i a) x := by
  rw [affine, incident_agree (j := j) (i := i) r a]
  simp only [Pi.add_apply, Pi.smul_apply, h, smul_zero, add_zero]
  rfl

def muted (g : Tensor) (r : BeamList m Tensor) (G : Space m → U) (x : V 4)
    (j : Fin 4 → Fin m) (i : Fin 4) : Prop :=
  ∀ᶠ a in 𝓝 0, trial g r G a =ᶠ[𝓝 x] trial g r G (muteLeg j i a)

theorem mute_far (hx : x ∈ outside 0.1277) (h : r i (j i) =ᶠ[𝓝 x] 0) :
    muted g r G x j i := by
  filter_upwards with a
  filter_upwards [h, (outside_open (by norm_num) (by norm_num)).eventually_mem hx]
    with z hz he
  rw [trial, trial, dress_lo he, dress_lo he]
  exact affine_mute hz a

theorem depth_low (h : radF (sp y) ∈ Ioo 0.1275 0.128) :
    depth y < 0.130 := by
  rw [depth, torRadF_eq (mem_cube_of_radF (le_trans (by norm_num) h.1.le))]
  exact lt_trans h.2 (by norm_num)

theorem mute_patch
    (he : ∀ᶠ a in 𝓝 0, ∀ z, depth z < 0.130 →
      (G a).uncurry z = (affine u w a).uncurry z)
    (hm : ∀ z, radF (sp z) ∈ Ioo 0.1275 0.128 → dmet u (w i (j i)) z = geP (r i (j i)) z)
    (hy : radF (sp y) ∈ Ioo 0.1275 0.128)
    (h : (w i (j i)).uncurry =ᶠ[𝓝 y] 0) :
    muted g r G (ofF y) j i := by
  have ht : Tendsto (muteLeg j i) (𝓝 0) (𝓝 0) := by
    simpa using (muteLeg j i).continuous.tendsto 0
  have hl : Tendsto toF (𝓝 (ofF y)) (𝓝 y) := by
    simpa using (contDiffAt_toF (ofF_mem y)).continuousAt.tendsto
  filter_upwards [he, ht.eventually he] with a ha ha'
  filter_upwards [hl.eventually h, hl.eventually (Probe.affine_agree (u := u) h a),
    hl.eventually ((continuous_radF.comp continuous_sp).continuousAt.eventually
      (isOpen_Ioo.eventually_mem hy)), isOpen_domD.eventually_mem (ofF_mem y)]
    with x hv e lo dom
  rw [← ofF_toF dom]
  apply dress_congr
  · rw [ha _ (depth_low lo), ha' _ (depth_low lo)]
    exact e
  · exact affine_mute (match_zero (hm _ lo) hv) a

theorem muted.vanish {S : Finset (Fin 4)} (h : muted g r G x j i)
    (hi : i ∈ S) (hc : ContDiffAt ℝ (4:ℕ) (fun a => grav (trial g r G a) x) 0) :
    mixMap (dirs j) (grav ∘ trial g r G) 0 S x = 0 :=
  mixD_vanish hc hi (h.mono fun _ he => grav_local he)

end Delete

theorem full_zero {g : Tensor} (h : Vac 2 g) : grav g = 0 :=
  h.eq_zero_two (by rw [grav, puncture_at_zero])

section Estimates
variable [Zoom]
  {p : Hy ℕ} {k : ℕ} {x : Hy (V 4)} {S : Finset (Fin 4)} {f g : Hy Tensor}

theorem Fleck.c_germ (h : Fleck S (cnorm k g x))
    (e : Ev (f =ᶠ[𝓝 x] g)) :
    Fleck S (cnorm k f x) :=
  h.congr (e.mono fun h => cnorm_congr h.symm)

theorem Fleck.physical (h : Error (Phys p k) S f) (hx : Ev (x ≠ 0)) :
    Fleck S (cnorm k f x) :=
  .of_error h (hx.mono fun hx _ h => h.2.bound hx) (.of_forall (cnorm_nonneg ..))

theorem physical_errs {T : Hy (Space m → Tensor)} {v : Fin 4 → Space m}
    (sp : Std 2 (Phys p k)) (hc : Ev ((Phys p k).CdAt 4 T 0)) (hz : Ev (T 0 = 0))
    (h : ∀ S, S.Nonempty → ∀ x : Hy (V 4), Ev (x ≠ 0) → Fleck S (cnorm k (mixMap v T 0 S) x)) :
    Errs v (Phys p k) T := by
  refine ⟨hc, sp, hz, fun S => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hs
  · refine (Error.zero (.of_forall phys_strong.valid)).congr ?_
    exact filter_all _i => ((¡hc).mixG_empty.trans ¡hz).symm
  refine error_detect (· ≠ 0) (cnorm k (mixMap v T 0 S)) ?_ (h S hs)
  filter_upwards [hc] with _ hc r hr h
  rw [← hc.phys_mixG (card_le_four S)] at h
  obtain ⟨_, e, b⟩ := hc.strong.mixG_mem (v := v) (f := T) (x := 0) (s := S)
  exact ⟨e, b.isCd, hr, h _⟩

theorem paired [Early] {E F L : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [AddCommGroup L] [Module ℝ L]
    {s : Hy (Gauge (E × F))} {t : Hy (Gauge L)} {v : Fin 4 → Space m}
    {a : Hy (Space m → E)} {b : Hy (Space m → F)} (D : E → F → L)
    (ha : Grows v s (fun x => (a x, b x))) (ht : Ev t.Strong) (st : Std 2 t)
    (hd : Ev (s.SmoothNear t 5 (fun q => D q.1 q.2) (a 0, b 0))) :
    Grows v t (fun x => D (a x) (b x)) :=
  ha.through ht st (Std.const (fun q => D q.1 q.2)) hd

end Estimates

namespace Probe

variable [Zoom] {p γ : Hy ℕ} {P : Hy ℝ} {g : Hy Tensor} {s : Hy Ha.Setup} {u : Hy U}
  {G : Hy (Space m → U)} {w : Hy (BeamList m U)} {r : Hy (BeamList m Tensor)}
  (h : Probe p γ P g s u G w r) (j : Fin 4 → Fin m)

include h

local notation "T" => trial g r G
local notation "R" => (grav ∘ T)

theorem std_phys (k : ℕ) : Std 2 (Phys p k) := h.std_p.map (fun p => Phys p k)

theorem at_center : Ev (T 0 = g) := by
  filter_upwards [h.matching, h.center] with _ hm he
  rw [trial, he, affine_zero]
  exact dress_center hm

theorem vacuum : Ev (grav g = 0) := h.vac.mono fun h => full_zero h

theorem good_trial : Ev (Good (T 0)) :=
  filter_all _i => (¡h.at_center).symm ▸ ¡h.good

variable [Early]

theorem phys_affine (k : ℕ) : Grows (dirs j) (Phys p k) (affine g r) :=
  (Grows.const (.of_forall phys_strong) (h.std_phys k) h.std_g (h.mem k)).add
    (grows_incident (.of_forall phys_strong) (h.std_phys k) (fun i l => h.launch.bound i l k) j)

theorem grows (k : ℕ) : Grows (dirs j) (Phys p k) T := by
  have a := (h.shot.grows j (k+1)).prodMk (h.phys_affine j k)
  unfold trial
  refine paired dress a (.of_forall phys_strong) (h.std_phys k) ?_
  filter_upwards [a.cd, h.shift, h.pos] with _ h he hp
  rw [he] at h ⊢
  exact dress_smooth hp h.mem

include j in
theorem grav_cd (k : ℕ) : Ev ((Phys p k).CdAt 4 R 0) :=
  filter_all _i => (gravity_slots ¡h.pos ¡(h.grows j (k+2)).cd ¡h.good_trial).1

/-! ## Exterior slots -/

theorem aff_single (i : Fin 4) :
    Ev (mixMap (dirs j) (affine g r) 0 {i} = r i (j i)) := by
  have hm : Ev (∀ i l, (Phys p 0).mem (r i l)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun l => (h.launch.bound i l 0).mem
  filter_upwards [hm, h.mem 0, (h.phys_affine j 0).cd] with _ hm hc hd
  rw [← hd.phys_mixG (card_le_four _)]
  exact slot_affine phys_strong hc hm j i

theorem t_single (i : Fin 4) :
    Ev (EqOn (mixMap (dirs j) T 0 {i}) (r i (j i)) (outside 0.128)) := by
  filter_upwards [h.aff_single j i, (h.phys_affine j 0).cd,
    h.shot.single j i, (h.shot.grows j 0).cd, h.launch.matching i (j i), h.center]
    with _ ea ca ew cw hm e x hx
  exact dress_singleton
    (fun _ => (cw.cyclic_contDiffAt _ _).differentiableAt (by decide))
    (fun _ => (ca.phys_contDiffAt _).differentiableAt (by decide))
    ew ea (fun y hy => by rw [e]; exact hm y hy) hx

theorem r_single (i : Fin 4) :
    Ev (EqOn (mixMap (dirs j) R 0 {i}) (gravLin g (r i (j i))) (outside 0.128)) := by
  filter_upwards [h.t_single j i, h.pos, (h.grows j (0+2)).cd, h.good_trial, h.at_center]
    with _ e hp cd hg ec x hx
  rw [(gravity_slots hp cd hg).2, ec]
  exact gravLin_local (((outside_open (by norm_num) (by norm_num)).eventually_mem hx).mono
    fun _ h => e h)

theorem r_higher {S : Finset (Fin 4)} (hS : 1 < S.card) :
    Ev (EqOn (mixMap (dirs j) R 0 S) 0 (outside 0.128)) := by
  obtain ⟨i, hi, i', hi', hne⟩ := Finset.one_lt_card.mp hS
  filter_upwards [h.exterior, h.launch.matching i (j i), h.launch.matching i' (j i'),
    h.launch.disjoint_c hne (j i) (j i'), h.launch.disjoint_h hne (j i) (j i'),
    h.grav_cd j 0] with _ he hi₁ hi₂ dc dh cd x hx
  suffices muted g r G x j i ∨ muted g r G x j i' from
    this.elim (fun h => h.vanish hi (cd.phys_contDiffAt x))
      (fun h => h.vanish hi' (cd.phys_contDiffAt x))
  rcases either_side (c := 0.1277) hx.1 with ho | ⟨y, rfl, hy⟩
  · exact (dh x hx).imp (mute_far ho) (mute_far ho)
  have hup := hx.2 (ofF_mem y)
  rw [toF_ofF] at hup
  have hy' : radF (sp y) ∈ Ioo 0.1275 0.128 := ⟨lt_of_lt_of_le (by norm_num) hy, hup⟩
  exact (dc y (lt_trans (depth_low hy') (by norm_num))).imp
    (mute_patch he hi₁ hy') (mute_patch he hi₂ hy')

theorem far {S : Finset (Fin 4)} (hs : S.Nonempty) (k : ℕ)
    {x : Hy (V 4)} (hx : Ev (x ∈ outside 0.128)) :
    Fleck S (cnorm k (mixMap (dirs j) R 0 S) x) := by
  have ho : IsOpen (outside 0.128) := outside_open (by norm_num) (by norm_num)
  rcases (show 1 ≤ S.card from hs.card_pos).eq_or_lt with he|he
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp he.symm
    refine (Fleck.tiny (h.launch.gravity i (j i) k x hx)).c_germ ?_
    filter_upwards [h.r_single j i, hx] with _ e hx
    exact (ho.eventually_mem hx).mono fun _ h => e h
  · have hz : Fleck S (cnorm k (0 : Tensor) x) :=
      Fleck.zero.congr (.of_forall cnorm_zero_fun.symm)
    refine hz.c_germ ?_
    filter_upwards [h.r_higher j he, hx] with _ e hx
    exact (ho.eventually_mem hx).mono fun _ h => e h

/-! ## Interior -/

variable [ClipAPI] [WardAPI] [CovarianceAPI] [Taylor.API]

theorem traced :
    Trace γ P s (dirs j) G (response s u w) := by
  apply h.trace j
  filter_upwards [h.room j 0, h.good, h.mem 2, h.vacuum, h.matching, h.gauge]
    with _ room good hc hv hm hg
  exact room.resid_zero good (phys_cd hc) hv hm hg

local notation "S₀" => fun a => exportStress (stress s (G a))

theorem small (k : ℕ) : Errs (dirs j) (Phys p k) S₀ := by
  have t := h.traced j
  refine (t.small_stress t.source t.small_joint (k+1)).through (.of_forall phys_strong)
    (h.std_phys k) (Std.const exportStress) ?_ (.of_forall export_zero)
  filter_upwards [h.shift, h.pos] with _ e hp
  rw [e]
  exact stress_smooth hp

theorem interior (S : Finset (Fin 4)) (k : ℕ) {x : Hy (V 4)}
    (hx : Ev (x ≠ 0)) (hi : Ev (x ∉ outside 0.128)) :
    Fleck S (cnorm k (mixMap (dirs j) R 0 S) x) := by
  refine (Fleck.physical ((h.small j k).slot S) hx).c_germ ?_
  filter_upwards [(h.small j k).cd, hx, hi, h.good_trial, (h.grows j 2).cd,
    (h.march j).near 0] with _ cd hx hi hg hc hu
  obtain ⟨y, ey, hy⟩ := (either_side hx).resolve_left hi
  rw [← ey, cd.phys_mixG (card_le_four _)]
  exact interior_mix _ _ hg hc hu (fun _ _ h => dress_hi h) hy

/-! ## Retraction -/

theorem grav_small (k : ℕ) : Errs (dirs j) (Phys p k) R := by
  refine physical_errs (h.std_phys k) (h.grav_cd j k)
    (filter_all _i => (congrArg grav ¡h.at_center).trans ¡h.vacuum) ?_
  intro S hs x hx
  by_cases hi : Ev (x ∈ outside 0.128)
  · exact h.far j hs k hi
  exact h.interior j S k hx (ev_not.mpr hi)

theorem retract {d k : ℕ} {proj : Hy (Tensor → Tensor)}
    {fake : Hy (Tensor × Tensor → Tensor)} (hd : 5 ≤ d) (hfake : Std 2 fake)
    (hr : Ev (∀ᶠ g' in (Phys p k).around g, Retracts 2 p d k proj fake g')) :
    Errs (dirs j) (Phys p (k - loss d)) (fun a => proj (T a) - T a) := by
  have hs : Ev (∀ᶠ g' in (Phys p k).around (T 0), Retracts 2 p d k proj fake g') :=
    filter_all _i => by rw [¡h.at_center]; exact ¡hr
  refine ((h.grows j k).errs_through_zero (h.grav_small j (k-2))
    (.of_forall phys_strong) (h.std_phys _) hfake ?_
    (hs.mono fun h => h.mono fun _ r => r.fake_zero)).congr ?_
  · exact hs.mono fun h => (phys_strong.valid.around_self h).fake_smooth.of_le hd
  · filter_upwards [hs, (h.grows j k).cd, h.grav_cd j 0] with _ r cd cv
    filter_upwards [cd.tendsto.around.eventually r, cv.around] with a ha va
    rw [ha.fake_eq (phys_cd va) (by rw [Function.comp_apply, sub_self]; exact Cap.zero),
      add_sub_cancel_left]

theorem repaired :
    Repaired p P g s G r T (fun a => joint s (G a)) where
  constraint := .of_forall (by
    intro _ a t x hx
    change χ (torRadF x) • _ = _
    rw [χ_hi (le_trans (by norm_num) hx), one_smul])
  errs j := (h.traced j).small_joint
  center := h.at_center
  grows j := h.grows j
  inside := .of_forall (fun _ _ hy => dress_hi (le_trans (by norm_num) hy))
  outside := .of_forall (fun _ _ hx => dress_lo
    ⟨hx.1, fun h => lt_trans (hx.2 h) (by norm_num)⟩)
  retract j := h.retract j

public theorem repair : ∃ t J, Repaired p P g s G r t J :=
  ⟨_, _, h.repaired⟩

end Probe

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.McRepair
