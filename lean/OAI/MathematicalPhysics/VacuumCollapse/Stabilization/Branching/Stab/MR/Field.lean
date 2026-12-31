module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.MR.Plot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.MR

open scoped Names

open_stabilization_methods

/-!
# Meter regularity for the decoded metric; detuning API

We develop preservation of the secant calculus on decoding. The key
point is **stability** on varying scenes close to a reference, not
mere smoothness about the reference.

Applications here to detuning, measured also on a weak footprint (as
needed e.g. through the laser). We use a fixed regularity threshold,
100 on this footprint, allowing excess throughout.

* `Clean` and `Approach` for local regularity and convergence.
* `Stable` methods for decoded observations.
* `Licensed` setting for detuning `readD` and its variation `diffD`.
* `IsoAPI`, `RackBox`: cut points for approach from isotropic
  estimates and for cube estimates of detuning.

See Hb, Ha (and related arguments through stabilization).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.MR

open _root_.Set _root_.Filter SmoothBranching.Bichar Branching.EAlg SmoothBranching.EAlg SmoothBranching.Gear Ha SmoothBranching.Ultra
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "Field" => Ground (Ten ℝ)

variable {ι : Type} {l : Filter ι} {n m : ℕ} {U V' : Set (V 4)}

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Clean (n : ℕ) (U : Set (V 4)) (u : Ground E) : Prop :=
  ∀ x ∈ U, ContDiffAt ℝ n u.uncurry x

def Approach (n : ℕ) (U : Set (V 4)) (l : Filter ι) (ui : ι → Ground E) (u : Ground E) :=
  ∀ x ∈ U, TendsCAt n l (fun i => (ui i).uncurry) u.uncurry x

variable {ui vi : ι → Ground E} {u v : Ground E}

theorem Clean.of_le (h : Clean n U u) (hle : m ≤ n) : Clean m U u :=
  fun x hx => (h x hx).of_le (Nat.cast_le.mpr hle)

theorem Clean.mono (h : Clean n U u) (hsub : V' ⊆ U) : Clean n V' u :=
  fun _ hx => h _ (hsub hx)

theorem clean_univ : Clean n univ u ↔ u.Class n univ :=
  ⟨fun h _ _ _ => h _ trivial, fun h _ _ => h.at trivial⟩

theorem Approach.clean (h : Approach n U l ui u) : Clean n U u :=
  fun x hx => (h x hx).contDiffAt

theorem Clean.approach (h : Clean n U u) : Approach n U l (fun _ => u) u :=
  fun x hx => (h x hx).tendsCAt

namespace Approach

theorem mono (h : Approach n U l ui u) (hsub : V' ⊆ U) : Approach n V' l ui u :=
  fun _ hx => h _ (hsub hx)

theorem of_le (h : Approach n U l ui u) (hle : m ≤ n) : Approach m U l ui u :=
  fun x hx => (h x hx).of_le (Nat.cast_le.mpr hle)

theorem congr (h : Approach n U l ui u) (he : ui =ᶠ[l] vi) : Approach n U l vi u := by
  intro x hx
  refine (h x hx).congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually he] with y hy using congrArg
    (fun u => Ground.uncurry u y.2) hy

theorem zero : Approach n U l (fun _ => 0) (0 : Ground E) :=
  fun _ _ => contDiffAt_const.tendsCAt

theorem add (hu : Approach n U l ui u) (hv : Approach n U l vi v) :
    Approach n U l (fun i => ui i + vi i) (u+v) :=
  fun x hx => (hu x hx).add (hv x hx)

theorem sub (hu : Approach n U l ui u) (hv : Approach n U l vi v) :
    Approach n U l (fun i => ui i - vi i) (u-v) :=
  fun x hx => (hu x hx).sub (hv x hx)

theorem smul (hu : Approach n U l ui u) {a : ι → ℝ} {b : ℝ}
    (ha : Tendsto a l (𝓝 b)) :
    Approach n U l (fun i => a i • ui i) (b • u) :=
  fun x hx => (tendsCAt_const ha).smul (hu x hx)

theorem periodic [l.NeBot] (hu : Approach n univ l ui u) {P : ℝ}
    (hp : ∀ᶠ i in l, Function.Periodic (ui i) P) :
    Function.Periodic u P := by
  intro t
  funext x
  have ht (s : ℝ) : Tendsto (fun i => ui i s x) l (𝓝 (u s x)) := by
    simpa using (hu (tx s x) trivial).tendsto_apply tendsto_const_nhds
  exact tendsto_nhds_unique_of_eventuallyEq (ht _) (ht _)
    (hp.mono fun _ h => congrFun (h t) x)

end Approach

theorem clean_zero : Clean n U (0 : Ground E) := fun _ _ => contDiffAt_const

theorem Clean.add (hu : Clean n U u) (hv : Clean n U v) : Clean n U (u + v) :=
  fun x hx => (hu x hx).add (hv x hx)

theorem Clean.smul (hu : Clean n U u) (a : ℝ) : Clean n U (a • u) :=
  fun x hx => contDiffAt_const.smul (hu x hx)

end

open SmoothBranching.Ground (Iso)

/-- Isotropic estimates imply approach (compactness, with
a conservative loss of two derivatives). -/
class IsoAPI : Prop where
  clean_on {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {u : Ground E} {T : Set ℝ} {k n : ℕ} (hk : n + 2 ≤ k) (h : (Iso k T).mem u) :
      Clean n {x | T ∈ 𝓝 (x 0)} u
  exists_local {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {ui : Hy (Ground E)} {U : Set (V 4)} {k n : ℕ} (hk : n + 2 ≤ k)
      (h : ∀ x ∈ U, ∃ T ∈ 𝓝 (x 0), ui ≲g[Iso k T] 1) :
      ∃ u, Approach n U uf @ui u
  small_local {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {ui : Hy (Ground E)} {u : Ground E} {U : Set (V 4)} {k n : ℕ} (hk : n + 2 ≤ k)
      (hu : Clean n U u) (h : ∀ x ∈ U, ∃ T ∈ 𝓝 (x 0), ui - u ≺₀g[Iso k T] 1) :
      Approach n U uf @ui u

namespace IsoAPI

variable [IsoAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ui : Hy (Ground E)} {u : Ground E} {k : ℕ}

theorem clean (hk : n + 2 ≤ k) (h : (Iso k univ).mem u) : Clean n univ u :=
  fun _ _ => clean_on hk h _ univ_mem

theorem exists_approach (hk : n + 2 ≤ k) (h : ui ≲g[Iso k univ] 1) :
    ∃ u, Approach n univ uf @ui u :=
  exists_local hk fun _ _ => ⟨univ, univ_mem, h⟩

theorem small_approach (hk : n + 2 ≤ k) (hu : Clean n U u)
    (h : ui - u ≺₀g[Iso k univ] 1) : Approach n U uf @ui u :=
  small_local hk hu fun _ _ => ⟨univ, univ_mem, h⟩

/-- Global pointwise convergence and an isotropic bound suffice. -/
theorem of_pointwise (hk : n + 2 ≤ k) (h : ui ≲g[Iso k univ] 1)
    (hp : ∀ t x, Near (𝓝 (u t x)) (ui t x)) : Approach n univ uf @ui u := by
  obtain ⟨v, hv⟩ := exists_approach hk h
  have e : u = v := by
    funext t x
    refine tendsto_nhds_unique (hp t x) ?_
    simpa using (hv (tx t x) trivial).tendsto_apply tendsto_const_nhds
  exact e ▸ hv

end IsoAPI

/-! ## Decoding -/

variable {u v : Field} {ui vi : ι → Field} {P : ℝ}

open EAlg.Reduced (decode decode_sym decode_cd fderiv_decode)

theorem symm_met (u : Field) (x : V 4) : (met u x).IsSymm := decode_sym _

theorem dmet_apply (u v : Field) (x : V 4) :
    dmet u v x = fderiv ℝ decode (u.uncurry x) (v.uncurry x) := rfl

theorem symm_dmet (u v : Field) (x : V 4) : (dmet u v x).IsSymm := by
  rw [dmet_apply, fderiv_decode]
  exact (isSymm_mat _).smul _

private theorem periodic_uncurry (hu : Function.Periodic u P) :
    Function.Periodic u.uncurry (tx P 0) := by
  intro x
  have he : sp (x + tx P 0) = sp x := by ext; simp [sp]
  simp [Ground.uncurry, hu _, he]

theorem periodic_met (hu : Function.Periodic u P) :
    Function.Periodic (met u) (tx P 0) :=
  fun x => congrArg decode (periodic_uncurry hu x)

theorem periodic_dmet (hu : Function.Periodic u P) (hv : Function.Periodic v P) :
    Function.Periodic (dmet u v) (tx P 0) := by
  intro x
  rw [dmet_apply, dmet_apply, periodic_uncurry hu, periodic_uncurry hv]

theorem decode_smooth : ContDiff ℝ n decode :=
  contDiff_iff_contDiffAt.mpr fun _ => decode_cd contDiffAt_id

private theorem fderiv_decode_smooth : ContDiff ℝ n (fderiv ℝ decode) :=
  (decode_smooth (n := n+1)).fderiv_right (by simp)

theorem Clean.met_form (hu : Clean n U u) (hp : Function.Periodic u P) :
    Form n U P (met u) where
  cd x hx := decode_cd (hu x hx)
  symm _ _ := .of_forall fun _ => symm_met ..
  periodic := periodic_met hp

theorem Clean.dmet_form (hu : Clean n U u) (hv : Clean n U v)
    (hp : Function.Periodic u P) (hq : Function.Periodic v P) :
    Form n U P (dmet u v) where
  cd x hx := (fderiv_decode_smooth.contDiffAt.comp x (hu x hx)).clm_apply (hv x hx)
  symm _ _ := .of_forall fun _ => symm_dmet ..
  periodic := periodic_dmet hp hq

theorem Approach.tends_met (hu : Approach n U l ui u) (x : V 4) (hx : x ∈ U) :
    TendsCAt n l (fun i => met (ui i)) (met u) x :=
  (hu x hx).post decode_smooth.contDiffAt

/-- Use with `Stable.tendsto`. -/
theorem Approach.moving (hu : Approach n U l ui u)
    (hp : Function.Periodic u P) (hi : ∀ᶠ i in l, Function.Periodic (ui i) P) :
    Moving n U P l (fun i => met (ui i)) (met u) where
  base := hu.clean.met_form hp
  tends := hu.tends_met
  symm _ _ := .of_forall fun _ => symm_met ..
  periodic := hi.mono fun _ h => periodic_met h

/-- Use also with `Stable.tendsto_tangent`. -/
theorem Approach.moving_d (hu : Approach n U l ui u) (hv : Approach n U l vi v)
    (hp : Function.Periodic u P) (hq : Function.Periodic v P)
    (hi : ∀ᶠ i in l, Function.Periodic (ui i) P) (hj : ∀ᶠ i in l, Function.Periodic (vi i) P) :
    Moving n U P l (fun i => dmet (ui i) (vi i)) (dmet u v) where
  base := hu.clean.dmet_form hv.clean hp hq
  tends x hx := ((hu x hx).post fderiv_decode_smooth.contDiffAt).clm_apply (hv x hx)
  symm _ _ := .of_forall fun _ => symm_dmet ..
  periodic := (hi.and hj).mono fun _ h => periodic_dmet h.1 h.2

/-- Use also with `Stable.secant`. -/
theorem Approach.moving_secant {ui' : ι → Field} {c : ι → ℝ}
    (hu : Approach n U l ui u) (hu' : Approach n U l ui' u)
    (hv : Approach n U l (fun i => c i • (ui' i - ui i)) v)
    (hp : Function.Periodic u P) (hq : Function.Periodic v P)
    (hi : ∀ᶠ i in l, Function.Periodic (ui i) P) (hi' : ∀ᶠ i in l, Function.Periodic (ui' i) P) :
    Moving n U P l (fun i => c i • (met (ui' i) - met (ui i))) (dmet u v) where
  base := hu.clean.dmet_form hv.clean hp hq
  tends x hx := (hu x hx).smul_sub_post (hu' x hx) (hv x hx)
    (decode_smooth (n := n+1)).contDiffAt.tendsCAt (by simp) (by simp)
  symm _ _ := .of_forall fun y =>
    ((symm_met (ui' y.1) y.2).sub (symm_met (ui y.1) y.2)).smul (c y.1)
  periodic := (hi.and hi').mono fun i h => ((periodic_met h.2).sub (periodic_met h.1)).smul (c i)

theorem zero_period (u : Field) : Function.Periodic u 0 := by intro x; rw [add_zero]

theorem ev_zero_period : ∀ᶠ i in l, Function.Periodic (ui i) 0 :=
  .of_forall fun _ => zero_period _

section

variable {K Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Set K}
  {F : Met → (K → ℝ) → Y} {f : ι → Met → (K → ℝ) → Y}
  {k d : K → ℝ} {ki di : ι → K → ℝ}

theorem Stable.decoded_linear (h : Stable n U P A F (met u) k l f)
    {w : Field} (hu : Clean n U u) (hv : Clean n U v) (hw : Clean n U w)
    (pu : Function.Periodic u P) (pv : Function.Periodic v P) (pw : Function.Periodic w P)
    (d e : K → ℝ) (a b : ℝ) :
    tangent F (met u) k (dmet u (a • v + b • w)) (a • d + b • e) =
      a • tangent F (met u) k (dmet u v) d + b • tangent F (met u) k (dmet u w) e := by
  rw [map_add, map_smul, map_smul]
  exact h.linear (hu.dmet_form hv pu pv) (hu.dmet_form hw pu pw) d e a b

theorem Stable.decoded_tangent (h : Stable n U P A F (met u) k l f)
    (hu : Approach n U l ui u) (hk : AtKeys A l ki k)
    (hv : Approach n U l vi v) (hd : AtKeys A l di d)
    (pu : Function.Periodic u P) (pv : Function.Periodic v P)
    (pu' : ∀ᶠ i in l, Function.Periodic (ui i) P)
    (pv' : ∀ᶠ i in l, Function.Periodic (vi i) P) :
    Tendsto (fun i => tangent (f i) (met (ui i)) (ki i) (dmet (ui i) (vi i)) (di i))
      l (𝓝 (tangent F (met u) k (dmet u v) d)) :=
  h.tendsto_tangent (hu.moving pu pu') hk (hu.moving_d hv pu pv pu' pv') hd

theorem Stable.decoded_secant (h : Stable n U P A F (met u) k l f)
    {ui' : ι → Field} {ki' : ι → K → ℝ} {c : ι → ℝ}
    (hu : Approach n U l ui u) (hk : AtKeys A l ki k)
    (hu' : Approach n U l ui' u) (hk' : AtKeys A l ki' k)
    (hv : Approach n U l (fun i => c i • (ui' i - ui i)) v)
    (hd : AtKeys A l (fun i => c i • (ki' i - ki i)) d)
    (pu : Function.Periodic u P) (pv : Function.Periodic v P)
    (pi : ∀ᶠ i in l, Function.Periodic (ui i) P)
    (pi' : ∀ᶠ i in l, Function.Periodic (ui' i) P) :
    Tendsto (fun i => c i • (f i (met (ui' i)) (ki' i) - f i (met (ui i)) (ki i)))
      l (𝓝 (tangent F (met u) k (dmet u v) d)) :=
  h.smul_secant (hu.moving pu pi) hk (hu'.moving pu pi') hk'
    (hu.moving_secant hu' hv pu pv pi pi') hd

end

/-! ## Detuning -/

def readD (r : Rack) (u : Field) : r.nodes → ℝ :=
  fun i => r.detune (met u) i

def diffD (r : Rack) (u v : Field) : r.nodes → ℝ :=
  fun i => deriv (fun t : ℝ => r.detune (met u + t • dmet u v) i) 0

structure Licensed (r : Rack) (u : Field) : Prop where
  works : ∀ i ∈ r.nodes, ∃ P, ∃ m ≥ 20, (r.slot i).Works m P
  pass : ∀ i ∈ r.nodes, (r.slot i).pass (met u)
  sliced : ∀ x ∈ r.keep, Sliced (met u x)
  clean : Clean 100 r.keep u

namespace Licensed

variable {r : Rack}

theorem compact (h : Licensed r u) : IsCompact r.keep := by
  refine (Finset.isCompact_biUnion _ ?_)
  intro i hi
  obtain ⟨_, _, _, hw⟩ := h.works i hi
  exact hw.compact

/-- Plot estimate, also used for cube sizes. -/
theorem plot (h : Licensed r u) (a : r.nodes)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {g : X → Met} {gi : ι → X → Met} {x : X}
    (he : g x = met u)
    (hg : ∀ y ∈ r.keep, PlotAt 100 l gi g (x, y)) :
    (∀ᶠ z in l ×ˢ 𝓝 x, (r.slot a).pass (gi z.1 z.2)) ∧
    TendsCAt 20 l (fun i x => r.detune (gi i x) a) (fun x => r.detune (g x) a) x := by
  obtain ⟨_, _, hm, hw⟩ := h.works a a.property
  have hp : (r.slot a).pass (g x) := he ▸ h.pass a a.property
  have hv := (hw.valid hp).chart.pos
  obtain ⟨-, ep, ht⟩ := hw.plot (l := l) hm hp fun y hy =>
    (hg y (mem_iUnion₂.mpr ⟨a, a.property, hy⟩)).of_le (by norm_num)
  have e := ht.chart.step 0 (by rw [norm_zero]; exact hv.le)
  exact ⟨ep, ((tendsCAt_id.prodMk (tendsCAt_const tendsto_const_nhds)).andThen e).fst.fst⟩

theorem stable (h : Licensed r u) (a : r.nodes) :
    Stable 100 r.keep 0 (∅ : Set Unit)
      (fun g _ => r.detune g a) (met u) 0 l (fun _ g _ => r.detune g a) where
  two := by norm_num
  base := h.clean.met_form (zero_period _)
  sliced := h.sliced
  plot he _ hg _ _ _ := ((h.plot a he hg).2).of_le (by norm_num)

/-- Linearity on regular inputs. -/
theorem linear (h : Licensed r u) {w : Field}
    (hv : Clean 100 r.keep v) (hw : Clean 100 r.keep w) (a b : ℝ) :
    diffD r u (a • v + b • w) = a • diffD r u v + b • diffD r u w := by
  funext i
  exact (h.stable (l := (⊥ : Filter Unit)) i).decoded_linear h.clean hv hw
    (zero_period _) (zero_period _) (zero_period _) 0 0 a b

theorem tendsto (h : Licensed r u) (hu : Approach 100 r.keep l ui u) :
    Tendsto (fun i => readD r (ui i)) l (𝓝 (readD r u)) :=
  tendsto_pi_nhds.mpr fun a => (h.stable a).tendsto
    (hu.moving (zero_period _) ev_zero_period) atKeys_const

theorem tendsto_diff (h : Licensed r u)
    (hu : Approach 100 r.keep l ui u) (hv : Approach 100 r.keep l vi v) :
    Tendsto (fun i => diffD r (ui i) (vi i)) l (𝓝 (diffD r u v)) :=
  tendsto_pi_nhds.mpr fun a => (h.stable a).decoded_tangent
    hu atKeys_const hv (atKeys_const (k := 0))
    (zero_period _) (zero_period _) ev_zero_period ev_zero_period

theorem secant (h : Licensed r u) {c : ι → ℝ} {ui' : ι → Field}
    (hu : Approach 100 r.keep l ui u) (hu' : Approach 100 r.keep l ui' u)
    (hv : Approach 100 r.keep l (fun i => c i • (ui' i - ui i)) v) :
    Tendsto (fun i => c i • (readD r (ui' i) - readD r (ui i))) l
      (𝓝 (diffD r u v)) :=
  tendsto_pi_nhds.mpr fun a => (h.stable a).decoded_secant (d := 0)
    hu atKeys_const hu' atKeys_const hv (fun _ ha => ha.elim)
    (zero_period _) (zero_period _) ev_zero_period ev_zero_period

theorem persists (h : Licensed r u) (hu : Approach 100 r.keep l ui u) :
    ∀ᶠ i in l, Licensed r (ui i) := by
  have hp : ∀ᶠ i in l, ∀ a ∈ r.nodes, (r.slot a).pass (met (ui i)) := by
    apply (eventually_all_finite r.nodes.finite_toSet).mpr
    intro a ha
    have p (y) (hy : y ∈ r.keep) :
        PlotAt 100 l (fun i _ => met (ui i)) (fun _ => met u) ((0 : ℝ), y) :=
      plotAt_of_symm (tendsCAt_snd.andThen (hu.tends_met y hy)) (by norm_num)
        (h.sliced y hy) (.of_forall fun _ => symm_met ..) (.of_forall fun _ => symm_met ..)
    exact (tendsto_id.prodMk tendsto_const_nhds).eventually
      (h.plot (g := fun _ => met u) ⟨a, ha⟩ rfl p).1
  have hs : ∀ᶠ i in l, ∀ x ∈ r.keep, Sliced (met (ui i) x) :=
    h.compact.eventually_all fun x hx =>
      (hu.tends_met x hx).tendsto.eventually_sliced (h.sliced x hx)
        (.of_forall fun _ => symm_met ..)
  have hc : ∀ᶠ i in l, Clean 100 r.keep (ui i) :=
    h.compact.eventually_all fun x hx => (hu x hx).eventually_contDiffAt le_rfl (by simp)
  filter_upwards [hp, hs, hc] with i p s c using ⟨h.works, p, s, c⟩

end Licensed

/-- Detuning cube estimates. The budget can in particular be a
polynomial budget; vertices need convergence only on the footprint. -/
class RackBox : Prop where
  box {r : Rack} {u : Field} (h : Licensed r u)
    {B : Budget} {b : Hy Box} (hd : Ev (b.dim ≤ 20))
    {ui : HC Field}
    (hv : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) →
      Approach 100 r.keep uf (fun _ => vertex s ui) u)
    {k : ℕ} (hk : 102 ≤ k)
    (hu : ui ≲g[B, (Iso k univ).box b] 1) :
    b.N (readD r ui) ≲[B] 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.MR
