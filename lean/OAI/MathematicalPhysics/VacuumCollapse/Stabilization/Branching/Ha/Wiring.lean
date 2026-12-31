module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringAct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Feedback operation

Continuing `WiringAct` (Ha2–4).

* Collection (sensor integrals) and linearity.
* Locality of environment contributions, both in space and time.
* Exact time-shift rules.
* Linearity of variations on regular fields; also the first variation
  formula along lines.

Most results are independent of which doctrine we use. The results
for a `Doctrine` (or for the default `orthodox` via `Scene` abbreviations)
are in namespace `Doctrine` or on regularity/timing/period hypotheses.
To consider an allocator variation use simultaneous field variation by zero.

Guide to common use:
* Given agreement of two fields' first jets at probes (footprints in
  the sample window), `Doctrine.signals_congr` identifies the signals.
  `Shape.env_congr` does this for environments on a time-set satisfying
  `Listens`, using `Scene.region` instead of `Scene.probe`. Variants
  `_of_localC` permit change of doctrine.
* `Scene.Periodic` lemmas for shifting: write the field as
  `fun r => u (r + m*P)`. E.g. if varying the allocator input ξ,
  `denvξ_shift` shifts u, v in this form and dxi in slab index.
* For additivity, establish `Doctrine.FeedCont` (continuity of the
  response field through the probes); then use `FeedCont.denvξ_add`,
  `FeedCont.devalξ_add`, etc.
* `Doctrine.ListenOK` (field C¹ and nonlinearity C¹ through probes)
  implies FeedCont and also derivative statements (end of file).
* Some expansion rules, like `Doctrine.dsignalsξ_eq`, are not for
  `simp` (loop via abbreviations); use `rw`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching

open Filter Set SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Micro
open EAlg.Reduced (Param)
open scoped Topology ContDiff ENat Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

variable {E : Type*} {k : ℕ∞} {span P t : ℝ} {n : ℤ} {T : Set ℝ}

/-! ## Sensor integrals -/

abbrev ContNear [TopologicalSpace E] (R : Set (V 4)) (u : Ground E) :=
  ∀ z ∈ R, ContinuousAt u.uncurry z

theorem ContNear.mono [TopologicalSpace E] {R S : Set (V 4)} {u : Ground E}
    (h : ContNear R u) (e : S ⊆ R) : ContNear S u :=
  fun z hz => h z (e hz)

abbrev OneNear [NormedAddCommGroup E] [NormedSpace ℝ E] (R : Set (V 4)) (u : Ground E) :=
  ∀ z ∈ R, ContDiffAt ℝ 1 u.uncurry z

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set (V 4)} {u : Ground E}

theorem OneNear.cont (h : OneNear R u) : ContNear R u :=
  fun z hz => (h z hz).continuousAt

theorem OneNear.jet (h : OneNear R u) : ContNear R u.j1 := by
  intro z hz
  rw [Ground.uncurry_j1]
  exact (j1_cd (h z hz) (by simp : (0 : WithTop ℕ∞)+1 ≤ 1)).continuousAt

theorem OneNear.add (h : OneNear R u) {v : Ground E} (hv : OneNear R v) :
    OneNear R (u+v) :=
  fun z hz => (h z hz).add (hv z hz)

theorem OneNear.smul (h : OneNear R u) (r : ℝ) : OneNear R (r • u) :=
  fun z hz => contDiffAt_const.smul (h z hz)

theorem OneNear.mono (h : OneNear R u) {S : Set (V 4)} (e : S ⊆ R) : OneNear S u :=
  fun z hz => h z (e hz)

end

section
variable {I : Type*} [Fintype I] {u u' v : Ground (I → ℝ)} {R : Set (V 4)}

theorem sample_dot_add (hv : Continuous v.uncurry)
    (hu : ContNear R u) (hu' : ContNear R u')
    (hs : ∀ z ∈ window span n, z ∈ footprint v → z ∈ R) :
    sample span n (fun t x => v t x ⬝ᵥ (u+u') t x) =
      sample span n (fun t x => v t x ⬝ᵥ u t x) +
      sample span n (fun t x => v t x ⬝ᵥ u' t x) := by
  simp only [Pi.add_apply, dotProduct_add]
  exact sample_add
    (sampleCont_dot hv fun z hz hf => hu z (hs z hz hf))
    (sampleCont_dot hv fun z hz hf => hu' z (hs z hz hf))

theorem sample_dot_smul (a : ℝ) (v u : Ground (I → ℝ)) :
    sample span n (fun t x => v t x ⬝ᵥ (a • u) t x) =
      a • sample span n (fun t x => v t x ⬝ᵥ u t x) := by
  simp only [Pi.smul_apply, dotProduct_smul]
  exact sample_smul _ _

variable {v : ℕ → Ground (I → ℝ)}

theorem senses_add (hv : ∀ i, Profile k (v i))
    (hu : ContNear R u) (hu' : ContNear R u')
    (hs : ∀ i, ∀ z ∈ window span n, z ∈ footprint (v i) → z ∈ R) :
    senses span v (u+u') n = senses span v u n + senses span v u' n :=
  funext fun i => sample_dot_add (hv i).cd.continuous hu hu' (hs i)

theorem senses_smul (a : ℝ) (v : ℕ → Ground (I → ℝ)) (u : Ground (I → ℝ)) :
    senses span v (a • u) = a • senses span v u :=
  funext fun _ => funext fun _ => sample_dot_smul ..

theorem senses_congr (he : EqOn u.uncurry u'.uncurry R)
    (hs : ∀ i, ∀ z ∈ window span n, z ∈ footprint (v i) → z ∈ R) :
    senses span v u n = senses span v u' n :=
  funext fun i => sample_dot_congr fun z hz hf => he (hs i z hz hf)

end

namespace Setup

variable {s : Setup}

def probe (s : Setup) (n : ℤ) := window s.span n ∩ s.sensors

theorem Smooth.readX_add (h : s.Smooth k) {u v : Ground G}
    (hu : ContNear (s.probe n) u) (hv : ContNear (s.probe n) v) :
    s.readX (u+v) n = s.readX u n + s.readX v n :=
  senses_add h.recvX hu hv fun i _ hz hf => ⟨hz,s.recvX_subset i hf⟩

theorem readX_smul (s : Setup) (a : ℝ) (u : Ground G) : s.readX (a • u) = a • s.readX u :=
  senses_smul ..

theorem readX_congr (s : Setup) {u v : Ground G}
    (h : EqOn u.uncurry v.uncurry (s.probe n)) :
    s.readX u n = s.readX v n :=
  senses_congr h fun i _ hz hf => ⟨hz,s.recvX_subset i hf⟩

theorem Smooth.readC_add (h : s.Smooth k) {u v : Ground X}
    (hu : ContNear (s.probe n) u) (hv : ContNear (s.probe n) v) :
    s.readC (u+v) n = s.readC u n + s.readC v n :=
  senses_add h.recvC hu hv fun i _ hz hf => ⟨hz,s.recvC_subset i hf⟩

theorem readC_smul (s : Setup) (a : ℝ) (u : Ground X) : s.readC (a • u) = a • s.readC u :=
  senses_smul ..

theorem readC_congr (s : Setup) {u v : Ground X}
    (h : EqOn u.uncurry v.uncurry (s.probe n)) :
    s.readC u n = s.readC v n :=
  senses_congr h fun i _ hz hf => ⟨hz,s.recvC_subset i hf⟩

theorem Smooth.readA_add (h : s.Smooth k) {u v : Ground G}
    (hu : ContNear (s.probe n) u) (hv : ContNear (s.probe n) v) :
    s.readA (u+v) n = s.readA u n + s.readA v n :=
  senses_add h.recvA hu hv fun i _ hz hf => ⟨hz,s.recvA_subset i hf⟩

theorem readA_smul (s : Setup) (a : ℝ) (u : Ground G) : s.readA (a • u) = a • s.readA u :=
  senses_smul ..

theorem readA_congr (s : Setup) {u v : Ground G}
    (h : EqOn u.uncurry v.uncurry (s.probe n)) :
    s.readA u n = s.readA v n :=
  senses_congr h fun i _ hz hf => ⟨hz,s.recvA_subset i hf⟩

end Setup

variable {s : Scene} {D : Doctrine}

namespace Scene

variable {u v : Ground G} {c d : Ground X}

/-- Signals just from sensor integrals. -/
def collect (s : Scene) (u : Ground G) (c : Ground X) : Signals ℝ :=
  (s.setup.readX u, s.setup.readC c, s.setup.readA u, s.readScale u)

def region (s : Scene) (T : Set ℝ) : Set (V 4) :=
  {z | z ∈ s.sensors ∧ z 0 ∈ T}

def probe (s : Scene) (n : ℤ) : Set (V 4) :=
  window s.setup.span n ∩ s.sensors

theorem probe_subset (s : Scene) (e : first s.setup.span n ⊆ T) :
    s.probe n ⊆ s.region T :=
  fun _ hz => ⟨hz.2,e hz.1.1⟩

theorem probe_setup (s : Scene) : s.setup.probe n ⊆ s.probe n :=
  fun _ hz => ⟨hz.1, .inl hz.2⟩

theorem Smooth.readScale_add (h : s.Smooth k)
    (hu : ContNear (s.probe n) u) (hv : ContNear (s.probe n) v) :
    s.readScale (u+v) n = s.readScale u n + s.readScale v n :=
  sample_dot_add h.paint.recv.cd.continuous hu hv fun _ hz hf => ⟨hz,.inr hf⟩

theorem readScale_smul (s : Scene) (a : ℝ) (u : Ground G) :
    s.readScale (a • u) = a • s.readScale u :=
  funext fun _ => sample_dot_smul ..

theorem readScale_congr (s : Scene) (h : EqOn u.uncurry v.uncurry (s.probe n)) :
    s.readScale u n = s.readScale v n :=
  sample_dot_congr fun _ hz hf => h ⟨hz,.inr hf⟩

theorem collect_congr (s : Scene)
    (hu : EqOn u.uncurry v.uncurry (s.probe n)) (hc : EqOn c.uncurry d.uncurry (s.probe n)) :
    (s.collect u c).at n = (s.collect v d).at n :=
  Prod.ext (s.setup.readX_congr (hu.mono s.probe_setup))
    (Prod.ext (s.setup.readC_congr (hc.mono s.probe_setup))
      (Prod.ext (s.setup.readA_congr (hu.mono s.probe_setup))
        (s.readScale_congr hu)))

theorem Smooth.collect_add (h : s.Smooth k)
    (hu : ContNear (s.probe n) u) (hv : ContNear (s.probe n) v)
    (hc : ContNear (s.probe n) c) (hd : ContNear (s.probe n) d) :
    (s.collect (u+v) (c+d)).at n =
    (s.collect u c).at n + (s.collect v d).at n :=
  have e := s.probe_setup (n := n)
  Prod.ext (h.setup.readX_add (hu.mono e) (hv.mono e))
    (Prod.ext (h.setup.readC_add (hc.mono e) (hd.mono e))
      (Prod.ext (h.setup.readA_add (hu.mono e) (hv.mono e)) (h.readScale_add hu hv)))

theorem collect_smul (s : Scene) (a : ℝ) (u : Ground G) (c : Ground X) :
    s.collect (a • u) (a • c) = a • s.collect u c := by
  rw [collect, Setup.readX_smul, Setup.readC_smul, Setup.readA_smul, readScale_smul]
  rfl

theorem collect_zero (s : Scene) : s.collect 0 0 = 0 := by
  simpa only [zero_smul] using s.collect_smul 0 0 0

end Scene

namespace Signals

variable {K : Type*}

theorem at_add [Add K] (m m' : Signals K) (n : ℤ) :
    (m+m').at n = m.at n + m'.at n := rfl

theorem at_smul [SMul ℝ K] (a : ℝ) (m : Signals K) (n : ℤ) :
    (a • m).at n = a • m.at n := rfl

def alloc [Zero K] (ξ : Slots K) : Signals K := (0,0,ξ,0)

theorem alloc_congr [Zero K] {ξ η : Slots K} {n n' : ℤ} (h : ξ n = η n') :
    (alloc ξ).at n = (alloc η).at n' :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext h rfl))

theorem alloc_add [AddZeroClass K] (ξ η : Slots K) : alloc (ξ+η) = alloc ξ + alloc η := by
  simp [alloc]

theorem alloc_smul [Zero K] [SMulZeroClass ℝ K] (a : ℝ) (ξ : Slots K) :
    alloc (a • ξ) = a • alloc ξ := by
  simp [alloc]

theorem alloc_zero [Zero K] : alloc (0 : Slots K) = 0 := rfl

end Signals

def Scene.offset (s : Scene) : Signals ℝ := (0, 0, s.xi, -s.paint.bias)

namespace Doctrine

variable (D : Doctrine) (s : Scene) (u v : Ground G) (ξ : Slots ℝ)

theorem signals_eq :
    D.signals s u = s.collect u (D.localC s u) + s.offset := by
  simp only [signals, Scene.output, Scene.collect, Scene.offset,
    Prod.mk_add_mk, add_zero, sub_eq_add_neg]

theorem dsignals_eq :
    D.dsignals s u v = s.collect v (D.dlocalC s u v) := by
  rw [dsignals, dsignalsξ, add_zero]
  rfl

theorem dsignalsξ_eq :
    D.dsignalsξ s u v ξ = D.dsignals s u v + .alloc ξ := by
  rw [dsignals_eq]
  simp only [dsignalsξ, Scene.collect, Signals.alloc, Prod.mk_add_mk, add_zero]

theorem denvξ_eq :
    D.denvξ s u v ξ = D.denv s u v + s.act (.alloc ξ) := by
  rw [denvξ, dsignalsξ_eq, Scene.act_add]
  rfl

theorem signals_inc :
    D.signals {s with xi := s.xi + ξ} u = D.signals s u + .alloc ξ := by
  unfold signals Scene.output
  simp only [Signals.alloc, Prod.mk_add_mk, add_zero, add_assoc]
  rfl

theorem env_inc :
    D.env {s with xi := s.xi + ξ} u = D.env s u + s.act (.alloc ξ) := by
  rw [env, env, signals_inc, Scene.act_add, add_assoc]
  rfl

end Doctrine

/-! ## Locality -/

variable {u u' v v' : Ground G} {ξ ξ' : Slots ℝ}

theorem Shape.env (h : Shape (k+1) s) (D : Doctrine) (u : Ground G) :
    Profile k (D.env s u) :=
  h.smooth.envBase.add (h.act _)

theorem Shape.denvξ (h : Shape (k+1) s) (D : Doctrine) (u v : Ground G) (ξ : Slots ℝ) :
    Profile k (D.denvξ s u v ξ) :=
  h.act _

namespace Shape

theorem env_off (h : Shape k s) (D : Doctrine) (u : Ground G)
    (ht : t ∈ first s.setup.span n) :
    D.env s u =ᶠ[𝓝 t] s.envBase := by
  rw [Doctrine.env]
  simpa only [add_zero] using (EventuallyEq.refl _ s.envBase).add
    (h.act_off (D.signals s u) ht)

theorem denvξ_off (h : Shape k s) (D : Doctrine) (u v : Ground G) (ξ : Slots ℝ)
    (ht : t ∈ first s.setup.span n) :
    D.denvξ s u v ξ =ᶠ[𝓝 t] 0 :=
  h.act_off _ ht

theorem Cfull_first (h : Shape k s) (D : Doctrine) (u : Ground G)
    (ht : t ∈ first s.setup.span n) :
    D.Cfull s u t = D.localC s u t := by
  unfold Doctrine.Cfull
  rw [(h.env_off D u ht).eq_of_nhds]
  rfl

theorem dCfullξ_first (h : Shape k s) (D : Doctrine) (u v : Ground G) (ξ : Slots ℝ)
    (ht : t ∈ first s.setup.span n) :
    D.dCfullξ s u v ξ t = D.dlocalC s u v t := by
  unfold Doctrine.dCfullξ
  rw [(h.env_off D u ht).eq_of_nhds, (h.denvξ_off D u v ξ ht).eq_of_nhds]
  rfl

end Shape

namespace Doctrine

theorem denvξ_subset (D : Doctrine) (s : Scene) (u v : Ground G) (ξ : Slots ℝ) :
    footprint (D.denvξ s u v ξ) ⊆ s.senders :=
  s.footprint_act _

theorem env_outside (D : Doctrine) (u : Ground G)
    {z : V 4} (hz : sp z ∈ cube) (h : z ∉ s.senders) :
    (D.env s u).uncurry =ᶠ[𝓝 z] s.envBase.uncurry := by
  filter_upwards [eventually_zero_of_notMem_footprint hz
    (fun he => h (s.footprint_act (D.signals s u) he))] with p hp
  change s.envBase.uncurry p + (s.act _).uncurry p = _
  rw [hp, Pi.zero_apply, add_zero]

variable {D' : Doctrine}

theorem signals_congr_of_localC
    (hu : EqOn u.uncurry u'.uncurry (s.probe n))
    (hc : EqOn (D.localC s u).uncurry (D'.localC s u').uncurry (s.probe n)) :
    (D.signals s u).at n = (D'.signals s u').at n := by
  rw [signals_eq, signals_eq, Signals.at_add, Signals.at_add, s.collect_congr hu hc]

theorem signals_congr (D : Doctrine)
    (hu : EqOn u.j1.uncurry u'.j1.uncurry (s.probe n)) :
    (D.signals s u).at n = (D.signals s u').at n :=
  signals_congr_of_localC (fun _ hz => congrArg Prod.fst (hu hz))
    (fun z hz => congrArg (fun j => D.C (s.envBase.uncurry z, j)) (hu hz))

theorem dsignalsξ_congr_of_localC
    (hv : EqOn v.uncurry v'.uncurry (s.probe n))
    (hc : EqOn (D.dlocalC s u v).uncurry (D'.dlocalC s u' v').uncurry (s.probe n))
    (hξ : ξ n = ξ' n) :
    (D.dsignalsξ s u v ξ).at n = (D'.dsignalsξ s u' v' ξ').at n := by
  rw [dsignalsξ_eq, dsignals_eq, dsignalsξ_eq, dsignals_eq,
    Signals.at_add, Signals.at_add, s.collect_congr hv hc, Signals.alloc_congr hξ]

theorem dsignalsξ_congr (D : Doctrine)
    (hu : EqOn u.j1.uncurry u'.j1.uncurry (s.probe n))
    (hv : EqOn v.j1.uncurry v'.j1.uncurry (s.probe n))
    (hξ : ξ n = ξ' n) :
    (D.dsignalsξ s u v ξ).at n = (D.dsignalsξ s u' v' ξ').at n :=
  dsignalsξ_congr_of_localC (fun _ hz => congrArg Prod.fst (hv hz))
    (fun z hz => congrArg₂ (fun j k => fderiv ℝ D.C (s.envBase.uncurry z, j) (0,k))
      (hu hz) (hv hz)) hξ

end Doctrine

namespace Shape

variable {D' : Doctrine} (h : Shape k s) (hT : Listens s.setup.span T)
include h hT

theorem env_congr_of_localC
    (hu : EqOn u.uncurry u'.uncurry (s.region T))
    (hc : EqOn (D.localC s u).uncurry (D'.localC s u').uncurry (s.region T)) :
    EqOn (D.env s u) (D'.env s u') T :=
  fun _ ht => congrArg (_+·) (h.act_congr hT (fun _ e =>
    Doctrine.signals_congr_of_localC (hu.mono (s.probe_subset e))
      (hc.mono (s.probe_subset e))) ht)

theorem denvξ_congr_of_localC
    (hv : EqOn v.uncurry v'.uncurry (s.region T))
    (hc : EqOn (D.dlocalC s u v).uncurry (D'.dlocalC s u' v').uncurry (s.region T))
    (hξ : ∀ n, first s.setup.span n ⊆ T → ξ n = ξ' n) :
    EqOn (D.denvξ s u v ξ) (D'.denvξ s u' v' ξ') T :=
  h.act_congr hT (fun _ e => Doctrine.dsignalsξ_congr_of_localC
    (hv.mono (s.probe_subset e)) (hc.mono (s.probe_subset e)) (hξ _ e))

theorem env_congr (D : Doctrine)
    (hu : EqOn u.j1.uncurry u'.j1.uncurry (s.region T)) :
    EqOn (D.env s u) (D.env s u') T :=
  fun _ ht => congrArg (_+·) (h.act_congr hT (fun _ e =>
    D.signals_congr (hu.mono (s.probe_subset e))) ht)

theorem denvξ_congr (D : Doctrine)
    (hu : EqOn u.j1.uncurry u'.j1.uncurry (s.region T))
    (hv : EqOn v.j1.uncurry v'.j1.uncurry (s.region T))
    (hξ : ∀ n, first s.setup.span n ⊆ T → ξ n = ξ' n) :
    EqOn (D.denvξ s u v ξ) (D.denvξ s u' v' ξ') T :=
  h.act_congr hT (fun _ e => D.dsignalsξ_congr
    (hu.mono (s.probe_subset e)) (hv.mono (s.probe_subset e)) (hξ _ e))

end Shape

/-! ## Echo (time shifts) -/

namespace Scene.Periodic

variable (h : s.Periodic P)
include h

theorem localC_shift (D : Doctrine) (u : Ground G) (m : ℤ) (t : ℝ) :
    D.localC s u (t + m*P) = D.localC s (fun r => u (r + m*P)) t := by
  unfold Doctrine.localC
  rw [period_add _ h.envBase, j1_shift]

theorem dlocalC_shift (D : Doctrine) (u v : Ground G) (m : ℤ) (t : ℝ) :
    D.dlocalC s u v (t + m*P) =
    D.dlocalC s (fun r => u (r + m*P)) (fun r => v (r + m*P)) t := by
  unfold Doctrine.dlocalC
  rw [period_add _ h.envBase, j1_shift, j1_shift]

theorem collect_shift (u : Ground G) (c : Ground X) (m n : ℤ) :
    (s.collect u c).at (n + m*s.setup.reps P) =
    (s.collect (fun r => u (r + m*P)) (fun r => c (r + m*P))).at n :=
  Prod.ext (h.setup.readX_shift ..)
    (Prod.ext (h.setup.readC_shift ..)
      (Prod.ext (h.setup.readA_shift ..) (h.readScale_shift ..)))

theorem offset_shift (m n : ℤ) :
    s.offset.at (n + m*s.setup.reps P) = s.offset.at n :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext (h.xi.1.zsmul m n)
    (congrArg (-·) (h.bias.zsmul m n))))

variable (D : Doctrine) (u v : Ground G) (ξ : Slots ℝ)

theorem signals_shift (m n : ℤ) :
    (D.signals s u).at (n + m*s.setup.reps P) =
    (D.signals s (fun r => u (r + m*P))).at n := by
  rw [D.signals_eq, D.signals_eq, Signals.at_add, Signals.at_add,
    h.offset_shift, h.collect_shift, funext (h.localC_shift D u m)]

theorem dsignals_shift (m n : ℤ) :
    (D.dsignals s u v).at (n + m*s.setup.reps P) =
    (D.dsignals s (fun r => u (r + m*P)) (fun r => v (r + m*P))).at n := by
  rw [D.dsignals_eq, D.dsignals_eq, h.collect_shift, funext (h.dlocalC_shift D u v m)]

theorem dsignalsξ_shift (m n : ℤ) :
    (D.dsignalsξ s u v ξ).at (n + m*s.setup.reps P) =
    (D.dsignalsξ s (fun r => u (r + m*P)) (fun r => v (r + m*P))
      (fun j => ξ (j + m*s.setup.reps P))).at n := by
  rw [D.dsignalsξ_eq, D.dsignalsξ_eq, Signals.at_add, Signals.at_add, h.dsignals_shift]
  rfl

theorem env_shift (m : ℤ) (t : ℝ) :
    D.env s u (t + m*P) =
    D.env s (fun r => u (r + m*P)) t := by
  rw [Doctrine.env, Doctrine.env, Pi.add_apply, Pi.add_apply,
    period_add _ h.envBase, h.act_shift m (h.signals_shift D u m)]

theorem state_shift (m : ℤ) (t : ℝ) :
    D.state s u (t + m*P) =
    D.state s (fun r => u (r + m*P)) t := by
  unfold Doctrine.state
  rw [h.env_shift, j2_shift]

theorem lc_shift (m : ℤ) (t : ℝ) :
    D.lc s u (t + m*P) =
    D.lc s (fun r => u (r + m*P)) t := by
  unfold Doctrine.lc
  rw [h.state_shift]

theorem eval_shift (m : ℤ) (t : ℝ) :
    D.eval s u (t + m*P) =
    D.eval s (fun r => u (r + m*P)) t := by
  unfold Doctrine.eval
  rw [h.state_shift]

theorem Cfull_shift (m : ℤ) (t : ℝ) :
    D.Cfull s u (t + m*P) =
    D.Cfull s (fun r => u (r + m*P)) t := by
  unfold Doctrine.Cfull
  rw [h.env_shift, j1_shift]

theorem denvξ_shift (m : ℤ) (t : ℝ) :
    D.denvξ s u v ξ (t + m*P) =
    D.denvξ s (fun r => u (r + m*P)) (fun r => v (r + m*P))
      (fun j => ξ (j + m*s.setup.reps P)) t := by
  exact h.act_shift m (h.dsignalsξ_shift D u v ξ m) t

theorem devalξ_shift (m : ℤ) (t : ℝ) :
    D.devalξ s u v ξ (t + m*P) =
    D.devalξ s (fun r => u (r + m*P)) (fun r => v (r + m*P))
      (fun j => ξ (j + m*s.setup.reps P)) t := by
  unfold Doctrine.devalξ
  rw [h.state_shift, h.denvξ_shift, j2_shift]

theorem dCfullξ_shift (m : ℤ) (t : ℝ) :
    D.dCfullξ s u v ξ (t + m*P) =
    D.dCfullξ s (fun r => u (r + m*P)) (fun r => v (r + m*P))
      (fun j => ξ (j + m*s.setup.reps P)) t := by
  unfold Doctrine.dCfullξ
  rw [h.env_shift, h.denvξ_shift, j1_shift, j1_shift]

theorem denv_shift (m : ℤ) (t : ℝ) :
    D.denv s u v (t + m*P) =
    D.denv s (fun r => u (r + m*P)) (fun r => v (r + m*P)) t :=
  h.denvξ_shift D u v 0 m t

theorem deval_shift (m : ℤ) (t : ℝ) :
    D.deval s u v (t + m*P) =
    D.deval s (fun r => u (r + m*P)) (fun r => v (r + m*P)) t :=
  h.devalξ_shift D u v 0 m t

theorem dCfull_shift (m : ℤ) (t : ℝ) :
    D.dCfull s u v (t + m*P) =
    D.dCfull s (fun r => u (r + m*P)) (fun r => v (r + m*P)) t :=
  h.dCfullξ_shift D u v 0 m t

theorem duty_feed_shift (m : ℤ) (t : ℝ) :
    (D.duty s u).feed (t + m*P) =
    (D.duty s (fun r => u (r + m*P))).feed t := by
  simp only [Doctrine.duty]
  rw [period_add _ h.envBase, j1_shift]

theorem duty_recv_shift (m : ℤ) (t : ℝ) :
    (D.duty s u).recv (t + m*P) =
    (D.duty s (fun r => u (r + m*P))).recv t := by
  simp only [Doctrine.duty]
  rw [h.state_shift]

variable {u v ξ} (hu : Function.Periodic u P)
include hu

theorem signals : Function.Periodic (D.signals s u).at (s.setup.reps P : ℤ) :=
  fun n => by simpa only [Int.cast_one, one_mul, hu _] using h.signals_shift D u 1 n

theorem env : Function.Periodic (D.env s u) P :=
  fun t => by simpa only [Int.cast_one, one_mul, hu _] using h.env_shift D u 1 t

theorem state : Function.Periodic (D.state s u) P :=
  fun t => by simpa only [Int.cast_one, one_mul, hu _] using h.state_shift D u 1 t

theorem lc : Function.Periodic (D.lc s u) P :=
  fun t => by simpa only [Int.cast_one, one_mul, hu _] using h.lc_shift D u 1 t

theorem eval : Function.Periodic (D.eval s u) P :=
  fun t => by simpa only [Int.cast_one, one_mul, hu _] using h.eval_shift D u 1 t

theorem Cfull : Function.Periodic (D.Cfull s u) P :=
  fun t => by simpa only [Int.cast_one, one_mul, hu _] using h.Cfull_shift D u 1 t

theorem duty_feed : Function.Periodic (D.duty s u).feed P :=
  fun t => by simpa only [Int.cast_one, one_mul, hu _] using h.duty_feed_shift D u 1 t

theorem duty_recv : Function.Periodic (D.duty s u).recv P :=
  fun t => by simpa only [Int.cast_one, one_mul, hu _] using h.duty_recv_shift D u 1 t

variable (hv : Function.Periodic v P) (hξ : Function.Periodic ξ (s.setup.reps P : ℤ))
include hv hξ

theorem dsignalsξ : Function.Periodic (D.dsignalsξ s u v ξ).at (s.setup.reps P : ℤ) :=
  fun n => by
    simpa only [Int.cast_one, one_mul, hu _, hv _, hξ _] using h.dsignalsξ_shift D u v ξ 1 n

theorem denvξ : Function.Periodic (D.denvξ s u v ξ) P :=
  fun t => by
    simpa only [Int.cast_one, one_mul, hu _, hv _, hξ _] using h.denvξ_shift D u v ξ 1 t

theorem devalξ : Function.Periodic (D.devalξ s u v ξ) P :=
  fun t => by
    simpa only [Int.cast_one, one_mul, hu _, hv _, hξ _] using h.devalξ_shift D u v ξ 1 t

theorem dCfullξ : Function.Periodic (D.dCfullξ s u v ξ) P :=
  fun t => by
    simpa only [Int.cast_one, one_mul, hu _, hv _, hξ _] using h.dCfullξ_shift D u v ξ 1 t

end Scene.Periodic

/-! ## Linearity of variations -/

def Doctrine.FeedCont (D : Doctrine) (s : Scene) (u : Ground G) (R : Set (V 4)) : Prop :=
  ContNear R (D.duty s u).feed

/-- C is regular at sensor inputs. -/
structure Doctrine.ListenOK (D : Doctrine) (s : Scene) (u : Ground G) (R : Set (V 4)) : Prop where
  one : OneNear R u
  cd : ∀ z ∈ R, ContDiffAt ℝ 1 D.C (s.envBase.uncurry z, u.j1.uncurry z)

namespace Doctrine

variable {R : Set (V 4)}

theorem ListenOK.mono (h : D.ListenOK s u R) {S : Set (V 4)} (e : S ⊆ R) :
    D.ListenOK s u S :=
  ⟨h.one.mono e, fun z hz => h.cd z (e hz)⟩

theorem ListenOK.localC (h : D.ListenOK s u R) (hs : s.Smooth 1) :
    ContNear R (D.localC s u) :=
  fun z hz => (h.cd z hz).continuousAt.comp
    (f := fun z => (s.envBase.uncurry z, u.j1.uncurry z))
    ((hs.envBase (k := 0)).cd.continuous.continuousAt.prodMk (h.one.jet z hz))

theorem FeedCont.mono (h : D.FeedCont s u R) {S : Set (V 4)} (e : S ⊆ R) :
    D.FeedCont s u S :=
  ContNear.mono h e

theorem FeedCont.dlocalC (h : D.FeedCont s u R) (hv : OneNear R v) :
    ContNear R (D.dlocalC s u v) :=
  fun z hz => (h z hz).clm_apply (hv.jet z hz)

theorem ListenOK.feed (h : D.ListenOK s u R) (hs : s.Smooth 1) :
    D.FeedCont s u R := by
  intro z hz
  let f z := (s.envBase.uncurry z, u.j1.uncurry z)
  have hc : ContinuousAt f z :=
    (hs.envBase (k := 0)).cd.continuous.continuousAt.prodMk (h.one.jet z hz)
  exact (((h.cd z hz).continuousAt_fderiv one_ne_zero).comp (f := f) hc).clm_comp
    (continuousAt_const (y := ContinuousLinearMap.inr ℝ Param (Jet1 G)))

theorem dlocalC_add (D : Doctrine) (s : Scene) (u : Ground G)
    (hv : OneNear R v) (hv' : OneNear R v') :
    EqOn (D.dlocalC s u (v+v')).uncurry
      (D.dlocalC s u v + D.dlocalC s u v').uncurry R := by
  intro z hz
  have e : (v+v').j1 (z 0) (sp z) = _ :=
    j1_add_at (by rw [tx_sp]; exact hv z hz) (by rw [tx_sp]; exact hv' z hz)
  change (D.duty s u).feed (z 0) (sp z) ((v+v').j1 _ _) = _
  rw [e, map_add]
  rfl

theorem FeedCont.dsignals_add (hs : s.Smooth k)
    (h : D.FeedCont s u (s.probe n))
    (hv : OneNear (s.probe n) v) (hv' : OneNear (s.probe n) v') :
    (D.dsignals s u (v+v')).at n =
    (D.dsignals s u v).at n + (D.dsignals s u v').at n := by
  rw [dsignals_eq, dsignals_eq, dsignals_eq]
  exact (s.collect_congr (fun _ _ => rfl) (D.dlocalC_add s u hv hv')).trans
    (hs.collect_add hv.cont hv'.cont (h.dlocalC hv) (h.dlocalC hv'))

theorem FeedCont.dsignalsξ_add (hs : s.Smooth k)
    (h : D.FeedCont s u (s.probe n))
    (hv : OneNear (s.probe n) v) (hv' : OneNear (s.probe n) v') (ξ ξ' : Slots ℝ) :
    (D.dsignalsξ s u (v+v') (ξ+ξ')).at n =
    (D.dsignalsξ s u v ξ).at n + (D.dsignalsξ s u v' ξ').at n := by
  rw [dsignalsξ_eq, dsignalsξ_eq, dsignalsξ_eq, Signals.alloc_add]
  simp only [Signals.at_add, h.dsignals_add hs hv hv']
  exact add_add_add_comm ..

theorem FeedCont.denvξ_add (hs : Shape k s) (hT : Listens s.setup.span T)
    (h : D.FeedCont s u (s.region T))
    (hv : OneNear (s.region T) v) (hv' : OneNear (s.region T) v') (ξ ξ' : Slots ℝ) :
    EqOn (D.denvξ s u (v+v') (ξ+ξ')) (D.denvξ s u v ξ + D.denvξ s u v' ξ') T := by
  unfold denvξ
  rw [← Scene.act_add]
  apply hs.act_congr hT
  intro n e
  have e' := s.probe_subset e
  exact (h.mono e').dsignalsξ_add hs.smooth (hv.mono e') (hv'.mono e') ξ ξ'

theorem FeedCont.denv_add (hs : Shape k s) (hT : Listens s.setup.span T)
    (h : D.FeedCont s u (s.region T))
    (hv : OneNear (s.region T) v) (hv' : OneNear (s.region T) v') :
    EqOn (D.denv s u (v+v')) (D.denv s u v + D.denv s u v') T := by
  simpa only [add_zero] using h.denvξ_add hs hT hv hv' 0 0

theorem devalξ_add_at {x : V 3}
    (hv : ContDiffAt ℝ 2 v.uncurry (tx t x))
    (hv' : ContDiffAt ℝ 2 v'.uncurry (tx t x))
    (he : D.denvξ s u (v+v') (ξ+ξ') t = D.denvξ s u v ξ t + D.denvξ s u v' ξ' t) :
    D.devalξ s u (v+v') (ξ+ξ') t x = D.devalξ s u v ξ t x + D.devalξ s u v' ξ' t x := by
  unfold devalξ
  rw [he, j2_add_at hv hv', Pi.add_apply, ← Prod.mk_add_mk, map_add]

end Doctrine

theorem Scene.oneNear [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Ground E}
    (s : Scene) (hu : u.Class 1 T) : OneNear (s.region T) u :=
  fun _ hz => hu.at hz.2

namespace Doctrine

theorem FeedCont.devalξ_add (hs : Shape k s) (hT : Listens s.setup.span T)
    (h : D.FeedCont s u (s.region T))
    (hv : v.Class 2 T) (hv' : v'.Class 2 T) (ξ ξ' : Slots ℝ) :
    EqOn (D.devalξ s u (v+v') (ξ+ξ')) (D.devalξ s u v ξ + D.devalξ s u v' ξ') T :=
  fun _ ht => funext fun x => devalξ_add_at (hv _ ht x) (hv' _ ht x)
    (h.denvξ_add hs hT (s.oneNear (hv.of_le (by decide)))
      (s.oneNear (hv'.of_le (by decide))) ξ ξ' ht)

theorem FeedCont.deval_add (hs : Shape k s) (hT : Listens s.setup.span T)
    (h : D.FeedCont s u (s.region T))
    (hv : v.Class 2 T) (hv' : v'.Class 2 T) :
    EqOn (D.deval s u (v+v')) (D.deval s u v + D.deval s u v') T := by
  simpa only [add_zero] using h.devalξ_add hs hT hv hv' 0 0

variable (D : Doctrine) (s : Scene) (u : Ground G) (a : ℝ) (v : Ground G) (ξ : Slots ℝ)

theorem dlocalC_smul : D.dlocalC s u (a • v) = a • D.dlocalC s u v := by
  funext t x
  change (D.duty s u).feed t x ((a • v).j1 _ _) = _
  rw [j1_smul_at, map_smul]
  rfl

theorem dsignals_smul : D.dsignals s u (a • v) = a • D.dsignals s u v := by
  rw [dsignals_eq, dsignals_eq, dlocalC_smul, Scene.collect_smul]

theorem dsignalsξ_smul :
    D.dsignalsξ s u (a • v) (a • ξ) = a • D.dsignalsξ s u v ξ := by
  rw [dsignalsξ_eq, dsignalsξ_eq, dsignals_smul, Signals.alloc_smul, smul_add]

theorem denvξ_smul : D.denvξ s u (a • v) (a • ξ) = a • D.denvξ s u v ξ := by
  rw [denvξ, dsignalsξ_smul, Scene.act_smul]
  rfl

theorem denv_smul : D.denv s u (a • v) = a • D.denv s u v := by
  simpa only [smul_zero] using D.denvξ_smul s u a v 0

theorem devalξ_smul : D.devalξ s u (a • v) (a • ξ) = a • D.devalξ s u v ξ := by
  funext t x
  unfold devalξ
  rw [denvξ_smul, Pi.smul_apply, Pi.smul_apply, j2_smul_at, ← Prod.smul_mk, map_smul]
  rfl

theorem deval_smul : D.deval s u (a • v) = a • D.deval s u v := by
  simpa only [smul_zero] using D.devalξ_smul s u a v 0

theorem dsignals_zero : D.dsignals s u 0 = 0 := by
  simpa only [zero_smul] using D.dsignals_smul s u 0 0

theorem denv_zero : D.denv s u 0 = 0 := by
  simpa only [zero_smul] using D.denv_smul s u 0 0

theorem deval_zero : D.deval s u 0 = 0 := by
  simpa only [zero_smul] using D.deval_smul s u 0 0

theorem devalξ_alloc (t : ℝ) (x : V 3) :
    D.devalξ s u v ξ t x = D.deval s u v t x +
    (D.duty s u).recv t x (s.act (.alloc ξ) t x) := by
  rw [devalξ, denvξ_eq]
  exact Eq.trans (by rw [Prod.mk_add_mk, add_zero]; rfl)
    (map_add (fderiv ℝ D.form.resid (D.state s u t x))
      (D.denv s u v t x, v.j2 t x) (s.act (.alloc ξ) t x, 0))

theorem devalξ_allocator (t : ℝ) (x : V 3) :
    D.devalξ s u 0 ξ t x = (D.duty s u).recv t x (s.act (.alloc ξ) t x) := by
  rw [devalξ_alloc, deval_zero, Pi.zero_apply, Pi.zero_apply, zero_add]

theorem devalξ_eq : D.devalξ s u v ξ = D.deval s u v + D.devalξ s u 0 ξ := by
  funext t x
  rw [Pi.add_apply, Pi.add_apply, devalξ_allocator]
  exact D.devalξ_alloc ..

end Doctrine

/-! ## Path derivatives -/

open MeasureTheory

/-- Reasonable path of integrands, locally in (parameter, spacetime). -/
def PathNear [NormedAddCommGroup E] [NormedSpace ℝ E] (f f' : ℝ → Ground E)
    (a : ℝ) (z : V 4) : Prop :=
  ∀ᶠ q : ℝ × V 4 in 𝓝 (a,z),
    ContinuousAt (fun p : ℝ × V 4 => (f p.1).uncurry p.2) q ∧
    ContinuousAt (fun p : ℝ × V 4 => (f' p.1).uncurry p.2) q ∧
    HasDerivAt (fun b => (f b).uncurry q.2) ((f' q.1).uncurry q.2) q.1

variable {r : ℝ}

private theorem path_tube {p : ℝ × V 4 → Prop}
    (h : ∀ z ∈ window span n, ∀ᶠ q in 𝓝 (r,z), p q) :
    ∃ K ∈ 𝓝 r, IsCompact K ∧ ∀ a ∈ K, ∀ z ∈ window span n, p (a,z) := by
  have hi : ({r} : Set ℝ) ×ˢ window span n ⊆ interior {q | p q} := by
    rintro ⟨a,z⟩ ⟨rfl,hz⟩
    exact mem_interior_iff_mem_nhds.mpr (h z hz)
  obtain ⟨u,v,ho,_,hr,hs,hm⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_window isOpen_interior hi
  obtain ⟨K,hc,hr',hu⟩ := exists_compact_subset ho (hr (mem_singleton r))
  rw [mem_interior_iff_mem_nhds] at hr'
  exact ⟨K,hr',hc,fun _ ha _ hz => interior_subset (hm ⟨hu ha,hs hz⟩)⟩

theorem hasDerivAt_sample {f f' : ℝ → Ground ℝ}
    (h : ∀ z ∈ window span n, PathNear f f' r z) :
    HasDerivAt (fun a => sample span n (f a)) (sample span n (f' r)) r := by
  obtain ⟨K,hr,hK,h⟩ := path_tube h
  have hr' := mem_of_mem_nhds hr
  have hf (a : ℝ) (ha : a ∈ K) : sampleCont span n (f a) := fun z hz =>
    ((h a ha z hz).1.comp (f := fun z => (a,z))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hf' : sampleCont span n (f' r) := fun z hz =>
    ((h r hr' z hz).2.1.comp (f := fun z => (r,z))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hK.prod isCompact_window).exists_bound_of_continuousOn
    (f := fun p => (f' p.1).uncurry p.2)
    (fun p hp => (h p.1 hp.1 p.2 hp.2).2.1.continuousWithinAt)
  have hc : IsCompact (first span n ×ˢ cube) := isCompact_Icc.prod isCompact_cube
  rw [sample_prod hf']
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a (p : ℝ × V 3) => f a p.1 p.2) (F' := fun a p => f' a p.1 p.2)
    (bound := fun _ => C)
    hr ?_ (hf r hr').integrable hf'.integrable.aestronglyMeasurable
    ?_ (integrableOn_const hc.measure_lt_top.ne) ?_).2.congr_of_eventuallyEq ?_
  · filter_upwards [hr] with a ha
    exact (hf a ha).integrable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hc.measurableSet] with p hp
    intro a ha
    rw [← Ground.uncurry_tx (f' a)]
    exact hC (a,tx p.1 p.2) ⟨ha, tx_mem_window.mpr hp⟩
  · filter_upwards [ae_restrict_mem hc.measurableSet] with p hp
    intro a ha
    simpa only [Ground.uncurry_tx] using (h a ha _ (tx_mem_window.mpr hp)).2.2
  · filter_upwards [hr] with a ha
    exact sample_prod (hf a ha)

theorem hasDerivAt_sample_dot {I : Type*} [Fintype I] {v : Ground (I → ℝ)}
    {u u' : ℝ → Ground (I → ℝ)} (hv : Continuous v.uncurry)
    (h : ∀ z ∈ window span n, z ∈ footprint v → PathNear u u' r z) :
    HasDerivAt (fun a => sample span n (fun t x => v t x ⬝ᵥ u a t x))
      (sample span n (fun t x => v t x ⬝ᵥ u' r t x)) r := by
  apply hasDerivAt_sample (f' := fun a t x => v t x ⬝ᵥ u' a t x)
  intro z hz
  by_cases hf : z ∈ footprint v
  · filter_upwards [h z hz hf] with q hq
    have hd : Continuous (fun p : (I → ℝ) × (I → ℝ) => p.1 ⬝ᵥ p.2) :=
      continuous_fst.dotProduct continuous_snd
    have hc : ContinuousAt (fun p : ℝ × V 4 => v.uncurry p.2) q :=
      (hv.comp continuous_snd).continuousAt
    have h1 := hd.continuousAt.comp (hc.prodMk hq.1)
    have h2 := hd.continuousAt.comp (hc.prodMk hq.2.1)
    exact ⟨h1,h2,
      HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pi.mp hq.2.2 i).const_mul _)⟩
  · have hv0 : ∀ᶠ p : ℝ × V 4 in 𝓝 (r,z), v.uncurry p.2 = 0 :=
      (continuous_snd.tendsto (r,z)).eventually
        (eventually_zero_of_notMem_footprint (z := z) hz.2 hf)
    filter_upwards [hv0.eventually_nhds] with q hq
    have hc (f : ℝ × V 4 → I → ℝ) :
        ContinuousAt (fun p => v.uncurry p.2 ⬝ᵥ f p) q := by
      apply (continuousAt_const (y := (0:ℝ))).congr
      filter_upwards [hq] with p hp
      rw [hp, zero_dotProduct]
    refine ⟨hc (fun p => (u p.1).uncurry p.2), hc (fun p => (u' p.1).uncurry p.2), ?_⟩
    change HasDerivAt (fun a => v.uncurry q.2 ⬝ᵥ (u a).uncurry q.2)
      (v.uncurry q.2 ⬝ᵥ (u' q.1).uncurry q.2) q.1
    simp only [hq.self_of_nhds, zero_dotProduct]
    exact hasDerivAt_const ..

structure Signals.HasSlope (n : ℤ) (m : ℝ → Signals ℝ) (m' : Signals ℝ) (r : ℝ) : Prop where
  x : ∀ i, HasDerivAt (fun a => (m a).x n i) (m'.x n i) r
  c : ∀ i, HasDerivAt (fun a => (m a).c n i) (m'.c n i) r
  a : ∀ i, HasDerivAt (fun a => (m a).a n i) (m'.a n i) r
  scale : HasDerivAt (fun a => (m a).scale n) (m'.scale n) r

namespace Signals.HasSlope

variable {m k' : ℝ → Signals ℝ} {m' l : Signals ℝ}

theorem add (h : HasSlope n m m' r) (h' : HasSlope n k' l r) :
    HasSlope n (fun a => m a + k' a) (m'+l) r :=
  ⟨fun i => (h.x i).add (h'.x i), fun i => (h.c i).add (h'.c i),
   fun i => (h.a i).add (h'.a i), h.scale.add h'.scale⟩

theorem add_const (h : HasSlope n m m' r) (l : Signals ℝ) :
    HasSlope n (fun a => m a + l) m' r :=
  ⟨fun i => (h.x i).add_const (l.x n i), fun i => (h.c i).add_const (l.c n i),
   fun i => (h.a i).add_const (l.a n i), h.scale.add_const (l.scale n)⟩

theorem alloc {ξ : ℝ → Slots ℝ} {η : Slots ℝ}
    (h : ∀ i, HasDerivAt (fun a => ξ a n i) (η n i) r) :
    HasSlope n (fun a => alloc (ξ a)) (alloc η) r :=
  ⟨fun _ => hasDerivAt_const _ 0, fun _ => hasDerivAt_const _ 0, h, hasDerivAt_const _ 0⟩

private theorem push_deriv [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℕ) (v : ℕ → Ground E) (x : V 3) (ξ : ℝ → Slots ℝ) (η : Slots ℝ)
    (h : ∀ i, HasDerivAt (fun a => ξ a (slabNo span t) i) (η (slabNo span t) i) r) :
    HasDerivAt (fun a => push span c v (ξ a) t x) (push span c v η t x) r :=
  HasDerivAt.fun_sum fun i _ => (h i).smul_const (v i t x)

theorem act (h : HasSlope (slabNo s.setup.span t) m m' r) (x : V 3) :
    HasDerivAt (fun a => s.act (m a) t x) (s.act m' t x) r := by
  simp only [Scene.act, Pi.add_apply]
  refine HasDerivAt.add (.add (.add ?_ ?_) ?_) (h.scale.smul_const _)
  · exact push_deriv _ _ _ _ _ h.x
  · exact push_deriv _ _ _ _ _ h.c
  · exact push_deriv _ _ _ _ _ h.a

end Signals.HasSlope

theorem Scene.Smooth.hasSlope_collect (hs : s.Smooth k)
    {f f' : ℝ → Ground G} {c c' : ℝ → Ground X}
    (hf : ∀ z ∈ s.probe n, PathNear f f' r z)
    (hc : ∀ z ∈ s.probe n, PathNear c c' r z) :
    Signals.HasSlope n (fun a => s.collect (f a) (c a)) (s.collect (f' r) (c' r)) r where
  x i := hasDerivAt_sample_dot (hs.setup.recvX i).cd.continuous
    fun z hz hv => hf z ⟨hz,.inl (s.setup.recvX_subset i hv)⟩
  c i := hasDerivAt_sample_dot (hs.setup.recvC i).cd.continuous
    fun z hz hv => hc z ⟨hz,.inl (s.setup.recvC_subset i hv)⟩
  a i := hasDerivAt_sample_dot (hs.setup.recvA i).cd.continuous
    fun z hz hv => hf z ⟨hz,.inl (s.setup.recvA_subset i hv)⟩
  scale := hasDerivAt_sample_dot hs.paint.recv.cd.continuous
    fun z hz hv => hf z ⟨hz,.inr hv⟩

variable {z : V 4}

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem PathNear.fst_j1 {f f' : ℝ → Ground E}
    (h : PathNear (fun a => (f a).j1) (fun a => (f' a).j1) r z) :
    PathNear f f' r z := by
  filter_upwards [h] with q hq
  exact ⟨hq.1.fst, hq.2.1.fst,
    (ContinuousLinearMap.fst ℝ E (Fin 4 → E)).hasFDerivAt.comp_hasDerivAt _ hq.2.2⟩

private theorem j1_line {u v : Ground E}
    (hu : ContDiffAt ℝ 1 u.uncurry z) (hv : ContDiffAt ℝ 1 v.uncurry z) (a : ℝ) :
    (u+a • v).j1.uncurry z = u.j1.uncurry z + a • v.j1.uncurry z := by
  have h : ContDiffAt ℝ 1 (Ground.uncurry (a • v)) z :=
    contDiffAt_const.smul hv
  unfold Ground.uncurry
  rw [j1_add_at (by rw [tx_sp]; exact hu) (by rw [tx_sp]; exact h), j1_smul_at]

theorem pathNear_j1_line {u v : Ground E}
    (hu : ContDiffAt ℝ 1 u.uncurry z) (hv : ContDiffAt ℝ 1 v.uncurry z) :
    PathNear (fun a => (u + a • v).j1) (fun _ => v.j1) r z := by
  have h : ∀ᶠ q : ℝ × V 4 in 𝓝 (r,z),
      ContDiffAt ℝ 1 u.uncurry q.2 ∧ ContDiffAt ℝ 1 v.uncurry q.2 :=
    (continuous_snd.tendsto (r,z)).eventually
      ((hu.eventually (by simp)).and (hv.eventually (by simp)))
  filter_upwards [h.eventually_nhds] with q he
  obtain ⟨hu,hv⟩ := he.self_of_nhds
  have aux (w : Ground E) (hw : ContDiffAt ℝ 1 w.uncurry q.2) :
      ContinuousAt (fun p : ℝ × V 4 => w.j1.uncurry p.2) q := by
    rw [Ground.uncurry_j1]
    exact (j1_cd hw (m := 0) (by simp)).continuousAt.comp continuous_snd.continuousAt
  refine ⟨((aux u hu).add (continuous_fst.continuousAt.smul (aux v hv))).congr ?_, aux v hv, ?_⟩
  · filter_upwards [he] with p hp
    exact (j1_line hp.1 hp.2 p.1).symm
  · simp only [j1_line hu hv]
    apply HasDerivAt.const_add
    simpa only [one_smul] using (hasDerivAt_id' q.1).smul_const (v.j1.uncurry q.2)

end

namespace Doctrine

variable {f f' : ℝ → Ground G}

theorem pathNear_localC (hs : s.Smooth 1)
    (h : PathNear (fun a => (f a).j1) (fun a => (f' a).j1) r z)
    (hc : ContDiffAt ℝ 1 D.C (s.envBase.uncurry z, (f r).j1.uncurry z)) :
    PathNear (fun a => D.localC s (f a)) (fun a => D.dlocalC s (f a) (f' a)) r z := by
  let p (q : ℝ × V 4) := (s.envBase.uncurry q.2, (f q.1).j1.uncurry q.2)
  have hp : ∀ᶠ q in 𝓝 (r,z), ContinuousAt p q := by
    filter_upwards [h] with q hq
    exact ((hs.envBase (k := 0)).cd.continuous.comp
      continuous_snd).continuousAt.prodMk hq.1
  have he : ∀ᶠ q in 𝓝 (r,z), ContDiffAt ℝ 1 D.C (p q) :=
    hp.self_of_nhds.eventually (hc.eventually (by simp))
  filter_upwards [h,hp,he] with q hq hp he
  exact ⟨he.continuousAt.comp hp,
    ((he.continuousAt_fderiv one_ne_zero).comp hp).clm_apply
      ((continuousAt_const (y := (0 : Param))).prodMk hq.2.1),
    (he.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const _ _).prodMk hq.2.2)⟩

structure PathOK (D : Doctrine) (s : Scene) (R : Set (V 4)) (f f' : ℝ → Ground G)
    (r : ℝ) : Prop where
  j1 : ∀ z ∈ R, PathNear (fun a => (f a).j1) (fun a => (f' a).j1) r z
  cd : ∀ z ∈ R, ContDiffAt ℝ 1 D.C (s.envBase.uncurry z, (f r).j1.uncurry z)

variable {R : Set (V 4)}

theorem PathOK.mono (h : D.PathOK s R f f' r) {S : Set (V 4)} (e : S ⊆ R) :
    D.PathOK s S f f' r :=
  ⟨fun z hz => h.j1 z (e hz), fun z hz => h.cd z (e hz)⟩

theorem pathOK_line (hu : OneNear R u) (hv : OneNear R v)
    (hc : ∀ z ∈ R, ContDiffAt ℝ 1 D.C (s.envBase.uncurry z, (u+r • v).j1.uncurry z)) :
    D.PathOK s R (fun a => u + a • v) (fun _ => v) r :=
  ⟨fun z hz => pathNear_j1_line (hu z hz) (hv z hz), hc⟩

theorem ListenOK.line (hu : D.ListenOK s u R) (hv : OneNear R v) :
    D.PathOK s R (fun a => u + a • v) (fun _ => v) 0 :=
  pathOK_line hu.one hv (by simpa only [zero_smul, add_zero] using hu.cd)

namespace PathOK

theorem signals (h : D.PathOK s (s.probe n) f f' r) (hs : s.Smooth 1) :
    Signals.HasSlope n (fun a => D.signals s (f a)) (D.dsignals s (f r) (f' r)) r := by
  simp only [signals_eq, dsignals_eq]
  exact (hs.hasSlope_collect (fun z hz => (h.j1 z hz).fst_j1)
    (fun z hz => pathNear_localC hs (h.j1 z hz) (h.cd z hz))).add_const _

theorem env (h : D.PathOK s (s.probe (slabNo s.setup.span t)) f f' r)
    (hs : s.Smooth 1) (x : V 3) :
    HasDerivAt (fun a : ℝ => D.env s (f a) t x) (D.denv s (f r) (f' r) t x) r :=
  ((h.signals hs).act x).const_add (s.envBase t x)

variable {inc : ℝ → Slots ℝ} {ξ : Slots ℝ}

theorem signalsξ (h : D.PathOK s (s.probe n) f f' r) (hs : s.Smooth 1)
    (hd : ∀ i, HasDerivAt (fun a => inc a n i) (ξ n i) r) :
    Signals.HasSlope n (fun a => D.signals {s with xi := s.xi + inc a} (f a))
      (D.dsignalsξ s (f r) (f' r) ξ) r := by
  rw [dsignalsξ_eq]
  simp only [signals_inc]
  exact (h.signals hs).add (.alloc hd)

theorem envξ (h : D.PathOK s (s.probe (slabNo s.setup.span t)) f f' r)
    (hs : s.Smooth 1)
    (hd : ∀ i, HasDerivAt (fun a => inc a (slabNo s.setup.span t) i)
      (ξ (slabNo s.setup.span t) i) r) (x : V 3) :
    HasDerivAt (fun a : ℝ => D.env {s with xi := s.xi + inc a} (f a) t x)
      (D.denvξ s (f r) (f' r) ξ t x) r :=
  ((h.signalsξ hs hd).act (s := s) x).const_add (s.envBase t x)

theorem envξ_region (h : D.PathOK s (s.region T) f f' r)
    (hs : Shape 1 s) (hT : Listens s.setup.span T)
    (hd : ∀ n, first s.setup.span n ⊆ T → ∀ i, HasDerivAt (fun a => inc a n i) (ξ n i) r)
    (ht : t ∈ T) (x : V 3) :
    HasDerivAt (fun a : ℝ => D.env {s with xi := s.xi + inc a} (f a) t x)
      (D.denvξ s (f r) (f' r) ξ t x) r := by
  rcases lt_or_ge (s.setup.span/2) (t - slabNo s.setup.span t * s.setup.span) with hl | hl
  · have e := hT t ht hl
    exact (h.mono (s.probe_subset e)).envξ hs.smooth (hd _ e) x
  · have hf : t ∈ first s.setup.span (slabNo s.setup.span t) :=
      ⟨slabNo_le hs.span_pos t, by rw [add_comm]; exact sub_le_iff_le_add.mp hl⟩
    have he (a : ℝ) : D.env {s with xi := s.xi + inc a} (f a) t x = s.envBase t x := by
      rw [env_inc, Pi.add_apply, (hs.env_off D _ hf).eq_of_nhds,
        (hs.act_off _ hf).eq_of_nhds, Pi.zero_apply, add_zero]
    simp only [he, (hs.denvξ_off D _ _ _ hf).eq_of_nhds]
    exact hasDerivAt_const ..

end PathOK

namespace ListenOK

private theorem inc (ξ : Slots ℝ) (n : ℤ) (i : ℕ) :
    HasDerivAt (fun a : ℝ => (a • ξ) n i) (ξ n i) 0 := by
  simpa only [one_smul] using! (hasDerivAt_id' (0 : ℝ)).smul_const (ξ n i)

theorem signals (hu : D.ListenOK s u (s.probe n)) (hs : s.Smooth 1)
    (hv : OneNear (s.probe n) v) :
    Signals.HasSlope n (fun a => D.signals s (u + a • v)) (D.dsignals s u v) 0 := by
  simpa only [zero_smul, add_zero] using (hu.line hv).signals hs

theorem signalsξ (hu : D.ListenOK s u (s.probe n)) (hs : s.Smooth 1)
    (hv : OneNear (s.probe n) v) (ξ : Slots ℝ) :
    Signals.HasSlope n (fun a => D.signals {s with xi := s.xi + a • ξ} (u + a • v))
      (D.dsignalsξ s u v ξ) 0 := by
  simpa only [zero_smul, add_zero] using
    (hu.line hv).signalsξ (inc := fun a => a • ξ) hs (inc ξ n)

variable (hu : D.ListenOK s u (s.region T)) (hs : Shape 1 s) (hT : Listens s.setup.span T)
    (hv : OneNear (s.region T) v)
include hu hs hT hv

theorem envξ (ξ : Slots ℝ) (ht : t ∈ T) (x : V 3) :
    HasDerivAt (fun a : ℝ => D.env {s with xi := s.xi + a • ξ} (u + a • v) t x)
      (D.denvξ s u v ξ t x) 0 := by
  simpa only [zero_smul, add_zero] using
    (hu.line hv).envξ_region (inc := fun a => a • ξ) hs hT (fun n _ => inc ξ n) ht x

theorem env (ht : t ∈ T) (x : V 3) :
    HasDerivAt (fun a : ℝ => D.env s (u + a • v) t x) (D.denv s u v t x) 0 := by
  simpa only [smul_zero, add_zero] using hu.envξ hs hT hv 0 ht x

theorem evalξ (ξ : Slots ℝ) (ht : t ∈ T) {x : V 3}
    (hu₂ : ContDiffAt ℝ 2 u.uncurry (tx t x))
    (hv₂ : ContDiffAt ℝ 2 v.uncurry (tx t x))
    (hc : D.form.smoothAt (D.env s u t x, u t x)) :
    HasDerivAt (fun a : ℝ => D.eval {s with xi := s.xi + a • ξ} (u + a • v) t x)
      (D.devalξ s u v ξ t x) 0 := by
  have he (a : ℝ) : (u + a • v).j2 t x = u.j2 t x + a • v.j2 t x := by
    have h : ContDiffAt ℝ 2 (a • v).uncurry (tx t x) :=
      (contDiffAt_const (c := a)).smul hv₂
    rw [j2_add_at hu₂ h, j2_smul_at]
  let g (a : ℝ) := D.state {s with xi := s.xi + a • ξ} (u + a • v) t x
  have hz : g 0 = D.state s u t x := by simp only [g, zero_smul, add_zero]
  have hg : HasDerivAt g (D.denvξ s u v ξ t x, v.j2 t x) 0 := by
    apply (hu.envξ hs hT hv ξ ht x).prodMk
    simp only [he]
    apply HasDerivAt.const_add
    simpa only [one_smul] using! (hasDerivAt_id' (0 : ℝ)).smul_const (v.j2 t x)
  have hf := (Form.smoothAt.resid (z := D.state s u t x) hc).differentiableAt (by simp)
  exact (show HasFDerivAt D.form.resid (fderiv ℝ D.form.resid (D.state s u t x))
    (g 0) from (by rw [hz]; exact hf.hasFDerivAt)).comp_hasDerivAt _ hg

end ListenOK
end Doctrine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
