module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.SalonFuel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Salon.Air
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Salon

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Service tests and lamp

How to configure the lamp at our station, and get the desk APIs
(playback; sensor/window tests) given `Booth`, an internal API
for play reconstruction proved later. Also how to get accuracy
for these service tests from the scores of a limiting game.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Port
  Stabilization.Branching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control.Salon

/-!
## Interpreting passive scores

Pass from the actual weather contour to a Park test; then convert the
limiting scores for sensor and window probes to actual bounds, also
bridging to packaged complex coefficients.
-/

section Score

open Filter Ultra Loop
open scoped Topology ContDiff FastInstances

open Stabilization.Branching.Stab.Port.Control.Design SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole Stabilization
open scoped Cx

variable {n : ℕ}

/-! ### Complex coefficients -/

/-- Complex vector as a probe family. -/
def column : (Fin n → ℂ) →ₗ[ℂ] Cx (V n) where
  toFun x := Cx.ofLinear
    { toFun := fun w j => (w * x j).re
      map_add' := fun _ _ => funext fun _ => congrArg Complex.re (add_mul ..)
      map_smul' := fun z w => funext fun j => (congrArg Complex.re (smul_mul_assoc z w (x j))).trans
        (Complex.reCLM.map_smul z _) }
  map_add' _ _ := Cx.ext fun _ => funext fun _ => congrArg Complex.re (mul_add ..)
  map_smul' _ _ := Cx.ext fun _ => funext fun _ => congrArg Complex.re (mul_assoc ..).symm

lemma column_apply (x : Fin n → ℂ) (w : ℂ) (i) : column x w i = (w * x i).re := rfl

lemma column_real (x : V n) :
    column (fun i => x i) = Cx.single x :=
  Cx.ext fun w => by
    funext i
    simp [column_apply]

lemma norm_column (x : Fin n → ℂ) : ‖column x‖ ≤ ‖x‖ :=
  Cx.norm_le fun _ h => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (Complex.abs_re_le_norm _).trans ((norm_mul ..).trans_le
      ((mul_le_of_le_one_left (norm_nonneg _) h).trans (norm_le_pi_norm x i)))

lemma column_bound {x : Hy (Fin n → ℂ)} {β : Budget} (h : ‖x‖ ≲[β] 1) :
    ‖column x‖ ≲[β] 1 :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_column x))).trans h

/-! ### Test inputs -/

def normalize (i : Fin n) : Park.Ports n := (Pi.single i 1, 0)

def window (p : Fin n × Fin n) (t : ℝ) : Park.Ports n := (0, Pi.single p t)

lemma column_single (i : Fin n) (t : ℝ) :
    column (Pi.single i t) = Cx.single (Pi.single i t) := by
  rw [← column_real]
  exact congrArg _ (funext fun j => by simp [Pi.single_apply, apply_ite Complex.ofReal])

def target (P ε : ℝ) (z : ℂ) (m : Pole.Mat n) (i : Fin n) : Fin n → ℂ :=
  (z / sun P - 1) • Pi.single i 1 + ε • fun j => (m j i : ℂ)

lemma column_target (P ε : ℝ) (z : ℂ) (m : Pole.Mat n) (i : Fin n) :
    column (target P ε z m i) = ideal P ε z m i := by
  have s := column_single i 1
  rw [Complex.ofReal_one] at s
  rw [target, map_add, map_smul, s, column.map_smul_of_tower, column_real, ideal]

variable [Rig]

lemma prediction_normalize (P : ℕ) (t : Park.Trial n) (i : Fin n) :
    Park.prediction P t (normalize i) =
      (target (period P) (Park.eps n) t.2⁻¹ t.1.2 i,
        fun p => if p.1 = i then 1 else 0) := by
  apply Prod.ext
  · funext j
    simp [Park.prediction, Park.dream, normalize, Pi.single_apply, target]
  · simp [Park.prediction, normalize, Pi.single_apply]

lemma prediction_window (P : ℕ) (t : Park.Trial n) (p) (w) :
    Park.prediction P t (window p w) = (Pi.single p.2 w, 0) := by
  rcases p with ⟨k,l⟩
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases h : j = l <;> simp [Park.prediction, Park.dream, window, Pi.single_apply, h]

variable {I : Type}

namespace Game.Score

variable {g : Game I n} {v : Hy (Park.Ports n)} (s : g.Score v)

include s

lemma bounded_column : ‖column v.1‖ ≲ 1 := by
  obtain ⟨_, n, _⟩ := s
  exact (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_column _))).trans
    (near_bound n.fst)

variable {α : ℝ} (nonneg : 0 ≤ g.η) (gap : g.η * 2 < α)
include nonneg gap

lemma actual (bound : ‖g.entry‖ ≤ 2) {u : Hy (Park.Ports n)}
    (t : u ≈> Park.prediction g.P g.test g.entry) :
    Ev (‖column v.1 - column u.1‖ ≤ α ∧ ∀ p, ‖v.2 p - u.2 p‖ ≤ α) := by
  obtain ⟨_, n, le⟩ := s
  have e := (n.sub t).norm.ev_lt (.const α)
    ((le.trans (mul_le_mul_of_nonneg_left bound nonneg)).trans_lt gap)
  refine e.mono fun h => ⟨?_, fun p =>
    (norm_le_pi_norm (v-u).2 p).trans ((norm_snd_le _).trans h.le)⟩
  rw [← map_sub]
  exact (norm_column _).trans ((norm_fst_le _).trans h.le)

lemma sound {i} (e : g.entry = normalize i) {z : Hy ℂ} {m : Hy (Pole.Mat n)}
    (nz : z ≈> g.test.2⁻¹) (nm : m ≈> g.test.1.2) :
    Ev (‖column v.1 - ideal (period g.P) (Park.eps n) z m i‖ ≤ α ∧
      ∀ p, ‖v.2 p - if p.1 = i then 1 else 0‖ ≤ α) := by
  let f (p : ℂ × Pole.Mat n) := target (period g.P) (Park.eps n) p.1 p.2 i
  have cf : Continuous f := by unfold f target; fun_prop
  have b : ‖g.entry‖ ≤ 2 := by norm_num [e, normalize, Prod.norm_def, Pi.norm_single]
  have n : (f (z,m), (fun p => if p.1 = i then 1 else 0)) ≈> Park.prediction g.P g.test g.entry := by
    rw [e, prediction_normalize]
    exact ((nz.prodMk nm).map_nhds cf.continuousAt).prodMk (.const _)
  filter_upwards [s.actual nonneg gap b n] with _ h
  rw [← column_target]
  exact h

lemma send {p} {t : Hy ℝ} {t₀} (e : g.entry = window p t₀) (b : |t₀| ≤ 2)
    (nt : t ≈> t₀) :
    Ev (‖column v.1 - Cx.single (Pi.single p.2 t)‖ ≤ α) := by
  have le : ‖g.entry‖ ≤ 2 := by simpa [e, window, Prod.norm_def, Pi.norm_single] using b
  have n : (Pi.single p.2 (t:ℂ), 0) ≈> Park.prediction g.P g.test g.entry := by
    rw [e, prediction_window]
    exact (nt.map_nhds (((ContinuousLinearMap.single ℝ (fun _ => ℂ) p.2).continuous.comp
      Complex.continuous_ofReal).continuousAt)).prodMk (.const _)
  simp only [← column_single]
  exact (s.actual nonneg gap le n).left

end Game.Score

/-! ### Limit tests from actual pinned parameters -/

structure Climate (P : ℕ) (r : ℝ) (b : Bool) (m : Hy (Pot n)) (z : Hy ℂ) (t : Park.Trial n) :
    Prop where
  test : t ∈ Park.Tests P r b
  pot : m ≈> t.1
  small : Ev (‖m‖ ≤ 6)
  near : z ≈> t.2⁻¹
  q : z⁻¹ ≈> t.2
  nz : Ev (z ≠ 0)
  disk : Ev (Disk P z⁻¹)

lemma climate {P : ℕ} {r R : ℝ} {b : Bool} {θ : Turf} {τ : Take θ}
    (e : period P = τ.P) (gamma : Rig.γ = τ.γ) (rp : 0 < r) (large : r ≤ R)
    {m : Hy (Pot n)} {z : Hy ℂ} (pin : Ev (τ.Pinning R m z b)) :
    ∃ t, Climate P r b m z t := by
  simp only [Take.Pinning, ev_and] at pin
  obtain ⟨low, mat, band, edge, reg⟩ := pin
  have sm : Ev (‖m‖ ≤ 6) := (low.and mat).mono fun h =>
    max_le ((abs_of_nonneg h.1.1).trans_le (h.1.2.trans (by norm_num))) h.2
  obtain ⟨m₀, hm⟩ := exists_near_of_norm_le sm
  obtain ⟨z₀, hz⟩ := exists_near_of_norm_le (band.mono fun h => h.2)
  have nz : z₀ ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le
    (hz.norm.closed isClosed_Icc band).1)
  have hi := hz.inv nz
  have disk : Ev (Disk P z⁻¹) := band.mono fun h => by
    rw [Disk, growth, norm_inv, e, gamma]
    simpa only [← Real.exp_neg, neg_mul, neg_neg] using inv_anti₀ (Real.exp_pos _) h.1
  refine ⟨(m₀,z₀⁻¹), ?_, hm, sm, by simpa, hi, hz.ev_ne (.const 0) nz, disk⟩
  refine ⟨⟨⟨⟨hm.fst.closed isClosed_Icc low, hm.snd.norm.le (.const _) mat⟩,
      hi.norm.le (.const _) disk⟩, ?_⟩, ?_⟩
  · have osc := (hz.sub (Near.const (sun τ.P : ℂ))).norm
    cases b
    · simp only [Park.Zone, Set.mem_ofPred_eq, inv_inv, e]
      exact fun ne => (Near.const _).le osc (reg.mono fun h => h ne)
    · simp only [Park.Zone, Set.mem_ofPred_eq, inv_inv, e]
      exact ⟨ev_const.mp reg.left, hm.fst.eq_of_const reg.right.left,
        osc.le (.const _) reg.right.right⟩
  · rcases ev_or.mp edge with a|a
    · exact Or.inl (hm.fst.eq_of_const a)
    · exact Or.inr (by simpa only [norm_inv, hz.norm.eq_of_const a] using inv_anti₀ rp large)

lemma Climate.level {P : ℕ} {r : ℝ} {b : Bool} {m : Hy (Pot n)} {z : Hy ℂ} {t}
    (h : Climate P r b m z t) {L : Pot n →L[ℝ] ℝ} (le : ‖L‖ ≤ 1/6) :
    Ev (|L m| ≤ 8) :=
  h.small.mono fun e => (L.le_opNorm _).trans
    ((mul_le_mul le e (norm_nonneg _) (by norm_num)).trans (by norm_num))

end Score

/-!
## Tests available through the macro controller

Interface to separate constructing the lamp and using the desk
from reconstructing the play. Besides the laser devices we can
supply passive programs and then, for pure tests, measure the
result through passive ports, getting predictions.
-/

section Service

open Filter Ultra Loop
open scoped Topology ContDiff FastInstances

open Stabilization SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.GlobalK Stabilization.Branching.Stab.Port.Control.Transport
open scoped Cx
variable {n : ℕ} {θ : Turf}

/-- Passive sends. -/
structure Program (n : ℕ) where
  pen : Passive n → Pen
  emit : Passive n → Force

def Program.valid (σ : Scale) (s : Show θ) (extra : Passive n → Node)
    (T scale : Passive n → ℝ) (entry : Park.Ports n) (p : Hy (Program n)) :=
  ∀ i, Shot σ s.site.i s.u.uncurry (extra i) (T i) (power scale entry i)
    (p.pen i) (p.emit i)

def Program.loom (p : Program n) (P : ℝ) (z : ℂ) (v : Fin n → ℂ) (i : Passive n) :=
  Transport.pulse P z (atom (p.emit i) (Cx.probeReal (fader v i)))

def Program.drive (p : Program n) (P : ℝ) (z : ℂ) (v : Fin n → ℂ) : Wire :=
  ∑ i, (p.loom P z v i).total

def tolerance (n : ℕ) := Probe.error n (Park.eps n)

lemma tolerance_pos (n : ℕ) : 0 < tolerance n := by
  unfold tolerance Probe.error Park.eps
  positivity

def eta (n : ℕ) := tolerance n / 4

lemma eta_pos (n : ℕ) : 0 < eta n := div_pos (tolerance_pos _) (by norm_num)

lemma eta_gap (n : ℕ) : eta n * 2 < tolerance n := by
  unfold eta; linarith [tolerance_pos n]

structure Measures (s : Show θ) (a : Node) (cg : ℝ)
    (song : Hy (Cx (Song θ))) (v : Hy ℂ) : Prop where
  reading : Ev (∀ w, cg * fixedTest s.site.shell a (s.portRead (song w)) = (w * v).re)
  reads {x : Hy Sky} (hx : x ≈> a.spot s.site.i 0) :
    Ev (∀ w, Sky.Reads s.site.i (fun t => (s.slots t).frame)
      (s.portVary (song w)) x (s.portRead (song w) x))
  cd {x : Hy Sky} (hx : x ≈> a.spot s.site.i 0) :
    Ev (∀ w, ContDiffAt ℝ ∞ (s.portRead (song w)) x)
  jet {x : Hy Sky} (hx : x ≈> a.spot s.site.i 0) (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    AllJetAt .base 1 (s.portRead (song w)) x

/-- Output measurements in a pure bordered test. -/
structure Report (s : Show θ) (extra : Passive n → Node) (cg : Passive n → ℝ)
    (entry : Park.Ports n) (pot : Hy (Pot n)) (z : Hy ℂ) (p : Hy (Program n))
    (v : Hy (Fin n → ℂ)) (song : Hy (Cx (Song θ))) (u : Hy (Passive n → ℂ)) : Prop where
  bound : ‖column v‖ ≲ 1
  measures (i : Passive n) :
    Ev (p.pen i = 0) → Measures s (extra i) (cg i) song (u i)
  sensors : Ev (∀ i, u (.sensor i) = entry.1 i)
  normalize {i} : entry = normalize i →
    Ev (‖column v - ideal s.P (Park.eps n) z pot.2 i‖ ≤ tolerance n ∧
      ∀ j, ‖u (.win j) - if j.1 = i then 1 else 0‖ ≤ tolerance n)
  window {j t} : entry = window j t → |t| ≤ 2 → ∀ t' : Hy ℝ, t' ≈> t →
    Ev (‖column v - Cx.single (Pi.single j.2 t')‖ ≤ tolerance n)

variable [Tracks]

def Service (K : Key) (s : Show θ)
    (δ r : Hy ℝ) (dev : Fin K.count → Hy Device)
    (k : Park.Knurl (Fin K.count) n) (radius : ℝ)
    (extra : Passive n → Node) (T : Passive n → ℝ) : Prop :=
  ∀ {border : Bool} {R : ℝ}, radius ≤ R →
  ∀ {pot : Hy (Pot n)} {z : Hy ℂ}, Ev (s.Pinning R pot z border) →
  ∀ {entry}, (border = false → entry = 0) →
  ∀ {p : Hy (Program n)}, Program.valid K.ω s extra T k.sendScale entry p →
  ∀ {F : Hy Wire}, K.Twined z F →
  ∀ (y : Bool → Fin K.count → Hy (Label → ℝ)), (∀ b i, Offset K.ω.sub (y b i)) →
  ∃ (v : Hy (Fin n → ℂ)) (song : Hy (Cx (Song θ))),
    (∀ W : Hy Wire, Ev (W = F + p.drive s.P z v) →
      ∃ poles Z, K.Broadcast s δ r dev z (fun i => k.intensity i pot) W y song poles Z) ∧
    ‖column v‖ ≲[K.ω.sub] 1 ∧ (border = false → Ev (v = 0)) ∧
    (border = true → Ev (F = 0 ∧ ∀ b i, y b i = 0) → ∃ u : Hy (Passive n → ℂ),
      Report s extra k.readScale entry pot z p v song u)

/-- On-board settings. -/
def knurl [Base] (e : Cal.Env) : Park.Knurl (Fin (Base.count e)) e.n :=
  ⟨Base.gain e, Base.level e, Base.readScale e, Base.sendScale e⟩

class Booth [Requested] [Base] [Layout] [Laser.Plan] [Laser.Fill.Rim] : Prop where
  runs {e : Cal.Env} (he : Requested.valid e)
    {M : Wedge.Mold} {σ : Scale} {δ r : Hy ℝ} {dev : Fin (Base.count e) → Hy Device}
    (set : Settings e M σ δ r dev) :
    (∀ i, (socket e M σ 1).Pocket i δ r (dev i)) ∧
    Service (socket e M σ 1) (Base.show0 e) δ r dev
      (knurl e) (Base.radius e) (Layout.extra e) (Layout.duration e)

end Service

/-!
## Desk outputs

Configure passive programs at our layout. Construct the actuator
lamp by packet sends, and match its forcing (and possible prompt)
to the play. Obtain macro playback and both probe tests.
-/

section Lamp

open Filter Ultra Loop
open scoped Topology ContDiff FastInstances

open Stabilization SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.GlobalK Stabilization.Branching.Stab.Laser.Ray.Layout SmoothBranching.Stab.Laser.Ray.Layout Pigment
open Stabilization.Branching.Stab.Port.Control.Transport hiding pulse
open scoped Cx

/-! ### Layer the passive sends -/

variable {n : ℕ}
local notation "Pair" n => Fin n × Fin n

def layer {E : Type} [Zero E] (act : Fin n → E) (win : (Pair n) → E) :
    Passive n → E
  | .sensor _ => 0
  | .act i => act i
  | .win j => win j

def reels (b : Pole.Emitter n) (pen : Fin n → Pen)
    (F : (Pair n) → Force) (ρ : (Pair n) → Pen) : Program n :=
  ⟨layer pen ρ, layer b.emit F⟩

def effect (P : ℝ) (z : ℂ) (F : Force) : Wire :=
  (Transport.pulse P z (atom F (Cx.probeReal 1))).total

lemma atom_zero (b : Cx ℝ) : atom 0 b = 0 :=
  Cx.ext fun _ => by rw [atom_apply, smul_zero]; rfl

lemma effect_zero (P : ℝ) (z : ℂ) : effect P z 0 = 0 := by
  rw [effect, atom_zero, repeat_zero]

lemma column_at (v : Fin n → ℂ) (i) : (column v).at i = Cx.probeReal (v i) :=
  Cx.ext fun _ => (Cx.probeReal_apply ..).symm

lemma prompt_eq {P T : ℝ} (hp : 0 < P) {F : Force} (g : (Probe.single P T F).Good)
    (z) : Probe.prompt P T F z = effect P z F := by
  rw [Probe.prompt, send_eq hp g, Fin.sum_univ_one, ← column_real, column_at,
    Complex.ofReal_one, effect]
  rfl

lemma drive_eq {P : ℝ} (hp : 0 < P) {b : Pole.Emitter n} (g : b.Good)
    (pen F ρ z v) : (reels b pen F ρ).drive P z v =
      (∑ j, effect P z (F j)) + b.send P z (column v) := by
  rw [Program.drive, Fintype.sum_sum_type, Fintype.sum_sum_type, send_eq hp g]
  simp only [Program.loom, reels, layer, atom_zero, repeat_zero, Finset.sum_const_zero, zero_add,
    column_at]
  exact add_comm ..

lemma effect_one (P : ℝ) (z : ℂ) (j : Pair n) (F : Force) :
    ∑ k, effect P z ((Pi.single j F : _ → Force) k) = effect P z F := by
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), Pi.single_eq_same]
  intro k _ ne
  rw [Pi.single_eq_of_ne ne, effect_zero]

/-! ### Building the lamp -/

variable [Base] [Layout] [Laser.Plan] [Laser.Fill.Rim] {e : Cal.Env}

local notation "s" => Base.show0 e

def Bulb (e : Cal.Env) (i : Passive e.n) : ℂ → Hy Pen → Hy Force → Prop :=
  Shot Laser.pulse (Base.show0 e).site.i (Base.show0 e).u.uncurry
    (extra e i) (duration e i)

lemma Bulb.fresh [Pigment.API] (a : Almanac e) {i u ρ F} (b : Bulb e i u ρ F) :
    Fresh Laser.pulse (path e i) F := Shot.fresh b (a.clear i).cruise.toStroke

lemma Almanac.light [Pigment.API] (a : Almanac e) (i) (t : ℝ) :
    ∃ (ρ : Hy Pen) (F : Hy Force), Bulb e i t ρ F := by
  obtain ⟨F, ρ, h⟩ := Pigment.API.packet (σ := Laser.pulse)
    (q := (s).u.uncurry) (T := duration e i) (a.clear i).node (Bound.const t)
  exact ⟨ρ, F, t, Near.const _, h⟩

structure Cabinet (e : Cal.Env) (b : Hy (Emitter e.n)) (pen : Hy (Fin e.n → Pen)) :
    Prop where
  almanac : Almanac e
  light (i : Fin e.n) : Bulb e (.act i) (Base.sendScale e (.act i)) (pen i) (b.emit i)
  fuel : Emitter.Fueled e b
  eps : Ev (b.eps = Park.eps e.n)

lemma Almanac.cabinet [Pigment.API] (a : Almanac e) :
    ∃ (b : Hy (Emitter e.n)) (pen : Hy (Fin e.n → Pen)), Cabinet e b pen := by
  choose pen F h using fun i => a.light (.act i) (Base.sendScale e (.act i))
  obtain ⟨W,wide⟩ := (Set.finite_range (fun i => (s).P + duration e (.act i))).bddAbove
  refine ⟨batch (Park.eps _) W (fun i => F i), (fun i => pen i), a, h, ?_, .of_forall rfl⟩
  refine a.fueled Passive.act (fun i => (h i).fresh a)
    (by unfold Park.eps; positivity) ?_ (fun i => wide ⟨_, rfl⟩)
  unfold Park.eps
  gcongr
  norm_num

variable [Requested]

class Lantern [Lamp] : Prop where
  cabinet {e : Cal.Env} (he : Requested.valid e) :
    ∃ pen : Hy (Fin e.n → Pen), Cabinet e (Lamp.source e) pen

@[instance_reducible]
def makeLamp : Lamp :=
  letI : Nonempty Lamp := ⟨⟨fun _ => default⟩⟩
  Classical.epsilon (@Lantern _ _ _ _ _)

theorem makeLantern [Cal.SiteCore] [Cal.SiteData] [Stage] [Cal.HeaderFace] [StoryAPI]
    [RenderBaseAPI] [Layout.Basic] [Layout.ClearanceAPI] [PoolAPI] [Pigment.API] :
    @Lantern _ _ _ _ _ makeLamp := by
  have get (e : Cal.Env) : ∃ b : Hy (Emitter e.n), Requested.valid e →
      ∃ pen : Hy (Fin e.n → Pen), Cabinet e b pen := by
    by_cases he : Requested.valid e
    · exact (almanac he).cabinet.imp fun _ h _ => h
    · exact ⟨default, fun h => (he h).elim⟩
  choose b h using get
  let : Nonempty Lamp := ⟨⟨fun _ => default⟩⟩
  let : Lamp := ⟨b⟩
  exact Classical.epsilon_spec ⟨this, ⟨fun {e} => h e⟩⟩

variable [Lamp] [Lantern]

theorem makeLampAPI : Lamp.API where
  good he := (Lantern.cabinet he).choose_spec.fuel
  eps he := (Lantern.cabinet he).choose_spec.eps

/-! ### Programs at the desk -/

local notation "lamp" => Lamp.source e
local notation "Win" => Fin e.n × Fin e.n

def Films (e : Cal.Env) (x : Park.Ports e.n) (F : Hy ((Fin e.n × Fin e.n) → Force)) (ρ : Hy ((Fin e.n × Fin e.n) → Pen)) :=
  ∀ j, Bulb e (.win j) (Base.sendScale e (.win j) * x.2 j) (ρ j) (F j)

omit [Requested] [Lamp] [Lantern] in
lemma dark (x : Park.Ports e.n) (empty : x.2 = 0) : Films e x 0 0 := by
  intro j
  rw [empty, Pi.zero_apply, mul_zero]
  exact Shot.zero

variable {pen : Hy (Fin e.n → Pen)}

omit [Requested] [Lantern] in
lemma Cabinet.valid (c : Cabinet e lamp pen)
    {x} {F : Hy (Win → Force)} {ρ : Hy (Win → Pen)}
    (h : Films e x F ρ) :
    Program.valid Laser.pulse s (extra e) (duration e) (Base.sendScale e)
      x (reels lamp pen F ρ) := by
  rintro (_ | i | j)
  · exact Shot.zero
  · exact c.light i
  · exact h j

omit [Requested] [Lantern] in
lemma Cabinet.drive_dark (c : Cabinet e lamp pen)
    (z : Hy ℂ) (v : Hy (Fin e.n → ℂ)) :
    Ev ((reels lamp pen 0 0).drive (s).P z v = (lamp).send (s).P z (column v)) := by
  filter_upwards [c.fuel.good] with _ g
  rw [drive_eq (show 0 < (s).P from c.almanac.geo.P_pos) g]
  simp [effect_zero]

variable [Tracks] [Booth]

theorem makeDeskAPI : DeskAPI where
  pocket he _ _ _ _ _ set := (Booth.runs he set).1
  playback {e} he _ _ _ _ set _ large _ pot z pin := by
    intro F tw y cheap
    obtain ⟨_, c⟩ := Lantern.cabinet he
    obtain ⟨v, song, play, bound, zero, _⟩ := (Booth.runs he set).2 large pin (fun _ => rfl)
      (c.valid (dark 0 rfl)) tw y cheap
    obtain ⟨_, _, ok⟩ := play _ ((c.drive_dark z v).mono fun eq => congrArg (F + ·) eq.symm)
    refine ⟨song, _, _, column v, ok, fun h => (zero h).mono fun e => ?_, bound⟩
    change column v = 0
    rw [e, map_zero]

open Pole.Probe

omit [Requested] [Laser.Plan] [Laser.Fill.Rim] [Lamp] [Lantern] [Tracks] [Booth] in
lemma Measures.listens {i a v}
    (h : Measures s (extra e i) (Base.readScale e i) a v) : Listens e i a :=
  ⟨fun _ => h.reads, fun _ => h.cd, fun _ => h.jet⟩

omit [Lamp] [Lantern] in
lemma test (he : Requested.valid e) (b : Config e) {x : Park.Ports e.n}
    {p : Hy (Program e.n)}
    (valid : Program.valid Laser.pulse s (extra e) (duration e) (Base.sendScale e) x p) :
    ∃ (v : Hy (Fin e.n → ℂ)) (a : Hy (Cx (Song e.θ))) (u : Hy (Passive e.n → ℂ)),
      Report s (extra e) (Base.readScale e) x b.pot b.z p v a u ∧
      ∀ F : Hy Wire, Ev (F = p.drive (s).P b.z v) → b.plays F a := by
  have tw : (socket e b.mold Laser.pulse 1).Twined b.z 0 :=
    ⟨.of_forall Now.zero, .of_forall (fun _ _ => rfl), fun _ _ _ _ => AllJetAt.zero⟩
  obtain ⟨v, a, play, _, _, hear⟩ := (Booth.runs he b.settings).2 b.large b.pin
    (by simp) valid tw (fun _ _ => 0) (fun _ _ _ _ => JAt.zero)
  obtain ⟨u, report⟩ := hear rfl (.of_forall ⟨rfl, fun _ _ => rfl⟩)
  exact ⟨v, a, u, report, fun F eq => play F (eq.mono fun e => e.trans (zero_add _).symm)⟩

theorem sound (he : Requested.valid e) (b : Config e) (i : Fin e.n) :
    ∃ c a, Sounded b i c a := by
  obtain ⟨pen, lampOK⟩ := Lantern.cabinet he
  obtain ⟨v, a, u, report, play⟩ := test he b (lampOK.valid (dark (normalize i) rfl))
  have sensor (j) := report.measures (.sensor j) (.of_forall rfl)
  have win (j) := report.measures (.win j) (.of_forall rfl)
  refine ⟨column v, a, report.bound, ?_, play _ ((lampOK.drive_dark b.z v).mono Eq.symm),
    fun j => (sensor j).listens, ?_, fun j => (win j).listens, ?_⟩
  · filter_upwards [report.normalize rfl, lampOK.eps] with _ h eps
    rw [eps]
    exact h.1
  · intro j
    filter_upwards [(sensor j).reading, report.sensors] with _ rd eq w
    rw [reading, rd, eq]
    by_cases h : j = i <;> simp [normalize, h]
  · intro p
    filter_upwards [(win p).reading, report.normalize rfl, lampOK.eps] with _ rd h eps
    rw [eps, reading, rd, one_mul]
    refine le_trans ?_ (h.2 p)
    split
    · exact Complex.abs_re_le_norm (_ - 1)
    · exact Complex.abs_re_le_norm (_ - 0)

omit [Requested] [Tracks] [Lamp] [Booth] [Lantern] in
lemma sending (p : Win) {t₀ : ℝ} {F : Hy Force} {ρ : Hy Pen}
    (send : Bulb e (.win p) (Base.sendScale e (.win p) * t₀) ρ F) :
    Films e (window p t₀) (Pi.single p F) (Pi.single p ρ) := by
  intro j
  by_cases h : j = p
  · simpa [window, h]
  · simp only [window, Pi.single_eq_of_ne h, mul_zero]
    exact Shot.zero

theorem send_test [Pigment.API] (he : Requested.valid e) (b : Config e)
    (p : Win) (t : Hy ℝ) (le : Ev (|t| ≤ 2))
    (F : Hy Force)
    (pack : Packet Laser.pulse s (extra e (.win p)) (duration e (.win p))
      (Base.sendScale e (.win p) * t) F) :
    ∃ c a, Reply b p.2 (duration e (.win p)) t F c a := by
  obtain ⟨pen, lampOK⟩ := Lantern.cabinet he
  obtain ⟨t₀, n⟩ := exists_near_of_norm_le (x := t) le
  obtain ⟨ρ, send⟩ : ∃ ρ : Hy Pen, Bulb e (.win p) (Base.sendScale e (.win p) * t₀) ρ F := by
    refine Shot.of_packet pack ?_
    simp only [Complex.ofReal_mul]
    exact (Near.const _).mul (n.map_nhds Complex.continuous_ofReal.continuousAt)
  obtain ⟨v, a, u, report, play⟩ := test he b (lampOK.valid (sending p send))
  have fuel : Emitter.Fueled e (single (s).P (duration e (.win p)) F) :=
    lampOK.almanac.fueled (fun _ => .win p) (fun _ => send.fresh lampOK.almanac)
      (by norm_num) (by norm_num) (fun _ => le_add_of_nonneg_right zero_le_one)
  refine ⟨column v, a, report.bound, ?_, play _ ?_, fuel⟩
  · have le₀ := n.norm.le (.const _) le
    filter_upwards [report.window rfl le₀ t n, lampOK.eps] with _ h eps
    rw [eps]
    exact h
  · have hp : 0 < (s).P := lampOK.almanac.geo.P_pos
    filter_upwards [fuel.good, lampOK.fuel.good] with _ g l
    rw [drive_eq hp l, prompt_eq hp g, effect_one]

theorem makeProbeAPI [Pigment.API] : Probe.API where
  sound := sound
  send he b p _ h t le F pack := by
    subst_vars
    exact send_test he b p t le F pack

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Stab.Port.Control.Salon.makeLamp
  SmoothBranching.Stab.Port.Control.Salon.makeLantern
  SmoothBranching.Stab.Port.Control.Salon.makeLampAPI
  SmoothBranching.Stab.Port.Control.Salon.makeDeskAPI
  SmoothBranching.Stab.Port.Control.Salon.makeProbeAPI

end Lamp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Salon
