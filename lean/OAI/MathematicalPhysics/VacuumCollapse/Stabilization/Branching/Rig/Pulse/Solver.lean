module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.PlaneSolve
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Scenery
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# Linear solver theory

From plane solving and cone steps, build curved solver.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Zoom Bench
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4

/-!
## Window into the vertex

Size bookkeeping and rescaling between patch and plane.
A `Landing` is the package of hypotheses for estimates at a point
of a patch.

-/

section
open scoped SmoothBranching.RealArith

section

variable {I : Type*} [TopologicalSpace I] {K : Hy (Set I)}
  {D : Hy (I → Set X)} {f : Hy (I → Fabric)}

lemma Travels.focus (hf : Streams K f) : Travels K D f :=
  fun _ ht _ _ => hf ht (.of_forall (mem_univ _))

lemma Travels.blow (hf : Streams K f) (c : Hy ℝ) :
    Streams K (fun t => Pulse.blow c (f t)) := by
  intro t ht z _
  exact (Arrives.fixed (v := fun x => c • x) fun _ =>
    .of_forall (contDiffAt_id.const_smul _)).andThen (hf ht (.of_forall (mem_univ _)))

end

section

variable [Zoom] [Depth] [Early]

omit [Early] in
lemma r_power (hK : Std 0 Depth.K) : ∃ m : ℕ, Ev (r = b ^ m) :=
  let ⟨m,e⟩ := std_zero_iff.mp hK
  ⟨m,e.mono fun e => by rw [r,e]⟩

omit [Zoom] [Depth] [Early] in
lemma budget_pow {β : Budget} {x : Hy ℝ} (hx : x ≲[β] 1) (m : ℕ) :
    x ^ m ≲[β] 1 := by simpa only [one_pow] using hx.pow m

omit [Zoom] [Depth] [Early] in
lemma budget_pow' {β : Budget} {x : Hy ℝ} (hx : x ≐[β] 1) (m : ℕ) :
    x ^ m ≐[β] 1 :=
  ⟨budget_pow hx.1 m, by simpa only [one_pow] using hx.2.pow m⟩

lemma r_poly (hK : Std 0 Depth.K) : r ≐[poly] 1 :=
  let ⟨m,e⟩ := r_power hK
  by ugrow [e,budget_pow' b_tick.2.2 m]

lemma inv_yes : Ev (0 < r⁻¹) :=
  r_pos.mono fun e => inv_pos.mpr e

lemma inv_r : Ev (1 = r⁻¹ * r) :=
  r_pos.mono fun e => (inv_mul_cancel₀ e.ne').symm

lemma inner_eps (z : Hy X) :
    Ev (1 / R 1 (r⁻¹ • z) = ε z) := by
  filter_upwards [homogeneity inv_yes inv_r z] with _ e
  rw [e.1, ← div_div, one_div, inv_inv]

end

variable [Zoom] [Depth] [Bench]

structure Landing (A : Hy Lot) (t : Hy Seat) (z : Hy X) : Prop where
  depth : Std 0 Depth.K
  sweep : Sweep A
  seat : Ev (t ∈ seats A)
  mem : Ev (z ∈ patchSet A t)

def Window (z : Hy X) : Prop := Ev (rad z < δ)

def Heart (z : Hy X) : Prop := Ev (rad z ≤ δ/8)

def hatch : Hy (X → ℝ) :=
  Separator.gate (δ / 4) {x | rad x ≤ δ/8}

variable {A : Hy Lot} {t : Hy Seat} {z : Hy X} (p : Landing A t z)

omit [Zoom] [Depth] in
lemma Heart.hatch_one (h : Heart z) : Ev (hatch =ᶠ[𝓝 z] 1) :=
  h.mono fun e => Separator.gate_one _ e

variable [Brief]

lemma Window.place (h : Window z) (A : Hy Lot) (t : Hy Seat) :
    Ev (z ∈ Bench.center (useKit A t) (lift0 t)) := by
  filter_upwards [Ω_ball,δ_pos,h] with _ g d e
  exact ⟨g _ _ _ (by rarith [d,e]),by rarith [d,e]⟩

lemma Window.patch (h : Window z) (A : Hy Lot) (t : Hy Seat) :
    Ev (z ∈ patchSet A t) :=
  (h.place A t).mono fun e => e.1

omit [Zoom] [Depth] in section

lemma Heart.window (h : Heart z) : Window z := by
  filter_upwards [h,δ_pos] with _ e d
  rarith [d,e]

lemma hatch_zero (h : ¬ Window z) : Ev (hatch =ᶠ[𝓝 z] 0) := by
  filter_upwards [ev_not.mpr h,δ_pos] with _ e d
  refine Separator.gate_zero (by positivity) fun y hy => ?_
  have i := rad_le (z-y)
  rw [show (↑(4:ℕ):ℝ) = 2^2 by norm_num, Real.sqrt_sq (by rarith), ← dist_eq_norm] at i
  rarith [d,e,show rad y ≤ δ/8 from hy,i, rad_sub_rad_le z y]

end

lemma hatch_cut {f : Hy (Seat → Fabric)} (hf : journey A f) :
    Streams (seats A) (fun t => hatch • f t) := by
  intro t ht z _
  by_cases h : Window z
  · have g := hf ht (h.patch A t)
    exact (gate_arrives _ ht (.of_forall (.of_forall fun _ => rfl)) _).smul g
  refine Arrives.zero.congr ht ?_
  exact (hatch_zero h).mono fun e => (tendsto_snd.eventually e).mono fun x ex => by
    change 0 = hatch x.2 • f x.1 x.2
    rw [ex,Pi.zero_apply,zero_smul]

variable [Early] [Slow]

lemma Window.light (h : Window z) : tail r z ≐[subp] 1 :=
  tail_nook (by
    filter_upwards [h,δ_pos] with _ e d
    show rad z < 48 * δ
    rarith [d,e])

omit [Slow] in
lemma heart_of_tiny (h : R r z ≺[subp] 1) : Heart z := by
  have k : Ev (R r z ≤ δ / 8) := by ugrow [h,mac_subp,δ_tick]
  exact k.mono fun e => (rad_le_R r z).trans e

namespace Landing

include p

lemma narrow : R r z ≲[subp] 1 := Ω_R p.mem

lemma hatch_reg : Pulse.Reg subp r 1 hatch z :=
  ((plot_disk r_pos subp z).mono p.narrow).comp_left
    (Separator.gate_jet (by ugrow [mac_subp,δ_tick]) _ _)

lemma inner : Pulse.flat (r⁻¹ • z) ≤ subp :=
  FlatCost.of_poly b_huge (by
    tempoB [p.narrow,r_poly p.depth,homogeneity inv_yes inv_r z])

lemma waver (h : Window z) :
    Waver subp (R r z) (recoil (R r z)) (fun _ => cloth A t) (0:Hy ℝ) z :=
  SetUp.patch_waver p.sweep p.seat (h.place A t) _

lemma medium [SceneTheory] :
    Medium subp r (tail r z) (cloth A t) z :=
  (venue_sky p.sweep).medium p.seat p.mem

lemma tick :
    R r z ≲[subp] 1 ∧
    Ev (0 < r ∧ r ≤ d r z ∧ d r z ≤ R r z) ∧
    Ev (1 ≤ tail r z ∧ ε z = r / R r z) ∧
    Ev (0 < recoil (R r z)) ∧ recoil (R r z) ≲[subp] R r z ∧
      (R r z)^2 ≲[subp] recoil (R r z) :=
  ⟨p.narrow, sizes r_pos z, .of_forall ⟨one_le_tail .., rfl⟩,
    recoil_bounds (positive_R r_pos z) p.narrow⟩

lemma wide (h : ¬ Heart z) : R r z ≐[subp] 1 :=
  ⟨p.narrow, not_not.mp (mt heart_of_tiny h)⟩

variable {L : ℝ} {a : Prop} {B : Hy ℝ} {f : Hy Fabric}

lemma take_signal (h : Window z)
    (hf : FlatSignal (seatPlan A t) L (r⁻¹ • z) a B f) :
    SkySignal A t L z a B (blow r⁻¹ f) :=
  ((signal_blow inv_yes inv_r (hf.mono_budget p.inner)).attenuate
      (quiet_scale inv_yes inv_r).mpr id).change (by ugrow [h.light])

lemma shade
    (hf : FlatSignal (seatPlan A t) L (r⁻¹ • z) a B f) :
    SkySignal A t L z a B (hatch • blow r⁻¹ f) := by
  by_cases h : Window z
  · exact ((p.take_signal h hf).smul p.hatch_reg r_pos).mono (by ugrow [])
  · refine (Signal.zero r_pos).congr ?_
    exact (hatch_zero h).mono fun e => e.mono fun x ex => by
      rw [Pi.smul_apply',ex,Pi.zero_apply,zero_smul,Pi.zero_apply]

lemma take_drive (h : Window z)
    (hf : FlatDrive (seatPlan A t) L (r⁻¹ • z) a B f) :
    SkyDrive A t L z a B (r⁻¹ ^ 2 • blow r⁻¹ f) :=
  (((drive_blow inv_yes inv_r (hf.mono_budget p.inner)).attenuate
      (quiet_scale inv_yes inv_r).mpr id).const_smul .rfl).change (by ugrow [h.light])

lemma compare_lin [SceneTheory] [Gravity.API] [Calibrated] [CovarianceAPI]
    {q : Prop} (h : Window z) (hf : Signal subp r (tail r z) z q a B f) :
    Drive subp r (tail r z) z q a (recoil (R r z) * B)
      (Lin (cloth A t) f - Lin 1 f) :=
  (p.medium.lin_waver (B := B) (p.waver h)
    (hf.change (by ugrow [h.light]))).change (by ugrow [h.light])

end Landing

omit [Zoom] [Depth] [Early] [Slow] [Brief] in
lemma Heart.hatch (h : Heart z) (f : Hy Fabric) :
    Ev (hatch • f =ᶠ[𝓝 z] f) :=
  h.hatch_one.mono fun e => e.mono fun x ex => by
    rw [Pi.smul_apply',ex,Pi.one_apply,one_smul]

end

/-!
## Vertex iteration

Using flat solving with polynomial growth to raise the source level.

-/

section

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]

namespace Sky

/-- Package source and field estimates for the solver. -/
def Source (A : Hy Lot) (L : ℝ) (j : ℕ) (f : Hy (Seat → Fabric)) : Prop :=
  ∀ ⦃t : Hy Seat⦄, Ev (t ∈ seats A) → ∀ ⦃z : Hy X⦄, Ev (z ∈ patchSet A t) →
    SkyDrive A t L z False (level r j 0 z) (f t)

def Field (A : Hy Lot) (L : ℝ) (j : ℕ) (f : Hy (Seat → Fabric)) : Prop :=
  ∀ ⦃t : Hy Seat⦄, Ev (t ∈ seats A) → ∀ ⦃z : Hy X⦄, Ev (z ∈ patchSet A t) →
    SkySignal A t L z False (level r j 0 z) (f t)

def residue : Hy (Lot → (Seat → Fabric) → (Seat → Fabric) → Seat → Fabric) :=
  fun A f u t => f t - Lin (cloth A t) (u t)

/-- Windowed, normalized source for flat solve. -/
def lower (j : ℕ) : Hy (Fabric → Fabric) :=
  fun f => (r^2 / r^j) • blow r (hatch • f)

/-- Field lifted back to patch. -/
def raise (j : ℕ) : Hy (Fabric → Fabric) :=
  fun u => r^j • (hatch • blow r⁻¹ u)

variable {A : Hy Lot} {t : Hy Seat} {z : Hy X} (p : Landing A t z)
variable (hK : Std 0 Depth.K) (ha : Sweep A)
variable {L M : ℝ} {j k : ℕ}
variable {f u v : Hy (Seat → Fabric)}

section

variable (j)

omit [Bench] [Brief] [Slow] in section

lemma level_in (y : Hy X) :
    Ev (level r j 0 (r • y) / r^j = level 1 j 0 y) := by
  have e : Ev (r = r * 1) := .of_forall (mul_one r).symm
  filter_upwards [homogeneity r_pos e y,r_pos] with _ h d
  simp only [level,pow_zero,mul_one,h.1,mul_pow]
  field_simp

lemma level_out (y : Hy X) :
    Ev (r^j * level 1 j 0 (r⁻¹ • y) = level r j 0 y) := by
  filter_upwards [homogeneity inv_yes inv_r y,r_pos] with _ h d
  simp only [level,pow_zero,mul_one,h.1,mul_pow,inv_pow]
  field_simp

end

include hK ha in
lemma lower_source (hs : Source A L j f) (ht : Ev (t ∈ seats A)) :
    Plane.Source j (seatPlan A t) L (lower j (f t)) := by
  intro y
  have g : Drive subp r 1 (r • y) (Quiet r (r • y) (seatPlan A t) L) False
      (level r j 0 (r • y)) (hatch • f t) := by
    by_cases h : Window (r • y)
    · have p : Landing A t (r • y) := ⟨hK,ha,ht,h.patch ..⟩
      exact ((hs ht p.mem).smul p.hatch_reg r_pos).change (by ugrow [h.light])
    · refine Drive.zero.congr ?_

      exact (hatch_zero h).mono fun e => e.mono fun x ex => by
        rw [Pi.smul_apply',ex,Pi.zero_apply,zero_smul,Pi.zero_apply]
  have e : Ev (r = r * 1) := .of_forall (mul_one r).symm
  refine (((((drive_blow r_pos e g).attenuate (quiet_scale r_pos e).mpr id).const_smul
    (C := r^2 / r^j) .rfl).mono ?_).mono_budget (FlatCost.base y))
  ugrow [r_pos,level_in j y]

variable {f u : Hy Fabric}

omit [Brief] [Slow] in
lemma heart_eq [Gravity.API] [Calibrated] [CovarianceAPI]
    (h : Heart z)
    (d : Ev (ContDiffAt ℝ 2 u (r⁻¹ • z)))
    (e : Ev (Lin 1 u = lower j f)) :
    Ev (Lin 1 (raise j u) =ᶠ[𝓝 z] f) := by
  unfold raise
  simp only [lin_smul]
  filter_upwards [Lin.congr 1 (h.hatch (blow r⁻¹ u)),Lin.flat_blow inv_yes d,e,
    h.hatch f,r_pos] with i k l e g a
  filter_upwards [k,l,g] with y k l g
  rw [Pi.smul_apply,k,l,e]
  simp only [lower,blow,Pi.smul_apply,smul_inv_smul₀ a.ne',g,smul_smul]
  rw [show r^j * (r⁻¹ ^ 2 * (r^2 / r^j)) = 1 by field_simp,one_smul]

end
omit [Zoom] [Bench] [Early] [Depth] [Slow] [Brief] in
lemma advance (w : Hy ℝ) (j : ℕ) (z : Hy X) :
    Ev (level w (j+1) 0 z = R w z * level w j 0 z) :=
  .of_forall (by intro; simp only [level,pow_succ]; ring)

lemma vertex_one [SceneTheory] [Gravity.API] [CovarianceAPI] [Calibrated] [FourierTheory]
    (hK : Std 0 Depth.K) (ha : Sweep A)
    (hw : weak = false) (e : Fades L M)
    (hf : journey A f) (hs : Source A L j f) :
    ∃ v : Hy (Seat → Fabric), journey A v ∧ Field A M j v ∧ Source A M (j+1) (residue A f v) := by
  have g : Streams (seats A) (fun t => lower j (f t)) :=
    ((hatch_cut hf).blow _).scale _
  obtain ⟨u,hu,he⟩ := Plane.solve ha.compact_seats (seatPlan_steady ha) e g
    (fun _ ht => lower_source hK ha j hs ht) (by simp [hw])
  let v : Hy (Seat → Fabric) := fun t => raise j (u t)
  have h : Field A M j v := by
    intro t ht z hz
    let p : Landing A t z := ⟨hK,ha,ht,hz⟩
    exact ((p.shade ((he t ht).2 _)).const_smul .rfl r_pos).mono
      (by ugrow [level_out j z])
  refine ⟨v, ((hatch_cut (hu.blow _).focus).scale _).focus, h, ?_⟩
  intro t ht z hz
  let p : Landing A t z := ⟨hK,ha,ht,hz⟩
  by_cases b : Heart z
  · refine (((p.compare_lin b.window (h ht hz)).neg).mono
      (by ugrow [p.tick,advance r j z])).congr ?_
    obtain ⟨a,c⟩ := he t ht
    have eq : Ev (Lin 1 (v t) =ᶠ[𝓝 z] f t) :=
      heart_eq j b ((c _).cd (.of_forall one_pos) 2) a
    simp only [residue,neg_sub]
    exact eq.mono fun e => e.symm.sub .rfl
  · exact (((hs ht hz).fade e.lt.le).sub (p.medium.lin_drive (h ht hz))).mono
      (by ugrow [p.wide b,advance r j z])

lemma field_combine
    (h : L ≤ M) (hjk : j ≤ k)
    (hu : Field A L j u) (hv : Field A M k v) :
    Field A M j (u+v) := by
  intro t ht z hz
  refine ((hu ht hz).fade h).add ((hv ht hz).mono ?_) r_pos
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hjk
  simp only [level,pow_add]
  ugrow [budget_pow (Ω_R hz) l]

variable [SceneTheory]

include ha

lemma residue_travel [Calibrated] (hf : journey A f) (hu : journey A u) :
    journey A (residue A f u) :=
  hf.sub ((venue_sky ha).linearize hu)

lemma residue_combine (f : Hy (Seat → Fabric))
    (hu : Field A L j u) (hv : Field A M k v)
    (ht : Ev (t ∈ seats A)) (hz : Ev (z ∈ patchSet A t)) :
    Ev (residue A f (u+v) t =ᶠ[𝓝 z] residue A (residue A f u) v t) := by
  have g := Lin.add ((venue_sky ha).medium ht hz).sound
    ((hu ht hz).cd r_pos 2) ((hv ht hz).cd r_pos 2)
  simp only [residue,sub_sub]
  exact g.mono fun e => EventuallyEq.rfl.sub e

include hK

lemma vertex [Gravity.API] [CovarianceAPI] [Calibrated] [FourierTheory]
    (hw : weak = false) (e : Fades L M)
    (hf : journey A f) (hs : Source A L j f) (hjk : j ≤ k) :
    ∃ v : Hy (Seat → Fabric), journey A v ∧ Field A M j v ∧ Source A M k (residue A f v) := by
  induction k, hjk using Nat.le_induction generalizing M with
  | base =>
    refine ⟨0,.zero,fun _ _ _ _ => Signal.zero r_pos,fun _ ht _ hz => ?_⟩
    simp only [residue,Pi.zero_apply,lin_zero,sub_zero]
    exact (hs ht hz).fade e.lt.le
  | succ k hjk ih =>
    obtain ⟨_,a,b⟩ := e.split
    obtain ⟨u,tu,hu,s⟩ := ih a
    obtain ⟨v,tv,hv,r⟩ := vertex_one hK ha hw b (residue_travel ha hf tu) s
    exact ⟨u+v,tu.add tv,field_combine b.lt.le hjk hu hv,
      fun _ ht _ hz => (r ht hz).congr (residue_combine ha f hu hv ht hz)⟩

end Sky

end

/-!
## Curved solving

Now combine vertex and cone solving.

-/

section

variable [Zoom] [Depth]

/-- Finite-order bounds with a regular split-off. -/
def Dust (n : ℕ) (A : Hy ℝ) (f g : Hy Fabric) (z : Hy X) : Prop :=
  Pulse.Reg subp r (A * R r z ^ n) g z ∧ Thin subp r (A * d r z ^ n) (f - g) z

variable [Early]

namespace Dust

variable {n m : ℕ} {A : Hy ℝ} {f g : Hy Fabric} {z : Hy X}

lemma lower (hf : Dust n A f g z) (hz : R r z ≲[subp] 1) (hm : m ≤ n) : Dust m A f g z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  have d : d r z ≲[subp] 1 := by ugrow [sizes r_pos z,hz]
  exact ⟨hf.1.mono (by simp only [pow_add]; ugrow [budget_pow hz k]),
    hf.2.mono (by simp only [pow_add]; ugrow [budget_pow d k])⟩

lemma reg (hf : ∀ k, Dust k A f g z) (hz : R r z ≲[subp] 1) (n : ℕ) :
    Pulse.Reg subp r (A * R r z ^ n) f z := by
  have e : d r z ≲[subp] d r z / R r z := by ugrow [hz,positive_R r_pos z]
  have p : d r z ≲[subp] R r z := by ugrow [sizes r_pos z]
  have h : Pulse.Reg subp r (A * R r z ^ n) (f-g) z :=
    absorb r_pos fun k => (hf (n+k)).2.mono (by
      simp only [pow_add]; ugrow [e.pow k,p.pow n])
  simpa only [Pi.sub_apply,sub_add_cancel] using h.add (hf n).1

end Dust

variable [Bench] [Slow] [Brief]

namespace Sky
open scoped SmoothBranching.Ultra.Plateau.Tac

variable {A : Hy Lot} {t : Hy Seat} {z : Hy X} (p : Landing A t z)
variable (hK : Std 0 Depth.K) (ha : Sweep A)
variable {L M : ℝ} {j k : ℕ}
variable {f u v : Hy (Seat → Fabric)}

def Test (A : Hy Lot) (M : ℝ) (n : ℕ) (f u g : Hy (Seat → Fabric)) : Prop :=
  journey A u ∧ Field A M 1 u ∧
    ∀ t : Hy Seat, Ev (t ∈ seats A) → ∀ z : Hy X, Ev (z ∈ patchSet A t) →
      Dust n (r / tail r z ^ 3) (residue A f u t) (g t) z

omit [Slow] [Brief] in
lemma plat_test (A : Hy Lot) (M : ℝ) (n : ℕ) (f : Hy (Seat → Fabric)) :
    Plateau (fun pair : Hy ((Seat → Fabric) × (Seat → Fabric)) =>
      Test A M n f pair.1 pair.2) := by
  plateau [plat_polar,plat_ax,plat_seen]

variable [SceneTheory] [Gravity.API] [Calibrated]
include ha

lemma cone (e : Fades L M) (hf : journey A f) (hs : Source A L j f) (hk : k ≤ j) :
    ∃ u g : Hy (Seat → Fabric), journey A u ∧ Field A M j u ∧
      ∀ t : Hy Seat, Ev (t ∈ seats A) → ∀ z : Hy X, Ev (z ∈ patchSet A t) →
        Pulse.Reg subp r (level r j 0 z / (R r z ^ 2 * tail r z ^ 3)) (g t) z ∧
        Pace subp r (tail r z) j k (residue A f u t - g t) z := by
  let u : Hy (Seat → Fabric) :=
    fun t => rush weak δ L M (seatPlan A t) r (cloth A t) j (f t) k
  let v := venue_sky ha
  have r' (t : Hy Seat) : Room r (patchSet A t) (rearward j k) := by
    rw [rearward,decide_eq_false (not_lt.mpr hk)]
    exact room_front
  have c (t : Hy Seat) (ht : Ev (t ∈ seats A)) (z : Hy X) (hz : Ev (z ∈ patchSet A t)) :=
    (v.house ht).rush_cost e (r' t) (seatPlan A t) (fun _ hy => (hs ht hy).thin) hz
  refine ⟨u,fun t => lees weak δ L M (seatPlan A t) r (f t),
    v.rush_travel L M (fun t _ => r' t) (seatPlan_steady ha) hf,
    fun t ht z hz => (c t ht z hz).1,
    fun t ht z hz => ⟨(v.house ht).lees_reg e hz (hs ht hz),?_⟩⟩
  simp only [residue,lees,sub_sub_sub_cancel_left]
  exact (c t ht z hz).2

section

variable [CovarianceAPI] [FourierTheory]
include hK

lemma test (hw : weak = false) (e : Fades L M)
    (hf : journey A f) (hs : Source A L 1 f) (n : ℕ) :
    ∃ u g : Hy (Seat → Fabric), Test A M n f u g := by
  obtain ⟨_,a,b⟩ := e.split
  have nj : 1 ≤ n+3 := by omega
  obtain ⟨u,tu,hu,s⟩ := vertex hK ha hw a hf hs nj
  obtain ⟨v,g,tv,hv,c⟩ := cone ha b (residue_travel ha hf tu) s (show n+1 ≤ n+3 by omega)
  refine ⟨u+v,g,tu.add tv,field_combine b.lt.le nj hu hv,fun t ht z hz => ?_⟩
  obtain ⟨h,k⟩ := c t ht z hz
  refine ⟨h.mono ?_, ((k.mono ?_).congr
    ((residue_combine ha f hu hv ht hz).mono fun d => d.sub .rfl))⟩
  · simp only [level,pow_zero,pow_add]; ugrow []
  · have e := level_outer 2 (n+1) r_pos z
    rw [show n+1+2 = n+3 by omega] at e
    simp only [pow_succ] at e
    ugrow [e,sizes r_pos z]

lemma strong (hw : weak = false) (e : Fades L M)
    (hf : journey A f) (hs : Source A L 1 f) :
    ∃ u : Hy (Seat → Fabric), journey A u ∧ Field A M 1 u ∧
      ∀ t : Hy Seat, Ev (t ∈ seats A) → ∀ z : Hy X, Ev (z ∈ patchSet A t) →
        Scraps 1 (residue A f u t) z := by
  obtain ⟨p,h⟩ := Plateau.diag (fun n => plat_test A M n f) (fun n =>
    let ⟨u,g,t,c,d⟩ := test hK ha hw e hf hs n
    ⟨(u,g), fun _ hm => ⟨t,c,fun t ht z hz => (d t ht z hz).lower (Ω_R hz) hm⟩⟩)
  refine ⟨p.1,(h 0).1,(h 0).2.1,fun t ht z hz => ?_⟩
  simp only [Scraps,ite_eq_right (show ¬weak = true by simp [hw])]
  intro n
  exact (Dust.reg (fun k => (h k).2.2 t ht z hz) (Ω_R hz) n).mono (by ugrow [])

end

lemma weak_case (hw : weak = true) (e : Fades L M)
    (hf : journey A f) (hs : Source A L 2 f) :
    ∃ u : Hy (Seat → Fabric), journey A u ∧ Field A M 2 u ∧
      ∀ t : Hy Seat, Ev (t ∈ seats A) → ∀ z : Hy X, Ev (z ∈ patchSet A t) →
        Scraps 1 (residue A f u t) z := by
  obtain ⟨u,g,tu,hu,c⟩ := cone ha e hf hs (show 1 ≤ 2 by decide)
  refine ⟨u,tu,hu,fun t ht z hz => ?_⟩
  rw [Scraps,ite_eq_left hw]
  obtain ⟨h,k⟩ := c t ht z hz
  refine (((h.thin r_pos).mono ?_).add (k.mono ?_)).congr ?_
  · simp only [level,ε]; ugrow []
  · simp only [level,ε]; ugrow []
  · exact .of_forall (.of_forall fun _ => (add_sub_cancel ..).symm)

end Sky

omit [Early] [Slow] [Brief] in section

namespace Scraps

variable {c d : Hy ℝ} {f g : Hy Fabric} {z : Hy X}

lemma regular (hf : Scraps c f z) (hw : weak = false) :
    ∀ n : ℕ, Pulse.Reg subp r (c * r * R r z ^ n / tail r z ^ 3) f z :=
  (ite_eq_right (show ¬weak = true by simp [hw])).mp hf

lemma thin (hf : Scraps c f z) (hw : weak = true) :
    Thin subp r (c * ε z / tail r z ^ 3) f z :=
  (ite_eq_left hw).mp hf

lemma congr (hf : Scraps c f z) (e : Ev (g =ᶠ[𝓝 z] f)) : Scraps c g z := by
  unfold Scraps at *
  split at hf <;> rename_i h
  · exact (ite_eq_left h).mpr (hf.congr e)
  · exact (ite_eq_right h).mpr fun n => (hf n).congr e

lemma scale (hf : Scraps 1 f z) (c : Hy ℝ) : Scraps c (c • f) z := by
  unfold Scraps at *
  split at hf <;> rename_i h
  · exact (ite_eq_left h).mpr ((hf.const_smul .rfl).mono (by ugrow []))
  · exact (ite_eq_right h).mpr fun n => ((hf n).const_smul .rfl).mono (by ugrow [])

lemma neg (hf : Scraps c f z) : Scraps c (-f) z := by
  unfold Scraps at *
  split at hf <;> rename_i h
  · exact (ite_eq_left h).mpr hf.neg
  · exact (ite_eq_right h).mpr fun n => (hf n).neg

end Scraps

end

namespace Sky

def order : ℕ := if weak then 2 else 1

omit [Early] [Slow] [Brief] in
lemma order_cost (z : Hy X) :
    level r order 0 z ≐[subp] recoil (R r z) * ε z := by
  simp only [level,order,pow_zero,recoil,ε]
  split <;> ugrow []

variable [SceneTheory] [Gravity.API] [CovarianceAPI] [Calibrated] [FourierTheory]
variable {A : Hy Lot} {t : Hy Seat} {z : Hy X} (p : Landing A t z)
variable (hK : Std 0 Depth.K) (ha : Sweep A)
variable {L M : ℝ} {j k : ℕ}
variable {f u v : Hy (Seat → Fabric)}

include hK ha

lemma unit_solve (e : Fades L M) (hf : journey A f) (hs : Source A L order f) :
    ∃ u : Hy (Seat → Fabric), journey A u ∧ Field A M order u ∧
      ∀ t : Hy Seat, Ev (t ∈ seats A) → ∀ z : Hy X, Ev (z ∈ patchSet A t) →
        Scraps 1 (residue A f u t) z := by
  unfold order at *
  by_cases hw : weak = true
  · rw [ite_eq_left hw] at hs ⊢
    exact weak_case ha hw e hf hs
  · rw [ite_eq_right hw] at hs ⊢
    exact strong hK ha (Bool.eq_false_iff.mpr hw) e hf hs

abbrev cost (c : Hy ℝ) : Hy (X → ℝ) :=
  fun z => c * recoil (R r z) * ε z

variable {c : Hy ℝ}
variable (hs : ∀ t : Hy Seat, Ev (t ∈ seats A) → ∀ z : Hy X, Ev (z ∈ patchSet A t) →
  SkyDrive A t L z (weak = false) (cost c z) (f t))
include hs

omit hK [CovarianceAPI] [FourierTheory] in
lemma restore (ht : Ev (t ∈ seats A))
    (hu : ∀ z : Hy X, Ev (z ∈ patchSet A t) →
      SkySignal A t M z False (cost c z) (u t) ∧ Scraps c (residue A f u t) z)
    (hz : Ev (z ∈ patchSet A t)) :
    SkySignal A t M z (weak = false) (cost c z) (u t) := by
  have h := (hu z hz).1
  refine ⟨h.polar,h.quiet,fun hw => ?_⟩
  have e (y : Hy X) : cost c y ≐[subp] c * r := by
    simp only [cost,recoil,ite_eq_right (show ¬weak = true by simp [hw]),ε]
    ugrow [positive_R r_pos y]
  refine (((venue_sky ha).house ht).restore_ax (A := c * r) ?_ hz).mono
    (by ugrow [e z])
  intro y hy
  obtain ⟨d,g⟩ := hu y hy
  have k := ((hs t ht y hy).attenuate (q' := False) False.elim
    (a' := True) (fun _ => hw)).mono (e y).1
  refine ⟨(d.mono (e y).1).polar,?_⟩
  have r := g.regular hw 0
  simpa only [residue,sub_sub_cancel] using
    k.sub (Reg.drive (r.mono (by ugrow [Ω_R hy,positive_R r_pos y])) r_pos)

lemma solve (e : Fades L M) (hf : journey A f) (hc : Ev (0 < c)) :
    ∃ u : Hy (Seat → Fabric), journey A u ∧ ∀ t : Hy Seat, Ev (t ∈ seats A) →
      ∀ z : Hy X, Ev (z ∈ patchSet A t) →
        SkySignal A t M z (weak = false) (cost c z) (u t) ∧ Scraps c (residue A f u t) z := by
  obtain ⟨v,tv,d,g⟩ := unit_solve hK ha e (hf.scale c⁻¹) (fun t ht z hz =>
    (((hs t ht z hz).attenuate id False.elim).const_smul .rfl).mono (by
      unfold cost
      ugrow [order_cost z]))
  let u : Hy (Seat → Fabric) := c • v
  refine ⟨u,tv.scale c,fun t ht => ?_⟩
  have hv (z : Hy X) (hz : Ev (z ∈ patchSet A t)) :
      SkySignal A t M z False (cost c z) (u t) ∧ Scraps c (residue A f u t) z := by
    refine ⟨((d ht hz).const_smul .rfl r_pos).mono (by unfold cost; ugrow [order_cost z]),
      ((g t ht z hz).scale c).congr ?_⟩
    exact hc.mono fun e => by
      rw [residue,residue,show u t = c • v t from rfl,lin_smul,smul_sub,
        Pi.smul_apply, smul_inv_smul₀ e.ne']
  exact fun z hz => ⟨restore ha hs ht hv hz,(hv z hz).2⟩

end Sky

end

theorem makeSolverTheory [SceneTheory] [Gravity.API] [CovarianceAPI] [Calibrated]
    [FourierTheory] : SolverTheory where
  solve_flat := fun hk => fun hp => fun e => fun hc => Plane.solve_zero hk hp e hc
  solve_curved := fun hK => fun ha => fun e => fun hc => fun hf hs => Sky.solve hK ha hs e hf hc

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Pulse.makeSolverTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
