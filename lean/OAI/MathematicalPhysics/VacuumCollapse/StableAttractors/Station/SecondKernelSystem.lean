module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelRank
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthChron
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Repeat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondKernelRelay -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondKernelShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelContact

-- internal

/-!
# Kernel calculus ([V] I1–4)

Assembly of the kernel results at a station with lobby. See `Trace`
for the definitions, `Rank` for the darkness conditions. Briefly: K
records the reading picked up at an inlet from emission at an outlet;
B records excitation of the unstable space by such emission; C reads
on that unstable space. The decay estimate says K is asymptotic to
CB for late readout, exponentially and with all derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

noncomputable section

open Filter Topology Kernel Veil

variable {c : Source.Config} (s : Station c)

/-- Transfer kernel properties in a lobby. `inDark`, `outDark` correspond to
the two PBH conditions. No rank hypothesis is needed here. -/
public structure System (R : ℝ) : Prop where
  finite : FiniteDimensional ℝ s.U
  C_apply {p} : s.Inlet R p → ∀ b, s.C p b = reading s.glass (s.unstableField b) p
  C_smooth {p} : s.Inlet R p → CAt ⊤ s.C p
  B_smooth {p} : s.Outlet R p → CAt ⊤ s.B p
  K_smooth {p q} : s.Outlet R p → s.Inlet R q →
    Cyl.Ch (s.G .inner) p.1 q.1 → ¬s.Contact p q →
    CAt ⊤ (Function.uncurry s.K) (p, q)
  K_causal {p q} : s.Outlet R p → s.Inlet R q → q.time < p.time → s.K p q = 0
  C_echo {p} : s.Inlet R p → ∀ (n : ℤ) b,
    s.C (p.shift (n*s.L)) b = s.C p ((s.orbit.act ^ n) b)
  B_echo {p} : s.Outlet R p → ∀ n : ℤ, s.B (p.shift (n*s.L)) = (s.orbit.act ^ (-n)) (s.B p)
  K_echo {p q} : s.Outlet R p → s.Inlet R q → ∀ n : ℤ,
    s.K (p.shift (n*s.L)) (q.shift (n*s.L)) = s.K p q
  C_unit {p} : s.Inlet R p → s.C p.unit = s.C p
  B_unit {p} : s.Outlet R p → s.B p.unit = s.B p
  K_unit {p q} : s.Outlet R p → s.Inlet R q → s.K p.unit q.unit = s.K p q
  in_echo (n : ℤ) (b) : (s.orbit.act ^ n) b ∈ s.inDark R ↔ b ∈ s.inDark R
  out_echo (n : ℤ) (v : s.U →L[ℝ] ℝ) :
    v.comp (s.orbit.act ^ n).toContinuousLinearMap ∈ s.outDark R ↔ v ∈ s.outDark R
  /-- Uniform smooth decay on the stable side, at a station rate `ε`. -/
  decay : ∃ ε > 0, ∀ {p q}, s.Outlet R p → s.Inlet R q →
    ∃ D ∈ 𝓝 (p, q), ∃ N : ℤ,
      let F (n : ℤ) (z : Port × Port) := s.diffuse z.1 (z.2.shift (n*s.L))
      (∀ n ≥ N, COn ⊤ (F n) D) ∧
      ∀ w, ∃ C : ℝ, ∀ n ≥ N, ∀ z ∈ D, |pds w (F n) z| ≤ C * Real.exp (-ε*n)
  /-- A complete signed link: vary emitter direction near contact. -/
  contact {x y : Pt} {a b : Detector} :
    a.Good → b.Good → s.Outlet R (x, a.d) → s.Inlet R (y, b.d) →
    Cyl.Ch (s.G .inner) x y → s.Contact (x, a.d) (y, b.d) →
    ∀ V ∈ 𝓝 a, ∀ r : ℝ, ∃ c ∈ V, c.Good ∧ ¬s.Contact (x, c.d) (y, b.d) ∧
      b.test (fun v => c.test fun u => s.K (x, u) (y, v)) = r
  /-- Smooth extension from positive delays along a line. No assertion here
  about the value right at zero delay (integration will not see it). -/
  short {a : Axis} {x y : Pt} :
    x 0 = y 0 → a.GoodAt s.glass (x 0) → ang (X.tail x) ≠ -ang (X.tail y) →
    s.Outlet R (Port.onAxis a x) → s.Inlet R (Port.onAxis a y) →
    ∃ f : Pt × Pt → ℝ, ∀ᶠ z in 𝓝 (x, y), CAt ⊤ f z ∧
      (z.1 0 < z.2 0 → s.K (Port.onAxis a z.1) (Port.onAxis a z.2) = f z)

variable {s} {R : ℝ}

-- begin internal

/-! ## Exponential remainder

We finish a key estimate of [V] I3.2. We already have regularity of
the pinning of the *treble* listener (late receiver, with unstable
subtraction and exponential amplification), near the given ports
and uniformly in echo number — `Latch.night`. Its limit is smooth
with the same uniformity. Now identify this limit as the amplified
remainder.

This step doesn't even need to check chronology and non-contact separately.
Indeed we always have convergence for bass (unstable listener), and so,
combining with treble, also for the direct listener. All the equalities
before taking limits work exactly on representatives, since the mollification
process that produces the fields is linear.
-/

namespace Night

open Set Weak Junction MeasureTheory
open scoped Accelerate FastAdditive

variable [c.Ready] (hs : s.Good) (hl : s.Lobby R)
variable {p q : Port} {T : ℝ}

variable {N : ℤ} (n : Ici N) (η : ℝ)
local notation "q'" => q.shift ((n : ℤ)*s.L)
local notation "gain" => Real.exp (η/2*((n : ℤ)*s.L))
local notation "low" => (some (s.C q') : s.Listener)
local notation "cost" => Real.exp (-(η/2*s.L) * (n : ℤ))

omit [c.Ready] in
lemma field [Tick] (y) :
    packReg s.clear (s.twilight η N) n (q, y) =
      gain • (s.direct.field q' y - Listener.field low q' y) := by
  funext i
  exact treble_eq _ _ _

def send (s : Station c) (η T : ℝ) (N : ℤ) (n : Ici N) : 𝒲 (Port × Port → ℝ) :=
  fun z => s.tap (fun y => packReg s.clear (s.twilight η N) n (z.2, y)) z.1 T 1

include hs hl

lemma send_eq [Tick] (hq : s.Inlet R q') (x : s.Exit p T) :
    send s η T N n (p, q) = gain * (pin s.direct q' p T - pin low q' p T) := by
  rw [send, tap_eq, pin, pin, tap_eq, tap_eq,
    ← integral_sub (plug_int hs hl (m := s.direct) (fun _ => hq) x)
      (plug_int hs hl (bass_allow _) x),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only [plug]
  rw [field, smul_dotProduct, smul_eq_mul, sub_dotProduct]

lemma remainder (hp : s.Outlet R p) (hq : s.Inlet R q) (x : s.Exit p T)
    (hr : Regular (send s η T N) (p, q)) :
    s.diffuse p q' = cost * wread (send s η T N n) (p, q) := by
  have h := (hl.inlet_shift hs (n : ℤ)).mpr hq
  have k := (smooth_pin hs hl (m := low) (q := q') hp (bass_live _) x).2.self_of_nhds.1
  have sum := ((hr.tendsto n).const_mul cost).add k
  change s.direct.kernel p q' - Listener.kernel low p q' = _
  rw [sub_eq_iff_eq_add, ← Junction.kernel hs hl (m := s.direct) (fun _ => h) hp x]
  refine (sum.congr fun i => ?_).limUnder_eq
  let : Tick := ⟨i⟩
  change cost * send s η T N n (p, q) + pin low q' p T = pin s.direct q' p T
  have e : cost * gain = 1 := by rw [← Real.exp_add, Real.exp_eq_one_iff]; ring
  rw [send_eq hs hl n η h x, ← mul_assoc, e, one_mul, sub_add_cancel]

-- Differentiated decay from the uniform estimate.

omit hs hl [c.Ready] in
theorem bounds (ε : ℝ) (F : ℤ → Port × Port → ℝ) {r : Ici N → Port × Port → ℝ} {x}
    (hr : UniformAt r x)
    (e : ∀ᶠ z in 𝓝 x, ∀ i : Ici N, F i z = Real.exp (-ε*(i : ℤ)) * r i z) :
    ∃ D ∈ 𝓝 x, ∃ N : ℤ,
      (∀ n ≥ N, COn ⊤ (F n) D) ∧
      ∀ w, ∃ C : ℝ, ∀ n ≥ N, ∀ z ∈ D, |pds w (F n) z| ≤ C * Real.exp (-ε*n) := by
  obtain ⟨V, hv, u⟩ := hr
  obtain ⟨K, hk, qk, sub⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (e.and hv))
  have kv : K ⊆ V := fun _ z => (interior_subset (sub z)).2
  refine ⟨interior K, isOpen_interior.mem_nhds qk, N, ?_⟩
  let L (j : ℤ) : ℝ →L[ℝ] ℝ := Real.exp (-ε*j) • ContinuousLinearMap.id _ _
  have eq (j) (hj : N ≤ j) (z) (hz : z ∈ interior K) :
      F j =ᶠ[𝓝 z] L j ∘ r ⟨j, hj⟩ := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hz] with y hy
    exact (interior_subset (sub hy)).1 ⟨j, hj⟩
  have sm (i) (z) (hz : z ∈ interior K) : CAt ⊤ (r i) z :=
    u.smooth i z (kv (interior_subset hz))
  refine ⟨fun j hj z hz => ((L j).contDiff.comp_contDiffAt z (sm ⟨j, hj⟩ z hz)).congr_of_eventuallyEq
    (eq j hj z hz), ?_⟩
  intro w
  obtain ⟨C, hC⟩ := u.bd hk kv w
  refine ⟨C, fun j hj z hz => ?_⟩
  rw [pds_congr w (eq j hj z hz)]
  unfold Function.comp
  rw [pds_clm _ _ ((sm _ z hz).lower le_top)]
  change |Real.exp _ * _| ≤ _
  rw [abs_mul, Real.abs_exp, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _ z (interior_subset hz)) (Real.exp_pos _).le

end Night

-- end internal

public theorem Good.system [c.Ready] (h : s.Good) (hl : s.Lobby R) : s.System R := /-impl-/ by
  have hy (q) (hq : s.Inlet R q) : s.Query R q := ⟨h, hl, hq⟩
  refine {
    finite := h.host.dynamics.finite
    C_apply := fun {_} hp => (hy _ hp).C_apply
    C_smooth := fun {_} hp => (hy _ hp).C_smooth
    C_echo := fun {_} hp => (hy _ hp).C_echo
    C_unit := fun {_} _ => Query.C_unit
    contact := fun {_ _ _ _} => h.contact hl
    short := fun {_ _ _} => h.short hl
    B_smooth := Junction.B_smooth h hl
    K_smooth := fun hp hq c n => (h.pin hl hp hq c n (Door.outlet h hl hp)).1
    K_causal := Junction.K_causal h hl
    B_echo := fun hp n => Repeat.B_echo h n hl hp
    K_echo := fun hp hq n => Repeat.K_echo h n hl hp hq
    B_unit := Repeat.B_unit h hl
    K_unit := Repeat.K_unit h hl
    in_echo := fun n => Repeat.in_echo h n hl
    out_echo := fun n => Repeat.out_echo h n hl
    decay := ?_ }
  obtain ⟨_, hd, _⟩ := h.exists_deck
  obtain ⟨a, ha, hf⟩ := hd.fading hl
  let ε := a/2*s.L
  refine ⟨ε, mul_pos (half_pos ha) h.pos, ?_⟩
  intro p q hp hq
  let T := s.finish p
  have x : s.Exit p T := Door.outlet h hl hp
  obtain ⟨N, hr⟩ := (Latch.night h hl hd hf ha hp hq x).exists
  change ∀ᶠ y in 𝓝 (p, q), Regular (Night.send s a T N) y at hr
  refine Night.bounds ε _ hr.self_of_nhds.limit ?_
  filter_upwards [hr, ((hl.outlet_near h hp).and (Door.near h x)).prodMk_nhds
    (hl.inlet_near h hq)] with z hz zg i
  exact Night.remainder h hl i a zg.1.1 zg.2 zg.1.2 hz

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
