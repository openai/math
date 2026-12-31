module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InteriorSeam.Seam.SurfaceRing
import OAI.Analysis.AsymptoticField.Transport
import Mathlib.Tactic.LinearCombination

/-!
# Horizontal dynamics in jets

Tool for seam agreement. The velocity needn't be small; finite speed
suffices to transport scalars via a dependence cone. This will work even
with the mean of *two* velocities (no regular particle map needed).
Transport in jets here is quite simple, reducing to transport with vertical
and external parameters fixed (vertical label is material in these collars).

* Scalar and density transport.
* Uniqueness given momentum balance, the same force, and a polarization
  identity. Steps: transport vorticity if the cross term matches; then
  integrate in time and do Hamilton-Jacobi for *differences*.

The latter plays the role of the invariant-graph linearization argument
on cell boundaries in Paper II A16.6. We'll apply the same argument to
transported tangent vectors.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.InteriorSeam.Seam
open Analysis.AsymptoticField Set Filter Topology

variable [Scale]

variable {c : Collar}

/-- Characteristic derivative. -/
def flow (u v : A c) : A c →+ A c where
  toFun f := dt f + u * dz f + v * da f
  map_add' f g := by simp only [map_add, mul_add]; abel
  map_zero' := by simp

lemma flow_def (u v f : A c) :
    flow u v f = dt f + u * dz f + v * da f := rfl

lemma flow_mul (u v f g : A c) :
    flow u v (f * g) = flow u v f * g + f * flow u v g := by
  simp only [flow_def, dt, dz, da, pd_mul]
  ring

lemma flow_pd (u v f : A c) (d : Spot) :
    flow u v (pd d f) =
      pd d (flow u v f) - pd d u * dz f - pd d v * da f := by
  simp only [flow_def, dt, dz, da, map_add, pd_mul, pd_comm d _ f]
  abel

def FiniteSpeed (f : A c) : Prop := ∃ B, ∀ s ∈ c.dom, ‖f s‖ ≤ B

namespace FiniteSpeed

variable {u v : A c}

lemma zero : FiniteSpeed (0 : A c) :=
  ⟨0, fun _ _ => by simp⟩

lemma add (hu : FiniteSpeed u) (hv : FiniteSpeed v) : FiniteSpeed (u + v) :=
  let ⟨B, h⟩ := hu
  let ⟨C, g⟩ := hv
  ⟨B + C, fun s hs => by
    rw [A.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (h s hs) (g s hs))⟩

lemma scale (hu : FiniteSpeed u) (r : 𝓡) : FiniteSpeed (cn r * u) :=
  let ⟨B, h⟩ := hu
  ⟨‖r‖ * B, fun s hs => by
    rw [A.mul_apply, A.cn_apply]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h s hs) (norm_nonneg _))⟩

end FiniteSpeed

variable {ℓ q : 𝓡}

private lemma cone {s : Spot} (hs : s ∈ level c ℓ q)
    (r : 𝓡) (hr : r ∈ Icc 0 1) (x y : 𝓡) :
    s + r • ((c.w.start - s.1.1) • time + x • axis 0 + y • axis 1) ∈ level c ℓ q := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · simp [time, axis]
    exact c.w.ord.uIcc_subset hs.1.1.1 c.w.start_mem (lerp_uIcc hr ..)
  · simpa [time, axis] using hs.1.1.2
  · change (_ : Spot).2 2 ∈ c.disk
    simpa [time, axis, asymptoticUnitVec] using hs.1.2
  · simpa [time, axis] using hs.2.1
  · simpa [time, axis, asymptoticUnitVec] using hs.2.2

variable {u v : A c}

private lemma transport (hu : FiniteSpeed u) (hv : FiniteSpeed v)
    {f : A c} (hb : ∀ s ∈ level c ℓ q, boot f s = 0)
    (hd : ∀ s ∈ level c ℓ q, flow u v f s = 0) : ∀ s ∈ level c ℓ q, f s = 0 := by
  intro s hs
  let r := c.w.start - s.1.1
  obtain ⟨B, h⟩ := hu
  obtain ⟨C, g⟩ := hv
  obtain ⟨R, hR⟩ := exists_gt (max 0 (‖r‖ * max B C))
  obtain ⟨hR, hr⟩ := max_lt_iff.mp hR
  have ni : NearlyInternalOn f (level c ℓ q) := f.regular.ni.mono fun _ hs => hs.1
  refine WaveCone.zero (h := r) ni (fun _ hs => (f.regAt hs.1).diff) hR
    (fun a ha x y _ _ => cone hs a ha x y) ?_ ?_
  · intro x y _ _
    let p := s + (r • time + x • axis 0 + y • axis 1)
    have hp : p ∈ level c ℓ q := by simpa using cone hs 1 ⟨zero_le_one, le_rfl⟩ x y
    have he : c.w.initial p = p := by
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      simp [Window.initial, p, r, time, axis]
    simpa only [boot_apply _ hp.1, he] using hb _ hp
  · intro p hp
    have small (z : 𝓡) (hz : ‖z‖ ≤ max B C) : ‖r * z‖ < R :=
      (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_lt hr)
    refine ⟨u p, v p, small _ (le_max_of_le_left (h _ hp.1)),
      small _ (le_max_of_le_right (g _ hp.1)), ?_⟩
    simpa only [dirDerivWithin, map_add, map_smul, smul_eq_mul,
      flow_def, A.add_apply, A.mul_apply, dt, dz, da, pd_apply _ _ hp.1] using hd _ hp

lemma transport_zero (hu : FiniteSpeed u) (hv : FiniteSpeed v)
    {f : A c} (hb : boot f = 0) (hd : flow u v f = 0) : f = 0 := by
  ext s hs
  rw [A.zero_apply]
  exact transport hu hv (by simp [hb]) (by simp [hd]) s ⟨hs, rfl, rfl⟩

lemma transport_jet (hu : FiniteSpeed u) (hv : FiniteSpeed v)
    {k : ℕ} {f : A c} (hb : boot f ∈ van k) (hd : flow u v f ∈ van k) : f ∈ van k := by
  induction k generalizing f with
  | zero => exact van_zero _
  | succ k ih =>
    obtain ⟨hb, b0, b'⟩ := van_succ.mp hb
    obtain ⟨hd, d0, d'⟩ := van_succ.mp hd
    have h := ih hb hd
    refine van_succ.mpr ⟨h, transport hu hv b0 d0, fun w hw => ih ?_ ?_⟩
    · rw [boot_pd _ hw]
      exact b' w hw
    · rw [flow_pd]
      exact (van _).sub_mem ((van _).sub_mem (d' w hw)
        ((van _).mul_mem_left _ (van_horizontal h rfl (by simp [axis, asymptoticUnitVec]))))
        ((van _).mul_mem_left _ (van_horizontal h rfl (by simp [axis, asymptoticUnitVec])))

variable {k : ℕ}

lemma cut_transport (hu : FiniteSpeed u) (hv : FiniteSpeed v)
    {f : A c} (hb : cut k (boot f) = 0)
    (hd : cut k (flow u v f) = 0) : cut k f = 0 := by
  rw [cut_zero] at *
  exact transport_jet hu hv hb hd

lemma cut_time {f g : A c} (hb : cut k (boot f) = cut k (boot g))
    (hd : cut k (dt f) = cut k (dt g)) : cut k f = cut k g := by
  rw [← sub_eq_zero, ← map_sub]
  refine cut_transport .zero .zero ?_ ?_
  · rw [map_sub, map_sub, hb, sub_self]
  · simp [flow_def, hd]

lemma cut_flow {u' v' f g : A c} (hu : cut k u = cut k u') (hv : cut k v = cut k v')
    (h : cut k f = cut k g) : cut k (flow u v f) = cut k (flow u' v' g) := by
  simp only [flow_def, map_add, map_mul, cut_dt h, hu, hv, cut_dz h, cut_da h]

/-! ## Density transport -/

def balance (u v f : A c) :=
  flow u v f + (dz u + da v) * f

/-- Bounded-speed flow with an invertible transported density. -/
structure Current (u v m : A c) : Prop where
  speed_z : FiniteSpeed u
  speed_a : FiniteSpeed v
  unit : IsUnit m
  continuity : balance u v m = 0

lemma conservative (u v f : A c) :
    balance u v f = dt f + dz (f * u) + da (f * v) := by
  rw [balance, flow_def, mul_comm f, mul_comm f]
  simp only [dz, da, pd_mul, add_mul]
  abel

variable {m u' v' : A c}

lemma Current.density_zero (h : Current u v m)
    {f : A c} (hb : cut k (boot f) = 0)
    (hf : cut k (balance u v f) = 0) :
    cut k f = 0 := by
  obtain ⟨g, rfl⟩ : m ∣ f := h.unit.dvd
  suffices cut k g = 0 by rw [map_mul, this, mul_zero]
  apply cut_transport h.speed_z h.speed_a
  · rw [map_mul, map_mul] at hb
    exact ((h.unit.map boot).map (cut k)).mul_left_cancel (hb.trans (mul_zero _).symm)
  · have hm := h.continuity
    unfold balance at hm hf
    rw [flow_mul, add_right_comm, ← mul_assoc, ← add_mul, hm, zero_mul, zero_add, map_mul] at hf
    exact (h.unit.map (cut k)).mul_left_cancel (hf.trans (mul_zero _).symm)

/-- Compare densities, given that the second flux is unchanged by
switching velocities. -/
lemma Current.density (h : Current u v m) {f g : A c}
    (start : cut k (boot f) = cut k (boot g))
    (source : cut k (balance u v f) = cut k (balance u' v' g))
    (hu : cut k g * cut k u = cut k g * cut k u')
    (hv : cut k g * cut k v = cut k g * cut k v') :
    cut k f = cut k g := by
  replace source : cut k (balance u v f) = cut k (balance u v g) := by
    rw [← map_mul, ← map_mul] at hu hv
    rw [source, conservative, conservative]
    simp only [map_add, cut_dz hu, cut_da hv]
  rw [← sub_eq_zero, ← map_sub]
  refine h.density_zero ?_ ?_
  · rw [map_sub, map_sub, start, sub_self]
  · rw [balance, map_sub (flow ..), mul_sub, sub_add_sub_comm, map_sub]
    exact sub_eq_zero.mpr source

/-! ## Momentum graph -/

/-- Time and horizontal components of a momentum one-form. -/
structure Form (c : Collar) where
  t : A c
  z : A c
  a : A c

namespace Form
variable (f : Form c)

/-- Test at a velocity; at the actual velocity this gives the Lagrangian. -/
def atSpeed (u v : A c) := f.t + u * f.z + v * f.a

def curl := dz f.a - da f.z

/-- Force components (contract exterior derivative with the velocity). -/
def forceZ (v : A c) := dt f.z - dz f.t - f.curl * v
def forceA (u : A c) := dt f.a - da f.t + f.curl * u

lemma initial : boot f.curl = dz (boot f.a) - da (boot f.z) := by
  rw [curl, dz, da, map_sub, boot_pd _ rfl, boot_pd _ rfl]

lemma vorticity (u v : A c) :
    balance u v f.curl = dz (f.forceA u) - da (f.forceZ v) := by
  have dt_curl : dt f.curl = dz (dt f.a) - da (dt f.z) := by
    simp only [curl, dt, dz, da, map_sub, pd_comm time]
  rw [conservative, dt_curl]
  simp only [dz, da, forceZ, forceA, map_sub, map_add, pd_comm (axis 0) (axis 1)]
  abel

lemma curl_zero (h : Current u v m) (start : cut k (boot f.curl) = 0)
    (z0 : cut k (f.forceZ v) = 0) (a0 : cut k (f.forceA u) = 0) :
    cut k f.curl = 0 := by
  apply h.density_zero start
  rw [← map_zero (cut k)] at z0 a0
  rw [vorticity, map_sub, cut_da z0, cut_dz a0, map_zero da, map_zero dz, sub_self]

variable (g : Form c)

/-- Hamilton-Jacobi comparison. Same initial data, same forces, and
agree at a test velocity (it needn't be the velocity governing the force).
Also need that multiplying the curl by velocity discrepancy kills it in
jets; we'll use a one-order gain from the graph being closed to leading
order, or equality of velocities themselves. -/
lemma agree (h : Current u v m)
    (startZ : cut k (boot f.z) = cut k (boot g.z))
    (startA : cut k (boot f.a) = cut k (boot g.a))
    (forceZ : cut k (f.forceZ v) = cut k (g.forceZ v'))
    (forceA : cut k (f.forceA u) = cut k (g.forceA u'))
    (hu : cut k g.curl * cut k u = cut k g.curl * cut k u')
    (hv : cut k g.curl * cut k v = cut k g.curl * cut k v')
    {x y : A c} (hx : FiniteSpeed x) (hy : FiniteSpeed y)
    (test : cut k (f.atSpeed x y) = cut k (g.atSpeed x y)) :
    cut k f.z = cut k g.z ∧ cut k f.a = cut k g.a := by
  -- Curl agrees by density transport; so mixed time/space curls
  -- agree too. In other words the difference is closed.
  have curl : cut k f.curl = cut k g.curl :=
    h.density
      (by simp only [initial, map_sub, cut_dz startA, cut_da startZ])
      (by simp only [vorticity, map_sub, cut_dz forceA, cut_da forceZ])
      hu hv
  simp only [Form.forceZ, Form.forceA, map_sub, map_add, map_mul, curl, hu, hv,
    sub_left_inj, add_left_inj] at forceZ forceA
  -- Integrate to get a potential for the difference.
  obtain ⟨ψ, a, b⟩ := primitive (f.t - g.t)
  have key (p q : A c) (start : cut k (boot p) = cut k (boot q))
      (d : Spot) (hd : d.1.1 = 0)
      (mixed : cut k (dt p) - cut k (pd d f.t) = cut k (dt q) - cut k (pd d g.t)) :
      cut k (pd d ψ) = cut k (p - q) := by
    apply cut_time
    · simp only [boot_pd _ hd, b, map_zero, map_sub, start, sub_self]
    · rw [show dt (pd d ψ) = pd d (dt ψ) from pd_comm .., a, map_sub,
        map_sub, map_sub dt, map_sub]
      exact (sub_eq_sub_iff_sub_eq_sub.mp mixed).symm
  have z : cut k (dz ψ) = cut k (f.z - g.z) := key _ _ startZ _ rfl forceZ
  have w : cut k (da ψ) = cut k (f.a - g.a) := key _ _ startA _ rfl forceA
  -- Therefore the test equation says ψ satisfies transport.
  have zero : cut k ψ = cut k 0 := by
    rw [map_zero]
    refine cut_transport hx hy (by rw [b, map_zero]) ?_
    rw [← sub_eq_zero] at test
    simp only [flow_def, a, map_add, map_sub, map_mul, z, w]
    simpa only [atSpeed, map_add, map_mul, ← sub_add_sub_comm, ← mul_sub] using test
  rw [cut_dz zero, map_zero, map_zero, map_sub] at z
  rw [cut_da zero, map_zero, map_zero, map_sub] at w
  exact ⟨sub_eq_zero.mp z.symm, sub_eq_zero.mp w.symm⟩

/-- Assemble spacetime form from spatial form and Lagrangian. -/
def ofLag (u v z a L : A c) : Form c where
  z := z
  a := a
  t := L - u * z - v * a

lemma atSpeed_lag (u v z a L : A c) : (ofLag u v z a L).atSpeed u v = L := by
  simp only [ofLag, atSpeed]
  abel

/-- Force in Lie-derivative form. -/
lemma cartanZ (u v z a L : A c) :
    (ofLag u v z a L).forceZ v = flow u v z + dz u * z + dz v * a - dz L := by
  rw [forceZ, mul_comm, curl, mul_sub]
  simp only [ofLag, flow_def, dz, map_sub, pd_mul]
  abel

lemma cartanA (u v z a L : A c) :
    (ofLag u v z a L).forceA u = flow u v a + da u * z + da v * a - da L := by
  rw [forceA, mul_comm, curl, mul_sub]
  simp only [ofLag, flow_def, da, map_sub, pd_mul]
  abel

end Form

/-! ## Motion on an evolving surface -/

/-- Surface particle system. -/
structure System (c : Collar) where
  /-- Contravariant velocities. -/
  u : A c
  v : A c
  /-- Surface. -/
  P : Fin 3 → A c
  /-- Pressure. -/
  p : A c

namespace System

variable {c : Collar} (s : System c)

/-- Physical velocity. -/
def V (j : Fin 3) : A c :=
  flow s.u s.v (s.P j)

/-- Momentum pairing. -/
def K (d : Spot) : A c :=
  ∑ j, s.V j * pd d (s.P j)

abbrev kz := s.K (axis 0)
abbrev ka := s.K (axis 1)

def accel (d : Spot) :=
  ∑ j, flow s.u s.v (s.V j) * pd d (s.P j)

def g (d d' : Spot) :=
  ∑ j, pd d (s.P j) * pd d' (s.P j)

def gram :=
  s.g (axis 0) (axis 0) * s.g (axis 1) (axis 1) -
  s.g (axis 1) (axis 0) * s.g (axis 0) (axis 1)

/-- Kinetic energy. -/
def kinetic := ∑ j, cn (1 / 2) * (s.V j * s.V j)

/-- Momentum form obtained from the moving surface Lagrangian
(kinetic energy minus pressure). -/
def form : Form c :=
  Form.ofLag s.u s.v s.kz s.ka (s.kinetic - s.p)

private lemma half : (cn (1 / 2) + cn (1 / 2) : A c) = 1 := by
  rw [← map_add, add_halves, map_one]

private lemma kinetic_pd (f : A c) (d : Spot) :
    pd d (cn (1 / 2) * (f * f)) = f * pd d f := by
  rw [pd_mul, pd_mul, pd_cn, zero_mul, zero_add, mul_comm (pd d f),
    mul_add, ← add_mul, half, one_mul]

private lemma canonical (d : Spot) :
    flow s.u s.v (s.K d) + pd d s.u * s.kz + pd d s.v * s.ka - pd d (s.kinetic - s.p) =
      s.accel d + pd d s.p := by
  rw [map_sub, sub_sub_eq_add_sub, add_sub_right_comm, add_left_inj]
  simp only [K, kz, ka, kinetic, accel, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kinetic_pd, flow_mul, flow_pd]
  simp only [V, dz, da]
  ring

/-- Tangential acceleration and pressure gradient give the force. -/
lemma forceZ : s.form.forceZ s.v = s.accel (axis 0) + dz s.p :=
  (Form.cartanZ ..).trans (s.canonical _)

lemma forceA : s.form.forceA s.u = s.accel (axis 1) + da s.p :=
  (Form.cartanA ..).trans (s.canonical _)

def ave (f g : A c) := cn (1 / 2) * (f + g)

private lemma ave_comm (f g : A c) : ave f g = ave g f :=
  congrArg _ (add_comm f g)

private lemma ave_sub (f g : A c) : ave f g - f = cn (1 / 2) * (g - f) := by
  rw [ave, mul_add, mul_sub]
  have h := congrArg (· * f) (half (c := c))
  rw [add_mul, one_mul] at h
  nth_rw 2 [← h]
  abel

/-- Polarization identity with another choice of horizontal velocity. -/
private lemma polarize (s t : System c) :
    s.form.atSpeed (ave s.u t.u) (ave s.v t.v) =
      (∑ j, cn (1 / 2) * (s.V j * flow t.u t.v (s.P j))) - s.p := by
  have test (x y) : s.form.atSpeed x y =
      s.kinetic + (x - s.u) * s.kz + (y - s.v) * s.ka - s.p := by
    simp only [form, Form.atSpeed, Form.ofLag, sub_mul]
    abel
  rw [test, sub_left_inj, ave_sub, ave_sub]
  simp only [kinetic, kz, ka, K, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : flow t.u t.v (s.P j) =
      s.V j + (t.u - s.u) * dz (s.P j) + (t.v - s.v) * da (s.P j) := by
    rw [sub_mul, sub_mul, V, flow_def, flow_def]
    abel
  rw [h, dz, da]
  ring

lemma ave_speed (hf : FiniteSpeed u) (hg : FiniteSpeed v) :
    FiniteSpeed (ave u v) :=
  (hf.add hg).scale _

variable (t : System c)

lemma at_average (pos : ∀ j, cut k (s.P j) = cut k (t.P j))
    (press : cut k s.p = cut k t.p) :
    cut k (s.form.atSpeed (ave s.u t.u) (ave s.v t.v)) =
      cut k (t.form.atSpeed (ave s.u t.u) (ave s.v t.v)) := by
  rw [s.polarize, ave_comm, ave_comm s.v, t.polarize, map_sub, map_sub, press,
    sub_left_inj, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_mul, map_mul, V, V, cut_flow rfl rfl (pos j),
    cut_flow rfl rfl (pos j)]
  rw [mul_comm (cut k (flow s.u s.v _))]

private lemma momentum_components (s : System c) (d : Spot) :
    s.K d = s.g time d + s.u * s.g (axis 0) d + s.v * s.g (axis 1) d := by
  simp only [K, V, flow_def, dt, dz, da, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, g]

omit [Scale] in
private lemma solve {R : Type} [CommRing R] {a b c d u v x y : R}
    (h : IsUnit (a * d - b * c)) (h1 : u * a + v * b = x * a + y * b)
    (h2 : u * c + v * d = x * c + y * d) :
    u = x ∧ v = y := by
  constructor
  · apply h.mul_left_cancel
    linear_combination d * h1 - b * h2
  · apply h.mul_left_cancel
    linear_combination a * h2 - c * h1

/-- Recover velocity using metric invertibility. -/
lemma velocity (pos : ∀ j, cut k (s.P j) = cut k (t.P j)) (unit : IsUnit t.gram)
    (h : cut k s.kz = cut k t.kz ∧ cut k s.ka = cut k t.ka) :
    cut k s.u = cut k t.u ∧ cut k s.v = cut k t.v := by
  have eq (d : Spot) (hl : d.1.2 = 0) (hq : d.2 2 = 0)
      (hd : cut k (s.K d) = cut k (t.K d)) :
      cut k s.u * cut k (t.g (axis 0) d) +
        cut k s.v * cut k (t.g (axis 1) d) =
      cut k t.u * cut k (t.g (axis 0) d) +
        cut k t.v * cut k (t.g (axis 1) d) := by
    have same (e : Spot) (hl' : e.1.2 = 0) (hq' : e.2 2 = 0) :
        cut k (s.g e d) = cut k (t.g e d) := by
      rw [g, g, map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_mul, map_mul, cut_horizontal (pos j) hl hq, cut_horizontal (pos j) hl' hq']
    rw [momentum_components, momentum_components] at hd
    simpa only [map_add, map_mul, same time rfl rfl,
      same (axis 0) rfl (by simp [axis, asymptoticUnitVec]),
        same (axis 1) rfl (by simp [axis, asymptoticUnitVec]),
      add_assoc, add_right_inj] using hd
  refine solve ?_ (eq _ rfl (by simp [axis, asymptoticUnitVec]) h.1)
    (eq _ rfl (by simp [axis, asymptoticUnitVec]) h.2)
  rw [← map_mul, ← map_mul, ← map_sub]
  exact unit.map _

end System
end HarmonicTransfer.InteriorSeam.Seam

end

end OAI.MathematicalPhysics.NavierStokes
