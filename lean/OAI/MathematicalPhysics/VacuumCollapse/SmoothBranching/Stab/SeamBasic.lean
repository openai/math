module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothBranchingCx

/-!
# Raw linearized wave/ODE data

These are real vector spaces. Exogenous inputs, outputs and seam states.
No regularity, equations or growth restrictions are imposed here.

We use type copies (not reducible abbreviations) for elaboration speed.
Use the `mk` functions as constructors, e.g. `Song.mk d b`. The component
projections are linear maps; dot notation like `s.drive` still works.
The aliases `s.u`, etc., abbreviate `s.body.u`, etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

@[expose] public section

noncomputable section

open EAlg

/-- Acceleration, tape (by period), and change to rate knobs. -/
def Drive := Ground (Ten ℝ) × (ℤ → Page) × Frame.Rates

/-- Eulerian field and slots (including frame). -/
def Body (θ : Turf) := Ground (Ten ℝ) × (ℝ → Cusp.Slots θ)

/-- Drive together with response on all of spacetime. -/
def Song (θ : Turf) := Drive × Body θ

/-- Remainder-field Cauchy data and slot value. -/
def State (θ : Turf) := ((V 3 → Ten ℝ) × (V 3 → Ten ℝ)) × Cusp.Slots θ

variable {θ : Turf}

instance : AddCommGroup Drive := by unfold Drive; infer_instance
instance : Module ℝ Drive :=
  inferInstanceAs (Module ℝ (Ground (Ten ℝ) × (ℤ → Page) × Frame.Rates))

instance : AddCommGroup (Body θ) := by unfold Body; infer_instance
instance : Module ℝ (Body θ) :=
  inferInstanceAs (Module ℝ (Ground (Ten ℝ) × (ℝ → Cusp.Slots θ)))

instance : AddCommGroup (Song θ) := by unfold Song; infer_instance
instance : Module ℝ (Song θ) :=
  inferInstanceAs (Module ℝ (Drive × Body θ))

instance : AddCommGroup (State θ) := by unfold State; infer_instance
instance : Module ℝ (State θ) :=
  inferInstanceAs (Module ℝ (((V 3 → Ten ℝ) × (V 3 → Ten ℝ)) × Cusp.Slots θ))

namespace Drive

def force : Drive →ₗ[ℝ] Ground (Ten ℝ) := LinearMap.fst ..
def tape : Drive →ₗ[ℝ] (ℤ → Page) :=
  (LinearMap.fst ..).comp (LinearMap.snd ..)
def rates : Drive →ₗ[ℝ] Frame.Rates :=
  (LinearMap.snd ..).comp (LinearMap.snd ..)

def mk (f : Ground (Ten ℝ)) (p : ℤ → Page) (r : Frame.Rates) : Drive := (f, p, r)

variable (f : Ground (Ten ℝ)) (p : ℤ → Page) (r : Frame.Rates)

@[simp] theorem force_mk : (mk f p r).force = f := rfl
@[simp] theorem tape_mk : (mk f p r).tape = p := rfl
@[simp] theorem rates_mk : (mk f p r).rates = r := rfl

@[ext] theorem ext {a b : Drive} (hf : a.force = b.force)
    (hp : a.tape = b.tape) (hr : a.rates = b.rates) : a = b :=
  Prod.ext hf (Prod.ext hp hr)

end Drive

namespace Body

def u : Body θ →ₗ[ℝ] Ground (Ten ℝ) := LinearMap.fst ..
def slots : Body θ →ₗ[ℝ] (ℝ → Cusp.Slots θ) := LinearMap.snd ..

def mk (v : Ground (Ten ℝ)) (y : ℝ → Cusp.Slots θ) : Body θ := (v, y)

variable (v : Ground (Ten ℝ)) (y : ℝ → Cusp.Slots θ)

@[simp] theorem u_mk : (mk v y).u = v := rfl
@[simp] theorem slots_mk : (mk v y).slots = y := rfl

@[ext] theorem ext {a b : Body θ} (h : a.u = b.u) (h' : a.slots = b.slots) : a = b :=
  Prod.ext h h'

end Body

namespace Song

def drive : Song θ →ₗ[ℝ] Drive := LinearMap.fst ..
def body : Song θ →ₗ[ℝ] Body θ := LinearMap.snd ..

def mk (d : Drive) (b : Body θ) : Song θ := (d, b)

@[simp] theorem drive_mk (d : Drive) (b : Body θ) : (mk d b).drive = d := rfl
@[simp] theorem body_mk (d : Drive) (b : Body θ) : (mk d b).body = b := rfl

@[ext] theorem ext {s t : Song θ} (h : s.drive = t.drive)
    (h' : s.body = t.body) : s = t :=
  Prod.ext h h'

@[simp] abbrev u (s : Song θ) := s.body.u
@[simp] abbrev slots (s : Song θ) := s.body.slots
@[simp] abbrev force (s : Song θ) := s.drive.force
@[simp] abbrev tape (s : Song θ) := s.drive.tape
@[simp] abbrev rates (s : Song θ) := s.drive.rates

end Song

namespace State

def pair : State θ →ₗ[ℝ] (V 3 → Ten ℝ) × (V 3 → Ten ℝ) := LinearMap.fst ..
def slots : State θ →ₗ[ℝ] Cusp.Slots θ := LinearMap.snd ..

def mk (p : (V 3 → Ten ℝ) × (V 3 → Ten ℝ)) (y : Cusp.Slots θ) : State θ := (p, y)

variable (p : (V 3 → Ten ℝ) × (V 3 → Ten ℝ)) (y : Cusp.Slots θ)

@[simp] theorem pair_mk : (mk p y).pair = p := rfl
@[simp] theorem slots_mk : (mk p y).slots = y := rfl

@[ext] theorem ext {a b : State θ} (h : a.pair = b.pair)
    (h' : a.slots = b.slots) : a = b := Prod.ext h h'

end State

/-! ## Period shift -/

namespace Drive

/-- Advance by `n` periods. -/
def shift (P : ℝ) (n : ℤ) : Module.End ℝ Drive where
  toFun d := mk (fun t => d.force (t + n * P)) (fun k => d.tape (k + n)) d.rates
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (P : ℝ) (n : ℤ) (d : Drive)

@[simp] theorem force_shift : (shift P n d).force = fun t => d.force (t + n * P) := rfl
@[simp] theorem tape_shift : (shift P n d).tape = fun k => d.tape (k + n) := rfl
@[simp] theorem rates_shift : (shift P n d).rates = d.rates := rfl

theorem shift_shift (P : ℝ) (m n : ℤ) (d : Drive) :
    shift P m (shift P n d) = shift P (m + n) d := by
  apply ext <;> simp only [force_shift, Int.cast_add, add_mul, add_assoc, tape_shift, rates_shift]

@[simp] theorem shift_zero : shift P 0 d = d := by
  apply ext <;> simp

end Drive

namespace Body

def shift (P : ℝ) (n : ℤ) : Module.End ℝ (Body θ) where
  toFun b := mk (fun t => b.u (t + n * P)) (fun t => b.slots (t + n * P))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (P : ℝ) (n : ℤ) (b : Body θ)

@[simp] theorem u_shift : (shift P n b).u = fun t => b.u (t + n * P) := rfl
@[simp] theorem slots_shift : (shift P n b).slots = fun t => b.slots (t + n * P) := rfl

theorem shift_shift (P : ℝ) (m n : ℤ) (b : Body θ) :
    shift P m (shift P n b) = shift P (m + n) b := by
  apply ext <;> simp only [u_shift, Int.cast_add, add_mul, add_assoc, slots_shift]

@[simp] theorem shift_zero : shift P 0 b = b := by
  apply ext <;> simp

end Body

namespace Song

/-- Advance by `n` periods. -/
def shift (P : ℝ) (n : ℤ) : Module.End ℝ (Song θ) :=
  (Drive.shift P n).prodMap (Body.shift P n)

variable (P : ℝ) (n : ℤ) (s : Song θ)

@[simp] theorem drive_shift : (shift P n s).drive = Drive.shift P n s.drive := rfl
@[simp] theorem body_shift : (shift P n s).body = Body.shift P n s.body := rfl

theorem shift_shift (P : ℝ) (m n : ℤ) (s : Song θ) :
    shift P m (shift P n s) = shift P (m + n) s :=
  ext (Drive.shift_shift P m n _) (Body.shift_shift P m n _)

@[simp] theorem shift_zero : shift P 0 s = s :=
  ext (Drive.shift_zero P _) (Body.shift_zero P _)

end Song

/-! ## Simple inputs -/

namespace Drive

def accel : Ground (Ten ℝ) →ₗ[ℝ] Drive :=
  LinearMap.inl ..

def signal : (ℤ → Page) →ₗ[ℝ] Drive :=
  (LinearMap.inr ..).comp (LinearMap.inl ..)

def rate : Frame.Rates →ₗ[ℝ] Drive :=
  (LinearMap.inr ..).comp (LinearMap.inr ..)

def loop : Page →ₗ[ℝ] Drive :=
  signal.comp (LinearMap.pi (fun _ => LinearMap.id))

variable (f : Ground (Ten ℝ)) (p : ℤ → Page) (r : Frame.Rates) (u : Page)

@[simp] theorem force_accel : (accel f).force = f := rfl
@[simp] theorem tape_accel : (accel f).tape = 0 := rfl
@[simp] theorem rates_accel : (accel f).rates = 0 := rfl

@[simp] theorem force_signal : (signal p).force = 0 := rfl
@[simp] theorem tape_signal : (signal p).tape = p := rfl
@[simp] theorem rates_signal : (signal p).rates = 0 := rfl

@[simp] theorem force_rate : (rate r).force = 0 := rfl
@[simp] theorem tape_rate : (rate r).tape = 0 := rfl
@[simp] theorem rates_rate : (rate r).rates = r := rfl

@[simp] theorem force_loop : (loop u).force = 0 := rfl
@[simp] theorem tape_loop : (loop u).tape = fun _ => u := rfl
@[simp] theorem rates_loop : (loop u).rates = 0 := rfl

theorem decompose (d : Drive) :
    accel d.force + signal d.tape + rate d.rates = d := by
  apply ext <;> simp

variable (P : ℝ) (n : ℤ)

theorem shift_accel : shift P n (accel f) = accel (fun t => f (t + n * P)) := rfl

theorem shift_signal : shift P n (signal p) = signal (fun k => p (k + n)) := rfl

@[simp] theorem shift_loop : shift P n (loop u) = loop u := rfl

@[simp] theorem shift_rate : shift P n (rate r) = rate r := rfl

/-- Pure exponential tape. -/
def wind (z : ℂ) : Cx Page →ₗ[ℂ] Cx Drive where
  toFun x := Cx.ofLinear <|
    signal.comp (LinearMap.pi fun k : ℤ => (z ^ k • x).toLinear)
  map_add' x y := by
    apply Cx.ext; intro w
    change signal (fun k => (x + y) (w * z ^ k)) =
      signal (fun k => x (w * z ^ k)) + signal (fun k => y (w * z ^ k))
    rw [← map_add]
    rfl
  map_smul' a x := by
    apply Cx.ext; intro w
    change signal (fun k => x (w * z ^ k * a)) = signal (fun k => x (w * a * z ^ k))
    exact congrArg signal (funext fun k => by rw [mul_right_comm])

variable (z : ℂ) (x : Cx Page) (w : ℂ)

theorem wind_apply : wind z x w = signal (fun k => x (w * z ^ k)) := rfl

@[simp] theorem force_wind : (wind z x w).force = 0 := rfl
@[simp] theorem tape_wind : (wind z x w).tape = fun k => x (w * z ^ k) := rfl
@[simp] theorem rates_wind : (wind z x w).rates = 0 := rfl

theorem shift_wind {z : ℂ} (hz : z ≠ 0) (P : ℝ) (n : ℤ) (x : Cx Page) :
    Cx.map (shift P n) (wind z x) = z ^ n • wind z x := by
  apply Cx.ext; intro w
  rw [Cx.map_apply, wind_apply, shift_signal, Cx.smul_apply, wind_apply]
  exact congrArg signal (funext fun k => by rw [add_comm, zpow_add₀ hz, mul_assoc])

theorem wind_one : wind 1 x = Cx.map loop x := by
  apply Cx.ext; intro w
  rw [wind_apply, Cx.map_apply]
  simp only [one_zpow, mul_one]
  rfl

end Drive

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
