module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Duhamel.Domain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Core PDE: coordinates and solver API

For a private aperture, the inner-corridor eikonal and Duhamel
solver interface (ADS). `Solver` has the main
results, proved in a separate file. Here we also give algebra,
regularity and elementary optics estimates used by the solver
itself and in applications.

Locally rescale spacetime, with coordinates U = (T,Z,X,Y) and ring
scale ℓ in these units. Include the spectator phases φ and two
memory variables q. The state variables are a meridian vector
(on the disk **in ring units**), azimuth, q, and phases (after
adding in the fiber dependence).

Rich fields on the core corridor are functions of the state, with
sharp regularity as in `Luma.Reg`. Rigidity if needed means independence
of the azimuth variable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Duhamel

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZMove KArith

section
open ZoomCalc
open Luma
open Set

variable [Request] [Design] [Block]

open scoped Matrix

abbrev Point := KV 2 × KV 4 × KV 2

/-- Price cost of phases in ring units. -/
abbrev N := hVal + 3 * τVal

/-- Price cost of phases in U units. -/
abbrev Freq := N + εVal

/-- Data for linear coordinates, pitch and frequencies. -/
structure Chart where
  a : KV 2
  b : KV 2
  aa : a ⬝ᵥ a = 1
  bb : b ⬝ᵥ b = 1
  ab : a ⬝ᵥ b = 0
  ℓ : K
  ringSize : ExactPrice εVal ℓ
  j : K
  mild : |j| ≤ 0.5
  α : K
  az : α ≠ 0
  azPrice : Price 0 α
  wind : KV 2
  wind_int : CartInt wind
  wind_price : Price (-(3 * τVal)) wind
  nT : KV 2
  nZ : KV 2
  nT_price : Price (-Freq) nT
  nZ_price : Price (-Freq) nZ
  nonres (k : KV 2) : CartInt k → Limited k → k ≠ 0 →
    Low (-N) (k ⬝ᵥ ((ℓ / (1-j^2).sqrt) • (nT + j • nZ)))

namespace Chart

variable (C : Chart)

def m := (1 - C.j ^ 2).sqrt

/-- Eikonal normalization. -/
def scale := C.ℓ / C.m

def x (U : KV 4) : K := U 2 / C.ℓ
def y (U : KV 4) : K := U 3 / C.ℓ
def mer (U : KV 4) : KV 2 := C.x U • C.a + C.y U • C.b
def phase (U : KV 4) : KV 2 := U 0 • C.nT + U 1 • C.nZ

def state (p : Point) : Site :=
  ((C.mer p.2.1, C.α * p.2.1 1, p.2.2), p.1 + C.phase p.2.1)

/-- Time-zero section. -/
def place (z : Site) : Point :=
  let U := vec4 0 (z.1.2.1 / C.α) (C.ℓ * (C.a ⬝ᵥ z.1.1)) (C.ℓ * (C.b ⬝ᵥ z.1.1))
  (z.2 - C.phase U, U, z.1.2.2)

def profile (f : Point → K) (z : Site) := f (C.place z)

/-- The memory domain (free case: dummy unrestricted memory). -/
def Q (mem : Bool) : Set (KV 2) :=
  {q | mem = true → ∃ s : ℝ, -1 < s ∧ K.real s < q 0}

/-- Domain in meridian plane. -/
def Strip : Set (KV 2) :=
  {Z | Core Z ∧ ∃ s, Shadows (C.b ⬝ᵥ Z) s ∧ |s| < 0.63}

def Region (mem : Bool) : Set Base :=
  C.Strip ×ˢ univ ×ˢ Q mem

/-- Domain in physical variables. -/
def D (mem : Bool) : Set Point :=
  {p | C.mer p.2.1 ∈ C.Strip ∧ p.2.2 ∈ Q mem}

/-- Sharp class, price at least p. -/
structure Rich (mem : Bool) (p : ℝ) (f : Point → K) : Prop where
  price : ∀ t ∈ C.D mem, Price p (f t)
  lift : LiftsOn f (C.D mem)
  still : ∀ t ∈ C.D mem, f t = C.profile f (C.state t)
  trig : ∀ z ∈ C.Region mem, Trig (fun ψ => C.profile f (z,ψ))
  soft : ∀ z ∈ C.Region mem, ¬ Ring z.1 → ∀ ψ, C.profile f (z,ψ) = C.profile f (z,0)
  arc : ∀ z : K → Base, Arc z → z 0 ∈ C.Region mem →
    (∀ t ∈ delta, High 0 (z t - z 0)) → Curve (fun t => (z t).1) → ∀ ψ,
    Arc (fun t => C.profile f (z t, ψ - turn C.wind (z t).1))

/-- Independence of time and azimuth in the state description. -/
def Rigid (mem : Bool) (f : Point → K) : Prop :=
  ∀ t ∈ C.D mem, ∀ t' : Point, C.mer t.2.1 = C.mer t'.2.1 →
    (C.state t).2 = (C.state t').2 → t.2.2 = t'.2.2 → f t = f t'

/-- Ignores dummy memory variables. -/
def Pure (f : Point → K) : Prop :=
  ∀ t ∈ C.D false, ∀ q, f t = f (t.1,t.2.1,q)

/-! ## Metric input -/

abbrev Matrix4 := Matrix (Fin 4) (Fin 4) K

def mink : Matrix4 := Matrix.diagonal (vec4 (-1) 1 1 1)

def shift (t : Point) (d : KV 2) : Point := t + (d,0,0)

/-- Near-flat inverse metric. -/
structure Metric (G : Point → Matrix4) : Prop where
  symm : ∀ t ∈ C.D false, (G t).IsSymm
  rich (i j) : C.Rich false (0.85*hVal) (fun t => G t i j - mink i j)
  rigid (i j) : C.Rigid false (fun t => G t i j)
  pure (i j) : C.Pure (fun t => G t i j)
  small : ∀ t ∈ C.D false, ∀ d i j, Price (1.90*hVal) (G (shift t d) i j - G t i j)

/-! ## Eikonal -/

/-- Distance from the displaced axis, flat. -/
def radius (U : KV 4) := ((U 2 + 1000)^2 + (U 3)^2).sqrt

def flat (U : KV 4) := U 0 - C.j * U 1 - C.m * radius U

def plain (U : KV 4) :=
  vec4 1 (-C.j) (-C.m * ((U 2 + 1000) / radius U)) (-C.m * (U 3 / radius U))

def aim := vec4 1 C.j C.m 0

def phaseFn (R : Point → K) (t : Point) :=
  C.flat t.2.1 + R t

def part (i : Fin 4) : Point := (0,Pi.single i 1,0)

def grad (f : Point → K) (t : Point) (i : Fin 4) :=
  difZ f t (part i)

def covector (R : Point → K) (t : Point) :=
  C.plain t.2.1 + grad R t

def V (G : Point → Matrix4) (R : Point → K) (t : Point) : KV 4 :=
  -(G t *ᵥ C.covector R t)

/-- Eikonal and elementary bounds. -/
structure Optic (G : Point → Matrix4) (R : Point → K) : Prop where
  rich : C.Rich false (0.7*hVal) R
  rigid : C.Rigid false R
  pure : C.Pure R
  launch : ∀ t ∈ C.D false, C.x t.2.1 = 0 → R t = 0
  null : ∀ t ∈ C.D false, C.covector R t ⬝ᵥ (G t *ᵥ C.covector R t) = 0
  first (i) : C.Rich false (0.7*hVal) (fun t => grad R t i)
  second (i j) : C.Rich false (0.7*hVal) (fun t => grad (fun u => grad R u i) t j)

/-! ## Duhamel transport -/

/-- Settings for transport. Signed choice of propagation and
optionally motion of two memory variables. -/
structure Plan (mem : Bool) where
  σ : K
  sign : σ^2 = 1
  M : ℝ
  cost : 0 ≤ M
  c : KV 2
  price : Price (-M) c
  forward : 0 ≤ c 0
  speed : 0 < M → Low (-M) (c 0)
  free : mem = false → c = 0

variable {mem : Bool}

/-- Variable motion of memory. -/
structure Drift (A : Plan mem) (c : Point → KV 2) : Prop where
  rich (i) : C.Rich mem (-A.M + εVal/2) (fun t => c t i - A.c i)

def path (G : Point → Matrix4) (R : Point → K) (A : Plan mem) (c : Point → KV 2)
    (t : Point) : Point :=
  (0,(A.σ*C.scale) • C.V G R t,-c t)

/-- Suitable source term (and suitable solution). -/
structure Source (A : Plan mem) (p : ℝ) (f : Point → K) : Prop extends Rich C mem p f where
  off : mem = true → ∀ t ∈ C.D mem, (A.σ * C.x t.2.1 < -0.22 ∨ 2 < t.2.2 0) → f t = 0

end Chart

/-- Core solvers. -/
class Solver : Prop where
  optic {C : Chart} {G} : C.Metric G → ∃ R, C.Optic G R
  transport {C : Chart} {G R} {mem} {A : Chart.Plan mem} {p f c} :
    C.Metric G → C.Optic G R → C.Drift A c → C.Source A p f →
    ∃ u, C.Source A (p + A.M) u ∧
      (mem = false → ∀ t ∈ C.D mem, C.x t.2.1 = 0 → u t = 0) ∧
      (∀ t ∈ C.D mem, HasDifZ u t (C.path G R A c t) (f t)) ∧
      (C.Rigid mem f → (∀ i, C.Rigid mem (fun t => c t i)) → C.Rigid mem u)

namespace Chart

variable (C : Chart) {mem : Bool}

/-! ## Coordinate facts and the underlying transport rig -/

theorem ba : C.b ⬝ᵥ C.a = 0 := (dotProduct_comm ..).trans C.ab

theorem jprice : Price 0 C.j := (show Price 0 (0.5:K) from by zprice []).of_abs_le
  (C.mild.trans (le_abs_self _))

theorem tilt : 0.5 < 1 - C.j^2 := by
  have a := abs_le.mp C.mild
  karith [sq_le_sq' a.1 a.2]

theorem msq : C.m ^ 2 = 1 - C.j ^ 2 := K.sq_sqrt (by karith [C.tilt])

theorem mprice : ExactPrice 0 C.m := by zprice +sign [C.tilt,C.jprice,C.msq]

theorem scalePrice : ExactPrice εVal C.scale := by
  unfold scale; zprice [C.mprice,C.ringSize]

/-- Free plan (or memory with zero velocity). -/
def straight (mem) : Plan mem where
  σ := 1
  sign := by simp
  M := 0
  cost := le_rfl
  c := 0
  price := .zero
  forward := le_refl _
  speed := fun e => (lt_irrefl _ e).elim
  free := fun _ => rfl

def rig (A : Plan mem) : Rig where
  a := A.σ • C.a
  b := C.b
  aa := by rw [smul_dotProduct,dotProduct_smul,C.aa]; simpa [sq] using A.sign
  bb := C.bb
  ab := by rw [smul_dotProduct,C.ab,smul_zero]
  wind := C.wind
  wind_int := C.wind_int
  wind_price := C.wind_price
  az := C.α * (A.σ * C.scale * C.j)
  az_price := by zprice [A.sign,C.scalePrice,C.azPrice,C.jprice]
  P := (A.σ*C.scale) • (C.nT + C.j • C.nZ)
  N := N
  rapid := by zprice []
  nonres k hk lk ek := by
    have t := C.nonres k hk lk ek
    simp only [pairZ_pi,pairZ_k]
    rw [← dotProduct,mul_smul,dotProduct_smul,smul_eq_mul]
    unfold scale m
    zprice [A.sign,t]
  memory := mem
  m := A.M
  cost := A.cost
  c := A.c
  drift := A.price
  forward := A.forward
  speed := A.speed
  free := A.free

theorem aPrice : Price 0 C.a := by
  simpa [rig,straight] using (C.rig (straight false)).price_a

theorem bPrice : Price 0 C.b := (C.rig (straight false)).price_b

theorem a_mer (U) : C.a ⬝ᵥ C.mer U = C.x U := by
  simp [mer,dotProduct_smul,C.aa,C.ab]

theorem b_mer (U) : C.b ⬝ᵥ C.mer U = C.y U := by
  simp [mer,dotProduct_smul,C.bb,C.ba]

theorem recover (Z : KV 2) : (C.a ⬝ᵥ Z) • C.a + (C.b ⬝ᵥ Z) • C.b = Z := by
  let W := (C.a ⬝ᵥ Z) • C.a + (C.b ⬝ᵥ Z) • C.b - Z
  suffices W = 0 from sub_eq_zero.mp this
  have p := (C.rig (straight false)).pyth W
  have a : C.a ⬝ᵥ W = 0 := by simp [W,dotProduct_smul,C.aa,C.ab]
  have b : C.b ⬝ᵥ W = 0 := by simp [W,dotProduct_smul,C.ba,C.bb]
  apply dotProduct_self_eq_zero.mp
  simpa [Rig.x,Rig.y,rig,straight,a,b] using p.symm

theorem x_place (z) : C.x (C.place z).2.1 = C.a ⬝ᵥ z.1.1 :=
  mul_div_cancel_left₀ _ C.ringSize.ne_zero

theorem y_place (z) : C.y (C.place z).2.1 = C.b ⬝ᵥ z.1.1 :=
  mul_div_cancel_left₀ _ C.ringSize.ne_zero

theorem mer_place (z) : C.mer (C.place z).2.1 = z.1.1 := by
  rw [mer,x_place,y_place,recover]

theorem state_place (z) : C.state (C.place z) = z := by
  unfold state
  rw [mer_place]
  unfold place
  simp [mul_div_cancel₀ _ C.az]

theorem state_add (p q) : C.state (p + q) = C.state p + C.state q := by
  simp only [state,mer,x,y,phase,Prod.snd_add,Prod.fst_add,Pi.add_apply,
    add_div,add_smul,mul_add,Prod.mk_add_mk]
  congr 1
  · congr 1; abel
  · abel

theorem state_smul (t : K) (p) : C.state (t • p) = t • C.state p := by
  simp [state,mer,x,y,phase,smul_add,mul_div_assoc,mul_smul,mul_left_comm]

theorem state_sub (p q) : C.state (p - q) = C.state p - C.state q := by
  rw [eq_sub_iff_add_eq, ← state_add,sub_add_cancel]

theorem state_lift : Lifts C.state := by
  unfold state mer x y phase; zmove

theorem place_lift : Lifts C.place := by
  unfold place phase
  simp
  zmove
  apply LiftsOn.pi
  intro i
  fin_cases i <;> simp <;> zmove

theorem rig_region (A : Plan mem) (z) :
    (C.rig A).Here z ↔ z ∈ C.Region mem :=
  ⟨fun h => ⟨⟨h.core,h.impact⟩,trivial,h.back⟩, fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

theorem place_D (mem) (z) : C.place z ∈ C.D mem ↔ z.1 ∈ C.Region mem := by
  change C.mer (C.place z).2.1 ∈ C.Strip ∧ z.1.2.2 ∈ Q mem ↔ _
  rw [mer_place]
  simp [Region]

theorem state_region (mem) (t) :
    (C.state t).1 ∈ C.Region mem ↔ t ∈ C.D mem := by
  simp [Region,state,D]

theorem state_D (A : Plan mem) (t) :
    C.state t ∈ (C.rig A).D ↔ t ∈ C.D mem :=
  (C.rig_region _ _).trans (C.state_region ..)

theorem place_here (A : Plan mem) (z) :
    C.place z ∈ C.D mem ↔ z ∈ (C.rig A).D :=
  (C.place_D ..).trans (C.rig_region ..).symm

theorem state_arc {t : K → Point} (h : Arc t) :
    Arc (fun i => C.state (t i)) := by
  unfold state mer x y phase
  zmove [h]

theorem state_base {p t} (h : Price p t) : Price (p-εVal) (C.state t).1 := by
  unfold state mer x y
  dsimp only
  have dx : Price (p-εVal) (t.2.1 2 / C.ℓ) := by zprice [h,C.ringSize]
  have dy : Price (p-εVal) (t.2.1 3 / C.ℓ) := by zprice [h,C.ringSize]
  refine Price.pair (Price.add ?_ ?_) (Price.pair ?_ ?_)
  · zprice [dx,C.aPrice]
  · zprice [dy,C.bPrice]
  · zprice [h,C.azPrice]
  · zprice [h]

theorem state_price {p t} (h : Price p t) : Price (p-Freq) (C.state t) := by
  refine ((C.state_base h).mono (by zprice [])).pair ?_
  show Price _ (C.state t).2
  dsimp only [state,phase]
  refine Price.add (h.fst.mono (by zprice [])) (Price.add ?_ ?_)
  · zprice [h,C.nT_price]
  · zprice [h,C.nZ_price]

theorem D_disc {t} (h : t ∈ C.D mem) : disc εVal t ⊆ C.D mem := by
  intro s d
  refine (C.state_D (straight mem) s).mp
    (Rig.Here.move ((C.state_D (straight mem) t).mpr h) ?_)
  obtain ⟨p,hp,g⟩ := d
  rw [← Prod.fst_sub,← C.state_sub]
  exact (C.state_base g).high (by karith [hp])

theorem D_nhds {t} (h : t ∈ C.D mem) : C.D mem ∈ nhdsZ t :=
  Filter.mem_of_superset (disc_mem_nhdsZ _) (C.D_disc h)

theorem D_mirror {t t'} (h : t ∈ C.D mem)
    (e : C.mer t.2.1 = C.mer t'.2.1) (q : t.2.2 = t'.2.2) : t' ∈ C.D mem :=
  ⟨e ▸ h.1,q ▸ h.2⟩

theorem D_free {t : Point} : t ∈ C.D false ↔ C.mer t.2.1 ∈ C.Strip :=
  ⟨And.left,fun h => ⟨h,by simp [Q]⟩⟩

theorem D_to_free : C.D mem ⊆ C.D false :=
  fun _ h => C.D_free.mpr h.1

theorem Region_to_free : C.Region mem ⊆ C.Region false :=
  fun _ h => ⟨h.1,h.2.1,by simp [Q]⟩

/-! ## Bridge -/

variable {C} {p : ℝ} {f : Point → K}

theorem Rich.good (h : C.Rich mem p f) (A : Plan mem) :
    (C.rig A).Good p (C.profile f) where
  lift := h.lift.comp (C.place_lift.restrict _) (fun _ => (C.place_here A _).mpr)
  trig e := h.trig _ ((C.rig_region ..).mp e)
  soft e := h.soft _ ((C.rig_region ..).mp e)
  arc e := h.arc _ e.arc ((C.rig_region ..).mp e.here) e.close e.mer
  price _ e := h.price _ ((C.place_here ..).mpr e)

theorem rich_of (A : Plan mem) {g : Site → K}
    (h : (C.rig A).Good p g)
    (e : ∀ t ∈ C.D mem, f t = g (C.state t)) :
    C.Rich mem p f := by
  have d (z) (hz : z.1 ∈ C.Region mem) : C.profile f z = g z :=
    (e _ ((C.place_D ..).mpr hz)).trans (congrArg g (C.state_place _))
  have m : MapsTo C.state (C.D mem) (C.rig A).D := fun _ => (C.state_D ..).mpr
  refine {
    price := fun t ht => by rw [e t ht]; exact h.price _ (m ht)
    lift := (h.lift.comp (C.state_lift.restrict _) m).congr fun t ht => (e t ht).symm
    still := fun t ht => (e t ht).trans (d (C.state t) ((C.state_region ..).mpr ht)).symm
    trig := fun z hz => ?_
    soft := fun z hz r ψ => ?_
    arc := fun z a hz c g ψ => ?_
  }
  · simpa only [fun ψ => d (z,ψ) hz] using h.trig ((C.rig_region A z).mpr hz)
  · rw [d (z,_) hz,d (z,_) hz]
    exact h.soft ((C.rig_region ..).mpr hz) r ψ
  · have t : (C.rig A).Test z := ⟨a,(C.rig_region ..).mpr hz,c,g⟩
    exact (h.arc t ψ).congr fun _ hi => (d (_,_) ((C.rig_region ..).mp (t.mem hi))).symm

theorem rig_x (C : Chart) (A : Plan mem) (t) :
    (C.rig A).x (C.state t).1.1 = A.σ * C.x t.2.1 := by
  show (A.σ • C.a) ⬝ᵥ C.mer t.2.1 = _
  rw [smul_dotProduct,a_mer,smul_eq_mul]

theorem rig_off (C : Chart) (A : Plan mem) (t) :
    (C.rig A).Off (C.state t).1 ↔
      mem = true ∧ (A.σ * C.x t.2.1 < -0.22 ∨ 2 < t.2.2 0) := by
  rw [Rig.Off,rig_x]
  rfl

theorem Source.kid {A : Plan mem} (h : C.Source A p f) :
    (C.rig A).Kid p (C.profile f) where
  toGood := h.good A
  off {z} hz o := by
    rw [← C.state_place z,rig_off] at o
    exact h.off o.1 _ ((C.place_here ..).mpr hz) o.2

theorem source_of (A : Plan mem) {g : Site → K}
    (h : (C.rig A).Kid p g)
    (e : ∀ t ∈ C.D mem, f t = g (C.state t)) :
    C.Source A p f where
  toRich := rich_of A h.toGood e
  off m t ht o := (e t ht).trans (h.off (z := C.state t)
    ((C.state_D ..).mpr ht) ((C.rig_off ..).mpr ⟨m,o⟩))

theorem Rich.source {f} (h : C.Rich false p f) (A : Plan false) : C.Source A p f :=
  ⟨h, by simp⟩

end Chart
end

/-!
## Sharp regularity on the transport domain
-/

section
open ZoomCalc
open Luma
open Set

variable [Request] [Design] [Block]

namespace Rig

variable {r : Rig} {p q : ℝ} {f g : Site → K}

/-! ## The algebra in state coordinates -/

theorem Reg.sub (a : r.Reg f) (b : r.Reg g) : r.Reg (fun z => f z - g z) where
  lift := a.lift.sub b.lift
  trig h := (a.trig h).sub (b.trig h)
  soft h e ψ := congrArg₂ _ (a.soft h e ψ) (b.soft h e ψ)
  arc h ψ := (a.arc h ψ).sub (b.arc h ψ)

theorem Good.sub (a : r.Good p f) (b : r.Good p g) :
    r.Good p (fun z => f z - g z) where
  toReg := a.toReg.sub b.toReg
  price z e := (a.price z e).sub (b.price z e)

theorem Good.add (a : r.Good p f) (b : r.Good p g) :
    r.Good p (fun z => f z + g z) where
  lift := a.lift.add b.lift
  trig h := (a.trig h).add (b.trig h)
  soft h e ψ := congrArg₂ _ (a.soft h e ψ) (b.soft h e ψ)
  arc h ψ := (a.arc h ψ).add (b.arc h ψ)
  price z e := (a.price z e).add (b.price z e)

theorem Good.zero : r.Good p (fun _ => 0) where
  lift := .const _
  trig _ := .zero
  soft _ _ _ := rfl
  arc _ _ := .const _
  price _ _ := .zero

theorem Good.change (a : r.Good p f) (h : ∀ z ∈ r.D, Price q (f z)) : r.Good q f :=
  ⟨a.toReg,h⟩

theorem Good.mono (a : r.Good p f) (h : q ≤ p) : r.Good q f :=
  a.change fun z e => (a.price z e).mono h

theorem Kid.mono (a : r.Kid p f) (h : q ≤ p) : r.Kid q f :=
  ⟨a.toGood.mono h,a.off⟩

theorem Kid.neg (a : r.Kid p f) : r.Kid p (fun z => -f z) where
  toGood := by simpa using Good.zero.sub a.toGood
  off hz h := by rw [a.off hz h, neg_zero]

variable [FourierTheory]

theorem Reg.const (c : K) : r.Reg (fun _ => c) where
  lift := .const _
  trig _ := .const _
  soft _ _ _ := rfl
  arc _ _ := .const _

theorem Good.const {c : K} (h : Price p c) : r.Good p (fun _ => c) :=
  ⟨.const _,fun _ _ => h⟩

theorem Reg.mul (a : r.Reg f) (b : r.Reg g) : r.Reg (fun z => f z * g z) where
  lift := a.lift.mul b.lift
  trig h := (a.trig h).mul (b.trig h)
  soft h e ψ := congrArg₂ _ (a.soft h e ψ) (b.soft h e ψ)
  arc h ψ := (a.arc h ψ).mul (b.arc h ψ)

theorem Good.mul (a : r.Good p f) (b : r.Good q g) :
    r.Good (p+q) (fun z => f z * g z) where
  toReg := a.toReg.mul b.toReg
  price z e := (a.price z e).mul (b.price z e)

theorem Good.shift (a : r.Good p f) (d : KV 2) : r.Good p (shift d f) where
  lift := a.lift.comp (by zmove) (fun _ h => h)
  trig h := (a.trig h).translate d
  soft h e _ := (a.soft h e _).trans (a.soft h e _).symm
  arc h ψ := (a.arc h (ψ+d)).congr fun _ _ => by
    unfold Rig.shift lock
    dsimp only
    rw [add_sub_right_comm]
  price _ e := a.price _ e

theorem Reg.limit (h : ∀ p, ∃ g, r.Reg g ∧ ∀ z ∈ r.D, Price p (f z - g z)) :
    r.Reg f where
  lift := LiftsOn.limit fun p => by
    obtain ⟨_,a,b⟩ := h p
    exact ⟨_,a.lift,fun z hz => (b z hz).sub_symm⟩
  trig hz := Trig.limit fun p => by
    obtain ⟨_,a,b⟩ := h p
    exact ⟨_,a.trig hz, fun _ => b _ hz⟩
  soft {z} hz e ψ := eq_of_price fun p => by
    obtain ⟨_,a,b⟩ := h p
    refine (b (z,ψ) hz).sub_trans ?_
    rw [a.soft hz e ψ]
    exact (b (z,0) hz).sub_symm
  arc hz ψ := arc_of_approx fun _ d p => by
    obtain ⟨_,a,b⟩ := h p
    exact ⟨_,a.arc hz ψ,fun _ ht => b _ (hz.mem (ht.high d))⟩

/-! ## Unwound boxes -/

variable {z w v : Site}

omit [FourierTheory] in
theorem costMer_nonneg : 0 ≤ costMer := by zprice []

/-- A box in literal, not locked, phases. -/
def box (z : Site) : Set Site :=
  {w | High 0 (w-z) ∧ High costMer (w.1.1 - z.1.1)}

omit [FourierTheory] in
theorem box_D (hz : z ∈ r.D) : box z ⊆ r.D :=
  fun _ d => D_disc hz d.1

omit [FourierTheory] in
theorem disc_box : disc costMer z ⊆ box z :=
  fun _ d => ⟨d.mono costMer_nonneg,d.fst.fst⟩

variable [ArcTheory] [ElemTheory]

theorem Reg.box (a : r.Reg f) (hz : z ∈ r.D) : Hol f (box z) := by
  intro g h m
  have b := m zero_mem_delta
  exact a.unlocked h (box_D hz b)
    (fun _ ht => (m ht).1.sub_trans b.1.sub_symm)
    (fun _ ht => (m ht).2.sub_trans b.2.sub_symm)

theorem Reg.onDisc (a : r.Reg f) (hz : z ∈ r.D) : Hol f (disc costMer z) :=
  (a.box hz).mono disc_box

theorem Reg.atPoint (a : r.Reg f) (hz : z ∈ r.D) : HolAt f z :=
  ⟨_,a.onDisc hz⟩

theorem Good.fee (a : r.Good p f) (hz : z ∈ r.D) (h : Price q v)
    (m : Price (q+costMer) v.1.1) :
    Price (p+q) (difZ f z v) := by
  apply (a.box hz).price_difZ_scaled (fun w d => a.price w (box_D hz d))
  intro t ht
  have : High 0 t := ht
  constructor
  · rw [add_sub_cancel_left]; zprice [this,h]
  · simp; zprice [this,m]

/-- Sensitivity in the pure phase directions is estimated from
phase differences alone. -/
theorem Reg.phase (a : r.Reg f) (hz : z ∈ r.D)
    (osc : ∀ ψ, Price p (f (z.1,ψ) - f z)) {d : KV 2} (h : Price q d) :
    Price (p+q) (difZ f z (0,d)) := by
  let g := fun ψ => f (z.1,ψ) - f z
  have b : Hol g (disc 0 z.2) := ((a.trig hz).hol _).sub (.const _)
  have hd : HasDifZ g z.2 d (difZ f z (0,d)) := by
    simpa using (((HasDifZ.const z.1).pair (HasDifZ.id (x := z.2) (v := d))).comp
      (a.atPoint hz)).sub (HasDifZ.const (f z))
  simpa [hd.difZ] using b.price_difZ_disc (fun _ _ => osc _) mem_disc_self h

/-! ### Derivatives by tiny translations -/

theorem Reg.translate (a : r.Reg f) (d : High costMer v) :
    r.Reg (fun z => f (z + v)) := by
  have m {z : Base} (hz : r.Here z) : r.Here (z + v.1) :=
    hz.move (by simpa using d.fst.mono costMer_nonneg)
  refine {
    lift := a.lift.comp (by zmove) (fun _ hz => m hz)
    trig := fun hz => (a.trig (m hz)).translate v.2
    arc := fun hz ψ => a.arc_add hz ψ v d.fst.fst (m hz.here)
    soft := fun {z} hz e _ => ?_
  }
  have r0 : ¬Ring (z + v.1).1 :=
    mt (ring_iff (by simpa using d.fst.fst.mono costMer_ge)).mp e
  exact (a.soft (m hz) r0 _).trans (a.soft (m hz) r0 _).symm

theorem Good.dif_reg (a : r.Good p f) (v : Site) :
    r.Reg (fun z => difZ f z v) := by
  refine Reg.limit fun q => ?_
  obtain ⟨t,pt⟩ := exists_price v
  obtain ⟨u,ux,uy⟩ : ∃ u, costMer - t < u ∧ q-p-2*(t-costMer) < u := by
    obtain ⟨_,h⟩ := exists_gt (max (costMer - t) (q-p-2*(t-costMer)))
    exact ⟨_,max_lt_iff.mp h⟩
  let c := mon u
  have pc : ExactPrice u c := .mon _
  have pv : Price (u+t) (c • v) := pc.price.smul pt
  have d := pv.high (by karith [ux] : costMer < _)
  refine ⟨_,(Reg.const c⁻¹).mul ((a.translate d).sub a.toReg), fun z hz => ?_⟩
  have pd : Price (u+t) (z + c • v - z) := by simpa using pv
  have e := (a.onDisc hz).price_sub_difZ_disc
    (fun _ g => a.price _ (box_D hz (disc_box g))) (add_mem_disc d) pd
  rw [add_sub_cancel_left,(a.atPoint hz).difZ_dir_smul,smul_eq_mul] at e
  refine Price.sub_symm ?_
  rw [← inv_mul_cancel_left₀ pc.ne_zero (difZ f z v),← mul_sub]
  exact (pc.inv.price.mul e).mono (by karith [uy])

theorem Good.dif (a : r.Good p f) (h : Price q v) (m : Price (q+costMer) v.1.1) :
    r.Good (p+q) (fun z => difZ f z v) :=
  ⟨a.dif_reg v,fun _ hz => a.fee hz h m⟩

open Filter in
omit [FourierTheory] [ArcTheory] [ElemTheory] in
theorem Kid.dif_off (a : r.Kid p f) (hz : z ∈ r.D) (o : r.Off z.1) (v : Site) :
    difZ f z v = 0 := by
  refine HasDifZ.difZ ((HasDifZ.const (0:K)).congr ?_)
  filter_upwards [o.near,D_nhds hz] with _ off hw using (a.off hw off).symm

theorem Kid.dif (a : r.Kid p f) (h : Price q v) (m : Price (q+costMer) v.1.1) :
    r.Kid (p+q) (fun z => difZ f z v) :=
  ⟨a.toGood.dif h m,fun hz o => a.dif_off hz o _⟩

end Rig

namespace Chart

variable {C : Chart} {mem : Bool} {p q : ℝ} {f g : Point → K}

/-! ## The corresponding algebra in physical coordinates -/

theorem Rich.congr (a : C.Rich mem p f) (e : EqOn f g (C.D mem)) :
    C.Rich mem p g :=
  rich_of _ (a.good (straight mem)) fun _ ht => (e ht).symm.trans (a.still _ ht)

theorem Rich.change (a : C.Rich mem p f) (h : ∀ t ∈ C.D mem, Price q (f t)) :
    C.Rich mem q f := { a with price := h }

theorem Rich.mono (a : C.Rich mem p f) (h : q ≤ p) : C.Rich mem q f :=
  a.change fun t ht => (a.price t ht).mono h

theorem Rich.restrict (a : C.Rich false p f) (mem) : C.Rich mem p f where
  lift := a.lift.mono C.D_to_free
  price _ h := a.price _ (C.D_to_free h)
  still _ h := a.still _ (C.D_to_free h)
  trig _ h := a.trig _ (C.Region_to_free h)
  soft _ h := a.soft _ (C.Region_to_free h)
  arc _ ar h := a.arc _ ar (C.Region_to_free h)

theorem Rigid.restrict (a : C.Rigid false f) (mem) : C.Rigid mem f :=
  fun _ h => a _ (C.D_to_free h)

theorem Rigid.congr (a : C.Rigid mem f) (e : EqOn f g (C.D mem)) : C.Rigid mem g := by
  intro _ ht _ m b c
  rw [← e ht, ← e (C.D_mirror ht m c)]
  exact a _ ht _ m b c

theorem Pure.congr (a : C.Pure f) (e : EqOn f g (C.D false)) : C.Pure g := by
  intro _ ht _
  refine (e ht).symm.trans ((a _ ht _).trans (e ?_))
  exact C.D_free.mpr ht.1

theorem Rigid.const (c) : C.Rigid mem (fun _ => c) := fun _ _ _ _ _ _ => rfl

theorem Pure.const (c) : C.Pure (fun _ => c) := fun _ _ _ => rfl

theorem Rich.zero : C.Rich mem p (fun _ => 0) :=
  rich_of (straight mem) .zero (fun _ _ => rfl)

theorem Rich.const [FourierTheory] {c} (h : Price p c) :
    C.Rich mem p (fun _ => c) :=
  rich_of (straight mem) (.const h) (fun _ _ => rfl)

theorem Rich.add (a : C.Rich mem p f) (b : C.Rich mem p g) :
    C.Rich mem p (fun t => f t + g t) :=
  rich_of (straight mem) ((a.good _).add (b.good _)) fun _ h =>
    congrArg₂ _ (a.still _ h) (b.still _ h)

theorem Rigid.add (a : C.Rigid mem f) (b : C.Rigid mem g) :
    C.Rigid mem (fun t => f t + g t) :=
  fun _ h _ m u q => congrArg₂ _ (a _ h _ m u q) (b _ h _ m u q)

theorem Pure.add (a : C.Pure f) (b : C.Pure g) : C.Pure (fun t => f t + g t) :=
  fun _ h _ => congrArg₂ _ (a _ h _) (b _ h _)

theorem Rich.sub (a : C.Rich mem p f) (b : C.Rich mem p g) :
    C.Rich mem p (fun t => f t - g t) :=
  rich_of (straight mem) ((a.good _).sub (b.good _)) fun _ h =>
    congrArg₂ _ (a.still _ h) (b.still _ h)

theorem Rigid.sub (a : C.Rigid mem f) (b : C.Rigid mem g) :
    C.Rigid mem (fun t => f t - g t) :=
  fun _ h _ m u q => congrArg₂ _ (a _ h _ m u q) (b _ h _ m u q)

theorem Pure.sub (a : C.Pure f) (b : C.Pure g) : C.Pure (fun t => f t - g t) :=
  fun _ h _ => congrArg₂ _ (a _ h _) (b _ h _)

theorem Rich.mul [FourierTheory] (a : C.Rich mem p f) (b : C.Rich mem q g) :
    C.Rich mem (p+q) (fun t => f t * g t) :=
  rich_of (straight mem) ((a.good _).mul (b.good _)) fun _ h =>
    congrArg₂ _ (a.still _ h) (b.still _ h)

theorem Rigid.mul (a : C.Rigid mem f) (b : C.Rigid mem g) :
    C.Rigid mem (fun t => f t * g t) :=
  fun _ h _ m u q => congrArg₂ _ (a _ h _ m u q) (b _ h _ m u q)

theorem Pure.mul (a : C.Pure f) (b : C.Pure g) : C.Pure (fun t => f t * g t) :=
  fun _ h _ => congrArg₂ _ (a _ h _) (b _ h _)

theorem Rich.neg (a : C.Rich mem p f) : C.Rich mem p (fun t => -f t) := by
  simpa using zero.sub a

theorem Rigid.neg (a : C.Rigid mem f) : C.Rigid mem (fun t => -f t) :=
  fun _ h _ m u q => congrArg _ (a _ h _ m u q)

theorem Pure.neg (a : C.Pure f) : C.Pure (fun t => -f t) :=
  fun _ h _ => congrArg _ (a _ h _)

section
variable {ι : Type*} {s : Finset ι} {f : ι → Point → K}

theorem Rich.sum (h : ∀ i ∈ s, C.Rich mem p (f i)) :
    C.Rich mem p (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rich.zero
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simpa [hi] using h.1.add (ih h.2)

theorem Rigid.sum (h : ∀ i ∈ s, C.Rigid mem (f i)) :
    C.Rigid mem (fun t => ∑ i ∈ s, f i t) :=
  fun _ e _ m u q => Finset.sum_congr rfl fun i hi => h i hi _ e _ m u q

theorem Pure.sum (h : ∀ i ∈ s, C.Pure (f i)) : C.Pure (fun t => ∑ i ∈ s, f i t) :=
  fun _ e _ => Finset.sum_congr rfl fun i hi => h i hi _ e _

end

/-! ## Derivatives -/

variable {t v : Point}

open Filter

theorem D_line (ht : t ∈ C.D mem) (v : Point) :
    ∀ᶠ s in nhdsZ (0 : K), t + s • v ∈ C.D mem := by
  obtain ⟨q,hv⟩ := exists_price v
  filter_upwards [eventually_high_nhdsZ (εVal-q)] with s hs
  rw [sub_zero] at hs
  exact C.D_disc ht (add_mem_disc (by zprice [hs,hv]))

theorem has_state {g : Site → K} {a} (ht : t ∈ C.D mem)
    (e : ∀ t ∈ C.D mem, f t = g (C.state t))
    (d : HasDifZ g (C.state t) (C.state v) a) : HasDifZ f t v a := by
  apply d.congr_line
  filter_upwards [D_line ht v] with s hs
  rw [e _ hs,state_add,state_smul]

theorem state_shift (C : Chart) (t d) :
    C.state (shift t d) = ((C.state t).1,(C.state t).2 + d) := by
  simp [state,shift]
  abel

theorem D_shift (ht : t ∈ C.D mem) (d) : shift t d ∈ C.D mem := by
  simpa [shift,D]

theorem Rich.shift [FourierTheory] (a : C.Rich mem p f) (d) :
    C.Rich mem p (fun t => f (shift t d)) := by
  refine rich_of _ ((a.good (straight mem)).shift d) (fun _ ht => ?_)
  rw [a.still _ (D_shift ht d), C.state_shift]
  rfl

theorem Rigid.dif (a : C.Rigid mem f) (v : Point) :
    C.Rigid mem (fun t => difZ f t v) := by
  intro t ht t' m u q
  apply difZ_congr_line
  filter_upwards [D_line ht v] with s hs
  change (C.state t).1.1 = (C.state t').1.1 at m
  apply a _ hs
  · change (C.state _).1.1 = (C.state _).1.1
    simp [state_add,m]
  · simp [state_add,u]
  · simp [q]

theorem Pure.dif (a : C.Pure f) (v : Point) : C.Pure (fun t => difZ f t v) := by
  intro t ht q
  apply difZ_congr_line
  filter_upwards [D_line ht v] with s hs using a _ hs _

theorem dif_shift (f : Point → K) (t v d) :
    difZ (fun t => f (shift t d)) t v = difZ f (shift t d) v :=
  difZ_congr_line (.of_forall fun _ => congrArg f (add_right_comm ..))

theorem state_fee (C : Chart) (h : Price q v) :
    Price (q-Freq+Rig.costMer) (C.state v).1.1 :=
  (C.state_base h).fst.mono (by zprice [])

theorem state_box (C : Chart) (t) : MapsTo C.state (disc Freq t) (Rig.box (C.state t)) := by
  rintro s ⟨q,hq,h⟩
  refine ⟨?_,?_⟩
  · rw [← state_sub]; exact (C.state_price h).high (by karith [hq])
  · rw [← Prod.fst_sub,← Prod.fst_sub,← state_sub]
    exact (C.state_fee h).high (by karith [hq])

theorem D_freq (ht : t ∈ C.D mem) : disc Freq t ⊆ C.D mem :=
  fun _ d => C.D_disc ht (d.mono (by zprice []))

theorem single_price {n} (i : Fin n) : Price 0 (Pi.single i 1 : KV n) := by
  intro j
  rw [Pi.single_apply]
  split <;> zprice []

theorem part_price (i) : Price 0 (part i) :=
  Price.zero.pair ((single_price i).pair .zero)

/-- Unit derivative in memory. -/
def cell (i : Fin 2) : Point := (0,0,Pi.single i 1)

theorem state_cell (C : Chart) (i) :
    C.state (cell i) = ((0,0,Pi.single i 1),0) := by
  simp [cell,state,mer,x,y,phase]

/-- Phase variation bound. -/
def Quiet (C : Chart) (mem : Bool) (p : ℝ) (f : Point → K) : Prop :=
  ∀ t ∈ C.D mem, ∀ d, Price p (f (shift t d) - f t)

variable [FourierTheory] [ArcTheory] [ElemTheory]

theorem Rich.onDisc (a : C.Rich mem p f) (ht : t ∈ C.D mem) :
    Hol f (disc Freq t) := by
  intro g b m
  have h := (a.good (straight mem)).box ((C.state_D ..).mpr ht)
  exact (h (C.state_arc b) ((C.state_box _).comp m)).congr fun _ hi =>
    (a.still _ (D_freq ht (m hi))).symm

theorem Rich.atPoint (a : C.Rich mem p f) (ht : t ∈ C.D mem) :
    HolAt f t := ⟨_,a.onDisc ht⟩

theorem Rich.dif_state (a : C.Rich mem p f) (v : Point) (t) (ht : t ∈ C.D mem) :
    difZ f t v = difZ (C.profile f) (C.state t) (C.state v) :=
  (has_state ht a.still
    (((a.good (straight mem)).atPoint ((C.state_D ..).mpr ht)).hasDifZ _)).difZ

theorem Rich.dif (a : C.Rich mem p f) (h : Price q v) :
    C.Rich mem (p+q-Freq) (fun t => difZ f t v) := by
  rw [add_sub_assoc]
  exact rich_of (straight mem)
    ((a.good _).dif (C.state_price h) (C.state_fee h)) (a.dif_state v)

theorem Rich.grad (a : C.Rich mem p f) (i) :
    C.Rich mem (p-Freq) (fun t => grad f t i) := by
  simpa [Chart.grad] using a.dif (part_price i)

theorem Rich.cell (a : C.Rich mem p f) (i) :
    C.Rich mem p (fun t => difZ f t (cell i)) := by
  rw [← add_zero p]
  refine rich_of _ ((a.good (straight mem)).dif ?_ ?_) (a.dif_state _)
  · rw [state_cell]; exact (.pair (.pair .zero (.pair .zero (single_price _))) .zero)
  · rw [state_cell]; exact .zero

/-- Derivative price from base width and (better) phase differences. -/
theorem Rich.grad_improved (a : C.Rich mem p f) (osc : C.Quiet mem q f)
    {b : ℝ} (bp : b ≤ p-εVal-Rig.costMer) (bq : b ≤ q-Freq) (i) :
    C.Rich mem b (fun t => Chart.grad f t i) := by
  refine (a.grad i).change fun t ht => ?_
  rw [Chart.grad,a.dif_state _ _ ht]
  have hz := (C.state_D (straight mem) t).mpr ht
  have g := a.good (straight mem)
  have e (v : Site) : v = (v.1,0) + (0,v.2) := by simp
  rw [e (C.state (part i)), (g.atPoint hz).difZ_dir_add]
  refine Price.add ?_ ?_
  · have h := C.state_base (part_price i)
    refine (g.fee (q := 0-εVal-Rig.costMer) hz
      ((h.mono (by zprice [])).pair .zero) ?_).mono (by karith [bp])
    rw [sub_add_cancel]; exact h.fst
  · refine (g.phase (p := q) hz ?_ (C.state_price (part_price i)).snd).mono (by karith [bq])
    intro ψ
    have d := osc t ht (ψ - (C.state t).2)
    rw [a.still _ (D_shift ht _),C.state_shift,add_sub_cancel,a.still _ ht] at d
    exact d

omit [ElemTheory] in
/-- Profile along a locked test with varying residual phases. -/
theorem Rich.diag (a : C.Rich mem p f) {z : K → Base} (hz : Arc z)
    (r : z 0 ∈ C.Region mem) (d : ∀ t ∈ delta, High 0 (z t - z 0))
    (m : Curve (fun t => (z t).1)) {ψ} (b : Arc ψ) {c : KV 2}
    (k : MapsTo ψ delta (disc 0 c)) :
    Arc (fun t => C.profile f (z t, ψ t - turn C.wind (z t).1)) :=
  (a.good (straight mem)).diag ⟨hz,(C.rig_region ..).mpr r,d,m⟩ b k

end Chart

namespace Chart

variable {C : Chart} {mem : Bool} {A : Plan mem} {p q : ℝ} {f g : Point → K}

theorem Source.change (a : C.Source A p f) (h : ∀ t ∈ C.D mem, Price q (f t)) :
    C.Source A q f :=
  ⟨a.toRich.change h,a.off⟩

theorem Source.mono (a : C.Source A p f) (h : q ≤ p) : C.Source A q f :=
  ⟨a.toRich.mono h,a.off⟩

theorem Source.congr (a : C.Source A p f) (e : EqOn f g (C.D mem)) :
    C.Source A p g :=
  ⟨a.toRich.congr e,fun m _ ht o => (e ht).symm.trans (a.off m _ ht o)⟩

theorem Source.zero : C.Source A p (fun _ => 0) := ⟨.zero,fun _ _ _ _ => rfl⟩

theorem Source.add (a : C.Source A p f) (b : C.Source A p g) :
    C.Source A p (fun t => f t + g t) where
  toRich := a.toRich.add b.toRich
  off m _ ht o := by rw [a.off m _ ht o,b.off m _ ht o,add_zero]

theorem Source.sub (a : C.Source A p f) (b : C.Source A p g) :
    C.Source A p (fun t => f t - g t) where
  toRich := a.toRich.sub b.toRich
  off m _ ht o := by rw [a.off m _ ht o,b.off m _ ht o,sub_self]

theorem Source.sum {ι : Type*} {s : Finset ι} {f : ι → Point → K}
    (h : ∀ i ∈ s, C.Source A p (f i)) :
    C.Source A p (fun t => ∑ i ∈ s, f i t) where
  toRich := Rich.sum fun i hi => (h i hi).toRich
  off m _ ht o := Finset.sum_eq_zero fun i hi => (h i hi).off m _ ht o

theorem Source.neg (a : C.Source A p f) : C.Source A p (fun t => -f t) := by
  simpa using zero.sub a

theorem Rich.mul_source [FourierTheory] (a : C.Rich mem p f) (b : C.Source A q g) :
    C.Source A (p+q) (fun t => f t * g t) where
  toRich := a.mul b.toRich
  off m _ ht o := by rw [b.off m _ ht o,mul_zero]

section
variable [FourierTheory] [ArcTheory] [ElemTheory]

theorem Source.dif_of (a : C.Source A p f) {v}
    (h : C.Rich mem q (fun t => difZ f t v)) :
    C.Source A q (fun t => difZ f t v) := by
  refine ⟨h, fun m t ht o => ?_⟩
  rw [a.dif_state v t ht]
  exact a.kid.dif_off ((C.state_D ..).mpr ht) ((C.rig_off ..).mpr ⟨m,o⟩) _

theorem Source.dif (a : C.Source A p f) {v} (h : Price q v) :
    C.Source A (p+q-Freq) (fun t => difZ f t v) :=
  a.dif_of (a.toRich.dif h)

end

/-! ## Reading spacetime and memory derivatives -/

def memo (f : Point → K) (t : Point) (i : Fin 2) :=
  difZ f t (cell i)

theorem space_parts (u : KV 4) :
    ((0,u,0) : Point) = ∑ i, u i • part i := by
  ext j <;> simp [part,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]

theorem memory_parts (v : KV 2) :
    ((0,0,v) : Point) = ∑ i, v i • cell i := by
  ext j <;> simp [cell,Pi.single_apply]
  fin_cases j <;> simp

variable [ArcTheory] {t : Point}

theorem dif_space (a : HolAt f t) (u) :
    difZ f t (0,u,0) = u ⬝ᵥ grad f t := by
  rw [space_parts,a.difZ_dir_sum]
  simp only [a.difZ_dir_smul]; rfl

theorem dif_memory (a : HolAt f t) (v) :
    difZ f t (0,0,v) = v ⬝ᵥ memo f t := by
  rw [memory_parts,a.difZ_dir_sum]
  simp only [a.difZ_dir_smul]; rfl

theorem dif_split (a : HolAt f t) (u v) :
    difZ f t (0,u,v) = u ⬝ᵥ grad f t + v ⬝ᵥ memo f t := by
  rw [← dif_space a,← dif_memory a,← a.difZ_dir_add]
  simp

end Chart
end

/-!
## Elementary optics
-/

open ZoomCalc
open Luma
open Set

variable [Request] [Design] [Block]

namespace Chart

open scoped Matrix

variable {C : Chart} {mem : Bool} {t : Point}

abbrev mainSize := 0.85 * hVal
abbrev premium := 1.05 * hVal

/-- Fields for the optics problem. In addition to price p, their phase
variations have the improved price p+r. -/
structure Bright (C : Chart) (r p : ℝ) (f : Point → K) : Prop extends Rich C false p f where
  rigid : C.Rigid false f
  pure : C.Pure f
  quiet : C.Quiet false (p+r) f

variable {p q r s : ℝ} {f g : Point → K}

namespace Bright

theorem base (a : C.Rich false p f) (b : C.Rigid false f) (c : C.Pure f) :
    C.Bright 0 p f := by
  refine ⟨a,b,c,fun _ h d => ?_⟩
  rw [add_zero]; exact (a.price _ (D_shift h d)).sub (a.price _ h)

theorem basic (a : C.Bright r p f) : C.Bright 0 p f :=
  base a.toRich a.rigid a.pure

theorem mono (a : C.Bright r p f) (h : q ≤ p) : C.Bright r q f :=
  ⟨a.toRich.mono h,a.rigid,a.pure,fun t e d =>
    (a.quiet t e d).mono (by karith [h])⟩

theorem congr (a : C.Bright r p f) (e : EqOn f g (C.D false)) :
    C.Bright r p g where
  toRich := a.toRich.congr e
  rigid := a.rigid.congr e
  pure := a.pure.congr e
  quiet _ h d := by
    rw [← e h, ← e (D_shift h d)]
    exact a.quiet _ h d

theorem add (a : C.Bright r p f) (b : C.Bright r p g) :
    C.Bright r p (fun t => f t + g t) where
  toRich := a.toRich.add b.toRich
  rigid := a.rigid.add b.rigid
  pure := a.pure.add b.pure
  quiet _ h d := by
    rw [add_sub_add_comm]
    exact (a.quiet _ h d).add (b.quiet _ h d)

theorem neg (a : C.Bright r p f) : C.Bright r p (fun t => -f t) where
  toRich := a.toRich.neg
  rigid := a.rigid.neg
  pure := a.pure.neg
  quiet _ h d := by simpa [sub_eq_add_neg,add_comm] using (a.quiet _ h d).neg

theorem sub (a : C.Bright r p f) (b : C.Bright r p g) :
    C.Bright r p (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem zero : C.Bright r p (fun _ => 0) :=
  ⟨.zero,.const _,.const _,fun _ _ _ => by rw [sub_self]; exact .zero⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Point → K}
    (h : ∀ i ∈ s, C.Bright r p (f i)) :
    C.Bright r p (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simpa [hi] using h.1.add (ih h.2)

variable [FourierTheory]

theorem const {c : K} (h : Price p c) : C.Bright r p (fun _ => c) :=
  ⟨.const h,.const _,.const _,fun _ _ _ => by rw [sub_self]; exact .zero⟩

theorem mul (a : C.Bright r p f) (b : C.Bright r q g) :
    C.Bright r (p+q) (fun t => f t * g t) where
  toRich := a.toRich.mul b.toRich
  rigid := a.rigid.mul b.rigid
  pure := a.pure.mul b.pure
  quiet t h d := by
    refine Price.sub_trans (b := f t * g (shift t d)) ?_ ?_
    · rw [← sub_mul,add_right_comm]
      exact (a.quiet _ h d).mul (b.price _ (D_shift h d))
    · rw [← mul_sub,add_assoc]
      exact (a.price _ h).mul (b.quiet _ h d)

theorem half (a : C.Bright r p f) :
    C.Bright r p (fun t => f t / 2) := by
  simpa [div_eq_mul_inv] using a.mul (const (by zprice [] : Price 0 ((2:K)⁻¹)))

theorem dot {f g : Point → KV 4}
    (a : ∀ i, C.Bright r p (fun t => f t i))
    (b : ∀ i, C.Bright r q (fun t => g t i)) :
    C.Bright r (p+q) (fun t => f t ⬝ᵥ g t) :=
  sum fun i _ => (a i).mul (b i)

theorem mulVec {M : Point → Matrix4} {f : Point → KV 4}
    (a : ∀ i j, C.Bright r p (fun t => M t i j))
    (b : ∀ i, C.Bright r q (fun t => f t i)) (i) :
    C.Bright r (p+q) (fun t => (M t *ᵥ f t) i) :=
  dot (f := fun t => M t i) (a i) b

end Bright

/-! ## Flat geometry -/

theorem mer_price (h : t ∈ C.D mem) : Price 0 (C.mer t.2.1) := h.1.1.price

theorem recover₂ (C : Chart) (U) : C.ℓ * (C.a ⬝ᵥ C.mer U) = U 2 := by
  rw [a_mer,x,mul_div_cancel₀ _ C.ringSize.ne_zero]

theorem recover₃ (C : Chart) (U) : C.ℓ * (C.b ⬝ᵥ C.mer U) = U 3 := by
  rw [b_mer,y,mul_div_cancel₀ _ C.ringSize.ne_zero]

theorem price₂ (h : t ∈ C.D mem) : Price εVal (t.2.1 2) := by
  rw [← C.recover₂ t.2.1]
  zprice [mer_price h,C.ringSize,C.aPrice]

theorem price₃ (h : t ∈ C.D mem) : Price εVal (t.2.1 3) := by
  rw [← C.recover₃ t.2.1]
  zprice [mer_price h,C.ringSize,C.bPrice]

theorem shifted (h : t ∈ C.D mem) : 100 < t.2.1 2 + 1000 := by
  karith [(abs_lt.mp (Rig.tiny ((price₂ h).high (by zprice [])))).1]

theorem radius_sq (U) : radius U ^ 2 = (U 2 + 1000)^2 + (U 3)^2 :=
  K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem radius_ge (U) : U 2 + 1000 ≤ radius U :=
  le_of_sq_le_sq (by rw [radius_sq]; exact le_add_of_nonneg_right (sq_nonneg _))
    (K.sqrt_nonneg _)

theorem radius_pos (h : t ∈ C.D mem) : 0 < radius t.2.1 := by
  karith [shifted h,radius_ge t.2.1]

theorem radius_price (h : t ∈ C.D mem) : ExactPrice 0 (radius t.2.1) := by
  zprice +sign [price₂ h,price₃ h,radius_sq t.2.1]

theorem plain_price (h : t ∈ C.D mem) (i) : Price 0 (C.plain t.2.1 i) := by
  fin_cases i <;> simp [plain] <;>
    zprice [C.jprice,C.mprice,price₂ h,price₃ h,radius_price h]

theorem plain_static {C : Chart} {U U' : KV 4} (e : C.mer U = C.mer U') :
    C.plain U = C.plain U' := by
  have e2 : U 2 = U' 2 := by rw [← C.recover₂ U,e,C.recover₂]
  have e3 : U 3 = U' 3 := by rw [← C.recover₃ U,e,C.recover₃]
  simp [plain,radius,e2,e3]

theorem radius_lift : Lifts radius := by
  unfold radius; zmove

theorem plain_lift (C : Chart) (mem) (i) :
    LiftsOn (fun t => C.plain t.2.1 i) (C.D mem) := by
  have nz := fun t (h : t ∈ C.D mem) => (radius_pos h).ne'
  have l : LiftsOn (fun t => radius t.2.1) (C.D mem) :=
    radius_lift.comp (by zmove) (mapsTo_univ ..)
  fin_cases i <;> simp [plain] <;> zmove [l] <;> exact nz

theorem arc_place (C : Chart) {z} (a : Arc z) :
    Arc (fun t => C.place (z t)) := by
  unfold place phase
  simp
  zmove [a]
  intro i
  fin_cases i <;> simp <;> zmove [a]

theorem bright_static [FourierTheory] (a : Hol f (C.D false)) (b : LiftsOn f (C.D false))
    (e : ∀ t ∈ C.D false, ∀ t', C.mer t.2.1 = C.mer t'.2.1 → f t = f t')
    (h : ∀ t ∈ C.D false, Price p (f t)) :
    C.Bright r p f := by
  have d (z) (hz : z ∈ C.Region false) (ψ) :
      C.profile f (z,ψ) = C.profile f (z,0) :=
    e _ ((C.place_D ..).mpr hz) _ (by rw [mer_place,mer_place])
  refine {
    lift := b
    price := h
    still := fun _ ht => e _ ht _ (by rw [mer_place]; rfl)
    trig := fun z hz => by
      rw [show (fun ψ => C.profile f (z,ψ)) = (fun _ => C.profile f (z,0)) from funext (d z hz)]
      exact .const _
    soft := fun z hz _ => d z hz
    rigid := fun _ ht _ m _ _ => e _ ht _ m
    pure := fun _ ht _ => e _ ht _ rfl
    quiet := fun t ht v => by
      rw [← e t ht (shift t v) (by simp [shift]),sub_self]
      exact .zero
    arc := ?_
  }
  intro z az hz k m ψ
  have t : (C.rig (straight false)).Test z := ⟨az,(C.rig_region ..).mpr hz,k,m⟩
  have hz' i (hi : i ∈ delta) := (C.rig_region ..).mp (t.mem hi)
  have b := a (C.arc_place (az.pair (.const 0))) (fun _ hi => (C.place_D ..).mpr (hz' _ hi))
  exact b.congr fun _ hi => (d _ (hz' _ hi) _).symm

theorem chord (h : t ∈ C.D mem) :
    Price εVal (radius t.2.1 - (t.2.1 2 + 1000)) := by
  have e : 100 < radius t.2.1 + (t.2.1 2 + 1000) := by
    karith [radius_pos h,shifted h]
  have d : (radius t.2.1 + (t.2.1 2 + 1000)) * (radius t.2.1 - (t.2.1 2 + 1000))
      = (t.2.1 3)^2 := by rw [← sq_sub_sq,radius_sq]; ring
  zprice +sign [d,e,price₃ h]

theorem aiming (h : t ∈ C.D mem) (i) :
    Price εVal ((mink *ᵥ C.plain t.2.1) i + C.aim i) := by
  fin_cases i <;> simp [mink,plain,aim,Matrix.mulVec_diagonal,-neg_mul]
  · have e : -C.m * ((t.2.1 2+1000) / radius t.2.1) + C.m =
        C.m * ((radius t.2.1 - (t.2.1 2+1000)) / radius t.2.1) := by
      rw [sub_div,div_self (radius_pos h).ne']; ring
    rw [e]
    zprice [chord h,C.mprice,radius_price h]
  · zprice [price₃ h,C.mprice,radius_price h]

theorem aim_price (C : Chart) (i) : Price 0 (C.aim i) := by
  fin_cases i <;> simp [aim] <;> zprice [C.jprice,C.mprice]

theorem mink_price (i j) : Price 0 (mink i j) := by
  rw [mink,Matrix.diagonal_apply]
  split
  · fin_cases i <;> simp <;> zprice []
  · exact .zero

theorem plain_null (h : t ∈ C.D mem) :
    C.plain t.2.1 ⬝ᵥ (mink *ᵥ C.plain t.2.1) = 0 := by
  have s := radius_sq t.2.1
  have d := C.msq
  have i := mul_inv_cancel₀ (radius_pos h).ne'
  simp [dotProduct,Fin.sum_univ_four,mink,Matrix.mulVec_diagonal,plain,div_eq_mul_inv]
  grobner

variable [ElemTheory]

theorem hol_radius (C : Chart) (mem) :
    Hol (fun t => radius t.2.1) (C.D mem) := by
  intro z a m
  apply Arc.sqrt (p := 0)
  · zmove [a]
  · rw [← radius_sq]; zprice [radius_price (m zero_mem_delta)]
  · intro _ hi
    rw [← radius_sq,← radius_sq]
    refine Price.sub ?_ ?_
    · zprice [radius_price (m hi)]
    · zprice [radius_price (m zero_mem_delta)]

theorem hol_flat (C : Chart) (mem) :
    Hol (fun t => C.flat t.2.1) (C.D mem) := by
  intro z a m
  unfold flat
  zmove [a,C.hol_radius mem a m]

theorem has_flat (h : t ∈ C.D mem) (v : Point) :
    HasDifZ (fun t => C.flat t.2.1) t v (v.2.1 ⬝ᵥ C.plain t.2.1) := by
  have u := (HasDifZ.id (x := t) (v := v)).snd.fst
  have d := ((((u.apply 2).add (.const 1000)).pow 2).add ((u.apply 3).pow 2)).sqrt
    (by rw [← radius_sq]; exact pow_pos (radius_pos h) _)
  have e := ((u.apply 0).sub ((HasDifZ.const C.j).mul (u.apply 1))).sub
    ((HasDifZ.const C.m).mul d)
  convert! e using 1
  simp [dotProduct,Fin.sum_univ_four,plain,radius]
  ring

variable [ArcTheory]

theorem hol_plain (C : Chart) (mem) (i) :
    Hol (fun t => C.plain t.2.1 i) (C.D mem) := by
  intro z a m
  have j := (C.hol_radius mem a m).inv
    (fun _ hi => (radius_price (m hi)).price) (radius_price (m zero_mem_delta)).low
  fin_cases i <;> simp [plain,div_eq_mul_inv] <;> zmove [a,j]

variable [FourierTheory]

theorem bright_plain (C : Chart) (r) (i) :
    C.Bright r 0 (fun t => C.plain t.2.1 i) :=
  bright_static (C.hol_plain ..) (C.plain_lift ..)
    (fun _ _ _ e => congrFun (plain_static e) i) (fun _ h => plain_price h i)

theorem bright_aiming (C : Chart) (r) (i) :
    C.Bright r εVal (fun t => (mink *ᵥ C.plain t.2.1) i + C.aim i) := by
  have a : C.Bright r 0 (fun t => (mink *ᵥ C.plain t.2.1) i + C.aim i) := by
    refine Bright.add ?_ (.const (C.aim_price i))
    simpa only [add_zero] using Bright.mulVec (M := fun _ => mink)
      (fun _ _ => .const (mink_price ..)) (C.bright_plain r) i
  refine ⟨a.toRich.change (fun _ h => aiming h i),a.rigid,a.pure,fun t _ d => ?_⟩
  simp [shift]

/-! ## The coefficients in the optics equation -/

variable {G : Point → Matrix4} {R : Point → K}

omit [ElemTheory] [ArcTheory] [FourierTheory] in
theorem Metric.edge (h : C.Metric G) (i j) :
    C.Bright premium mainSize (fun t => (G t - mink) i j) where
  toRich := h.rich i j
  rigid := (h.rigid i j).sub (.const _)
  pure := (h.pure i j).sub (.const _)
  quiet t ht d := by
    simp only [Matrix.sub_apply,sub_sub_sub_cancel_right]
    exact (h.small t ht d i j).mono (by zprice [])

omit [ElemTheory] [ArcTheory] in
theorem Metric.field (h : C.Metric G) (i j) :
    C.Bright premium 0 (fun t => G t i j) :=
  (((h.edge i j).mono (by zprice [] : 0 ≤ mainSize)).add
    (.const (mink_price i j))).congr (fun _ _ => sub_add_cancel ..)

/-- Drift error of the flat phase. -/
def stream (C : Chart) (G : Point → Matrix4) (t : Point) :=
  G t *ᵥ C.plain t.2.1 + C.aim

/-- Null error, halved. -/
def fault (C : Chart) (G : Point → Matrix4) (t : Point) :=
  (C.plain t.2.1 ⬝ᵥ (G t *ᵥ C.plain t.2.1)) / 2

theorem Metric.current (h : C.Metric G) (i) :
    C.Bright premium εVal (fun t => C.stream G t i) := by
  have d := Bright.mulVec h.edge (C.bright_plain premium) i
  refine ((d.mono (by zprice [])).add (C.bright_aiming premium i)).congr ?_
  intro t _
  simp [Matrix.sub_mulVec,stream,← add_assoc]

theorem Metric.error (h : C.Metric G) :
    C.Bright premium mainSize (C.fault G) := by
  have d := (Bright.dot (C.bright_plain premium)
    (Bright.mulVec h.edge (C.bright_plain premium))).half
  rw [add_zero, zero_add] at d
  refine d.congr ?_
  intro t ht
  simp [Matrix.sub_mulVec,fault,plain_null ht]

/-! ## The optical field -/

namespace Optic

omit [ElemTheory] [ArcTheory] [FourierTheory] in
theorem bright_grad (h : C.Optic G R) (i) :
    C.Bright 0 (0.7*hVal) (fun t => grad R t i) :=
  Bright.base (h.first i) (h.rigid.dif _) (h.pure.dif _)

theorem covector_field (h : C.Optic G R) (i) :
    C.Bright 0 0 (fun t => C.covector R t i) :=
  (C.bright_plain 0 i).add ((h.bright_grad i).mono (by zprice []))

theorem deflection (h : C.Optic G R) (g : C.Metric G) (i) :
    C.Bright 0 εVal (fun t => C.V G R t i - C.aim i) := by
  have b := Bright.mulVec (fun i j => (g.field i j).basic) h.bright_grad i
  refine ((g.current i).basic.add (b.mono (by zprice []))).neg.congr ?_
  intro t _
  simp [V,covector,Matrix.mulVec_add,stream]
  abel

theorem velocity (h : C.Optic G R) (g : C.Metric G) (i) :
    C.Bright 0 0 (fun t => C.V G R t i) := by
  simpa [V] using
    (Bright.mulVec (fun i j => (g.field i j).basic) h.covector_field i).neg

theorem third (h : C.Optic G R) (i j k) :
    C.Rich false (-0.35*hVal)
      (fun t => grad (fun u => grad (fun v => grad R v i) u j) t k) :=
  ((h.second i j).grad k).mono (by zprice [])

theorem phase_hol (h : C.Optic G R) (ht : t ∈ C.D false) :
    Hol (C.phaseFn R) (disc Freq t) :=
  ((C.hol_flat false).mono (D_freq ht)).add (h.rich.onDisc ht)

theorem phase_dif (h : C.Optic G R) (ht : t ∈ C.D false) (v) :
    HasDifZ (C.phaseFn R) t (0,v,0) (v ⬝ᵥ C.covector R t) := by
  have a := h.rich.atPoint ht
  rw [covector,dotProduct_add,← dif_space a]
  exact (has_flat ht (0,v,0)).add (a.hasDifZ _)

end Chart.Optic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Duhamel
