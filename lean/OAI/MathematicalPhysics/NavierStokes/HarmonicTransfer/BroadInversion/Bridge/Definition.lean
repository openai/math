module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Ray.RetardedMomentsForBroadWake
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.InterpolationForBroadEnergies
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
import OAI.Analysis.AsymptoticField.DirectionalDerivative


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BroadInversion.Bridge
open Analysis.AsymptoticField Set Ray
open scoped FastCol

variable [Scale]

/-! ### Physical variables -/

abbrev YPt := (((𝓡 × 𝓡) × 𝓡) × 𝓡) × 𝓡
abbrev PhysPt := YPt × 𝓡

abbrev YPt.θ (y : YPt) := y.1.1.2
abbrev YPt.ψ (y : YPt) := y.1.2
abbrev YPt.surf (y : YPt) : Surf := (y.1.1.1, y.2)

abbrev PhysPt.t (x : PhysPt) := x.1.1.1.1.1
abbrev PhysPt.z (x : PhysPt) := x.1.1.1.1.2
abbrev PhysPt.θ (x : PhysPt) := x.1.1.1.2
abbrev PhysPt.ψ (x : PhysPt) := x.1.1.2
abbrev PhysPt.y (x : PhysPt) := x.1.2
abbrev PhysPt.q (x : PhysPt) := x.2
abbrev PhysPt.surf (x : PhysPt) : Surf := ((x.t, x.z), x.y)

abbrev placeY (s : Surf) (θ ψ : 𝓡) : YPt := (((s.1, θ), ψ), s.2)
abbrev place (s : Surf) (θ ψ q : 𝓡) : PhysPt :=
  (placeY s θ ψ, q)

abbrev Raw := PhysPt → 𝓒

/-- Physical perturbation: zero early and leaving the wake. -/
structure Wake (f : Raw) : Prop where
  reg : RegularOn f physQ.dom
  silent : ∀ x : PhysPt, x ∈ physQ.dom → (x.t ≤ Time.start ∨ x.z ≤ Bs) → f x = 0

def mode (a : ℤ) (b : ℚ) (θ ψ : 𝓡) :=
  wave ((a : 𝓡) * θ + (b : 𝓡) * ψ)

/-! ### Phase chart -/

abbrev Base := (Surf × 𝓡) × 𝓡

/-- The physical endpoint corresponding to a point in phase-and-delay space.
Ignore delay and phase. -/
abbrev here (θ ψ : 𝓡) (p : Pt) : PhysPt :=
  place ((p.t, p.z), p.y) θ ψ p.q

structure Chart where
  /-- Physical density -/
  dens : Raw
  /-- Material derivative field -/
  vel : PhysPt → PhysPt
  /-- Physical sampling relation -/
  sample : PhysPt → 𝓡 → Prop
  /-- Density on independent phase chart -/
  m : Base → 𝓒
  /-- Paths at given axial delay: reciprocal speed on average -/
  tau : Pt → 𝓡
  /-- Angular change rate on average -/
  gamma : Pt → 𝓡
  /-- Footpoint speed coordinate -/
  q₁ : Pt → 𝓡
  /-- Footpoint reciprocal velocity -/
  w : Pt → 𝓡
  /-- Spin scale -/
  spin : Base → ℝ

def zWidth (z : 𝓡) := min ‖z‖ ‖emissionTimescale‖

/-- Unlike the raw ray estimate, spacetime widths do not shrink for small delay.
For use in the adjoint ODE. -/
def cap (p : Pt) : Set Pt := {v |
  ‖v.t‖ ≤ zWidth p.z / slack ∧ ‖v.z‖ ≤ zWidth p.z / slack ∧
  ‖v.y‖ ≤ slack⁻¹ ∧ ‖v.q‖ ≤ ‖B‖⁻¹ ∧
  ‖v.φ‖ ≤ slack⁻¹ ∧ ‖v.d‖ ≤ width p.d / slack}

abbrev rotate (p : Pt) : Pt := ((p.1.1, p.φ + 2 * cpi), p.d)

def Periodic {α : Type} (f : Pt → α) : Prop :=
  ∀ p ∈ domain, f (rotate p) = f p

namespace Chart

variable (c : Chart)

def time (p : Pt) := p.t - p.d * c.tau p

/-- The earlier point on the characteristic. -/
def foot (θ ψ : 𝓡) (p : Pt) : PhysPt :=
  place ((c.time p, p.z - p.d), p.y) (θ - p.d * c.gamma p) ψ (c.q₁ p)

def active : Set Pt := {p | p ∈ domain ∧ c.m p.1 ≠ 0}

/-- On the active sampling locus. -/
structure Sampled (θ ψ : 𝓡) (p : Pt) : Prop where
  active : p ∈ c.active
  lag : p.d ∈ Icc 0 dMax
  sample : c.sample (here θ ψ p) p.φ

/-- Physical points we need to see on paths. -/
def seen : Set PhysPt :=
  {x | ∃ (θ ψ : 𝓡) (p : Pt), c.Sampled θ ψ p ∧ c.time p ∈ timeTile.dom ∧ c.foot θ ψ p = x}

/-- Effective spin frequency for angular mode a. -/
def eff (a : ℤ) (p : Pt) :=
  if a = 0 then ‖sig‖ else c.spin p.1

def geom (a : ℤ) (u : 𝓡) : Geometry where
  tau := c.tau
  ang p := -(a : 𝓡) * c.gamma p
  u := u

structure Good : Prop where
  regDens : RegularOn c.dens physQ.dom
  /-- Fast phase sampling slope, locally in speed. -/
  slope (s : Surf) (ht : s.1.1 ∈ timeTile.dom) (hz : Bs / 2 < s.1.2) (hy : s.2 ∈ yBand.dom)
      (θ ψ q₀ : 𝓡) (hq : q₀ ∈ qBand.dom) :
    ∃ a b : 𝓡, ‖s.1.2‖ < ‖b‖ ∧ ∀ q ∈ qBand.dom,
      ‖q - q₀‖ ≤ ‖s.1.2‖⁻¹ → c.sample (place s θ ψ q) (a + b / q)
  dens_eq : ∀ θ ψ, ∀ p ∈ domain, c.sample (here θ ψ p) p.φ →
    c.dens (here θ ψ p) = c.m p.1
  foot_zero : ∀ θ ψ p, c.Sampled θ ψ p → p.d = 0 →
    c.foot θ ψ p = here θ ψ p
  foot_q : ∀ θ ψ p, c.Sampled θ ψ p → c.q₁ p ∈ qBand.dom
  deriv : ∀ θ ψ p, c.Sampled θ ψ p → c.time p ∈ timeTile.dom →
    HasDerivAt (fun d => c.foot θ ψ (p.1, d)) (-c.w p • c.vel (c.foot θ ψ p)) p.d
  regMass : RegularOn (fun p => c.m p.1) domain
  regW : RegularOn c.w domain
  regQ : RegularOn c.q₁ domain
  regGamma : RegularOn c.gamma domain
  perMass : Periodic (fun p => c.m p.1)
  perW : Periodic c.w
  perGamma : Periodic c.gamma
  perTau : Periodic c.tau
  jetMass : ∀ p ∈ c.active,
    JetBound (cap p) (fun p => c.m p.1) p (‖hM‖ * ‖B‖ * slack)
  jetW : ∀ p ∈ c.active, JetBound (cap p) c.w p 1
  regular : ∀ a u, (u = 1 ∨ u = 1 / 2) → (c.geom a u).Regular
  model : ∀ a, ∀ p ∈ c.active,
    ∃ u, (u = 1 ∨ u = 1 / 2) ∧ (c.geom a u).Local p (c.eff a p)

/-! ### Modest algebra

Enough smoothness in joint endpoint-and-delay variables
on a lifted representative along earlier points.
-/

structure RepCost (f : Raw) (F : Pt → 𝓒) (R : Pt → ℝ) : Prop where
  reg : RegularOn F domain
  per : Periodic F
  jet : ∀ p ∈ c.active, JetBound (cap p) F p (R p)
  eq : ∀ θ ψ p, c.Sampled θ ψ p → c.time p ∈ timeTile.dom →
    f (c.foot θ ψ p) = F p

def Modest (f : Raw) (R : Pt → ℝ) : Prop :=
  ∃ F, c.RepCost f F R

end Chart

/-! ### Canonical mode pair -/

/-- Sign indexed by a boolean; false = positive. -/
def sign {α : Type} [Neg α] (e : Bool) (a : α) : α :=
  if e then -a else a

def signed (a : ℤ) (b : ℚ) (e : Bool) : 𝓡 → 𝓡 → 𝓒 :=
  mode (sign e a) (sign e b)

def pairSum (a : ℤ) (b : ℚ) (g : Bool → Surf → 𝓒) (y : YPt) : 𝓒 :=
  signed a b false y.θ y.ψ * g false y.surf + signed a b true y.θ y.ψ * g true y.surf

structure HasPair (a : ℤ) (b : ℚ) (f : YPt → 𝓒) (g : Bool → Surf → 𝓒) : Prop where
  field : ∀ e, FieldOn (g e)
  eq : EqOn f (pairSum a b g) physY.dom
  mono : a = 0 → b = 0 → ∀ s ∈ ySlab.dom, g true s = 0

/-- Sampling also at a quarter turn. -/
def quarter (a : ℤ) (b : ℚ) (s : Surf) : YPt :=
  if a = 0 then placeY s 0 (cpi / 2 / (b : 𝓡))
  else placeY s (cpi / 2 / (a : 𝓡)) 0

def extract (a : ℤ) (b : ℚ) (f : YPt → 𝓒) (e : Bool) (s : Surf) : 𝓒 :=
  let v := f (placeY s 0 0)
  if a = 0 ∧ b = 0 then (if e then 0 else v)
  else (v - sign e cI * f (quarter a b s)) / 2

def Pair (a : ℤ) (b : ℚ) (f : YPt → 𝓒) : Prop :=
  HasPair a b f (extract a b f)

/-! ### Force algebra -/

def Silent (f : Surf → 𝓒) : Prop :=
  ∀ s ∈ ySlab.dom, (s.1.1 ≤ Time.start ∨ s.1.2 ≤ Bs) → f s = 0

namespace Chart

/-- On physical points we need along contributing paths:
a finite sum of plus-budget atoms times modest coefficients. -/
inductive Span (c : Chart) (a : ℤ) (b : ℚ) (R : Pt → ℝ) : Raw → Prop
  | atom {k : Raw} {f : Surf → 𝓒} (e : Bool)
      (hk : c.Modest k R) (hf : Plus f 1) (hs : Silent f) :
    c.Span a b R (fun x => k x * signed a b e x.θ x.ψ * f x.surf)
  | add {f g} (hf : c.Span a b R f) (hg : c.Span a b R g) :
    c.Span a b R (fun x => f x + g x)
  | congr {f g} (hf : c.Span a b R f) (he : EqOn f g c.seen) :
    c.Span a b R g

/-! ### Jacobi equation -/

/-- Linear displacement system. -/
structure System where
  w : Bool → Raw
  v : Bool → Raw
  m : Bool → Bool → Raw
  n : Bool → Bool → Raw
  f : Bool → Raw

abbrev mRate := ‖sig‖ ^ 2 * Real.exp (-0.1)
abbrev nRate := ‖sig‖ * Real.exp (-0.1)

variable (c : Chart)

def material (f : Raw) (x : PhysPt) := dirDerivWithin univ (c.vel x) f x

abbrev dot (k w : Bool → Raw) (x : PhysPt) :=
  k false x * w false x + k true x * w true x

structure Jacobi (a : ℤ) (b : ℚ) (l : System) (A : ℝ) : Prop where
  pos : 0 < A
  w : ∀ i, Wake (l.w i)
  v : ∀ i, Wake (l.v i)
  dw : ∀ i, ∀ x ∈ c.seen, c.material (l.w i) x = l.v i x
  dv : ∀ i, ∀ x ∈ c.seen, c.material (l.v i) x =
    dot (l.m i) l.w x + dot (l.n i) l.v x + l.f i x
  m : ∀ i j, c.Modest (l.m i j) (fun _ => mRate)
  n : ∀ i j, c.Modest (l.n i j) (fun _ => nRate)
  force : ∀ i, c.Span a b (fun _ => A) (l.f i)

/-- Row amplitude weight on positions (two derivatives possible at unit weight). -/
def rRate (a : ℤ) (j : ℕ) (p : Pt) :=
  (‖B‖ * c.eff a p) ^ (2 - j)

/-- Row amplitude weight on velocities. -/
def sRate (a : ℤ) (j : ℕ) (p : Pt) :=
  (‖B‖ * c.eff a p) ^ (1 - j)

/-- Tested physical expression cost at derivative order j. -/
structure Test (a : ℤ) (l : System) (f : Raw) (j : ℕ) (M : ℝ) : Prop where
  le : j ≤ 2
  pos : 0 < M
  rows : ∃ r s : Bool → Raw,
    (∀ i, c.Modest (r i) (fun p => M * c.rRate a j p)) ∧
    (∀ i, c.Modest (s i) (fun p => M * c.sRate a j p)) ∧
    EqOn f (fun x => dot r l.w x + dot s l.v x) c.seen

/-- Physical moment with density included. -/
def moment (f : Raw) (y : YPt) :=
  intervalIntegral qBand.lo qBand.hi (fun q => c.dens (y, q) * f (y, q))

end Chart

/-! ### Estimates -/

def directRate := ‖hM‖ * slack ^ 4

def gain := Real.exp (-0.015)

/-! ## Modest algebra and force spans -/

open scoped FastPack

/-! ### Domains -/

theorem surf_mem {y : YPt} : y.surf ∈ ySlab.dom ↔ y ∈ physY.dom :=
  ⟨fun h => ⟨physS_mem.mpr h.1, h.2⟩, fun h => ⟨physS_mem.mp h.1, h.2⟩⟩

theorem placeY_mem {s : Surf} {θ ψ : 𝓡} : placeY s θ ψ ∈ physY.dom ↔ s ∈ ySlab.dom :=
  surf_mem.symm

namespace Chart

variable {c : Chart} {p : Pt}

theorem Sampled.seen {θ ψ} (h : c.Sampled θ ψ p) (ht : c.time p ∈ timeTile.dom) :
    c.foot θ ψ p ∈ c.seen := ⟨_, _, _, h, ht, rfl⟩

theorem seen_z {x : PhysPt} (h : x ∈ c.seen) : Bs / 2 < x.z := by
  obtain ⟨_, _, _, hp, -, rfl⟩ := h
  exact hp.active.1.2.2.2.2.1

theorem Good.seen_sub (hc : c.Good) : c.seen ⊆ physQ.dom := by
  rintro x ⟨θ, ψ, p, hp, ht, rfl⟩
  exact ⟨placeY_mem.mpr ⟨⟨ht, trivial⟩, hp.active.1.2.1⟩, hc.foot_q _ _ _ hp⟩

theorem Good.eff_bounds (hc : c.Good) (a : ℤ) (hp : p ∈ c.active) :
    ‖sig‖ ≤ c.eff a p ∧ c.eff a p ≤ Real.exp (-0.42) := by
  obtain ⟨_, _, h⟩ := hc.model a p hp
  exact ⟨h.lo, h.hi⟩

theorem Good.spin_bounds (hc : c.Good) (hp : p ∈ c.active) :
    ‖sig‖ ≤ c.spin p.1 ∧ c.spin p.1 ≤ Real.exp (-0.42) := hc.eff_bounds 1 hp

/-! ### Modest operations -/

variable {f g k : Raw} {R S : Pt → ℝ}

namespace Modest

theorem const (z : 𝓒) : c.Modest (fun _ => z) (fun _ => ‖z‖) :=
  ⟨fun _ => z, .const z, fun _ _ => rfl, fun _ _ => .const z, fun _ _ _ _ _ => rfl⟩

theorem zero : c.Modest (fun _ => 0) (fun _ => 0) := by
  simpa using const (c := c) 0

theorem one : c.Modest (fun _ => 1) (fun _ => 1) := by
  simpa using const (c := c) 1

theorem congr (hf : c.Modest f R) (h : EqOn f g c.seen) : c.Modest g R := by
  obtain ⟨F, hf⟩ := hf
  exact ⟨F, { hf with eq := fun _ _ _ hp ht => (h (hp.seen ht)).symm.trans (hf.eq _ _ _ hp ht) }⟩

theorem mono (hf : c.Modest f R) (h : ∀ p ∈ c.active, R p ≤ S p) :
    c.Modest f S := by
  obtain ⟨F, hf⟩ := hf
  exact ⟨F, { hf with jet := fun p hp => (hf.jet _ hp).mono (h p hp) }⟩

theorem add_max (hf : c.Modest f R) (hg : c.Modest g S) :
    c.Modest (fun x => f x + g x) (fun p => max (R p) (S p)) := by
  obtain ⟨F, hf⟩ := hf
  obtain ⟨G, hg⟩ := hg
  exact ⟨fun p => F p + G p, hf.reg.add hg.reg,
    fun p hp => congrArg₂ (· + ·) (hf.per p hp) (hg.per p hp),
    fun _ hp => (hf.jet _ hp).add (hg.jet _ hp),
    fun _ _ _ hp ht => congrArg₂ (· + ·) (hf.eq _ _ _ hp ht) (hg.eq _ _ _ hp ht)⟩

theorem mul (hf : c.Modest f R) (hg : c.Modest g S) :
    c.Modest (fun x => f x * g x) (fun p => R p * S p) := by
  obtain ⟨F, hf⟩ := hf
  obtain ⟨G, hg⟩ := hg
  exact ⟨fun p => F p * G p, hf.reg.mul hg.reg,
    fun p hp => congrArg₂ (· * ·) (hf.per p hp) (hg.per p hp),
    fun _ hp => (hf.jet _ hp).mul (hg.jet _ hp),
    fun _ _ _ hp ht => congrArg₂ (· * ·) (hf.eq _ _ _ hp ht) (hg.eq _ _ _ hp ht)⟩

theorem add (hf : c.Modest f R) (hg : c.Modest g R) :
    c.Modest (fun x => f x + g x) R :=
  (hf.add_max hg).mono fun _ _ => le_of_eq (max_self _)

theorem neg (hf : c.Modest f R) : c.Modest (fun x => -f x) R := by
  simpa using (const (-1)).mul hf

end Modest

/-! ### Force spans -/

namespace Span
variable {a : ℤ} {b : ℚ}

theorem zero : c.Span a b (fun _ => 0) (fun _ => 0) :=
  .congr (.atom false .zero (Plus.zero.mono zero_le_one) (fun _ _ _ => rfl)) (fun _ _ => mul_zero _)

theorem mono (hf : c.Span a b R f) (h : ∀ p ∈ c.active, R p ≤ S p) :
    c.Span a b S f := by
  induction hf with
  | atom e hk hf hs => exact .atom e (hk.mono h) hf hs
  | add _ _ hi hj => exact hi.add hj
  | congr _ he hi => exact hi.congr he

theorem mulLeft (hf : c.Span a b R f) (hk : c.Modest k S) :
    c.Span a b (fun p => S p * R p) (fun x => k x * f x) := by
  induction hf with
  | atom e hk' hf hs =>
    exact .congr (.atom e (hk.mul hk') hf hs) (fun _ _ => by simp only [mul_assoc])
  | add _ _ hi hj => exact .congr (hi.add hj) (fun _ _ => (mul_add ..).symm)
  | congr _ he hi => exact hi.congr fun x hx => congrArg (k x * ·) (he hx)

theorem neg (hf : c.Span a b R f) : c.Span a b R (fun x => -f x) := by
  simpa using hf.mulLeft (.const (-1))

end Span
end Chart

theorem exists_unit {M : ℝ} (h : 0 < M) : ∃ z : 𝓒, z ≠ 0 ∧ ‖z‖ = M := by
  obtain ⟨r, rfl⟩ := exists_norm_col_eq h
  exact ⟨r, by simpa using norm_pos_iff.mp h, by simp⟩

theorem Silent.const_mul {f} (hf : Silent f) (z : 𝓒) : Silent (fun s => z * f s) := by
  intro s hs hw; dsimp only; rw [hf s hs hw, mul_zero]

theorem Chart.Span.single {c : Chart} {a : ℤ} {b : ℚ} {M : ℝ} {f : Surf → 𝓒} (e : Bool)
    (hf : Plus f M) (hM : 0 < M) (hs : Silent f) :
    c.Span a b (fun _ => M) (fun x => signed a b e x.θ x.ψ * f x.surf) := by
  obtain ⟨z, hz, rfl⟩ := exists_unit hM
  have hf' : Plus (fun s => z⁻¹ * f s) 1 :=
    (hf.const_mul _).mono (by rw [norm_inv, inv_mul_cancel₀ hM.ne'])
  refine .congr (.atom e (.const z) hf' (hs.const_mul _)) ?_
  intro x _; dsimp only; rw [mul_comm z, mul_assoc, ← mul_assoc z, mul_inv_cancel₀ hz, one_mul]

theorem Chart.Span.paired {c : Chart} {a : ℤ} {b : ℚ} {M : ℝ} {f g} (hc : c.Good)
    (he : HasPair a b f g) (hf : ∀ e, Plus (g e) M) (hM : 0 < M) (hs : ∀ e, Silent (g e)) :
    c.Span a b (fun _ => M) (fun x => f x.1) :=
  .congr (.add (.single false (hf _) hM (hs _)) (.single true (hf _) hM (hs _)))
    fun _ hx => (he.eq (hc.seen_sub hx).1).symm

/-! ## Canonical pair algebra -/

open Filter

variable {a : ℤ} {b : ℚ} {f f' : YPt → 𝓒} {g g' : Bool → Surf → 𝓒}

@[simp] theorem signed_zero (a b e) : signed a b e 0 0 = 1 := by simp [signed, mode]

@[simp] theorem signed_dc (e θ ψ) : signed 0 0 e θ ψ = 1 := by
  cases e <;> simp [signed, mode, sign]

@[simp] theorem quarter_surf (a b s) : (quarter a b s).surf = s := by
  unfold quarter; split <;> rfl

theorem quarter_mem {s} (a b) (hs : s ∈ ySlab.dom) : quarter a b s ∈ physY.dom :=
  surf_mem.mp (by simpa only [quarter_surf] using hs)

theorem signed_quarter (h : ¬(a = 0 ∧ b = 0)) (e s) :
    signed a b e (quarter a b s).θ (quarter a b s).ψ = sign e cI := by
  have ha : (a : 𝓡) * (quarter a b s).θ + (b : 𝓡) * (quarter a b s).ψ = cpi / 2 := by
    unfold quarter; split
    · rename_i h₀
      have : (b : 𝓡) ≠ 0 := by exact_mod_cast (show b ≠ 0 from fun e => h ⟨h₀, e⟩)
      simp only [YPt.θ, YPt.ψ, mul_zero, zero_add]; field_simp
    · rename_i h₀
      have : (a : 𝓡) ≠ 0 := by exact_mod_cast h₀
      simp only [YPt.θ, YPt.ψ, mul_zero, add_zero]; field_simp
  have hI : wave (cpi / 2) = cI := by
    have : cpi / 2 = fixed (Real.pi / 2) := by
      rw [cpi, fixed_div, fixed_ofNat]
    rw [this, wave_fixed]; simp [cI]
  cases e
  · exact (congrArg wave ha).trans hI
  · change wave (((-a : ℤ) : 𝓡) * _ + ((-b : ℚ) : 𝓡) * _) = -cI
    rw [Int.cast_neg, Rat.cast_neg, neg_mul, neg_mul, ← neg_add, ha,
      ← star_wave, hI, star_cI]

theorem HasPair.eq_extract (hf : HasPair a b f g) (e) :
    EqOn (g e) (extract a b f e) ySlab.dom := by
  intro s hs
  unfold extract
  rw [hf.eq (placeY_mem.mpr hs), hf.eq (quarter_mem _ _ hs)]
  have h₀ : pairSum a b g (placeY s 0 0) = g false s + g true s := by
    change signed _ _ _ 0 0 * g false s + signed _ _ _ 0 0 * g true s = _
    simp
  rw [h₀]
  dsimp only; split
  · rename_i h
    cases e <;> simp [hf.mono h.1 h.2 s hs]
  · rename_i h
    rw [pairSum, signed_quarter h, signed_quarter h, quarter_surf]
    cases e <;> simp [sign, mul_add, ← mul_assoc, cI_mul_cI]

namespace HasPair

theorem congr (hf : HasPair a b f g) (he : EqOn f f' physY.dom) : HasPair a b f' g :=
  { hf with eq := he.symm.trans hf.eq }

theorem congr_coeff (hf : HasPair a b f g) (he : ∀ e, EqOn (g e) (g' e) ySlab.dom) :
    HasPair a b f g' where
  field e := (hf.field e).congr (he e)
  eq y hy := by rw [hf.eq hy, pairSum, he _ (surf_mem.mpr hy), he _ (surf_mem.mpr hy)]; rfl
  mono ha hb s hs := (he _ hs).symm.trans (hf.mono ha hb s hs)

theorem pair (hf : HasPair a b f g) : Pair a b f :=
  hf.congr_coeff hf.eq_extract

theorem zero : HasPair a b (fun _ => 0) (fun _ _ => 0) where
  field _ := .zero
  eq _ _ := by simp [pairSum]
  mono _ _ _ _ := rfl

theorem add (hf : HasPair a b f g) (hf' : HasPair a b f' g') :
    HasPair a b (fun y => f y + f' y) (fun e s => g e s + g' e s) where
  field e := (hf.field e).add (hf'.field e)
  eq _ hy := by simp only [hf.eq hy, hf'.eq hy, pairSum, mul_add]; exact add_add_add_comm ..
  mono ha hb s hs := by simp [hf.mono ha hb s hs, hf'.mono ha hb s hs]

theorem mul (hf : HasPair a b f g) {m} (hm : FieldOn m) :
    HasPair a b (fun y => m y.surf * f y) (fun e s => m s * g e s) where
  field e := hm.mul (hf.field e)
  eq _ hy := by simp only [hf.eq hy, pairSum]; ring
  mono ha hb s hs := by simp [hf.mono ha hb s hs]

theorem const_mul (hf : HasPair a b f g) (z : 𝓒) :
    HasPair a b (fun y => z * f y) (fun e s => z * g e s) :=
  hf.mul (.const _)

theorem neg (hf : HasPair a b f g) : HasPair a b (fun y => -f y) (fun e s => -g e s) := by
  simpa using hf.const_mul (-1)

theorem sub (hf : HasPair a b f g) (hf' : HasPair a b f' g') :
    HasPair a b (fun y => f y - f' y) (fun e s => g e s - g' e s) := by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg

end HasPair

/-- Canonical coefficient index (merge signs if DC). -/
def index (a : ℤ) (b : ℚ) (e : Bool) := if a = 0 ∧ b = 0 then false else e

theorem signed_index (a b e θ ψ) : signed a b (index a b e) θ ψ = signed a b e θ ψ := by
  unfold index; split
  · rename_i h; simp [h.1, h.2]
  · rfl

theorem HasPair.single (a b e) {k} (hk : FieldOn k) :
    HasPair a b (fun y => signed a b e y.θ y.ψ * k y.surf)
      (fun e' => if e' = index a b e then k else fun _ => 0) where
  field _ := by split; exact hk; exact .zero
  eq y _ := by
    dsimp only
    rw [← signed_index, pairSum]
    cases index a b e <;> simp
  mono ha hb s _ := by simp [index, ha, hb]

theorem Pair.hasPair (hf : Pair a b f) : HasPair a b f (extract a b f) := hf

theorem Pair.congr (hf : Pair a b f) (he : EqOn f f' physY.dom) : Pair a b f' :=
  (hf.hasPair.congr he).pair

theorem Pair.add (hf : Pair a b f) (hf' : Pair a b f') : Pair a b (fun y => f y + f' y) :=
  (hf.hasPair.add hf'.hasPair).pair

theorem Pair.sub (hf : Pair a b f) (hf' : Pair a b f') : Pair a b (fun y => f y - f' y) :=
  (hf.hasPair.sub hf'.hasPair).pair

theorem extract_congr (a b e) (he : EqOn f f' physY.dom) :
    EqOn (extract a b f e) (extract a b f' e) ySlab.dom := by
  intro s hs
  unfold extract
  rw [he (placeY_mem.mpr hs), he (quarter_mem _ _ hs)]

theorem extract_add (a b f f' e) :
    extract a b (fun y => f y + f' y) e = fun s => extract a b f e s + extract a b f' e s := by
  funext s
  simp only [extract]
  split
  · split <;> simp
  · ring

theorem extract_mul (a b) (m : Surf → 𝓒) (f e) :
    extract a b (fun y => m y.surf * f y) e = fun s => m s * extract a b f e s := by
  funext s
  have h : (placeY s 0 0).surf = s := rfl
  simp only [extract, h, quarter_surf]
  split
  · split <;> simp
  · ring

theorem silent_extract (hf : ∀ y : YPt, y ∈ physY.dom →
    (y.surf.1.1 ≤ Time.start ∨ y.surf.1.2 ≤ Bs) → f y = 0) (a b e) :
    Silent (extract a b f e) := by
  intro s hs h
  unfold extract
  rw [hf (placeY s 0 0) (placeY_mem.mpr hs) h,
    hf _ (quarter_mem a b hs) (by unfold quarter; split <;> exact h)]
  simp

/-! ## Derivatives of canonical pairs -/

def freq (a : ℤ) (b : ℚ) (e : Bool) (v : YPt) : 𝓒 :=
  cI * (((sign e a : ℤ) : 𝓡) * v.θ + ((sign e b : ℚ) : 𝓡) * v.ψ)

private theorem signed_cdat (a b e) (v y : YPt) :
    HasRegularDerivAlongAt y v (fun y : YPt => signed a b e y.θ y.ψ)
      (freq a b e v * signed a b e y.θ y.ψ) := by
  unfold freq signed mode YPt.θ YPt.ψ
  jets
  simp

theorem HasPair.direction (hf : HasPair a b f g) {v : YPt} (hv : v.surf ∈ bandCap) :
    HasPair a b (dirDerivWithin univ v f)
      (fun e s => freq a b e v * g e s + dirDerivWithin univ v.surf (g e) s) where
  field e := ((hf.field e).const_mul _).add ((hf.field e).cd hv)
  eq y hy := by
    have h (e) :
        HasRegularDerivAlongAt y v (fun y => signed a b e y.θ y.ψ * g e y.surf)
          (signed a b e y.θ y.ψ *
            (freq a b e v * g e y.surf + dirDerivWithin univ v.surf (g e) y.surf)) := by
      have hr := (hf.field e).localReg (surf_mem.mpr hy)
      have hc : HasRegularDerivAlongAt y v YPt.surf v.surf :=
        HasRegularDerivAlongAt.id.fst.fst.fst.prod HasRegularDerivAlongAt.id.snd
      exact ((signed_cdat a b e v y).mul (HasRegularDerivAlongAt.after (g e) hc hr)).of_eq (by ring)
    have hn := hf.eq.eventuallyEq_of_mem (physY.isOpen.mem_nhds hy)
    exact (cds_congr_nhds hn [v]).trans ((h false).add (h true)).eqn
  mono ha hb s hs := by
    rw [hf.mono ha hb s hs, mul_zero, zero_add]
    exact cds_zero_near
      (eventually_of_mem (ySlab.isOpen.mem_nhds hs) (hf.mono ha hb)) [v.surf]

theorem HasPair.csurf (hf : HasPair a b f g) {v : Surf} (hv : v ∈ bandCap) :
    HasPair a b (dirDerivWithin univ (placeY v 0 0) f) (fun e => dirDerivWithin univ v (g e)) :=
  (hf.direction (v := placeY v 0 0) hv).congr_coeff fun e s _ => by
    simp [freq, YPt.θ, YPt.ψ, YPt.surf]

theorem HasPair.da (hf : HasPair a b f g) :
    HasPair a b (dirDerivWithin univ (((0, 1), 0), 0) f)
      (fun e s => cI * (sign e a : ℤ) * g e s) := by
  let v : YPt := (((0, 1), 0), 0)
  have hv : v.surf = 0 := rfl
  refine (hf.direction (v := v) (by rw [hv]; exact ⟨by simp [baseCap], rfl⟩)).congr_coeff ?_
  intro e s _
  dsimp only
  rw [hv, dirDerivWithin_zero_dir]
  simp [freq, v, YPt.θ, YPt.ψ]

end HarmonicTransfer.BroadInversion.Bridge

end

end OAI.MathematicalPhysics.NavierStokes
