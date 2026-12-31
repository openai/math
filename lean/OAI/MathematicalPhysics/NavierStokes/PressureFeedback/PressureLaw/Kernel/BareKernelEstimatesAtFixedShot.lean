module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.KernelActionOnScenes


open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

namespace Kernel

/-!
## The pricing deck
-/

/-- Fixed workspace; horizontal directions (wide, containing thin
directions). D pays all geometry coefficients, and H is a bandwidth,
paying to restore a derivative. Vertical results on A. -/
structure Deck where
  Ω : Set AsymptoticVector3
  A : Set AsymptoticVector3
  D : ℝ
  H : ℝ
  thin : Set AsymptoticVector3
  wide : Set AsymptoticVector3
  lift : 𝓡
  op : OpenRep Ω
  price : 1 ≤ D
  bandwidth : 1 ≤ H
  lift_cost : ‖lift‖ = H⁻¹
  sub : thin ⊆ wide
  horizontal : ∀ v ∈ wide, Horizontal v
  covers : hor D ⊆ wide

namespace Deck

variable (X : Deck)
attribute [trop_rule] lift_cost

@[trop_rule] theorem price_trigger :
    Trop.Trigger X.D (1 ≤ X.D) := X.price

@[trop_rule] theorem bandwidth_trigger :
    Trop.Trigger X.H (1 ≤ X.H) := X.bandwidth

theorem zero : 0 ∈ X.wide :=
  X.covers ⟨rfl, by rw [norm_zero]; trop⟩

/-- Vertical step. -/
abbrev jump : AsymptoticVector3 := X.lift • asymptoticUnitVec 2

abbrev box (k : ℕ) : Box AsymptoticVector3 := .all X.Ω X.thin X.wide k

/-- Full horizontal jets; also vertical data on A. -/
abbrev mast : Box AsymptoticVector3 :=
  ⟨X.Ω, univ, fun x => {v | v ∈ X.wide ∨ x ∈ X.A ∧ v ∈ ball X.D}, ∅, 0⟩

theorem raise {x} (hx : x ∈ X.A) : ∃ c : 𝓡, ‖c‖ = X.H / X.D ∧ c • X.jump ∈ X.mast.thin x := by
  obtain ⟨c, hc⟩ := exists_norm_col_eq (show 0 < X.H / X.D by trop)
  refine ⟨c, hc, Or.inr ⟨hx, ?_⟩⟩
  change ‖_‖ ≤ _
  rw [jump, norm_smul, norm_smul, norm_asymptoticUnitVec]
  trop [hc]

/-- Horizontal band condition. -/
def Dense : Prop :=
  ∀ w ∈ X.wide, ∃ c : 𝓡, ‖c‖ = X.H⁻¹ ∧ c • w ∈ X.thin

/-- Price these four together. -/
def geom (s : Shot) (x : AsymptoticVector3) :=
  (s.Y x, (s x).L, s.density x, (s.density x)⁻¹)

/-- A chart including geometric data on the mast. -/
structure Seed (s : Shot) : Prop where
  ok : s.OK X.Ω
  steady : Steady X.Ω X.wide s.Y
  tab : Tab X.mast (geom s) X.D

/-- Two-chart comparison with native accuracy err². -/
structure Follow (s t : Shot) (err : ℝ) : Prop where
  pos : 0 < err
  lt : err < 1
  close : Tab X.mast (t.Y - s.Y) (err * X.D)
  step : StepTogether X.Ω X.wide s.Y t.Y X.H⁻¹ (err ^ 2)

variable {X} {s t : Shot} {f : AsymptoticVector3 → 𝓡} {k : ℕ} {B : ℝ}

theorem Dense.recover (h : X.Dense) (hf : Tab (X.box k) f B) :
    Tab (X.box (k + 1)) f (X.H * B) :=
  ⟨hf.reg, by trop [hf.nonneg], fun x hx ht => (hf.pass x hx ht).promote X.bandwidth h⟩

private theorem Seed.room (hs : X.Seed s) {x} (hx : x ∈ X.Ω) :
    X.D⁻¹ ≤ ‖s.density x‖ := by
  have e : ‖(s.density x)⁻¹‖ ≤ X.D := hs.tab.snd.snd.snd.norm hx trivial
  trop [norm_pos_iff.mpr (hs.ok.density_pos hx).ne', e]

/-!
## Local pricing

The kernel pairs a target and source. Pay for each pair at its
own scale R (physical distance, regularized).
-/

abbrev XY := AsymptoticVector3 × AsymptoticVector3

abbrev diag (v : AsymptoticVector3) : XY := (v, v)
abbrev tgt (v : AsymptoticVector3) : XY := (v, 0)
abbrev src (v : AsymptoticVector3) : XY := (0, v)

/-- Pair gap. -/
def diff (Y : AsymptoticVector3 → AsymptoticVector3) (z : XY) : AsymptoticVector3 := Y z.1 - Y z.2

/-- Diagonal steps, plus independent steps shrunk by factor a. -/
def dirs (X : Deck) (z : XY) (a : 𝓡) : Set XY :=
  diag '' X.wide ∪ (a • ·) '' (X.mast.thin z.1 ×ˢ X.mast.thin z.2)

/-- Scale R and step factor of size R/D, available at every pair. -/
structure Site (X : Deck) (s : Shot) (z : XY) (d : 𝓡) where
  R : ℝ
  a : 𝓡
  shape : Shape (X.dirs z a) z d (diff s.Y) R
  small : R ≤ X.D
  rate : ‖a‖ = R / X.D

open Filter Topology

/-- Regularization parameter in unit range. -/
structure Safe (d : 𝓡) : Prop where
  pos : 0 < d
  bound : ‖d‖ ≤ 1

theorem safe_small {r : ℝ} (hr : 0 < r) :
    ∀ᶠ d : 𝓡 in 𝓝[>] 0, Safe d ∧ ‖d‖ ≤ r := by
  have h (s : ℝ) (hs : 0 < s) : ∀ᶠ d : 𝓡 in 𝓝[>] 0, ‖d‖ ≤ s :=
    eventually_nhdsWithin_of_eventually_nhds
      (continuous_norm.continuousAt (ge_mem_nhds (by simpa)))
  filter_upwards [self_mem_nhdsWithin, h _ one_pos, h r hr] with d hd h₁ h₂
  exact ⟨⟨hd, h₁⟩, h₂⟩

theorem safe : ∀ᶠ d : 𝓡 in 𝓝[>] 0, Safe d := (safe_small one_pos).mono fun _ h => h.1

variable {d : 𝓡} {x y : AsymptoticVector3}

/-- Combine matched steps with shrunken independent steps. -/
private theorem pair_jet (hx : x ∈ X.Ω) (hy : y ∈ X.Ω)
    {Y : AsymptoticVector3 → AsymptoticVector3} {C} (h : Tab X.mast Y C)
    {R} (hm : ShiftPair Y x y X.wide R)
    {a : 𝓡} (ha : ‖a‖ ≤ 1) (hac : ‖a‖ * C ≤ R) :
    JetBound (X.dirs (x, y) a) (diff Y) (x, y) R := by
  have coarse : JetBound (X.mast.thin x ×ˢ X.mast.thin y) (diff Y) (x, y) C :=
    ((JetBound.comp_fst (h.cjet hx trivial) (fun _ h => h.1)).sub
      (JetBound.comp_snd (h.cjet hy trivial) (fun _ h => h.2))).mono (max_le le_rfl le_rfl)
  let I := ContinuousLinearMap.id 𝓡 AsymptoticVector3
  have linked := JetBound.of_affine (x, y) (I.prod I) (by simp) coarse.reg hm Set.Subset.rfl
  refine linked.enlarge coarse ?_ ha hac
  rintro _ ⟨_, h, rfl⟩
  exact ⟨Or.inl h, Or.inl h⟩

private theorem Seed.site (hs : X.Seed s) (hx : x ∈ X.Ω) (hy : y ∈ X.Ω) (hd : Safe d) :
    Nonempty (X.Site s (x, y) d) := by
  have h : Tab X.mast s.Y X.D := hs.tab.fst
  let R := max ‖diff s.Y (x, y)‖ ‖d‖
  have pos : 0 < R := (norm_pos_iff.mpr hd.pos.ne').trans_le (le_max_right ..)
  have le : R ≤ X.D := by
    unfold R diff
    trop [h.norm hx trivial, h.norm hy trivial, hd.bound]
  obtain ⟨a, ha⟩ := exists_norm_col_eq (show 0 < R / X.D by trop [pos])
  exact ⟨R, a, ⟨hd.pos, rfl,
    pair_jet hx hy (R := R) h (JetBound.mono (hs.steady _ hx _ hy) (le_max_left ..))
      (by trop [ha, le]) (by trop [ha, pos])⟩, le, ha⟩

@[trop_rule] theorem Site.trigger {z} (p : X.Site s z d) :
    Trop.Trigger p.R (0 < p.R) := p.shape.radius_pos

/-- Kernel price with gain g. -/
abbrev Site.Rich {z} (p : X.Site s z d) (L : XY → 𝓡) (g : ℕ) (M : ℝ) :=
  JetBound (X.dirs z p.a) L z (p.R⁻¹ ^ 3 * p.R ^ g * M)

/-!
## Pay for sweep
-/

def loaded (L : XY → 𝓡) (f : AsymptoticVector3 → 𝓡) (z : XY) : 𝓡 := L z * f z.2

abbrev scan (X : Deck) (L : XY → 𝓡) (f : AsymptoticVector3 → 𝓡) :=
  sweep X.Ω (loaded L f)

private theorem payload {L} (hL : RegularOn L (X.Ω ×ˢ X.Ω))
    (hf : Source X.Ω f) : Payload X.Ω X.Ω (loaded L f) :=
  (hf.static X.Ω).smul_left hL

/-- Local kernel estimate with extra directions paid by gains. -/
private theorem Seed.pay (hs : X.Seed s) {L} (hL : RegularOn L (X.Ω ×ˢ X.Ω))
    (hc : Tucked X.Ω f) (hf : Tab (X.box k) f B)
    (hx : x ∈ X.Ω) (hd : Safe d) {g : ℕ} (hg : g ≤ 5) {M} (hm : 0 ≤ M)
    (h : ∀ y ∈ X.Ω, (¬ f =ᶠ[𝓝 y] 0) → ∀ p : X.Site s (x, y) d, p.Rich L g M) :
    MixedJet X.thin X.wide (k + g) (X.scan L f) x (X.D ^ 6 * M * B) := by
  have h₀ : 0 ≤ X.D ^ 6 * M * B := by trop [hm, hf.nonneg]
  refine (payload hL ⟨hf.reg, hc⟩).gain_sweep X.op X.op hs.ok hx h₀
    (s.Y x) diag (fun _ => rfl) (fun y hy => ?_)
  by_cases hz : f =ᶠ[𝓝 y] 0
  · refine ⟨0, 1, by simp, by simp, ?_, ?_⟩
    · rw [mul_zero]
      exact MixedJet.zero.congr
        (((continuous_snd.continuousAt (x := (x, y))).eventually hz).mono fun _ hz =>
          (congrArg (_ * ·) hz).trans (mul_zero _))
    · unfold SharpAt
      trop [h₀]
  obtain ⟨p⟩ := hs.site hx hy hd
  refine ⟨p.R⁻¹ ^ 3 * X.D ^ g * M * B, p.a,
    by trop [p.rate], by trop [p.rate, p.small], ?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, mul_left_comm _ (p.R⁻¹ ^ 3), ← mul_pow,
      p.rate, div_mul_cancel₀ _ (by trop)]
    refine (MixedJet.of_cjet (h y hy hz p) (union_subset_union (image_mono X.sub) ?_)
      subset_union_left).mul ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨tgt v, ⟨Or.inl hv, Or.inl X.zero⟩, rfl⟩
    refine (hf.pass y hy trivial).insert_zero.comp_linear
      (ContinuousLinearMap.snd ..) (y := (x, y)) ?_ ?_
    · rintro _ (⟨v, hv, rfl⟩ | ⟨v, _, rfl⟩)
      · exact Or.inr hv
      · exact Or.inl (smul_zero p.a)
    · rintro _ ⟨_, hv, rfl⟩
      exact Or.inr hv
  · change ‖diff s.Y (x, y)‖ ^ 3 * _ ≤ _
    trop [p.shape.radius, hs.room hy, pow_le_pow_right₀ X.price hg, hm, hf.nonneg,
      one_le_pow₀ (n := g) X.price]

/-!
## Bare kernels

Gradient component, commuted j times with projection on some axis.
-/

structure Axis where
  n : AsymptoticVector3
  j : ℕ
  unit : ‖n‖ ≤ 1
  order : j ≤ 4

structure Edge extends Axis where
  i : Fin 3

/-- Local kernel. -/
def blade (b : Edge) (s : Shot) (d : 𝓡) (z : XY) :=
  spike b.i b.n b.j d (diff s.Y z)

/-- Bare Newton gradient: takes source in label-volume convention. -/
def bare (Ω : Set AsymptoticVector3) (s : Shot) (i : Fin 3) (f : AsymptoticVector3 → 𝓡) :=
  s.newt Ω i (fun y => (s.density y)⁻¹ * f y)

/-- Bare Newton gradient with commutation factor. -/
def twist (Ω : Set AsymptoticVector3) (s : Shot) (b : Edge)
    (f : AsymptoticVector3 → 𝓡) (x : AsymptoticVector3) :=
  bare Ω s b.i (fun y => (b.n ⬝ᵥ (s.Y x - s.Y y)) ^ b.j * f y) x

/-!
## Local prices
-/

variable (b : Edge)

namespace Site
variable (p : X.Site s (x, y) d)

private theorem regular :
    p.Rich (blade b s d) (b.j + 1) 1 := by
  refine (p.shape.spike_jet b.i b.unit _).mono ?_
  rw [pow_succ p.R b.j]
  trop [pow_pos p.shape.radius_pos b.j]

/-- One vertical step (target or source); loses an order. -/
private theorem vertical (v : XY)
    (h : ∃ c : 𝓡, ‖c‖ = X.H / X.D ∧ c • v ∈ X.mast.thin x ×ˢ X.mast.thin y) :
    p.Rich (dirDerivWithin univ v (blade b s d)) b.j (X.D ^ 2 / X.H) := by
  obtain ⟨c, hc, u⟩ := h
  have hm : (p.a * c) • v ∈ X.dirs (x, y) p.a := by
    rw [mul_smul]
    exact Or.inr ⟨_, u, rfl⟩
  have hn : p.a * c ≠ 0 := norm_pos_iff.mp (by trop [p.rate, hc])
  exact ((p.shape.spike_jet b.i b.unit b.j).dirDerivWithin_of_smul_mem hn hm).mono
    (by trop [p.rate, hc, pow_pos p.shape.radius_pos b.j])

/-- Coarser regularization; loses an order. -/
private theorem blur {e : 𝓡} (he : 0 < e) (le : ‖d‖ ≤ ‖e‖) :
    p.Rich (blade b s e - blade b s d) b.j ‖e‖ := by
  have c : 0 ≤ ‖e‖ / p.R := by trop
  refine (p.shape.spike_diff c (by trop [le]) ?_ b.i b.unit b.j he
    (by trop [p.shape.radius, le]) p.shape.jet).mono ?_
  · simp only [sub_self]
    exact (JetBound.const _).mono (by trop)
  · trop [pow_pos p.shape.radius_pos b.j]

/-- Move the geometry at coarse regularization, without losing an order. -/
private theorem move (hx : x ∈ X.Ω) (hy : y ∈ X.Ω)
    {err} (h : X.Follow s t err) (hd : ‖d‖ = err / X.H) :
    p.Rich (blade b t d - blade b s d) (b.j + 1) err := by
  have gap : JetBound (X.dirs (x, y) p.a) (fun z => diff t.Y z - diff s.Y z) (x, y) (err * p.R) := by
    refine (pair_jet hx hy h.close ?_ (by trop [p.rate, p.small])
      (by trop [p.rate, h.pos])).congr (Eventually.of_forall fun _ => ?_)
    · refine JetBound.mono (h.step _ hx _ hy) ?_
      change err ^ 2 * (‖diff s.Y (x, y)‖ ⊔ X.H⁻¹) ≤ _
      trop [p.shape.radius, h.pos, h.lt, hd]
    · simp only [diff, Pi.sub_apply]
      abel
  have tight := (gap.add p.shape.jet).mono (show _ ≤ p.R by trop [h.lt, h.pos])
  simp only [sub_add_cancel] at tight
  refine (p.shape.spike_diff h.pos.le ?_ gap b.i b.unit b.j p.shape.pos ?_ tight).mono ?_
  · rw [sub_self, norm_zero]
    trop [h.pos]
  · trop [p.shape.radius, h.pos, h.lt, gap.norm]
  · rw [pow_succ p.R b.j]
    trop [h.pos, pow_pos p.shape.radius_pos b.j]

end Site

/-!
## Sweep identities
-/

private theorem scan_sub {L R} (hL : RegularOn L (X.Ω ×ˢ X.Ω)) (hR : RegularOn R (X.Ω ×ˢ X.Ω))
    (hf : Source X.Ω f) :
    EqOn (X.scan L f - X.scan R f) (X.scan (L - R) f) X.Ω := by
  intro x hx
  rw [Pi.sub_apply, sub_eq_iff_eq_add]
  refine (labelIntegral_congr (fun y _ => ?_)).trans (labelIntegral_add X.op
    ((payload (hL.sub hR) hf).source hx) ((payload hR hf).source hx))
  simp [loaded, sub_mul]

private theorem scan_dirDerivWithin {L} (hL : RegularOn L (X.Ω ×ˢ X.Ω))
    (hf : Source X.Ω f) (v : AsymptoticVector3) :
    EqOn (dirDerivWithin univ v (X.scan L f)) (X.scan (dirDerivWithin univ (tgt v) L) f) X.Ω := by
  have p := payload hL hf
  intro x hx
  refine (p.dirDerivWithin_sweep X.op X.op hx (tgt v)).trans <|
    labelIntegral_congr fun y hy => ?_
  have hn : X.Ω ×ˢ X.Ω ∈ 𝓝 (x, y) := (X.op.prod X.op).isOpen.mem_nhds ⟨hx, hy⟩
  have hl := (hL.regAt hn).comp (f := fun z => (z, y)) (by fun_prop)
  rw [← (p.reg.regAt hn).dirDerivWithin_left v]
  dsimp only [loaded, Pi.mul_apply]
  rw [hl.cdr.dirDerivWithin_mul (RegularAt.const (f y)).cdr,
    dirDerivWithin_const, (hL.regAt hn).dirDerivWithin_left,
    mul_zero, add_zero]

private theorem scan_parts {L} (hL : RegularOn L (X.Ω ×ˢ X.Ω))
    (hf : Source X.Ω f) {u : AsymptoticVector3 → 𝓡} (hu : RegularOn u X.Ω)
    {v} {m} (hm : EqOn (dirDerivWithin univ v u) m X.Ω) :
    EqOn (X.scan L (m * f))
      (-(X.scan (dirDerivWithin univ (src v) L)
        (u * f) + X.scan L (u * dirDerivWithin univ v f))) X.Ω := by
  intro x hx
  have hL' := hL.cds_univ (X.op.prod X.op).isOpen [src v]
  refine (labelIntegral_congr ?_).trans <|
    (((payload hL hf).source hx).parts X.op hu v).trans <| congrArg Neg.neg <|
      (labelIntegral_congr ?_).trans (labelIntegral_add X.op
        ((payload hL' (hf.smul_left hu)).source hx)
        ((payload hL ((hf.deriv X.op v).smul_left hu)).source hx))
  · intro y hy
    simp only [loaded, hm hy, smul_eq_mul, Pi.mul_apply]
    exact mul_left_comm ..
  · intro y hy
    have hn : X.Ω ×ˢ X.Ω ∈ 𝓝 (x, y) := (X.op.prod X.op).isOpen.mem_nhds ⟨hx, hy⟩
    have hl := (hL.regAt hn).comp (f := fun z => (x, z)) (by fun_prop)
    dsimp only [loaded, Pi.mul_apply]
    rw [hl.cdr.dirDerivWithin_mul (hf.reg.regAt (X.op.isOpen.mem_nhds hy)).cdr,
      (hL.regAt hn).dirDerivWithin_right]
    simp only [smul_eq_mul, src]
    ring

private theorem primitive {m r} (h : Wisp X.Ω m r) (k) :
    ∃ u, Tab (X.box k) u (X.H * r) ∧ EqOn (dirDerivWithin univ X.jump u) m X.Ω := by
  obtain ⟨u, hu, hb, e⟩ := h.primitive
  have t : Tab (X.box k) u r := by
    refine ⟨hu, h.nonneg, fun x hx _ => MixedJet.of_cjet ?_ X.sub .rfl⟩
    have n := X.op.isOpen.mem_nhds hx
    exact JetBound.of_dirDerivWithin (hu.regAt n) (hb x hx) fun v hv =>
      ((JetBound.const (0 : 𝓡)).mono (by simpa using h.nonneg)).congr
        (eventually_of_mem n fun _ hy => by rw [e _ hy, X.horizontal v hv, mul_zero])
  refine ⟨_, ((Tab.const X.lift⁻¹).mul t).mono (by trop [h.nonneg]), fun x hx => ?_⟩
  have ne : X.lift ≠ 0 := norm_pos_iff.mp (by trop)
  rw [(hu.regAt (X.op.isOpen.mem_nhds hx)).cdr.dirDerivWithin_const_mul,
    jump, dirDerivWithin_smul_dir,
    smul_eq_mul, inv_mul_cancel_left₀ ne]
  simp [e x hx, asymptoticUnitVec]

/-!
## Integrated prices
-/

namespace Seed

variable (hs : X.Seed s)
include hs

private theorem reg_diff : RegularOn (diff s.Y) (X.Ω ×ˢ X.Ω) :=
  (hs.ok.regY.comp RegularOn.id.fst (fun _ h => h.1)).sub
    (hs.ok.regY.comp RegularOn.id.snd (fun _ h => h.2))

private theorem reg_blade (hd : 0 < d) : RegularOn (blade b s d) (X.Ω ×ˢ X.Ω) :=
  RegularOn.comp (g := spike b.i b.n b.j d) (regular_spike _ _ _ hd)
    hs.reg_diff (fun _ _ => trivial)

variable [NearlyInternal.ColKernelTheory]

private theorem limit (hf : Source X.Ω f) :
    Approaches X.Ω (fun d => X.scan (blade b s d) f) (twist X.Ω s b f) := by
  let L (z : XY) := (b.n ⬝ᵥ diff s.Y z) ^ b.j
  have hL : RegularOn L (X.Ω ×ˢ X.Ω) := ((RegularOn.const b.n).dot hs.reg_diff).pow _
  have ha := emit_approaches (Scene.const X.op X.op hs.ok) (MovingDomain.door_cPDNewton b.i)
    hs.ok.regY (payload hL hf) (fun x y => (s.density y)⁻¹ * (L (x, y) * f y))
    (fun _ _ _ _ => rfl)
  refine ha.2.congr (fun _ x _ => labelIntegral_congr fun y _ => ?_) (fun _ _ => rfl)
  exact mul_assoc _ _ _

section
variable (hc : Tucked X.Ω f) (hf : Tab (X.box k) f B)
include hc hf

/-- The full smoothing gain. -/
theorem budget_twist :
    Tab (X.box (k + (b.j + 1))) (twist X.Ω s b f) (X.D ^ 8 * B) := by
  refine (hs.limit b ⟨hf.reg, hc⟩).tab (by trop [hf.nonneg]) (fun x hx _ => ?_)
  filter_upwards [safe] with d hd
  exact (hs.pay (hs.reg_blade b hd.pos) hc hf hx hd (Nat.succ_le_succ b.order)
    zero_le_one (fun _ _ _ p => p.regular b)).mono (by trop [hf.nonneg])

omit [NearlyInternal.ColKernelTheory] in
/-- Recover one lost order using bandwidth. -/
private theorem recovered (dn : X.Dense) {L} (hL : RegularOn L (X.Ω ×ˢ X.Ω))
    (hx : x ∈ X.Ω) (hd : Safe d)
    {M} (hm : 0 ≤ M)
    (h : ∀ y ∈ X.Ω, (¬ f =ᶠ[𝓝 y] 0) → ∀ p : X.Site s (x, y) d, p.Rich L b.j M) :
    MixedJet X.thin X.wide (k + (b.j + 1)) (X.scan L f) x (X.D ^ 6 * M * (X.H * B)) := by
  rw [show k + (b.j + 1) = k + 1 + b.j by omega]
  exact hs.pay hL hc (dn.recover hf) hx hd (b.order.trans (by decide)) hm h

/-- Also get one vertical step in A. -/
theorem rise_twist (dn : X.Dense ∨ X.A = ∅) :
    PlusTab (X.box (k + (b.j + 1))) X.A X.jump (twist X.Ω s b f) (X.D ^ 8 * B) := by
  have l := hs.limit b ⟨hf.reg, hc⟩
  refine ⟨X.op.isOpen, hs.budget_twist b hc hf, (l.deriv X.jump).tab (by trop [hf.nonneg])
    (fun x hx ha => ?_)⟩
  have dn := dn.resolve_right (Set.Nonempty.ne_empty ⟨_, ha.2⟩)
  filter_upwards [safe] with d hd
  have h := hs.reg_blade b hd.pos
  obtain ⟨c, hc', hm⟩ := X.raise ha.2
  have w := hs.recovered b hc hf dn (h.cds_univ (X.op.prod X.op).isOpen [tgt X.jump]) hx hd
    (by trop) (fun _ _ _ p => p.vertical b _ ⟨c, hc', hm, Or.inl (by simpa [tgt] using X.zero)⟩)
  exact (w.mono (by trop [hf.nonneg])).congr
    ((scan_dirDerivWithin h ⟨hf.reg, hc⟩ _).eventuallyEq_of_mem (X.op.isOpen.mem_nhds hx))

variable (dn : X.Dense)
include dn

omit [NearlyInternal.ColKernelTheory] in
private theorem blur {d e} (hd : Safe d) (he : Safe e) (hle : ‖d‖ ≤ ‖e‖)
    {x} (hx : x ∈ X.Ω) :
    MixedJet X.thin X.wide (k + (b.j + 1))
      (X.scan (blade b s e) f - X.scan (blade b s d) f)
      x (X.D ^ 6 * ‖e‖ * (X.H * B)) := by
  have h := hs.reg_blade b he.pos
  have h' := hs.reg_blade b hd.pos
  exact (hs.recovered b hc hf dn (h.sub h') hx hd (norm_nonneg _)
    (fun _ _ _ p => p.blur b he.pos hle)).congr
      ((scan_sub h h' ⟨hf.reg, hc⟩).eventuallyEq_of_mem (X.op.isOpen.mem_nhds hx))

/-- Through a common coarse regularization:
the two pieces changing radius use the dense band and lose H,
while the piece comparing geometries does not. -/
theorem compare_twist (ht : X.Seed t) {err} (h : X.Follow s t err) :
    Tab (X.box (k + (b.j + 1))) (twist X.Ω t b f - twist X.Ω s b f)
      (err * (X.D ^ 8 * B)) := by
  have hsrc : Source X.Ω f := ⟨hf.reg, hc⟩
  have l := (ht.limit b hsrc).sub (hs.limit b hsrc)
  refine l.tab (by trop [hf.nonneg, h.pos]) (fun x hx _ => ?_)
  let e := cpowN (Real.log (err / X.H))
  have ne : ‖e‖ = err / X.H := (norm_cpowN _).trans (Real.exp_log (by trop [h.pos]))
  have he : Safe e := ⟨cpowN_pos _, by trop [ne, h.pos, h.lt]⟩
  have ht' := ht.reg_blade b he.pos
  have hs' := hs.reg_blade b he.pos
  have w := (hs.pay (ht'.sub hs') hc hf hx he (Nat.succ_le_succ b.order) h.pos.le
    (fun _ hy _ p => p.move b hx hy h ne)).congr
      ((scan_sub ht' hs' hsrc).eventuallyEq_of_mem (X.op.isOpen.mem_nhds hx))
  filter_upwards [safe_small (norm_pos_iff.mpr he.pos.ne')] with d hd
  refine (((w.add (hs.blur b hc hf dn hd.1 he hd.2 hx)).sub
    (ht.blur b hc hf dn hd.1 he hd.2 hx)).mono (by trop [ne, h.pos, hf.nonneg])).congr
      (Eventually.of_forall fun _ => ?_)
  simp only [Pi.sub_apply]
  abel

end

/-- Send a masked payload supported inside the vertical region;
extract one factor H⋅r and retain the full smoothing gain. -/
theorem kill_twist (dn : X.Dense) (ha : IsClosed X.A)
    (hc : Tucked X.Ω f) (hi : Inside X.Ω X.A f)
    (hf : PlusTab (X.box k) X.A X.jump f B) {m r} (hm : Wisp X.Ω m r) :
    Tab (X.box (k + (b.j + 1))) (twist X.Ω s b (m * f)) ((X.H * r) * (X.D ^ 8 * B)) := by
  -- Vertical bound even away from A, by support.
  have hf' : Tab (X.box k) (dirDerivWithin univ X.jump f) B := by
    refine ⟨hf.extra.reg, hf.nonneg, fun x hx _ => ?_⟩
    by_cases h : x ∈ X.A
    · exact hf.extra.pass x hx ⟨trivial, h⟩
    · exact (MixedJet.zero.mono hf.nonneg).congr
        ((hi.cd X.op.isOpen ha X.jump).germ X.op.isOpen ha hx h)
  have z : Source X.Ω f := ⟨hf.tab.reg, hc⟩
  refine (hs.limit b (z.smul_left hm.reg)).tab (by trop [hf.nonneg, hm.nonneg]) (fun x hx _ => ?_)
  -- Get ready to integrate by parts.
  obtain ⟨u, hu, e⟩ := primitive hm k
  filter_upwards [safe] with d hd
  have h := hs.reg_blade b hd.pos
  have h' := h.cds_univ (X.op.prod X.op).isOpen [src X.jump]
  have j {y} (hy : y ∈ X.Ω) (hn : ¬ u * f =ᶠ[𝓝 y] 0) (p : X.Site s (x, y) d) :
      p.Rich (dirDerivWithin univ (src X.jump) (blade b s d)) b.j (X.D ^ 2 / X.H) := by
    have ym : y ∈ X.A := by_contra fun h => hn ((hi.smul u).germ X.op.isOpen ha hy h)
    obtain ⟨c, hc, hm⟩ := X.raise ym
    exact p.vertical b _ ⟨c, hc, Or.inl (by simpa [src] using X.zero), hm⟩
  have w := hs.recovered b (z.smul_left hu.reg).tucked (hu.mul hf.tab) dn h' hx hd (by trop)
    (fun _ => j)
  have w' := hs.pay h ((z.deriv X.op X.jump).smul_left hu.reg).tucked
    (hu.mul hf') hx hd (Nat.succ_le_succ b.order) zero_le_one (fun _ _ _ p => p.regular b)
  exact ((w.add w').neg.mono (by trop [hf.nonneg, hm.nonneg])).congr
    ((scan_parts h z hu.reg e).eventuallyEq_of_mem (X.op.isOpen.mem_nhds hx))

end Seed
end Deck
end Kernel
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
