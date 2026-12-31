module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Scheduling
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.PropagatingEstimates

/-!
# Geodesic transport solver and completion of the geodesic estimates (Paper II A4)

Split any source into early and late parts. Integrate each from
a quiet time where its own source vanishes on a neighborhood.
The resulting solution then also vanishes through there,
good for startup of all differentiated estimates.
We give the definition, regularity, equation, zeroth-order
bound by propagation, linearity, and mass conservation.
Then the jet estimate at the end of the file. This completes `Ray`.
Finally, assemble it and the `Stability` property for downstream use.
-/

open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.ChargingGeometry

open Analysis.AsymptoticField MovingLoop Set Filter
open scoped Topology

variable [Scale]

/-! ## The cutoffs -/

inductive Side
  | early
  | late

namespace Side

def seed : Side → 𝓡
  | .early => 3 / 4
  | .late => 2 / 3

def windowSpan : Side → 𝓡
  | .early => -(1 / 12)
  | .late => 1 / 12

def cut (s : Side) := cramp s.seed s.windowSpan

lemma sum (t) : early.cut t + late.cut t = 1 := by
  unfold cut cramp
  rw [← eq_sub_iff_add_eq, ← cstep_one_sub]
  exact congrArg cstep (by dsimp [seed, windowSpan]; ring)

variable (s : Side)

lemma mem : s.seed ∈ seeds := by
  cases s
  · exact right_mem_Icc.mpr (anchor_seed.1.trans anchor_seed.2)
  exact left_mem_Icc.mpr (anchor_seed.1.trans anchor_seed.2)

lemma reg : Regular s.cut := cramp.reg _ _

lemma jet (t) : JetBound {v | ‖v‖ ≤ 1} s.cut t 1 :=
  cramp.jetNorm (by cases s <;> dsimp [windowSpan] <;> trop)

lemma off : ∀ᶠ t in 𝓝 s.seed, ∀ r ∈ uIcc s.seed t, s.cut r = 0 := by
  have e : ∀ᶠ t in 𝓝 s.seed, s.cut t = 0 :=
    ((continuous_id.sub continuous_const).div_const s.windowSpan).continuousAt
      (flat_cstep_left (by simp))
  exact ordConnectedComponent_mem_nhds.mpr e

end Side

/-! ## Half-integrals -/

variable [MovingLoop] [Pilot]

namespace Pilot

/-- For integration along the geodesic, dividing out the factor J. -/
def tap (s : Side) (f : Sheet) (z : State) (t) :=
  (J z.2 (dot z t))⁻¹ • s.cut t • f (dot z t)

def half (s : Side) (V) (f : Sheet) (x) :=
  J V x • intervalIntegral s.seed x.1 (tap s f (root V x))

lemma half_off (s : Side) :
    ∀ᶠ t in 𝓝 s.seed, ∀ V f y, half s V f (t, y) = 0 := by
  filter_upwards [s.off] with t ht V f y
  rw [half, intervalIntegral_eq_zero_of_uIcc, smul_zero]
  intro r hr
  rw [tap, ht r hr, zero_smul, smul_zero]

/-- Both halves: a right inverse to `L`. -/
def solve (V) (f) := half .early V f + half .late V f

end Pilot

/-! ## Regularity (including in parameters) -/

variable [Selected] [Timed]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

namespace Patch

variable (p : Patch Z) {f : Script Z ℂ}

abbrev half (s : Side) := fibers (Pilot.half s) p.v

/-- Integrand jointly regular in integration variable, destination in strip,
and passive parameters. -/
private lemma kernel_reg (s : Side) (r : RegularOn f p.Ω) :
    RegularOn (fun y => Pilot.tap s (fun q => f (q, y.2.2))
      (Pilot.root (p.v y.2.2) y.2.1) y.1) (p.I ×ˢ p.Ω) := by
  let src (x : Stage Z) := Pilot.root (p.v x.2) x.1
  have rs : RegularOn src p.Ω := p.pull_reg Pilot.reg_root
  let e (y : 𝓡 × Stage Z) := (Pilot.dot (src y.2) y.1, y.2.2)
  have re : RegularOn e (p.I ×ˢ p.Ω) :=
    (Pilot.reg_dot.comp (RegularOn.id.fst.prod rs.liftRight)
      (fun _ h => ⟨Ioo_subset_Icc_self (p.band.subset h.1), trivial⟩)).prod RegularOn.id.snd.snd
  have m : MapsTo e (p.I ×ˢ p.Ω) p.Ω := fun _ h => ⟨⟨h.1, trivial⟩, h.2.2⟩
  exact ((p.regJ.inv (fun _ h => (Pilot.J_pos (p.usable h)).ne')).comp re m).smul
    ((s.reg.after RegularOn.id.fst).smul (r.comp re m))

variable [ModelVectorSpace Z Z₀] [FiniteDimensional 𝓡 Z]

lemma half_reg (s : Side) (r : RegularOn f p.Ω) : RegularOn (p.half s f) p.Ω := by
  have integral := (p.kernel_reg s r).intervalIntegral_first p.band.isOpen p.open_Ω p.band.connected
    (p.band.core s.mem)
  have diagonal := integral.comp (RegularOn.id.fst.fst.prod .id) (fun _ (h : _ ∈ p.Ω) => ⟨h.1.1, h⟩)
  exact p.regJ.smul diagonal

end Patch

variable {I : Set 𝓡} {V : 𝓡} {x : State} {f f' : Sheet}

namespace Pilot

variable (i : TimeBand I) (v : SafeOn I V)

/-- Specialize to the constant family to work at fixed speed. -/
private abbrev fixed : Patch 𝓡 :=
  ⟨I, i, univ, isOpen_univ, fun _ => V, fun _ _ => v, .const V⟩

include i v

lemma half_reg (s : Side) (r : RegularOn f (strip I)) :
    RegularOn (half s V f) (strip I) :=
  ((fixed i v).half_reg s r.liftLeft).holdRight (mem_univ (0 : 𝓡))

lemma tap_ni (s : Side) (r : RegularOn f (strip I)) (hx : x ∈ strip I) :
    NearlyInternalOn (tap s f (root V x)) I :=
  ((fixed i v).kernel_reg s r.liftLeft).ni.holdRight (y := (x, 0)) ⟨hx, trivial⟩

/-! ## The transport equation -/

lemma half_eq (s : Side) (r : RegularOn f (strip I)) (hx : x ∈ strip I) :
    D V (half s V f) x + Q V x • half s V f x = s.cut x.1 • f x := by
  -- Evaluate on the geodesic, where we just differentiate the primitive.
  obtain ⟨z, t, h, rfl, rfl⟩ := locate (i.usable v hx.1)
  have dj := along h (atJ (p := dot z t) h)
  have a := (half_reg i v s r).regAt (i.open_strip.mem_nhds hx)
  have ni := tap_ni i v s r hx
  rw [root_dot h] at ni
  have dc := (hasDerivWithinAt_intervalIntegral i.connected ni
    (i.core s.mem) hx.1).hasDerivAt (i.isOpen.mem_nhds hx.1)
  have e : (fun r => half s z.2 f (dot z r)) =ᶠ[𝓝 t]
      (fun r => J z.2 (dot z r) • intervalIntegral s.seed r (tap s f z)) := by
    filter_upwards [h.around] with r hr
    rw [half, root_dot hr]
  have d := (along h a).unique ((dj.smul dc).congr_of_eventuallyEq e)
  have k := e.self_of_nhds
  dsimp only at k
  rw [d, DJ h, k, show (dot z t).1 = t from rfl, tap,
    smul_inv_smul₀ (J_pos h).ne', mul_smul, neg_smul,
    add_assoc, neg_add_cancel, add_zero]

end Pilot

namespace Patch

variable (p : Patch Z) {u : Script Z ℂ} [ModelVectorSpace Z Z₀] [FiniteDimensional 𝓡 Z]

lemma half_eq (s : Side) (r : RegularOn u p.Ω) {y} (hy : y ∈ p.Ω) :
    p.drive p.Q (p.half s u) y = s.cut y.1.1 • u y := by
  rw [drive, p.D_slice ((p.half_reg s r).regAt (p.base hy))]
  have e := Pilot.half_eq p.band (p.safe _ hy.2) s (r.holdRight hy.2) hy.1
  exact e

end Patch

/-! ## Zeroth order estimate -/

namespace Study

variable {p : Patch Z} (s : Study p)
variable [ModelVectorSpace Z Z₀] [FiniteDimensional 𝓡 Z]
variable {f : Script Z ℂ} {A : ℝ}

lemma half_bound (i : Side) (r : RegularOn f p.Ω)
    (k : ∀ x ∈ strip p.I, ‖f (x, s.z)‖ ≤ A) (hx : x ∈ strip p.I) :
    ‖p.half i f (x, s.z)‖ ≤ A := by
  have a := (norm_nonneg _).trans (k x hx)
  refine s.propagate i.mem (p.half_reg i r) p.regQ (s.constant a) s.decayQ ?_ ?_ hx
  · rintro ⟨_, y⟩ _ rfl
    have e : p.half i f ((i.seed, y), s.z) = 0 :=
      (Pilot.half_off i).self_of_nhds _ _ y
    rw [e, norm_zero]
    exact a
  · intro y hy
    rw [p.half_eq i r (s.stage hy)]
    have b : ‖i.cut y.1‖ ≤ 1 := (i.jet y.1).norm
    dsimp only
    trop [b, k y hy, s.one_d hy]

end Study

namespace Pilot

variable (i : TimeBand I) (v : SafeOn I V)

include i v

private lemma half_bound (s : Side) {A : ℝ} (r : RegularOn f (strip I))
    (k : ∀ y ∈ strip I, ‖f y‖ ≤ A) (hx : x ∈ strip I) :
    ‖half s V f x‖ ≤ A := by
  let d : Study (fixed i v) :=
    ⟨0, trivial, true, univ, trivial, (JetBound.const V).mono (le_max_right ..)⟩
  have h := d.half_bound s r.liftLeft k hx
  exact h

/-! ## `Green` properties -/

lemma half_period (s : Side) (p : Period I f) : Period I (half s V f) := by
  intro x hx
  have h := i.usable v hx.1
  rw [half, half, J_period h, root_period h, Prod.fst_add, add_zero]
  congr 1
  apply intervalIntegral_congr
  intro t ht
  have k := i.connected.uIcc_subset (i.core s.mem) hx.1 ht
  have d := i.usable v k
  rw [tap, tap, dot_period d.time, Prod.snd_add, add_zero, J_period d,
    p _ ⟨k, trivial⟩]

lemma half_L (s : Side) (r : RegularOn f (strip I)) (hx : x ∈ strip I) :
    L (P V) (half s V f) x = s.cut x.1 • f x :=
  (conservation (i.usable v hx.1)
    ((half_reg i v s r).regAt (i.open_strip.mem_nhds hx))).trans (half_eq i v s r hx)

lemma half_mass (s : Side) (r : RegularOn f (strip I)) (p : Period I f)
    (z : ∀ t ∈ I, mass f t = 0) {t} (ht : t ∈ I) :
    mass (half s V f) t = 0 := by
  have rp : RegularOn (P V) (strip I) :=
    regP.comp (RegularOn.id.prod (.const V)) (fun _ h => i.usable v h.1)
  have k := half_reg i v s r
  refine (mass_const i k (rp.smul k) ?_ (i.core s.mem) ht ?_).trans
    (mass_eq_zero ((half_off s).self_of_nhds _ _))
  · intro x hx
    dsimp only
    rw [P_period (i.usable v hx.1), half_period i v s p x hx]
  · -- The splitting respects zero horizontal mass.
    intro b hb
    have h := i.connected.uIcc_subset (i.core s.mem) ht hb
    change mass (L (P V) (half s V f)) b = 0
    rw [mass_smul r h (s.cut b) (fun x => half_L i v s r ⟨h, trivial⟩), z b h, smul_zero]

/-- Jointly handle linearity, conjugation and congruence. -/
lemma combine (c : 𝓒 × 𝓒 →L[𝓡] 𝓒) (k : Sheet)
    (r : RegularOn f (strip I)) (r' : RegularOn f' (strip I))
    (e : ∀ y ∈ strip I, k y = c (f y, f' y)) (hx : x ∈ strip I) :
    solve V k x = c (solve V f x, solve V f' x) := by
  have single (s) : half s V k x = c (half s V f x, half s V f' x) := by
    have sub := i.connected.uIcc_subset (i.core s.mem) hx.1
    have n := (tap_ni i v s r hx).mono sub
    have n' := (tap_ni i v s r' hx).mono sub
    unfold half
    rw [← Prod.smul_mk, map_smul, ← intervalIntegral_prod n n', ← intervalIntegral_clm (n.prod n')]
    refine congrArg (_ • ·) (intervalIntegral_congr fun t ht => ?_)
    rw [tap, tap, tap, e _ ⟨sub ht, trivial⟩, ← map_smul, ← map_smul]
    rfl
  exact (congrArg₂ (· + ·) (single _) (single _)).trans (map_add c _ _).symm

lemma solve_L (r : RegularOn f (strip I)) : EqOn (L (P V) (solve V f)) f (strip I) := by
  intro x hx
  have add {a b} (ra : RegularAt a x) (rb : RegularAt b x) :
      L (P V) (a + b) x = L (P V) a x + L (P V) b x := by
    have rp := atP (i.usable v hx.1)
    unfold L
    simp only [Pi.add_apply, smul_add]
    rw [(rp.smul ra).cdr.dirDerivWithin_add (rp.smul rb).cdr,
      show dirDerivWithin _ _ (a + b) x = _ from ra.cdr.dirDerivWithin_add rb.cdr _, smul_add]
    abel
  have a (s) := (half_reg i v s r).regAt (i.open_strip.mem_nhds hx)
  rw [solve, add (a _) (a _), half_L i v _ r hx, half_L i v _ r hx,
    ← add_smul, Side.sum, one_smul]

lemma green : Green I (P V) (solve V) where
  reg r := (half_reg i v _ r).add (half_reg i v _ r)
  eqn := solve_L i v
  mass_zero r p z t ht := by
    rw [solve, mass_add (half_reg i v _ r) (half_reg i v _ r) ht,
      half_mass i v _ r p z ht, half_mass i v _ r p z ht, add_zero]
  period _ p x hx := congrArg₂ (· + ·)
    (half_period i v _ p x hx) (half_period i v _ p x hx)
  bound r k _ hx :=
    (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (half_bound i v _ r k hx) (half_bound i v _ r k hx))
  congr {f k} r e _ hx :=
    Eq.symm (combine i v (.fst ..) k r r (fun _ ht => (e ht).symm) hx)
  add {f k} r r' _ hx :=
    combine i v (ContinuousLinearMap.fst 𝓡 𝓒 𝓒 + ContinuousLinearMap.snd 𝓡 𝓒 𝓒)
      (f + k) r r' (fun _ _ => rfl) hx
  smul c {f} r _ hx :=
    combine i v (c • ContinuousLinearMap.fst 𝓡 𝓒 𝓒)
      (c • f) r r (fun _ _ => rfl) hx
  conj {f} r _ hx :=
    combine i v ((starL' 𝓡).toContinuousLinearMap.comp (.fst ..))
      (star f) r r (fun _ _ => rfl) hx

end Pilot
end HarmonicTransfer.ChargingGeometry
end

/-!
## Jet estimate with flux

The significant case is large speed, when we can accept a large flux H
by the identity (cf. Paper II A4.2)
`S H = (D+Q)(H/P) - (T+m)(H/P)`.
In fact we use a variant working at any speed without localization:
with `slip H = H/(i+P)`,
`S H = (D+Q)(slip H) - (T+m)(slip H) + S(i ⋅ slip H)`.

Thus for flux at the size `max(1, ‖P‖)`, one explicitly takes off a
piece of unit size, leaving acceptable sources (including a time
derivative which can cost the rate). Apply on each half-solve.
-/

noncomputable section
namespace HarmonicTransfer.ChargingGeometry

open Analysis.AsymptoticField MovingLoop Set Filter
open scoped Topology

variable [Scale]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

namespace Side

variable (i : Side) {u : Script Z ℂ} {x : Stage Z}

abbrev gate (x : Stage Z) := i.cut x.1.1
def part (u : Script Z ℂ) (x) := i.gate x • u x

lemma regular_gate : Regular (i.gate (Z := Z)) :=
  i.reg.after RegularOn.id.fst.fst

lemma reg_part {Ω} (r : RegularOn u Ω) : RegularOn (i.part u) Ω :=
  (i.regular_gate.mono (subset_univ _)).smul r

variable [MovingLoop]

lemma partS (r : RegularAt u x) : S (i.part u) x = i.gate x • S u x := by
  refine ((i.regular_gate.regAt univ_mem).cdr.dirDerivWithin_smul r.cdr _).trans ?_
  change S i.gate x • u x + _ = _
  have e : dirDerivWithin univ ex (fun y => cdVia i.cut y.1.1) x = 0 := by
    chain_cd []
    · exact i.reg.regAt univ_mem
    · exact dirDerivWithin_zero_dir ..
  change dirDerivWithin univ ex i.gate x = 0 at e
  rw [S_apply, e, smul_zero, zero_smul, zero_add]
  rfl

lemma jet_part {q : Post Z} {A} (j : q.Jet u A) :
    q.Jet (i.part u) A := by
  have k : q.Jet i.gate 1 :=
    (i.jet _).comp (q.strip.fst_set (fun _ h => h.1))
  exact k.smul_one_left j

end Side

variable [MovingLoop] [Selected] [Pilot] [Timed]

namespace Patch

variable (p : Patch Z)
variable {u F H : Script Z ℂ} {x : Stage Z}

def denom (x : Stage Z) : 𝓒 := cI + p.P x
def slip (H : Script Z ℂ) (x) := H x / p.denom x

omit [Timed] in
lemma norm_denom (y) : ‖p.denom y‖ = max 1 ‖p.P y‖ := by
  rw [norm_eq_max]
  simp [denom, max_comm]

omit [Timed] in
lemma nz (x) : p.denom x ≠ 0 :=
  norm_ne_zero_iff.mp ((p.norm_denom _).trans_ne (ne_of_gt (lt_max_of_lt_left zero_lt_one)))

lemma slip_reg (r : RegularOn H p.Ω) : RegularOn (p.slip H) p.Ω :=
  r.div ((RegularOn.const _).add p.regP.ofReal) (fun _ _ => p.nz _)

omit [Timed] in
lemma split (H) :
    (fun x => p.P x • p.slip H x) = H - fun x => cI * p.slip H x := by
  funext x
  rw [Pi.sub_apply, eq_sub_iff_add_eq', Algebra.smul_def, ← add_mul]
  exact mul_div_cancel₀ _ (p.nz x)

lemma drive_eq (r : RegularAt u x) (hx : x ∈ p.Ω) :
    p.drive p.Q u x = T u x + strainM x • u x + S (fun y => p.P y • u y) x := by
  have e : S (fun y => p.P y • u y) x = S p.P x • u x + p.P x • S u x :=
    (p.regP.regAt (p.base hx)).cdr.dirDerivWithin_smul r.cdr _
  rw [e, drive, D, p.Q_eq hx, add_smul]
  abel

omit [Timed] in
lemma drive_sub {f k : Script Z ℂ} (r : RegularAt f x) (r' : RegularAt k x) :
    p.drive p.Q (f - k) x = p.drive p.Q f x - p.drive p.Q k x := by
  let dir := et + p.P x • Tool.space.dir x
  have d (u : Script Z ℂ) : p.D u x = dirDerivWithin univ dir u x := by
    unfold dir
    rw [dirDerivWithin_add_dir, dirDerivWithin_smul_dir]
    rfl
  simp only [drive, d, Pi.sub_apply, smul_sub]
  rw [show dirDerivWithin univ dir (f - k) x = _ from r.cdr.dirDerivWithin_sub r'.cdr _]
  abel

lemma remainder (ru : RegularOn u p.Ω) (rh : RegularOn H p.Ω)
    (eq : EqOn (p.drive p.Q u) (F + S H) p.Ω) :
    EqOn (p.drive p.Q (u - p.slip H))
      (fun x => F x + S (fun y => cI * p.slip H y) x -
        strainM x • p.slip H x - T (p.slip H) x) p.Ω := by
  intro x hx
  have b := p.base hx
  have r := (p.slip_reg rh).regAt b
  have e : S (H - (fun x => cI * p.slip H x)) x = S H x - S (fun x => cI * p.slip H x) x :=
    (rh.regAt b).cdr.dirDerivWithin_sub ((RegularAt.const cI).mul r).cdr _
  dsimp only
  rw [p.drive_sub (ru.regAt b) r, eq hx, p.drive_eq r hx, p.split, e, Pi.add_apply]
  abel

end Patch

namespace Study

variable [ModelVectorSpace Z Z₀] {p : Patch Z} (s : Study p)
variable {u F H : Script Z ℂ} {x : State}

/-- All-order bounds on one fiber. -/
def Jets (u : Script Z ℂ) (w : State → ℝ) :=
  ∀ ⦃x⦄ (hx : x ∈ strip p.I), (s.post hx).Jet u (w x)

variable {w : State → ℝ}

lemma slip (h : s.Jets H (fun x => w x * s.speed x)) :
    s.Jets (p.slip H) w := by
  intro x hx
  have k : 1 ≤ s.speed x := le_max_left ..
  have d : (s.post hx).Jet p.denom (s.speed x) :=
    ((JetBound.const cI).add (s.speedP hx).ofReal).mono (max_le (by simp) le_rfl)
  exact ((h hx).div d (p.nz _) (p.norm_denom _).ge).mono
    (mul_div_cancel_right₀ _ (zero_lt_one.trans_le k).ne').le

/-- Gain against a large flux; startup bounds must include time derivatives. -/
lemma flux {a} (seed : a ∈ seeds) (ru : RegularOn u p.Ω) (rh : RegularOn H p.Ω)
    (eq : EqOn (p.drive p.Q u) (F + S H) p.Ω)
    (hw : s.Weight w)
    (jf : s.Jets F w) (jh : s.Jets H (fun x => w x * s.speed x))
    (start : ∀ x (hx : x ∈ strip p.I), x.1 = a → (s.post hx).Jet u (w x)) :
    s.Jets u w := by
  have k := s.slip jh
  have jr : s.Jets (u - p.slip H) w := by
    intro y hy
    refine s.transport seed (ru.sub (p.slip_reg rh)) hw ?_ ?_ hy
    · intro x hx e
      exact (start x hx e).sub_same (k hx)
    · intro x hx
      have k := k hx
      have b : (s.post hx).Jet (fun x => cI * p.slip H x) (w x) :=
        ((JetBound.const cI).mul k).mono (by simp)
      have a := ((jf hx).add_same (Post.jetS b)).sub_same
        ((s.post hx).jet_strain.smul_one_left k)
      have h := a.mono (le_mul_of_one_le_right (hw.nn hx) (s.one_d hx))
      exact (h.sub_same (Post.jetT k)).congr (s.germ hx (p.remainder ru rh eq))
  rw [← sub_add_cancel u (p.slip H)]
  intro x hx
  exact (jr hx).add_same (k hx)

variable [FiniteDimensional 𝓡 Z] {f : Script Z ℂ}

/-- Final estimate for the solver. -/
theorem solver {A : ℝ} {W : State → ℝ}
    (rf : RegularOn F p.Ω) (rh : RegularOn H p.Ω)
    (eq : ∀ y ∈ p.Ω, f y = F y + (density y)⁻¹ • dirDerivWithin univ ex H y)
    (mode : W = 1 ∨ W = s.j)
    (jf : s.Jets F (fun x => A * W x))
    (jh : s.Jets H (fun x => A * W x * s.speed x)) :
    s.Jets (fibers Pilot.solve p.v f) (fun x => A * W x) := by
  have e : EqOn f (F + S H) p.Ω := by
    intro y hy
    rw [Pi.add_apply, S_apply, eq y hy]
  have r : RegularOn f p.Ω := (rf.add (p.tool rh .space)).congr e
  have k : A * W (anchor, 0) ≥ 0 :=
    (jf (x := (anchor, 0)) ⟨p.band.anchor, trivial⟩).nonneg
  have hw : s.Weight (fun x => A * W x) := by
    rcases mode with rfl | rfl
    · simpa using s.constant (A := A) (by simpa using k)
    · rw [s.j_still (x := (anchor, 0)) anchor_still, mul_one] at k
      exact s.weighted k
  have half (i : Side) : s.Jets (p.half i f) (fun x => A * W x) := by
    refine s.flux i.mem (p.half_reg i r) (i.reg_part rh) (F := i.part F) ?_ hw ?_ ?_ ?_
    · intro x hx
      rw [p.half_eq i r hx, e hx, Pi.add_apply, Pi.add_apply,
        i.partS (rh.regAt (p.base hx)), smul_add]
      rfl
    · intro x hx; exact i.jet_part (jf hx)
    · intro x hx; exact i.jet_part (jh hx)
    · intro x hx e
      have near : p.half i f =ᶠ[𝓝 (x, s.z)] fun _ => 0 := by
        have t : Tendsto (fun y : Stage Z => y.1.1) (𝓝 (x, s.z)) (𝓝 i.seed) := by
          rw [← e]
          exact continuous_fst.fst.continuousAt
        filter_upwards [t.eventually (Pilot.half_off i)] with y hy
        exact hy _ _ y.1.2
      exact (JetBound.zero (hw.nn hx)).congr near
  intro x hx
  exact (half .early hx).add_same (half .late hx)

end Study

namespace Pilot

theorem solver : Solver P J solve where
  green := green
  reg := by
    intro I i X X₀ _ _ _ _ _ U op v f safe rv rf
    let p : Patch X := ⟨I, i, U, op, v, safe, rv⟩
    exact (p.half_reg .early rf).add (p.half_reg .late rf)
  jet := by
    intro I i X X₀ _ _ _ _ _ U op v F H f safe rv rf rh eq
      z hz C hz' jv A W slow mode jf jh x hx
    let p : Patch X := ⟨I, i, U, op, v, safe, rv⟩
    let s : Study p := ⟨z, hz, slow, C, hz', jv⟩
    exact s.solver rf rh eq mode (by intro y hy; exact jf y hy)
      (by intro y hy; exact jh y hy) hx

end Pilot
end HarmonicTransfer.ChargingGeometry
end

/-! ## Wiring of geodesics for charging -/

public section
namespace HarmonicTransfer.ChargingGeometry
open Analysis.AsymptoticField

open Pilot in
private noncomputable abbrev lit [Scale] [Selected] [MovingLoop] [Timed] [Pilot] : Ray where
  P := Pilot.P
  J := Pilot.J
  solve := solve
  solver := solver
  P_still V := P_still V
  J_still V := J_still V
  P_reg := regP.mono rays_sub
  J_reg := regJ.mono rays_sub
  P_eq v t := P_eq ⟨t, v⟩
  J_eq v t := J_eq ⟨t, v⟩
  order v w h t := (profile v t).order (profile w t) h
  beam v t := {
    P_period := P_period (v.usable t)
    J_period := J_period (v.usable t)
    speed := P_V (v.usable t)
    P_jet := P_jet v t
    J_jet := J_jet v t
    P_pos := (profile v t).pos
    J_pos := J_pos (v.usable t)
    norm_P := P_norm (v.usable t)
    size_P := (profile v t).size
    J_le := J_le (v.usable t)
    dilute := dilute v t
    lower := (profile v t).lower
  }
  compare v _ i _ _ _ r ht d endpt _ hp := comparison i (.inl v) r ht d endpt hp

theorem rayStep :
    WStep (Timed MovingLoop.Room) (Ray : Stability) := by
  refine Filter.Eventually.of_forall ?_
  intros
  have := stability
  obtain ⟨p⟩ := hasPilot MovingLoop.Room.g_upper
  exact ⟨lit, this⟩

end HarmonicTransfer.ChargingGeometry

end

end OAI.MathematicalPhysics.NavierStokes
