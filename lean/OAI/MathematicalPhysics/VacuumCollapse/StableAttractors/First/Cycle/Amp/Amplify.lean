module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Early
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Studio
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleSecant
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin.CalcSphereMode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleFrameScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp

set_option autoImplicit false

/-!
# Tangent solutions testing high angular modes

This file sets up the test for the angular response argument (V C7);
see `Drive`. We test both horizons jointly.

* `Launch` (realized via `launch`): test a mode W by direct launch variation,
  with metric fixed. Transverse hit patches give positivity of the horizon
  pairing between W and the induced stress.
* `Supported` (`support`): add a correction for the linearized
  Einstein residual (minus that stress), producing genuine tangents.
  For high m we have good curvature estimates (`Reaction`).
* `Heard` (`heard`): using a flux trace for the gas correction,
  the signal from the test emerges in the Ricci pairing, up to o(1).

The kernel for genuine tangents is in the ambient `Canvas` space used
for retraction; it matters little that we throw away regularity
(`fee q` at the background, `q` on construction, `p` after mixing).
-/

open Drive Cyl Red Solve Filter Topology
open scoped Accelerate FastAdditive FastGear

@[expose] public section

/-- Fixed background and regularity budget. -/
structure Model where
  p : ℕ
  big : 10000 ≤ p
  u : Frame
  seed : Seed (fee (p+100)) u
  base : Drive.Base u.g
  lit : ∀ s, ∀ n ∈ StableAttractors.shell 3, ∃ p ∈ StableAttractors.shell 3, 0 < u.b (event s Drive.round n) p
  barrier : ∀ x, x ≠ 0 → x 0 = lip * len x →
      ∀ p : X 3, p ≠ 0 → lip * (x ⬝ᵥ (wind u.g x p).1) ≤ len x
  b_rot : ∀ A, Similarity 1 A → ∀ x, Early x → ∀ p,
    u.b ((Similarity.P A).mv x) (A.mv p) = u.b x p
  β_rot : ∀ A, Similarity 1 A → ∀ x p,
    u.β (A.mv x) (A.mv p) = u.β x p
  bright_eq : bright u.cell = u.b

abbrev Model.q (a : Model) := a.p + 100

/-- Undo volume, scale and indices in the normalized gravity equation. -/
def lower (g : Met) (f : Met) : Met :=
  fun x => ((len x)^2 * Real.sqrt |(g x).det|)⁻¹ • (f x).pull (g x)

/-- The span of the modes. -/
abbrev Tone (w : Response) := ∀ s, w s ∈ Spin.high 0
abbrev Pure (m : ℕ) (w : Response) := ∀ s, Spin.Mode m (w s)

/-- Unit mode fields at high frequency. -/
structure High (m : ℋ ℕ) (w : ℋ Response) : Prop where
  high (k : ℕ) : Ev (k ≤ m)
  pure : Ev (Pure m w)
  unit : Ev (power w = 1)

abbrev Model.raw (l : GasDir) : Cell := (0, l, 0, 0)

/-- Stress variation with metric fixed. -/
def Model.stress (a : Model) (l : GasDir) := dG a.u.cell (Model.raw l)

/-- Test launch, linear in tone. The bounds are in launch-data Sobolev norms:
O(1) in L² for any tone of power ≤1; O(m²) in H² for unit pure tones. -/
structure Launch (a : Model) (L : Response →ₗ[ℝ] GasDir) : Prop where
  ok : ∀ w, Tone w → Gear.CSS (L w) ∧ Gear.Has 1 a.q (L w)
  excite : ∃ c > (0:ℝ), ∀ w, Tone w → power w = 1 →
    c ≤ pairing w (lower a.u.g (a.stress (L w)))
  bound {w : ℋ Response} : Ev (Tone w ∧ power w ≤ 1) →
    Gear.O 1 0 (L w) 1
  pitched {w : ℋ Response} {m : ℋ ℕ} : High m w →
    Gear.O 1 2 (L w) ((m:ℝ)^2)

/-- Tangent except for an Einstein residual `f`. -/
structure Model.Packet (a : Model) (h : Frame) (f : Met) : Prop where
  adm : Admissible a.q h
  eq : a.u.derr h = (f, 0)

/-- Estimates for an Einstein residual correction h and its forcing f. -/
structure Reaction (a : Model) (m : ℋ ℕ) (h : ℋ Frame) (f : ℋ Met) : Prop where
  packets : Ev (a.Packet h f)
  bulk (j : ℕ) : j ≤ 2 →
    ∃ t : ℋ ℝ, Cv t 0 ∧
      Gear.O 1 j h (t*(m:ℝ)^j) ∧
      Gear.O 1 (j+1) h.g (t*(m:ℝ)^j) ∧
      Gear.O 1 j (dE a.u.g h.g) (t*(m:ℝ)^j)

/-- Tangent solution; metric component entirely from a controlled correction. -/
structure Supported (a : Model) (r : Response →ₗ[ℝ] Canvas a.q) (c : ℝ) : Prop where
  tangent : ∀ w, Tone w → a.u.derr (r w).frame = 0
  excite {m : ℋ ℕ} {w : ℋ Response} : High m w →
    ∃ (h : ℋ Frame) (f : ℋ Met), Reaction a m h f ∧ Ev (h.g = (r w).g) ∧
      Ev (c ≤ pairing w (lower a.u.g f))

/-- Trace estimates on a correction with metric part `g`. -/
structure Heard (a : Model) (m : ℋ ℕ) (w : ℋ Response)
    (g : ℋ Met) (f : ℋ Met) : Prop where
  metric : ∀ ε > (0:ℝ), Ev (smallOn 2 m ε g)
  ric : ∀ ε > (0:ℝ), Ev (smallOn 1 m (ε*m) (dRic a.u.g g))
  paired : Cv (pairing w (dRic a.u.g g) - pairing w (lower a.u.g f)) 0

variable {w : Response} {m : ℕ}

lemma Pure.tone (h : Pure m w) : Tone w := by
  intro s
  exact (le_iSup₂_of_le m (Nat.zero_le _) le_rfl : Spin.modes m ≤ Spin.high 0) (h s)

lemma Tone.reg (h : Tone w) (s) (x) (hx : x ≠ 0) : CAt ⊤ (w s) x :=
  Spin.smooth_high (h s) hx

lemma Tone.cont (h : Tone w) (s) : ContinuousOn (w s) (StableAttractors.shell 3) :=
  fun _ hn => (h.reg s _ (ne_zero_of_mem_shell hn)).continuousAt.continuousWithinAt

lemma Tone.field (h : Tone w) (s) : Spin.IsField (w s) :=
  Spin.high_le_fields 0 (h s)

lemma High.tone {m : ℋ ℕ} {w : ℋ Response} (h : High m w) : Ev (Tone w) :=
  h.pure.mono fun hp => hp.tone

/-! ## Background bounds -/

namespace Model
variable (a : Model)

lemma qbig : 10000 ≤ a.q := a.big.trans (Nat.le_add_right ..)

lemma qfee : a.q ≤ fee a.q := by unfold fee; omega

lemma qcost : (a.q:ℝ)+1 ≤ fee a.q := by unfold fee; push_cast; linarith

lemma temp : Temp a.u.g := a.seed.temporal

lemma reg : Gear.C a.q a.u :=
  a.seed.reg.lower (by exact_mod_cast a.qfee)

lemma has : Gear.Has 1 (fee a.q) a.u :=
  a.seed.reg.has a.seed.css.periodic

lemma room_exists : ∃ K, Room a.q 1 a.u.g K := by
  apply Room.exists (by decide) _ a.temp
  · obtain ⟨K, h⟩ := a.seed.gentle
    exact ⟨K, h.weaken (by unfold rate; gcongr; exact a.qfee) le_rfl⟩
  · exact a.has.fst.fst.lower a.qcost

def roomBound (a : Model) := Classical.choose a.room_exists

lemma room : Room a.q 1 a.u.g a.roomBound := Classical.choose_spec a.room_exists

lemma roomy : Roomy a.q 1 a.u.g := ⟨_, Ev.all a.room⟩

lemma large : 20 ≤ a.q := (by decide : 20 ≤ 10000).trans a.qbig
lemma a_large : (20:ℝ) ≤ a.q := by exact_mod_cast a.large

lemma wild : Wild a.u.g :=
  a.room.toBase.wild (by linarith [a.a_large])

lemma tempAt {x} (hx : x ≠ 0) : TemporalAt a.q a.u.g x where
  smooth := a.reg.fst.fst.2 _ hx
  eventually_temporal := (eventually_ne_nhds hx).mono a.temp

lemma βhas : Gear.Has 1 a.q a.u.β := a.has.fst.snd.fst.lower (by exact_mod_cast a.qfee)

lemma bright_has : Gear.Has 1 (a.q+1) (bright a.u.cell) :=
  a.bright_eq ▸ a.has.snd.lower a.qcost

lemma gas : Gas 4 a.u.b := by
  rw [← a.bright_eq]
  exact br_gas (by decide) (a.bright_has.lower (by linarith [a.a_large]))

lemma launch : initial a.u.b = a.u.β * a.u.β := by
  rw [← a.bright_eq]
  exact (a.room.bright_spec a.large a.βhas).2.1

lemma flowZero : tr a.u.g a.u.b = 0 :=
  congrArg (fun v : Frame.Error => v.2.2.2.1) a.seed.solved

/-! ## Linearized gas equations -/

structure Rays (h : Met) (l : GasDir) (d : Br) : Prop where
  launch : initial d = 2 * a.u.β * l
  wind : tr a.u.g d = -dtr a.u.g h a.u.b

theorem Rays.eq {a : Model} {k : Cell} {d : Br} (r : a.Rays k.g k.β d)
    (gd : Gas 4 d) : dbright a.u.cell k = d := by
  have w := a.room.solve_unique a.large gd
  rw [r.launch, r.wind] at w
  unfold dbright
  rw [a.bright_eq]
  have : (fun x p => 2 * a.u.cell.β x p * k.β x p) = 2 * a.u.β * k.β := by
    ext; simp [Frame.β]
  rw [this]
  exact w

-- Self-similar by uniqueness.

theorem Rays.css {a : Model} {k : Cell} {d : Br} (r : a.Rays k.g k.β d)
    (ch : Gear.CSS k.g) (cl : Gear.CSS k.β)
    (hd : Gear.Has 1 6 d) : Gear.CSS d := by
  intro t ht
  have w : a.Rays k.g k.β (Gear.scale t d) := by
    have α := a.seed.css
    have ag : Gear.scale t a.u.g = a.u.g := α.fst.fst t ht
    have al : Gear.scale t a.u.β = a.u.β := α.fst.snd.fst t ht
    have ab : Gear.scale t a.u.b = a.u.b := α.snd t ht
    constructor
    · rw [initial_scale, r.launch]
      calc _ = 2 * Gear.scale t a.u.β * Gear.scale t k.β := rfl
           _ = _ := by rw [al, cl t ht]
    · have e := tr_scale (g := a.u.g) (b := d) ht
      rw [ag, r.wind] at e
      have e' := dtr_scale (g := a.u.g) (h := k.g) (b := a.u.b) ht
      rw [ag, ch t ht, ab] at e'
      exact e.trans ((congrArg Neg.neg e').symm)
  exact (w.eq (br_gas (by decide) (hd.scale ht))).symm.trans
    (r.eq (br_gas (by decide) hd))

lemma packed_iff {h : Frame} (rep : Gear.Rep h) :
    pack (initial h.b - 2 * a.u.β * h.β) = 0 ↔
      initial h.b = 2 * a.u.β * h.β := by
  rw [pack_launch_sub, sub_eq_zero]
  have rb : RepGas 4 h.b := rep.snd.1
  have rl : RepGas 2 h.β := rep.fst.snd.fst.1
  have ul : RepGas 2 a.u.β := a.reg.fst.snd.fst.1
  exact ⟨rb.initial.ext ((ul.smul 2).mul rl), congrArg pack⟩

namespace Packet
variable {a} {h : Frame} {f : Met} (p : a.Packet h f)
include p

lemma gas : Gas 4 h.b :=
  br_gas (by decide) (p.adm.1.snd.lower (by linarith only [a.a_large]))

lemma rays : Rays a h.g h.β h.b where
  launch := (a.packed_iff p.adm.1.rep).mp (congrArg (fun v => v.2.2.2.2) p.eq)
  wind := eq_neg_of_add_eq_zero_right (congrArg (fun v => v.2.2.2.1) p.eq)

lemma rhs :
    f = dE a.u.g h.g - (dmom a.u.g h.g a.u.b + mom a.u.g h.b) - h.S :=
  congrArg Prod.fst p.eq.symm

end Packet

/-! ## The direct response -/

def response (l : GasDir) := dbright a.u.cell (raw l)

structure Direct (l : GasDir) : Prop where
  has : Gear.Has 1 a.q (a.response l)
  gas : Gas 4 (a.response l)
  launch : initial (a.response l) = 2 * a.u.β * l
  wind : tr a.u.g (a.response l) = 0
  css : Gear.CSS (a.response l)
  stress : a.stress l = mom a.u.g (a.response l)
  hstress : Gear.Has 1 a.q (a.stress l)
  conserves : Red.D a.u.g (a.stress l) = 0

lemma flatTr : dtr a.u.g 0 a.u.b = 0 := by
  ext; simp [dtr]

lemma flatMom : dmom a.u.g 0 a.u.b = 0 := by
  funext x; simp [dmom]

lemma direct {l : GasDir} (hl : Gear.Has 1 a.q l) (cl : Gear.CSS l) :
    a.Direct l := by
  obtain ⟨h, i, t, g, e⟩ := a.room.dbright_spec (c := a.u.cell) (h := raw l)
    a.large a.βhas a.bright_has Gear.has_zero hl
  have hd := h.lower (show 6 ≤ (a.q:ℝ) by linarith [a.a_large])
  rw [a.bright_eq] at t
  have r : a.Rays (raw l).g (raw l).β (a.response l) := ⟨i, t⟩
  refine ⟨h, br_gas (by decide) hd, i, t.trans ?_, r.css Gear.css_zero cl hd, ?_,
    g.lower (by linarith only), ?_⟩
  · exact neg_eq_zero.mpr a.flatTr
  · change dmom a.u.g 0 (bright a.u.cell) + _ = _
    rw [a.bright_eq, a.flatMom, zero_add]
    rfl
  · refine (e (fun _ _ _ => rfl)).trans ?_
    change -dD a.u.g 0 _ = 0
    ext
    simp [dD]

/-! ## Tangent submodule -/

variable {a : Model}

lemma derr_lin (j k : Canvas a.p) (s t : ℝ) :
    a.u.derr (s • j.frame + t • k.frame) = s • a.u.derr j.frame + t • a.u.derr k.frame := by
  have rich : 16 < a.p := by have := a.big; omega
  have r (v : Canvas a.p) : Gear.C 2 v.frame :=
    (Canvas.freezes rich (cv_const (a := v))).reg₀.lower (by decide)
  have l : 2 ≤ a.q := (by decide : 2 ≤ 20).trans a.large
  exact Frame.derr_lin a.temp (a.reg.lower (by exact_mod_cast l))
    (r j) (r k) (j.nice rich).symm (k.nice rich).symm s t

def lin (a : Model) : Canvas a.p →ₗ[ℝ] Frame.Error where
  toFun k := a.u.derr k.frame
  map_add' j k := by simpa only [one_smul] using! derr_lin j k 1 1
  map_smul' b k := by simpa only [zero_smul, add_zero] using! derr_lin k k b 0

lemma derr_zero (a : Model) : a.u.derr 0 = 0 := a.lin.map_zero

def kernel (a : Model) : Submodule ℝ (Canvas a.p) := a.lin.ker

lemma cancel {h k : Frame} {f : Met} (p : a.Packet h (-f)) (q : a.Packet k f) :
    a.Packet (h+k) 0 := by
  let project := Canvas.lower (show a.p ≤ a.q from Nat.le_add_right ..)
  refine ⟨(admissible _).add_mem p.adm q.adm, ?_⟩
  refine (a.lin.map_add (project ⟨h, p.adm⟩) (project ⟨k, q.adm⟩)).trans ?_
  change a.u.derr h + a.u.derr k = _
  simp [p.eq, q.eq]

end Model

/-! ### Spherical instance -/

def standard [Cut] {n : ℕ} {cfg : Radial.Config} (he : Equipped n cfg)
    (base : ∀ t, Drive.Base (cfg.seed t).g) (t : ℝ) : Model where
  p := high n
  big := by unfold high fee; omega
  u := (cfg.seed t).frame
  seed := he.seed t _ (by unfold fee; omega) le_rfl
  base := base t
  lit s y hy := seed_bright (he.ok t) _ (event_ne_zero s Drive.round y)
    (event_tail s (ne_zero_of_mem_shell hy))
  barrier := (cfg.seed t).barrier
  b_rot A h x hx p := by
    rw [(he.ok t).match_bright _ hx.le, (he.ok t).match_bright _ (hx.rotate h).le,
      Similarity.P_mv]
    exact (cfg.seed t).bright_rot A (by simpa using h.len_mv) x p
  β_rot A h := (cfg.seed t).beta_rot A (by simpa using h.len_mv)
  bright_eq := rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp
