module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Ordinary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Correct.Register
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Twin.TwinMoves
import OAI.NumberTheory.Langlands.Digit.MovesBound
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric

/-!
# Physical endpoint membership

One H1.6 input. If its distance from standard doesn't depend on the
parameter, then geodesics to this endpoint in the physical/register space
are among ordinary samples on all sectors in any sufficiently fine chamber.
No need here to assume the geodesic explicitly given as digit lattices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open ArithmeticGeometry.Langlands
open Persistence Arith Digit BLine

variable {p : Nat.Primes} {a : Params p}

def Params.openDisk (a : Params p) : Set (BLine (C p)) :=
  {z | z 0 < pRad p a.d}

variable [IsAlgClosed (C p)]

structure Summit (a : Params p) where
  rate : PosReal
  d : ALab finiteKit
  pp : PPower p d
  endpoint : C p → DShell p d
  moves : MovesOn (Study.line _) a.openDisk endpoint

attribute [local instance] Summit.pp

namespace Summit

variable (r : Summit a)

def energy (z : C p) :=
  r.rate.val * (physical p r.d).dSq (physical p r.d).std (r.endpoint z)

/-- The energy is constant on the open disk. -/
def Fast : Prop :=
  ∀ z, pt z ∈ a.openDisk → r.energy z = r.energy 0

/-- Core constancy to depth ε. -/
def Still (ε : ℝ) : Prop :=
  ∀ z, ‖z‖ ≤ rad p a.j → ∀ w, ‖w‖ ≤ rad p a.j → dist z w < ε →
    (physical p r.d).dSq (r.endpoint z) (r.endpoint w) = 0

lemma radius [ShellAPI] : ∃ ε > 0, r.Still ε := by
  have sub : {v : BLine (C p) | v 0 ≤ rad p a.j} ⊆ a.openDisk :=
    fun _ h => lt_of_le_of_lt h a.center_inner
  obtain ⟨ε, e, h⟩ := Twin.uniform (r.moves.mono sub).presented (compact_eval_le _ _)
  refine ⟨ε, e, fun z hz w hw d => ?_⟩
  apply physical_dSq_zero_of_eqOn (r.moves.isShell (sub (by simpa [pt_apply] using hz)))
  exact h _ _ (by simpa [pt_apply]) (by simpa [pt_apply]) d

variable {B : Base} [HaveSun] [Full B.R] {T : PlaceTower} (P : Portable B T)

def localState (x : DShell p r.d) : (B.prime p).system (P.row r.rate r.d.lab) :=
  (P.states r.rate p).rep ((P.model r.rate p).read r.d x)

def reading (e : (B.prime p).Eval) (x : DShell p r.d) :=
  (B.prime p).sections.rep (r.localState P x) e

def measurement (v : B.R.Place) (x : DShell p r.d) :=
  (B.prime p).res v (r.localState P x)

variable {P} (h : P.Correct) (e : (B.prime p).Eval)
include h

lemma reading_eq (x) :
    r.reading P e x =
      (P.states r.rate p).image e ((P.modelAt r.rate e).read r.d x) :=
  h.eval_read _ _ _ _

variable [EvalRank] [Digit.API]

lemma good {x} : (B.prime p).sections.Good (r.localState P x) :=
  (h.states r.rate p).sections _ ((h.digits r.rate p).regular ..)

lemma dist_sq {x y : DShell p r.d} (hx : IsShell x) (hy : IsShell y) :
    dist (r.reading P e x) (r.reading P e y) ^ 2 =
      r.rate.val * (physical p r.d).dSq x y := by
  have g := ((h.digits r.rate p).modelAt e).laws r.d
  rw [r.reading_eq h, r.reading_eq h, EN.Print.dist_sq, g.dSq hx hy]
  simp

lemma read_std : r.reading P e (physical p r.d).std = 0 := by
  have g := ((h.digits r.rate p).modelAt e).laws r.d
  rw [r.reading_eq h, g.std, EN.Print.map_zero]

lemma energy_eq {z} (hz : pt z ∈ a.openDisk) :
    r.energy z = dist 0 (r.reading P e (r.endpoint z)) ^ 2 := by
  rw [← r.read_std h e, r.dist_sq h _ (physical p r.d).valid_std (r.moves.isShell hz)]
  rfl

end Summit

section
omit [IsAlgClosed (C p)]

lemma disk_open : IsOpen a.openDisk :=
  isOpen_lt ((continuous_apply _).comp continuous_induced_dom) continuous_const

open Classical in
def openCrop (a : Params p) (z : C p) := if pt z ∈ a.openDisk then z else 0

lemma openCrop_eq {z} (hz : pt z ∈ a.openDisk) : openCrop a z = z := by simp [openCrop, hz]

lemma zero_disk : pt 0 ∈ a.openDisk := by
  change dist _ _ < _
  rw [dist_self]
  exact pRad_pos ..

lemma openCrop_mem (z) : pt (openCrop a z) ∈ a.openDisk := by
  unfold openCrop; split; assumption; exact zero_disk
end

variable {B : Base} [HaveSun] [Full B.R] {T : PlaceTower} {P : Portable B T}

/-- Summit on a specified register via a fixed gate. -/
structure Leg (P : Portable B T) (a : Params p) (A : Row B.R.B) where
  s : Summit a
  gate : Row.Iso (P.row s.rate s.d.lab) A

namespace Leg

open Langlands

variable {A : Row B.R.B} (l : Leg P a A)

/-- Endpoint reading at prime. -/
def tip (e : (B.prime p).Eval) (z : C p) :=
  e.system.act l.gate (l.s.reading P e (l.s.endpoint z))

/-- Geodesic at prime with fraction parameter q. -/
def line (z : C p) (q : ℝ) : (B.prime p).system A :=
  (B.prime p).system.act l.gate
    (interp 0 (l.s.localState P (l.s.endpoint z)) q)

def measure (v : B.R.Place) (z q) :=
  (B.prime p).res v (l.line z q)

variable [EvalRank] [Digit.API] (h : P.Correct) (e : (B.prime p).Eval)
include h

lemma regular (z q) :
    (B.prime p).sections.Good (l.line z q) ∧
    ∀ e, (B.prime p).sections.rep (l.line z q) e = interp 0 (l.tip e z) q := by
  have S := h.states l.s.rate p
  let F := P.states l.s.rate p
  let x := (P.model l.s.rate p).read l.s.d (l.s.endpoint z)
  have hx : F.reg x := (h.digits l.s.rate p).regular ..
  have hg := S.good.reg_zero l.s.d.lab
  have hq := S.good.reg_interp q hg hx
  have g := S.sections _ hq
  have eq : l.line z q = (B.prime p).system.act l.gate (F.rep (interp 0 x q)) := by
    rw [EN.Print.map_interp, EN.Print.map_zero]; rfl
  rw [eq]
  refine ⟨g.act _, fun e => ?_⟩
  unfold tip
  change _ = interp _ (e.system.act _ ((B.prime p).sections.rep (F.rep x) e)) _
  rw [g.rep_act, S.eval e _ hq, S.eval e _ hx, S.good.eval_interp e q hg hx, S.good.eval_zero,
    EN.Print.map_interp, EN.Print.map_zero, (e.system.isometry_act _).interp, LMS.act_zero]

lemma tip_energy {z} (hz : pt z ∈ a.openDisk) :
    dist 0 (l.tip e z) ^ 2 = l.s.energy z := by
  unfold tip
  rw [← e.system.act_zero l.gate, LMS.dist_act, l.s.energy_eq h e hz]

lemma tip_width {ε} (hw : l.s.Still ε) : Width a ε (l.tip e) := by
  intro z hz w hw' d
  have sub {x : C p} (hx : ‖x‖ ≤ rad p a.j) : pt x ∈ a.openDisk := by
    change dist x 0 < _
    simpa using hx.trans_lt a.center_inner
  unfold tip
  congr 1
  rw [← dist_eq_zero, ← sq_eq_zero_iff, l.s.dist_sq h e
    (l.s.moves.isShell (sub hz)) (l.s.moves.isShell (sub hw')),
    hw z hz w hw' d, mul_zero]

end Leg

omit [IsAlgClosed (C ↑p)] [HaveSun] in
lemma location_open (D : Chamber a) (i : D.Site) : pt (D.location i) ∈ a.openDisk := by
  change dist _ 0 < _
  rw [dist_zero_right]
  cases i with
  | none =>
    change ‖a.center‖ < _
    rw [Params.norm_center]
    exact a.center_inner
  | some v => exact D.sample_norm v.property

namespace Leg
variable {A : Row B.R.B} (l : Leg P a A) [EvalRank] [Digit.API]
open Mixed

lemma trail (h : P.Correct) (e : (B.prime p).Eval)
    {D : Chamber a} (hd : (Study.line (C p)).Domain D.box.trunk)
    {M} (tall : a.peak ≤ M) (fast : l.s.Fast) {ε} (hw : l.s.Still ε) :
    ∃ x : C p → ℝ → e.system A, Speed a M 0 x ∧ Width a ε (fun z => x z M) ∧
      (∀ i, (B.prime p).sections.rep (l.line (D.location i) (D.height i / M)) e =
        x (D.location i) (D.height i)) ∧
      ∃ y ∈ P.marking p e (Study.line _) D.box.trunk _,
        ∀ z, pt z ∈ D.box.trunk → e.system.act l.gate (y z) = x z M := by
  have hm := a.peak_pos.trans_le tall
  let f z := l.tip e (openCrop a z)
  have fe {z} (hz : pt z ∈ a.openDisk) : f z = l.tip e z := by unfold f; rw [openCrop_eq hz]
  let x (z : C p) (t : ℝ) := interp 0 (f z) (t/M)
  have hs : Speed a M 0 x := by
    refine ⟨tall, fun _ _ => by simp [x], Real.sqrt (l.s.energy 0) / M, ?_⟩
    intro z _ t ht u hu
    unfold x f
    rw [dist_interp_interp _ _ (div_nonneg ht.1 hm.le) ((div_le_one hm).mpr ht.2)
      (div_nonneg hu.1 hm.le) ((div_le_one hm).mpr hu.2),
      ← fast _ (openCrop_mem z), ← l.tip_energy h e (openCrop_mem z),
      Real.sqrt_sq dist_nonneg, ← sub_div, abs_div, abs_of_pos hm]
    ring
  refine ⟨x,hs,?_,?_,_,(h.register l.s.rate hd (l.s.moves.mono (fun _ => D.eval_lt))).mem e,?_⟩
  · intro z hz w hw' d
    have sub {y : C p} (hy : ‖y‖ ≤ rad p a.j) : pt y ∈ a.openDisk := by
      change dist y 0 < _
      simpa using hy.trans_lt a.center_inner
    dsimp only [x]
    rw [fe (sub hz), fe (sub hw'), l.tip_width h e hw z hz w hw' d]
  · intro i
    unfold x
    rw [(l.regular h ..).2, fe (location_open D i)]
  · intro z hz
    change l.tip e z = interp _ (f z) _
    rw [fe (D.eval_lt hz), div_self hm.ne', interp_one]

lemma ordinary_mem (h : P.Correct) (j : Marking.JointAt P.marking p) (s : Spindle B.R)
    {D : Chamber a} (hd : (Study.line (C p)).Domain D.box.trunk)
    {M} (tall : a.peak ≤ M) (fast : l.s.Fast) {ε} (hw : l.s.Still ε) (hr : ∀ v, D.r v < ε)
    (v : B.R.Place) :
    (fun i => l.measure v (D.location i) (D.height i / M)) ∈ ordinary s P.marking D v A := by
  refine ⟨_, rfl, fun _ => (l.regular h ..).1, fun e _ => ?_⟩
  obtain ⟨x,hs,w,iEq,y,mem,eq⟩ := l.trail h e hd tall fast hw
  rw [funext iEq]
  exact InSamples.path hs ((((j e hd).markOn mem).act l.gate).congr D.box.isOpen_trunk eq) w hr

lemma sample_measure (h : P.Correct) {ε} (hw : l.s.Still ε)
    (D : Chamber a) {v} (hv : v ∈ D.box.bd) (small : D.r v < ε)
    {z} (near : v ≠ D.box.outer.g → dist z (D.sample v) < D.r v)
    (w : B.R.Place) (M : ℝ) :
    l.measure w z (extend D.H v / M) =
      l.measure w (D.sample v) (extend D.H v / M) := by
  apply congrArg ((B.prime p).res w)
  apply ((B.prime p).sections.eq_iff_rep ..).mpr
  apply Filter.Eventually.of_forall
  intro e
  rw [(l.regular h ..).2, (l.regular h ..).2]
  by_cases hi : v = D.box.outer.g
  · rw [hi, D.outer_H, zero_div, interp_zero, interp_zero]
  · rw [l.tip_width h e hw z (D.core hv hi (near hi))
      _ (D.core hv hi (D.small_self hv hi)) ((near hi).trans small)]

end Leg
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
