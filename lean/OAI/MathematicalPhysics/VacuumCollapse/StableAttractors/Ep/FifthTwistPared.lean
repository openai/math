module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistGatePhase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.Free
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamRowLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamRowAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

/-!
# Twist through the pared operations

Transfer motion and locality through multilinear capture by a fixed (not plotting-parameter
dependent) small constant rescaling. This avoids tracking phases inside plots of shrink.

* `Stage.strike_shift`, `Stage.strike_twists`: motion through the pared gate operation
  in one row, loaded at its signed fundamentals. Includes localized version for detectors.
* `GateLeg.pass_local`, `GateLeg.pass_twists`: locality and motion through the pared
  transfer on legs, including change of labels.
* `Relay.send_twists`: motion through the pared gate relay (pumps priced).
* Real scalings and sign changes for bare/price wrappers.
* `Stage.strike_contact`: pure locality for one row by the shade invariant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Twist
open scoped Price Sat.Tactic VDom

open scoped Accelerate
open Fifth Scale Cell

/-! ## Arbitrary power cost profiles, recovery of uniform power costs -/

/-- A rough ceiling for caps in width coordinates. -/
abbrev high [Epoch] : ℝ := 0.051 - a

def Soft (x : ℝ) (v : ℋ Profile) : Prop := ∃ b : ℝ, K.Rapid x b v

namespace Soft

variable {x y : ℝ} {v w : ℋ Profile}

theorem mono (hv : Soft x v) (h : x ≤ y) : Soft y v :=
  hv.elim fun _ hr ↦ ⟨_, hr.mono h le_rfl⟩

theorem congr (hv : Soft x v) (h : Ev (v = w)) : Soft x w :=
  hv.elim fun _ hr ↦ ⟨_, hr.congr h⟩

theorem smul (hv : Soft x v) {s : ℋ ℝ} (hs : K.Modt s) : Soft x (s • v) :=
  hv.elim fun _ hr ↦ hs.elim fun _ h ↦ ⟨_, hr.smul h⟩

theorem sub (hv : Soft x v) (hw : Soft x w) : Soft x (v - w) := by
  obtain ⟨b, hv⟩ := hv
  obtain ⟨c, hw⟩ := hw
  exact ⟨min b c, (hv.mono le_rfl (min_le_left ..)).sub (hw.mono le_rfl (min_le_right ..))⟩

theorem star (hv : Soft x v) : Soft x (star v) :=
  hv.elim fun _ hr ↦ ⟨_, hr.star⟩

theorem modt (hv : Soft x v) (p : ℋ (X 3)) : K.Modt (v p) :=
  hv.elim fun _ hr ↦ (hr.pays p).modt

theorem bd (hv : Soft x v) {p : ℋ (X 3)} (hp : ¬ K.Negl (v p)) : K.Bd 0 p := by
  obtain ⟨_, hr⟩ := hv
  by_contra h
  exact hp (hr.support p h)

theorem twist (hv : Soft x v) (hx : 0 ≤ x) {d : ℋ (X 3)} (hd : K.Fine x d) :
    K.Twists d 0 (fun _ => v) :=
  hv.elim fun _ hr ↦ hr.twists hx hd

theorem uniform {α : Type} {D : (ℋ α) → Prop} (hD : Sat D) {v : ℋ (α → Profile)}
    (hv : ∀ t : ℋ α, D t → Soft x (v t)) :
    ∃ b : ℝ, ∀ t : ℋ α, D t → K.Rapid x b (v t) := by
  obtain ⟨b, hb⟩ := Modt.uniform (K := K) (hD.comp Prod.fst)
    (f := fun z : α × X 3 => v z.1 z.2) (fun z hz => (hv _ hz).modt _)
  refine ⟨-b, fun t ht => ?_⟩
  obtain ⟨_, hr⟩ := hv t ht
  exact hr.renew fun p => by rw [neg_neg]; exact .of_le (hb (t, p) ht)

theorem arc {v : ℋ (ℝ → Profile)} (hv : ∀ t : ℋ ℝ, K.Bd 0 t → Soft x (v t)) :
    ∃ b : ℝ, ∀ t : ℋ ℝ, K.Bd 0 t → K.Rapid x b (v t) :=
  uniform (by sati) hv

end Soft

/-! ## One row at a gate -/

variable [Epoch] [Kit]
set_option linter.unusedSectionVars false -- uniform Kit, etc. in stage arguments

/-- A row in play at a gate. -/
structure Stage (g : ℋ Gate) (k : ℋ Addr) : Prop where
  board : OnBoard g
  key : Key g k

variable {g : ℋ Gate} {k i : ℋ Addr}

abbrev Leaf (g : ℋ Gate) (k i : ℋ Addr) := Ev (i ∈ (row g k).inputs)
abbrev tip (g : Gate) (k : Addr) := (row g k).out
abbrev sign (g : Gate) (k i : Addr) := (row g k).tone 1 i

namespace Stage

open Finset

variable (S : Stage g k)
include S

theorem wf : Ev ((row g k).WF g.ins g.outs) := by
  evt [S.board.valid.clear.wf, S.key] with h hk
  exact h.row _ hk

theorem tip_out : Out g (tip g k) := S.wf.mono fun h ↦ h.out_mem

theorem leaf_in (hi : Leaf g k i) : In g i := by
  evt [S.wf, hi] with h hi
  exact h.inputs_subset hi

theorem crew_slots : Ev (crew g k ⊆ g.ports) := by
  evt [S.wf] with h
  exact h.crew_subset

theorem ne_tip (hi : Leaf g k i) : Ev (i ≠ tip g k) := by
  evt [S.board.valid.clear.wf, S.tip_out, S.leaf_in hi] with h ho hi
  exact h.in_ne_out hi ho

theorem signs (hi : Leaf g k i) : Ev (sign g k i = 1) ∨ Ev (sign g k i = -1) := by
  apply Ev.or_iff.mp
  evt [S.wf, hi] with h hi
  exact h.tone_cases hi 1

theorem card : Ev ((row g k).inputs.card = 3 ∨ (row g k).inputs.card = 4) := by
  evt [S.wf] with h
  rw [h.card_inputs]
  exact h.arity

variable (j : ℋ ℤ)

theorem gate : GateRoot (.gate g j) g := .cell S.board j

theorem law : RowLaw g j (row g k) 1 0.051 :=
  rowLaw S.board j S.key.here .one _

end Stage

section
variable {x y : ℝ} {u : ℋ (Addr → Profile)}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.LeafOK.soft (hu : LeafOK g k x u) {i : ℋ Addr} (hi : Leaf g k i) :
    Soft x (u i) := hu i hi

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.LeafOK.le (hu : LeafOK g k x u) (h : x ≤ y) : LeafOK g k y u :=
  fun _ hi => (hu.soft hi).mono h

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.LeafOK.ripe (hu : LeafOK g k high u) : ∃ b, Ripe (row g k) 0.051 b u :=
  Soft.uniform (D := Leaf g k) (by unfold Leaf; sati) hu

theorem arc_ripe {u : ℋ (ℝ → Addr → Profile)}
    (hu : ∀ t : ℋ ℝ, dom t → LeafOK g k high (u t)) :
    ∃ b, ∀ t : ℋ ℝ, dom t → Ripe (row g k) 0.051 b (u t) := by
  obtain ⟨b, hb⟩ := Soft.uniform
    (D := fun z : ℋ (ℝ × Addr) => dom z.1 ∧ Leaf g k z.2) (by unfold Leaf dom; sati)
    (v := fun z => u z.1 z.2) fun z hz => (hu _ hz.1).soft hz.2
  exact ⟨b, fun t ht i hi => hb (t, i) ⟨ht, hi⟩⟩

end

/-- The low input conditions for a twist through row, leg or relay. -/
structure Calm (y : ℝ) (f : ℋ (ℝ → LF)) : Prop where
  lower : a ≤ y
  upper : y ≤ 0.051
  low (t : ℋ ℝ) : dom t → LFGood y 1.001 (f t)
  plot : lfView.Plot .arc f

variable {y : ℝ}

namespace Calm

theorem const {f : ℋ LF} (hy : a ≤ y ∧ y ≤ 0.051) (hf : LFGood y 1.001 f) :
    Calm y (fun _ => f) :=
  ⟨hy.1, hy.2, fun _ _ => hf, low_constant hy.1 hf⟩

variable {f : ℋ (ℝ → LF)}

theorem slow {R : Rule} (hf : Calm R.y f) {P : Policy} {c : ℋ Cell} :
    R.Slow P c f :=
  Rule.slow hf.lower hf.low hf.plot

theorem base (hf : Calm y f) (t : ℋ ℝ) (ht : dom t) : BaseLF (f t) :=
  Twist.base hf.upper (hf.low t ht)

end Calm

/-! ## Scaling reduction

To get into the disk of the raw cell, the pared operators shrink the
input. For the motion invariant we can instead use a fixed power cost
factor (the same for the whole arc). The equivalence is a special
case of the multilinearity in `RowLaw`, `PassLaw`, `RelayLaw`.
-/

def factor [Cur] (b c : ℝ) : ℂ := (K.val ^ (b - c) : ℝ)

variable {b : ℝ}

theorem factor_mag (b c : ℝ) : K.Mag (b - c) (factor b c) :=
  Mag.of_norm ((K.pow_mag _).norm.congr (Ev.all (Complex.norm_real _).symm))

theorem factor_modt (b c : ℝ) : K.Modt (factor b c) := (factor_mag ..).bd.modt

theorem factored {v : ℋ Profile} (hv : K.Rapid high b v) (c : ℝ) :
    K.Rapid high c (factor b c • v) :=
  (hv.smul (factor_mag b c).bd).mono le_rfl (by rw [sub_sub_cancel])

/-- Given the twist for the raw output, recover the twist for the target operation
via its scaled-output property. -/
theorem unscale_twist {d : ℋ (X 3)} {ω : ℋ (X 3 → ℝ)}
    {v w : ℋ (ℝ → Profile)} (hv : K.Twists d ω v) {s : ℋ ℂ} (hs : K.Lo b s)
    (h : ∀ t : ℋ ℝ, dom t → K.Similar (v t) (s • w t)) : K.Twists d ω w := by
  have hw : K.Twists d ω (s • w) := hv.near h
  refine (hw.smul_complex hs.inv.modt).congr fun _ _ => ?_
  evt [hs.ne_zero] with hn
  rw [inv_smul_smul₀ hn]

/-- The pared operation on signed leaf data at the gate itself. -/
abbrev strike [Cur] (g : Gate) (k : Addr) (j : ℤ) (f : LF) : (Addr → Profile) → Profile :=
  rowOp f g j (row g k) 1

def pay [Cur] (g : Gate) (k : Addr) (b : ℝ) : ℂ :=
  ∏ _i ∈ (row g k).inputs, factor b 20

theorem Stage.pay_lo (S : Stage g k) (b : ℝ) : ∃ a, K.Lo a (pay g k b) := by
  suffices ∃ n : ℕ, Ev ((row g k).inputs.card = n) by
    obtain ⟨n, hn⟩ := this
    refine ⟨_, ((factor_mag b 20).lo.pow n).congr ?_⟩
    evt [hn] with hn
    rw [pay, Finset.prod_const, hn]
  cases Ev.or_iff.mp S.card <;> exact ⟨_, by assumption⟩

local notation "r" => (row g k)
local notation "o" => (tip g k)

namespace Stage

variable (S : Stage g k) (j : ℋ ℤ) {f : ℋ LF} {u : ℋ (Addr → Profile)}

theorem scaled (hu : Ripe r 0.051 b u) : Ripe r 0.051 20 (factor b 20 • u) :=
  fun _ hi => factored (hu _ hi) _

include S

/-- Scaled-output property: the raw solve with scaled input captures
the pared row, up to a scalar factor with an inverse power bound. -/
theorem reduction (hf : BaseLF f) (hu : Ripe r 0.051 b u) :
    let c : ℋ Cell := .gate g j
    K.Similar (c.give (c.raw f ((r).load 1 (factor b 20 • u))) o 1)
      (pay g k b • strike g k j f u) := by
  refine ((S.law j).small (base_lf hf) (scaled hu)).trans ?_
  exact (S.law j).smul (base_lf hf) hu (fun _ _ => factor_modt b 20)

theorem strike_soft (hf : BaseLF f) (hu : LeafOK g k high u) :
    Soft high (strike g k j f u) := by
  obtain ⟨_, hr⟩ := hu.ripe
  exact ⟨_, (S.law j).rapid (base_lf hf) hr⟩

end Stage

/-! ## Loading feeds -/

section

variable {v : ℋ (X 3)} {ω : ℋ (X 3 → ℝ)} {n : ℋ ℤ}

theorem test_pulse {u : ℋ (ℝ → Profile)} (h : K.Twists v (fun y => n * ω y) u) :
    K.TrTwists v ω (fun t => pulse n (u t)) := by
  intro m
  rcases pulse_cases n m with ⟨he, he'⟩ | he
  · have h' : K.Twists v (fun y => m * ω y) u := h.freq (by evt [he]; rw [he])
    exact h'.congr fun _ _ => he'.mono fun e ↦ (e _).symm
  · exact Twists.zero.congr fun _ _ => he.mono fun e ↦ (e _).symm

theorem fundamental {u : ℋ (ℝ → HTrace)} (h : K.TrTwists v ω u) :
    K.Twists v ω (fun t => u t 1) :=
  (h 1).freq (by evt []; simp)

end

theorem gate_disk {c : ℋ Cell} (hc : GateRoot c g) {u : ℋ Feed} (hu : Fed g.ins 0.051 20 u) :
    disk c 0.051 u := by
  unfold disk; rw [duration_none hc.leg, add_zero]
  exact fun i hi => hu i (hc.input.mp hi)

theorem Stage.tone (S : Stage g k) (hi : Leaf g k i) : Tone (sign g k i) := by
  rcases S.signs hi with h | h
  · exact Tone.one.congr (h.mono fun e ↦ e.symm)
  · exact Tone.one.neg.congr (h.mono fun e ↦ e.symm)

theorem load_in (hi : Leaf g k i) :
    Ev (∀ u, pulse (sign g k i) (u i) = (r).load 1 u i) := by
  evt [hi]
  intro u
  rw [Far.Row.load, ite_eq_left hi]

theorem load_out (hi : ¬ Leaf g k i) :
    Ev (∀ u, 0 = (r).load 1 u i) := by
  evt [Ev.not_iff.mpr hi] with hi
  intro u
  rw [Far.Row.load, ite_eq_right hi]

theorem Stage.load_disk (S : Stage g k) (j : ℋ ℤ) {u : ℋ (Addr → Profile)}
    (hu : Ripe r 0.051 20 u) :
    disk (.gate g j) 0.051 ((r).load 1 u) := by
  refine gate_disk (S.gate j) (fun i _ => ?_)
  by_cases hi : Leaf g k i
  · exact (safe_pulse (S.tone hi) (hu i hi)).congr ((load_in hi).mono fun e ↦ e _)
  · exact Safe.zero.congr ((load_out hi).mono fun e ↦ e _)

theorem load_support {u : ℋ (Addr → Profile)} {n : ℋ ℤ} {w : ℋ (X 3)}
    (h : ¬ K.Negl ((r).load 1 u i n w)) :
    Leaf g k i ∧ Ev (n = sign g k i) ∧ ¬ K.Negl (u i w) := by
  by_cases hi : Leaf g k i
  · exact ⟨hi, pulse_support (sig_of_eq (by evt [load_in hi] with he; rw [he]) h)⟩
  · exact (h (Negl.zero.congr (by evt [load_out hi] with he; rw [← he]; rfl))).elim

abbrev Freq := Addr → X 3 → ℝ
abbrev Batch := Addr → Profile

def LeafTests (signed : Bool) (g : ℋ Gate) (k : ℋ Addr)
    (d : ℋ (X 4)) (ω : ℋ Freq) (u : ℋ (ℝ → Batch)) : Prop :=
  ∀ i : ℋ Addr, Leaf g k i →
    K.Twists (pin g i d) (leafFreq signed g k i (ω i)) (fun t => u t i)

variable {d : ℋ (X 4)} {ω : ℋ Freq} {u : ℋ (ℝ → Batch)} {f : ℋ (ℝ → LF)}

theorem LeafTests.smul {s : ℋ ℂ} (ht : LeafTests true g k d ω u) (hs : K.Modt s) :
    LeafTests true g k d ω (s • u) :=
  fun i hi => (ht i hi).smul_complex hs

theorem LeafTests.test (ht : LeafTests true g k d ω u) (i : ℋ Addr) :
    K.TrTwists (pin g i d) (ω i) (fun t => (r).load 1 (u t) i) := by
  by_cases hi : Leaf g k i
  · have h := test_pulse (ω := ω i) (n := sign g k i) (ht i hi)
    exact h.congr fun _ _ => (load_in hi).mono fun e ↦ e _
  · exact TrTwists.zero.congr fun _ _ => (load_out hi).mono fun e ↦ e _

section
variable [GatePatches] [GateInterfaces] {M : Mixer g}

theorem Mixer.Valid.raw {c : ℋ Cell} (hm : M.Valid) (hc : GateRoot c g) (hi : Slot g i)
    (hf : ∀ t : ℋ ℝ, dom t → BaseLF (f t))
    (hp : (M.rule c).Slow (M.gate c) c f)
    {v : ℋ (ℝ → Feed)}
    (hv : ∀ t : ℋ ℝ, dom t → disk c 0.051 (v t))
    (hl : (M.rule c).Load c v) :
    K.Twists (pin g i M.d) (M.ω i) (fun t => c.give (c.raw (f t) (v t)) i 1) := by
  have hs := (hm.works hc).raw hf hp hv hl
  exact fundamental (hm.toOk.local_twists hc hi hs)

/-! ## Strike (pared row, gate only) -/

namespace Stage

variable (S : Stage g k) (j : ℋ ℤ)
include S

local notation "G" => (Cell.gate g j)

/-- General shift through the pared row. Also used for the detector, with
`M.localize` and a narrower aperture in `ha`. -/
theorem strike_shift (hm : M.Valid)
    (hf : ∀ t : ℋ ℝ, dom t → BaseLF (f t))
    (hp : (M.rule G).Slow (M.gate G) G f)
    (hu : ∀ t : ℋ ℝ, dom t → LeafOK g k high (u t))
    (ht : LeafTests true g k M.d M.ω u)
    (ha : ∀ t : ℋ ℝ, dom t → ∀ i : ℋ Addr, Leaf g k i →
      ∀ w : ℋ (X 3), ¬ K.Negl (u t i w) → M.Mark i w) :
    K.Twists (pin g o M.d) (M.ω o) (fun t => strike g k j (f t) (u t)) := by
  obtain ⟨b, hb⟩ := arc_ripe hu
  let v : ℋ (ℝ → Feed) := fun t => (r).load 1 (factor b 20 • u t)
  have hs := factor_modt b 20
  have hv (t : ℋ ℝ) (h : dom t) : disk G 0.051 (v t) :=
    S.load_disk j (scaled (hb t h))
  have hl : (M.rule G).Load G v := by
    refine hm.load (S.gate j) hv (fun i _ => (ht.smul hs).test i) ?_
    intro t h i _ n w hw
    obtain ⟨hi, _, hw'⟩ := load_support hw
    exact ha t h i hi w (sig_smul hs hw')
  have ht' := hm.raw (S.gate j) S.tip_out.slot hf hp hv hl
  obtain ⟨_, hlo⟩ := S.pay_lo b
  exact unscale_twist ht' hlo fun t h => S.reduction j (hf t h) (hb t h)

theorem strike_twists (hf : Calm y f) (hd : K.Fine (y - a) d) (hs : ShiftRow g k d ω)
    (hu : ∀ t : ℋ ℝ, dom t → LeafOK g k high (u t))
    (ht : LeafTests true g k d ω u) :
    K.Twists (pin g o d) (ω o) (fun t => strike g k j (f t) (u t)) := by
  let m := Mixer.basic g y d ω (↑(crew g k))
  have ho : m.Ok := Mixer.basic_ok hf.lower hf.upper hd _
  have hm := ho.row S.board S.key (.all rfl) hs
  refine S.strike_shift j (M := m) hm hf.base hf.slow hu ht ?_
  intro t h i hi w hw
  exact Mixer.mark (hi.mono fun h => Finset.mem_insert_of_mem h) (((hu t h).soft hi).bd hw)

end Stage
end

/-! ## Passage through the leg -/

variable {y₀ : ℝ} {T B : ℋ (X 3 → X 3)} {v : ℋ (ℝ → Profile)}

namespace GateLeg

variable {c : ℋ Cell} (hc : GateLeg c g i)
include hc

theorem pass_law : PassLaw c i 1 0.051 := passLaw hc.ok hc.input .one _

section
variable {f : ℋ LF} {v : ℋ Profile}

theorem pass_soft (hf : BaseLF f) (hv : Soft high v) :
    Soft high (c.pass f i 1 v) :=
  hv.elim fun _ hv ↦ ⟨_, hc.pass_law.rapid (base_lf hf) hv⟩

theorem pass_local (hr : Receipt g i y₀ T B) (hf : BaseLF f) (hv : Soft high v)
    {w : ℋ (X 3)} (hw : ¬ K.Negl (c.pass f i 1 v w)) (x : ℝ) :
    ∃ p : ℋ (X 3), K.Bd (-x) (p - B w) ∧ ¬ K.Negl (v p) := by
  have hb := (hc.pass_soft hf hv).bd hw
  obtain ⟨_, hv⟩ := hv
  have ho := one hc.ok hc.input .one hv
  have hp : VertexHas (farEnd c i) (c.port i) := hc.has.out_vertex
  obtain ⟨p, hx, hs⟩ := ho.pass_local (.leg hc.leg) hf (hp.down hb)
    (sig_of_eq (by evt [hp.up_down w] with he; rw [he]) hw) x
  exact ⟨p, hx.congr (by evt [(hr.convert hc).back hp] with he; rw [he]), hs⟩

end

theorem ping_load (hm : (Mixer.basic g y d ω Set.univ).Ok) (hs : K.StableFreq (ω i))
    (hv : ∀ t : ℋ ℝ, dom t → K.Rapid high (20 + duration c) (v t))
    (ht : K.Twists (pin g i d) (ω i) v) :
    ((Mixer.basic g y d ω Set.univ).rule c).Load c (fun t => pingFeed i 1 (v t)) := by
  intro p hp hin
  have he : Ev (c.slot p = i) := by
    evt [hc.only hp, hc.name] with h h'
    rw [h, h']
  refine hm.read hc.board hp he hc.slot
    (fun t h => ping .one (hv t h) i _ hin) hs ?_ ?_
  · have ht' := test_pulse (ω := ω i) (n := 1) (ht.freq (by evt []; simp))
    exact ht'.congr fun _ _ => by evt [he]; rw [pingFeed, he, ite_eq_left rfl]
  · intro t h _ _ h'
    exact Mixer.mark (by evt []; trivial) (Soft.bd ⟨_, hv t h⟩ (ping_support h'))

theorem pass_twists (hr : Receipt g i y₀ T B)
    (hy : y₀ ≤ y) (hf : Calm y f) (hd : K.Fine (y - a) d) (hs : K.StableFreq (ω i))
    (hv : ∀ t : ℋ ℝ, dom t → Soft high (v t))
    (ht : K.Twists (pin g i d) (ω i) v) :
    K.Twists (T (pin g i d)) (fun w => ω i (B w))
      (fun t => c.pass (f t) i 1 (v t)) := by
  let m := Mixer.basic g y d ω Set.univ
  have hm : m.Ok := Mixer.basic_ok hf.lower hf.upper hd _
  have hw := hm.leg_works hc.leg hc.ok (hr.floor hc hy hf.upper)
  obtain ⟨b, hb⟩ := Soft.arc hv
  let s : ℋ ℂ := factor b (20 + duration c)
  have hv' (t : ℋ ℝ) (h : dom t) : K.Rapid high (20 + duration c) (s • v t) :=
    factored (hb t h) _
  have hl := hc.ping_load hm hs hv' (ht.smul_complex (factor_modt ..))
  have ha := hw.raw hf.base hf.slow (fun t h => ping .one (hv' t h) i) hl
  have ht' := fundamental (hm.far_twists hc hr ha)
  refine unscale_twist ht' (factor_mag b (20 + duration c)).lo fun t h => ?_
  have hb₀ := base_lf (hf.base t h)
  exact (hc.pass_law.small hb₀ (hv' t h)).trans
    ((hc.pass_law.linear hb₀).smul (hb t h) (factor_modt ..))

end GateLeg

/-- The leg from the output of the stage. `legOp` in `rowStep` and `relayStep` is just
`.pass` here at `tip g k`. -/
abbrev air [Cur] (g : Gate) (k : Addr) (j : ℤ) : Cell := .flight (g.port (tip g k)) j

theorem Stage.air_leg (S : Stage g k) (j : ℋ ℤ) : GateLeg (air g k j) g o :=
  .flight S.board S.tip_out j

/-! ## Pared relay -/

structure Relay (g : ℋ Gate) (k i : ℋ Addr) : Prop where
  board : OnBoard g
  link : RelayLink g k i

/-- Pared relay, at the gate (no leg). The pump inputs are priced but
the signal input and the output are raw. -/
abbrev send [Cur] (g : Gate) (k i : Addr) (j : ℤ) (f : LF) (u : Feed) :=
  relayOp f g j (row g k) i 1 (g.unprice u)

/-- Priced pump data for a relay (can include a dummy at the signal slot),
with LF data. Only a ceiling requirement after unpricing. -/
structure Charged (g : ℋ Gate) (f : ℋ LF) (u : ℋ Feed) : Prop where
  base : BaseLF f
  full : Fed g.ins 0.051 20 (g.unprice u)

namespace Charged

variable {f : ℋ LF} {u : ℋ Feed}

theorem of_data (h : StepData y b g f u) : Charged g f u := by
  have hc := over_gate h.gate 0
  have hm := h.core_top.core_mounted hc core_cap
  exact ⟨hm.lf.good, fun i hi => hm.feed i (by evt [hi, hc.inputs] with hi he; rwa [he])⟩

theorem lf (h : Charged g f u) : BeamLF 0.051 f := base_lf h.base

theorem erased (h : Charged g f u) (i : ℋ Addr) :
    Fed (g.ins.erase i) 0.051 20 (g.unprice u) :=
  CellOps.fed_less h.full (by evt []; exact Finset.erase_subset ..)

end Charged

namespace Relay

variable (L : Relay g k i) (j : ℋ ℤ)
include L

theorem stage : Stage g k := ⟨L.board, L.link.key⟩

theorem signal : Leaf g k i := L.link.relay.mono fun h ↦ h.signal

theorem wire : Wire g o := L.link.link

theorem law : RelayLaw g j r i 1 0.051 := relayLaw L.board j L.link.relay .one _

section

variable {f : ℋ LF} {u : ℋ Feed} (h : Charged g f u) {v : ℋ Profile}
include h

theorem send_soft (hv : Soft high v) : Soft high (send g k i j f u v) :=
  hv.elim fun _ hv ↦ ⟨_, (L.law j).rapid h.lf (h.erased i) hv⟩

theorem send_linear : ProfileLinear high (send g k i j f u) :=
  (L.law j).linear h.lf (h.erased i)

end

omit L in
theorem signal_at (p : ℋ Addr) :
    (Ev (p = i) ∧ Ev (∀ u v, pulse (sign g k i) v = (r).signal i 1 u v p)) ∨
    (Ev (p ≠ i) ∧ Ev (∀ u v, u p = (r).signal i 1 u v p)) := by
  by_cases he : Ev (p = i)
  · left
    exact ⟨he, by evt [he]; intro; simp [he, Far.Row.signal, sign]⟩
  · right
    replace he := Ev.not_iff.mpr he
    exact ⟨he, by evt [he]; intro; simp [he, Far.Row.signal]⟩

theorem disk_signal {f : ℋ LF} {u : ℋ Feed} (h : Charged g f u)
    {v : ℋ Profile} (hv : K.Rapid high 20 v) :
    disk (.gate g j) 0.051 ((r).signal i 1 (g.unprice u) v) := by
  refine gate_disk (L.stage.gate j) (fun p hp => ?_)
  rcases signal_at (g := g) (k := k) (i := i) p with ⟨_, he⟩ | ⟨_, he⟩
  · exact (safe_pulse (L.stage.tone L.signal) hv).congr (he.mono fun e ↦ e _ _)
  · exact (h.full p hp).congr (he.mono fun e ↦ e _ _)

def Pumps (g : ℋ Gate) (i : ℋ Addr) (d : ℋ (X 4)) (ω : ℋ Freq) (u : ℋ (ℝ → Feed)) : Prop :=
  ∀ p : ℋ Addr, In g p → Ev (p ≠ i) →
    K.TrTwists (pin g p d) (ω p) (fun t => u t p)

variable {u : ℋ (ℝ → Feed)}

theorem test_signal (hu : Pumps g i d ω u)
    (ht : K.Twists (pin g i d) (leafFreq true g k i (ω i)) v)
    (p : ℋ Addr) (hp : In g p) :
    K.TrTwists (pin g p d) (ω p) (fun t => (r).signal i 1 (g.unprice (u t)) (v t) p) := by
  rcases signal_at (g := g) (k := k) (i := i) p with ⟨he, hs⟩ | ⟨he, hs⟩
  · have h : K.TrTwists (pin g p d) (ω p) (fun t => pulse (sign g k i) (v t)) :=
      test_pulse ((ht.vel (by evt [he]; rw [he])).freq (by evt [he]; rw [he]; rfl))
    exact h.congr fun _ _ => hs.mono fun e ↦ e _ _
  · have h : K.TrTwists (pin g p d) (ω p) (fun t => g.unprice (u t) p) :=
      (hu p hp he).smul (L.board.consumes hp).core_raw.modt
    exact h.congr fun _ _ => hs.mono fun e ↦ e _ _

theorem send_twists [GatePatches] [GateInterfaces]
    (hf : Calm y f) (hd : K.Fine (y - a) d) (hs : ShiftRow g k d ω)
    (h : ∀ t : ℋ ℝ, dom t → Charged g (f t) (u t))
    (hu : Pumps g i d ω u)
    (hv : ∀ t : ℋ ℝ, dom t → Soft high (v t))
    (ht : K.Twists (pin g i d) (leafFreq true g k i (ω i)) v) :
    K.Twists (pin g o d) (ω o) (fun t => send g k i j (f t) (u t) (v t)) := by
  have hm := Mixer.basic_valid hf.lower hf.upper hd (Mixer.relay_shift L.link hs)
  have hc := L.stage.gate j
  obtain ⟨b, hb⟩ := Soft.arc hv
  let w : ℋ (ℝ → Feed) := fun t => (r).signal i 1 (g.unprice (u t)) (factor b 20 • v t)
  have hw (t : ℋ ℝ) (e : dom t) : disk (.gate g j) 0.051 (w t) :=
    L.disk_signal j (h t e) (factored (hb t e) 20)
  have hl := hm.load_full hc hw
    (L.test_signal hu (ht.smul_complex (factor_modt ..)))
  have ht' := hm.raw hc L.wire.out.slot hf.base hf.slow hw hl
  refine unscale_twist ht' (factor_mag b 20).lo fun t e => ?_
  have hd₀ := h t e
  exact ((L.law j).small hd₀.lf (hd₀.erased i) (factored (hb t e) 20)).trans
    ((L.send_linear j hd₀).smul (hb t e) (factor_modt ..))

end Relay

/-! ## Real scaling factors -/

/-- Output scaling in `Gate.rawBare`. -/
def bareRate [Cur] (g : Gate) (k : Addr) :=
  K.val ^ (-(1 - a + delay (g.shift (tip g k))))

/-- Output scaling in the priced relay. -/
def relayRate [Cur] (g : Gate) (k i : Addr) :=
  K.val ^ ((g.sends (tip g k)).price - (g.consumes i).price)

theorem Stage.rate (S : Stage g k) : K.Modt (bareRate g k) :=
  (Cv.mag_rpow K ((cv_const (a := 1 - a)).add (S.board.flight_cv S.tip_out 0)).neg).1.modt

theorem Stage.gain (S : Stage g k) (hi : Wire g o) : K.Modt (g.gain k) := by
  have h : Ev (g.gainExp k ≤ 1 - a + rowSlack) := by
    evt [S.key, S.board.valid.discipline, hi] with hk hd hi
    have := hd.price k hk o hi rfl
    change 1 - a + (g.sends o).price + delay (g.shift o) - g.rowInputs k ≤ _
    price
  exact (circuit_rate h).modt

theorem Relay.rate (L : Relay g k i) : K.Modt (relayRate g k i) :=
  ((L.board.sends L.wire).core_priced.modt.mul
    (L.board.consumes (L.stage.leaf_in L.signal)).core_raw.modt).congr (by
      evt []; rw [relayRate, sub_eq_add_neg, Real.rpow_add K.pos])

/-! ## Signing of inputs -/

/-- Change from positive to signed leaf profiles, as in `Gate.bare`. -/
def signed (g : Gate) (k : Addr) (u : Batch) : Batch :=
  fun i => if sign g k i < 0 then star (u i) else u i

namespace Stage

theorem signed_sig {u : ℋ Batch} {w : ℋ (X 3)} (h : ¬ K.Negl (signed g k u i w)) :
    ¬ K.Negl (u i w) := by
  have he : Ev (‖signed g k u i w‖ = ‖u i w‖) := by
    evt []
    rw [signed]
    split
    · rw [Pi.star_apply, norm_star]
    · rfl
  exact fun hn => h (by vdom [he, hn])

variable (S : Stage g k)
include S

theorem signed_cases (hi : Leaf g k i) :
    (Ev (sign g k i = 1) ∧ Ev (∀ u, u i = signed g k u i)) ∨
    (Ev (sign g k i = -1) ∧ Ev (∀ u, star (u i) = signed g k u i)) := by
  rcases S.signs hi with h | h
  · left; refine ⟨h, ?_⟩; evt [h]; simp [signed, h]
  · right; refine ⟨h, ?_⟩; evt [h]; simp [signed, h]

theorem signed_ok {u : ℋ Batch} (hu : LeafOK g k y u) :
    LeafOK g k y (signed g k u) := by
  intro i hi
  rcases S.signed_cases hi with ⟨_, he⟩ | ⟨_, he⟩
  · exact (hu.soft hi).congr (he.mono fun e ↦ e _)
  · exact (hu.soft hi).star.congr (he.mono fun e ↦ e _)

theorem signed_tests (ht : LeafTests false g k d ω u) :
    LeafTests true g k d ω (fun t => signed g k (u t)) := by
  intro i hi
  have h : K.Twists (pin g i d) (ω i) (fun t => u t i) := ht i hi
  rcases S.signed_cases hi with ⟨hs, he⟩ | ⟨hs, he⟩
  · refine (h.congr (fun _ _ => he.mono fun e ↦ e _)).freq ?_
    evt [hs]
    unfold sign row at hs
    funext
    simp [leafFreq, hs]
  · refine (h.star.congr (fun _ _ => he.mono fun e ↦ e _)).freq ?_
    evt [hs]
    unfold sign row at hs
    funext
    simp [leafFreq, hs]

end Stage

/-! ## Pure locality

Fix a row and inputs. Test each leaf label by `Nearby`; test an output label by `Contact`.
The shade asks for a word in the signed leaf cone projecting to the relevant charge.
For an incomplete word we require `Nearby` on the labels involved; for a complete
word just `Contact` on the output. This is how contacts may persist under many transports.
-/

variable {u : ℋ Batch} {z z' : ℋ (X 3)}

def Nearby (v : ℋ Profile) (z : ℋ (X 3)) : Prop :=
  ∃ p : ℋ (X 3), K.Bd (-0.5) (p - z) ∧ ¬ K.Negl (v p)

/-- The output label belongs to some contact between all leaves,
up to errors of cost 0.5. -/
def Contact (g : ℋ Gate) (k : ℋ Addr) (u : ℋ Batch) (z : ℋ (X 3)) : Prop :=
  ∃ x : ℋ (X 4), K.Bd 0 x ∧ K.Bd (-0.5) (z - pin g (tip g k) x) ∧
    ∀ i : ℋ Addr, Leaf g k i → Nearby (u i) (pin g i x)

theorem Nearby.near {v : ℋ Profile} (h : Nearby v z) (he : K.Bd (-0.5) (z' - z)) :
    Nearby v z' := by
  obtain ⟨p, hp, hs⟩ := h
  exact ⟨p, by vdom [he, hp], hs⟩

theorem Contact.near (h : Contact g k u z) (he : K.Bd (-0.5) (z' - z)) :
    Contact g k u z' := by
  obtain ⟨x, hx, hz, hi⟩ := h
  exact ⟨x, hx, by vdom [he, hz], hi⟩

namespace Locality

open Far (Word)
variable {v w : ℋ Word}

abbrev Uses (w : ℋ Word) (i : ℋ Addr) := Ev (i ∈ w.support)

structure Pure (g : ℋ Gate) (k : ℋ Addr) (w : ℋ Word) : Prop where
  leaves : Ev (w.support ⊆ (row g k).inputs)
  positive : Ev (∀ i ∈ w.support, 0 < sign g k i * w i)

def Full (g : ℋ Gate) (k : ℋ Addr) (w : ℋ Word) : Prop :=
  Ev ((row g k).inputs ⊆ w.support)

theorem Full.uses (hf : Full g k w) (hi : Leaf g k i) : Uses w i := by
  evt [hf, hi]
  exact hf hi

namespace Pure

theorem zero : Pure g k 0 :=
  ⟨by evt []; simp, by evt []; simp⟩

theorem leaf (hv : Pure g k v) (hi : Uses v i) : Leaf g k i := by
  evt [hv.leaves, hi] with h hi
  exact h hi

theorem nonneg (hv : Pure g k v) : Ev (∀ i, 0 ≤ sign g k i * v i) := by
  evt [hv.positive] with h
  intro i
  by_cases hi : v i = 0
  · simp [hi]
  · exact (h i (Finsupp.mem_support_iff.mpr hi)).le

variable (hv : Pure g k v) (hw : Pure g k w)
include hv hw

theorem add_pos : Ev (∀ i ∈ v.support ∪ w.support, 0 < sign g k i * (v + w) i) := by
  evt [hv.positive, hw.positive, hv.nonneg, hw.nonneg] with a b c d
  intro i hi
  rw [Finsupp.add_apply, mul_add]
  rcases Finset.mem_union.mp hi with hi | hi
  · exact add_pos_of_pos_of_nonneg (a i hi) (d i)
  · exact add_pos_of_nonneg_of_pos (c i) (b i hi)

theorem union : Ev ((v + w).support = v.support ∪ w.support) := by
  evt [hv.add_pos hw] with h
  apply Finset.Subset.antisymm (Finsupp.support_add ..)
  intro i hi
  exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul (h i hi).ne')

theorem add : Pure g k (v + w) where
  leaves := by
    evt [hv.union hw, hv.leaves, hw.leaves] with he hv hw
    rw [he]; exact Finset.union_subset hv hw
  positive := by evt [hv.union hw, hv.add_pos hw] with he h; rwa [he]

end Pure

variable (S : Stage g k)
include S

theorem many : Ev (1 < (r).inputs.card) := S.card.mono fun h ↦ by omega

theorem two_leaves : ∃ i : ℋ Addr, Leaf g k i ∧ ∃ j : ℋ Addr, Leaf g k j ∧ Ev (i ≠ j) := by
  simpa only [Ev.exists_iff, Ev.and_iff] using (many S).mono fun h ↦ Finset.one_lt_card.mp h

theorem not_full (h : Ev (w.support.card ≤ 1)) : ¬ Full g k w := by
  apply Ev.not_iff.mp
  evt [h, many S] with h h'
  exact fun he => h'.not_ge ((Finset.card_le_card he).trans h)

/-- If a pure word represents a harmonic, all its tests are on that slot alone. -/
theorem harmonic (hw : Pure g k w) {n : ℋ ℤ} (hn : Tone n)
    (he : Ev (g.recipe.proj w = g.recipe.proj (Far.single i n))) :
    (Full g k w ∧ Ev (i = o)) ∨
    (¬ Full g k w ∧ Leaf g k i ∧ Ev (w.support = {i})) := by
  have hs : Ev ((r).inputs ⊆ w.support ∧ i = o ∨ i ∈ (r).inputs ∧ w.support = {i}) := by
    have hd := S.board.valid.clear
    evt [hd.wf, hd.uniform, S.key, hw.leaves, hn.nonzero, he] with hf hu hk hw hn he
    rcases hf.row_single hu hk hw hn he with ⟨hi, he⟩ | ⟨hi, he⟩
    · exact .inr ⟨hi, by rw [he]; exact Finsupp.support_single _ hn⟩
    · rw [he, Finsupp.support_smul_eq hn, (hf.row k hk).support_leaves]
      exact .inl ⟨Finset.Subset.refl _, hi⟩
  simp only [Ev.or_iff, Ev.and_iff] at hs
  rcases hs with h | ⟨hi, he⟩
  · exact .inl h
  · exact .inr ⟨not_full S (by evt [he]; simp [he]), hi, he⟩

omit S

abbrev Labels := Addr → X 3

structure Evidence (g : ℋ Gate) (k : ℋ Addr) (u : ℋ Batch) (L : ℋ Labels) (w : ℋ Word) :
    Prop where
  pure : Pure g k w
  output : Full g k w → Contact g k u (L (tip g k))
  input : ¬ Full g k w → ∀ i : ℋ Addr, Uses w i → Nearby (u i) (L i)

variable {L L' : ℋ Labels}

namespace Evidence

theorem near (h : Evidence g k u L w)
    (ho : Full g k w → K.Bd (-0.5) (L' o - L o))
    (hi : ¬ Full g k w → ∀ i : ℋ Addr, Uses w i → K.Bd (-0.5) (L' i - L i)) :
    Evidence g k u L' w :=
  ⟨h.pure, fun hf => (h.output hf).near (ho hf),
    fun hf i he => (h.input hf i he).near (hi hf i he)⟩

include S

theorem zero : Evidence g k u L 0 :=
  ⟨.zero, fun hf => (not_full S (by evt []; simp) hf).elim,
    fun _ _ hi => (Ev.not_iff.mp (by evt []; simp) hi).elim⟩

theorem leaf (hi : Leaf g k i) (hs : ¬ K.Negl (u i (L i))) :
    Evidence g k u L (Far.single i (sign g k i)) := by
  have he : Ev ((Far.single i (sign g k i)).support = {i}) :=
    (S.tone hi).nonzero.mono fun hn ↦ Finsupp.support_single _ hn
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · evt [he, hi]; simpa [he]
  · evt [he, (S.tone hi).nonzero] with he hn
    simp only [he, Finset.mem_singleton, forall_eq, Finsupp.single_eq_same]
    exact mul_self_pos.mpr hn
  · exact fun hf => (not_full S (by evt [he]; simp [he]) hf).elim
  · intro _ j hj
    have hji : Ev (j = i) := by evt [he, hj]; simpa [he] using hj
    exact ⟨L j, by vdom, sig_of_eq (by evt [hji]; rw [hji]) hs⟩

theorem near_slot (h : Evidence g k u L w) {n : ℋ ℤ} (hn : Tone n)
    (he : Ev (g.recipe.proj w = g.recipe.proj (Far.single i n)))
    (hb : K.Bd (-0.5) (L' i - L i)) :
    Evidence g k u L' w := by
  rcases harmonic S h.pure hn he with ⟨hf, hi⟩ | ⟨hf, _, hs⟩
  · exact h.near (fun _ => hb.congr (by evt [hi]; rw [hi])) (fun hf' => (hf' hf).elim)
  · refine h.near (fun hf' => (hf hf').elim) (fun _ j hj => hb.congr ?_)
    evt [hs, hj]
    rw [hs, Finset.mem_singleton] at hj
    rw [hj]

theorem stable (h : Evidence g k u L w)
    (he : ∀ i : ℋ Addr, Slot g i → K.Bd (-0.5) (L' i - L i)) :
    Evidence g k u L' w :=
  h.near (fun _ => he _ S.tip_out.slot)
    (fun _ _ hi => he _ (S.leaf_in (h.pure.leaf hi)).slot)

end Evidence

abbrev pins (g : Gate) (x : X 4) : Labels := fun i => pin g i x

variable {x : ℋ (X 4)}

include S

theorem contact (hu : LeafOK g k high u)
    (h : ∀ i : ℋ Addr, Leaf g k i → Nearby (u i) (pins g x i)) :
    Contact g k u (pins g x o) := by
  refine ⟨x, ?_, by unfold pins; vdom, h⟩
  have hb (i : ℋ Addr) (hi : Leaf g k i) : K.Bd 0 (pins g x i) := by
    obtain ⟨p, hp, hs⟩ := h i hi
    vdom [hp, (hu.soft hi).bd hs]
  obtain ⟨i, hi, j, hj, hne⟩ := two_leaves S
  exact (S.gate 0).two (S.leaf_in hi).slot (S.leaf_in hj).slot hne (hb i hi) (hb j hj)

/-- Two complete histories keep the output contact; so does a complete
plus an incomplete history (using positivity). Two incomplete ones
may remain incomplete, or they cover all leaves and the current `x`
is itself the new contact. -/
theorem Evidence.add (hu : LeafOK g k high u)
    (hv : Evidence g k u (pins g x) v) (hw : Evidence g k u (pins g x) w) :
    Evidence g k u (pins g x) (v + w) := by
  have he := hv.pure.union hw.pure
  have hp := hv.pure.add hw.pure
  by_cases fv : Full g k v
  · have hf : Full g k (v + w) := by
      evt [he, fv]; rw [he]; exact fv.trans Finset.subset_union_left
    exact ⟨hp, fun _ => hv.output fv, fun h' => (h' hf).elim⟩
  by_cases fw : Full g k w
  · have hf : Full g k (v + w) := by
      evt [he, fw]; rw [he]; exact fw.trans Finset.subset_union_right
    exact ⟨hp, fun _ => hw.output fw, fun h' => (h' hf).elim⟩
  have h (i : ℋ Addr) (hi : Uses (v + w) i) : Nearby (u i) (pins g x i) := by
    have h : Uses v i ∨ Uses w i := Ev.or_iff.mp (by evt [he, hi]; rwa [he, Finset.mem_union] at hi)
    exact h.elim (hv.input fv i) (hw.input fw i)
  exact ⟨hp, fun hf => contact S hu fun i hi => h i (hf.uses hi), fun _ => h⟩

omit S

/-- For `seen`, certify `Evidence` for some word over the charge,
using labels on slots via ideal projection. For `lit`, we know just a single label;
use it everywhere, since evidence in the harmonic case depends only on one slot's label
(`Evidence.near_slot`, `harmonic`). This also makes `lit` correspond to `seen`
on rays (ideal labels are close enough). -/
def shade (g : ℋ Gate) (k : ℋ Addr) (u : ℋ Batch) (c : ℋ Cell) : Shade where
  seen q x := ∃ w : ℋ Word,
    Ev (g.recipe.proj w = g.recipe.proj (word c q)) ∧
    Evidence g k u (pins g (wide g c x)) w
  lit p n z := ∃ w : ℋ Word,
    Ev (g.recipe.proj w = g.recipe.proj (Far.single (c.slot p) n)) ∧
    Evidence g k u (fun _ => toLocal p c.vertex z) w

variable {c : ℋ Cell} [GatePatches] [GateInterfaces]
include S

theorem shade_ok (hu : LeafOK g k high u) (hc : GateRoot c g) :
    (shade g k u c).Ok c (a + 0.5) where
  low _ := ⟨0, .all rfl, .zero S⟩
  cong h he := by
    obtain ⟨w, hw, h⟩ := h
    exact ⟨w, by evt [hw, he]; rwa [← he], h⟩
  lit_eq h he := by
    obtain ⟨w, hw, h⟩ := h
    refine ⟨w, hw, h.stable S fun _ _ => ?_⟩
    exact Bd.zero.congr (by evt [he]; rw [he, sub_self])
  ray {p n x} hx hq := by
    obtain ⟨hp, hn, _⟩ := Lives.harmonic hq hx
    have hb : K.Bd (-0.5)
        (toLocal p c.vertex ((c.tube p).labels x) - pins g (wide g c x) (c.slot p)) :=
      (hc.band_close hp hx).mono (by price)
    constructor
    · rintro ⟨w, hw, h⟩; exact ⟨w, hw, h.near_slot S hn hw hb⟩
    · rintro ⟨w, hw, h⟩; exact ⟨w, hw, h.near_slot S hn hw (by vdom [hb])⟩
  add hx hm h₁ h₂ := by
    obtain ⟨v, hv, h₁⟩ := h₁
    obtain ⟨w, hw, h₂⟩ := h₂
    refine ⟨v + w, ?_, h₁.add S hu h₂⟩
    evt [hv, hw, Merge.sum hm hx, hc.recipe_eq] with hv hw hm he
    rw [Far.Recipe.proj_add, hv, hw, ← Far.Recipe.proj_add, ← he]
    exact hm.proj
  stable hx _ h he := by
    obtain ⟨w, hw, h⟩ := h
    refine ⟨w, hw, h.stable S fun i hi => ?_⟩
    have hb := (hc.wide_near hx (by price) he).bd.mono (show _ ≤ -0.5 by price)
    exact ((hc.pins hi).bd hb).congr ((hc.pins hi).sub.mono fun e ↦ e _ _)

theorem shade_load {s : ℋ ℂ} (hs : K.Modt s) :
    (shade g k u c).Load c ((r).load 1 (s • u)) := by
  intro p _ _ n _ z _ hz
  obtain ⟨hi, hn, h⟩ := load_support hz
  exact ⟨_, by evt [hn]; rw [hn], Evidence.leaf S hi (sig_smul hs h)⟩

theorem read (hu : LeafOK g k high u) (hc : GateRoot c g) {a₀ : ℋ Entry}
    (ha : (shade g k u c).Allows c a₀)
    (hb : K.Bd 0 z) (hs : ¬ K.Negl (c.give a₀ o 1 z)) : Contact g k u z := by
  have hp : Has c (c.port o) := hc.has S.tip_out.slot
  have he := hc.name S.tip_out.slot
  have hl := ha.give (shade_ok S hu hc) hp
  obtain ⟨w, hw, h⟩ := hl.local_label hp.out_vertex .one hb
    (sig_of_eq (by evt [he]; rw [he]) hs)
  rcases harmonic S h.pure .one hw with ⟨hf, _⟩ | ⟨_, hi, _⟩
  · refine (h.output hf).near (Bd.zero.congr ?_)
    evt [hc.end_eq o, hp.vertex.up_down z] with he' hz
    unfold farEnd at he'
    rw [he', hz, sub_self]
  · exact (Ev.not_iff.mp (S.ne_tip hi) he).elim

end Locality

variable [GatePatches] [GateInterfaces]

/-- Pure locality of the pared row before the leg. -/
theorem Stage.strike_contact (S : Stage g k) (j : ℋ ℤ) {f : ℋ LF} (hf : BaseLF f)
    (hu : LeafOK g k high u) (hz : ¬ K.Negl (strike g k j f u z)) : Contact g k u z := by
  obtain ⟨b, hb⟩ := hu.ripe
  have hc := S.gate j
  have ha := (Locality.shade_ok S hu hc).raw hc.ok (by price) hf
    (S.load_disk j (scaled hb)) (Locality.shade_load S (factor_modt ..))
  refine Locality.read S hu hc ha ((S.strike_soft j hf hu).bd hz)
    (sig_of_near (S.reduction j hf hb z) ?_)
  obtain ⟨_, hlo⟩ := S.pay_lo b
  apply sig_smul hlo.inv.modt
  apply sig_of_eq _ hz
  evt [hlo.ne_zero] with hn
  exact inv_smul_smul₀ hn _

end Twist

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
