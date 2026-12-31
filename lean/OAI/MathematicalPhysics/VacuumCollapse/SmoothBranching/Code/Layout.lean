module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Graph
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Lens layout and voltage

For Cc3–5, Cm2, Co. This file adds to the wiring graph:
* masks requested along the tail chain of each terminal;
* optional dark sensor on write terminal 2;
* link roles determining lens requests;
* amplifier length and voltage calculus.

Only logical layout here; actual phase/detuning settings are separate.

Small change: write terminal 1 has E masks only (no F train), to have
one train per tail throughout. For Ck9 localization, the **other three**
phases suffice there; terminal 1 needs its playback envelope.

Numbering convention everywhere zero-based (so terminal 2 = slot 1).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code

set_option autoImplicit false
@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency.types false in
inductive Aperture
  | W | I | R | S | F | E
  deriving Inhabited, DecidableEq, Fintype

structure Layout extends Circuit where
  /-- Final mask train aperture. Also determines lifting aperture for
  logic terminals: lower choice for `.I`, upper otherwise (Cm2.1). -/
  aperture : Terminal → Aperture
  dark : Gate → Bool
  ampLen : ℕ
  nLogic : ℕ
  nF : ℕ
  nE : ℕ
  shortcuts_eq_zero : shortcuts = 0

inductive Role
  /-- Ordinary wide link -/
  | clear
  /-- Mask train link after tail node i = 10+j -/
  | mask (t : Terminal) (j : ℕ)
  /-- Polarizer link (tilt) -/
  | polarizer (g : Gate) (j : Fin 2) (bit : Bool)
  /-- Private tilt -/
  | coeff (w : Wire)
  /-- Delay or dilation -/
  | operation (w : Wire)
  /-- Dark sensor link for the lane of a write gate. Has a tilt as well. -/
  | sensor (g : Gate)
  deriving Inhabited, DecidableEq

namespace Layout

variable (l : Layout)

def count (t : Terminal) : ℕ :=
  if t.gate.Emits then l.nLogic
  else if t.slot = 0 then l.nE else l.nF

def sensed (t : Terminal) : Bool := t.slot == 1 && l.dark t.gate

/-- No assumptions here about durations, hardware parameters,
or e.g. the requested masks being long enough for playback. -/
structure Valid : Prop extends l.toCircuit.Valid where
  logic {t} : t ∈ l.terms → t.gate.Emits → l.aperture t ∈ [ .I, .R, .S, .F ]
  write {t} : t ∈ l.terms → t.gate.kind = .write →
    l.aperture t = if t.slot = 0 then .E else .F
  write_of_dark {g} : g ∈ l.gates → l.dark g → g.kind = .write
  amp_pos : 0 < l.ampLen
  body_ge {w} : w ∈ l.wires → 40 ≤ l.bodyLen w
  count_pos {t} : t ∈ l.terms → 0 < l.count t
  masks_fit {t} : t ∈ l.terms → 20 + l.count t ≤ l.ampLen
  tail_ge {t} : t ∈ l.terms → l.ampLen + 10 ≤ l.tailLen t

def roleHead (g : Gate) (i : ℕ) (b : Bool) : Role :=
  if i = polar 0 then .polarizer g 0 b
  else if i = polar 1 then .polarizer g 1 b
  else .clear

def roleBody (w : Wire) (i : ℕ) : Role :=
  if i = 10 then .coeff w
  else if i = 20 then .operation w
  else .clear

def roleTail (t : Terminal) (i : ℕ) : Role :=
  if 10 ≤ i ∧ i < 10 + l.count t then .mask t (i - 10)
  else if i = l.ampLen ∧ l.sensed t then .sensor t.gate
  else .clear

def role (e : Link) : Role :=
  match e.src with
  | .head g i => roleHead g i e.bit
  | .body w i => roleBody w i
  | .tail t i => l.roleTail t i

/-- Aperture of link lens; all wide except prescribed trains. -/
def lens (e : Link) : Aperture :=
  match l.role e with
  | .mask t _ => l.aperture t
  | _ => .W

lemma role_head (p) {i} (hi : i < 50) :
    l.role (l.link p i) = roleHead p.wire.src i (p.bit i) := by
  unfold role Circuit.link
  rw [l.node_head _ hi]

lemma role_body (p) {i} (hi : i < l.bodyLen p.wire) :
    l.role (l.link p (50 + i)) = roleBody p.wire i := by
  unfold role Circuit.link
  rw [l.node_body _ hi]

lemma role_tail (p i) :
    l.role (l.link p (l.tailStart p.wire + i)) = l.roleTail p.wire.dst i := by
  rw [l.link_tail]
  rfl

end Layout

/-! ### Special links -/

def polarLink (g : Gate) (j : Fin 2) (b : Bool) : Link :=
  ⟨.head g (polar j), .head g (polar j + 1), b, 0⟩

def coeffLink (w : Wire) : Link := ⟨.body w 10, .body w 11, false, 0⟩
def opLink (w : Wire) : Link := ⟨.body w 20, .body w 21, false, 0⟩

def maskLink (t : Terminal) (j : ℕ) : Link := tailLink t (10 + j)

namespace Layout

variable (l : Layout)

def sensor (g : Gate) : Link := tailLink ⟨g, 1⟩ l.ampLen

theorem role_polarLink (g j b) :
    l.role (polarLink g j b) = .polarizer g j b := by
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl <;> rfl

theorem link_polar (p j) :
    l.link p (polar j) = polarLink p.wire.src j (p.alt j) := by
  have := polar_lt j
  unfold Circuit.link polarLink
  rw [p.bit_polar, l.node_head _ (by omega), l.node_head _ this]

theorem role_coeffLink (w) : l.role (coeffLink w) = .coeff w := rfl

theorem role_opLink (w) : l.role (opLink w) = .operation w := rfl

theorem role_maskLink {t j} (hj : j < l.count t) :
    l.role (maskLink t j) = .mask t j := by
  change l.roleTail t (10 + j) = _
  unfold roleTail
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

namespace Valid

variable {l} (h : l.Valid)
include h

theorem polarLink_mem {g} (hg : g ∈ l.emitters) (j b) :
    polarLink g j b ∈ l.links := by
  obtain ⟨w, hw, rfl⟩ := h.wired hg
  rw [← l.link_polar (p := ⟨w, fun _ => b⟩)]
  exact l.link_mem (l.mem_paths.mpr hw) ((polar_lt _).trans_le (l.len_ge _))

theorem link_coeff {p} (hp : p ∈ l.paths) : l.link p 60 = coeffLink p.wire := by
  have := h.body_ge (l.mem_paths.mp hp)
  exact Link.mk.injEq .. |>.mpr
    ⟨l.node_body _ (i := 10) (by omega), l.node_body _ (i := 11) (by omega),
      p.bit_far (by decide), rfl⟩

theorem link_op {p} (hp : p ∈ l.paths) : l.link p 70 = opLink p.wire := by
  have := h.body_ge (l.mem_paths.mp hp)
  exact Link.mk.injEq .. |>.mpr
    ⟨l.node_body _ (i := 20) (by omega), l.node_body _ (i := 21) (by omega),
      p.bit_far (by decide), rfl⟩

theorem coeffLink_mem {w} (hw : w ∈ l.wires) : coeffLink w ∈ l.links := by
  have := h.body_ge hw
  have hp : (⟨w, default⟩ : Route) ∈ l.paths := l.mem_paths.mpr hw
  rw [← h.link_coeff hp]
  exact l.link_mem hp (show _ < l.len w by unfold Circuit.len Circuit.tailStart; omega)

theorem opLink_mem {w} (hw : w ∈ l.wires) : opLink w ∈ l.links := by
  have := h.body_ge hw
  have hp : (⟨w, default⟩ : Route) ∈ l.paths := l.mem_paths.mpr hw
  rw [← h.link_op hp]
  exact l.link_mem hp (show _ < l.len w by unfold Circuit.len Circuit.tailStart; omega)

theorem maskLink_mem {t} (ht : t ∈ l.terms) {j} (hj : j < l.count t) :
    maskLink t j ∈ l.links :=
  h.tailLink_mem ht (by have := h.masks_fit ht; have := h.tail_ge ht; omega)

theorem sensor_mem {g} (hg : g ∈ l.gates) : l.sensor g ∈ l.links := by
  have ht : (⟨g, 1⟩ : Terminal) ∈ l.terms := l.mem_terms.mpr hg
  exact h.tailLink_mem ht (by have := h.tail_ge ht; omega)

theorem role_sensor {g} (hg : g ∈ l.gates) (hd : l.dark g) :
    l.role (l.sensor g) = .sensor g := by
  let t := Terminal.mk g 1
  have := h.masks_fit (t := t) (l.mem_terms.mpr hg)
  change l.roleTail t l.ampLen = _
  unfold roleTail
  have hs : l.sensed t := by simp [t, sensed, hd]
  rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hs⟩]

/-- Every non-clear link is the corresponding special link. -/
theorem role_spec {e} (he : e ∈ l.links) :
    match l.role e with
    | .clear => True
    | .polarizer g j b => g ∈ l.emitters ∧ e = polarLink g j b
    | .coeff w => w ∈ l.wires ∧ e = coeffLink w
    | .operation w => w ∈ l.wires ∧ e = opLink w
    | .mask t j => t ∈ l.terms ∧ j < l.count t ∧ e = maskLink t j
    | .sensor g => g ∈ l.gates ∧ l.dark g ∧ e = l.sensor g := by
  obtain ⟨p, hp, i, _, rfl⟩ := (l.mem_links_of_zero l.shortcuts_eq_zero).mp he
  have hw := l.mem_paths.mp hp
  rcases lt_or_ge i 50 with hi | hi
  · rw [l.role_head _ hi]
    unfold roleHead
    split_ifs
    · subst i
      exact ⟨h.src hw, by rw [l.link_polar, p.bit_polar]⟩
    · subst i
      exact ⟨h.src hw, by rw [l.link_polar, p.bit_polar]⟩
    exact trivial
  rcases lt_or_ge i (l.tailStart p.wire) with hj | hj
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [l.role_body _ (Nat.lt_of_add_lt_add_left hj)]
    unfold roleBody
    split_ifs
    · subst k; exact ⟨hw, h.link_coeff hp⟩
    · subst k; exact ⟨hw, h.link_op hp⟩
    exact trivial
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [l.role_tail, l.link_tail]
  have ht := h.dst hw
  unfold roleTail
  split_ifs
  · exact ⟨ht, by omega, by unfold maskLink; rw [Nat.add_sub_of_le (by omega)]⟩
  · next hm =>
      have : p.wire.dst.slot = 1 ∧ l.dark p.wire.dst.gate := by simpa [sensed] using hm.2
      exact ⟨l.mem_terms.mp ht, this.2, by unfold sensor; rw [hm.1, ← this.1]⟩
  exact trivial

end Valid
end Layout

/-! ### Voltages -/

structure Levels where
  a : ℝ
  aW : ℝ
  aG : ℝ

def Levels.target (v : Levels) (t : Terminal) : ℝ :=
  if t.gate.Emits then v.a else v.aW

structure Levels.Valid (v : Levels) : Prop where
  logic : v.a ≤ v.aG
  write : v.aW ≤ v.aG

theorem Levels.Valid.target_le {v : Levels} (h : v.Valid) (t : Terminal) :
    v.target t ≤ v.aG := by
  unfold Levels.target; split
  · exact h.logic
  · exact h.write

namespace Layout

variable (l : Layout) (v : Levels)

/-- Gain per amplifier bridge (tail nodes starting at index 1). -/
def dropPer (t : Terminal) := (v.aG - v.target t) / (l.ampLen : ℝ)

def voltage (t : Terminal) (i : ℕ) : ℝ :=
  v.aG - ↑(min l.ampLen i) * l.dropPer v t

/-- Voltage before bridge. -/
def before : Node → ℝ
  | .tail t i => l.voltage v t (i - 1)
  | _ => v.aG

/-- Voltage after bridge. -/
def after : Node → ℝ
  | .tail t i => l.voltage v t i
  | _ => v.aG

def gain (n : Node) : ℝ := l.before v n - l.after v n

lemma voltage_zero (t) : l.voltage v t 0 = v.aG := by simp [voltage]

private lemma voltage_node (w i) :
    l.before v (l.node w i) = l.voltage v w.dst (i - l.tailStart w - 1) ∧
    l.after v (l.node w i) = l.voltage v w.dst (i - l.tailStart w) := by
  rcases le_or_gt (l.tailStart w) i with hi | hi
  · rcases Nat.exists_eq_add_of_le hi with ⟨j, rfl⟩
    rw [Circuit.node_tail, Nat.add_sub_cancel_left]
    exact ⟨rfl, rfl⟩
  rw [Nat.sub_eq_zero_of_le hi.le, Nat.zero_sub, voltage_zero]
  unfold Circuit.node
  split
  · exact ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

lemma after_node (w i) :
    l.after v (l.node w i) = l.voltage v w.dst (i - l.tailStart w) := (l.voltage_node v w i).2

lemma before_node (w i) :
    l.before v (l.node w i) = l.voltage v w.dst (i - l.tailStart w - 1) :=
  (l.voltage_node v w i).1

lemma voltage_link {e} (he : e ∈ l.links) :
    l.after v e.src = l.before v e.dst := by
  obtain ⟨p, _, i, _, rfl⟩ := (l.mem_links_of_zero l.shortcuts_eq_zero).mp he
  rw [Circuit.link, after_node, before_node]
  congr 1
  omega

lemma gain_tail (t i) :
    l.gain v (.tail t i) = if 1 ≤ i ∧ i ≤ l.ampLen then l.dropPer v t else 0 := by
  change l.voltage v t (i - 1) - l.voltage v t i = _
  cases i with
  | zero => simp
  | succ i =>
    unfold voltage
    rw [Nat.add_sub_cancel]
    split
    · rw [min_eq_right (by omega), min_eq_right (by omega), Nat.cast_succ, add_mul,
          one_mul, ← sub_sub, sub_sub_cancel]
    · rw [min_eq_left (by omega), min_eq_left (by omega), sub_self]

lemma gain_cases (n) :
    l.gain v n = 0 ∨ l.gain v n = (v.aG - v.a) / l.ampLen ∨
      l.gain v n = (v.aG - v.aW) / l.ampLen := by
  cases n with
  | head | body => exact .inl (sub_self _)
  | tail t i =>
    rw [gain_tail]
    split
    · right; unfold dropPer Levels.target; split
      · left; rfl
      right; rfl
    exact .inl rfl

variable {v}

lemma voltage_antitone (hv : v.Valid) (t) : Antitone (l.voltage v t) := by
  intro i j hij
  have h : min l.ampLen i ≤ min l.ampLen j := by omega
  have hd : 0 ≤ l.dropPer v t :=
    div_nonneg (sub_nonneg.mpr (hv.target_le t)) (Nat.cast_nonneg _)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hd) _

lemma after_le (hv : v.Valid) (n) : l.after v n ≤ l.before v n := by
  cases n with
  | head | body => exact le_rfl
  | tail t i => exact l.voltage_antitone hv t (Nat.sub_le ..)

lemma gain_nonneg (hv : v.Valid) (n) : 0 ≤ l.gain v n :=
  sub_nonneg.mpr (l.after_le hv n)

lemma before_le (hv : v.Valid) (n) : l.before v n ≤ v.aG := by
  cases n with
  | head | body => exact le_rfl
  | tail t i =>
    rw [← l.voltage_zero v t]
    exact l.voltage_antitone hv t (Nat.zero_le _)

lemma after_reaches (hv : v.Valid) {x y} (h : l.Reaches x y) :
    l.after v y ≤ l.after v x := by
  obtain ⟨_, _, _, _, _, _, rfl, rfl⟩ := h
  rw [after_node, after_node]
  exact l.voltage_antitone hv _ (by omega)

lemma before_reaches (hv : v.Valid) {x y} (h : l.Reaches x y) :
    l.before v y ≤ l.before v x := by
  obtain ⟨_, _, _, _, _, _, rfl, rfl⟩ := h
  rw [before_node, before_node]
  exact l.voltage_antitone hv _ (by omega)

namespace Valid

variable {l} (h : l.Valid)
include h

lemma voltage_done (v : Levels) (t) {i} (hi : l.ampLen ≤ i) :
    l.voltage v t i = v.target t := by
  have hp : (l.ampLen : ℝ) ≠ 0 := (Nat.cast_pos.mpr h.amp_pos).ne'
  unfold voltage dropPer
  rw [min_eq_left hi, mul_div_cancel₀ _ hp, sub_sub_cancel]

lemma after_tip (v : Levels) {t} (ht : t ∈ l.terms) :
    l.after v (l.tip t) = v.target t := by
  have := h.tail_ge ht
  exact h.voltage_done v t (i := l.tailLen t - 1) (by omega)

lemma target_le (hv : v.Valid) (t i) : v.target t ≤ l.voltage v t i := by
  rw [← h.voltage_done v t (i := l.ampLen + i) (by omega)]
  exact l.voltage_antitone hv t (by omega)

lemma le_after (hv : v.Valid) (n) :
    min v.a v.aW ≤ l.after v n := by
  cases n with
  | head | body => exact (min_le_left ..).trans hv.logic
  | tail t i =>
    apply le_trans _ (h.target_le hv t i)
    unfold Levels.target; split
    · exact min_le_left ..
    exact min_le_right ..

end Valid
end Layout

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code
