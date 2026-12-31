module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Layout

/-!
# Slots on routes

Some indexing lemmas for polarizers, dark sensors, end caps.
Passages are numbered as in `Code.Circuit.span`; each
distinguished link occurs between slots `Left` and `Right`.
See Ci4 and Co2–3.

* `startSpan g` is the first span, common to all routes
  leaving gate `g`; `l.lastSpan t` the last, common to all arriving.
* `polarLeft g j b`, `polarRight g j b` bracket the `j`-th polarizer's
  bit `b` link on all routes from `g` using this bit. Indices:
  `polar j`, `polar j + 1`. Other spans don't depend on this bit.
* `l.sensorLeft g`, `l.sensorRight g` bracket the sensor on routes
  arriving at the dark terminal of gate `g`: indices
  `l.testSlot w`, `l.testSlot w + 1` on wire `w`.
* `polarizer_slot` etc.: positions characterize polarizer,
  coefficient and sensor links, on routes.

Correctness lemmas in `Layout` and `Layout.Valid`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code

set_option autoImplicit false
@[expose] public section
noncomputable section

open CPU

/-- Clear link after the indicated head node
(used internally, away from polar positions). -/
def headPlain (g : Gate) (i : ℕ) : Link :=
  ⟨.head g i, .head g (i+1), false, 0⟩

def startSpan (g : Gate) : Span :=
  ⟨.arm (.away g), .link (headPlain g 0) .unstable⟩

def polarLeft (g : Gate) (j : Fin 2) (b : Bool) : Span :=
  ⟨.link (headPlain g (polar j - 1)) .stable, .link (polarLink g j b) .unstable⟩

def polarRight (g : Gate) (j : Fin 2) (b : Bool) : Span :=
  ⟨.link (polarLink g j b) .stable, .link (headPlain g (polar j + 1)) .unstable⟩

theorem Route.bit_off (p : Route) {i} (hne : ∀ j, i ≠ polar j) :
    p.bit i = false := by
  unfold bit
  exact decide_eq_false fun ⟨j, h, _⟩ => hne j h.symm

namespace Layout
variable (l : Layout)

/-- Tail test slot. The outgoing link is a sensor iff the destination is sensed. -/
def testSlot (w : Wire) : ℕ :=
  l.tailStart w + l.ampLen

def sensorLeft (g : Gate) : Span :=
  ⟨.link (tailLink ⟨g, 1⟩ (l.ampLen - 1)) .stable, .link (l.sensor g) .unstable⟩

def sensorRight (g : Gate) : Span :=
  ⟨.link (l.sensor g) .stable, .link (tailLink ⟨g, 1⟩ (l.ampLen + 1)) .unstable⟩

def lastSpan (t : Terminal) : Span :=
  ⟨.link (tailLink t (l.tailLen t - 2)) .stable, .arm (.into t)⟩

private theorem eq_span {p q : Span} (h : p.src = q.src) (h' : p.dst = q.dst) : p = q := by
  cases p
  cases q
  exact Span.mk.injEq .. |>.mpr ⟨h, h'⟩

theorem link_headPlain (p) {i} (hi : i+1 < 50) (hne : ∀ j, i ≠ polar j) :
    l.link p i = headPlain p.wire.src i := by
  unfold Circuit.link
  rw [p.bit_off hne, l.node_head _ (Nat.lt_of_succ_lt hi), l.node_head _ hi]
  rfl

theorem span_start (p) :
    l.span p 0 = startSpan p.wire.src := by
  refine eq_span rfl ?_
  have := l.len_ge p.wire
  rw [l.span_dst p _ (by omega), l.link_headPlain _ (by decide) (by decide)]
  rfl

theorem span_polarLeft (p j) :
    l.span p (polar j) = polarLeft p.wire.src j (p.alt j) := by
  have := polar_lt j
  have := l.len_ge p.wire
  apply eq_span
  · have hp : polar j ≠ 0 := by unfold polar; omega
    dsimp only [Circuit.span]
    rw [ite_eq_right hp, l.link_headPlain _ (by omega) (by intro k; unfold polar; omega)]
    rfl
  · rw [l.span_dst _ _ (by omega), l.link_polar]
    rfl

theorem span_polarRight (p j) :
    l.span p (polar j + 1) = polarRight p.wire.src j (p.alt j) := by
  have : polar j + 2 < 50 := by unfold polar; omega
  have := l.len_ge p.wire
  apply eq_span
  · rw [l.span_src_succ, l.link_polar]; rfl
  · rw [l.span_dst _ _ (by omega), l.link_headPlain _ (by omega) (by intro k; unfold polar; omega)]
    rfl

theorem link_congr {p q : Route} (hw : p.wire = q.wire)
    (i) (hoff : ∀ j, i = polar j → p.alt j = q.alt j) :
    l.link p i = l.link q i := by
  unfold Circuit.link
  obtain h | h := em (∃ j, i = polar j)
  · obtain ⟨j, rfl⟩ := h
    rw [hw, p.bit_polar, q.bit_polar, hoff _ rfl]
  · rw [hw, p.bit_off (not_exists.mp h), q.bit_off (not_exists.mp h)]

theorem span_congr {p q : Route} (hw : p.wire = q.wire)
    (i) (hoff : ∀ j, i = polar j ∨ i = polar j + 1 → p.alt j = q.alt j) :
    l.span p i = l.span q i := by
  apply eq_span
  · cases i with
    | zero => rw [l.span_src_zero, l.span_src_zero, hw]
    | succ i =>
      rw [l.span_src_succ, l.span_src_succ,
        l.link_congr hw _ (fun j h => hoff j (.inr (congrArg Nat.succ h)))]
  · dsimp only [Circuit.span]
    rw [hw, l.link_congr hw _ (fun j h => hoff j (.inl h))]

theorem link_sensor {p : Route} {g}
    (hdst : p.wire.dst = ⟨g, 1⟩) :
    l.link p (l.testSlot p.wire) = l.sensor g := by
  rw [testSlot, l.link_tail, hdst]; rfl

theorem of_sensed {t} (ht : l.sensed t) :
    t = ⟨t.gate, 1⟩ ∧ l.dark t.gate := by
  obtain ⟨hs, hd⟩ : t.slot = 1 ∧ l.dark t.gate := by simpa only [sensed, Bool.and_eq_true,
    beq_iff_eq] using ht
  exact ⟨by rw [← hs], hd⟩

namespace Valid
variable {l} (h : l.Valid)
include h

theorem testSlot_bounds {w} (hw : w ∈ l.wires) :
    70 < l.testSlot w ∧ l.testSlot w + 2 < l.len w := by
  have := h.body_ge hw
  have := h.tail_ge (h.dst hw)
  unfold testSlot Circuit.len Circuit.tailStart
  omega

theorem span_sensorLeft {p} (hp : p ∈ l.paths)
    {g} (hdst : p.wire.dst = ⟨g, 1⟩) :
    l.span p (l.testSlot p.wire) = l.sensorLeft g := by
  have := h.testSlot_bounds (l.mem_paths.mp hp)
  apply eq_span
  · have he : l.testSlot p.wire = l.tailStart p.wire + (l.ampLen - 1) + 1 := by
      rw [Nat.add_assoc, Nat.sub_add_cancel h.amp_pos]; rfl
    rw [he, l.span_src_succ, l.link_tail, hdst]; rfl
  · rw [l.span_dst _ _ (by omega), l.link_sensor hdst]; rfl

theorem span_sensorRight {p} (hp : p ∈ l.paths)
    {g} (hdst : p.wire.dst = ⟨g, 1⟩) :
    l.span p (l.testSlot p.wire + 1) = l.sensorRight g := by
  apply eq_span
  · rw [l.span_src_succ, l.link_sensor hdst]; rfl
  · rw [l.span_dst _ _ (h.testSlot_bounds (l.mem_paths.mp hp)).2,
      testSlot, Nat.add_assoc, l.link_tail, hdst]
    rfl

theorem span_last {p} (hp : p ∈ l.paths) :
    l.span p (l.len p.wire - 1) = l.lastSpan p.wire.dst := by
  refine eq_span ?_ (l.span_dst_last _)
  have he : l.len p.wire - 1 = l.tailStart p.wire + (l.tailLen p.wire.dst - 2) + 1 := by
    have := h.tail_ge (h.dst (l.mem_paths.mp hp))
    unfold Circuit.len
    omega
  rw [he, l.span_src_succ, l.link_tail]; rfl

theorem start_ok {g} (hg : g ∈ l.emitters) :
    (startSpan g).Ok l.toCircuit := by
  obtain ⟨w, hw, rfl⟩ := h.wired hg
  rw [← l.span_start (p := ⟨w, default⟩)]
  exact h.span_ok (l.mem_paths.mpr hw) (l.len_pos _)

theorem polarLeft_ok {g} (hg : g ∈ l.emitters) (j b) :
    (polarLeft g j b).Ok l.toCircuit := by
  obtain ⟨w, hw, rfl⟩ := h.wired hg
  rw [← l.span_polarLeft (p := ⟨w, fun _ => b⟩)]
  exact h.span_ok (l.mem_paths.mpr hw)
    ((Nat.lt_of_succ_lt (polar_lt j)).trans_le (l.len_ge _))

theorem polarRight_ok {g} (hg : g ∈ l.emitters) (j b) :
    (polarRight g j b).Ok l.toCircuit := by
  obtain ⟨w, hw, rfl⟩ := h.wired hg
  rw [← l.span_polarRight (p := ⟨w, fun _ => b⟩)]
  exact h.span_ok (l.mem_paths.mpr hw) ((polar_lt j).trans_le (l.len_ge _))

theorem sensorLeft_ok {g} (hg : g ∈ l.gates) :
    (l.sensorLeft g).Ok l.toCircuit := by
  obtain ⟨w, hw, hd⟩ := h.fed (t := ⟨g, 1⟩) (l.mem_terms.mpr hg)
  have hp : (⟨w, default⟩ : Route) ∈ l.paths := l.mem_paths.mpr hw
  rw [← h.span_sensorLeft hp hd]
  exact h.span_ok hp (lt_trans (Nat.lt_add_of_pos_right (by decide))
    (h.testSlot_bounds hw).2)

theorem sensorRight_ok {g} (hg : g ∈ l.gates) :
    (l.sensorRight g).Ok l.toCircuit := by
  obtain ⟨w, hw, hd⟩ := h.fed (t := ⟨g, 1⟩) (l.mem_terms.mpr hg)
  have hp : (⟨w, default⟩ : Route) ∈ l.paths := l.mem_paths.mpr hw
  rw [← h.span_sensorRight hp hd]
  exact h.span_ok hp (Nat.lt_of_succ_lt (h.testSlot_bounds hw).2)

theorem last_ok {t} (ht : t ∈ l.terms) :
    (l.lastSpan t).Ok l.toCircuit := by
  obtain ⟨w, hw, rfl⟩ := h.fed ht
  have hp : (⟨w, default⟩ : Route) ∈ l.paths := l.mem_paths.mpr hw
  rw [← h.span_last hp]
  exact h.span_ok hp (Nat.sub_lt (l.len_pos _) Nat.zero_lt_one)

variable {p : Route} (hp : p ∈ l.paths) {i : ℕ} (hi : i + 1 < l.len p.wire)
include hp hi

theorem polarizer_slot {g j b} :
    l.role (l.link p i) = .polarizer g j b ↔
      i = polar j ∧ p.wire.src = g ∧ p.alt j = b := by
  constructor
  · intro hr
    have hs := h.role_spec (l.link_mem hp hi)
    rw [hr] at hs
    have he : _ = polarLink g j b := hs.2
    obtain ⟨rfl, _, rfl⟩ := l.node_eq_head.mp (congrArg Link.src he)
    exact ⟨rfl, rfl, (p.bit_polar _).symm.trans (congrArg Link.bit he)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [l.link_polar, l.role_polarLink]

theorem coeff_slot {w} :
    l.role (l.link p i) = .coeff w ↔ i = 60 ∧ p.wire = w := by
  constructor
  · intro hr
    have hs := h.role_spec (l.link_mem hp hi)
    rw [hr] at hs
    have he : _ = coeffLink w := hs.2
    obtain ⟨rfl, _, rfl⟩ := l.node_eq_body.mp (congrArg Link.src he)
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rw [h.link_coeff hp, l.role_coeffLink]

theorem sensor_slot {g} :
    l.role (l.link p i) = .sensor g ↔
      i = l.testSlot p.wire ∧ l.sensed p.wire.dst ∧ p.wire.dst.gate = g := by
  constructor
  · intro hr
    have hs := h.role_spec (l.link_mem hp hi)
    rw [hr] at hs
    have he : _ = l.sensor g := hs.2.2
    obtain ⟨ht, rfl⟩ := l.node_eq_tail.mp (congrArg Link.src he)
    refine ⟨rfl, ?_⟩
    rw [ht]
    simpa [sensed] using hs.2.1
  · rintro ⟨rfl, hd, rfl⟩
    obtain ⟨he, hd⟩ := l.of_sensed hd
    have ht := h.dst (l.mem_paths.mp hp)
    rw [l.link_sensor he, h.role_sensor (l.mem_terms.mp ht) hd]

end Valid
end Layout

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code
