module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCkMarker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCalClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeSchedule

/-!
# Chamber signal maps

Pricing and packet rules for the actual maps, **including unscheduled
copies** of gate events. A separate API describes their precise action
on the schedule in terms of wires and passages.

Cf. Ck1–4, Ck9.1, Cn3.1; Vd2.3, Ve3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param Code Cal
open Ribbons (mark)

@[upar_def] def mapFee : Hy ℝ := giant 1187

variable [Built] [Device] [Annual] [Schedule] [Ribbons] [Drum]

/-- Input value budget at a logic stamp. We may use different prices
for each arm: what matters for the output estimate is the sum. -/
def Grant [Scale] (d : Hy ℝ) (E : Hy Terms) (g : Hy Gate) (i : Hy ℤ) : Prop :=
  ∃ c : Hy (Fin 4 → ℝ), (∀ j : Fin 4, Std YY (c j)) ∧ Ev (d ≤ ∑ j, c j) ∧
    ∀ (j : Fin 4) (x : Hy (V 4)), InCh x → Mic (0.5 * σ0) (mark g i) x →
      ‖E j x‖ ≲[sub] hh ^ c j

/-- Band condition on a *single* arm. Includes position and angle
constraints safe for insertion of root-side cutoffs. Signals are unsigned. -/
def Lit [Scale] (g : Hy Gate) (i : Hy ℤ) (j : Fin 4) (f : Hy CFld) : Prop :=
  ∀ (b : Hy Beam), Mic (0.5 * σ0) (mark g i) b.x →
    ∀ p : Hy ℝ, Std YY p → Narrow f b p →
      Mic σ0 (mark g i) b.x ∧
      ‖gateH g i • b.k - (inFace g i j).stamp.k‖ ≲[sub] hh ^ e ∧
      dirErr b.k (inFace g i j).stamp.k ≲[sub] hh ^ (0.20 * σ0)

/-- A signal at price d, with localization. For writing marks we also get
envelope and angle bonuses even without the input band condition. -/
structure Receipt (s : Shelf) (d : Hy ℝ) (Y : Hy Terms) : Prop where
  ball : SignalBall d Y

  support [Scale] (j : Fin 4) {x : Hy (V 4)} :
    InCh x → Ev (Y j x ≠ 0) →
      ∃ (g : Hy Gate) (i : Hy ℤ), StampOn s g i ∧ Mic σ0 (mark g i) x

  near [Scale] {g : Hy Gate} {i : Hy ℤ} (j : Fin 4) {x : Hy (V 4)} :
    Stamp g i → Mic 0 (mark g i) x → Ev (Y j x ≠ 0) → Mic σ0 (mark g i) x

  env [Scale] {g : Hy Gate} {i : Hy ℤ} (j : Fin 4) {x : Hy (V 4)} {t : Hy ℝ} :
    s = .write → StampOn .write g i → Mic 0 (mark g i) x →
    EnvTag j ((inFace g i j).phase x) t →
    ‖Y j x‖ ≲[sub] hh ^ (d + t)

  tail [Scale] {g : Hy Gate} {i : Hy ℤ} (j : Fin 4) {x : Hy (V 4)} :
    s = .write → StampOn .write g i → Mic 0 (mark g i) x → j ≠ 0 →
    hh ^ (0.69 * δ) ≺[sub] |(inFace g i j).phase x| →
    ‖Y j x‖ ≲[sub] hh ^ (d + 0.001 * (S : ℝ))

  align [Scale] {g : Hy Gate} {i : Hy ℤ} (j : Fin 4) {b : Hy Beam} {p : Hy ℝ} :
    s = .write → StampOn .write g i → Mic 0 (mark g i) b.x →
    Std YY p → Ev (p < d + 0.001 * (S : ℝ)) → Narrow (Y j) b p →
    dirErr b.k ((inFace g i j).slope b.x) ≲[sub] hh ^ (0.2 : ℝ)

/-- Coarse rules for the chamber maps. -/
class MapAPI [Quartic] [Signals] : Prop where
  out_linear :
    Ev (∀ n s, ∃ m : MultilinearMap ℝ (fun _ : Fin 4 => CFld) Terms, qOut n s = m)
  sched_linear :
    Ev (∀ n s, ∃ m : MultilinearMap ℝ (fun _ : Fin 4 => CFld) Terms, qSched n s = m)
  write_linear : Ev (∀ n, ∃ m : MultilinearMap ℝ (fun _ : Fin 4 => CFld) Fld, writing n = m)

  out_path [Scale] (s : Shelf) {c p : Hy ℝ} {n : Hy (ℝ → Fld)} {E : Hy (ℝ → Terms)} :
    Alive c → Std YY p →
    (∀ t : Hy ℝ, Lim t → ValidN (n t) ∧ SignalBall p (E t)) →
    ChPath c n → SignalPath c E →
    SignalPath c (fun t => qOut (n t) s (E t))

  sched_path [Scale] (s : Shelf) {c p : Hy ℝ} {n : Hy (ℝ → Fld)} {E : Hy (ℝ → Terms)} :
    Alive c → Std YY p →
    (∀ t : Hy ℝ, Lim t → ValidN (n t) ∧ SignalBall p (E t)) →
    ChPath c n → SignalPath c E →
    SignalPath c (fun t => qSched (n t) s (E t))

  write_path [Scale] {c p : Hy ℝ} {n : Hy (ℝ → Fld)} {E : Hy (ℝ → Terms)} :
    Alive c → Std YY p →
    (∀ t : Hy ℝ, Lim t → ValidN (n t) ∧ SignalBall p (E t)) →
    ChPath c n → SignalPath c E →
    ChPath c (fun t => writing (n t) (E t))

  out (s : Shelf) {p d : Hy ℝ} {n : Hy Fld} {E : Hy Terms} :
    ValidN n → Std YY p → SignalBall p E → Std YY d →
    (∀ [Scale] (g : Hy Gate) (i : Hy ℤ),
      StampOn .logic g i → Grant d E g i) →
    Receipt s (d - mapFee) (qOut n s E)

  sched (s : Shelf) {p d : Hy ℝ} {n : Hy Fld} {E : Hy Terms} :
    ValidN n → Std YY p → SignalBall p E → Std YY d →
    (∀ [Scale] (g : Hy Gate) (i : Hy ℤ),
      StampOn .logic g i → Ev (emit g i ≠ none) → Grant d E g i) →
    Receipt s (d - mapFee) (qSched n s E)

  off (s : Shelf) {p d : Hy ℝ} {n : Hy Fld} {E : Hy Terms} :
    ValidN n → Std YY p → SignalBall p E → Std YY d →
    (∀ [Scale] (g : Hy Gate) (i : Hy ℤ),
      StampOn .logic g i → Ev (emit g i = none) → Grant d E g i) →
    Receipt s (d - mapFee) (qOut n s E - qSched n s E)

  /-- Taking just one lit input per enabled send forces all outputs lit. -/
  lit [Scale] (s : Shelf) {p : Hy ℝ} {n : Hy Fld} {E : Hy Terms} :
    ValidN n → Std YY p → SignalBall p E →
    (∀ (g : Hy Gate) (i : Hy ℤ), StampOn .logic g i → Ev (emit g i ≠ none) →
      ∃ j : Fin 4, Lit g i j (E j)) →
    ∀ (g : Hy Gate) (i : Hy ℤ), StampOn s g i →
      ∀ j : Fin 4, Lit g i j (qSched n s E j)

  write {p : Hy ℝ} {n : Hy Fld} {Y : Hy Terms} :
    ValidN n → Std YY p → SignalBall p Y →
    Ch 1 (4 * (aW + p) - mapFee) (writing n Y)

  /-- On actual receipts in replay the write cutoffs are nearly invisible. -/
  play [Scale] {p : Hy ℝ} {n : Hy Fld} {E : Hy Terms} {x : Hy (V 4)} :
    ValidN n → Std YY p → SignalBall p E → InCh x →
    let Y : Hy Terms := qOut n .write E
    (∀ (g : Hy Gate) (i : Hy ℤ), StampOn .write g i → Mic 0 (mark g i) x →
      ‖writing n Y x - gateH g i ^ (4 * aW) • twiceReal (qRoot n (orient Y)) x‖ ≺[powb] 1) ∧
    (‖writing n Y x‖ ≺[powb] 1 ∨
      ∃ (g : Hy Gate) (i : Hy ℤ), StampOn .write g i ∧ Mic σ0 (mark g i) x)

/-! ### Everywhere paying at the same price -/

section

omit [Built] [Annual] [Schedule] [Drum]

theorem Grant.mk [Scale] {d : Hy ℝ} {E : Hy Terms} {g : Hy Gate} {i : Hy ℤ}
    (c : Hy (Fin 4 → ℝ)) (hc : ∀ j : Fin 4, Std YY (c j))
    (hs : Ev (d ≤ ∑ j, c j))
    (h : ∀ (j : Fin 4) (x : Hy (V 4)), InCh x → Mic (0.5 * σ0) (mark g i) x →
      ‖E j x‖ ≲[sub] hh ^ c j) :
    Grant d E g i :=
  ⟨c, hc, hs, h⟩

theorem SignalBall.grant [Scale] {d : Hy ℝ} {E : Hy Terms} (h : SignalBall d E)
    (hd : Std YY d) (g : Hy Gate) (i : Hy ℤ) :
    Grant (4 * d) E g i := by
  apply Grant.mk (fun _ => d) (fun _ => hd) (.of_forall (by simp))
  intro j x hx _
  have hb := ((h j).2.now x hx 0 (.const 0)).2 0 (.of_forall le_rfl)
  simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, zero_mul, sub_zero] using hb

end

namespace MapAPI

variable [Quartic] [Signals] [MapAPI] (s : Shelf) {p : Hy ℝ} {n : Hy Fld} {E : Hy Terms}

theorem out_ball (hn : ValidN n) (hp : Std YY p) (h : SignalBall p E) :
    Receipt s (4 * p - mapFee) (qOut n s E) :=
  out s hn hp h (hp.map (4 * ·)) (fun g i _ => h.grant hp g i)

theorem sched_ball (hn : ValidN n) (hp : Std YY p) (h : SignalBall p E) :
    Receipt s (4 * p - mapFee) (qSched n s E) :=
  sched s hn hp h (hp.map (4 * ·)) (fun g i _ _ => h.grant hp g i)

end MapAPI

/-! ## Extraction/reinsertion rules at PDE level -/

class Touch where
  /-- Sample physical field into normalized signals. -/
  sample : Hy (Shelf → Fld → Terms)
  /-- Insert signal at physical normalization through slightly wider clamps. -/
  widen : Hy (Shelf → Terms → Terms)
  /-- Clamp and extract at logic out-faces. -/
  flare : Hy (CFld → CFld)

open Touch
variable [Touch]

def pullBackSignal : Hy (Shelf → Fld → Terms) := fun s P => widen s (sample s P)

def debris : Hy (Shelf → Fld → Fld) :=
  fun s P => P - ∑ j, twiceReal (pullBackSignal s P j)

def hail [Quartic] : Hy (Fld → Terms → Fld) :=
  fun n E => twiceReal (flare (qRoot n (orient (widen .logic E))))

@[upar_def] def Shelf.price : Hy (Shelf → ℝ) :=
  fun s => if s = .logic then a else aW

@[upar_def] def touchFee : Hy ℝ := giant 1185

/-- Bridge between signal maps and clamps used in the PDE solver. The sampled
value of a slot can contribute only in its specified positive cone.
Composing insertion with sampling recovers every sufficiently hot component. -/
class TouchAPI [Quartic] [Signals] [GreenOps] : Prop where
  out : Ev (∀ n s E, qOut n s E = sample s (restrictG (green n) (hail n E)))
  write : Ev (∀ n Y, writing n Y = twiceReal (qRoot n (orient (widen .write Y))))

  sample_linear : Ev (∀ s, IsLinearMap ℝ (sample s))
  widen_linear : Ev (∀ s, IsLinearMap ℝ (widen s))
  flare_linear : Ev (IsLinearMap ℝ flare)
  widen_slot : Ev (∀ s (E E' : Terms) j, E j = E' j → widen s E j = widen s E' j)

  sample_cost (s : Shelf) {F : Hy Fld} {p : Hy ℝ} :
    Std YY p → Ch 1 p F →
    SignalBall (p - touchFee - Shelf.price s) (sample s F)

  sample_path [Scale] (s : Shelf) {F : Hy (ℝ → Fld)} {c p : Hy ℝ} :
    Alive c → Std YY p → (∀ t : Hy ℝ, Lim t → Ch 1 p (F t)) →
    ChPath c F → SignalPath c (fun t => sample s (F t))

  sample_wf [Scale] (s : Shelf) {F : Hy Fld} (j : Fin 4) {b : Hy Beam} {p d : Hy ℝ} :
    InCh b.x → Std YY p → Ch 1 p F →
    Std YY d → Narrow (sample s F j) b d →
    Narrow (toCFld F) b (d + touchFee + Shelf.price s) ∧
      ∃ (g : Hy Gate) (i : Hy ℤ), StampOn s g i ∧ Matches (inFace g i j) b

  widen_cost (s : Shelf) {F : Hy Terms} {p : Hy ℝ} :
    Std YY p → SignalBall p F →
    SignalBall (p - touchFee + Shelf.price s) (widen s F)

  widen_path [Scale] (s : Shelf) {F : Hy (ℝ → Terms)} {c p : Hy ℝ} :
    Alive c → Std YY p → (∀ t : Hy ℝ, Lim t → SignalBall p (F t)) →
    SignalPath c F → SignalPath c (fun t => widen s (F t))

  widen_wf [Scale] (s : Shelf) {F : Hy Terms} (j : Fin 4) {b : Hy Beam} {p d : Hy ℝ} :
    InCh b.x → Std YY p → SignalBall p F →
    Std YY d → Narrow (widen s F j) b d →
    Narrow (F j) b (d + touchFee - Shelf.price s) ∧
      ∃ (g : Hy Gate) (i : Hy ℤ), StampOn s g i ∧ Matches (inFace g i j) b

  flare_cost {F : Hy CFld} {p : Hy ℝ} :
    Std YY p → Ch 1 p F →
    Ch 1 (p - touchFee) (flare F)

  flare_path [Scale] {F : Hy (ℝ → CFld)} {c p : Hy ℝ} :
    Alive c → Std YY p → (∀ t : Hy ℝ, Lim t → Ch 1 p (F t)) →
    ChPath c F → ChPath c (fun t => flare (F t))

  flare_wf [Scale] {F : Hy CFld} {b : Hy Beam} {p d : Hy ℝ} :
    InCh b.x → Std YY p → Ch 1 p F →
    Std YY d → Narrow (flare F) b d →
    Narrow F b (d + touchFee) ∧
      ∃ (g : Hy Gate) (i : Hy ℤ), StampOn .logic g i ∧ Matches (outFace g i) b

  debris_hot [Scale] (s : Shelf) {F : Hy Fld} {g : Hy Gate} {i : Hy ℤ} (j : Fin 4)
      {b : Hy Beam} {p d : Hy ℝ} :
    InCh b.x → Std YY p → Ch 1 p F →
    StampOn s g i → Hot (inFace g i j) b →
    Std YY d → ¬ Narrow (toCFld (debris s F)) b d

  flare_hot [Scale] {F : Hy CFld} {g : Hy Gate} {i : Hy ℤ}
      {b : Hy Beam} {p d : Hy ℝ} :
    InCh b.x → Std YY p → Ch 1 p F →
    StampOn .logic g i → Hot (outFace g i) b →
    Std YY d → ¬ Narrow (F - flare F) b d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
