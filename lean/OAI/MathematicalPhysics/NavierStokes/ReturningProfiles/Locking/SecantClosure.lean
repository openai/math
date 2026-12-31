module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Launch
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Prism.Output
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Relay.Output
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantSensitivity

/-!
# Closing the slot bill

Construct a challenge from a row triple. The one missing price
is that of the issue-to-Main wall wire. Use improvement on that
wire, including in challenges at inflated prices. The baseline
wall warranties let us start even though we only have improvement
in a *small* price regime.

On the resulting challenges we can use all the packet, message and
snapshot warranties.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField StableCascade.RegularStages StableCascade.Budget
  StableCascade.Calendar StableCascade.Mesh StableCascade.PhysicalCascade
open scoped Analysis.VectorCalculus.FastVector FastCol Fast Arrow.RawVS FastPort

/-!
## Passing a bill from/to a port

Packing messages as histories does not lose anything on either
secant or defect.
-/

section

variable [Scale] [Params] [StableCascade.Calendar]
variable {i : ℕ} {P : Sec} {M : ℝ}

namespace Sec.Bill

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : StableCascade.Mesh.Knot i}

theorem letter {x : Fork → Letter E j} :
    P.Bill M x ↔ P.Bill M (fun b => (x b).val) :=
  ⟨fun h => ⟨h.diff, h.defect⟩, fun h => ⟨h.diff, h.defect⟩⟩

theorem pressed {x : Fork → E} (hm : 0 ≤ M) (h : Positive i j → P.Bill M x) :
    P.Bill M (fun b => press j (x b)) := by
  apply letter.mpr
  by_cases hj : Positive i j
  · exact (h hj).congr fun _ => val_press hj _
  · exact ((const 0).weaken hm).congr fun _ => Letter.vanishes _ hj

theorem received {x : Fork → edge → Line E i} (hm : 0 ≤ M)
    (h : ∀ a j, P.Bill M (fun b => x b a j)) :
    P.Bill M (fun b => recv (x b)) := by
  refine cad fun t => ?_
  rcases time_cases i (width + 1) t with ⟨a, j, ht⟩ | ht
  · exact (letter.mp (h a j)).congr fun _ => recv_eq _ ht
  · exact ((const 0).weaken hm).congr fun _ => (recv_held _).support _ ht

end

variable [StableCascade.Width]

theorem posted {K J : Fork → edge → StableCascade.Mesh.Knot i → StableCascade.FrameRegistration.HighJet}
    {D W : Fork → edge → StableCascade.Mesh.Knot i → ℝ} {B : Fork → Packet i}
    (hK : ∀ a (j : StableCascade.Mesh.Knot i), Positive i j → P.Bill M (fun b => K b a j))
    (hJ : ∀ a (j : StableCascade.Mesh.Knot i), Positive i j → P.Bill M (fun b => J b a j))
    (hD : ∀ a (j : StableCascade.Mesh.Knot i), Positive i j → P.Bill M (fun b => D b a j))
    (hW : ∀ a (j : StableCascade.Mesh.Knot i), Positive i j → P.Bill M (fun b => W b a j))
    (hB : P.Bill M B) :
    P.Bill M (fun b => Port.post (K b) (J b) (D b) (W b) (B b)) := by
  have hm := hB.nonneg
  refine prod (pi fun a => pi fun j => ?_) (prod (pi fun a => pi fun j => ?_) hB)
  · exact pressed hm (hK a j)
  · exact prod (pressed hm (hJ a j)) (prod (pressed hm (hD a j)) (pressed hm (hW a j)))

theorem inbox {z : Fork → StableCascade.Mesh.Port i} (h : P.Bill M z) :
    P.Bill M (fun b => recv (z b).Ks) ∧ P.Bill M (fun b => recv (z b).Js) ∧
    P.Bill M (fun b => recv (z b).Ds) ∧ P.Bill M (fun b => recv (z b).Ws) := by
  have hk a j := (h.fst.dim a).dim j
  have hj a j := (h.snd.fst.dim a).dim j
  have hm := h.nonneg
  exact ⟨received hm hk, received hm (fun a j => (hj a j).fst),
    received hm (fun a j => (hj a j).snd.fst), received hm (fun a j => (hj a j).snd.snd)⟩

end Sec.Bill
end

/-!
## Improvement with the prices inflated to cover a wire

Suppose that, allowing a scale on one wire, we have improvement for
all applicable prices. We can then pay the wire at the target
price: challenge at **inflated** prices that already cover it;
improvement rules out any inflation.
-/

namespace Sec

theorem bootstrap {E : Type*} [SeminormedAddCommGroup E] [SMul ℝ E]
    {x : Fork → E} {R M : ℝ} {P : Sec}
    (hp : P.Small R) (hm : 0 < M) (hR : R ≤ 1)
    (hc : ∀ l, ‖chg l x‖ ≤ R * M)
    (hd : ‖bend P.t x‖ ≤ R * M ^ 2)
    (improve : ∀ Q : Sec, P.Relax 1 Q 1 → Q.Small R →
      (Q.scale M hm).Bill 1 x → (Q.scale M hm).Bill (1 / 2) x) :
    (P.scale M hm).Bill 1 x := by
  let u l := ‖chg l x‖ / M
  let v := ‖bend P.t x‖ / M ^ 2
  -- Try raising both change prices and then adjusting the defect
  -- price, respecting also the quadratic conditions.
  have hsq := pow_pos hm 2
  let c l := max (P.cost l) (u l)
  let d₀ := max P.d (max (c .fst ^ 2) (P.t * c .snd ^ 2))
  let Q : Sec :=
    { P with
      cost := c
      d := max d₀ v
      cost_pos := fun _ => lt_max_of_lt_left (P.cost_pos _)
      sq_fst := le_max_of_le_left (le_max_of_le_right (le_max_left ..))
      sq_snd := le_max_of_le_left (le_max_of_le_right (le_max_right ..)) }
  have step : (Q.scale M hm).Bill (1 / 2) x := by
    apply improve
    · refine ⟨rfl, ?_, ?_⟩ <;> simp only [mul_one]
      · exact fun _ => le_max_left ..
      · exact le_max_of_le_left (le_max_left ..)
    · have small l : Q.cost l ≤ R :=
        max_le (hp.cost _) ((div_le_iff₀ hm).mpr (hc _))
      have sq l : c l ^ 2 ≤ R := by
        rw [pow_two]
        exact (mul_le_of_le_one_left (Q.cost_pos _).le ((small l).trans hR)).trans (small l)
      exact ⟨small, max_le
        (max_le hp.d (max_le (sq _) ((mul_le_of_le_one_left (sq_nonneg _) P.t_le).trans (sq _))))
        ((div_le_iff₀ hsq).mpr hd)⟩
    · constructor <;> simp only [scale, mul_one]
      · exact fun _ => (div_le_iff₀ hm).mp (le_max_right ..)
      · exact (div_le_iff₀ hsq).mp (le_max_right ..)
  have chg_eq (l) : c l = P.cost l := by
    have hu : u l < Q.cost l :=
      (div_lt_iff₀ hm).mpr ((step.diff l).trans_lt
        (mul_lt_of_lt_one_right ((Q.scale M hm).cost_pos _) (by norm_num)))
    exact (max_choice ..).resolve_right hu.ne'
  have bend_eq : Q.d = P.d := by
    have hv : v < Q.d :=
      (div_lt_iff₀ hsq).mpr (step.defect.trans_lt
        (mul_lt_of_lt_one_right (Q.scale M hm).d_pos (by norm_num)))
    have qd : Q.d = d₀ := (max_choice ..).resolve_right hv.ne'
    rw [qd]
    simp only [d₀, chg_eq]
    exact max_eq_left (max_le P.sq_fst P.sq_snd)
  have same : Q = P := Sec.ext rfl (funext chg_eq) bend_eq
  rw [← same]
  exact step.relax (.mono (by norm_num))

end Sec

/-! ## Closing the wall and passing to rows -/

namespace Closure

variable [Scale] [p : Params] {i : ℕ}

section
wvariable OpenPlay.Recipe

open scoped FastTide

theorem diameter (s s' : SlotSession.Session i) :
    ‖Intake.wall s - Intake.wall s'‖ ≤ 2 * scalePower laterBudget i := by
  have radius (s : SlotSession.Session i) :
      ‖Intake.wall s - (ocean (Anchor.tape i)).2.2.2‖ ≤ scalePower laterBudget i :=
    (Timeline.wall.compare ..).mpr fun t =>
      (le_max_right ..).trans ((le_max_right ..).trans (intake_room s t).later)
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (radius _) ((norm_sub_rev ..).trans_le (radius _)))

end

variable {P : Sec}

section
wvariable Intake.Charged Post

/-- The wall tie at knots passes secant bills backwards exactly. -/
theorem wall_recv {s : Fork → SlotSession.Session i}
    (fed : ∀ b, Fed i (wallAt (Intake.wall (s b))) (wallAt (Post.wall (s b))))
    {M} (h : P.Bill M (fun b => Post.wall (s b))) :
    P.Bill M (fun b => Intake.wall (s b)) := by
  have at_time t : P.Bill M (fun b => wallAt (Intake.wall (s b)) t) := by
    rcases year_cases i t with ⟨j, hj⟩ | ht
    · have hj' : P.Bill M (fun b => wallAt (Post.wall (s b)) (time i 0 j)) :=
        .prod (h.fst.time _) (h.snd.time _)
      exact hj'.congr fun _ => (fed _).read _ _ hj
    · exact ((Sec.Bill.const _).weaken h.nonneg).congr fun _ =>
        (Intake.Charged.wall _).support _ _ ht
  exact .prod (.cad fun t => (at_time t).fst) (.cad fun t => (at_time t).snd)

end

wvariable Almanac Markers PoseLine Command Swept Intake Post Telegraph Camera Engine

variable {s : Fork → SlotSession.Session i} {x : Fork → Row i}

noncomputable def challenge (full : Bool) (h : P.Test x)
    (hf : full = true → P.Receives x)
    (hs : ∀ b, Connection (x b) (s b))
    (hw : (P.late i).Bill 1 (fun b => Intake.wall (s b))) : Challenge i := by
  have z : P.Bill 1 (fun b => absolute (x b)) := h.port.const_add _
  exact
    { P := P
      s := s
      trial b := (hs b).trial
      small := h.small
      full := full
      ctrl a ha j := by
        simp only [fun b => (hs b).ctrl]
        exact h.ctrl a ha j
      k := z.inbox.1.congr (fun _ => (hs _).k)
      j := z.inbox.2.1.congr (fun _ => (hs _).j)
      d := z.inbox.2.2.1.congr (fun _ => (hs _).d)
      w := z.inbox.2.2.2.congr (fun _ => (hs _).w)
      packet := z.snd.snd.congr (fun _ => (hs _).packet)
      packetFull := by
        simp only [fun b => (hs b).packet]
        exact hf
      wall := hw }

section

wvariable OpenPlay.Recipe Intake.Charged Midpoint Arrival TripFeed
variable [Separated p] [Tropical.Funded i]

/-- Start up by the diameter bound (works for all sessions, no
relation to discrepancy length). To improve, try a low challenge
and use the wall feedback on this triple. -/
theorem earn
    (feedback : ∀ s : SlotSession.Session i, Swept.Trial s → Feedback s)
    (issue : ∀ c : Challenge i, Relay.IssueBill c)
    (h : P.Test x) (hs : ∀ b, Connection (x b) (s b)) :
    (P.late i).Bill 1 (fun b => Intake.wall (s b)) := by
  refine Sec.bootstrap h.small _ (by bank []) (fun _ => (diameter ..).trans (by bank [])) ?_ ?_
  · unfold bend
    apply (norm_sub_le ..).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos P.t_pos]
    calc
      _ ≤ 2 * scalePower laterBudget i + 1 * (2 * scalePower laterBudget i) :=
        add_le_add (diameter ..) (mul_le_mul P.t_le (diameter ..) (norm_nonneg _) zero_le_one)
      _ ≤ _ := by bank []
  · intro Q r q w
    let c := challenge false (h.upsize r q) (by simp) hs w
    exact wall_recv (fun _ => (feedback _ (hs _).trial).wall) (issue c).wall

end

variable [TripFeed]

theorem sends {c : Challenge i}
    (hs : ∀ b, Connection (x b) (c.s b)) (issue : Relay.IssueBill c) :
    c.P.Sends x := by
  have e b : (Engine.chair i).b + (Engine.give (x b)).b = Post.packet (c.s b) :=
    congrArg StableCascade.ZPort.b (hs b).message.symm
  simp only [Sec.Sends, e]
  exact issue.packet

theorem score [Separated p] [Tropical.Funded i] {c : Challenge i}
    (hs : ∀ b, Connection (x b) (c.s b)) (issue : Relay.IssueBill c)
    (proj : Prism.Projection c) : c.P.Score x where
  give := by
    have h : c.P.Bill (high 949.2 i) (fun b => message (c.s b)) :=
      .posted
        (fun a _ => proj.k a.isLt)
        (fun a _ => proj.j a.isLt)
        (fun a _ => proj.d a.isLt)
        (fun a _ => proj.w a.isLt)
        ((issue.packet.bill (by decide)).weaken (by bank []))
    exact (h.sub_const (Engine.chair i)).congr fun b => by rw [(hs b).message, add_sub_cancel_left]
  movie _ ha := by
    simp only [← fun b => (hs b).film]
    exact proj.movie ha

end Closure

public theorem sensitivity :
    WStep (Hub OpenPlay.Recipe Intake.Charged Closed Relay.Issued Prism.Projected)
      (: Sensitivity) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  constructor
  filter_upwards [eventually_funded, Closed.good, Relay.Issued.good, Prism.Projected.good]
    with i _ fb issue proj
  constructor
  · intro P x h
    choose s hs using fun b => Hub.connect _ (h.norm b)
    let c := Closure.challenge false h (by simp) hs (Closure.earn fb issue h hs)
    exact Closure.sends (c := c) hs (issue c)
  · intro P x h hr
    choose s hs using fun b => Hub.connect _ (h.norm b)
    let c := Closure.challenge true h (fun _ => hr) hs (Closure.earn fb issue h hs)
    exact Closure.score (c := c) hs (issue c) (proj c rfl)

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
