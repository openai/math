module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Forecast
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.MosaicAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Combinators

/-!
# Exact interpolation

Transmit a scalar pulse (transfer of 1) and any forecast legs through
the auxiliary wire. Launch includes the pulse. Leg posts multiplexed
into diagonal data **once per leg**, even for product forecasts.
One summand per node; recover drawing times identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

namespace Snapshot
open Salon MvPolynomial Mosaic

variable {c : LocalScene p N} {B J L' : Type} {τ : J → ℝ} [Finite L] [Finite L']
variable {x y : Snapshot c B τ L} {P : Spool p c.s} {b : P.J → B} {m n : ℕ}
variable {r s t : ℝ}

namespace Forecast
variable {j : J} (F : x.Forecast j P b n)

abbrev kiosk (d : P.J) : Kiosk c.s p L :=
  ⟨τ j, (x.leg j).I, (x.leg j).score (b d), F.X, F.z d, F.weight d,
    fun u => P.mux d (F.piece d u)⟩

lemma ok (hp : P.Works c.frame r m) (h : τ j ∈ Set.Ioo s t) (d : P.J) :
    (F.kiosk d).OK (x.kit (b d)) s t r :=
  ⟨h.1, h.2, F.live d, F.supply d,
    fun u => ((F.safe d u).mux hp d).mono (by rw [sub_eq_neg_add])⟩

lemma kiosk_transfer (hp : P.Works c.frame r m) (l u) :
    P.Leads (n+1) ((x.leg j).val l u) (fun d i _ => (F.kiosk d).val l u i) := by
  convert hp.mux (F.leads l u) using 1
  funext d i k v
  exact P.map_mux d (F.piece d u)
    (aeval (fun j => F.z d j l)).toLinearMap i k v

end Forecast

variable [Fintype J]

def originals (x : Snapshot c B τ L) (a : B) : Entries (QpBar p) L x.src x.dst (x.tag a) :=
  c.frame.entries x.osc x.cap (x.draw a)

lemma originals_ticket (a : B) (l : L) (u : x.Token) (i y z) :
    x.originals a l u i y z =
      c.frame.ticket x.osc x.cap x.theme.plate l u.1 i y z
        (∏ j, (x.leg j).val l (u.2 j) i) := by
  rw [originals, Frame.entries, Frame.ticket_apply]
  exact congrArg _ (mul_right_comm ..)

variable (F : ∀ j, x.Forecast j P b n) (pulse : P.J → Post c.s (QpBar p))

def summand (s t : ℝ) (a : B) (d : P.J) :
    Entries (QpBar p) L (x.src ⊗ᵦ .leaf seats s) (x.dst ⊗ᵦ .leaf seats t) (x.tag a) :=
  diagram c (x.kit (b d)) (fun j => (F j).kiosk d) x.cap (x.stamp (b d)) s t
    (fun i k v => P.encode d i k v * pulse d i k v) (P.decode d)

private lemma leads (hp : P.Works c.frame r m) (hpulse : P.Leads n (fun _ => 1) pulse)
    (bw : n + Fintype.card J * (n+1) ≤ m) (l : L) (u : x.Token) :
    P.Leads m (fun i => ∏ j, (x.leg j).val l (u.2 j) i)
      (fun d i k v => pulse d i k v • ∏ j, ((F j).kiosk d).val l (u.2 j) i v) := by
  have h := Spool.leads_prod (h := Finset.univ)
    (fun j _ => (F j).kiosk_transfer hp l (u.2 j))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  simpa only [Algebra.linearMap_apply, map_one, one_mul, Algebra.smul_def] using!
    (((hpulse.map (Algebra.linearMap (QpBar p) (Poly p Var))).mul h).mono bw)

lemma sum_summand (hp : P.Works c.frame r m) (hpulse : P.Leads n (fun _ => 1) pulse)
    (bw : n + Fintype.card J * (n+1) ≤ m) (a : B) (l : L) (u : x.Token) :
    ∀ᶠ i in c.s.U, ∀ y (h : Chair i) z (k : Chair i),
      (∑ d, summand F pulse s t a d l u i (y,h) (z,k)) =
        if h = k then x.originals a l u i y z else 0 := by
  filter_upwards [hp.recover (leads F pulse hp hpulse bw l u)] with i hi y h z k
  let A := c.frame.ticket x.osc x.cap x.theme.plate l u.1 i y z
  have move (v) : (if h = k then A v else 0) = A (if h = k then v else 0) := by
    split <;> simp
  rw [originals_ticket, move, hi h k]
  simp only [summand, diagram, map_sum, map_smul, smul_eq_mul, mul_assoc]
  rfl

end Snapshot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
