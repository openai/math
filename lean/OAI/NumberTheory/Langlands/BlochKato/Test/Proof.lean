module

public import OAI.NumberTheory.Langlands.BlochKato.Test.Cert
import OAI.NumberTheory.Langlands.BlochKato.Test.Warm.Certificate
import OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit.Transfer
import OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit.Subsidy

/-!
# Certificate theorem

Exporting `certificate` for all inputs. This file also contains the last
step of the zero weight certificate.

Adding a total of eleven experiments. The primary produces gains on H and L
but debt on an interval within D. Use forward transfers to move some L credit
to B and Z. Use reverse transfers to move from B to D (in particular to pay
off its debt), X, Y, and to the rim of L where the primary didn't gain.
Subsidize all axes from D.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit

open Set
open scoped Classical

variable {P : Type} {i : Input P} (u : Kit i)

/-- L loss coefficient numerator, in forward experiments. -/
private def lBill :=
  loss u.e * (u.b*(1+2*u.e^4)+u.e*(8+2*u.e^4))

/-- B loss, in reverse experiments. -/
private def bBill :=
  loss u.e * (u.d*(1+2*u.e+2*u.e^4) + 3*u.e*(15+2*u.e^4) + 2*u.k*u.e^3)

private def forward (r : Tag) (x : ℝ) :=
  match r with
  | .Z => u.e - 2*u.e^4
  | .B => u.b*(1 - 2*u.e^3)
  | .L => if x ∈ u.s.core then -(lBill u / u.e) else 0
  | _ => 0

private def reverse (r : Tag) (x : ℝ) :=
  match r with
  | .D => u.e*(1 - 2*u.e^4) + if x ∈ u.owes then u.d*(1 - 2*u.e^4) else 0
  | .X | .Y => u.e*(1 - 2*u.e^4)
  | .L => if x ∈ u.s.core then 0 else (u.k/u.e)*(1 - 2*u.e^4)
  | .B => -bBill u
  | _ => 0

private def reimburse (r : Tag) (_ : ℝ) :=
  if r = .D then -(240*u.e^2) else 0

variable {u}

private lemma book {ω ω' c c' a a' b b'}
    (he : Earn u.g ω c a b) (wt : ω' = ω) (charge : c ≤ c')
    (band : ∀ r x, a' r x ≤ a r x)
    (axis : ∀ i p, b' i p ≤ b i p) : Earn u.g ω' c' a' b' :=
  wt ▸ he.relax charge (fun r x _ => band r x) (fun i p _ => axis i p)

private lemma thin_full (u : Kit i) (r w) (hw : 0 ≤ w) (he : u.top r ≤ lo r + w) :
    u.Thin r univ w :=
  Or.inl ⟨hw, lo r, fun _ hx => ⟨hx.1.1, hx.1.2.le.trans he⟩⟩

namespace Good

variable (h : u.Good)
include h

private lemma small_rate (x : ℝ) (xp : 0 < x) (hx : x ≤ 2) : x ∈ Ioc 0 (2/u.e) :=
  ⟨xp, hx.trans ((le_div_iff₀ h.ep).mpr (by linarith only [h.eo]))⟩

private lemma large_rate (x : ℝ) (xp : 0 < x) (hx : x ≤ 2) : x/u.e ∈ Ioc 0 (2/u.e) :=
  ⟨div_pos xp h.ep, div_le_div_of_nonneg_right hx h.ep.le⟩

private lemma forwards :
    Earn u.g (2*u.e) 0 (forward u) (fun i p => 2 * u.transferAxis i p) := by
  have z := h.transfer (d:=true) (Or.inl rfl) (h.small_rate 1 one_pos (by norm_num))
    MeasurableSet.univ (thin_full u .Z 8 (by norm_num) (by norm_num [top,lo]))
  have b := h.transfer (d:=true) (Or.inr rfl) (h.large_rate _ h.bp h.b.2)
    MeasurableSet.univ (thin_full u .B 1 (by norm_num) (by norm_num [top,lo]))
  refine book (z.add b) (by ring) (by norm_num) ?_ (by simp [two_mul])
  intro r x
  apply le_of_eq
  have := h.ep
  cases r <;> simp [forward, transferPay, src, sourceWidth, lBill]
  · split
    · field_simp; ring
    · simp
  · field_simp

private lemma reverses :
    Earn u.g (5*u.e) 0 (reverse u) (fun i p => 5 * u.transferAxis i p) := by
  have wide (r) (dest : Dest false r) (span : u.top r ≤ lo r + 15) :=
    h.transfer dest (h.small_rate _ h.ep (by linarith only [h.eo])) MeasurableSet.univ
      (thin_full u r 15 (by norm_num) span)
  have x := wide .X (Or.inr (Or.inr (Or.inl rfl))) (by norm_num [top,lo])
  have y := wide .Y (Or.inr (Or.inr (Or.inr rfl))) (by norm_num [top,lo])
  have dd : Dest false .D := Or.inr (Or.inl rfl)
  have d := wide .D dd (by norm_num [top,lo])
  have tw : u.Thin .D u.owes (1+2*u.e) :=
    Or.inl ⟨by linarith only [h.ep],6,fun _ hx =>
      ⟨hx.2.1, hx.2.2.le.trans (by linarith only)⟩⟩
  have bonus := h.transfer dd (h.small_rate _ h.dp h.d.2)
    (show MeasurableSet u.owes from measurableSet_Ico) tw
  have tl : u.Thin .L u.s.coreᶜ 0 :=
    Or.inr ⟨rfl, fun _ hx => ⟨h.outer _ hx.1,hx.2⟩⟩
  have l := h.transfer (d:=false) (Or.inl rfl) (h.large_rate _ h.kp h.k.2)
    u.s.measurableSet_core.compl tl
  refine book ((x.add y).add ((d.add bonus).add l)) (by ring) (by norm_num) ?_ ?_
  · intro r p
    apply le_of_eq
    cases r <;> simp [reverse, transferPay, src, sourceWidth, bBill]
    have := h.ep
    field_simp; ring
  · simp only [Pi.add_apply]
    intro i p
    exact le_of_eq (by ring)

private lemma reimbursements :
    Earn u.g (3*u.e) 0 (reimburse u) (fun _ p => u.ν p * (u.grant p / 2)) := by
  refine book (((h.subsidy .x).add (h.subsidy .y)).add (h.subsidy .z))
    (by ring) (by norm_num) ?_ ?_
  · intro r p
    simp only [Pi.add_apply, reimburse, subsidyPay]
    split <;> exact le_of_eq (by ring)
  · intro i p
    cases i <;> simp [subsidyAxis]

private lemma margin_pay (r x) :
    u.buy r x ≤ u.mainPay r x + forward u r x + reverse u r x + reimburse u r x := by
  have tail : u.J*u.e^3 + 240*u.e^2 ≤ u.e*(1-2*u.e^4) := by
    have := h.ep
    linear_combination u.e * h.margin.tail
  have small : u.J*u.e^3 ≤ u.e*(1-2*u.e^4) := le_trans
    (le_add_of_nonneg_right (by positivity : 0 ≤ 240*u.e^2)) tail
  cases r <;> simp [buy, target, mainPay, forward, reverse, reimburse]
  · exact h.margin.main
  · have := h.ep
    split
    · field_simp
      unfold lBill
      linear_combination h.margin.plateau
    · field_simp
      linear_combination h.margin.taper
  · split
    · linear_combination tail + h.margin.debt
    · linear_combination tail
  · exact small
  · exact small
  · have := h.ep
    linear_combination u.e * h.margin.small
  · unfold bBill
    linear_combination h.margin.bridge

private lemma margin_axis (b p) :
    u.buyAxis b p ≤ 2 * u.transferAxis b p + 5 * u.transferAxis b p +
      u.ν p * (u.grant p / 2) := by
  unfold buyAxis transferAxis grant
  have := h.r_nonneg p
  have := h.νp p
  have := h.ep
  have := h.Jp
  have extra : 0 ≤ 140*u.e^5 + u.J*u.e^3*u.r p := by positivity
  linear_combination u.ν p * u.e^2 * (1+u.r p) * h.margin.axis + u.ν p * extra

theorem certificate : Win u.g := by
  apply h.win
  refine book (((h.main_earn.add h.forwards).add h.reverses).add h.reimbursements)
    (by ring) (by simp) h.margin_pay ?_
  intro b p
  simpa only [Pi.add_apply, Pi.zero_apply, zero_add] using h.margin_axis b p

end Good

end OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit

namespace OAI.NumberTheory.Langlands.BlochKato.Test

public theorem certificate : CertificateTheorem := by
  intro P i hi
  rcases hi.w_nneg.eq_or_lt with hw|hw
  · obtain ⟨u,h⟩ := Cool.Kit.exists_good hi hw.symm
    exact ⟨_,_,inferInstance,inferInstance,u.g,h.certificate⟩
  · exact ⟨Side,Side,inferInstance,inferInstance,Warm.certificate hi hw⟩

end OAI.NumberTheory.Langlands.BlochKato.Test
