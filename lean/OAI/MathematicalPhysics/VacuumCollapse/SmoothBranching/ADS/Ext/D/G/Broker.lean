module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Wallet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCrownPrices
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Mic.IrisAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Hiring the transition wave

The contract on the guest wave packet, both to insert it and
to put it on the same footing for comparisons with annular
waves as the ordinary wave packets.

* `Broker` licenses the guest bill and insertion, subject to the
  Crown conditions and the geometry and credentials checklist.
* `Issue.PriceList` is the static part: information about an
  individual oscillator and its modes that isn't tied to insertion
  after earlier packets (in particular uses no book).

Compare ADS on calculating with **unmarked** G as
a load, with especially good control on the *through* operators, and comparing with full G. Of course here the
formulation is through grammar memberships, not explicit operator
kernels. `Prize` constructs the actual raw data, and this file
specifies important properties to be proved.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Crown Score

variable [Request] [Design] [Forecast] [E.Size] [Office]

namespace Issue

variable [Zoom] (i : Issue)

/-- Region closed under the guest's movements. -/
def hosts (U : Set K4) : Prop :=
  ∀ ⦃x y⦄, Office.move i x y → x ∈ U → y ∈ U

/-- Pricing and certification for comparing receipts. -/
structure PriceList : Prop where
  pipe (t z) : (Office.single i t z).pipe = (Office.pilot i).toPipe
  salary (t z j) : Price i.salary ((Office.single i t z).seed j)
  seed (t z j v) : v.2 ∉ i.area → (Office.single i t z).seed j v = 0
  off {f} : (Office.pilot i).zone.saneF f → ∀ v, v.2 ∉ i.area → f v = 0
  /-- When can these operators be used on a warm background? -/
  safe {w g} : i.fee ≤ w → i.warm g →
    UniformZ w g → (∀ x, Logic.Background w (g x)) →
    (∀ x ∈ i.area, Hol g (disc i.entry x)) → (Office.pilot i).Safe w g
  firm {W : World} {U} : i.fee ≤ W.w → Price 0 W.Λ →
    Avg.Wide i.priceTag U → i.hosts U → (Office.pilot i).Firm W U
  /-- Recovery estimate for vacuum density.
  The cutoff is allowed to spoil this near the depth edge. -/
  recovery (t z) {W : World} {U} : i.fee ≤ W.w →
    Avg.Wide i.priceTag U → U ∩ i.area ⊆ i.cold →
    ∀ e, ((i.receipt t z).step W).RecInv U e W.w
  lit {W : World} : i.fee ≤ W.w →
    Avg.Wide i.priceTag W.Ω → (Office.pilot i).Lit W
  /-- No trace adjustment. -/
  noTrace : (Office.pilot i).device.M = 0
  haze : ∃ h : Mic.Haze, h.Ready i ∧ Office.haze i = {h.χ, h.s} ∧
    (Office.pilot i).device.χ = h.χ

end Issue

/-- Issuance of the guest prescription. -/
class Broker : Prop where
  list [Zoom] {i : Issue} : i.Credible → i.PriceList
  ready [Zoom] {p : Crown.Plan} {σ β ρ : Type} [Finite σ] [Finite ρ]
      {a : Agency p σ β ρ} {i : Issue} {e book z} :
    i.Credible → a.Licensed → a.Booked book →
    i.Wallet a e book → i.Wind z → ∀ v, (i.guest a e z v).Ready book

namespace Issue
open scoped XPay
variable [Zoom] {i : Issue}

theorem Credible.priceList [Broker] (h : i.Credible) : i.PriceList :=
  Broker.list h

/-- In particular to avoid expensive defeq with `Single.play` when
working with receipt fields, rewrite with this lemma or simplify
with `Issue.receipt` to reduce projections. -/
theorem receipt_seed (i : Issue) (t z) :
    (i.receipt t z).seed = (Office.single i t z).play := by
  simp only [receipt]

namespace PriceList

variable (h : i.PriceList) (t z : K) {W : World} {U : Set K4}
include h

theorem pay : Price i.salary (i.receipt t z).seed := by
  simp only [receipt, Single.play]
  exact Price.sum fun j _ => h.salary t z j

theorem absence (v) (n : v.2 ∉ i.area) : (i.receipt t z).seed v = 0 := by
  simp only [receipt, Single.play, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => h.seed t z j v n

theorem above (d : Disjoint U i.area) (e) : Raw.Above U e (i.receipt t z).seed := by
  intro v n
  rw [h.absence t z v (Set.disjoint_left.mp d n)]
  exact Price.zero

theorem clean (hw : i.fee ≤ W.w) (hu : Avg.Wide i.priceTag U)
    (hc : U ∩ i.area ⊆ i.cold) : (i.receipt t z).Clean W U :=
  h.recovery t z hw hu hc _

end PriceList

omit [E.Size] [Office] in
theorem priceTag_le_fee (i : Issue) : i.priceTag ≤ i.fee := by
  xpay i.y.pos []

omit [E.Size] [Office] in
theorem fee_le (i : Issue) : i.fee ≤ i.y.f := by
  xpay i.y.pos []

variable {p : Crown.Plan} {σ β ρ : Type} {a : Agency p σ β ρ}
  {e : p.cameo = cameo i.menu} {book : Score.Gr p.tune σ β ρ}

theorem Wallet.frequency_le (h : i.Wallet a e book) :
    i.y.f ≤ a.meter.w := by
  have f : a.m.z.x = i.y.f := by rw [h.long.2, h.year]
  unfold Counter.Meter.w
  rw [f]
  split <;> xpay i.y.pos []

theorem Wallet.fee_le (h : i.Wallet a e book) : i.fee ≤ a.meter.w :=
  i.fee_le.trans h.frequency_le

namespace PriceList
variable (h : i.PriceList)
include h

theorem leader_off {d : Cameo} {e : d = cameo i.menu} {f} :
    (i.leader e).zone.saneF f → ∀ v, v.2 ∉ i.area → f v = 0 := by
  subst d
  exact h.off

theorem leader_safe {d : Cameo} {e : d = cameo i.menu} {w g} :
    i.fee ≤ w → i.warm g →
    UniformZ w g → (∀ x, Logic.Background w (g x)) →
    (∀ x ∈ i.area, Hol g (disc i.entry x)) → (i.leader e).Safe w g := by
  subst d
  exact h.safe

theorem salary_house {d : Cameo} {e : d = cameo i.menu} (t j) :
    Price i.salary ((i.house e t).seed j) := by
  subst d
  exact h.salary t.1 t.2 j

theorem protects (hW : i.Wallet a e book) (z v b) : (i.guest a e z v).Protects b where
  supported _ := h.leader_off (e := e)
  refresh {base m} hg hu hb hh hp _ := by
    refine h.leader_safe (e := e) hW.fee_le ?_ hu hb hh
    intro x hx
    have P : Price i.y.f (m x - base b x) := by
      refine (hp x hx).mono ?_
      linarith only [hW.frequency_le, i.y.year.f_pos]
    simpa only [sub_add_sub_cancel] using P.add (hg b x hx)

end PriceList

variable [Head.Flute] (i)

omit [E.Size] [Office] in
theorem east_of_enjoys {h : Hue i.menu} (hh : i.base.enjoys h) :
    ∃ j, h = i.east j := by
  have : h.band = 0 := hh.resolve_left (Bool.false_ne_true)
  refine ⟨h.seat, ?_⟩
  show h = toLex (0, _)
  rw [← this]
  rfl

theorem move_area [Maker] [Company] {x y} (h : Office.move i x y) : x ∈ i.area := by
  rw [Company.move] at h
  obtain ⟨_, _, _, _, _, _, hs, _⟩ := h
  exact hs.1

theorem holds [Maker] [Company] {U} (h : i.hosts U) : i.base.Holds U := by
  intro k hk l t ht hs t' hp
  obtain ⟨j, rfl⟩ := i.east_of_enjoys hk
  exact h (by rw [Company.move]; exact ⟨j,l,t,t',rfl,rfl,hs.2,ht,hp⟩) hs.1

end Issue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
