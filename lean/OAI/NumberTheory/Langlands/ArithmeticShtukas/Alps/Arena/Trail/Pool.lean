module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Levee
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Crimson
public import OAI.NumberTheory.Langlands.Keep
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Foyer
import OAI.NumberTheory.Langlands.Cinema
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive

/-!
# Yearly payment pool

From the annual receipt to clearance with vacancies; trim deficits
are small because the high-high discrepancies melt in marker units *even
at the annual aperture*.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail
open Filter LatticeModifications Place Supply PIT Cart Emporium
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}
variable [VelocityKit.{0}] {a : Arena x t s U f D ι}
variable (k : a.Trail)

def CoherentUnits :=
  ∀ {z X μ}, Mark a.old.st z X μ →
    ∀ᶠ v in k.edict.st.U.f,
      k.edict.st.unit (μ ∘ Sigma.fst) v = a.old.st.unit μ v.1

section
variable {k}
open Yard.Fleet (Buoy hiD_stake hiA_stake gap_stake)

omit [VelocityKit] in
private lemma little {X Y μ}
    (cold : k.Frosted)
    (u : a.old.st.Subzero X μ) (v : a.old.st.Subzero Y μ) :
    Tendsto (fun i => k.asks X Y i / a.old.st.unit μ i) U.f (𝓝 0) := by
  have h := (cold.hi u).2.add (cold.hi v).1
  rw [zero_add] at h
  apply h.congr
  intro i
  rw [asks, Buoy.ask, hiA_stake, hiD_stake, hiD_stake, hiA_stake,
    gap_stake, gap_stake, Bench.rank_unit, mul_one, mul_one, mul_add, add_div]

variable [AddCommGroup D]

private lemma patient (e : a.Estate) (co : k.CoherentUnits)
    {z X μ} {u : Coins k.engine (X ∘ Sigma.fst)} {d}
    (v : Voucher a.hedge z X μ)
    (hc : k.Cheap u d)
    (sm : Tendsto (fun i => d i / a.old.st.unit μ i) U.f (𝓝 0)) :
    Emporium.Request.Thrifty k.saleHedge k.office.lamp z (μ ∘ Sigma.fst) u := by
  have ep := e.ep k
  have x := v.mark rfl e.key.aboard.pad
  have y := (e.whisper k).voucher v
  refine ⟨y.mark rfl ep.aboard.pad,y.width.tendsto,?_⟩
  obtain ⟨c,p,lb⟩ := ep.floor
  intro η t
  -- unfold every burst assertion
  let s := k.edict.st
  change ∀ᶠ i in U.f, ∀ᶠ j in (k.foam i).U.f,
    Reduced k.office.lamp ⟨i,j⟩ (η * s.unit _ ⟨i,j⟩) (u ⟨i,j⟩)
  have units := co x
  change ∀ᶠ i in U.f, ∀ᶠ j in (k.foam i).U.f, _ at units lb
  filter_upwards [units,lb,hc, sm.eventually (gt_mem_nhds (mul_pos p t))] with i units lb h st
  have a : 0 < a.old.st.unit μ i := (a.old.st.s i).unit_pos _
  filter_upwards [units,lb, h _ ((div_lt_iff₀ a).mp st)] with j eq b ex
  obtain ⟨_,_,_,via,small⟩ := ex
  refine ⟨_,_,_,via,?_⟩
  rw [eq]
  apply le_of_mul_le_mul_left _ (p.trans_le b)
  apply small.trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b t.le) a.le

private lemma stocked
    (e : a.Estate) (co : k.CoherentUnits)
    (rent : m.toPodium.Rent)
    (trade : k.Exchange) (cold : k.Frosted) (r : Request a.hedge) :
    Nonempty (r.Summer k.saleHedge k.passer k.office.lamp) := by
  refine ⟨⟨k.RowGood r,k.rows_paid r,?_⟩⟩
  intro p l h
  obtain ⟨c,good,u,v⟩ := k.cheap r e.toGround rent trade (e.ep k).aboard.furnished h
  have Z := little cold
    (h.vbuy.mark rfl e.key.aboard.pad).subzero
    (h.vsell.mark rfl e.key.aboard.pad).subzero
  exact ⟨c, good,
    patient e co (X := Emporium.Request.stub l) (u := c.contract.ticket) h.vstub u (by simp),
    patient e co (X := r.buy l) (u := c.contract.buyer) h.vbuy v Z⟩

theorem pool (e : a.Estate) (rent : m.toPodium.Rent)
    (trade : ∀ k : a.Trail, k.Exchange) (cold : ∀ k : a.Trail, k.Frosted)
    (co : ∀ k : a.Trail, k.CoherentUnits) :
    a.Mall where
  supplied := e.mall_supplied
  sells k := by
    have v := e.whisper k
    refine contracts_sell v.grown v.tendsto (e.ep k).guard fun r => ?_
    obtain ⟨h⟩ := stocked e (co k) rent (trade k) (cold k) r
    exact h.full (V := x.cabin.constV I) rfl (e.ep k).aboard.calm
  turns k := mall_turns k (e.ep k)
  narrow k := mall_narrow e.toGround k
  pivots k := mall_pivots e.toGround k

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail
