module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Smolder
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Bid.Erosion
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Profit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Narrow

/-!
# Height, subdivision, slope

P5 (drizzle/constant-term argument).
On sufficiently fine masks cash a coupon at the chosen tolerance.
`HotRack.earn` computes how small a tolerance we need from a
staged family of tests. Then the slope smokes even at the chosen
tolerance on every sufficiently fine piece.

Coupon used for heating can be an operation at **label zero**.
Only need a single corresponding fee at the requested label.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Manifest

open LatticeModifications Sweep Iris Mizzle
open UpperHalfPlane Probe
open Filter _root_.Topology

private lemma small_pair (c : ℚ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℚ), a ∈ Set.Ioc (0:ℚ) 1 ∧
      (a : ℝ) ≤ ε ∧ |((c * a : ℚ) : ℝ)| ≤ ε := by
  have ha : Continuous fun a : ℚ => (a : ℝ) := by fun_prop
  have hb : Continuous fun a : ℚ => |((c * a : ℚ) : ℝ)| :=
    (ha.comp (continuous_const.mul continuous_id)).abs
  refine Filter.Eventually.and (Ioc_mem_nhdsGT zero_lt_one) ?_
  refine (ha.continuousWithinAt.eventually (ge_mem_nhds ?_)).and
    (hb.continuousWithinAt.eventually (ge_mem_nhds ?_))
  · simpa
  · simpa


variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} [HaveLocale]
  [PricingAPI] {X Y : Dial} (d : Manifest l X Y)

/-- Smoke a slope and cash in, changing labels after the fact.
The erosion tolerance determines how narrow the test pieces should be. -/
lemma ignited [PinionAPI]
    {V : Set (Offset S.n F)}
    {r : ℕ} {m : Meter} {b : Bid}
    {home : ℚ → Set X.C.Obj} {height : ℚ → ℝ} (c : ℚ)
    (good : b.Good)
    (ok : m.OK)
    (bound : ∀ w, l.Bank w → (X.price I).BddCharge (d.x w))
    (hot : ∀ k : Worth.Mask S, Thick V k → HotRack (X := X) home)
    (smoke : ∀ k : Worth.Mask S, Thick V k → ∀ δ ∈ Set.Ioc (0:ℝ) 1,
      Hill.Narrow δ k → ∀ a ∈ Set.Ioc (0:ℚ) 1,
      let u := d.u ⟨a,0,k⟩
      0 < u.rate ∧ ∃ f ∈ u.T (c*a),
        m.Clutches X X f.tgt.ob a ((c*a : ℚ) : ℝ) u.rate ∧
        Smolders (X := X) r height home (f.cash k) u.rate (b.erosion r δ))
    (rename : ∀ k : Worth.Mask S, Thick V k → ∀ a ∈ Set.Ioc (0:ℚ) 1, ∀ t,
      let u := d.u ⟨a,0,k⟩
      let u' := d.u ⟨a,t,k⟩
      ∀ f ∈ u.T (c*a), u'.rate = u.rate ∧
        ∃ g ∈ u'.T (t+c*a), ∀ w, l.Bank w → ∀ v,
          d.x w (g.tgt.ob v) = d.x w (f.tgt.ob v)) :
    d.Ignited V := by
  intro t v w mw Ω thick u pos
  obtain ⟨ε,pe,h⟩ := (hot Ω thick).earn r height ok (bound _ mw.bank) v pos
  have er : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      δ ∈ Set.Ioc (0:ℝ) 1 ∧ b.erosion r δ < ε :=
    Filter.Eventually.and (Ioc_mem_nhdsGT zero_lt_one)
      ((good.eventually_erosion_lt r pe).filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ,pd,pay⟩ := er.exists
  obtain ⟨p,thin⟩ := (Latitude.eventually_narrow S Ω pd.1).exists
  refine ⟨p,fun k hk => ⟨c, ?_⟩⟩
  filter_upwards [small_pair c pe] with a ha
  have posk := thick.drop hk
  obtain ⟨rate,f,hf,cl,ov⟩ :=
    smoke k posk δ pd (thin k (mem_drops.mp hk).1) a ha.1
  obtain ⟨eq,g,hg,earn⟩ := rename k posk a ha.1 t f hf
  refine ⟨_,⟨ha.1.1,g,hg,rfl⟩,?_⟩
  change dist ((d.u ⟨a,t,k⟩).rate • d.x w (g.tgt.ob v)) (d.x w v) ≤ u
  rw [eq, earn _ mw.bank, dist_eq_norm]
  exact h _ ov rate cl ha.2.1 ha.2.2 pay.le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Manifest
