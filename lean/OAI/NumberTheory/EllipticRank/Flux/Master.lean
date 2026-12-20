module
public import OAI.NumberTheory.EllipticRank.HX.Shine
public import OAI.NumberTheory.EllipticRank.FQ.Mill
public import OAI.NumberTheory.EllipticRank.Flux.Quote

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open scoped BigOperators

@[internal] def dust (z : Input) : ℝˢ := ★[F := z.f](F.s.dust)

theorem tiny_dust : z.G.Tiny (dust z) := by
  have : 0 ≤ dust z ∧ dust z ≤ z.M⁻¹ := by
    have h : 1 ≤ z.M := by trop
    fqstd with h
    unfold Inv.Scale.dust Inv.Scale.H
    refine ⟨by positivity, inv_anti₀ (by positivity) (le_self_pow₀ h ?_)⟩
    have : 0 < F.s.J := lt_of_lt_of_le (by decide) F.s.large
    positivity
  trop

namespace Quote

set_option allowUnsafeReducibility true
attribute [local reducible] Input.pair Input.pairShape Input.reg

variable (m : Mill z) {a b c : z.Reg} [z.G.Small z.Ω]

theorem roll_pos : 0 < z.G.res (hcard z.Ω) := by
  have h : 1 ≤ (hcard z.Ω : ℝˢ) := by fqstd; exact_mod_cast Nat.card_pos
  rtrop only [h,z.G.small_mod z.Ω]

@[internal] def hexpec (f : z.Ω ⟶ᵢ ℝˢ) : ℝˢ := ★(𝔼 i, f i)

theorem meanRoll_approx (f : z.Ω ⟶ᵢ ℝˢ) (g : z.Ω → z.G.R) (h : ∀ i, f i =ₐ[z.G.v] (g i).val) :
    (hexpec f) =ₐ[z.G.v] (z.meanRoll g).val := by
  have := z.G.small_hFinite z.Ω
  have e : (hexpec f) = hsum f / hcard z.Ω := by
    standardize
    simp [Finset.expect_eq_sum_div_card]
    congr 1
    ext; simp
  rw [e]
  unfold Input.meanRoll
  exact Shine.div (a := Scale.sum g) (Scale.sum_approx (by legal) h)
    (Shine.of_mod (z.G.small_mod z.Ω)) roll_pos.ne'

omit [z.G.Small z.Ω] in
private theorem numeric
    (S N A H : ℝˢ) (d a h : z.G.R)
    (hS : 2 * z.L * A ≤ z.L * (N + z.M⁻¹) - H + dust z - S)
    (hn : N =ₐ[z.G.v] d.val) (ha : A =ₐ[z.G.v] a.val) (hh : h.val ≤ₐ[z.G.v] H) :
    S ≤ₐ[z.G.v] (m.lip * d - 2*m.lip*a - h).val := by
  have l : Shine z.L m.lip := m.lip_eq.symm ▸ Shine.of_mod (by trop)
  have e := l.mul (show Shine (N+z.M⁻¹) d by rtrop)
  have e' := (Shine.two.mul l).mul (show Shine A a from ha)
  rtrop [tiny_dust (z := z)]

variable {y : z.Ore b} {test : z.Ω ⟶ᵢ z.Map (z.pair a b) c}

/-- Cash score (to maximize); `r` adjusts the height penalty for the boost. -/
def score (y : z.Ore b) (test : z.Ω ⟶ᵢ z.Map (z.pair a b) c)
    (U : m.C.Zone a) (r : z.G.R) : z.G.R :=
  m.lip * U.dim -
    2*m.lip*z.gaugeAsk m.toQGauge U (m.ingot y) test - r*m.ht U

/-- Evaluate certificate on simultaneous realization from the master
  (test readings over the rolls; realization respects ticket). -/
theorem upper (hy : z.Fine y) {S : ℝˢ} {x : z.Ore a} (hx : z.Fine x)
    {k : Hy Oracle.Ticket}
    (cert : ★[F := z.f](Cert F y test S x k)) :
    S ≤ₐ[z.G.v] (score m y test (m.ingot x) 1).val := by
  let f : z.Ω ⟶ᵢ Oracle.Read := opack (fun i => z.feeMap (z.prodOre x y) (test i))
  have := Scale.Small.testable z.G z.Ω
  obtain ⟨s,hs,mem⟩ := Oracle.fits_range (★(f) : z.Ω ⟶ᵢ fixed Oracle.Reader)
  obtain ⟨σ,_,hsupp,ev⟩ := Oracle.master.realize s _ hs (Oracle.fits_singleton k)
  let g : z.Ω ⟶ᵢ ℝˢ := ★(fun i => σ (f i))
  have ge (i) : g i = Oracle.master.eval (f i) := by
    rw [ev (f i) (by standardize with mem; exact (mem _).mpr ⟨i,rfl⟩)]
    standardize; rfl
  rw [score,one_mul]
  apply numeric m S _ (hexpec g) _ _ _ _ _ (m.dim_ingot hx) _ (m.ht_ingot hx)
  · have sw := hsupp z.ready
    have wid := z.width
    fqstd with cert sw wid
    apply cert σ (sw.mono _)
    intro w hw
    exact ⟨by exact_mod_cast hw.1.trans wid, hw.2 (by simp)⟩
  · unfold Input.gaugeAsk
    apply meanRoll_approx g
    intro i
    rw [ge,show f i = z.feeMap (z.prodOre x y) (test i) by standardize; rfl]
    erw [←m.prod_ingot hx hy]
    exact m.fee_ingot (z.fine_prodOre hx hy) (test i)

/-- Sandwich, threshold for a Cash envelope. -/
structure Sandwich (y : z.Ore b) (test : z.Ω ⟶ᵢ z.Map (z.pair a b) c) (S : ℝˢ) : Prop where
  mod : z.G.Mod S
  lower (U : m.C.Zone a) : score m y test U (1+m.δ) ≤ z.G.res S
  upper : ∃ W : m.C.Zone a, z.G.res S ≤ score m y test W 1

@[internal] def hposted (y : z.Ore b) (test : z.Ω ⟶ᵢ z.Map (z.pair a b) c) (S : ℝˢ) :=
  ★[F := z.f](Posted F y test S)

/-- Internal Posted certificate gives both sides of Sandwich:
  acceptance controls all boosted scores, winner gives one unboosted. -/
theorem sandwich (hy : z.Fine y) {S : ℝˢ} (p : hposted y test S) :
    Sandwich m y test S := by
  obtain ⟨acc,x,count,k,cert⟩ : z.Accept y test S ∧ ∃ x : z.Ore a, z.countOre x = 1 ∧
      ∃ k : Hy Oracle.Ticket, ★[F := z.f](Cert F y test S x k) := by
    fqstd with p
    obtain ⟨a,x,h,k,cert⟩ := p
    exact ⟨a,x,by exact_mod_cast h,k,cert⟩
  have up := upper m hy (x := x) (by trop) (k := k) cert
  have lo (U : m.C.Zone a) : (score m y test U (1+m.δ)).val ≤ₐ[z.G.v] S :=
    m.cash hy acc U
  have sm : z.G.Mod S := by trop only [lo (m.ingot x),up]
  exact ⟨sm,fun U => by rtrop only [sm,lo U], m.ingot x, by rtrop only [sm,up]⟩
