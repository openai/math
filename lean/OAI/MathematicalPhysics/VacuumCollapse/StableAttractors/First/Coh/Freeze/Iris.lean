module
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze.Shutter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohBoxAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPSymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.FirstMatEntry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Norm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Worked rules for frozen planes: truncation, mass read, differentiation

* `mass_read`: an order-zero symbol acts by frozen formula on plane tests.
  `Trunc` cuts the operator to a shell of arbitrarily small power width:
  outside-shell terms negligible (`off` only requests price -1), on the shell
  use Shutter's compact-kernel argument.
* `screen_tame` and `Focused.packet` for low pass and the off-shell (off-cone)
  response multiplier (the latter lives in an exotic class).
* `Edge.jet`: even using only the undifferentiated window estimates,
  interpolate to get jet estimates. This will let us read L and Q on
  the response field. Freeze length unit (`val`), differentiate by
  Landau's inequality losing half of the saving at each step, then
  convert to moving length unit.
* `parity` cancellation in the cap quadratic by real vs imaginary.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance StableAttractors.Price

open Stat
attribute [local instance] Run.curr

open First.Mass

variable [Run]

variable {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {l h e : ℝ}

public lemma one_iff {f : ℋ (I → X 4 → E)} :
    Price l h .sup e (fun (_ : Unit) i (_ : Unit) => f i) ↔
    (∀ i : ℋ I, Packet l h (f i)) ∧ ∀ x : ℋ (X 4), Budget e (fun i => f i x) := by
  rw [Price.sup_iff]
  simp only [rss_prod, rss_unique, rss_norm]
  exact ⟨fun ⟨p, b⟩ => ⟨fun i => p () i (), b ()⟩, fun ⟨p, b⟩ => ⟨fun _ i _ => p i, fun _ => b⟩⟩

omit [∀ [Cur], Fintype I] in
public lemma all_continuous {f : ℋ (I → X 4 → E)} (hf : ∀ i : ℋ I, Packet l h (f i)) :
    Ev (∀ i x, x ≠ 0 → CAt 0 (f i) x) :=
  Ev.forall_dep.mpr fun i => (hf i).reg.cAt 0

open PDO (Symb)
open Torus (br)
open DSS (standard)
open Filter Topology

lemma scale_fits {a b c d p : ℋ ℝ} {z : ℋ (X 4 × X 4)}
    (hc : N.g.Dom c a) (hd : N.g.Dom (d*p) b) :
    N.g.Fits ⊤ (fun z => (z.1, p • z.2)) z
      (Sum.elim (fun _ => a) (fun _ => b)) (Sum.elim (fun _ => c) (fun _ => d)) := by
  refine (Gauge.Fits.of_linear (.fst ℝ (X 4) (X 4)) ?_).prodMk
    (.of_linear (p • .snd ℝ (X 4) (X 4)) ?_)
  all_goals rintro (i|i) j <;> by_cases j=i <;> simp [*, Gauge.Dom.zero]

/-! ## Truncating a physical mass -/

namespace Trunc

local notation "R" => (standard N.g)
local notation "Cut" => DSS.lowSym (d := 4)
local notation "Sym" => Symb 4 ℝ
local notation "SymC" => Symb 4

def cx (a : Sym) : SymC := fun z => a z

def shell [Trial] (σ : ℝ) (a : SymC) : SymC :=
  a * (Cut (freq ^ (1+σ/2)) - Cut (freq ^ (1-σ/2)))

def band [Trial] (σ : ℝ) (a : Sym) : Sym :=
  fun z => (shell σ (cx a) (z.1, freq • z.2)).re

omit [Run] in
lemma symbol_eq [Trial] (σ : ℝ) (a : Sym) : symbol (band σ a) = shell σ (cx a) := by
  ext z
  simp [symbol, band, shell, cx, DSS.lowSym, smul_smul, freq_pos.ne']

variable {σ : ℝ} {a : ℋ Sym}

lemma ge {r : ℝ} (hr : 0 ≤ r) : Ev (1 ≤ freq ^ r) := by
  exact Ev.all (Real.one_le_rpow one_lt_freq.le hr)

lemma low {r : ℝ} (hr : 0 ≤ r) : (R).S 0 1 (Cut (freq ^ r)) := by
  simpa using (R).low (ge hr) (m := 0) le_rfl

lemma mult {a b : ℋ SymC} (ha : (R).S 0 1 a) (hb : (R).S 0 1 b) :
    (R).S 0 1 (a*b) := by
  simpa using ha.mul hb

lemma shell_S {a : ℋ SymC} (hσ : 0 < σ) (hu : σ < 0.1) (ha : (R).S 0 1 a) :
    (R).S 0 1 (shell σ a) :=
  mult ha ((low (by price)).sub (low (by price)))

lemma scaled {a : ℋ SymC} {z : ℋ (X 4 × X 4)}
    (ha : (R).S 0 1 a) (hz : Ev (z.1 ≠ 0))
    (hσ : 0 < σ) (hb : Ev (freq ^ (1-σ) ≤ len (freq • z.2))) :
    N.g.Sym ⊤ (fun z => (a (z.1, freq • z.2)).re) z
      (Sum.elim (fun _ => freq ^ σ / len z.1) (fun _ => freq ^ σ)) (freq ^ σ) := by
  have h := ha (z.1, freq • z.2) hz
  simp only [standard, DSS.Regime.cap, Real.rpow_zero, one_div, mul_one] at h
  refine ((h.clm Complex.reCLM).mono ?_).comp (f := fun z : X 4 × X 4 => (z.1, freq • z.2))
    (scale_fits ?_ ?_)
  all_goals dominance! [power_info, Ev.all (Torus.len_le_br (freq • z.2))]

lemma near {z : ℋ (X 4 × X 4)} {r : ℝ}
    (hb : ¬ Ev (freq ^ (1-σ) ≤ len (freq • z.2))) (hr : 1-σ < r) (hr' : 0 ≤ r) :
    Ev (∀ᶠ z' in 𝓝 z, Cut (freq ^ r) (z'.1, freq • z'.2) = 1) := by
  have h : Ev (freq ^ (1-σ) < freq ^ r) := by dominance [power_info]
  evt [h, Ev.not_iff.mpr hb, ge hr'] with h hb hg
  have hc : Continuous (fun z : X 4 × X 4 => len (freq • z.2)) :=
    continuous_len.comp (continuous_snd.const_smul freq)
  filter_upwards [(hc.continuousAt (x := z)).eventually_lt continuousAt_const
    ((lt_of_not_ge hb).trans h)] with _ h'
  exact DSS.low_inner hg h'.le

lemma outer {z : ℋ (X 4 × X 4)} {r : ℝ}
    (hb : ¬ N.Bd σ z.2) (hr : r < 1+σ) (hr' : 0 ≤ r) :
    Ev (Cut (freq ^ r) (z.1, freq • z.2) = 0) := by
  have h : Ev (2 * freq ^ r ≤ len (freq • z.2)) := by
    dominance [power_info, sizes (freq • z.2)]
  evt [ge hr', h] with hg h
  exact DSS.low_outer hg h

lemma tame (hσ : 0 < σ) (hu : σ < 0.1) (ha : (R).S 0 1 (cx a))
    (hr : Ev (DSS.realSym (cx a))) : Tame σ (band σ a) where
  sym z hz := by
    by_cases hb : Ev (freq ^ (1-σ) ≤ len (freq • z.2))
    · exact scaled (shell_S hσ hu ha) hz hσ hb
    refine Gauge.Sym.zero.congr ?_
    evt [near (r := 1+σ/2) hb (by price) (by price),
      near (r := 1-σ/2) hb (by price) (by price)] with h k
    filter_upwards [h, k] with _ h k
    simp [band, shell, h, k]
  upper z _ hn := by
    by_contra hb
    apply Ev.const_iff.mp
    evt [outer (r := 1+σ/2) hb (by price) (by price),
      outer (r := 1-σ/2) hb (by price) (by price), hn] with h k hn
    simp [band, shell, h, k] at hn
  even := by
    evt [hr] with hr
    have hs : DSS.realSym (shell σ (cx a)) :=
      hr.mul ((DSS.low_real _).sub (DSS.low_real _))
    intro x hx k
    simp [band, hs x hx]

lemma match_band (hσ : 0 < σ) (hu : σ < 0.1) (x : ℋ (X 4))
    {k : ℋ (X 4)} (hk : N.Mag 0 k) :
    Ev (band σ a (x, k) = a (x, freq • k)) := by
  have hi : Ev (len (freq • k) ≤ freq ^ (1+σ/2)) := by
    dominance [power_info, sizes (freq • k)]
  have ho : Ev (2*freq ^ (1-σ/2) ≤ len (freq • k)) := by
    dominance [power_info, sizes (freq • k)]
  evt [ge (r := 1+σ/2) (by price), ge (r := 1-σ/2) (by price), hi, ho] with gu gl hi ho
  simp [band, shell, cx, DSS.low_inner (z := (x, freq • k)) gu hi,
    DSS.low_outer (z := (x, freq • k)) gl ho]

variable {f : ℋ (I → X 4 → ℝ)}

omit [∀ [Cur], Fintype I] in
lemma sub_op {a b : ℋ SymC} (ha : (R).S 0 1 a) (hb : (R).S 0 1 b)
    (hf : ∀ i : ℋ I, Packet 1 1 (f i)) :
    Ev (∀ i, DSS.op (a-b) (f i) = DSS.op a (f i) - DSS.op b (f i)) := by
  obtain ⟨_, _, ta⟩ := ha.temper
  obtain ⟨_, _, tb⟩ := hb.temper
  refine Ev.forall_dep.mpr fun i => ?_
  evt [ta, tb, (hf i).has 11] with ha hb hf
  exact ha.sub_op hb (by unfold DSS.Ready; norm_num) hf

lemma off {a : ℋ SymC} (hσ : 0 < σ) (hu : σ < 0.1)
    (ha : (R).S 0 1 a) (hr : Ev (DSS.realSym a)) (he : Ev (DSS.echoSym per a))
    (hI : Few N I) (x : ℋ (X 4))
    (hf : Price 1 1 .sup 0 (fun (_ : Unit) i (_ : Unit) => f i)) :
    Budget (-1) (fun i => DSS.op a (f i) x - DSS.op (shell σ a) (f i) x) := by
  have piece (c : ℋ SymC) (m p : ℝ) (hp : m - p*m ≤ -1)
      (hc : (R).S m ((freq ^ p)^(-m)) c)
      (rc : Ev (DSS.realSym c)) (ec : Ev (DSS.echoSym per c)) :
      Budget (-1) (fun i => DSS.op (a*c) (f i) x) := by
    refine (one_iff.mp ((hf.op hI (.const _) (ha.mul hc) (s := p*(-m)) ?_ ?_ ?_).up (by price))).2 x
    · dominance [power_info]
    · evt [hr, rc] with h k; exact h.mul k
    · evt [he, ec] with h k; exact h.mul k
  let cl : ℋ SymC := Cut (freq ^ (1-σ/2))
  let cu : ℋ SymC := Cut (freq ^ (1+σ/2))
  have L := piece cl (-(2/σ)) (1-σ/2) (by field_simp; price)
    ((R).low (ge (by price)) (by rw [neg_nonpos]; positivity))
    (Ev.all (DSS.low_real _)) (Ev.all (DSS.low_echo _ _))
  have r1 : DSS.realSym (1 : SymC) := by intro x hx y; simp
  have e1 : Ev (DSS.echoSym per (1 : SymC)) := Ev.all (fun _ _ => rfl)
  have H := piece (1-cu) (2/σ) (1+σ/2) (by field_simp; price)
    ((R).high (ge (by price)) (by positivity))
    (Ev.all (r1.sub (DSS.low_real _)))
    (by evt [e1] with h; exact h.sub (DSS.low_echo _ _))
  have hfl := (one_iff.mp hf).1
  have sl : (R).S 0 1 cl := low (by price)
  have su : (R).S 0 1 cu := low (by price)
  refine (H.add L).congr ?_
  evt [sub_op ha (mult ha su) hfl, sub_op (mult ha su) (mult ha sl) hfl] with e e'
  funext i
  change _ = _ - DSS.op (a*(cu-cl)) _ _
  rw [mul_sub, mul_one, e, mul_sub, e']
  simp only [Pi.sub_apply]
  ring

lemma read {k : ℋ (I → X 4)} {x : ℋ (X 4)} {p : ℋ (I → ℂ)} {U : ℋ (MatC I)}
    (ha : (R).S 0 1 (cx a)) (hr : Ev (DSS.realSym (cx a))) (he : Ev (DSS.echoSym per (cx a)))
    (hx : Ev (x ≠ 0)) (hu : Ev (Orth U))
    (hI : Few N I) (hf : Price 1 1 .sup 0 (fun (_ : Unit) i (_ : Unit) => f i))
    (hk : ∀ i : ℋ I, N.Mag 0 (k i))
    (h : ∀ r : ℝ, 0 ≤ r → r ≤ 0.46 → ∀ z : ℋ (X 4), N.Bd r z →
      Read U 0 (1 - 2*r) (fun i => f i (move x z)) (mode k z p)) :
    Read U 0 1 (fun i => DSS.op (cx a) (f i) x) (fun i => a (x, freq • k i) * p i) := by
  apply Read.of_actual (by price) hu
  · exact (one_iff.mp ((hf.op hI (.const _) ha (s := 0) (by dominance) hr he).up (by price))).2 x
  refine Scale.Bd.close fun e he' => ?_
  let δ := min ((e+1)/20) 0.05
  have hd : 0 < δ := by price!
  have hd' : δ < 0.1 := by price!
  have rd := Kernel.reading hd (r := 2*δ) (by price) (d := 1 - 2*(2*δ)) (by price) (by price)
    (tame hd hd' ha hr) hx hu (all_continuous (one_iff.mp hf).1) (one_iff.mp hf).2
    (fun i => (hk i).bd) (h _ (by price) (by price)) (t := 0) .zero
  have em : Ev (∀ i, band δ a (x, k i) = a (x, freq • k i)) :=
    Ev.forall_dep.mpr fun i => match_band hd hd' x (hk i)
  let g : ℋ _ := fun i => DSS.op (cx a) (f i) x - DSS.op (shell δ (cx a)) (f i) x
  have err : Budget (-1) (rotate U g) :=
    (off hd hd' ha hr he hI x hf).bd.congr (by evt [hu] with hu; exact (hu.rss_rotate g).symm)
  refine ((err.up (by price)).add (rd.error.up (b := e) (by price!))).congr ?_
  evt [em] with em
  funext i
  simp [move, symbol_eq, mode, em, g, rotate, mul_sub, Finset.sum_sub_distrib]

end Trunc

/-! ## Low pass and exotic symbol compliance -/

@[expose] public def screen [Trial] : Symb 4 ℝ := fun z => low z.2

omit [Run] in
public lemma symbol_screen [Trial] :
    symbol screen = DSS.lowSym (freq ^ Iexp) := by
  funext z
  simp [symbol, screen, low, DSS.lowSym, smul_smul, freq_pos.ne']

public lemma screen_tame : Tame small screen where
  sym z hz := by
    have si : Iexp = 1-1e-10 := rfl
    have ss : small = 1e-6 := rfl
    by_cases hb : Ev (freq ^ (1-small) ≤ len (freq • z.2))
    · refine (Trunc.scaled (Trunc.low (r := Iexp) (by price)) hz (by price) hb).congr ?_
      exact Ev.all (Eventually.of_forall fun z => by simp [screen, low, DSS.lowSym])
    have hc : N.g.Dom (1 : ℋ ℝ) (freq ^ small) := by dominance [power_info]
    refine (Gauge.Sym.const hc).congr ?_
    evt [Trunc.near (r := Iexp) hb (by price) (by price)] with h
    filter_upwards [h] with _ h
    simpa [screen, low, DSS.lowSym] using h
  upper z _ hn := by
    have si : Iexp = 1-1e-10 := rfl
    have ss : small = 1e-6 := rfl
    by_contra hb
    apply Ev.const_iff.mp
    evt [Trunc.outer (r := Iexp) hb (by price) (by price), hn] with h hn
    exact hn (by simpa [screen, low, DSS.lowSym] using h)
  even := Ev.all (fun _ _ _ => by simp [screen, low])

def exotic : DSS.Regime := ⟨N.g, 0.999, 0.001, by price, by price, by price, by price⟩

section
variable {c : ℋ Cell} {m b : ℋ Box} (hf : Focused c m b)
include hf

lemma exotic_symbol (i j : Index) :
    exotic.S 0 (freq ^ small) (symbol (b i j)) := by
  have ss : small = 1e-6 := rfl
  let C : ℋ (Set (X 4 × X 4)) :=
    (fun z => br z.2) ⁻¹' Set.Icc (freq ^ (0.9999 : ℝ)) (freq ^ (1.0001 : ℝ))
  rintro z hz
  by_cases hc : Ev (z ∈ C)
  · simp only [Real.rpow_zero, mul_one]
    have hb₁ : Ev (freq ^ (0.9999 : ℝ) ≤ br z.2) := by evt [hc] with h; exact h.1
    have hb₂ : Ev (br z.2 ≤ freq ^ (1.0001 : ℝ)) := by evt [hc] with h; exact h.2
    refine (((hf.tame i j).sym (z.1, freq⁻¹ • z.2) hz).clm Complex.ofRealCLM).comp
      (f := fun z : X 4 × X 4 => (z.1, freq⁻¹ • z.2)) ?_
    simp only [DSS.Regime.cap, exotic]
    exact scale_fits (by dominance! [power_info])
      (by dominance! [power_info])
  have hs : Ev (∀ z, z.1 ≠ 0 → b i j (z.1, freq⁻¹ • z.2) ≠ 0 → z ∈ C) := by
    refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => Ev.imp_iff.mpr fun hn => ?_
    have lo := hf.lower i j (z.1, freq⁻¹ • z.2) hz hn
    have hi := (hf.tame i j).upper (z.1, freq⁻¹ • z.2) hz hn
    simp only [C, Set.mem_preimage, Set.mem_Icc, Ev.and_iff]
    change N.Lo _ (freq⁻¹ • z.2) at lo
    change N.Bd _ (freq⁻¹ • z.2) at hi
    constructor <;> dominance! [power_info, Ev.all (Torus.norm_le_br z.2),
      Ev.all (Torus.br_le_norm z.2)]
  refine Gauge.Sym.zero.congr ?_
  evt [hz, hs, Ev.not_iff.mpr hc] with hz hs hc
  have cC : IsClosed C := isClosed_Icc.preimage (Torus.continuous_br.comp continuous_snd)
  filter_upwards [continuous_fst.continuousAt.eventually (eventually_ne_nhds hz),
    cC.isOpen_compl.mem_nhds hc] with y hy h
  simp only [symbol, Complex.ofReal_eq_zero]
  exact not_ne_iff.mp (fun hn => h (hs y hy hn))

public lemma Focused.packet (i j : Index) {f : ℋ (X 4 → E)}
    (hp : Packet l h f) : Packet l h (DSS.op (symbol (b i j)) f) := by
  refine hp.op_any rfl (exotic_symbol hf i j) ?_ ?_ ?_
  · dominance [power_info]
  · evt [(hf.tame i j).even] with he
    intro x hx ξ
    simp [symbol, he x hx]
  · evt [hf.echo i j] with he
    exact fun ξ => he (freq⁻¹ • ξ)
end

/-! ## Mass read -/

omit [Run] in
public lemma move_zero [Trial] (x : X 4) : move x 0 = x := by simp [move]
omit [Run] in
public lemma mode_zero {I : Type} (k : I → X 4) (p : I → ℂ) : mode k 0 p = p := by
  funext; simp [mode]

section
variable {s : ℋ Spectrum} {x : ℋ (X 4)}
  {a : ℋ (I × Bool → Met)} {q : ℋ (PlaneList I)}
  {U : ℋ (MatC (I × Bool))} {m : ℋ Box} {M : ℋ MOp}

omit [∀ [Cur], Nonempty I] in
public lemma orth (ht : PlaneList.Test N s x a U q) : Ev (Orth U) := by
  evt [ht.circular] with h
  exact h.fidelity

public lemma mass_read
    (hm : Good m) (hM : Represents m M)
    (hx : Ev (x ≠ 0)) (hs : Spectrum.Regular N s) (hi : Few N (I × Bool))
    (ha : One 1 1 .sup 0 a) (ht : PlaneList.Test N s x a U q)
    (i j : Fin 4) :
    Read U 0 1 (fun k => M (a k) x i j)
      (fun k => apply m x (freq • wave s x q k) (pol s x q k) i j) := by
  have rep : Ev (∀ k, M (a k) = Mass.op m (a k)) :=
    Ev.forall_dep.mpr fun k => hM ((one_iff.mp ha).1 k)
  suffices Read U 0 1 (fun k => Mass.op m (a k) x i j)
      (fun k => apply m x (freq • wave s x q k) (pol s x q k) i j) from
    this.congr (by evt [rep] with h; funext k; rw [h]) (Ev.all rfl)
  simp only [Mass.op, apply, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Read.sum _ fun r => Trunc.read (a := m (i, j) r)
    (hm.bounds (i, j) r) (hm.real (i, j) r) (hm.echo (i, j) r) hx (orth ht) hi
    ((ha.apply r.1).apply r.2) (test_hard ht hx hs) ?_
  intro l hl hl' z hz
  exact test_value ht (one_iff.mp ha).2 _ _ hl hl' hz

end

/-! ## Differentiating a Read by interpolating each window -/

namespace Edge

open Set
open scoped ComplexConjugate

section
omit [Run]

lemma mean {h : ℝ} (hh : 0 < h) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc 0 h, HasDerivAt f (f' x) x) :
    ∃ c ∈ Ioo 0 h, f' c * h = f h - f 0 := by
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f f' hh
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x (Ioo_subset_Icc_self hx))
  exact ⟨c, hc, (eq_div_iff hh.ne').mp (by simpa using e)⟩

variable {I : Type} [Fintype I] {f f' f'' : ℝ → I → ℂ}

lemma landau {h : ℝ} (hh : 0 < h)
    (hf : ∀ x ∈ Icc 0 h, ∀ i, HasDerivAt (fun y => f y i) (f' x i) x)
    (hg : ∀ x ∈ Icc 0 h, ∀ i, HasDerivAt (fun y => f' y i) (f'' x i) x) :
    ∃ y ∈ Icc 0 h, rss (f' 0) * h ≤ rss (f h) + rss (f 0) + rss (f'' y) * h^2 := by
  let test (v : I → ℂ) := (∑ i, conj (f' 0 i) * v i).re
  have bound v : |test v| ≤ rss (f' 0) * rss v := by
    refine (Complex.abs_re_le_norm _).trans ?_
    simpa using norm_sum_mul_le (fun i => conj (f' 0 i)) v
  have val : test (f' 0) = rss (f' 0)^2 := by
    simp only [test, Complex.conj_mul', rss_sq]
    simp [sq]
  have der {g : ℝ → I → ℂ} {v : I → ℂ} {x : ℝ}
      (hd : ∀ i, HasDerivAt (fun y => g y i) (v i) x) :
      HasDerivAt (fun y => test (g y)) (test v) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _
      (HasDerivAt.fun_sum fun i _ => (hd i).const_mul _)
  obtain ⟨c, ⟨hc, ch⟩, e⟩ := mean hh (fun x hx => der (hf x hx))
  obtain ⟨y, ⟨hy, yc⟩, e'⟩ := mean hc (fun x hx =>
    der (hg x ⟨hx.1, hx.2.trans ch.le⟩))
  refine ⟨y, ⟨hy.le, (yc.trans ch).le⟩, ?_⟩
  rcases (rss_nonneg (f' 0)).eq_or_lt with z|z
  · price only [z, rss_nonneg (f 0), rss_nonneg (f h), rss_nonneg (f'' y)]
  apply le_of_mul_le_mul_left _ z
  calc
    _ = (test (f h) - test (f 0)) + -test (f'' y) * (c*h) := by
      rw [←e, ← mul_assoc, ← sq, ← val]
      linear_combination h * e'
    _ ≤ _ := by
      price only [hh, hc, ch, z, bound (f h), bound (f 0), bound (f'' y), rss_nonneg (f'' y)]

end

def shift (i : Fin 4) (t : X 4) (v : ℝ) : X 4 := t + v • axis (X 4) i

variable {r d : ℝ}

omit [∀ [Cur], Nonempty I] in
lemma interpol {F : ℋ (List (Fin 4) → X 4 → I → ℂ)}
    (hd : 0 < d) (hr : 0 ≤ r)
    (hb : ∀ w (t : ℋ (X 4)), N.Bd r t → Budget e (F w t))
    (hb' : ∀ t : ℋ (X 4), N.Bd r t → Budget (e-d) (F [] t))
    (hf : ∀ w i (t : ℋ (X 4)) (v : ℋ ℝ), N.Bd r (shift i t v) →
      Ev (∀ j, HasDerivAt (fun u => F w (shift i t u) j)
        (F (i::w) (shift i t v) j) v))
    (w : List (Fin 4)) (t : ℋ (X 4)) (ht : N.Bd r t) :
    Budget (e-d/2^w.length) (F w t) := by
  induction w generalizing t with
  | nil => simpa using hb' t ht
  | cons i w ih =>
    let q := d/2^w.length
    have hq : 0 < q := by unfold q; positivity
    let H : ℋ ℝ := N.val ^ (-q/2)
    have hh : Ev (0 < H) := by dominance!
    have moveH (v : ℋ ℝ) (hv : Ev (v ∈ Icc 0 H)) : N.Bd r (shift i t v) := by
      simp only [mem_Icc, Ev.and_iff] at hv
      unfold shift
      dominance!
    have der w : Ev (∀ v ∈ Icc 0 H, ∀ j, HasDerivAt (fun u => F w (shift i t u) j)
        (F (i::w) (shift i t v) j) v) :=
      Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv => hf _ _ _ _ (moveH v hv)
    have step : Ev (∃ y ∈ Icc 0 H, rss (F (i::w) t) * H ≤
        rss (F w (shift i t H)) + rss (F w t) + rss (F (i::i::w) (shift i t y)) * H^2) := by
      evt [hh, der w, der (i::w)] with h u v
      have l := landau (f := fun z => F w (shift i t z))
        (f' := fun z => F (i::w) (shift i t z))
        (f'' := fun z => F (i::i::w) (shift i t z)) h u v
      simpa [shift] using l
    obtain ⟨y, h⟩ := Ev.exists_iff.mp step
    obtain ⟨hy, h⟩ := Ev.and_iff.mp h
    rw [List.length_cons, pow_succ, ← show d / 2^w.length / 2 = d / (2^w.length*2) by ring]
    change Budget (e-q/2) _
    unfold Budget
    dominance! [(ih t ht).bd,
      (ih _ (moveH H (by evt [hh] with h; exact right_mem_Icc.mpr h.le))).bd,
      (hb (i::i::w) _ (moveH y hy)).bd, Ev.all (rss_nonneg (F (i::w) t))]

section
omit [Run]
variable {I : Type} [Fintype I]

lemma shift_der (i : Fin 4) (t : X 4) (v : ℝ) :
    HasDerivAt (shift i t) (axis (X 4) i) v := by
  simpa only [one_smul] using! ((hasDerivAt_id' v).smul_const (axis (X 4) i)).const_add t

def amp (w : List (Fin 4)) (k : X 4) (p : ℂ) : ℂ :=
  Complex.I ^ w.length * ((w.map k).prod • p)

lemma amp_der (w : List (Fin 4)) (k : X 4) (p : ℂ) (i : Fin 4) (t : X 4) (v : ℝ) :
    HasDerivAt (fun u => Torus.wave k (shift i t u) * amp w k p)
      (Torus.wave k (shift i t v) * amp (i::w) k p) v := by
  have hc : ContDiff ℝ 1 (Torus.wave k) := Torus.contDiff_wave contDiff_const contDiff_id
  have hd := ((hc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ (shift_der i t v))
  change HasDerivAt _ (pd i (Torus.wave k) (shift i t v)) _ at hd
  rw [Torus.pd_wave] at hd
  convert! hd.mul_const (amp w k p) using 1
  simp only [amp, List.length_cons, pow_succ, List.map_cons, List.prod_cons, Complex.real_smul,
    Complex.ofReal_mul]
  ring

def val [Trial] (x : X 4) (L : Mat 4 →L[ℝ] ℝ)
    (w : List (Fin 4)) (f : Met) (t : X 4) : ℝ :=
  (len x/freq)^w.length * L (pds w f (move x t))

lemma val_der [Trial] (x : X 4) (L : Mat 4 →L[ℝ] ℝ)
    (w : List (Fin 4)) (f : Met) (i : Fin 4) (t : X 4) (v : ℝ)
    (hf : CAt (1+w.length) f (move x (shift i t v))) :
    HasDerivAt (fun u => val x L w f (shift i t u))
      (val x L (i::w) f (shift i t v)) v := by
  have hm : HasDerivAt (fun u => move x (shift i t u)) ((len x/freq) • axis (X 4) i) v :=
    ((shift_der i t v).const_smul (len x/freq)).const_add x
  have hd := (((hf.pds w le_rfl).diff le_rfl).hasFDerivAt.comp_hasDerivAt _ hm)
  rw [map_smul] at hd
  change HasDerivAt _ (_ • pds (i::w) f (move x (shift i t v))) _ at hd
  have h := (L.hasFDerivAt.comp_hasDerivAt _ hd).const_mul ((len x/freq)^w.length)
  rw [map_smul, smul_eq_mul, ← mul_assoc, ← pow_succ] at h
  exact h

end

variable {x t : ℋ (X 4)} {f : ℋ (I → Met)} {p : ℋ (I → ℂ)} {k : ℋ (I → X 4)}
  {U : ℋ (MatC I)}

public lemma step_ne (hx : Ev (x ≠ 0)) (ht : N.Bd r t) (hr : r < 1) :
    Ev (move x t ≠ 0) :=
  (Kernel.segment_len hx ht hr (Ev.all (right_mem_segment ..))).1

lemma val_budget (hi : Few N I) (hx : Ev (x ≠ 0)) (ht : N.Bd r t) (hr : r < 1)
    (hf : One l 1 .sup e f) (L : Mat 4 →L[ℝ] ℝ) (w : List (Fin 4)) :
    Budget e (fun i => val x L w (f i) t) := by
  let y : ℋ _ := move x t
  have h := ((one_iff.mp (hf.pds hi (.const _) w)).2 y).clm L
  have hl := (Kernel.segment_len hx ht hr (Ev.all (right_mem_segment ..))).2.1
  let R' : ℋ ℝ := ((len x/freq)/len y)^w.length
  have rb : N.Bd (-(w.length : ℝ)) R' := by
    have c : N.Bd (-1) ((len x/freq)/len y) := by dominance! [power_info]
    simpa using c.pow w.length
  refine Budget.of_le (((rb.norm.mul h.bd).mono (by price))) ?_
  evt [step_ne hx ht hr] with hy
  rw [← rss_mul]
  apply le_of_eq
  congr 1
  funext i
  have hn : len y ≠ 0 := len_ne_zero.mpr hy
  rw [map_smul, smul_eq_mul, ← mul_assoc]
  simp [R', div_pow, hn, val, y]

lemma amp_budget (hk : ∀ i : ℋ I, N.Bd 0 (k i)) (hp : Budget e p)
    (w : List (Fin 4)) : Budget e (fun i => amp w (k i) (p i)) := by
  apply hp.point
  intro i
  have prod : N.Bd 0 (w.map (k i)).prod := by
    induction w with
    | nil => simp only [List.map_nil, List.prod_nil]; dominance
    | cons j w ih =>
      simp only [List.map_cons, List.prod_cons]
      dominance [hk i, Ev.all (norm_le_pi_norm (k i) j)]
  unfold amp
  dominance

lemma edge (hi : Few N I) (hx : Ev (x ≠ 0)) (hu : Ev (Orth U))
    (hr : 0 ≤ r) (hr' : r < 1) (hd : 0 < d)
    (hf : One l 1 .sup e f) (hk : ∀ i : ℋ I, N.Bd 0 (k i))
    (L : Mat 4 →L[ℝ] ℝ) (h : ∀ t : ℋ (X 4), N.Bd r t →
      Read U e d (fun i => L (f i (move x t))) (mode k t p))
    (w : List (Fin 4)) (ht : N.Bd r t) :
    Read U e (d/2^w.length) (fun i => val x L w (f i) t)
      (mode k t (fun i => amp w (k i) (p i))) := by
  apply Read.of_actual (by positivity) hu (val_budget hi hx ht hr' hf L w)
  let F : ℋ _ := fun w t => rotate U (fun i => val x L w (f i) t) -
    mode k t (fun i => amp w (k i) (p i))
  refine interpol (F := F) hd hr ?_ ?_ ?_ w t ht
  · have hp : Budget e p := by simpa [mode_zero] using (h 0 .zero).est
    intro w t ht
    refine Budget.sub ?_ ((amp_budget hk hp w).mode k t)
    refine (val_budget hi hx ht hr' hf L w).bd.congr ?_
    evt [hu] with hu
    exact (hu.rss_rotate _).symm
  · intro t ht
    simpa [F, val, amp] using (h t ht).error
  · intro w i t v hv
    have hc : Ev (∀ j y, y ≠ 0 → CAt (1+w.length) (f j) y) :=
      Ev.forall_dep.mpr fun j => by
        simpa using ((one_iff.mp hf).1 j).reg.cAt (1+w.length)
    evt [hc, step_ne hx hv hr'] with hc hy
    intro j
    refine HasDerivAt.sub ?_ (amp_der ..)
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hj := val_der x L w (f j) i t v (hc j _ hy)
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hj).const_mul _

lemma ratio_pow (hx : Ev (x ≠ 0)) (ht : N.Bd r t) (hr : r < 1) (n : ℕ) :
    N.Bd (r-1) ((len (move x t)/len x)^n - 1) := by
  let z : ℋ ℝ := len (move x t)/len x
  change N.Bd _ (z^n-1)
  have h : N.Bd (r-1) (z-1) := Kernel.ratio hx ht hr
  induction n with
  | zero => simp only [pow_zero, sub_self]; exact .zero
  | succ n ih =>
    have : N.Bd (r-1) ((z^n-1) * z + (z-1)) := by dominance
    exact this.congr (Ev.all (by intro; ring))

public lemma jet {p : ℋ (I → Mat 4)}
    (hi : Few N I) (hx : Ev (x ≠ 0)) (hu : Ev (Orth U))
    (hr : 0 ≤ r) (hd : 0 < d) (hd' : d ≤ 1-r)
    (hf : One l 1 .sup e f) (hk : ∀ i : ℋ I, N.Bd 0 (k i))
    (h : ∀ i j (t : ℋ (X 4)), N.Bd r t →
      Read U e d (fun a => f a (move x t) i j) (mode k t (fun a => p a i j)))
    (s : Tay.Slot) (ht : N.Bd r t) :
    Read U e (d/4) (fun i => Tay.scale freq⁻¹ (Tay.jetop (move x t) (f i)) s)
      (mode k t (fun i => Tay.plane (k i) (Tay.cx (p i)) s)) := by
  let L := Mat.getCLM s.2
  have hg : d/4 ≤ d/2^s.1.word.length := by
    cases s.1 <;> simp only [Tay.Dr.word, List.length_cons, List.length_nil, Nat.reduceAdd] <;> price
  have he := (edge hi hx hu hr (by price) hd hf hk L (h s.2.1 s.2.2) s.1.word ht).mono
    le_rfl (sub_le_sub_left hg _)
  let v : ℋ ℝ := (len (move x t)/len x)^s.1.word.length
  have hv : N.Bd (r-1) (v-1) := ratio_pow hx ht (by price) _
  have herr : N.Bd (0-d/4) ((v : ℂ)-1) := by
    simp only [← Complex.ofReal_one, ← Complex.ofReal_sub]
    dominance
  have a := he.mul_approx (by dominance) (by dominance) herr
  simp only [zero_add, one_mul] at a
  refine a.congr ?_ (Ev.all rfl)
  have hc : Ev (∀ i y, y ≠ 0 → CAt 2 (f i) y) := Ev.forall_dep.mpr fun i => by
    simpa using ((one_iff.mp hf).1 i).reg.cAt 2
  evt [hx, hc, step_ne hx ht (by price)] with hx hc hy
  funext i
  rw [Tay.jetop_eq hy (hc i _ hy)]
  change v * ((len x/freq)^s.1.word.length * _) =
    freq⁻¹^s.1.word.length * (len (move x t)^s.1.word.length * L (pds _ _ _))
  rw [← mul_assoc, ← mul_assoc]
  unfold v
  rw [← mul_pow, div_mul_div_cancel₀ (len_ne_zero.mpr hx), div_pow]
  ring
end Edge

/-! ## Test jets and parity -/

section

variable {s : ℋ Spectrum} {x : ℋ (X 4)}
  {a : ℋ (I × Bool → Met)} {q : ℋ (PlaneList I)}
  {U : ℋ (MatC (I × Bool))}

omit [∀ [Cur], Nonempty I] in
public lemma scaled (ha : One 1 1 .sup (-1) a) :
    One 1 1 .sup 0 (fun i => freq • a i) :=
  (ha.smul power_info.1.bd).up (by price)

public lemma test_jet (hx : Ev (x ≠ 0)) (hs : Spectrum.Regular N s) (hi : Few N (I × Bool))
    (ha : One 1 1 .sup 0 a) (ht : PlaneList.Test N s x a U q)
    (r : Tay.Slot) {z : ℋ (X 4)} (hz : N.Bd 0.1 z) :
    Read U 0 0.2
      (fun i => Tay.scale freq⁻¹ (Tay.jetop (move x z) (a i)) r)
      (mode (wave s x q) z (fun i => Tay.plane (wave s x q i) (Tay.cx (pol s x q i)) r)) := by
  rw [show (0.2 : ℝ) = (1-2*0.1)/4 by price]
  refine Edge.jet (p := pol s x q) hi hx (orth ht) (by price) (by price) (by price)
    ha (fun i => (test_hard ht hx hs i).bd) ?_ r hz
  exact fun i j z => test_value ht (one_iff.mp ha).2 i j (by price) (by price)

lemma simple_read {C : ℋ MOp}
    (hc : Simple C)
    (hx : Ev (x ≠ 0)) (hs : Spectrum.Regular N s) (hi : Few N (I × Bool))
    (ha : One 1 1 .sup 0 a) (ht : PlaneList.Test N s x a U q) (i j : Fin 4) :
    ∃ p : ℋ (I × Bool → ℝ), Read U 0 1 (fun k => C (a k) x i j) (fun k => p k) := by
  rcases hc with hc|⟨m, h, hc⟩
  · have r := test_value ht (one_iff.mp ha).2 i j (le_refl 0) (by price) (t := 0) .zero
    simp only [move_zero, mode_zero, mul_zero, sub_zero] at r
    exact ⟨fun k => pol s x q k i j, r.congr (by evt [hc] with h; rw [h]; rfl) (Ev.all rfl)⟩
  exact ⟨fun k => apply m x (freq • wave s x q k) (pol s x q k) i j,
    mass_read h hc hx hs hi ha ht i j⟩

public lemma parity {c : ℋ Cell} (hs : Spectrum.Regular N (spectrum c))
    (hi : Few N (I × Bool)) (ha : Clear c a) : Parity a := by
  intro C hc i u v w t x
  by_cases hz : Ev (x = 0)
  · refine Scale.Bd.zero.congr ?_
    evt [hz] with h
    simp [h, Tay.jetop_zero]
  have hx := Ev.not_iff.mpr hz
  obtain ⟨U, q, ht⟩ := ha.test x hx
  obtain ⟨p, hp⟩ := simple_read hc hx hs hi (scaled ha.size) ht w t
  have r := test_jet hx hs hi (scaled ha.size) ht (.one i, u, v) (z := 0) .zero
  simp only [move_zero, mode_zero] at r
  have e := pair_error (orth ht) r (hp.mono le_rfl (by price))
  refine (((power_info.1.lo.inv).mul e).mono (by price)).congr ?_
  refine Ev.all ?_
  intro
  have h : pair
      (fun j => Tay.plane (wave (spectrum c) x q j) (Tay.cx (pol (spectrum c) x q j)) (.one i, u, v))
      (fun j => (p j : ℂ)) = 0 := by
    simp [pair, Tay.plane, Tay.expo, Tay.deg, Tay.Dr.word, Tay.cx]
  rw [h, sub_zero, Finset.mul_sum]
  simp [Tay.deg, Tay.Dr.word, Tay.scale, mul_left_comm, freq_pos.ne']

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze
