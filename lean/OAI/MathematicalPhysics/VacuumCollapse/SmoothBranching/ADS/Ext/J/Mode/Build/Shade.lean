module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build.Carry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Restricting the inversion

As in the hard bands of jbelt, the plane inversion carries finer
spectral information. We give an inheritance criterion: if the two
scalar oscillator operators detect a spectral subspace in the broad
window, inversion preserves that subspace (assuming this for the
retained coordinate and assuming some stability operations).
We go through light reduction on the plane; multiplication by
analytic coefficients uses radial Taylor. The property survives
the contracting iterations.

We also verify the scalar criterion for ordinary sectors
(level and clock-angle localization in valuation), in a version
with prices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped KArith
open ZoomCalc
open scoped Matrix ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

-- Use a common list of background assumptions for these proofs.

set_option linter.unusedSectionVars false

variable [Zoom] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
variable [ProfileTheory] [PlaneTheory] [LightTheory]
variable [EnergyTheory]

variable {p : Plane} {w R : ℝ} {l : Label} {P : (K4 → KC) → Prop}

/-! ## Multiplication -/

/-- Radial Taylor truncation. -/
def strikeThrough (v : K4 → KC) (n : ℕ) (X : K4) :=
  ∑ j ∈ Finset.range n, X 2 ^ j • stripe v j (X 3)

theorem exists_sleeve_price {v : K4 → KC} {r} (hv : Sleeve r w v) :
    ∃ a, ∀ x ∈ disc r 0, ∀ s, Price a (v (section4 x s)) := by
  obtain ⟨q,hq⟩ := exists_lt r
  have hc : CompactZ (Set.Icc (0:K) (2*K.pi)) := by
    rw [← Set.uIcc_of_le Plane.two_kpi_pos.le, ← boxZ_set_k]
    exact MeasureZ.compact_set _
  obtain ⟨a,ha⟩ := ((boxZ (-(mon q)) (mon q)).compact_set.prod hc).exists_price_image
    ((liftsOn_section (.fst .id) (.snd .id)).post hv.lifts)
  refine ⟨a, fun x hx s => hv.still.flo.price_of_section _ fun t ht => ha (x,t) ⟨?_,ht⟩⟩
  rw [boxZ_set_k, Set.uIcc_of_le (neg_le_self (mon_pos q).le)]
  rw [mem_disc,sub_zero] at hx
  exact abs_le.mp (price_mon_all_iff.mp hx.price q hq).le

theorem price_strikeThrough {v : K4 → KC} {a r q} (hv : Sleeve r w v)
    (ha : ∀ x ∈ disc r 0, ∀ s, Price a (v (section4 x s)))
    (hq : r < q) {X : K4} (hx : Price q (X 2)) (n : ℕ) :
    Price (a + n*(q-r)) (v X - strikeThrough v n X) := by
  rw [← hv.still.section_eq X]
  exact Stripe.taylor ((hv.hol 0 (X 3)).comp (.pair .id (.const _))
    (fun _ hz => ⟨hz, mem_disc_self⟩)) (fun _ hz => ha _ hz _) hq hx n

structure Shade (p : Plane) (w R : ℝ) (l : Label) (P : (K4 → KC) → Prop) : Prop
    extends Span p w R R l where
  stable : Stable w R l P

namespace Shade

variable {u v : K4 → KC} {f g : MF}

/-- Scalar membership. -/
structure Has (_ : Shade p w R l P) (u : K4 → KC) : Prop where
  wide : Wide R l u
  ok : P u

/-- Matrix membership. -/
structure HasM (_ : Shade p w R l P) (f : MF) : Prop where
  wide : Wide R l f
  each : Each P f

variable {s : Shade p w R l P}

namespace Has

theorem zero : s.Has 0 := ⟨.zero,s.stable.zero⟩

theorem congr (hu : s.Has u) (h : ∀ X, u X = v X) : s.Has v := funext h ▸ hu

theorem add (hu : s.Has u) (hv : s.Has v) : s.Has (fun X => u X + v X) :=
  ⟨hu.wide.add hv.wide,s.stable.add hu.wide hv.wide hu.ok hv.ok⟩

theorem sum {ι : Type} (a : Finset ι) {u : K4 → ι → KC}
    (h : ∀ i, s.Has (fun X => u X i)) :
    s.Has (fun X => ∑ i ∈ a, u X i) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i a hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem scale (hu : s.Has u) (a : KC) : s.Has (fun X => a * u X) :=
  ⟨hu.wide.const_smul a,s.stable.smul _ hu.wide hu.ok⟩

theorem div (hu : s.Has u) (a : KC) : s.Has (fun X => u X / a) :=
  (hu.scale a⁻¹).congr fun _ => by rw [mul_comm,div_eq_mul_inv]

theorem neg (hu : s.Has u) : s.Has (fun X => - u X) :=
  (hu.scale (-1)).congr fun _ => neg_one_mul _

theorem sub (hu : s.Has u) (hv : s.Has v) : s.Has (fun X => u X - v X) :=
  (hu.add hv.neg).congr fun _ => (sub_eq_add_neg ..).symm

theorem D (hu : s.Has u) (i) : s.Has (Cal.D i u) :=
  ⟨hu.wide.D s.charge i,s.stable.deriv i hu.wide hu.ok⟩

theorem x (hu : s.Has u) : s.Has (fun X => X 2 • u X) :=
  ⟨hu.wide.sleeve_smul (r:=0) .x (s.low.mono (by karith [s.nonneg])),
    s.stable.radial hu.wide hu.ok⟩

theorem pow (hu : s.Has u) (n : ℕ) : s.Has (fun X => X 2 ^ n • u X) := by
  induction n with
  | zero => simpa only [pow_zero,one_smul]
  | succ n ih => simpa only [pow_succ', mul_smul] using ih.x

theorem angular (hu : s.Has u) {a : K → KC} (ha : UniformZ w a) (per : Plane.Wraps a) :
    s.Has (fun X => a (X 3) * u X) :=
  ⟨hu.wide.sleeve_mul (r:=0) (.angle (ha.mono' s.geometry) per)
    (s.low.mono (by karith [s.nonneg])), s.stable.angular ha per hu.wide hu.ok⟩

theorem strike (hu : s.Has u) {r} (hv : Sleeve r w v) (n) :
    s.Has (fun X => strikeThrough v n X * u X) := by
  simp only [strikeThrough, Finset.sum_mul, smul_mul_assoc]
  exact sum _ fun j => (hu.angular (hv.stripe j) (hv.still.stripe_period j)).pow j

theorem sleeve (hu : s.Has u) {r} (hr : r < -R) (hv : Sleeve r w v) :
    s.Has (fun X => v X * u X) := by
  have wide := hu.wide.sleeve_mul (hv.mono le_rfl s.geometry) (s.low.mono (by karith [hr,s.nonneg]))
  refine ⟨wide,s.stable.closed wide fun b => ?_⟩
  obtain ⟨a, ha⟩ := exists_sleeve_price hv
  obtain ⟨c, hc⟩ := hu.wide.toProfile.exists_price
  obtain ⟨n, hn⟩ := (grows (sub_pos.mpr hr) a (b-c)).exists
  refine ⟨_,(hu.strike hv n).wide,(hu.strike hv n).ok,fun X => ?_⟩
  simp only [Pi.sub_apply, ← sub_mul]
  by_cases z : u X = 0
  · rw [z,mul_zero]
    exact .zero
  exact ((price_strikeThrough hv ha hr (s.support hu.wide.within X z) n).mul
    (hc.apply X)).mono (by karith [hn])

end Has

namespace HasM

theorem entry (hf : s.HasM f) (i j) : s.Has (fun X => f X i j) :=
  ⟨hf.wide.entry i j,hf.each i j⟩

theorem matrix (h : ∀ i j, s.Has (fun X => f X i j)) : s.HasM f :=
  ⟨.matrix fun i j => (h i j).wide,fun i j => (h i j).ok⟩

theorem zero : s.HasM 0 := matrix fun _ _ => .zero

theorem add (hf : s.HasM f) (hg : s.HasM g) : s.HasM (f+g) :=
  matrix fun i j => (hf.entry i j).add (hg.entry i j)

theorem sub (hf : s.HasM f) (hg : s.HasM g) : s.HasM (f-g) :=
  matrix fun i j => (hf.entry i j).sub (hg.entry i j)

theorem smul (hf : s.HasM f) (a : KC) : s.HasM (a • f) :=
  matrix fun i j => (hf.entry i j).scale _

theorem jet (hf : s.HasM f) (a) : s.Has (fun X => jet4 f X a) :=
  jet4_induction _ hf.entry (fun h => h.D) _

theorem boost (hf : s.HasM f) (ξ a) : s.Has (fun X => Build.boost ξ f X a) := by
  cases a with
  | v i j => exact hf.entry i j
  | d => exact (hf.jet _).add ((hf.jet _).scale _)
  | dd =>
    exact (((hf.jet _).add ((hf.jet _).scale _)).add ((hf.jet _).scale _)).sub
      ((hf.jet _).scale _)

theorem push (hf : s.HasM f) {r} (hr : r < -R) {G : Rest} (h : G.Coat r w) (ξ) :
    s.HasM (Build.push G ξ f) := by
  refine matrix fun i j => ?_
  simp only [push_apply h.toValid ξ hf.wide.reg]
  exact Has.sum Finset.univ fun a => (hf.boost ξ a).sleeve hr
    ((Invoice.kernel_L a i j).recipe.sleeve h.field.base)

theorem L (hf : s.HasM f) : s.HasM (p.rest.L f) := by
  rw [← push_plain]
  obtain ⟨r,hr⟩ := exists_lt (-R)
  exact hf.push hr (s.plane.fieldTape.coat r) 0

end HasM

/-! ## Light elimination -/

local notation "Weft" => Sleeve (-R-1) w

theorem Has.mul (hu : s.Has u) (hv : Weft v) :
    s.Has (fun X => v X * u X) :=
  hu.sleeve (by karith) hv

theorem Has.right (hu : s.Has u) (hv : Weft v) :
    s.Has (fun X => u X * v X) :=
  (hu.mul hv).congr fun _ => mul_comm ..

variable {a : K4 → K}

theorem Has.ks (hu : s.Has u) (ha : Weft a) :
    s.Has (fun X => a X • u X) :=
  (hu.mul ha.ofK).congr fun _ => cast_smul _ _

theorem pol (ha : Weft a) (σ i) : Weft (fun X => Plane.pol σ (a X) i) := by
  fin_cases i
  · exact ((Sleeve.const σ).mul ha).smul (.const _)
  · exact .const 0
  · exact .const 1
  · exact .const 0

theorem circ (ha : Weft a) (σ i j) : Weft (fun X => Plane.circ σ (a X) i j) := by
  simp only [Plane.circ,Matrix.of_apply,div_eq_mul_inv]
  exact ((pol ha _ _).mul (pol ha _ _)).mul (.const _)

section
variable (s)
include s

theorem A : Weft (fun X => p.A (X 3)) :=
  .angle s.plane.A_reg.uniform s.plane.A_reg.wraps

theorem iA : Weft (fun X => (p.A (X 3))⁻¹) :=
  s.A.inv fun _ => (s.plane.bounds.A_unit _).exactPrice

theorem dA : Weft (fun X => difZ p.A (X 3) 1) :=
  .angle (s.plane.A_reg.uniform.difZ_dir 1) s.plane.A_reg.dif_periodic

theorem B : Weft (fun X => p.B (X 3)) :=
  .angle s.plane.B_reg.uniform s.plane.B_reg.wraps

theorem iRate : Weft (fun X => (p.clockRate (X 3))⁻¹) := by
  simp only [Plane.clockRate,one_div,inv_inv]
  exact (Sleeve.const _).mul
    ((Sleeve.angle s.plane.ρ_reg.uniform s.plane.ρ_reg.wraps).pow _)

end

theorem rate (s : Shade p w R l P) : Weft (fun X => p.clockRate (X 3)) := by
  have h (X : K4) : ExactPrice 0 (p.clockRate (X 3))⁻¹ := by
    unfold Plane.clockRate
    zprice [s.plane.bounds.Φ.exactPrice,(s.plane.bounds.ρ_unit (X 3)).exactPrice]
  simpa only [inv_inv] using s.iRate.inv h

namespace Has

theorem den (hu : s.Has u) (σ) : s.HasM (p.toneDen σ u) :=
  HasM.matrix fun i j => (hu.right (circ s.iA σ i j)).ks (s.A.mul s.rate)

private theorem offset (s : Shade p w R l P) :
    Weft (fun X => l.b - p.B (X 3)*X 2*l.q) :=
  (Sleeve.const _).sub ((s.B.mul .x).mul (.const _))

theorem osc (hu : s.Has u) (σ) : s.Has (p.osc l σ u) := by
  unfold Plane.osc
  simp only [div_eq_mul_inv]
  have c : Weft (fun X => p.C (X 3)) :=
    .angle s.plane.C_reg.uniform s.plane.C_reg.wraps
  have g := ((hu.D 3).scale 2).add (hu.ks (s.dA.mul s.iA))
  exact (((hu.ks (((((offset s).mul s.iA).pow _).sub
    ((c.mul (Sleeve.x.pow _)).mul (.const _))).sub
    (((Sleeve.const _).mul s.B).mul s.iA))).sub ((hu.D 2).D 2)).sub
      ((g.scale _).ks (.const _))).ks s.iRate

theorem circD (hu : s.Has u) (σ) : s.Has (p.circD l σ u) := by
  unfold Plane.circD
  simp only [div_eq_mul_inv]
  exact (hu.D 2).sub (hu.ks (((Sleeve.const _).mul (offset s)).mul s.iA))

theorem extend (hu : s.Has u) (σ) : s.HasM (p.extend l σ u) := by
  have v : s.Has (mixed p l σ u) := ((hu.circD σ).scale _).div _
  have d : Weft (fun X => difZ p.A (X 3) 1 / p.A (X 3)) := by
    simp only [div_eq_mul_inv]; exact s.dA.mul s.iA
  let e := ![0,0,0,(1:KC)]
  refine HasM.matrix fun i j => ?_
  have t : Weft (fun X => EE.sym (Plane.pol σ (p.A (X 3))) e i j) :=
    ((pol s.A σ i).mul (.const _)).add ((Sleeve.const _).mul (pol s.A σ j))
  exact ((hu.right (circ s.A σ i j)).add ((v.div _).right t)).add
    ((((((v.circD σ).add (hu.ks d)).scale _).div _).div _).right (.const _))

end Has

namespace HasM

theorem component (hf : s.HasM f) (σ) : s.Has (p.component σ f) :=
  Has.sum Finset.univ fun i => Has.sum Finset.univ fun j => (hf.entry i j).mul (circ s.iA (-σ) i j)

theorem get (hf : s.HasM f) (σ) : s.Has (p.toneGet σ f) := by
  unfold Plane.toneGet
  simp only [mul_inv]
  exact (Has.sum Finset.univ fun i => Has.sum Finset.univ fun j =>
    (hf.entry i j).mul (circ s.A (-σ) i j)).ks (s.iA.mul s.iRate)

private theorem pivot (s : Shade p w R l P) :
    Weft (fun X => -(2 * p.A (X 3) * l.q ^ 2)⁻¹) := by
  simp only [mul_inv]
  exact (((Sleeve.const _).mul s.iA).mul (.const _)).neg

theorem trace (hf : s.HasM f) : s.HasM (p.traceFix l f) := by
  have t := (hf.entry 3 3).ks (pivot s)
  refine matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> try exact .zero
  · exact t.ks (s.A.pow 2)
  · exact t

theorem mix (hf : s.HasM f) : s.HasM (p.mixFix l f) := by
  unfold Plane.mixFix
  simp only [div_eq_mul_inv,mul_inv]
  have a := (hf.entry 0 3).ks (s.A.mul (.const (l.q^2)⁻¹))
  have b := (hf.entry 2 3).ks (s.iA.mul (.const (l.q^2)⁻¹))
  refine matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> first | exact .zero | exact a | exact b

theorem last (hf : s.HasM f) : s.HasM (p.lastFix l f) := by
  refine matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> try exact .zero
  exact (((hf.entry 0 0).ks (s.A.pow _)).add (hf.entry 2 2)).ks (pivot s)

theorem aux (hf : s.HasM f) : s.HasM (p.aux l f) :=
  have m := hf.trace.add (hf.trace.L.add hf).mix
  m.add (m.L.add hf).last

theorem forcing (hf : s.HasM f) (σ) : s.Has (p.forcing l σ f) :=
  (hf.aux.L.add hf).get σ

end HasM

end Shade

variable {f g u Y : MF} {a b : KC} {c : ℝ}

namespace Span

variable (h : Span p w R R l)
include h

theorem light : p.LightLaws l :=
  (LightTheory.plane h.plane).light h.charge

theorem all : Shade p w R l (fun _ => True) :=
  ⟨h, by constructor <;> intros <;> trivial⟩

theorem has {v} (hv : Wide R l v) : h.all.Has v :=
  ⟨hv,trivial⟩

theorem osc {v} (hv : Wide R l v) (σ) : Wide R l (p.osc l σ v) :=
  ((h.has hv).osc σ).wide

theorem component (hu : Wide R l u) (σ) : Wide R l (p.component σ u) :=
  ((show h.all.HasM u from ⟨hu, fun _ _ => trivial⟩).component σ).wide

end Span

theorem den_zero (p : Plane) (σ) : p.toneDen σ 0 = 0 := by
  funext X; simp [Plane.toneDen]

namespace Shade

variable (s : Shade p w R l P) (rule : OscRule p R l P)
include rule

/-- Plane inheritance by light elimination. -/
theorem recovery (hf : s.HasM f) (sf : SymF f)
    (hu : Wide R l u) (lu : Light u) (eqn : keepOff 1 (p.rest.L u+f) = 0) :
    s.HasM u := by
  obtain ⟨eu,e1,e2⟩ := s.light.recover hf.wide.toProfile sf hu.toProfile lu (r:=0) (v:=0)
    (by rw [den_zero,den_zero,add_zero,eqn])
  have step (σ) (hσ : σ = 1 ∨ σ = -1) (e :
      p.osc l σ (p.component σ u) + p.forcing l σ f = 0) :
      s.HasM (p.extend l σ (p.component σ u)) := by
    have cw := s.component hu σ
    apply Has.extend
    refine ⟨cw, rule hσ cw ?_⟩
    rw [eq_neg_of_add_eq_zero_left e]
    exact (hf.forcing σ).neg.ok
  rw [eu]
  exact (hf.aux.add (step _ (.inl rfl) e1)).add (step _ (.inr rfl) e2)

theorem plays (slot : s.HasM Y) (light : Light Y)
    (sol : Plays p.rest R R l Y f a u b) (hf : s.HasM f) (sf : SymF f) :
    s.HasM u := by
  exact s.recovery rule (hf.sub (slot.smul b)) (sf.sub (light.sym.const_smul b))
    sol.w sol.light
    (by rw [← add_sub_assoc,keepOff_sub,sol.eqn,keepOff_smul,light.keepOff,sub_self])

variable {G : Rest} {d r : ℝ} {ξ k : Label}

theorem reverb (slide : Slide p w R l p.rest G Y c d ξ k)
    (hr : r < -R) (coat : G.Coat r w) (slot : Each P Y)
    (sol : Plays p.rest R R l Y (f + feed p.rest G ξ u) a u b)
    (hf : s.HasM f) (sf : SymF f) (ha : Y = 0 → a = 0) :
    s.HasM u := by
  have tile : Tile R R l f := ⟨hf.wide,sf⟩
  let z := relax p.rest Y (feed p.rest G ξ) f a
  have iter (n) : s.HasM (z n).1 := by
    induction n with
    | zero => exact .zero
    | succ n ih =>
      exact s.plays rule ⟨slide.base.slot,slot⟩ slide.base.slot_light
        (slide.reverb.succ tile ha n) (hf.add ((ih.push hr coat ξ).sub ih.L))
        (sf.add (slide.reverb.feeds (slide.reverb.tile tile ha n)).sym)
  obtain ⟨v,pf,pa⟩ := tile.some_price a
  refine ⟨sol.w,fun i j => s.stable.closed (sol.w.entry i j) fun t => ?_⟩
  obtain ⟨n,hn⟩ := (grows slide.step (v-c-0) t).exists
  have h : Price t (u - (z n).1) := ((slide.reverb.estimate tile ha sol pf pa n).mono hn).fst
  exact ⟨_,(iter n).wide.entry i j,(iter n).each i j,fun X => (h.apply X).entry i j⟩

end Shade

theorem Slide.still {G H : Rest} {d}
    (slide : Slide p w R l G H Y c d 0 l) :
    Route H R R l Y c := by
  simpa only [zero_carry] using slide.route

theorem Slide.inheritance {G : Rest} {d r}
    (slide : Slide p w R l p.rest G Y c d 0 l)
    (hr : r < -R) (coat : G.Coat r w) :
    Inheritance p G w R l Y := by
  intro P stable rule slot f a wf sf ha hf
  have s : Shade p w R l P := ⟨slide.toSpan,stable⟩
  have sol := slide.still.ans ⟨wf,sf⟩ ha
  exact (s.reverb rule slide hr coat slot
    (by rw [feed_plain]; exact sol.to_diff p.rest) ⟨wf,hf⟩ sf ha).each

/-! ## Carried coordinate

When a fresh nearby frequency is pinned by carrying a dual from an
exactly resonant frequency, check the spectral membership of the pin
by perturbation on the plane itself. In fact, invert with the shift
going back toward the resonance; the carried *wave* then solves with
zero residual. Read off the carried dual from the wave.
-/

theorem dual_eq_den (p : Plane) (n : Note) :
    p.dual n = p.toneDen n.spin (p.basis n) := by
  funext X
  simp only [Plane.dual,Plane.toneDen,Plane.clockRate,one_mul,div_eq_mul_inv]

theorem Tone.read {n} (h : Tone p w R R n) (ξ) :
    carry ξ (p.dual n) =
      p.toneDen n.spin (p.component n.spin (carry ξ (p.wave n))) := by
  have e : p.component n.spin (p.wave n) = p.basis n :=
    (h.light.component_ext h.voice.spin _).1
  rw [dual_eq_den,← e]
  funext X
  simp only [carry, Plane.toneDen, Plane.component, EE.pair_smul]
  rw [smul_comm (ξ.carrier X), mul_smul (ξ.carrier X)]

theorem Shade.shift {n ξ d}
    (s : Shade p w R l P) (rule : OscRule p R l P)
    (h : Tone p w R R n) (e : p.Λ n = 0)
    (slide : Slide p w R l p.rest p.rest Y c d ξ n.lab) (slot : Each P Y) :
    s.HasM (carry (-ξ) (p.dual n)) := by
  let goal := listen (carry ξ Y) (p.wave n)
  have t : Plays p.rest R R n.lab (carry ξ Y) (carry ξ 0) goal (p.wave n) 0 :=
    Plays.mk' h.wave h.analysis.wave_light
      (by rw [carry_zero,add_zero,h.analysis.density,e,mul_zero,zero_smul,zero_smul])
      rfl fun _ => rfl
  obtain ⟨r,hr⟩ := exists_lt (-R)
  rw [h.read]
  exact ((s.reverb rule slide hr (s.plane.fieldTape.coat r) slot
    (t.unshift slide.link p.rest) .zero .zero
    (fun z => by unfold goal; rw [z,carry_zero,listen_zero_left])).component _).den _

/-! ## Prices for scalar corrections -/

variable {x y : K4 → KC} {σ : K}

theorem light_den (p : Plane) (σ x) : Light (p.toneDen σ x) where
  sym := SymF.iff.mpr fun X i j => by
    simp only [Plane.toneDen,Matrix.smul_apply,Plane.circ,Matrix.of_apply]
    rw [mul_comm (Plane.pol ..)]
  row X j := by
    simp only [Plane.toneDen,Matrix.smul_apply,Plane.circ,Matrix.of_apply]
    rw [show Plane.pol σ _ 1 = 0 from rfl, zero_mul, zero_div,smul_zero,smul_zero]

theorem price_spin (h : σ = 1 ∨ σ = -1) : Price 0 σ := by
  rcases h with rfl | rfl
  · exact .one
  · exact Price.one.neg

theorem price_weight (hp : p.Valid w) (s : K) : Price 0 (p.A s * p.clockRate s) := by
  simpa only [Plane.clockRate,one_mul,div_eq_mul_inv] using price_dual_scale hp s

theorem price_iA (hp : p.Valid w) (s : K) : Price 0 (p.A s)⁻¹ := by
  zprice [(hp.bounds.A_unit s).exactPrice]

theorem price_den (hp : p.Valid w) (hs : Price 0 σ) (hx : Price c x) :
    Price c (p.toneDen σ x) :=
  fun X => ((price_weight hp _).smul
    ((hx.apply X).smul (price_circ hs (price_iA hp _)))).mono (by karith)

theorem price_component (hp : p.Valid w) (hs : Price 0 σ) (hu : Price c u) :
    Price c (p.component σ u) :=
  fun X => (price_pair (price_circ hs.neg (price_iA hp _)) (hu.apply X)).mono (by karith)

theorem component_sub (p : Plane) (σ f g) :
    p.component σ (f-g) = p.component σ f - p.component σ g := by
  funext X
  simp only [Plane.component,EE.pair,Pi.sub_apply,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem den_sub (p : Plane) (σ x y) :
    p.toneDen σ (x-y) = p.toneDen σ x - p.toneDen σ y := by
  funext X
  simp only [Plane.toneDen,Pi.sub_apply,sub_smul,smul_sub]

namespace Span

variable (h : Span p w R R l)
include h

theorem tile_negDen (hx : Wide R l x) (σ) : Tile R R l (-p.toneDen σ x) :=
  ⟨((h.has hx).den σ).wide.neg,(light_den ..).sym.neg⟩

variable (hs : σ = 1 ∨ σ = -1) (hx : Wide R l x)
include hs hx

theorem extend (Y) :
    Plays p.rest R R l Y (-p.toneDen σ (p.osc l σ x)) (listen Y (p.extend l σ x))
      (p.extend l σ x) 0 :=
  Plays.mk' ((h.has hx).extend _).wide (h.light.extension hs hx.toProfile).2
    (by rw [keepOff_add,keepOff_neg,(light_den ..).keepOff,h.light.density hs hx.toProfile,
      add_neg_cancel,zero_smul])
    rfl fun _ => rfl

theorem osc_vacant (base : Route p.rest R R l 0 c)
    {d} (px : Price d (p.osc l σ x)) : Price (d-c) x := by
  rw [← (h.light.component_ext hs x).1]
  exact price_component h.plane (price_spin hs) (base.quote (h.extend hs hx 0)
    (h.tile_negDen (h.osc hx _) _) (price_den h.plane (price_spin hs) px).neg
    (by rw [listen_zero_left]; exact .zero)).fst

omit hs hx in
theorem osc_zero (base : Route p.rest R R l 0 c) : OscPrice p R l (fun f => f = 0) := by
  refine ⟨c,?_⟩
  rintro σ hs x _ hx _ rfl d e
  rw [sub_zero] at e
  exact ⟨_, .zero,rfl,by rw [sub_zero]; exact h.osc_vacant hs hx base e⟩

end Span

/-- A plane pass automatically gives a priced variant of
the oscillator criterion. -/
theorem Shade.osc_price (s : Shade p w R l P) (rule : OscRule p R l P)
    (base : Route p.rest R R l Y c) (slot : Each P Y) :
    OscPrice p R l P := by
  refine ⟨c,?_⟩
  intro σ hs x y hx hy py d hd
  have tile := s.tile_negDen hy σ
  let a := listen Y (p.extend l σ x)
  have sol := base.ans tile (a:=a) (fun e => by unfold a; rw [e,listen_zero_left])
  have ok := (show s.Has y from ⟨hy,py⟩).den σ
  have v := (s.plays rule ⟨base.slot,slot⟩ base.slot_light sol
    (HasM.matrix fun i j => (ok.entry i j).neg) tile.sym).component σ
  refine ⟨_,v.wide,v.ok,?_⟩
  have fee := base.quote ((s.extend hs hx Y).sub sol base.valid)
    ((s.tile_negDen (s.osc hx _) _).sub tile)
    (by rw [← neg_sub',← den_sub]; exact (price_den s.plane (price_spin hs) hd).neg)
    (by unfold a; rw [sub_self]; exact .zero)
  have pc := price_component s.plane (price_spin hs) fee.fst
  rw [component_sub,(s.light.component_ext hs x).1] at pc
  exact pc

/-! ## Oscillator sectors -/

theorem coeff_zero (p : Plane) (n) : p.coeff n 0 = 0 := by
  simp only [Plane.coeff,Pi.zero_apply,mul_zero,smul_zero,pave_zero]

theorem coeff_add (p : Plane) (n x y) :
    p.coeff n (x+y) = p.coeff n x + p.coeff n y := by
  simp only [Plane.coeff,Pi.add_apply,mul_add,smul_add,pave_add]

theorem coeff_sub (p : Plane) (n x y) :
    p.coeff n (x-y) = p.coeff n x - p.coeff n y := by
  simp only [Plane.coeff,Pi.sub_apply,mul_sub,smul_sub,pave_sub]

theorem coeff_smul (p : Plane) (n) (c : KC) (x) :
    p.coeff n (c • x) = c * p.coeff n x := by
  simp only [Plane.coeff,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,
    ← mul_smul_comm _ c,pave_const_mul]

namespace Span

variable (h : Span p w R R l)
include h

theorem spectral : p.SpectralLaws w := LightTheory.spectral h.plane

theorem coeff_cont (hx : Wide R l x) {r} (px : Price r x)
    {n : Note} (basis : Profile n.lab (p.basis n)) {b}
    (pb : Price b (p.basis n)) :
    Price (b+r + -R) (p.coeff n x) := by
  apply price_pave ((h.all.A.mul h.all.rate).reg.smul (basis.reg.conjKC.mul hx.reg)).lifts
  · exact fun X => ((price_weight h.plane _).smul
      ((pb.apply X).conj.mul (px.apply X))).mono (by karith)
  · exact fun X hn => h.support hx.within X fun z => hn (by rw [Pi.mul_apply,z,mul_zero,smul_zero])

end Span

structure Fan (p : Plane) (w R : ℝ) (l : Label) (L W : ℝ) : Prop extends Span p w R R l where
  levels : 0 ≤ L
  angles : w ≤ W

variable {L W : ℝ} {h₀ k₀ : K}

namespace Fan

variable (fan : Fan p w R l L W)
include fan

theorem region (hx : Wide R l x) (sx : p.Sector l h₀ k₀ L W x) :
    p.Region l h₀ k₀ L W x :=
  fan.spectral.region fan.charge hx.toProfile fan.levels fan.angles sx

theorem shade : Shade p w R l (p.Sector l h₀ k₀ L W) where
  toSpan := fan.toSpan
  stable := {
    zero := fun _ _ _ _ _ hn => (hn (coeff_zero ..)).elim
    add := by
      intro _ _ _ _ sx sy _ _ hi hp hk hn
      by_contra out
      rw [coeff_add,not_ne_iff.mp (mt (sx hi hp hk) out),not_ne_iff.mp (mt (sy hi hp hk) out),
        add_zero] at hn
      exact hn rfl
    smul := by
      intro c x _ sx _ _ hi hp hk hn
      exact sx hi hp hk (fun z => hn (by rw [coeff_smul,z,mul_zero]))
    closed := by
      intro x hx approx h k hi hp hk hn
      by_contra out
      refine hn (eq_of_price fun a => ?_)
      have prof := (fan.spectral.basis (n:=(l.1,0,h,k)) fan.charge hi hp).profile
      obtain ⟨b,pb⟩ := prof.exists_price
      obtain ⟨y,hy,sy,d⟩ := approx (a+R-b)
      have z := not_ne_iff.mp (mt (sy hi hp hk) out)
      rw [← z,← coeff_sub]
      exact (fan.coeff_cont (hx.sub hy) d prof pb).mono (by karith)
    radial hx sx := (fan.region hx sx).x_mul
    angular hg per _ hx sx := (fan.region hx sx).angle_mul _ (hg.mono' fan.angles) per
    deriv i _ hx sx := (fan.region hx sx).deriv i
  }

end Fan

/-- Changing spin in analysis shifts a periodic phase. -/
def roll (p : Plane) (σ s : K) :=
  σ * (p.S s + p.Ω * p.θ s)

def ribbon (p : Plane) (σ s : K) :=
  KC.phase (roll p σ s)

theorem ribbon_reg (hp : p.Valid w) (hs : Price 0 σ) :
    UniformZ w (ribbon p σ) := by
  have pr : Price 0 (roll p σ) := by
    intro u
    unfold roll
    rw [show p.S u + p.Ω*p.θ u = (p.S u - -p.Ω*u)+p.Ω*(p.θ u-u) by karith]
    zprice [hs,(hp.bounds.S u).price,(hp.bounds.θ u).price,hp.bounds.Ω.price]
  have un : UniformZ w (roll p σ) :=
    (UniformZ.const _).mul' (hp.calculus.S_uniform.add'
      ((UniformZ.const _).mul' hp.calculus.θ_uniform))
  exact UniformZ.phase.comp_price un pr

theorem ribbon_periodic (hp : p.Valid w) (σ) : Plane.Wraps (ribbon p σ) := by
  intro u k hk
  rw [ribbon,ribbon,roll,roll,hp.calculus.S_quasi u k hk,hp.calculus.θ_quasi u k hk]
  congr 1
  karith

theorem ribbon_neg (p : Plane) (σ s) : ribbon p (-σ) s = conj (ribbon p σ s) := by
  rw [ribbon,ribbon,roll,roll,neg_mul,KC.conj_phase]

theorem phase_roll (p : Plane) (l σ X) :
    p.phase l σ X = roll p σ (X 3) + p.phase l 0 X := by
  simp only [Plane.phase,Plane.tune,roll]
  karith

theorem basis_roll (p : Plane) (j σ h k X) :
    p.basis (j,σ,h,k) X = ribbon p σ (X 3) * p.basis (j,0,h,k) X := by
  simp only [Plane.basis]
  rw [phase_roll,KC.phase_add,mul_smul_comm]
  rfl

theorem coeff_roll (p : Plane) (j σ h k x) :
    p.coeff (j,σ,h,k) x =
      p.coeff (j,0,h,k) (fun X => ribbon p (-σ) (X 3) * x X) := by
  apply congrArg pave
  funext X
  dsimp only
  rw [basis_roll,map_mul,ribbon_neg,mul_assoc,mul_left_comm]

namespace Fan

variable (fan : Fan p w R l L W)
include fan

/-- Sector testing at another spin. -/
theorem read (hx : Wide R l x) (hs : Price 0 σ)
    (h : ∀ {h k : K}, IntK h → 0 ≤ h → IntK (k-l.ell) →
      p.coeff (l.1,σ,h,k) x ≠ 0 → Price (-L) (h-h₀) ∧ Price (-W) (k-k₀)) :
    p.Sector l h₀ k₀ L W x := by
  have v := ((fan.has hx).angular (ribbon_reg fan.plane hs.neg) (ribbon_periodic fan.plane _)).wide
  have t : fan.shade (h₀:=h₀) (k₀:=k₀) |>.Has (fun X => ribbon p (-σ) (X 3)*x X) :=
    ⟨v, fun _ _ hi hp hk hn => h hi hp hk (by rw [coeff_roll]; exact hn)⟩
  have z : fan.shade (h₀:=h₀) (k₀:=k₀) |>.Has x :=
    (t.angular (ribbon_reg fan.plane hs) (ribbon_periodic fan.plane _)).congr fun X => by
      rw [ribbon_neg,ribbon,KC.conj_phase,← mul_assoc,← KC.phase_add,add_neg_cancel,
        KC.phase_zero,one_mul]
  exact z.ok

theorem rule (resonance : ∀ i : Voice, i.Valid l → Price (-R) i.level → p.Λ (l.note i) = 0 →
      Price (-L) (i.level - h₀) ∧ Price (-W) (i.key - k₀)) :
    OscRule p R l (p.Sector l h₀ k₀ L W) := by
  intro σ hs x hx osc
  have ps := price_spin hs
  apply fan.read hx ps
  intro h k hi hp hk hn
  by_cases eig : p.Λ (l.1,σ,h,k) = 0
  · have reg := fan.spectral.region fan.charge hx.toProfile fan.nonneg fan.geometry
      ((fan.spectral.window_iff fan.toFitsWindow hx.toProfile).mp hx)
    exact resonance (σ,h,k) ⟨hs,hi,hp,hk⟩ (by simpa only [sub_zero] using
      (reg.spin ps hi hk hn).1) eig
  · refine (fan.region (fan.osc hx _) osc).spin ps hi hk ?_
    have syn : Label.Syn (l.1,k) l := ⟨rfl,hk⟩
    have hx' := (hx.syn syn.symm).toProfile
    have e := (fan.spectral.analysis (l:=(l.1,k)) fan.charge hx' σ).coeff_osc hi
    exact ne_of_eq_of_ne e (smul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) fan.charge) eig) hn)

theorem vacant {b} (gap : Gap p R l b) :
    OscRule p R l (p.Sector l h₀ k₀ L W) :=
  fan.rule fun i hi pi e => ((gap i hi pi).ne_zero e).elim

theorem retained {i b} (gap : GapOff p R l i b) :
    OscRule p R l (p.Sector l i.level i.key L W) := by
  apply fan.rule
  intro j hj pj e
  have : j = i := by_contra fun ne => (gap j hj ne pj).ne_zero e
  simp [this]

end Fan

/-! ## Adjusting a slot -/

variable {G : Rest} {l' : Label}

theorem Route.syn (route : Route G R R l Y c) (e : l.Syn l') :
    Route G R R l' Y c := by
  refine of_exists route.valid (route.slot.syn e) route.slot_light ?_
  intro f a hf ha r pf pa
  have k : Tile R R l f := ⟨hf.w.syn e.symm,hf.sym⟩
  have t := route.ans k ha
  exact ⟨_,_,Plays.mk' (t.w.syn e) t.light t.eqn t.obs t.noSlot,route.quote t k pf pa⟩

theorem sector_syn (h : p.Sector l h₀ k₀ L W x) (e : l.Syn l') :
    p.Sector l' h₀ k₀ L W x := by
  intro _ _ hi hp hk hn
  rw [← e.1] at hn
  exact h hi hp (by rw [← sub_add_sub_cancel _ l'.ell]; exact hk.add e.symm.2) hn

theorem voice_syn {i : Voice} (h : i.Valid l) (e : l.Syn l') :
    i.Valid l' :=
  ⟨h.spin,h.int,h.nonneg,by rw [← sub_add_sub_cancel _ l.ell]; exact h.twist.add e.2⟩

theorem gapOff_syn {i d} (h : GapOff p R l i d) (e : l.Syn l') :
    GapOff p R l' i d := by
  intro j hj ne pj
  rw [Label.note,← e.1]
  exact h j (voice_syn hj e.symm) ne pj

theorem Span.syn (h : Span p w R R l) (e : l.Syn l') : Span p w R R l' := by
  refine ⟨⟨h.geometry,h.nonneg,h.radial,?_,?_⟩,h.plane,?_,?_⟩
  all_goals rw [← e.q]
  · exact h.charge
  · rw [← e.b]
    exact h.offset
  · exact h.top
  · exact h.low

theorem Plays.adjust {t : K} (ht : t ≠ 0)
    (h : Plays G R R l Y f (t • a) u b) :
    Plays G R R l (t⁻¹ • Y) f a u (t • b) := by
  refine Plays.mk' h.w h.light ?_ ?_ ?_
  · rw [h.eqn,smul_assoc,smul_comm t b,smul_inv_smul₀ ht]
  · rw [listen_smul_K,h.obs,inv_smul_smul₀ ht]
  · intro e
    rw [h.noSlot ((smul_eq_zero.mp e).resolve_left (inv_ne_zero ht)),smul_zero]

theorem Route.adjust {t : K} (route : Route G R R l Y c)
    (ht : t ≠ 0) (hR : 0 ≤ R) (price : Price (-R) t) :
    Route G R R l (t⁻¹ • Y) (c+2*R) := by
  refine of_exists route.valid (route.slot.const_smul _) (route.slot_light.const_smul _) ?_
  intro f a hf ha r pf pa
  have sol := route.ans hf (a:=t • a)
    (fun e => by rw [ha (by rw [e,smul_zero]),smul_zero])
  have q := route.quote sol hf (pf.mono (show -R+r ≤ r by karith [hR])) (price.smul pa)
  exact ⟨_,_,sol.adjust ht,(q.fst.mono (by karith [hR])).pair
    ((price.smul q.snd).mono (by karith))⟩

theorem Plays.amplitude {z t : K} (hg : G.Valid) (ht : t ≠ 0)
    (sol : Plays G R R l Y 0 1 u (z : KC)) :
    Plays G R R l (t⁻¹ • Y) 0 1 (t • u) ((t^2 * z : K) : KC) := by
  have a := (sol.scale hg t).adjust ht
  rw [smul_zero,KC.smul_def t,KC.smul_def t] at a
  rw [sq,mul_assoc,KC.ofK_mul,KC.ofK_mul]
  exact a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build
