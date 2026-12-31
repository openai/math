module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Shift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Slab
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale

/-!
# Clearing a sector (EDrop)

`Spar.debit`: with the final chart/operator hypotheses `Spar`, we
can solve away a sliver of the defect (`Shift` for setup).

* Complete phase and amplitude estimates in this sector, with
  its depth and the incident frequency taken into account.
* Use the crossing solver on the normalized equation.
* Return through the chart; the output wave is affordable and
  pays for the intended source through the work wedge (up to
  negligible error).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

set_option autoImplicit false

noncomputable section

open scoped Dominance EvRW Price VDom

open scoped Accelerate
set_option synthInstance.maxSize 512

open Topology Filter
open Gauge Slab
open Ep (K p root)

variable {x y : ℋ (X 4)}
variable [Epoch] {k : Shape} {t : Embarked k}

/-! ## The objective -/

namespace Embarked

variable (t)

@[expose] public section

/-- Affordable at all orders. Charge only m per derivative
up through any chosen order ≤ root. -/
structure Budgeted (u : ℋ k.Field) : Prop where
  smooth : Ev (COn ⊤ u Set.univ)
  short : Ev (∀ x, u x ≠ 0 → |x 0 - t.a.s| ≤ t.r ^ 5)
  band (j : ℕ) (hj : j ≤ root) :
    (View.of K (Ep.wedge 25)).Band j (t.m + 3*p) (j*t.m + (t.m+p)*Epoch.big 300000) u

/-- Pays for a chip. -/
def Pays (χ : ℋ (X 4 → ℝ)) (u : ℋ k.Field) : Prop :=
  ∀ x : ℋ (X 4), Ev (x ∈ Ep.wedge 25) →
    K.Negl ((t.op .act).act u x - χ x • t.defect x)

/-- Budgeting criterion, allowing incidental loss. -/
lemma budgeted {a s : ℝ} {u : ℋ k.Field}
    (h : ∀ x : ℋ (X 4), K.Tame x s a u)
    (short : Ev (∀ x, u x ≠ 0 → |x 0 - t.a.s| ≤ t.r ^ 5))
    (lo : t.m ≤ s) (hi : s ≤ t.m + 3*p)
    (fee : a + (s-t.m)*root ≤ (t.m+p)*Epoch.big 300000) :
    t.Budgeted u where
  smooth := Ev.forall_iff.mpr fun x => (h x).smooth.mono fun r _ => r
  short := short
  band j hj := by
    have b : (View.of K (Ep.wedge 25)).Band 0 s a u := by
      refine View.Band.of_sym fun x _ => ?_
      simpa only [View.of, one_mul] using (h x).sym
    refine ((b.trade j).widen hi).grow ?_
    rw [Nat.sub_zero, max_eq_left (t.m_pos.le.trans lo)]
    have d := mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ root by exact_mod_cast hj) (sub_nonneg.mpr lo)
    linarith only [fee, d]

end
end Embarked

/-! ## Auxiliaries -/

omit [Epoch] in
lemma germ {D : ℋ (Set (X 4))} (h : Ev (y ∈ D)) (ho : ∀ [Cur], IsOpen D)
    {p : ℋ (X 4 → Prop)} (he : ∀ z : ℋ (X 4), Ev (z ∈ D) → Ev (p z)) :
    Ev (∀ᶠ z in 𝓝 y, p z) := by
  evt [h, Ev.forall_imp.mpr he] with h e
  exact eventually_of_mem (ho.mem_nhds h) fun z => e z

variable {c : WideSector t}

namespace Bend
variable {f : ℋ (X 4 → X 4)} (b : Bend f y)
include b

lemma fits_low :
    ordinary.Fits 1 f y (fun _ => 1) (fun _ => 1) := by
  refine Drift.fits_one (Drift.build1 ((UCAt.of_ev b.smooth).lower le_top) fun i => ?_)
  simp only [one_mul]
  exact Dom.pi fun j => b.jacobian.1.val.clm (entry j i)

lemma time_jac (i : Fin 4) :
    Ev (∀ᶠ z in 𝓝 y, jac f z 1 i = if i = 1 then 1 else 0) := by
  evt [b.smooth, b.time] with sm e
  have g : (fun z => f z 1) =ᶠ[𝓝 y] Axes.coord 1 := e
  filter_upwards [(sm.lower (show 1 ≤ _ from le_top)).ev (by decide), g.eventuallyEq_nhds]
    with z s h
  change pd i f z 1 = _
  rw [← pd_apply _ s.diff1, pd_congr _ h, pd_of _ (Axes.coord 1).hasFDerivAt]
  simp [eq_comm]

end Bend

section
variable [Ground] [Ladder]

namespace WideSector
variable (c)

lemma zone_open [Cur] : IsOpen c.zone := by
  by_cases h : c.High
  · simpa only [zone, h, forall_const] using! c.s.open_big.inter
      (isOpen_lt (continuous_apply (0 : Fin 4)) (continuous_const (y := (-0.12:ℝ))))
  · simpa [zone, h] using c.s.open_big

lemma outer (h : Ev (y ∈ c.s.med)) : Ev (y ∈ c.s.big) :=
  h.mono fun e => c.s.med_subset_big e

lemma outer_box (h : Ev (y ∈ c.s.box)) : Ev (y ∈ c.s.big) :=
  h.mono fun e => c.s.box_subset_big e

end WideSector

/-! ## Phase preparation

On the active zone of the final chart, the seed retains
the time-oscillation of the wide seed song. Through one spatial
derivative (in t or either screen position), all
other components of its gradient remain very small.
-/

namespace Spar

variable (b : Spar c)

/-- The final chart on the big box comes out into the wide bank. -/
lemma out (h : Ev (y ∈ c.s.big)) :
    Ev (b.turn y ∈ bank t.r) := by
  evt [h, b.close, c.s.front] with h d f
  exact f y h _ (d _ h)

lemma into (h : Ev (y ∈ c.zone)) : Ev (b.turn y ∈ bank t.r) :=
  b.out (h.mono fun e => e.1)

lemma around (h : Ev (y ∈ c.s.big)) : t.Around (b.F.event y) := by
  evrw [b.via]
  exact c.around (b.out h)

/-- Incoming phase pulled through. -/
def seed [Cur] := c.song ∘ b.turn

lemma seed_eq : Ev (b.seed = c.pitch⁻¹ • (t.lamp.Φ ∘ b.F.event)) := by
  evrw [b.via]
  exact Ev.all rfl

section
variable (h : Ev (y ∈ c.zone))
include h

lemma seed_smooth : Ev (CAt ⊤ b.seed y) := by
  evt [c.song_smooth (b.into h), (b.bend y h).smooth] with s v
  exact s.chain v

lemma tone (i : Fin 4) :
    ordinary.Sym 1 (pd i c.song ∘ b.turn) y (fun _ => 1) ((t.r ^ 50)⁻¹ * c.w.col i) :=
  (((c.song_low (b.into h)).pd i (by decide)).cost c.good.col_dom).comp (b.bend _ h).fits_low

/-- Through the bend the first differential is still very nearly
(pd₁ song)dt. This also through one more tangential derivative.
Use that t is preserved. -/
lemma faint (i : Fin 4) :
    ordinary.Sym 1
      (fun z => pd i b.seed z - if i = 1 then pd 1 c.song (b.turn z) else 0)
      y (fun _ => 1) (t.r ^ 1000) Opt.tang := by
  have r := b.bend y h
  have a (j) (n : j ≠ 1) :=
    ((((r.jacobian.1.lower (by decide : 1 ≤ (4:ℕ∞))).apply j).apply i).mul
      ((b.tone h j).mask le_top)).mono
      (show ordinary.Dom _ (t.r ^ 1000) by dominance only [c.col_small j n, t.small, t.margin.pos])
  apply (Sym.sum (Finset.univ.erase 1) (fun j jn => a j (Finset.mem_erase.mp jn).1)).congr
  evt [r.time_jac i, c.song_smooth (b.into h), r.smooth] with e s v
  filter_upwards [e, v.continuousAt.eventually ((s.lower (show 1 ≤ _ from le_top)).ev (by decide)),
    (v.lower (show 1 ≤ _ from le_top)).ev (by decide)] with z e s v
  rw [seed, Function.comp_def, pd_comp _ s.diff1 v.diff1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 1)]
  apply sub_eq_of_eq_add
  congr 1
  change jac b.turn z 1 i * _ = _
  rw [e]
  split <;> simp

lemma quiet (i : Fin 4) (n : i ≠ 1) :
    ordinary.Sym 1 (pd i b.seed) y (fun _ => 1) (t.r ^ 1000) Opt.tang := by
  simpa only [n, ↓reduceIte, sub_zero] using b.faint h i

lemma loud :
    ordinary.Sym 1 (pd 1 b.seed) y (fun _ => 1) (t.r ^ 50)⁻¹ Opt.tang := by
  have a := (b.faint h 1).mono (show ordinary.Dom _ (t.r ^ 50)⁻¹ by
    dominance only [t.small, t.margin.pos])
  have v := ((b.tone h 1).mask (show Opt.tang ≤ _ from le_top)).mono
    (show ordinary.Dom _ (t.r ^ 50)⁻¹ by dominance only [c.good.col_dom 1])
  simpa only [↓reduceIte, Function.comp_def, sub_add_cancel] using a.add v

lemma second (i : Fin 4) (n : i ≠ 1) (j : Fin 3) :
    ordinary.Dom (pds [i, j.succ] b.seed y) (t.r ^ 1000) := by
  have e : Ev (pds [i, j.succ] b.seed y = pds [j.succ] (pd i b.seed) y) :=
    (b.seed_smooth h).mono fun v => pd_comm i j.succ (v.lower le_top)
  evrw [e]
  simpa using (b.quiet h i n).bound [j.succ] (by simp) (show 0 ∉ [j.succ] by simp [eq_comm])

lemma seed_low : Seed c.s b.seed y where
  sm := b.seed_smooth h
  tau_near := by
    have m := (b.faint h 1).val
    simp only [↓reduceIte] at m
    change ¬ordinary.Dom (1 : ℋ ℝ) (pd 1 b.seed y - 1)
    vdom +npow [m, c.beat (b.into h), t.small]
  eta i := (b.quiet h _ (by fin_cases i <;> decide)).val.trans c.aperture.1
  tt := by
    have a : ordinary.Dom (pds [1, 1] b.seed y) (t.r ^ 50)⁻¹ := by
      simpa using! (b.loud h).bound [1] (by decide) (show 0 ∉ [1] by simp)
    change ordinary.Dom _ (t.r ^ 100)⁻¹
    exact a.trans (by dominance only [t.small, t.margin.pos])
  spat i j := (b.second h _ (by fin_cases i <;> decide) j).trans (by
    dominance only [c.aperture.1, c.s.w_small, c.s.tiny.1])
  high := Sym.pi fun i =>
    ((((c.song_high (b.into h)).comp ((b.bend y h).fits loss_meter)).pd i le_top).mono
      (by dominance only)).cost (c.s.rate_compare Dom.refl)

lemma seed_z : ordinary.Dom (pd 0 b.seed y) (c.s.β ^ 2) :=
  (b.quiet h _ (by decide)).val.trans c.aperture.2

end

/-! ### Exact and approximate eikonal -/

omit [Epoch] [Ground] [Ladder] in
lemma defect_smul (a : X 4 → Tensor2) (φ : X 4 → ℝ) (k : ℝ) (x : X 4) :
    defect a (k • φ) x = k ^ 2 * defect a φ x := by
  simp only [defect, pd_const_real_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma exact_input (hy : Ev (y ∈ c.zone)) :
    Ev (defect b.B.a b.seed y = 0) := by
  have h := b.around (hy.mono fun e => e.1)
  evrw [b.seed_eq]
  evt [b.lower, t.lamp.bright.eik _ h, t.lamp.bright.smooth _ h, hy] with g i sm hy
  have p := (g y hy).2
  have d : defect (Pair.ofTwin (t.op .reg)).a t.lamp.Φ (b.F.event y) = 0 := i
  rw [defect_smul, p.defect_eq (sm.lower le_top), d, mul_zero, mul_zero]

lemma exact_high (high : c.High) (hy : Ev (y ∈ c.zone)) :
    Ev (defect b.P.a b.seed y = 0) := by
  evt [hy, b.exact_input hy, b.cold] with hy d g
  simpa only [defect, Pair.a, g y hy.1 (.inl (hy.2 high))] using d

section

variable (low : ¬ c.High)
include low

lemma zz (hy : Ev (y ∈ c.s.big)) :
    ordinary.Dom (pds [0, 0] b.seed y) 1 := by
  unfold seed
  evrw [b.straight low]
  have h : Ev (y ∈ bank t.r) := (hy.and c.s.branch).mono fun e => e.2 e.1
  exact ((c.song_low h).p2 (by decide) 0 0).trans
    (by dominance only [c.col_small 0 (by decide), t.small, t.margin.pos])

/-- Difference of coefficients here is small enough to tolerate
an approximate phase. -/
lemma at_frequency (hy : Ev (y ∈ c.s.big)) :
    K.g.Sym ⊤ (b.P-b.B) y (c.s.cap 1) (1/(c.s.M*c.s.R)) := by
  rcases min_le_iff.mp (show t.gradient ≤ c.q from le_of_not_gt low) with d | d
  · have f : 1.2*p ≤ c.q := (show _ ≤ 1.9*p by price).trans d
    refine Sym.zero.congr ?_
    evt [b.cold, hy] with g hy
    filter_upwards [c.s.open_big.mem_nhds hy] with y hy
    exact sub_eq_zero.mpr (g y hy (.inr f))
  · have e := (div_le_iff₀ (by price : 0 < (root:ℝ))).mp d
    have u : c.q*root/2 ≤ c.q*(root-160) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by price) c.lower
    have v : t.m + Region.interior.mesh ≤ c.q*(root-160) := by
      linarith only [t.m_lo, t.m_pos, e, u, show 0 < p by price]
    apply (b.difference y hy).mono
    change K.g.Dom _ (1/(c.s.M*meter))
    unfold meter
    dominance only [c.depth, c.good.pos, v, c.freq]

lemma all_active (hy : Ev (y ∈ c.s.big)) :
    Ev (y ∈ c.zone) :=
  hy.mono fun e => ⟨e, fun h => (low h).elim⟩

/-- In the non-high sector no phase extension from below is needed:
the seed remains a Phase for smooth WKB. In estimating the eikonal
defect, B gives exact cancellation; P − B is small. Here we're still
in the wide chart, so even ZZ estimates are easy. -/
lemma approx (hy : Ev (y ∈ c.s.big)) :
    Phase c.s b.P.a b.seed y := by
  have h := all_active low hy
  have m := b.seed_low h
  refine {
    toLow := m.toLow
    z := b.seed_z h
    mixt := fun i => (b.second h _ (by decide) i).trans (by dominance only [t.small])
    zz := ?_
    high := m.high.cost (c.s.cap_up (by decide))
    approx := ?_ }
  · have v := ((b.host y hy).bound.clm (.fst ..)).clm (entry 0 0)
    simpa only [one_mul] using! v.mul (b.zz low hy)
  · have a := (b.at_frequency low hy).fst.fst
    have u : K.g.Sym ⊤ (defect (b.P-b.B).a b.seed) y (c.s.cap 1) (1/(c.s.M*c.s.R)) := by
      refine Sym.sum _ fun i _ => Sym.sum _ fun j _ => ?_
      simpa only [mul_one] using!
        ((((a.apply i).apply j).mul (m.high.apply i)).mul (m.high.apply j))
    refine (u.cost (c.s.cap_up (by decide))).congr ?_
    refine germ hy c.s.open_big fun z hz => ?_
    evt [b.exact_input (all_active low hz)] with d
    rw [← sub_zero (defect _ _ _), ← d]
    simp only [defect, Pair.a, Raw.a, Pi.sub_apply, Prod.fst_sub, sub_mul, Finset.sum_sub_distrib]

end

/-! ### Phase for crossing -/

/-- Phase for the solver, agreeing with seed wherever needed:
exception only in high sectors, past the cutoff. -/
structure Lit (φ : ℋ (X 4 → ℝ)) : Prop where
  phase (y : ℋ (X 4)) (hy : Ev (y ∈ c.s.med)) : Phase c.s b.P.a φ y
  covers (y : ℋ (X 4)) (hy : Ev (y ∈ c.s.med)) :
    Ev (y ∈ c.zone) ∧ Ev (φ =ᶠ[𝓝 y] b.seed) ∨ c.High ∧ Ev (-0.125 ≤ y 0)

lemma lit : ∃ φ : ℋ (X 4 → ℝ), b.Lit φ := by
  by_cases high : c.High
  · have gap : (-0.125:ℝ) < -0.12 := by norm_num
    obtain ⟨φ, hp, -, hm⟩ := Slab.extend c.s b.P.a (-0.125) b.seed True
      (fun y hy => (b.host y hy).toPrincipal) (Ev.all (by norm_num))
      (fun _ hy => b.seed_low (hy.mono fun e => ⟨e.1, fun _ => e.2.trans_lt gap⟩))
      (fun _ y hy =>
        let h : Ev (y ∈ c.zone) := hy.mono fun e => ⟨e.1, fun _ => e.2.trans_lt gap⟩
        ⟨(b.seed_low h).toLow, b.seed_z h, b.exact_high high h⟩)
    refine ⟨φ, hp, fun y hy => ?_⟩
    by_cases h : Ev (y 0 < -0.125)
    · left
      constructor
      · evt [h, c.outer hy] with h e
        exact ⟨e, fun _ => h.trans gap⟩
      · evt [hy, h, hm trivial] with hy h m
        filter_upwards [c.s.open_med.mem_nhds hy,
          (continuous_apply _).continuousAt.eventually (gt_mem_nhds h)] with z hz h
        exact m z hz h.le
    · exact .inr ⟨high, (Ev.not_iff.mpr h).mono fun e => le_of_not_gt e⟩
  · exact ⟨b.seed, fun _ hy => b.approx high (c.outer hy),
      fun _ hy => .inl ⟨all_active high (c.outer hy), Ev.all EventuallyEq.rfl⟩⟩

end Spar
end

/-! ## Symbolic modulation algebra -/

namespace Slab

omit [Epoch]

open WKB (carrier)

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℂ E]

/-- After demodulation, a symbol. -/
def Beat (G : Gauge) (M : ℋ ℝ) (φ : ℋ (X 4 → ℝ)) (y : ℋ (X 4))
    (c : ℋ (X 4)) (a : ℋ ℝ) (f : ℋ (X 4 → E)) : Prop :=
  G.Sym ⊤ (fun z => carrier φ (-M) z • f z) y c a

/-- To charge D in a modulated differentiation: phase rate and symbol cap at most D. -/
structure Rhythm (G : Gauge) (M : ℋ ℝ) (φ : ℋ (X 4 → ℝ)) (y : ℋ (X 4))
    (c : ℋ (X 4)) (D : ℋ ℝ) : Prop where
  diff : Ev (CAt ⊤ φ y)
  one_le : G.Dom (1 : ℋ ℝ) D
  cost i : G.Dom (c i) D
  rate i : G.Sym ⊤ (fun z => M * pd i φ z) y c D

omit [NormedSpace ℝ E] in
lemma carry (φ : X 4 → ℝ) (M : ℝ) (z : X 4) (v : E) :
    carrier φ (-M) z • carrier φ M z • v = v := by
  rw [← mul_smul, carrier, carrier, ← Complex.exp_add, Complex.ofReal_neg,
    mul_neg, neg_mul, neg_add_cancel, Complex.exp_zero, one_smul]

omit [NormedSpace ℝ E] in
lemma carry' (φ : X 4 → ℝ) (M : ℝ) (z : X 4) (v : E) :
    carrier φ M z • carrier φ (-M) z • v = v := by
  simpa only [neg_neg] using carry φ (-M) z v

namespace Beat

variable {G : Gauge} {M : ℋ ℝ} {φ : ℋ (X 4 → ℝ)} {y c : ℋ (X 4)}
    {a b D : ℋ ℝ} {f g : ℋ (X 4 → E)}

local notation "B" => (Beat G M φ y c)

lemma congr (h : B a f) (e : Ev (g =ᶠ[𝓝 y] f)) : B a g :=
  Sym.congr h (e.mono fun h => h.mono fun _ e => congrArg _ e)

lemma mono (h : B a f) (d : G.Dom a b) : B b f :=
  Sym.mono h d

lemma wave (h : G.Sym ⊤ f y c a) : B a (fun z => carrier φ M z • f z) :=
  h.congr (Ev.all (Eventually.of_forall fun _ => carry ..))

lemma add (h : B a f) (j : B a g) : B a (fun z => f z + g z) := by
  simp_rw [Beat, smul_add]
  exact Sym.add h j

lemma sub (h : B a f) (j : B a g) : B a (fun z => f z - g z) := by
  simp_rw [Beat, smul_sub]
  exact Sym.sub h j

lemma scale [SMulCommClass ℝ ℂ E] {p : ℋ (X 4 → ℝ)}
    (h : B a f) (j : G.Sym ⊤ p y c b) : B (b * a) (fun z => p z • f z) :=
  (j.smul h).congr (Ev.all (Eventually.of_forall fun _ => (smul_comm ..).symm))

lemma unit [SMulCommClass ℝ ℂ E] {p : ℋ (X 4 → ℝ)}
    (h : B a f) (j : G.Sym ⊤ p y c 1) : B a (fun z => p z • f z) := by
  simpa only [one_mul] using h.scale j

variable [Fintype ι]

lemma sum {p : ℋ (ι → X 4 → E)} (h : ∀ i, B a (p i)) : B a (fun z => ∑ i, p i z) := by
  simp_rw [Beat, Finset.smul_sum]
  exact Sym.sum _ (fun i _ => h i)

lemma apply {p : ℋ (X 4 → ι → E)} (h : B a p) (i : ι) : B a (fun z => p z i) :=
  Sym.apply h i

lemma pi {p : ℋ (X 4 → ι → E)} (h : ∀ i, B a (fun z => p z i)) : B a p :=
  Sym.pi h

lemma pd {f : ℋ (X 4 → ι → ℂ)} (h : B a f) (w : Rhythm G M φ y c D) (i : Fin 4) :
    B (a * D) (pd i f) := by
  let p : ℋ (X 4 → ι → ℂ) := fun z => carrier φ (-M) z • f z
  change G.Sym ⊤ p y c a at h
  have r : G.Sym ⊤ (fun z => Complex.I * (M:ℂ) * StableAttractors.pd i φ z) y c D := by
    simp_rw [mul_assoc, ← Complex.ofReal_mul]
    simpa only [one_mul] using!
      (Sym.fixed Complex.I).mul ((w.rate i).clm Complex.ofRealCLM)
  apply (((h.pd i le_top).mono (by dominance only [w.cost i])).add
    ((r.smul h).mono (by dominance only))).congr
  evt [h.uc.ev_one le_top, w.diff] with hp hφ
  filter_upwards [hp.ev (by decide), (hφ.lower (show 1 ≤ _ from le_top)).ev (by decide)]
    with z hp hφ
  have e : f = WKB.wave φ M p := funext fun _ => (carry' ..).symm
  rw [e, WKB.pd_wave M hφ hp, carry]

lemma raw {R : ℋ (X 4 → Raw ι)} {f : ℋ (X 4 → ι → ℂ)}
    (h : B a f) (w : Rhythm G M φ y c D) (j : G.Sym ⊤ R y c b) :
    B (b * (a * D * D)) (fun z => (R z).act f z) := by
  unfold Raw.act
  refine add (add ?_ ?_) ?_
  · exact sum fun i => sum fun k =>
      ((h.pd w k).pd w i).scale ((j.fst.apply i).apply k)
  · exact pi fun i => sum fun k => sum fun l =>
      (((h.pd w k).apply l).mono (by dominance only [w.one_le])).scale
        (((j.snd.fst.apply k).apply i).apply l)
  · exact pi fun i => sum fun l =>
      ((h.apply l).mono (by dominance only [w.one_le])).scale ((j.snd.snd.apply i).apply l)

lemma act {P : ℋ (Pair ι)} {f : ℋ (Field ι)}
    (h : B a f) (w : Rhythm G M φ y c D) (j : G.Sym ⊤ P y c b) :
    B (b * (a * D * D)) (P.act f) := by
  have row (t : Bool) : B a (Twin.row t f) := pi fun i => h.apply (t, i)
  apply pi
  rintro ⟨(_|_), i⟩
  · exact ((row false).raw w j.fst).apply i
  · exact (((row true).raw w j.fst).add ((row false).raw w j.snd)).apply i

end Beat

lemma unmodulated {G : Gauge} {c : ℋ (X 4)} {a : ℋ ℝ} {f : ℋ (X 4 → E)} :
    Beat G 0 (fun _ => 0) x c a f ↔ G.Sym ⊤ f x c a := by
  simp [Beat, carrier]

/-- Unmodulated consequence for a pointwise residual, also used outside sectors. -/
public lemma Pair.act_close [Fintype ι] (P Q : ℋ (Pair ι))
    {L : Scale} {m a : ℝ} {f : ℋ (Field ι)}
    (h : L.Tame x m a f) (hm : 0 ≤ m)
    (d : L.Negl (P x - Q x)) :
    L.Negl (P.act f x - Q.act f x) := by
  have r : Rhythm L.g 0 (fun _ => 0) x (fun _ => L.val ^ m) (L.val ^ m) :=
    ⟨Ev.all (CAt.const _), by dominance only [hm], fun _ => Dom.refl,
      by intro; simp only [zero_mul]; exact Sym.zero⟩
  have b := (unmodulated.mp ((unmodulated.mpr h.sym).act r
    (P := fun _ => P x - Q x) (Sym.const Dom.self_norm))).val
  simp_rw [← Pair.act_diff]
  change L.Negl (Pair.act (fun _ => P x - Q x) f x)
  dominance only [b, d]

end Slab

/-! ## The normalized source -/

section

variable [Ground] [Ladder]

namespace WideSector
variable (c)

/-- Charged exponent for P − B.
Affordable (nonnegative exponent) unless tiny, allowing separate
charging of the operators when not tiny. -/
def discount : ℝ := 10000*(t.m+p) - c.q*root

/-- Price of the source (before incidental crossing loss). -/
def charge : ℝ := 14000*(t.m+p) - c.q*root

lemma residue_price :
    K.g.Dom (c.w.d ^ ((root:ℝ)-160)) (K.val ^ c.discount) := by
  have v : 160*c.q ≤ 10000*(t.m+p) := by
    linarith only [c.upper, t.m_pos, show 0 < p by price]
  unfold discount
  dominance only [c.depth, c.good.pos, v]

lemma affordable (h : c.q ≤ t.gradient) :
    K.g.Dom (1 : ℋ ℝ) (K.val ^ c.discount) := by
  have s : c.q*root ≤ 20*(t.m+p) :=
    (mul_le_mul_of_nonneg_right h (by positivity)).trans t.fee
  unfold discount
  dominance only [s, t.m_pos]

end WideSector

namespace Spar
variable (b : Spar c)

/-- Sector source before transverse cutoff. -/
def source [Cur] : k.Field := fun y => c.w.z • t.defect (b.F.event y)

lemma actual (h : Ev (y ∈ c.s.big)) :
    Ev (Presents b.Q (.ofTwin (t.op .act)) b.F c.w.z y) :=
  (b.presents.and h).mono fun e => e.1 y e.2

lemma event_smooth (h : Ev (y ∈ c.s.big)) :
    Ev (CAt ⊤ b.F.event y) :=
  (b.actual h).mono fun e => e.chart.event

lemma smooth_source [Anchored] (h : Ev (y ∈ c.s.big)) :
    Ev (CAt ⊤ b.source y) := by
  have mem : Ev (b.F.event y ∈ Ep.wedge 50) := by
    evrw [b.via]
    exact c.mem (b.out h)
  have near := t.lamp.bright.near _ (b.around h)
  have both := t.cargo.twin_ready (k := k)
  evt [both.smooth _ mem, (both.reg _ near).smooth, b.event_smooth h, t.wick_smooth,
    (t.wave_tame (x := b.F.event y)).smooth] with a r e u w
  have v := u (b.F.event y)
  exact (CAt.const c.w.z).smul
    (((a.act (v.smul w)).sub (v.smul (r.act w))).comp _ e)

lemma represent (h : Ev (y ∈ c.zone)) :
    Ev (b.source y =
      b.P.act (t.start ∘ b.F.event) y - t.wick (b.F.event y) • b.B.act (t.wave ∘ b.F.event) y) := by
  evt [b.actual (h.mono fun e => e.1), b.lower, h,
    (t.wave_tame (x := b.F.event y)).smooth, (t.start_tame (x := b.F.event y)).smooth]
    with q l h w s
  obtain ⟨e, r⟩ := l y h
  rw [← Pair.act_at e, q.twin _ (s.lower le_top), r.twin _ (w.lower le_top),
    smul_comm _ c.w.z, ← smul_sub]
  rfl

lemma bare (h : Ev (y ∈ c.zone))
    (a : Ev (t.wick =ᶠ[𝓝 (b.F.event y)] fun _ => 1)) :
    Ev (b.source y =
      b.P.act (t.wave ∘ b.F.event) y - b.B.act (t.wave ∘ b.F.event) y) := by
  evt [b.represent h, b.event_smooth (h.mono fun e => e.1), a] with f s a
  rw [f, a.eq_of_nhds, one_smul,
    Pair.act_congr _ ((t.agrees a).comp_tendsto s.continuousAt)]

lemma offset (h : Ev (y ∈ c.s.big)) :
    Ev (|(b.turn y) 0 - y 0| ≤ 0.0001) :=
  (b.close.and h).mono fun e => (e.1 y e.2).1

lemma early (h : Ev (y ∈ c.s.big)) (d : Ev (y 0 ≤ -0.31)) :
    Ev (b.source y = 0) := by
  have l : Ev (y 0 < -0.12) := d.mono fun e => e.trans_lt (by norm_num)
  have z : Ev (y ∈ c.zone) := (h.and l).mono fun e => ⟨e.1, fun _ => e.2⟩
  have a : Ev (t.wick =ᶠ[𝓝 (b.F.event y)] fun _ => 1) := by
    evrw [b.via]
    apply c.cut_early (b.out h)
    evt [d, b.offset h] with d e
    linarith only [d, (abs_le.mp e).2]
  evt [b.bare z a, b.cold, h, l] with f g h l
  rw [f, Pair.act_at (g y h (.inl l)), sub_self]

lemma late (high : c.High) (h : Ev (y ∈ c.s.big)) (d : Ev (-0.125 ≤ y 0)) :
    Ev (b.source =ᶠ[𝓝 y] 0) := by
  have a : Ev (t.wick =ᶠ[𝓝 (b.F.event y)] 0) := by
    evrw [b.via]
    apply c.cut_off (b.out h) high
    evt [d, b.offset h] with d e
    linarith only [d, (abs_le.mp e).1]
  evt [b.event_smooth h, a] with s a
  filter_upwards [s.continuousAt.eventually a.eventuallyEq_nhds] with z hz
  rw [source, (t.silent (.inl hz)).2, smul_zero, Pi.zero_apply]

/-! ### Modulated source estimate -/

section

variable (h : Ev (y ∈ c.zone))
include h

lemma carry_cap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {s : ℋ ℝ}
    (a : K.g.Sym ⊤ (f ∘ c.w.event) (b.turn y) (fun _ => meter) s) :
    K.g.Sym ⊤ (f ∘ b.F.event) y (c.s.cap 1) s := by
  evrw [b.via]
  exact (a.comp ((b.bend y h).fits loss_meter)).cost (c.s.rate_compare Dom.refl)

lemma beat_wave :
    Beat K.g c.s.M b.seed y (c.s.cap 1) (K.val ^ (1000*t.m)) (t.wave ∘ b.F.event) := by
  have amp := b.carry_cap h ((t.lamp.symbol _).sym.comp
    (c.good.event_fits (t.bounded (b.into h)) fit_meter))
  apply (Beat.wave amp).congr
  evt [b.seed_eq, c.pitch_nz] with e p
  refine Eventually.of_forall fun z => ?_
  have u : t.a.M * t.lamp.Φ (b.F.event z) = c.s.M * b.seed z := by
    change _ = t.a.M * c.pitch * _
    rw [e, mul_assoc, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ p]
    rfl
  rw [Function.comp_apply, Embarked.wave, osc, u, Complex.ofReal_mul, ← mul_assoc]
  rfl

lemma rhythm :
    Rhythm K.g c.s.M b.seed y (c.s.cap 1) (K.val ^ (t.m+p)) where
  diff := b.seed_smooth h
  one_le := by dominance only [t.m_pos]
  cost i := by
    have hs : K.Bd funds c.s.S := c.paid
    have hr := c.s.huge.2.1
    cases i using Fin.cases <;>
      simp only [Scales.cap, X.cons_zero, X.cons_succ] <;>
      dominance only [hs, hr, t.m_pos]
  rate i :=
    ((Sym.const c.freq.1.dom).mul ((b.seed_low h).high.apply i)).mono (by dominance only)

lemma beat_source :
    Beat K.g c.s.M b.seed y (c.s.cap 1) (K.val ^ c.charge) b.source := by
  have hy := h.mono fun e => e.1
  have D := (b.difference y hy).mono c.residue_price
  have r := b.rhythm h
  have w := b.beat_wave h
  have bill :
      K.g.Dom
        (K.val^c.discount * (K.val^(1000*t.m) * K.val^(t.m+p) * K.val^(t.m+p)))
        (K.val^c.charge) := by
    unfold WideSector.discount WideSector.charge
    dominance only [t.m_pos]
  apply Beat.mono _ bill
  rcases lt_or_ge t.gradient c.q with tiny | d
  · -- Cut identically one; estimate just by operator difference.
    refine (w.act r D).congr ?_
    refine germ h c.zone_open fun z hz => ?_
    have a : Ev (t.wick =ᶠ[𝓝 (b.F.event z)] fun _ => 1) := by
      evrw [b.via]
      exact c.cut_tiny (b.into hz) tiny
    evt [b.bare hz a] with e
    rw [e, Pair.act_diff]
  · -- Can afford the two operators independently.
    have P := (b.host y hy).all_high.mono (c.affordable d)
    have B : K.g.Sym ⊤ b.B y (c.s.cap 1) (K.val ^ c.discount) := by
      simpa only [Pi.sub_apply, sub_sub_cancel] using! P.sub D
    have u := b.carry_cap h (c.cut_cap (b.into h))
    exact (((w.unit u).act r P).sub ((w.act r B).unit u)).congr
      (germ h c.zone_open fun _ => b.represent)

end

/-! ## Sending the chip through -/

/-- Cut-off normalized source after demodulation. -/
def rhs [Cur] (χ φ : X 4 → ℝ) : k.Field :=
  fun y => WKB.carrier φ (-c.s.M) y • χ (b.F.event y) • b.source y

lemma rhs_zero [Cur] {χ φ : X 4 → ℝ} {y : X 4}
    (h : b.source y = 0) : b.rhs χ φ y = 0 := by
  rw [rhs, h, smul_zero, smul_zero]

variable {χ : ℋ (X 4 → ℝ)} (g : Sliver c χ)

include g

lemma tight (h : Ev (y ∈ c.s.big)) :
    Ev (χ (b.F.event y) ≠ 0 → ‖X.tail y‖ ≤ t.r ^ 108) := by
  evrw [b.via]
  have q : Ev (t.r ^ 109 + t.r ^ 130 ≤ t.r ^ 108) := by
    vdom +npow [t.small, t.margin.pos]
  evt [b.out h, g.support, b.close, h, q] with o s d h q
  intro e
  have a := (abs_norm_sub_norm_le ..).trans (d _ h).2
  linarith only [s _ o e, q, (abs_le.mp a).1]

lemma chip (h : Ev (y ∈ c.zone)) :
    Ev (CAt ⊤ (χ ∘ b.F.event) y) ∧
    K.g.Sym ⊤ (χ ∘ b.F.event) y (c.s.cap 1) 1 := by
  obtain ⟨s, j⟩ := g.high _ (b.into h)
  refine ⟨?_, b.carry_cap h j⟩
  evrw [b.via]
  evt [s, (b.bend y h).smooth] with s u
  exact s.chain u

variable [Anchored]

section
variable {φ : ℋ (X 4 → ℝ)} (m : b.Lit φ)
include m

lemma through (hy : Ev (y ∈ c.s.med)) :
    Local c.s (K.val ^ c.charge) (t.r ^ 108) (b.rhs χ φ) y := by
  have e := c.outer hy
  have supp : Ev (t.r ^ 108 < ‖X.tail y‖ → b.rhs χ φ y = 0) := by
    evt [b.tight g e] with d
    intro p
    rw [rhs, not_not.mp (mt d (not_le.mpr p)), zero_smul, smul_zero]
  rcases m.covers y hy with ⟨h, a⟩ | ⟨high, d⟩
  · obtain ⟨s, j⟩ := b.chip g h
    refine ⟨?_, supp, ?_⟩
    · evt [(m.phase y hy).sm, s, b.smooth_source e] with p u v
      exact (WKB.carrier_cAt _ _ p).smul (u.smul v)
    · apply Sym.cost _ (c.s.cap_up (by decide : 1 ≤ 8))
      apply Sym.congr ((b.beat_source h).unit j)
      evt [a]
      filter_upwards [a] with z a
      simp only [rhs, WKB.carrier, a, Function.comp_apply]
  · have z : Ev (b.rhs χ φ =ᶠ[𝓝 y] 0) :=
      (b.late high e d).mono fun l => l.mono fun _ hz => b.rhs_zero hz
    exact ⟨z.mono fun h => (CAt.const _).congr h, supp, Sym.zero.congr z⟩

lemma crossing :
    Crossing c.s b.P b.Q t.m funds c.charge φ (b.rhs χ φ) where
  freq := c.freq
  fast := c.paid
  host := b.host
  phase := m.phase
  local_rhs _ := b.through g m
  early :=
    Ev.forall_imp.mpr fun _ hy => Ev.imp_iff.mpr fun h =>
      (b.early (c.outer hy) h).mono fun e => b.rhs_zero e
  mode := by
    rcases b.mode with h | ⟨w, high⟩
    · exact .inl h
    · refine .inr ⟨w, Ev.forall_imp.mpr fun y hy => Ev.imp_iff.mpr fun h => ?_⟩
      have d : Ev (-0.125 ≤ y 0) := h.mono fun u => le_trans (by norm_num) u
      exact (b.late high (c.outer hy) d).mono fun l => b.rhs_zero l.eq_of_nhds

end

abbrev Arrived (A : ℝ) (χ : ℋ (X 4 → ℝ)) (v : ℋ k.Field) :=
  Crossed c.s A b.Q t.m funds c.charge (fun y => χ (b.F.event y) • b.source y) v

lemma crossed {A : ℝ} (hs : Succeeds A) :
    ∃ v : ℋ k.Field, b.Arrived A χ v := by
  obtain ⟨φ, m⟩ := b.lit
  have e : @Eq (ℋ k.Field) (osc c.s.M φ (b.rhs χ φ)) (fun y => χ (b.F.event y) • b.source y) := by
    funext _ y
    rw [osc, Complex.ofReal_mul, ← mul_assoc]
    exact carry' ..
  unfold Arrived
  rw [← e]
  exact hs _ _ _ _ _ _ _ _ (b.crossing g m)

end Spar

end

/-! ## Return compact waves to Eulerian coordinates -/

namespace Slab
omit [Epoch]

namespace Map

variable {E : Type} [Zero E]

/-- Transport through an open chart; extend by zero. -/
def returnOn (F : Map) (t : Set (X 4)) (v : X 4 → E) : X 4 → E :=
  (F.event '' t).indicator (v ∘ F.coord)

variable {F : Map} {t : Set (X 4)} {v : X 4 → E}

lemma returnOn_germ {y : X 4} (ho : IsOpen t) (hy : y ∈ t) (hf : F.At y) :
    F.returnOn t v =ᶠ[𝓝 (F.event y)] v ∘ F.coord := by
  have h' : F.coord (F.event y) ∈ t := hf.eq.symm ▸ hy
  filter_upwards [hf.coord.continuousAt (ho.mem_nhds h'), hf.right] with z hz e
  exact Set.indicator_of_mem (show z ∈ F.event '' t from ⟨_, hz, e⟩) _

lemma returnOn_eq {y : X 4} (hy : y ∈ t) (hf : F.At y) :
    F.returnOn t v (F.event y) = v y := by
  rw [returnOn, Set.indicator_of_mem (Set.mem_image_of_mem F.event hy), Function.comp_apply, hf.eq]

lemma returnOn_out {x : X 4} (hx : x ∉ F.event '' t)
    (hf : ∀ y ∈ t, F.At y)
    (hc : ∃ s, IsCompact s ∧ s ⊆ t ∧ ∀ y ∈ t, v y ≠ 0 → y ∈ s) :
    F.returnOn t v =ᶠ[𝓝 x] 0 := by
  obtain ⟨s, hs, hst, hv⟩ := hc
  have he : ContinuousOn F.event s :=
    fun y hy => (hf y (hst hy)).event.continuousAt.continuousWithinAt
  have hx' : x ∉ F.event '' s := fun h => hx (Set.image_mono hst h)
  filter_upwards [(hs.image_of_continuousOn he).isClosed.isOpen_compl.mem_nhds hx'] with z hz
  by_cases ha : z ∈ F.event '' t
  · obtain ⟨y, hy, rfl⟩ := ha
    rw [returnOn_eq hy (hf y hy), Pi.zero_apply]
    exact not_not.mp (fun e => hz ⟨_, hv y hy e, rfl⟩)
  · exact Set.indicator_of_notMem ha _

end Map

/-- Fixed ceiling cutoff. -/
def lid (y : X 4) : ℝ :=
  Real.smoothTransition (35 - 100 * y 0)

lemma lid_one {y : X 4} (h : y 0 < 0.31) : lid y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [h])

lemma lid_zero {y : X 4} (h : 0.35 ≤ y 0) : lid y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [h])

lemma lid_smooth : COn ⊤ lid Set.univ :=
  fun _ _ => Real.smoothTransition.contDiff.contDiffAt.comp _
    (contDiffAt_const.sub (contDiffAt_const.mul (by fun_prop)))

namespace Scales

variable (s : Scales)

lemma box_sub [Cur] (hp : 0 < s.r) (hr : s.r < 1) :
    s.box ⊆ Metric.closedBall (0 : X 4) 1 := by
  rintro y ⟨ha, hb⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← X.cons_tail y, X.norm_cons, Real.norm_eq_abs]
  exact max_le (ha.trans (by norm_num)).le
    (hb.le.trans (pow_le_one₀ hp.le hr.le))

lemma lid_tame (hy : Ev (y ∈ s.box)) :
    s.K.Tame y 0 0 lid := by
  refine ⟨Ev.all (lid_smooth _ trivial), ?_⟩
  simp only [Real.rpow_zero]
  apply Safe.sym _ (S := Metric.closedBall 0 1) (fun _ _ => lid_smooth _ trivial)
  apply Safe.of_compact (isCompact_closedBall ..)
  evt [hy, s.pos_r, s.r_lt_one] with hy hp hr
  exact s.box_sub hp hr hy

lemma lid_compact {E : Type} [AddCommGroup E] [Module ℝ E]
    [Cur] {v : X 4 → E} (hp : 0 < s.r) (hr : s.r < 1)
    (hs : ∀ y ∈ s.box, v y ≠ 0 → -0.31 < y 0 ∧ ‖X.tail y‖ ≤ s.r ^ 101) :
    ∃ t, IsCompact t ∧ t ⊆ s.box ∧ ∀ y ∈ s.box, lid y • v y ≠ 0 → y ∈ t := by
  let t := {y : X 4 | |y 0| ≤ 0.35 ∧ ‖X.tail y‖ ≤ s.r ^ 101}
  have ht : t ⊆ s.box := fun _ h => ⟨lt_of_le_of_lt h.1 (by norm_num),
    lt_of_le_of_lt h.2 (pow_lt_pow_right_of_lt_one₀ hp hr (by norm_num))⟩
  refine ⟨t, (isCompact_closedBall ..).of_isClosed_subset ?_ (ht.trans (s.box_sub hp hr)), ht, ?_⟩
  · exact (isClosed_le (continuous_apply 0).abs continuous_const).inter
      (isClosed_le (continuous_pi fun i => continuous_apply i.succ).norm continuous_const)
  · intro y hy hv
    obtain ⟨ha, hb⟩ := hs y hy (fun e => hv (by rw [e, smul_zero]))
    refine ⟨abs_le.mpr ⟨(by norm_num : (-0.35:ℝ) < -0.31).le.trans ha.le, ?_⟩, hb⟩
    by_contra! e
    exact hv (by rw [lid_zero e.le, zero_smul])

end Scales
end Slab

variable [Ground] [Ladder]

namespace Spar

variable (b : Spar c)

def lift [Cur] (v : k.Field) : k.Field :=
  b.F.returnOn c.s.box (fun y => lid y • v y)

variable {v : ℋ k.Field}

lemma short : Ev (∀ x, b.lift v x ≠ 0 → |x 0 - t.a.s| ≤ t.r ^ 5) := by
  have h : Ev (∀ y ∈ c.s.box, |b.F.event y 0 - t.a.s| ≤ t.r ^ 5) :=
    Ev.forall_imp.mpr fun _ hy => t.short (b.around (c.outer_box hy))
  evt [h]
  intro x hx
  have e : x ∈ b.F.event '' c.s.box :=
    not_not.mp fun n => hx (Set.indicator_of_notMem n _)
  obtain ⟨y, hy, rfl⟩ := e
  exact h y hy

lemma upper (h : Ev (y ∈ c.s.big)) (hw : Ev (b.F.event y ∈ Ep.wedge 25)) :
    Ev (y 0 < 0.31) := by
  evrw [b.via] at hw
  evt [b.offset h, (c.sees (b.out h)).upper (by constructor <;> norm_num) hw
    (show _ < 0.30 by norm_num)] with d u
  linarith only [(abs_le.mp d).1, u]

lemma through_lift (h : Ev (y ∈ c.s.box)) (hw : Ev (b.F.event y ∈ Ep.wedge 25)) :
    Ev (b.lift v ∘ b.F.event =ᶠ[𝓝 y] v) := by
  evt [b.upper (c.outer_box h) hw, b.presents, h] with u q h
  filter_upwards [c.s.open_box.mem_nhds h,
    (continuous_apply _).continuousAt.eventually (gt_mem_nhds u)] with z hz l
  rw [Function.comp_apply, lift, Map.returnOn_eq hz (q z (c.s.box_subset_big hz)).chart, lid_one l,
    one_smul]

variable {A : ℝ} {χ : ℋ (X 4 → ℝ)} (hv : b.Arrived A χ v)
include hv

lemma off (hx : Ev (x ∉ b.F.event '' c.s.box)) :
    Ev (b.lift v =ᶠ[𝓝 x] 0) := by
  evt [b.presents, hv.supp, c.s.pos_r, c.s.r_lt_one, hx] with q hs hp hr hx
  exact Map.returnOn_out hx (fun y hy => (q y (c.s.box_subset_big hy)).chart)
    (c.s.lid_compact hp hr hs)

/-- The chart cost is here, in the slope of the lifted estimate. -/
lemma lifted (x : ℋ (X 4)) :
    K.Tame x (t.m + 20*funds + (c.q+funds)) (c.charge + A*(t.m+funds)) (b.lift v) := by
  by_cases hx : Ev (x ∈ b.F.event '' c.s.box)
  swap
  · exact .of_zero (b.off hv (Ev.not_iff.mpr hx))
  obtain ⟨y, hy, e⟩ := Ev.exists_and.mp hx
  evrw [← e]
  have h := c.outer_box hy
  have n : 0 ≤ t.m + 20*funds := by price only [t.m_pos]
  have l : Ev (b.F.coord (b.F.event y) = y) :=
    (b.actual h).mono fun q => q.chart.eq
  have u : K.Tame (b.F.coord (b.F.event y)) (t.m + 20*funds) (c.charge + A*(t.m+funds))
      (fun z => lid z • v z) := by
    evrw [l]
    exact (((c.s.lid_tame hy).cap n).smul (hv.tame y hy)).mono (zero_add _).le
  have i := b.inverse y h
  refine (u.comp i.smooth (i.sym.drift.kpay (le_add_of_nonneg_left n) (by linarith only))).congr ?_
  evt [b.actual h, hy] with q hy
  exact Map.returnOn_germ c.s.open_box hy q.chart

lemma budgeted (ha : A ≤ Epoch.big 200000) : t.Budgeted (b.lift v) := by
  apply t.budgeted (b.lifted hv) b.short (by price only [c.lower]) (by price only [c.upper])
  have loss : A*(t.m+funds) ≤ Epoch.big 200000 * (t.m+p) :=
    (mul_le_mul_of_nonneg_right ha (by price only [t.m_pos])).trans
      (mul_le_mul_of_nonneg_left (by price only) (by price only))
  -- Cancellation q root.
  unfold WideSector.charge
  price only [loss, t.m_pos]

/-- On wedge 25 pass the solve through the chart inside,
and use the sliver's receipt outside (the chip of defect
is negligible there). -/
lemma pays (g : Sliver c χ) : t.Pays χ (b.lift v) := by
  intro x hx
  by_cases h : Ev (x ∈ b.F.event '' c.s.box)
  · obtain ⟨y, hy, e⟩ := Ev.exists_and.mp h
    evrw [← e] at hx
    evrw [← e]
    have d :
        K.Negl (c.w.z • ((t.op .act).act (b.lift v) (b.F.event y) -
          χ (b.F.event y) • t.defect (b.F.event y))) := by
      apply (hv.solves y hy).congr
      evt [b.actual (c.outer_box hy), b.through_lift (v := v) hy hx,
        (b.lifted hv (b.F.event y)).smooth] with q l s
      rw [← Pair.act_congr _ l, q.twin _ (s.lower le_top), smul_sub, source, smul_comm (χ _)]
    dominance only [d, c.mag_z]
  · have n : K.Negl (χ x • t.defect x) := by
      by_contra n
      apply h
      evt [g.receipt x hx n, b.reaches] with u r
      obtain ⟨y, hy, e⟩ := u
      exact e ▸ r y hy
    apply n.neg.congr
    evt [b.off hv (Ev.not_iff.mpr h)] with l
    rw [Twin.act_eq_zero _ l, zero_sub]

omit hv
include b

/-- With a crossing solver of controlled cost,
we can debit any sliver in this sector. -/
public theorem debit [Anchored] (hs : Succeeds A) (ha : A ≤ Epoch.big 200000)
    (g : Sliver c χ) :
    ∃ u : ℋ k.Field, t.Budgeted u ∧ t.Pays χ u := by
  obtain ⟨v, h⟩ := b.crossed g hs
  exact ⟨_, b.budgeted h ha, b.pays h g⟩

end Spar

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop
