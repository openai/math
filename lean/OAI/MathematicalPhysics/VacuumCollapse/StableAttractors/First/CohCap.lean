module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseRaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ClosePacket
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ClosePass
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohBoxAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleTrialAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfFilter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPSymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.FirstMatEntry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.AnchorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.BankAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionWheelAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveAllowed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatNoiseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Realize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatVertAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The cap estimate in the statistical construction ([V] D7)

The principal part of the linear cap correction can itself be put in
the order-zero mass (in addition to the loop effect). We must also
check a quadratic cap vertex after realization, using parity.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false
attribute [local instance 950] FiniteDimensional.rclike_to_real -- performance

open scoped Accelerate FastAdditive

namespace Coh

open Stat
attribute [local instance] Run.curr

@[expose] public section

variable [Cut] [Run]

/-- Criterion on the mass C representing the cap correction, plus
the quadratic cap estimate. Here u is a macro parameter. In `linear`
we apply C to the primary wave a; this suffices for the full wave y.
In `quad`, P indexes the adaptive inputs, f their primary waves'
coefficients, a the model coefficients with paired parity. -/
structure Guard (u : ℋ (X 4)) (C : ℋ MOp) : Prop where
  linear {a y : ℋ Met} (ha : Cost 1 1 .sup (-1) a) (hy : Cost 0.46 1 .sup (-1.55) (y-a)) :
    Pass (wheel u).g ((anchor u).B (Red.dD (wheel u).g y (wheel u).S) - C a)
  quad {P J : ℋ Type} [∀ [Cur], Nonempty P] [∀ [Cur], Fintype J] [∀ [Cur], Nonempty J]
    (hJ : Few N J) {f : ℋ (P → J → Met)}
    (hf : Price 1 1 .pos (-2.5) (fun p j (_ : Unit) => f p j))
    (h : ∀ p : ℋ P, ∃ a : ℋ (J → Met),
      One 1 1 .sup (-1) a ∧ One 1 1 .slice (-2) (fun j => f p j - a j) ∧ Parity a) :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ p : ℋ P,
      PassCap (capQuad u (∑ j, x j • f p j))

end

namespace Cap
open scoped StableAttractors.Price TensRing

open Red First.Mass
open Filter

abbrev D := Fin 4
abbrev R := X 4 → ℝ
abbrev Z := PDO.Symb 4

section

/-! ## Coefficients

In dD on stress we use the variation dΓ. Expand it in the y-jet
(one undifferentiated field or one derivative). -/

def word : Option D → List D := Option.toList

def jet (α : Option D) (p : Index) (y : Met) (x : X 4) : ℝ :=
  len x ^ (word α).length * pds (word α) y x p.1 p.2

def kdel (m : D) (p : Index) (i j k : D) : ℝ :=
  (if m = i then 1 else 0) * (if p.1 = j then 1 else 0) * (if p.2 = k then 1 else 0)

def factor (m : D) (p : Index) (j k l : D) : ℝ :=
  (kdel m p j k l + kdel m p k j l - kdel m p l j k) / 2

def gc (g : Met) (i j k : D) (p : Index) : Option D → R
  | none => fun x => - ((g x).inv i p.1 * Red.Γ g x p.2 j k)
  | some m => fun x => ∑ l, (g x).inv i l * factor m p j k l

def dc (w : Cell) (i : D) (p : Index) (α : Option D) : R :=
  fun x => ∑ j, ∑ k, gc w.g i j k p α x * w.S x j k

lemma gamma_eq {g y : Met} {x : X 4} (hg : x ≠ 0 → MetricAt 1 g x)
    (hy : x ≠ 0 → CAt 1 y x) (i j k : D) :
    dΓ g y x i j k =
      ∑ α, ∑ p, gc g i j k p α x * jet α p y x := by
  rw [dΓ_eq hg hy, Fintype.sum_option]
  simp only [Fintype.sum_prod_type, gc, factor, jet, word, pds, Option.toList_none,
    Option.toList_some, List.length_nil, List.length_cons, pow_zero, zero_add,
    pow_one, List.foldr_nil, List.foldr_cons]
  dsimp only [kdel]
  tens_ring

lemma dD_stress {w : Cell} {y : Met} {x : X 4} (hg : x ≠ 0 → MetricAt 1 w.g x)
    (hy : x ≠ 0 → CAt 1 y x) (i : D) :
    dD w.g y w.S x i = ∑ p, ∑ α, dc w i p α x * jet α p y x := by
  simp only [dD_eq, gamma_eq hg hy, dc]
  tens_ring

end

/- Coefficient estimates. -/

variable [Run]

abbrev Slow (f : ℋ R) := Cost 0 0 .sup 0 f

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma slow {f : ℋ (X 4 → E)} (h : Close.Full 1 f 1) : Cost 0 0 .sup 0 f :=
  Cost.of_slow_symbol (h.echo.mono fun h => h.2) (h.echo.mono fun h => h.1) h.jet

variable {a b : ℝ} {m : Mode} {e : ℝ}

lemma csum {ι : Type} [Fintype ι] {f : ℋ (ι → X 4 → E)}
    (h : ∀ i, Cost a b m e (f i)) :
    Cost a b m e (fun x => ∑ i, f i x) :=
  Price.sum_fixed fun i _ => h i

end

lemma mul_price {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
    [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]
    {a b e : ℝ} {m : Mode} {f : ℋ R} {g : ℋ (P → A → B → R)}
    (hf : Slow f) (hg : Price a b m e g) :
    Price a b m e (fun p i j x => f x * g p i j x) :=
  (hg.clmField (hf.clm (ContinuousLinearMap.mul ℝ ℝ))).up (by price)

lemma mul {f g : ℋ R} (hf : Slow f) (hg : Slow g) :
    Slow (fun x => f x * g x) := mul_price hf hg

lemma few : Few N Unit := .const _

variable [Cut] {u : ℋ (X 4)}

lemma gi (hu : Ev (u ∈ cube)) (i l : D) :
    Slow (fun x => ((wheel u).g x).inv i l) :=
  ((slow (Close.Here.inverse hu)).apply i).apply l

lemma slow_gc (hu : Ev (u ∈ cube)) (i j k : D) (p : Index) (α : Option D) :
    Slow (gc (wheel u).g i j k p α) := by
  cases α with
  | none => exact (mul (gi hu i p.1) (slow (Close.Here.gamma_el hu p.2 j k))).neg
  | some m =>
    unfold gc
    refine csum fun l => ?_
    refine ((gi hu i l).mul_real (factor m p j k l)).congr ?_
    evt []; funext x; exact mul_comm _ _

lemma slow_dc (hu : Ev (u ∈ cube)) (i : D) (p : Index) (α : Option D) :
    Slow (dc (wheel u) i p α) :=
  csum fun j => csum fun k =>
    mul (slow_gc hu i j k p α) (((slow (Close.Here.stress_full hu)).apply j).apply k)

/-! ## The symbol

Linear cap is a source (dD on stress) followed by B.
Write the source as op(full), where full = l+t of orders 0,1
respectively. Write B as op(b), order -1, plus smoothing.
Symbols b,t are imaginary in principal part on stress's support.
Use the real part of b t as symbol for C.

Componentwise: p input index, i vector index, q output index;
so the (q,p) entry sums `lead` over i. `SoundOp` tracks the order
and the necessary symmetries. Sort the output indices in b for
stress-index symmetry (B is already symmetric, so this preserves
the approximation to B). -/

open DSS hiding op

section
omit [Cut]
variable {m : ℝ} {a b : ℋ Z}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SoundOp.add (ha : SoundOp m a) (hb : SoundOp m b) : SoundOp m (a+b) :=
  ⟨ha.sym.add hb.sym, ha.re.mp (hb.re.mono fun h g => g.add h),
    ha.echo.mp (hb.echo.mono fun h g => g.add h)⟩

def realPart (a : Z) : Z := fun z => (a z).re

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SoundOp.real (ha : SoundOp m a) : SoundOp m (realPart a) := by
  refine ⟨ha.sym.clm (Complex.ofRealCLM.comp Complex.reCLM), ?_, ?_⟩
  · evt [ha.re] with h
    intro x hx ξ; simp [realPart, h x hx]
  · evt [ha.echo] with h
    intro ξ x; exact congrArg (fun a : ℂ => (a.re : ℂ)) (h ξ x)

lemma sound_sum {ι : Type} (s : Finset ι) {f : ℋ (ι → Z)}
    (h : ∀ i, SoundOp m (f i)) :
    SoundOp m (∑ i ∈ s, f i) := by
  rw [← Finset.sum_fn]
  refine Finset.sum_induction _ _ (fun _ _ => SoundOp.add) ?_ (fun i _ => h i)
  exact ⟨.zero, Ev.all (fun _ _ _ => by simp), Ev.all (fun _ _ => rfl)⟩

def coef (f : R) : Z := fun z => f z.1
def xi (i : D) : Z := fun z => Complex.I * z.2 i

lemma sound_coef {f : ℋ R} (hf : Slow f) : SoundOp 0 (coef f) := SoundOp.space hf

lemma sound_xi (i : D) : SoundOp 1 (xi i) := by
  refine ⟨?_, Ev.all (by intro x _ ξ; simp [xi]), Ev.all (fun _ _ => rfl)⟩
  exact ((standard N.g).xi.apply i).clm (Complex.I • Complex.ofRealCLM)

end

def sort (q : Index) : Index := (min q.1 q.2, max q.1 q.2)

section
omit [Run]
variable [Trial] (v : X 4) (q : Index) (i : D) (p : Index)

def b : Z := (anchor v).symbol (sort q).1 (sort q).2 i

def l : Z := coef (dc (wheel v) i p none)

def t : Z := ∑ j, coef (dc (wheel v) i p (some j)) * xi j

def full : Z := l v i p + t v i p

def lead : Z := realPart (b v q i * t v i p)

def box : Mass.Box := fun q p z => ∑ i, ((b v q i * t v i p) z).re

lemma entry_eq : entry (box v) q p = ∑ j, lead v q j p := by
  ext; simp [entry, box, lead, realPart]

lemma t_re (z : X 4 × X 4) : (t v i p z).re = 0 := by
  simp [t, xi, coef]

lemma error : b v q i * full v i p - lead v q i p =
    b v q i * l v i p + realPart (b v q i) * t v i p := by
  funext z; apply Complex.ext
  all_goals simp only [full, lead, realPart, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, t_re]
  all_goals ring

end

section
open scoped Dominance
variable (hu : Ev (u ∈ cube)) (q : Index) (i : D) (p : Index)
include hu

lemma sound_b : SoundOp (-1) (b u q i) := by
  obtain ⟨h, h', h''⟩ := (bank_wheel hu).symbol_order (sort q).1 (sort q).2 i
  exact ⟨h, h', h''⟩

lemma sound_l : SoundOp 0 (l u i p) := sound_coef (slow_dc hu ..)

lemma sound_t : SoundOp 1 (t u i p) :=
  sound_sum _ fun j => ((sound_coef (slow_dc hu ..)).mul (sound_xi j)).mono (by price)

lemma sound_full : SoundOp 1 (full u i p) :=
  ((sound_l hu i p).mono (by price)).add (sound_t hu i p)

lemma sound_lead : SoundOp 0 (lead u q i p) :=
  ((sound_b hu q i).mul (sound_t hu i p)).real.mono (by price)

lemma good : Good (box u) := by
  have h q p : SoundOp 0 (entry (box u) q p) := by
    simp only [entry_eq]
    exact sound_sum _ fun i => sound_lead hu q i p
  refine ⟨fun q p => (h q p).re, fun q p => (h q p).echo, fun q p => (h q p).sym, ?_⟩
  evt []
  intro q
  have hs : sort q.swap = sort q := Prod.ext (min_comm ..) (max_comm ..)
  funext p z
  simp [box, b, hs]

/-- On the relevant cone the order gain follows by b's parity;
outside it t vanishes by stress support. -/
lemma sound_error : SoundOp (-1) (b u q i * full u i p - lead u q i p) := by
  simp only [error]
  refine (((sound_b hu q i).mul (sound_l hu i p)).mono (by price)).add ?_
  have e := (sound_b hu q i).real.mul (sound_t hu i p)
  refine ⟨?_, e.re, e.echo⟩
  intro z hz
  by_cases hc : Ev (z.1 ∈ cone (anchor u).d)
  · have hb := ((bank_wheel hu).symbol_re (sort q).1 (sort q).2 i (hz.and hc)).clm Complex.ofRealCLM
    refine (hb.mul ((sound_t hu i p).sym z hz)).mono ?_
    dominance only [(Regime.br_facts z).2]
  · refine Gauge.Sym.zero.congr ?_
    evt [Ev.not_iff.mpr hc, wheel_allowed hu, Close.well_lt] with h ha hwl
    have hle : (anchor u).d ≤ lip := by
      change (well + lip)/2 ≤ lip
      price only [hwl]
    have hcl : IsClosed (cone (anchor u).d) :=
      isClosed_le (continuous_const.mul continuous_len) (by fun_prop)
    filter_upwards [continuous_fst.continuousAt.eventually (hcl.isOpen_compl.eventually_mem h)]
      with y hy
    have hs : (wheel u).S y.1 = 0 :=
      not_ne_iff.mp fun hs => hy ((ha.lower hle).2.supp hs)
    simp [t, coef, dc, hs]

end

lemma family : ∃ C, Family box C := by
  refine family_exists box ?_ fun _ => good
  have h : Ev (∀ u ∈ cube, Red.Dock 1 per (anchor u) bank) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hu => (bank_wheel hu).dock 1
  evt [h, wheel_cont] with hw hc
  intro q p x hx ξ
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  have hwc : Continuous (fun v : cube => wheel v) := hc.domRestrict
  have hg (y) : Continuous (fun v : cube => (wheel v).g y) :=
    (continuous_apply y).comp hwc.fst
  have hi : Continuous (fun v : cube => ((wheel v).g x).inv) :=
    continuous_iff_continuousAt.mpr fun v =>
      (Mat.continuousAt_inv ((hw v v.property).temp x hx).lorentz.det).comp
        (f := fun v : cube => (wheel v).g x) (hg x).continuousAt
  have hb (i : D) : Continuous (fun v : cube => b v q i (x, ξ)) :=
    continuous_symbol (g := fun v : cube => (wheel v).g) (fun v => hw v v.property) hg ..
  simp only [Set.domRestrict_def, box, t, Pi.mul_apply, Finset.sum_apply, coef, dc, gc]
  fun_prop

/-! ## Linear cap error (componentwise symbolic composition) -/

section
omit [Cut]
variable {a : ℝ} {ι : Type} [Fintype ι] {f : ℋ R} {z : ℋ Z}

lemma op_sum (hz : SoundOp (-1) z) {f : ℋ (ι → R)}
    (hf : ∀ i, Packet a 1 (f i)) :
    Ev (DSS.op z (∑ i, f i) = ∑ i, DSS.op z (f i)) := by
  obtain ⟨_, _, ht⟩ := hz.sym.temper
  evt [ht, Ev.forall_finite.mpr (fun i => (hf i).has 10)] with ht hf
  exact ht.op_sum (by norm_num [Ready]) hf

lemma sum_op (hf : Packet a 1 f) {z : ℋ (ι → Z)}
    (h : ∀ i, SoundOp 0 (z i)) :
    Ev (DSS.op (∑ i, z i) f = ∑ i, DSS.op (z i) f) := by
  have ht : Ev (∀ i, ∃ m C, Temper m C (z i) ∧ Ready 4 m 10) := by
    refine Ev.forall_finite.mpr fun i => ?_
    obtain ⟨_, _, ht⟩ := (h i).sym.temper
    exact ht.mono fun ht => ⟨_, _, ht, by norm_num [Ready]⟩
  evt [ht, hf.has 10] with ht hf
  exact Temper.sum_op ht hf

end

def comp (p : Index) (y : Met) : R := fun x => y x p.1 p.2

def source [Trial] (v : X 4) (y : Met) : Vec := dD (wheel v).g y (wheel v).S

def cap [Trial] (v : X 4) (y : Met) : Met := (anchor v).B (source v y)

lemma metric (hu : Ev (u ∈ cube)) : Ev (∀ x, x ≠ 0 → MetricAt 1 (wheel u).g x) :=
  (Close.Here.seat hu).mono fun h _ => h.metricAt (n := 1) (by decide)

variable {a e : ℝ} {y : ℋ Met}

lemma full_eq (hu : Ev (u ∈ cube)) (hy : Packet a 1 y) (i : D) (p : Index) :
    Ev (∀ x, DSS.op (full u i p) (comp p y) x =
      ∑ α, dc (wheel u) i p α x * jet α p y x) := by
  obtain ⟨_, _, ht⟩ := (sound_full hu i p).sym.temper
  let L := Mat.getCLM p
  evt [ht, hy.has 10, hy.zero] with ht hh hz
  intro x
  by_cases hx : x = 0
  · simp [hx, op_zero, Fintype.sum_option, jet, word, pds, hz]
  change DSS.op _ (L ∘ y) _ = _
  rw [ht.op_clm (by norm_num [Ready]) hh L, Function.comp_apply,
    op_diffpoly word (fun α => dc (wheel u) i p α x) _ hh hx]
  · simp [jet, L, Mat.getCLM]
  · intro ξ
    simp [full, l, t, xi, coef, Fintype.sum_option, word]
  · intro α; cases α <;> norm_num [Ready, word]

lemma source_eq (hu : Ev (u ∈ cube)) (hy : Packet a 1 y) (i : D) :
    Ev ((fun x => source u y x i) = ∑ p, DSS.op (full u i p) (comp p y)) := by
  evt [metric hu, hy.reg.cAt 1, Ev.forall_finite.mpr (full_eq hu hy i)] with hg hy he
  funext x
  simp only [Finset.sum_apply, he, source, dD_stress (hg x) (hy x)]

lemma cost_full (hu : Ev (u ∈ cube)) (ha : a ≤ 1) (hy : Cost a 1 .sup e y)
    (i : D) (p : Index) :
    Cost a 1 .sup (e+1) (DSS.op (full u i p) (comp p y)) := by
  have h := sound_full hu i p
  exact (h.price few few ((hy.apply p.1).apply p.2)).up (by price)

lemma cost_source (hu : Ev (u ∈ cube)) (ha : a ≤ 1) (hy : Cost a 1 .sup e y) :
    Cost a 1 .sup (e+1) (source u y) := by
  refine Price.pi fun i => ?_
  refine Cost.congr (csum (cost_full hu ha hy i)) ?_
  evt [source_eq hu hy.packet i] with h
  simpa only [← Finset.sum_apply] using h.symm

lemma comp_error (hu : Ev (u ∈ cube)) (ha : a ≤ 1) (hy : Cost a 1 .sup e y)
    (q : Index) (i : D) (p : Index) :
    Cost a 1 .sup (e-a)
      (DSS.op (b u q i) (DSS.op (full u i p) (comp p y)) -
       DSS.op (lead u q i p) (comp p y)) := by
  have hb := sound_b hu q i
  have hf := sound_full hu i p
  have he := sound_error hu q i p
  have h : Cost a 1 .sup e (comp p y) := (hy.apply p.1).apply p.2
  have hh₁ := h.op_comp few few hb.sym (N.const_bd 1) hb.re hb.echo
    hf.sym (N.const_bd 1) hf.re hf.echo
  have hh₂ := he.price few few h
  refine Cost.congr (Cost.add (hh₁.up (by price)) (hh₂.up (by price))) ?_
  obtain ⟨_, _, ht⟩ := ((hb.mul hf).mono (show _ ≤ 0 by price)).sym.temper
  obtain ⟨_, _, ht'⟩ := (sound_lead hu q i p).sym.temper
  evt [ht, ht', h.packet.has 10] with ht ht' h
  rw [ht.sub_op ht' (by norm_num [Ready]) h]
  abel

omit [Cut] in
lemma gear {f : ℋ Vec} (hf : Cost a 1 .sup e f) (s : ℝ) :
    Ev (Gear.Has per s f) :=
  hf.packet.zero.and (hf.packet.has s)

/-- B minus op(b) on positive-frequency vectors is negligible. -/
lemma smoothing (hu : Ev (u ∈ cube)) (hlo : 0 < a) (ha : a ≤ 1) {f : ℋ Vec}
    (hf : Cost a 1 .sup e f) (q : Index) (c : ℝ) :
    let r : ℋ R := fun x => (anchor u).B f x q.1 q.2 -
          ∑ i, DSS.op (b u q i) (fun y => f y i) x
    Cost a 1 .sup c r := by
  intro r
  have hw := bank_wheel hu
  have h (t z : ℝ) : Ev (r 0 = 0 ∧ Has per t r) ∧ N.Bd z (hnorm per t r) := by
    let s := max (max 0 t) ((e-z)/a)
    obtain ⟨K, hK, hB⟩ := hw.symbol_op (sort q).1 (sort q).2 (show 0 ≤ s by price!)
    have hb : Ev (r 0 = 0 ∧ Bd per t r (K * hnorm per (-s) f)) := by
      evt [hB, gear hf 10, hw.dock 0] with hB hf hd
      have hs := (hd.B_spec (by norm_num) (by norm_num) hf).2.1
      have hq (x : X 4) : (anchor u).B f x q.1 q.2 = (anchor u).B f x (sort q).1 (sort q).2 := by
        rcases le_total q.1 q.2 with h|h
        · simp [sort, min_eq_left h, max_eq_right h]
        · simpa [sort, min_eq_right h, max_eq_left h] using hs x q.1 q.2
      simp only [r, hq]
      have hd := hB.2 f hf
      exact ⟨hd.1.1, Bd.lower ⟨hd.1.2, hd.2⟩ (by price!)⟩
    refine ⟨hb.mono fun h => ⟨h.1, h.2.1⟩, ?_⟩
    refine ((hK.mul (hf.toSlice.toSlab.sob (-s))).mono (by price!)).mono_left ?_
    evt [hb]
    rw [Real.norm_of_nonneg (hnorm_nonneg ..)]
    exact hb.2.2.trans (le_abs_self _)
  -- Thus every band works; intersect two disjoint ones.
  have hp (i : ℝ) : Packet i i r := Packet.of_sob ((h 0 0).1.mono (·.1))
    (fun t => (h t 0).1.mono (·.2)) 0 (fun t => (h t _).2) le_rfl
  exact Cost.sup_iff.mpr ⟨(hp 1).mono ha le_rfl,
    fun x => ((hp 0).inter (hp 1)).negl_of_lt (by price) x c⟩

variable {C : ℋ MOp}

/-- Combine: replace B by op(b), composition by symbol product,
product by `lead`, with the gain at the lower frequency bound. -/
lemma cap_error (hu : Ev (u ∈ cube)) (hr : Represents (box u) C)
    (hlo : 0 < a) (ha : a ≤ 1) (hy : Cost a 1 .sup e y) :
    Cost a 1 .sup (e-a) (cap u y - C y) := by
  have hs := cost_source hu ha hy
  suffices ∀ q : Index, Cost a 1 .sup (e-a) (comp q (cap u y - C y)) from
    Price.pi fun j => Price.pi fun k => this (j, k)
  intro q
  refine ((smoothing hu hlo ha hs q (e-a)).add
    (csum fun i => csum (comp_error hu ha hy q i))).congr ?_
  have he := Ev.forall_finite.mpr fun i =>
    op_sum (sound_b hu q i) (fun p => (cost_full hu ha hy i p).packet)
  have he' := Ev.forall_finite.mpr fun p =>
    sum_op (f := comp p y) ((hy.packet.apply p.1).apply p.2) (fun i => sound_lead hu q i p)
  evt [he, he', Ev.forall_finite.mpr (source_eq hu hy.packet),
    hr hy.packet] with he he' heq hC
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, comp, cap, heq, he, hC, Mass.op, entry_eq]
  change _ = _ - ∑ p, DSS.op (∑ j, lead u q j p) (comp p y) x
  simp only [he', Finset.sum_apply]
  tens_ring

lemma linear (hu : Ev (u ∈ cube)) (hr : Represents (box u) C)
    {f : ℋ Met} (hf : Cost 1 1 .sup (-1) f)
    (hy : Cost 0.46 1 .sup (-1.55) (y-f)) :
    Pass (wheel u).g (cap u y - C f) := by
  have h₁ := cap_error hu hr (by price) le_rfl hf
  have h₂ := cap_error hu hr (by price) (by price) hy
  have h₃ : Cost 0.46 1 .sup (-1.55) (C (y-f)) := hr.price (good hu) hy few few
  suffices h : Cost 0.46 1 .sup (-1.55) (cap u y - C f) from
    Pass.direct _ zero_le_one h.toSlice.toSlab (by norm_num [radExp])
  refine ((h₃.add (h₂.up (by price))).add (h₁.mono (by price) le_rfl (by price))).congr ?_
  evt [gear (cost_source hu (by price) hy) 6, gear (cost_source hu le_rfl hf) 6,
    hy.packet.reg.cAt 1, hf.packet.reg.cAt 1, metric hu, (bank_wheel hu).dock 0]
    with hs ht hy hf hg hd
  have he : source u y = (1 : ℝ) • source u (y-f) + (1 : ℝ) • source u f := by
    funext x
    simpa using! dD_lin (f := (wheel u).S) 1 1 (hg x) (hy x) (hf x)
  unfold cap
  rw [he, hd.B_lin hs ht, one_smul, one_smul]
  abel

/-! ## Quadratic cap

Decompose into elementary vertices: a slow coefficient multiplying
a jet of order zero or one times an order-zero transform. -/

variable {P J : ℋ Type} [∀ [Cur], Nonempty P] [∀ [Cur], Fintype J] [∀ [Cur], Nonempty J]

abbrev OneR (m : Mode) (e : ℝ) (f : ℋ (J → R)) :=
  Price 1 1 m e (fun (_ : Unit) j (_ : Unit) => f j)

section
omit [Cut]

lemma pair (hJ : Few N J) {m : Mode} (hm : m.Det)
    {r s : ℝ} {f g : ℋ (J → R)} (hf : OneR .sup r f) (hg : OneR m s g) :
    Cost 0 1 m (r+s) (fun x => ∑ j, f j x * g j x) := by
  have h := Price.raw (ContinuousLinearMap.mul ℝ ℝ) (RawV.det hm)
    (by price) (by price) (.inl le_rfl) few few hJ hf (hg.swap hm)
  exact h.mono le_rfl (by price) (by price)

set_option backward.isDefEq.respectTransparency.types false in
lemma white_tensor (hJ : Few N J) {f g : ℋ (P → J → R)}
    (hf : Price 1 1 .pos (-1.5) (fun p j (_ : Unit) => f p j))
    (hg : Price 1 1 .pos (-2.5) (fun p j (_ : Unit) => g p j)) :
    Price 0 1 .pos (-2.5)
      (fun p (j : J × J) (_ : Unit) x => f p j.1 x * g p j.2 x) := by
  classical
  have ha := (hg.amp (.inl rfl) J).reindex
    (α := Equiv.prodComm J J) (β := fun j : J => ((), j))
    (Ev.all (fun h => (Equiv.prodComm J J).injective h))
    (Ev.all (fun h => congrArg Prod.snd h))
  have h := Price.raw (ContinuousLinearMap.mul ℝ ℝ) .ppp
    (by price) (by price) (.inl le_rfl) (hJ.prod hJ) few hJ hf ha
  refine (h.mono le_rfl (by price) (by price)).congr ?_
  evt []
  funext p j _ x
  simp [ite_apply, mul_ite]

def slot (α : Option D) (p : Index) : Tay.Slot :=
  (α.elim .val .one, p)

/-- Everywhere-linearized jet. -/
def jp (α : Option D) (p : Index) (y : Met) : R :=
  fun x => Tay.jetop x y (slot α p)

omit [Run] in
lemma slot_deg (α : Option D) (p : Index) :
    (Tay.deg (slot α p) : ℝ) ≤ 1 := by
  cases α <;> norm_num [slot, Tay.deg, Tay.Dr.word]

lemma jp_eq (hy : Packet a 1 y) :
    Ev (∀ α p, jp α p y = jet α p y) := by
  evt [hy.jetop_eq] with h
  intro α p; funext x
  unfold jp; rw [h]
  cases α <;> rfl

lemma simple (hJ : Few N J) {m : Mode} {f : ℋ (P → J → Met)}
    (hf : Price 1 1 m e (fun p j (_ : Unit) => f p j)) (hc : Simple C)
    (q : Index) :
    Price 1 1 m e (fun p j (_ : Unit) => comp q (C (f p j))) := by
  rcases hc with h|⟨_, hg, hr⟩
  · refine ((hf.apply q.1).apply q.2).congr ?_
    evt [h]; rw [h]; rfl
  · exact ((hr.price hg hf hJ few).apply q.1).apply q.2

/-- Contracting the two factors. On g, parity kills the leading term.
Transfer using the slice error. -/
lemma contraction (hJ : Few N J) {f g : ℋ (J → Met)}
    (hf : One 1 1 .sup (-1) f) (hg : One 1 1 .sup (-1) g)
    (he : One 1 1 .slice (-2) (fun j => f j - g j))
    (hp : Parity g) (hc : Simple C) (α : Option D) (p q : Index) :
    Cost 0 1 .slice (-1 - 1e-9)
      (fun x => ∑ j, jp α p (f j) x * comp q (C (f j)) x) := by
  have h₁ : OneR .sup _ (fun j => jp α p (g j)) :=
    hg.jetop hJ few (slot α p)
  have h₂ : OneR .sup _ (fun j => comp q (C (g j))) :=
    simple hJ hg hc q
  have h : Cost 0 1 .sup (-1 - 1e-9)
      (fun x => ∑ j, jp α p (g j) x * comp q (C (g j)) x) := by
    have h := pair hJ (by trivial) h₁ h₂
    cases α with
    | none => exact h.up (by norm_num [slot, Tay.deg, Tay.Dr.word])
    | some i => exact Cost.sup_iff.mpr ⟨h.packet, hp C hc i p.1 p.2 q.1 q.2⟩
  have h₃ := pair hJ (by trivial) h₁ (simple hJ he hc q)
  have h₄ := pair hJ (by trivial) (simple hJ hf hc q) (he.jetop hJ few (slot α p))
  refine ((h.toSlice.add (h₃.up (by price [slot_deg α p]))).add
      (h₄.up (by price [slot_deg α p]))).congr ?_
  evt []; funext x
  simp only [jp, comp, map_sub, Pi.sub_apply, Pi.add_apply]
  tens_ring

end

lemma cheap {v : ℋ Vec} (hv : Cost 0 1 .slice (-1 - 1e-9) v) :
    PassCap v := by
  refine .of_dyPass hv.packet fun j i hi _ hi' h => ?_
  refine PassCap.direct hi ((hv.toSlab.dyPass few few h).band_mono (by price) (by price)) ?_
  rw [max_eq_right (by price)]
  unfold radExp; price

/-- Passing a white second chaos by the dyad test. -/
lemma white_pass [∀ [Cur], DecidableEq J] (hJ : Few N J)
    {f : ℋ (P → J × J → Vec)}
    (hf : Price 0 1 .pos (-2.5) (fun p j (_ : Unit) => f p j)) :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ p : ℋ P,
      PassCap (∑ j, wick2 x j • f p j) := by
  filter_upwards [wick2_ok.realize (hJ.prod hJ) hf,
    wick2_ok.realize_dy (hJ.prod hJ) (fun k p j => dyPass k (f p j))]
    with x hr hd p
  refine .of_dyPass (hr p).packet fun k i hi _ hi' hk => ?_
  have h := hd k hk.bd.modt ((hf.dyPass (hJ.prod hJ) few hk).band_mono
    (le_max_right ..) (min_le_right ..)) p
  simp only [map_sum, map_smul]
  refine PassCap.direct hi h.toSlice.toSlab ?_
  rw [max_eq_right (by price)]
  unfold radExp; price

variable {f : ℋ (P → J → Met)}

/-- A vertex that passes after realization on f. -/
def Paid (f : ℋ (P → J → Met)) (V : ℋ (Met → Vec)) : Prop :=
  ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ p : ℋ P, PassCap (V (∑ j, x j • f p j))

omit [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty J] in
lemma paid_sum {ι : Type} [Fintype ι] {V : ℋ (ι → Met → Vec)}
    (h : ∀ i, Paid f (V i)) :
    Paid f (fun y z => ∑ i, V i y z) := by
  rw [← sum_fn₃]
  refine Finset.sum_induction _ _ ?_ (.of_forall fun _ _ => PassCap.zero) (fun i _ => h i)
  exact fun _ _ ha hb => (ha.and hb).mono fun _ pair p => (pair.1 p).add (pair.2 p)

def unit (i : D) : ℝ →L[ℝ] X 4 := ContinuousLinearMap.single ℝ (fun _ => ℝ) i

omit [Cut] [Run] in
lemma unit_eq (j : D) (s : ℝ) (i : D) :
    unit j s i = (if i = j then 1 else 0) * s := by
  by_cases hi : i = j <;> simp [unit, hi]

section

variable (hJ : Few N J)
  (hf : Price 1 1 .pos (-2.5) (fun p j (_ : Unit) => f p j))
  (h : ∀ p : ℋ P, ∃ g : ℋ (J → Met),
      One 1 1 .sup (-1) g ∧ One 1 1 .slice (-2) (fun j => f p j - g j) ∧ Parity g)
include hJ hf

omit [Cut] in
lemma realized :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ p : ℋ P,
      Cost 1 1 .sup (-1) (∑ j, x j • f p j) :=
  (wick1_ok.realize hJ hf).mono fun _ h p => (h p).up (by price)

include h

/-- Basic pairing: Wick part white; covariance by contraction above. -/
lemma paid_jp (hc : Simple C)
    {k : ℋ R} (hk : Slow k) (α : Option D) (p q : Index) (i : D) :
    Paid f (fun y z => unit i (k z * (jp α p y z * comp q (C y) z))) := by
  classical
  have hh := white_tensor hJ (f := fun r j => jp α p (f r j))
    ((hf.jetop hJ few (slot α p)).up (by price [slot_deg α p])) (simple hJ hf hc q)
  refine (white_pass hJ ((mul_price hk hh).clm (unit i))).mono ?_
  intro x hx r
  obtain ⟨_, hg, he, hp⟩ := h r
  have hd := contraction hJ
    (((hf.bernPos hJ (by price)).reparam (fun _ => r)).up (by price))
    hg he hp hc α p q
  have hp' := cheap ((mul_price hk hd).clm (unit i))
  refine ((hx r).add hp').congr ?_
  evt []
  funext z l
  simp only [wick2, unit_eq, jp, comp, Fintype.sum_prod_type,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_smul]
  tens_ring

/-- Transform by cap in place of C (using `cap_error`). -/
lemma paid_cap (hu : Ev (u ∈ cube)) (hr : Represents (box u) C)
    {k : ℋ R} (hk : Slow k) (α : Option D) (p q : Index) (i : D) :
    Paid f (fun y z => unit i (k z * (jp α p y z * comp q (cap u y) z))) := by
  have hc : Simple C := .inr ⟨_, good hu, hr⟩
  filter_upwards [realized hJ hf, paid_jp hJ hf h hc hk α p q i] with x hx hd r
  let y : ℋ Met := ∑ j, x j • f r j
  have he : Cost 0 1 .sup (-1 - 1e-9)
      (fun z => jp α p y z * comp q (cap u y - C y) z) := by
    have hp := pair few (m := .sup) trivial ((hx r).jetop few few (slot α p))
      (((cap_error hu hr (by price) le_rfl (hx r)).apply q.1).apply q.2)
    simp only [Fintype.sum_unique] at hp
    exact hp.up (by price [slot_deg α p])
  refine ((hd r).add (cheap ((mul_price hk he.toSlice).clm (unit i)))).congr ?_
  evt []; funext z
  simp only [comp, y, Pi.add_apply, Pi.sub_apply, mul_sub, map_sub, add_sub_cancel]

lemma quad (hu : Ev (u ∈ cube)) (hr : Represents (box u) C) :
    Paid f (capQuad u) := by
  have hid : Simple (LinearMap.id : ℋ MOp) := .inl (Ev.all rfl)
  have hv₁ := paid_sum fun i => paid_sum fun l => paid_sum fun j =>
    paid_sum fun p => paid_sum fun α =>
      paid_jp hJ hf h hid (mul (gi hu i l) (slow_dc hu j p α)) α p (l, j) i
  have hv₂ := paid_sum fun i => paid_sum fun j => paid_sum fun k =>
    paid_sum fun α => paid_sum fun p =>
      paid_cap hJ hf h hu hr (slow_gc hu i j k p α) α p (j, k) i
  filter_upwards [realized hJ hf, hv₁, hv₂] with x hx h₁ h₂ r
  refine ((PassCap.zero.sub (h₁ r)).sub (h₂ r)).congr ?_
  let y : ℋ Met := ∑ j, x j • f r j
  have hy : Packet 1 1 y := (hx r).packet
  evt [metric hu, hy.reg.cAt 1, jp_eq hy] with hg hy he
  funext z i
  change _ = - ((((wheel u).g z).inv.mm (y z)).mv
    (dD (wheel u).g y (wheel u).S z)) i -
    dD (wheel u).g y (cap u y) z i
  rw [dD_eq (f := cap u y)]
  have ey : (∑ j, x j • f r j) = y := rfl
  simp only [Pi.sub_apply, Pi.zero_apply, Finset.sum_apply, unit_eq, ey,
    LinearMap.id_apply, comp, he, Mat.mm, Mat.mv, gamma_eq (hg z) (hy z),
    dD_stress (hg z) (hy z)]
  tens_ring

end
end Cap

public lemma exists_guard [Cut] [Run] :
    ∃ b C, Mass.Family b C ∧ ∀ u : ℋ (X 4), Ev (u ∈ cube) → Guard u (C u) := by
  obtain ⟨C, hC⟩ := Cap.family
  refine ⟨_, C, hC, fun _ hu => ⟨Cap.linear hu (hC.rep hu), ?_⟩⟩
  exact fun hJ _ hf h => Cap.quad hJ hf h hu (hC.rep hu)

end Coh

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
