module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Climate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Statement
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pairing
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Filter Set Topology

variable [Scale]

open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

open Compile
variable [Params] {v : Venue} {g : Vie}

/-! ## The smooth day as a cleared day

For applying all the common horizontal-level and support lemmas. -/

def uncut (g : Vie) : Cut := ⟨smoothView g, 1, fun _ => 1⟩

private lemma noLayer : Layer v 1 where
  bill := (Tab.const 1).mono (norm_one.le.trans (one_le_cost _))
  wisp := by
    rw [sub_self]
    have nn : 0 ≤ fine * bandwidth⁻¹ := by positivity
    exact ⟨RegularOn.const _, nn, 0, RegularOn.const _, fun _ _ => norm_zero.le.trans nn,
      fun _ _ _ => by rw [Pi.zero_apply, zero_mul]; exact dirDerivWithin_const ..⟩

lemma Day.uncut [HarmonicTransfer.FarApart] (h : Day v g) : ClearDay v (PressureLaw.uncut g) where
  venue := h.venue
  vie := h.vie
  support := h.support.mono (h.venue.core.trans h.venue.cover)
  layer := noLayer
  mask _ := noLayer
  move := fun _ ht _ hx _ hy => (h.move _ ht _ hx _ hy).mono_set
    (union_subset_union (prod_mono Subset.rfl hor_ball) Subset.rfl)
  dir i := by
    change Tab _ (fun _ => fixed i - fixed i) fine
    rw [sub_self]
    exact Tab.zero.mono (Real.exp_pos _).le
  horizontal _ _ _ := rfl
  rate := by
    have p : sunny.Gives (cloudy v) :=
      .design_pose le_rfl (by tfast) (fun _ => Subset.rfl)
    exact ⟨h.rate.Y.restrict p.box, h.rate.F.restrict p.box,
      h.rate.A.restrict p.box, h.rate.density.restrict p.box,
      h.rate.inverse.restrict p.box, h.rate.L.restrict p.box,
      fun x hx ht => (h.rate.relative x hx ht).mono_set ((p.box (b := v.b)).thin x)⟩

/-! ## Normalized comparisons -/
namespace Slice

/-- Relative error rate. -/
abbrev discount := (peak 2)⁻¹

/-- Inflated bootstrap budget, so (for instance) a comparison with
this price corresponds to allowing error D. -/
abbrev reserve (D : ℝ) := peak 2 * D

section
omit [Scale]

lemma reserve_nonneg {D} (h : 0 ≤ D) : 0 ≤ reserve D :=
  mul_nonneg (Real.exp_pos _).le h

lemma due (D : ℝ) : discount * reserve D = D :=
  inv_mul_cancel_left₀ (Real.exp_pos _).ne' _

lemma due_mul (A D : ℝ) : discount * (A * reserve D) = A * D := by
  rw [mul_left_comm, due]

lemma discount_nonneg : 0 ≤ discount :=
  inv_nonneg.mpr (Real.exp_pos _).le

lemma discount_le [HarmonicTransfer.FarApart] : discount ≤ 1 := by tfast

end

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- The extra derivative is priced across the whole test set. -/
structure Shadow (b : Box X) (d : X) (f g : X → E) (A : ℝ) : Prop where
  slow : PlusTab b univ d f A
  pair : PairTab b f g discount A

variable {k j : ℕ} {A B : ℝ}

abbrev SlowX (v : Venue) (k : ℕ) (f : AsymptoticVector3 → E) :=
  PlusTab (place v k) univ riseDir f

abbrev Slow (v : Venue) (k : ℕ) (f : FieldOn E) :=
  Extra (body k) v.b univ riseDir f

abbrev CompareX (v : Venue) (k : ℕ) (f g : AsymptoticVector3 → E) :=
  Shadow (place v k) riseDir f g

abbrev Compare (v : Venue) (k : ℕ) (f g : FieldOn E) :=
  Shadow (full.box v k) (0, riseDir) f g

namespace Shadow

variable {b : Box X} {d : X} {f f' g g' : X → E}

lemma mono (h : Shadow b d f g A) (p : A ≤ B) : Shadow b d f g B :=
  ⟨h.slow.mono p, h.pair.mono p⟩

lemma same (h : PlusTab b univ d f A) : Shadow b d f f A :=
  ⟨h, .same discount_nonneg h.tab⟩

lemma congr (h : Shadow b d f g A)
    (l : EqOn f' f b.U) (r : EqOn g' g b.U) :
    Shadow b d f' g' A :=
  ⟨h.slow.congr l, h.pair.congr h.slow.isOpen l r⟩

lemma zero (o : IsOpen b.U) :
    Shadow b d (0 : X → E) 0 0 :=
  .same ((PlusTab.const o 0).mono (norm_zero.le))

lemma level (h : Shadow b d f g A) (hk : j ≤ b.grade) :
    Shadow (b.level j) d f g A :=
  ⟨h.slow.level hk, h.pair.restrict (.level hk)⟩

variable [ModelVectorSpace E E₀]

lemma of_diff [HarmonicTransfer.FarApart] (hf : PlusTab b univ d f A)
    (h : Tab b (g - f) (discount * A)) :
    Shadow b d f g A :=
  ⟨hf, hf.tab,
    by
      rw [← sub_add_cancel g f]
      exact (h.add hf.tab).mono
        (max_le (mul_le_of_le_one_left hf.nonneg discount_le) le_rfl),
    h, discount_nonneg⟩

lemma add (h : Shadow b d f g A) (p : Shadow b d f' g' B) :
    Shadow b d (f + f') (g + g') (A ⊔ B) :=
  ⟨h.slow.add p.slow, h.pair.add p.pair⟩

lemma smul {r s : X → 𝓡} (h : Shadow b d r s A) (p : Shadow b d f g B) :
    Shadow b d (fun x => r x • f x) (fun x => s x • g x) (A * B) :=
  ⟨h.slow.smul p.slow, h.pair.smul p.pair⟩

lemma total [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] {ι : Type} [Index ι] {f g : ι → X → E}
    (o : IsOpen b.U)
    (sf : Store b.U f) (sg : Store b.U g)
    (h : ∀ i, Shadow b d (f i) (g i) A) :
    Shadow b d (fun x => total fun i => f i x) (fun x => total fun i => g i x)
      (‖Index.size ι‖ * A) := by
  have f0 : Bill b f A := ⟨sf, fun i => (h i).pair.left⟩
  have g0 : Bill b g A := ⟨sg, fun i => (h i).pair.right⟩
  have f1 : Bill (b.window univ) (fun i => dirDerivWithin univ d (f i)) A :=
    ⟨sf.cd o _, fun i => (h i).slow.extra⟩
  have e : Bill b (fun i => g i - f i) (discount * A) :=
    ⟨sg.sub sf, fun i => (h i).pair.diff⟩
  have t := f0.tab_total o
  refine ⟨⟨o, t, (f1.tab_total o).congr o fun _ hx => sf.dirDerivWithin_total o hx d⟩,
    t, g0.tab_total o, ?_, discount_nonneg⟩
  rw [mul_left_comm]
  exact (e.tab_total o).congr o fun _ hx => (total_sub (sg.varies hx) (sf.varies hx)).symm

end Shadow

lemma CompareX.drop {f g : AsymptoticVector3 → E} (h : CompareX v k f g A)
    (p : j ≤ k) : CompareX v j f g A := h.level p

lemma Compare.drop {f g : FieldOn E} (h : Compare v k f g A)
    (p : j ≤ k) : Compare v j f g A := h.level p

lemma Slow.at_time {f : FieldOn E} (h : Slow v k f A) (hv : v.OK)
    {t} (ht : t ∈ span) : SlowX v k (slice f t) A :=
  h.slice hv.board (hv.span ht) ht

lemma CompareX.static {f g : AsymptoticVector3 → E} (h : CompareX v k f g A) (hv : v.OK) :
    Compare v k (fun p => f p.2) (fun p => g p.2) A :=
  ⟨PlusTab.static (d := body k) h.slow hv.board,
    h.pair.left.static, h.pair.right.static, h.pair.diff.static, h.pair.nonneg⟩

lemma Compare.at_time {f g : FieldOn E} (h : Compare v k f g A)
    (hv : v.OK) {t} (ht : t ∈ span) :
    CompareX v k (slice f t) (slice g t) A :=
  ⟨Slow.at_time h.slow hv ht,
    h.pair.left.slice (hv.span ht) ht, h.pair.right.slice (hv.span ht) ht,
    h.pair.diff.slice (hv.span ht) ht, h.pair.nonneg⟩

lemma Compare.of_slice [ModelVectorSpace E E₀] {f g : FieldOn E}
    (hv : v.OK) (ha : 0 ≤ A) (rf : RegularOn f v.b.dom) (rg : RegularOn g v.b.dom)
    (h : ∀ t ∈ span, CompareX v k (slice f t) (slice g t) A) :
    Compare v k f g A := by
  have s : Slow v k f A :=
    .of_slice hv.board rf ha (fun _ _ => rfl) fun t ht _ => (h t ht).slow
  exact ⟨s, s.tab,
    Lane.full_horizontal.of_slice hv rg ha fun t ht => (h t ht).pair.right,
    Lane.full_horizontal.of_slice hv (rg.sub rf) (mul_nonneg discount_nonneg ha)
      fun t ht => (h t ht).pair.diff,
    discount_nonneg⟩

end Slice

/-! ## Local operations -/
open Slice
section

variable {c : Cut} {k : ℕ} {A B : ℝ}

namespace Slice.Costs

lemma rise_length : ‖riseDir‖ = bandwidth⁻¹ := by
  simp [riseDir, norm_smul, norm_cpowN, asymptoticUnitVec, Pi.norm_single, bandwidth, Real.exp_neg]

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
variable {f : FieldOn E} {s : AsymptoticVector3 → E}

variable [HarmonicTransfer.FarApart]

lemma sunny_slow (hv : v.OK) (h : Tab (sunny.box v.b) f A) :
    Slow v k f A := by
  have d : riseDir ∈ ball (cost 545) := rise_length.trans_le (by tfast)
  have t : Extra sunny v.b univ riseDir f A :=
    .of_thin hv.board.isOpen h fun _ _ _ _ => Or.inl ⟨rfl, d⟩
  exact t.restrict
    (Drum.Gives.design_body (by tfast)).box hv.board.isOpen Subset.rfl

/-- External rates of matching teams. -/
lemma probe (hv : v.OK) (h : Tab (Box.jet v.b.Ω (ball (cost 548))) s A) :
    SlowX v k s A := by
  have d : riseDir ∈ ball (cost 548) := rise_length.trans_le (by tfast)
  have t := PlusTab.of_thin (w := riseDir) (J := univ) hv.board.openΩ.isOpen h fun _ _ _ _ => d
  exact t.restrict
    (Drum.Gives.design_body (t := graphPace) (by tfast)).spatial hv.board.openΩ.isOpen Subset.rfl

lemma incident (hv : v.OK)
    (h : Tab ((Drum.space span (ball (cost 548)) ∅ 0).box v.b) f A) :
    Slow v k f A :=
  .of_slice hv.board h.reg h.nonneg (fun _ _ => rfl)
    fun _ ht hu => probe hv (h.slice hu ht)

/-- Channel data; pay for up to six thick derivatives. -/
lemma design_slowX (hv : v.OK) (h : Tab (Channel.spec.spatial v.b.Ω) s A) :
    SlowX v 6 s (cost 674 ^ 6 * A) := by
  have d : riseDir ∈ ball (cost 674) := rise_length.trans_le (by tfast)
  have t := h.thin_dirDerivWithin (v := riseDir) hv.board.openΩ.isOpen fun _ _ _ => d
  exact ⟨hv.board.openΩ.isOpen, Costs.design h 6, (Costs.design t 6).window _⟩

lemma design_slow (hv : v.OK) (h : Tab (Channel.spec.box v.b) f A) :
    Slow v 6 f (cost 674 ^ 6 * A) :=
  .of_slice hv.board h.reg
    (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) h.nonneg)
    (fun _ _ => rfl) fun _ ht hu => design_slowX hv (h.slice hu (span_wide ht))

lemma shadow (hv : v.OK) (h : Tab (sunny.box v.b) f A)
    {f'} (p : PairTab (comparison.box v.b) f f' fine A) :
    Compare v k f f' A :=
  .of_diff (sunny_slow hv h)
    ((p.diff.restrict Drum.Gives.comparison_body.box).mono (fee1 h.nonneg (by tfast)))

end Slice.Costs

variable [HarmonicTransfer.FarApart]

namespace Matchup

variable (h : Matchup v g c)
include h

lemma lamps : Compare v k g.L c.v.g.L (cost 545) :=
  Costs.shadow h.day.venue h.day.rate.L h.pair_lamp

lemma density : Compare v k g.density c.v.g.density (cost 545) :=
  Costs.shadow h.day.venue h.day.rate.density
    (pair_of_gap h.day.rate.density h.clear.rate.density h.companion.density (one_le_cost _))

lemma inverse : Compare v k g.density⁻¹ c.v.g.density⁻¹ (cost 545) :=
  Costs.shadow h.day.venue h.day.rate.inverse
    (pair_of_gap h.day.rate.inverse h.clear.rate.inverse h.companion.inverse (one_le_cost _))

lemma scene (i) :
    Compare v k (basicScene (g.L, (smoothView g).dir i))
      (basicScene (c.v.g.L, c.v.dir i)) (cost 545) :=
  Costs.shadow h.day.venue (h.day.basic i) (h.pair_basic i)

end Matchup

section
variable {C : Type} {C₀ : ℕ → Type} [Model C C₀]
  [NormedAddCommGroup C] [NormedSpace 𝓡 C] [ModelVectorSpace C C₀]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀]
  [NormedAddCommGroup F] [NormedSpace 𝓡 F] [ModelVectorSpace F F₀]
omit [HarmonicTransfer.FarApart]

lemma Performs.compare {Z : Type} {scene : Z → FieldOn C} {T : Z → 𝓡 → FieldOn E → FieldOn F}
    {n : ℕ} {a z z' f f'}
    (h : Performs scene T n) (hv : v.OK) (ha : a ∈ span) (hb : 1 ≤ B)
    (hz : Compare v k (scene z) (scene z') B)
    (hf : Compare v k f f' A) :
    Compare v k (T z a f) (T z' a f') (B ^ n * A) :=
  ⟨h.extra hv.board (full.ok hv) ha hb (K := univ) hz.slow hf.slow,
    h.pair hv.board (full.ok hv) ha hb hz.pair hf.pair⟩

end

namespace Matchup

variable (h : Matchup v g c)
include h

lemma passive {f f'} (hf : Compare v k f f' A) :
    Compare v k (g.L.passive start f) (c.v.g.L.passive start f') (cost 546 * A) :=
  (Performs.passive.compare h.day.venue start_span (one_le_cost _) h.lamps hf).mono
    (fee1 hf.slow.nonneg (by tfast))

lemma bay {f f'} (hf : Compare v k f f' A) :
    Compare v k (g.L.bay start f) (c.v.g.L.bay start f') (cost 546 * A) :=
  (Performs.bay.compare h.day.venue start_span (one_le_cost _) h.lamps hf).mono
    (fee1 hf.slow.nonneg (by tfast))

lemma cmd {a} (ha : a ∈ span) (i) {f}
    (hf : Tab (Channel.spec.box v.b) f (cost 674)) :
    Compare v 6
      (g.L.cmd a ((smoothView g).dir i) f)
      (c.v.g.L.cmd a (c.v.dir i) f) (cost 675) :=
  (Performs.cmd.compare (z := (g.L, (smoothView g).dir i))
    (z' := (c.v.g.L, c.v.dir i)) h.day.venue ha (one_le_cost _) (h.scene i)
    (.same (Costs.design_slow h.day.venue hf))).mono (by tfast)

lemma div {W W'} (hW : Compare v (k + 1) W W' A) :
    Compare v k (g.divT W) (c.v.g.divT W') (cost 550 * A) := by
  have e : cost 549 * cost 545 ^ 4 * A ≤ cost 550 * A := fee1 hW.slow.nonneg (by tfast)
  exact
    ⟨(hW.slow.divT full.bid h.lamps.slow h.density.slow h.inverse.slow).mono e,
     (hW.pair.divT h.day.venue.board.isOpen full.bid
       h.lamps.pair h.density.pair h.inverse.pair).mono e⟩

lemma listen {W W' z z'} (hW : Compare v k W W' A) (hz : Compare v (k + 1) z z' B) :
    CompareX v k (g.listen start finish W z) (c.v.g.listen start finish W' z')
      (cost 550 * A * B) := by
  have hv := h.day.venue
  have j : Compare v k
      (integrate start (g.watch W z)) (integrate start (c.v.g.watch W' z'))
      (cost 549 * cost 545 ^ 2 * A * B) :=
    ⟨PlusTab.integrate (K := univ)
        (hz.slow.watch full.bid hW.slow (h.lamps (k := k)).slow)
        hv.board (full.ok hv) start_span,
     PairTab.integrate
        (hz.pair.watch hv.board.isOpen full.bid hW.pair (h.lamps (k := k)).pair)
        hv.board (full.ok hv) start_span⟩
  exact (j.at_time hv finish_span).mono
    (fee1 hz.slow.nonneg (fee1 hW.slow.nonneg (by tfast)))

end Matchup

end

/-! ## The two passive responses -/
variable {r : Cut}
variable {x y : FieldOn AsymptoticVector3} {W Z : FieldOn AsymptoticMatrix3} {A : ℝ}

/-- Static multiplier. -/
def Slice.paint {E : Type} [SMul 𝓡 E] (f : AsymptoticVector3 → 𝓡) (x : FieldOn E) (p : Event) :=
  f p.2 • x p

lemma Layer.paint_level [HarmonicTransfer.FarApart]
    {f : AsymptoticVector3 → 𝓡} (h : Layer v f) (b : Level v 4 x A) :
    Level v 4 (paint f x) (cost 545 * A) :=
  (h.level.static_lane full).smul b

namespace ClearDay
variable (h : ClearDay v r)
include h

lemma duct_kick : Duct v.b r.v.g.kick := h.natural_passive.duct.comp h.duct

lemma response_split (x : FieldOn AsymptoticVector3) (W) (hx : RegularOn x v.b.dom)
    (rw' : RegularOn W v.b.dom) :
    EqOn (r.v.g.L.passive start (r.v.g.force x W)) (r.v.g.swirl x - r.v.g.kick W) v.b.dom :=
  h.vie.force_split h.board (h.venue.span start_span) hx rw'

lemma kick [HarmonicTransfer.FarApart] (b : Level v 5 W A) :
    Level v 4 (r.v.g.kick W) (cost 551 * A) :=
  (h.passive (h.div b)).mono (fee2 b.nonneg (by tfast))

end ClearDay

/-! ### The masked kick and terminal taper -/

lemma Layer.div {f} (m : Layer v f) (h : ClearDay v r)
    (b : RegularOn W v.b.dom) :
    EqOn (r.v.g.divT (paint f W)) (paint f (r.v.g.divT W)) v.b.dom := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  refine (h.vie.shot ht).divT_mask h.board.openΩ m.bill.reg (reg_slice b ht)
    hx ?_
  intro a ha
  have z := m.wisp.dirDerivWithin_horizontal h.board.openΩ hx ha
  have j := m.bill.reg.regAt (h.board.openΩ.isOpen.mem_nhds hx)
  rwa [show f - 1 = (fun y => f y - 1) from rfl,
    j.cdr.dirDerivWithin_sub (RegularAt.const 1).cdr, dirDerivWithin_const, sub_zero] at z

namespace Taper

def tail : Lane where
  time := Icc edge finish
  pace _ := ∅
  interval := ordConnected_Icc
  sub := Icc_subset_Icc starts.le le_rfl
  speed _ := empty_subset _

lemma short : Short tail edge ((cost 680.9)⁻¹) where
  horizontal _ := rfl
  here := ⟨le_rfl, edge_left.le⟩
  size t ht := by
    have e : t - edge ≤ 2 * step := by
      rw [sub_le_iff_le_add', edge, sub_add_cancel]
      exact ht.2
    refine (norm_mono (sub_nonneg.mpr ht.1) e).trans ?_
    rw [norm_mul, norm_ofNat_col, one_mul, norm_cpowN, Real.exp_neg]

lemma late [HarmonicTransfer.FarApart] (h : ClearDay v r) (b : Level v 4 x A)
    (z : ∀ t ∈ v.b.U, t ≤ edge → EqOn (slice x t) 0 v.b.Ω) :
    Level v 4 (r.v.g.L.passive start x) ((cost 680.8)⁻¹ * A) := by
  have n := h.natural_passive
  have q t (ht : t ∈ v.b.U) (e : t ≤ edge) :
      EqOn (slice (r.v.g.L.passive start x) t) 0 v.b.Ω :=
    fun _ hx => n.zero_at ht hx
      fun _ hs => z _ (n.sub_interval ht hs) (hs.2.trans (max_le starts.le e)) hx
  have nn := mul_nonneg (inv_nonneg.mpr (le_trans zero_le_one (one_le_cost 680.8))) b.nonneg
  refine Lane.full_horizontal.of_slice h.venue (n.reg b.reg) nn ?_
  intro t ht
  rcases le_total t edge with e|e
  · exact (Tab.zero.congr h.board.openΩ.isOpen (q t (h.venue.span ht) e)).mono nn
  · exact ((h.passive_reset short (short.horizontal.level b)
      (q edge (h.venue.span span) le_rfl)).at_time h.venue ⟨e, ht.2⟩).mono
        (fee1 b.nonneg (by tfast))

end Taper

variable [HarmonicTransfer.FarApart]

lemma ClearDay.kick_taper {f} (h : ClearDay v r) (m : Layer v f)
    (b : Level v 5 W A) (b' : Level v 5 Z A)
    (same : ∀ t ∈ v.b.U, t ≤ Taper.edge →
      EqOn (slice Z t) (f • slice W t) v.b.Ω) :
    Level v 4 (r.v.g.kick Z - paint f (r.v.g.kick W)) ((cost 680.7)⁻¹ * A) := by
  have w := h.div b
  have z := h.div b'
  have p := m.paint_level w
  have d : Level v 4 (r.v.g.divT Z - paint f (r.v.g.divT W)) (cost 551 * A) :=
    (z.sub p).mono (max_le (fee1 b.nonneg (by tfast)) (fee2 b.nonneg (by tfast)))
  have n := h.natural_passive
  refine ((Taper.late h d ?_).mono (fee2 b.nonneg (by tfast))).congr h.board.isOpen
    (by
      apply EqOn.symm
      refine (n.sub z.reg p.reg).trans ?_
      intro x hx
      rw [Pi.sub_apply, Pi.sub_apply]
      exact congrArg₂ (· - ·) rfl (n.scale w.reg f hx))
  intro t ht e x hx
  rw [slice, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
  have u := ((h.vie.shot ht).hose_divT h.board.openΩ).congr (same t ht e) hx
  exact u.trans (m.div h b.reg (x := (t, x)) ⟨ht, hx⟩)

/-! ### Swirl: masking comes from the skew part of the base deformation -/

namespace Matchup

variable {c : Cut} (h : Matchup v g c)
include h

lemma swirl_slow (b : Slow v 4 x A) : Slow v 4 (g.swirl x) (cost 551 * A) := by
  have r := Costs.sunny_slow (k := 4) h.day.venue h.day.rate.A
  have w : Slow v 4 g.B (cost 545) :=
    (r.transpose.sub r).mono (max_le le_rfl le_rfl)
  have hv := h.day.venue
  exact (Performs.passive.extra hv.board (full.ok hv) start_span (one_le_cost _)
    h.lamps.slow (w.mulVec b)).mono (fee2 b.nonneg (by tfast))

private lemma pair_skew :
    PairTab (full.box v 4) (paint c.χ g.B) c.v.g.B discount (cost 546) where
  left := ((h.clear.layer.level.static_lane full).smul
    (h.day.uncut.vortex.lane full)).mono (by tfast)
  right := (h.clear.vortex.lane full).mono (by tfast)
  diff := (h.pin.restrict Drum.Gives.comparison_body.box).mono (by tfast)
  nonneg := discount_nonneg

lemma swirl_diff (b : Compare v 4 x y A) :
    Level v 4 (c.v.g.swirl y - paint c.χ (g.swirl x)) (discount * (cost 551 * A)) := by
  have hv := h.day.venue
  have e : PairTab (full.box v 4) (paint c.χ (g.eddy x)) (c.v.g.eddy y)
      discount (cost 546 * A) :=
    (h.pair_skew.mulVec b.pair).congr hv.board.isOpen
      (fun _ _ => (Matrix.smul_mulVec ..).symm) (fun _ _ => rfl)
  have p := Performs.passive.pair hv.board (full.ok hv) start_span
    (one_le_cost _) h.lamps.pair e
  have q := h.day.uncut.natural_passive.scale (h.day.uncut.eddy b.pair.left).reg c.χ
  exact ((p.mono (fee2 b.slow.nonneg (by tfast))).congr hv.board.isOpen q.symm
    (fun _ _ => rfl)).diff

lemma kick (b : Compare v 5 W Z A) :
    Compare v 4 (g.kick W) (c.v.g.kick Z) (cost 551 * A) :=
  (h.passive (h.div b)).mono (fee2 b.slow.nonneg (by tfast))

end Matchup

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
