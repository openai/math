module

public import OAI.Analysis.AsymptoticField.ElemJet
public import OAI.Analysis.AsymptoticField.Step
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
public import OAI.Analysis.AsymptoticField.FourierTransform.Estimate
public import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.ElemClog
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.CIWidth

/-!
# Two-sided Duhamel operators

Common setup for the Green function argument. At each signed lag we
apply a spatial Fourier multiplier to the source at that lag.

We construct a continuous linear operator between tile fields
(`Duhamel.op`, specified by `op_apply`), prove slice jet estimates
and the differentiation formula `pd_time`. Also shared:
axial momentum powers `mom` and some building blocks for symbols
(last section).
-/

open OAI.Analysis AsymptoticField.FourierTransform
open AsymptoticField.StandardScale
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Wall.Heat

open AsymptoticField Set
open scoped FastPack

variable [Scale]

inductive Side
  | past | future

/-- Domain and cap data for a two-sided Duhamel operator. Integration on
each side is from zero to `stop` in signed lag (positive means past). -/
structure Window where
  /-- Time tile for the source. -/
  src : Tile 𝓡
  /-- Time tile for output. -/
  dst : Tile 𝓡
  /-- Spatial frequency cap. -/
  freq : ℝ
  /-- Time scale. -/
  width : ℝ
  lags : Set 𝓡
  stop : Side → 𝓡
  freq_pos : 0 < freq
  width_pos : 0 < width
  cap_le : dst.cap ⊆ src.cap
  cap_width : dst.cap ⊆ {v | ‖v‖ ≤ width}
  open_lags : IsOpen lags
  sub (b) : uIcc 0 (stop b) ⊆ lags
  short (b) : ‖stop b‖ ≤ width
  lands {t d} (ht : t ∈ dst.dom) (hd : d ∈ lags) : t - d ∈ src.dom

abbrev Space := 𝓡 × 𝓡
abbrev testBall (r : ℝ) := {v : 𝓡 | ‖v‖ ≤ r}

def dtDir : Space := (1, 0)
def dzDir : Space := (0, 1)

namespace Window
variable (W : Window)

abbrev axial := Tile.full _ (inv_pos.mpr W.freq_pos)
abbrev input := W.src.prod W.axial
abbrev output := W.dst.prod W.axial
abbrev In := TrigonometricField W.input
abbrev Out := TrigonometricField W.output
abbrev interval (b) := uIcc 0 (W.stop b)

lemma zero_lag : 0 ∈ W.lags := W.sub .past left_mem_uIcc

lemma dst_sub : W.dst.dom ⊆ W.src.dom :=
  fun t ht => sub_zero t ▸ W.lands ht W.zero_lag

/-- Sum of the two lag integrals. -/
def both (f : Side → 𝓡 → 𝓒) : 𝓒 :=
  intervalIntegral 0 (W.stop .past) (f .past) + intervalIntegral 0 (W.stop .future) (f .future)

/-- Integrability on the two sides. -/
def OK (f : Side → 𝓡 → 𝓒) : Prop :=
  ∀ b, NearlyInternalOn (f b) (W.interval b)

end Window

/-- Symbols regular in `(t,d,k)`: output time, lag and frequency.
The basic symbol estimate is joint in `t` and `k` with lag held fixed.
We only need it on the corresponding side. -/
structure Duhamel (W : Window) where
  sym : Side → 𝓡 → 𝓡 → 𝓡 → 𝓒
  family (b) : TestOn (fun x => sym b x.1 x.2) (W.dst.dom ×ˢ W.lags)
  jet (b) {t d} (ht : t ∈ W.dst.dom) (hd : d ∈ W.interval b) (k) :
    JetBound (testBall W.width ×ˢ testBall ‖k‖) (fun x => sym b x.1 d x.2) (t, k) 1

def row (f : Space → 𝓒) (t : 𝓡) : 𝓡 → 𝓒 :=
  fun z => f (t, z)

namespace Duhamel

variable {W : Window} (D : Duhamel W)

/-- Integrand. -/
def lag (f : W.In) (x : Space) (b : Side) (d : 𝓡) : 𝓒 :=
  cmul (D.sym b x.1 d) (row f (x.1 - d)) x.2

def act (f : W.In) (x : Space) : 𝓒 := W.both (D.lag f x)

/-- Symbol differentiated with source time held fixed. -/
def dsym (b : Side) (t d k : 𝓡) : 𝓒 :=
  deriv (fun u => D.sym b u (u - (t - d)) k) t

/-- Normalization for a fundamental solution. -/
def Jump : Prop :=
  ∀ ⦃t⦄, t ∈ W.dst.dom → ∀ k, ‖k‖ ≤ W.freq →
    D.sym .past t 0 k + D.sym .future t 0 k = 1

end Duhamel

/-!
## Basic properties

Linearity; norm bound; preservation of cap; estimates on time and space
jets. We apply the multiplier estimates pointwise in lag and integrate.
-/

section

variable {W : Window}

namespace Window

variable {f g : Side → 𝓡 → 𝓒}

lemma both_congr (h : ∀ b, EqOn (f b) (g b) (W.interval b)) :
    W.both f = W.both g :=
  congrArg₂ (· + ·) (intervalIntegral_congr (h _)) (intervalIntegral_congr (h _))

lemma both_zero (h : ∀ b, ∀ d ∈ W.interval b, f b d = 0) : W.both f = 0 := by
  rw [both_congr (g := fun _ _ => 0) (fun b _ hd => h b _ hd),
    both, intervalIntegral_const, intervalIntegral_const,
    smul_zero, smul_zero, add_zero]

lemma both_add (hf : W.OK f) (hg : W.OK g) :
    W.both (fun b d => f b d + g b d) = W.both f + W.both g := by
  unfold both
  rw [intervalIntegral_add (hf _) (hg _), intervalIntegral_add (hf _) (hg _)]
  exact add_add_add_comm ..

lemma both_clm (hf : W.OK f) (L : 𝓒 →L[𝓡] 𝓒) :
    W.both (fun b d => L (f b d)) = L (W.both f) := by
  unfold both
  rw [intervalIntegral_clm (hf _), intervalIntegral_clm (hf _), map_add]

lemma both_bound (hf : W.OK f) {A : ℝ} (h : ∀ b, ∀ d ∈ W.interval b, ‖d‖ * ‖f b d‖ ≤ A) :
    ‖W.both f‖ ≤ A := by
  have step (b) : ‖intervalIntegral 0 (W.stop b) (f b)‖ ≤ A := by
    apply norm_intervalIntegral_le_of_center (hf b) 0
    simpa only [sub_zero] using h b
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (step _) (step _))

lemma both_smul (hf : W.OK f) (c : 𝓒) :
    W.both (fun b d => c • f b d) = c • W.both f :=
  both_clm hf (ContinuousLinearMap.mul 𝓡 𝓒 c)

lemma both_star (hf : W.OK f) :
    W.both (fun b d => star (f b d)) = star (W.both f) :=
  both_clm hf (starL 𝓡).toContinuousLinearMap

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
  {S : Set X} {F : X → Side → 𝓡 → 𝓒}

lemma reg_both (hs : IsOpen S)
    (hf : ∀ b, RegularOn (fun p => F p.1 b p.2) (S ×ˢ W.interval b)) :
    RegularOn (fun x => W.both (F x)) S :=
  ((hf _).intervalIntegral_const_open hs).add ((hf _).intervalIntegral_const_open hs)

lemma dirDerivWithin_both (hs : IsOpen S)
    (hf : ∀ b, RegularOn (fun p => F p.1 b p.2) (S ×ˢ W.interval b))
    {x : X} (hx : x ∈ S) (v : X) :
    dirDerivWithin univ v (fun y => W.both (F y)) x =
      W.both (fun b d => dirDerivWithin univ v (fun y => F y b d) x) := by
  have hr (b) :=
    (((hf b).intervalIntegral_const_open (f := fun y => F y b) hs).regAt (hs.mem_nhds hx)).cdr
  exact ((hr _).dirDerivWithin_add (hr _) v).trans (congrArg₂ (· + ·)
    ((hf _).cds_intervalIntegral_const_open hs hx [v])
      ((hf _).cds_intervalIntegral_const_open hs hx [v]))

lemma jet_both (hs : IsOpen S)
    (hf : ∀ b, RegularOn (fun p => F p.1 b p.2) (S ×ˢ W.interval b))
    {x : X} (hx : x ∈ S) {P : Set X} {A : ℝ}
    (h : ∀ b, ∀ d ∈ W.interval b, JetBound P (fun y => F y b d) x A) :
    JetBound P (fun y => W.both (F y)) x (W.width * A) := by
  have hj (b) : JetBound P (fun y => intervalIntegral 0 (W.stop b) (F y b)) x (W.width * A) := by
    refine (JetBound.ci (hf b) hs hx (h b)).mono ?_
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (W.short b) (h b _ left_mem_uIcc).nonneg
  exact ((hj _).add (hj _)).mono (max_le le_rfl le_rfl)

end Window

variable {x : Space} {t z d : 𝓡} {b : Side}

section Row
variable {a : Tile 𝓡} {r : ℝ} {hr : 0 < r} (f : TrigonometricField (a.prod (Tile.full r hr)))

lemma regular_row (ht : t ∈ a.dom) : Regular (row f t) :=
  f.reg.holdLeft ht

lemma jet_row (ht : t ∈ a.dom) (z : 𝓡) : JetBound (testBall r) (row f t) z ‖f‖ :=
  (f.jet (x := (t, z)) ⟨ht, trivial⟩).right fun _ h => ⟨mem_of_mem_nhds a.cap_mem, h⟩

lemma band_row {q : ℝ} (hq : 0 < q) (hq' : r = q⁻¹) (ht : t ∈ a.dom) :
    Band (row f t) q := by
  refine ⟨‖f‖, fun z => (jet_row f ht z).mono_set (fun v hv => ?_)⟩
  change ‖v‖ ≤ r
  rw [hq', ← one_div, le_div_iff₀ hq]
  exact hv

end Row

namespace Duhamel

variable (D : Duhamel W)

lemma test (ht : t ∈ W.dst.dom) (hd : d ∈ W.lags) : Test (D.sym b t d) :=
  (D.family b).test (x := (t, d)) ⟨ht, hd⟩

lemma reg_lag (f : W.In) (b) : RegularOn (fun p => D.lag f p.1 b p.2) (W.output.dom ×ˢ W.lags) := by
  let S := W.output.dom ×ˢ W.lags
  let g : Space × 𝓡 → 𝓡 → 𝓒 := fun p z => f (p.1.1 - p.2, p.1.2 + z)
  have hm : TestOn (fun p => D.sym b p.1.1 p.2) S :=
    (D.family b).comp (T := S) (φ := fun p => (p.1.1, p.2)) (by fun_prop)
      (fun _ h => ⟨h.1.1, h.2⟩)
  have hg : RegularOn (Function.uncurry g) (S ×ˢ univ) :=
    f.reg.comp (S := S ×ˢ (univ : Set 𝓡)) (f := fun p => (p.1.1.1 - p.1.2, p.1.1.2 + p.2))
      (by fun_prop) (fun _ h => ⟨W.lands h.1.1.1 h.1.2, trivial⟩)
  apply (hm.regularOn_cmul hg (W.output.isOpen.prod W.open_lags) 0).congr
  intro p _
  unfold lag
  simpa only [add_zero] using!
    (cmul_translate _ (row f (p.1.1 - p.2)) p.1.2 0).symm

lemma reg_interval (f : W.In) (b) :
    RegularOn (fun p => D.lag f p.1 b p.2) (W.output.dom ×ˢ W.interval b) :=
  (D.reg_lag f b).mono (prod_mono Subset.rfl (W.sub b))

lemma reg_lag_row (f : W.In) (ht : t ∈ W.dst.dom) (b) :
    RegularOn (fun p => D.lag f (t, p.1) b p.2) (univ ×ˢ W.interval b) := by
  apply (D.reg_interval f b).comp (f := fun p : Space => ((t, p.1), p.2)) (by fun_prop)
  exact fun _ hp => ⟨⟨ht, trivial⟩, hp.2⟩

lemma ok_lag (f : W.In) (hx : x ∈ W.output.dom) : W.OK (D.lag f x) :=
  fun b => ((D.reg_interval f b).holdLeft hx).ni

lemma reg_act (f : W.In) : RegularOn (D.act f) W.output.dom :=
  Window.reg_both W.output.isOpen (D.reg_interval f)

lemma act_add (f g : W.In) (hx : x ∈ W.output.dom) :
    D.act (f + g) x = D.act f x + D.act g x := by
  unfold act
  rw [← Window.both_add (D.ok_lag f hx) (D.ok_lag g hx)]
  apply Window.both_congr
  intro b d hd
  have hv := W.lands hx.1 (W.sub b hd)
  exact congrFun (cmul_add (D.test (b := b) hx.1 (W.sub b hd))
    (regular_row f hv) (regular_row g hv)) x.2

lemma act_smul (c : 𝓒) (f : W.In) (hx : x ∈ W.output.dom) :
    D.act (c • f) x = c • D.act f x := by
  unfold act
  rw [← Window.both_smul (D.ok_lag f hx)]
  apply Window.both_congr
  intro b d hd
  have hv := W.lands hx.1 (W.sub b hd)
  exact congrFun (cmul_smul (D.test (b := b) hx.1 (W.sub b hd)) (regular_row f hv) c) x.2

lemma jet_lag (f : W.In) (hx : x ∈ W.output.dom) (hd : d ∈ W.interval b) :
    JetBound W.output.cap (fun x => D.lag f x b d) x ‖f‖ := by
  let P := W.output.cap
  let S := W.output.dom
  let g : Space → 𝓡 → 𝓒 := fun x z => f (x.1 - d, x.2 + z)
  have h0 : 0 ∈ P := mem_of_mem_nhds W.output.cap_mem
  have hd' := W.sub b hd
  have hg : RegularOn (Function.uncurry g) (S ×ˢ univ) := by
    apply f.reg.comp (f := fun p : Space × 𝓡 => (p.1.1 - d, p.1.2 + p.2)) (by fun_prop)
    exact fun _ h => ⟨W.lands h.1.1 hd', trivial⟩
  have hm : TestOn (fun y => D.sym b y.1 d) S :=
    (D.family b).comp (T := S) (φ := fun y => (y.1, d)) (by fun_prop) (fun _ h => ⟨h.1, hd'⟩)
  refine ((hm.cjet_cmul hg W.output.isOpen hx h0 (M := 1) (A := ‖f‖)
    ?_ ?_ 0).mono (one_mul _).le).congr ?_
  · intro k
    let L := ((ContinuousLinearMap.fst 𝓡 𝓡 𝓡).comp
      (ContinuousLinearMap.fst 𝓡 Space 𝓡)).prod (ContinuousLinearMap.snd 𝓡 Space 𝓡)
    have hP : 0 ∈ P ×ˢ testBall ‖k‖ := ⟨h0, norm_zero.trans_le (norm_nonneg _)⟩
    refine (D.jet b hx.1 hd k).comp (f := L) (x := (x, k)) ?_
    exact (PositiveOrderJetBound.id hP Subset.rfl).clm L (fun _ h => ⟨W.cap_width h.1.1, h.2⟩)
  · intro z
    have hj : PositiveOrderJetBound P (fun y => (y.1 - d, y.2 + z)) x W.input.cap := by
      simp only [sub_eq_add_neg]
      exact ((PositiveOrderJetBound.id h0 Subset.rfl).add_const (-d, z)).mono
        (prod_mono W.cap_le Subset.rfl)
    exact (f.jet ⟨W.lands hx.1 hd', trivial⟩).comp hj
  · exact Filter.Eventually.of_forall fun y => by
      simpa only [add_zero] using! (cmul_translate _ (row f (y.1 - d)) y.2 0).symm

lemma jet_act (f : W.In) (hx : x ∈ W.output.dom) :
    JetBound W.output.cap (D.act f) x (W.width * ‖f‖) :=
  Window.jet_both W.output.isOpen (D.reg_interval f) hx (fun _ _ => D.jet_lag f hx)

/-- Duhamel operator between tiles. -/
@[no_expose]
def op : W.In →L[𝓒] W.Out := by
  let A (f : W.In) : W.Out :=
    TrigonometricField.of _ ⟨D.reg_act f, _, fun _ => D.jet_act f⟩
  have h (f : W.In) (x : Space) (hx : x ∈ W.output.dom) : A f x = D.act f x :=
    TrigonometricField.of_apply _ _ hx
  let L : W.In →ₗ[𝓒] W.Out :=
    { toFun := A
      map_add' := fun f g => TrigonometricField.ext fun x hx => by
        rw [h _ _ hx, TrigonometricField.add_apply, h _ _ hx, h _ _ hx, D.act_add f g hx]
      map_smul' := fun c f => TrigonometricField.ext fun x hx => by
        rw [h _ _ hx, TrigonometricField.smul_apply, h _ _ hx, D.act_smul c f hx]
        rfl }
  have bound (f) : ‖L f‖ ≤ W.width * ‖f‖ := TrigonometricField.norm_le (fun x hx =>
    (h f x hx).symm ▸ (D.jet_act f hx).norm)
  exact L.mkContinuous W.width bound

lemma op_apply (f : W.In) (hx : x ∈ W.output.dom) : D.op f x = D.act f x :=
  TrigonometricField.of_apply _ ⟨D.reg_act f, _, fun _ => D.jet_act f⟩ hx

lemma op_star (D' : Duhamel W)
    (h : ∀ b, ∀ t ∈ W.dst.dom, ∀ d ∈ W.interval b, ∀ k,
      star (D.sym b t d (-k)) = D'.sym b t d k)
    (f : W.In) : D.op (star f) = star (D'.op f) := by
  apply TrigonometricField.ext
  intro x hx
  rw [TrigonometricField.star_apply, D.op_apply _ hx, D'.op_apply _ hx, act, act,
    ← Window.both_star (D'.ok_lag f hx)]
  apply Window.both_congr
  intro b d hd
  have hh := cmul_star (D.test (b := b) hx.1 (W.sub b hd)) (regular_row f (W.lands hx.1 (W.sub b hd)))
  rw [funext (h b _ hx.1 _ hd)] at hh
  exact congrFun hh x.2

/-! ## Time jets -/

lemma family_lag (hd : d ∈ W.lags) :
    TestOn (fun t => D.sym b t d) W.dst.dom :=
  (D.family b).comp (T := W.dst.dom) (φ := fun t => (t, d)) (by fun_prop)
    (fun _ ht => ⟨ht, hd⟩)

-- For time differentiation, freeze space, allowing t and d to vary.
private def G (f : W.In) (z : 𝓡) (b : Side) (p : Space) : 𝓒 :=
  D.lag f (p.1, z) b p.2

private lemma reg_G (f : W.In) (z b) : RegularOn (D.G f z b) (W.dst.dom ×ˢ W.lags) := by
  apply (D.reg_lag f b).comp (f := fun p : Space => ((p.1, z), p.2)) (by fun_prop)
  exact fun _ hp => ⟨⟨hp.1, trivial⟩, hp.2⟩

/-- Propagate time jets at the desired radius up to the window scale. -/
lemma jet_time {f : W.In} (ht : t ∈ W.dst.dom) {A r : ℝ}
    (hr : 0 ≤ r) (hw : r ≤ W.width)
    (hf : ∀ b, ∀ d ∈ W.interval b, ∀ z, JetBound (testBall r) (fun v => f (v, z)) (t - d) A)
    (z : 𝓡) :
    JetBound (testBall r) (fun u => D.op f (u, z)) t (W.width * A) := by
  have h0 : 0 ∈ testBall r := norm_zero.trans_le hr
  apply (Window.jet_both (F := fun u => D.lag f (u, z)) W.dst.isOpen
    (fun b => (D.reg_G f z b).mono (prod_mono Subset.rfl (W.sub b))) ht ?_).congr
  · filter_upwards [W.dst.isOpen.mem_nhds ht] with u hu
    exact D.op_apply f ⟨hu, trivial⟩
  intro b d hd
  have hd' := W.sub b hd
  let g := fun u => row f (u - d)
  have hg : RegularOn (Function.uncurry g) (W.dst.dom ×ˢ univ) := by
    apply f.reg.comp (f := fun p : Space => (p.1 - d, p.2)) (by fun_prop)
    exact fun _ hp => ⟨W.lands hp.1 hd', trivial⟩
  refine ((D.family_lag (b := b) hd').cjet_cmul hg W.dst.isOpen ht h0
    (M := 1) (A := A) ?_ ?_ z).mono (one_mul _).le
  · exact fun k => (D.jet b ht hd k).mono_set (fun _ h => ⟨le_trans h.1 hw, h.2⟩)
  · intro y
    refine (hf b d hd y).comp (x := t) (f := fun u => u - d) ?_
    simp only [sub_eq_add_neg]
    exact (PositiveOrderJetBound.id h0 Subset.rfl).add_const _

/-! ## Space jets -/

lemma jet_freq (ht : t ∈ W.dst.dom) (hd : d ∈ W.interval b) (k) :
    JetBound (testBall ‖k‖) (D.sym b t d) k 1 :=
  (D.jet b ht hd k).right fun _ h => ⟨norm_zero.trans_le W.width_pos.le, h⟩

/-- Pseudolocal spatial jet estimate, only using source times with active symbol. -/
lemma jet_space {f : W.In} (ht : t ∈ W.dst.dom) {A r : ℝ} (hr : 0 < r)
    (hn : ‖f‖ ≤ A)
    (hf : ∀ b, ∀ d ∈ W.interval b, D.sym b t d ≠ 0 →
      ∀ y, ‖y - z‖ < r → JetBound (testBall r) (row f (t - d)) y A) :
    JetBound (testBall r) (row (D.op f) t) z (W.width * A) := by
  apply (Window.jet_both (F := fun y => D.lag f (t, y))
    isOpen_univ (D.reg_lag_row f ht) (mem_univ z) ?_).congr
  · exact Filter.Eventually.of_forall fun _ => D.op_apply f ⟨ht, trivial⟩
  intro b d hd
  by_cases h : D.sym b t d = 0
  · unfold lag
    simp only [h, zero_cmul, Pi.zero_apply]
    exact (JetBound.const 0).mono (norm_zero.trans_le ((norm_nonneg _).trans hn))
  have hd' := W.sub b hd
  exact (cjet_cmul (D.test ht hd') (regular_row f (W.lands ht hd')) (D.jet_freq ht hd)
    (fun _ => (f.norm_apply_le _).trans hn) hr (hf b d hd h)).mono (one_mul _).le

end Duhamel

end

/-!
## Differentiating Duhamel operators

`Duhamel.pd_time`: time differentiation gives differentiated symbol
(with *source time* fixed) plus jump term. We use integration by parts
in lag to keep this differentiation off the input.

`Duhamel.pd_space`: spatial differentiation simply commutes.
-/

variable {t z : 𝓡}

lemma pd_time_row {T : Tile Space} (f : TrigonometricField T) (h : (t, z) ∈ T.dom) :
    TrigonometricField.pd dtDir f (t, z) = dirDerivWithin univ 1 (fun u => f (u, z)) t :=
  (f.pd_along (hasFDerivAt_prodMk_left ..) h 1).symm

lemma pd_space_row {a : Tile 𝓡} {r : ℝ} {hr : 0 < r}
    (f : TrigonometricField (a.prod (Tile.full r hr))) (ht : t ∈ a.dom) :
    row (TrigonometricField.pd dzDir f) t = dirDerivWithin univ 1 (row f t) :=
  funext fun z =>
    (f.pd_along (hasFDerivAt_prodMk_right t z) ⟨ht, trivial⟩ 1).symm

namespace Duhamel

variable {W : Window} (D : Duhamel W) (f : W.In)

lemma row_op (ht : t ∈ W.dst.dom) :
    row (D.op f) t = row (D.act f) t :=
  funext fun _ => D.op_apply f ⟨ht, trivial⟩

lemma pd_space : TrigonometricField.pd dzDir (D.op f) = D.op (TrigonometricField.pd dzDir f) := by
  apply TrigonometricField.ext
  rintro ⟨t, z⟩ ⟨ht, _⟩
  change row _ t z = row _ t z
  rw [pd_space_row _ ht, D.row_op _ ht, D.row_op _ ht]
  refine (Window.dirDerivWithin_both (F := fun y => D.lag f (t, y)) isOpen_univ
    (D.reg_lag_row f ht) (mem_univ z) 1).trans (Window.both_congr ?_)
  intro b d hd
  have hd' := W.sub b hd
  unfold lag
  rw [pd_space_row f (W.lands ht hd')]
  exact congrFun (dirDerivWithin_cmul (D.test ht hd') (regular_row f (W.lands ht hd')) 1) z

variable {d : 𝓡} {b : Side}

private lemma ok_dirDerivWithin (ht : t ∈ W.dst.dom) (z v) :
    W.OK (fun b d => dirDerivWithin univ v (D.G f z b) (t, d)) :=
  fun b => (((D.reg_G f z b).cds_univ (W.dst.isOpen.prod W.open_lags) [v]).comp
    ((RegularOn.const t).prod RegularOn.id) (fun _ hd => ⟨ht, W.sub b hd⟩)).ni

private lemma total (ht : t ∈ W.dst.dom) (hd : d ∈ W.lags) :
    dirDerivWithin univ (1, 1) (D.G f z b) (t, d) =
      cmul (D.dsym b t d) (row f (t - d)) z := by
  -- Differentiate along the ray keeping source time fixed.
  let φ (u : 𝓡) := (u, u - (t - d))
  let S := W.dst.dom ×ˢ W.lags
  have hopen := W.dst.isOpen.prod W.open_lags
  have e : φ t = (t, d) := by simp [φ]
  have hφ : HasDerivAt φ (1, 1) t := (hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).sub_const _)
  have hm : φ t ∈ S := e.symm ▸ And.intro ht hd
  rw [dirDerivWithin_univ]
  refine (?_ : _ = deriv (D.G f z b ∘ φ) t).trans ?_
  · have h := ((D.reg_G f z b).regAt (hopen.mem_nhds hm)).diff.hasFDerivAt
    simpa only [e] using (h.comp_hasDerivAt _ hφ).deriv.symm
  have h := (D.family b).comp (T := φ ⁻¹' S) (φ := φ) (by unfold φ; fun_prop) (fun _ h => h)
  simpa only [Function.comp_def, G, lag, φ, sub_sub_cancel, cds_singleton, dirDerivWithin_one,
    derivWithin_univ] using!
    cds_cmul_left h (regular_row f (W.lands ht hd))
      (hopen.preimage (by unfold φ; fun_prop)) [1] (x := t) hm z

-- Integrate the LHS of `total` in lag: the (1,0) component gives
-- time derivative of the output; (0,1) gives minus the source.
private lemma time_part (ht : t ∈ W.dst.dom) :
    W.both (fun b d => dirDerivWithin univ (1, 0) (D.G f z b) (t, d)) =
      TrigonometricField.pd dtDir (D.op f) (t, z) := by
  rw [pd_time_row (D.op f) ⟨ht, trivial⟩]
  symm
  have he : (fun u => D.op f (u, z)) =ᶠ[nhds t] (fun u => D.act f (u, z)) := by
    filter_upwards [W.dst.isOpen.mem_nhds ht] with u hu
    exact D.op_apply f ⟨hu, trivial⟩
  refine (cds_congr_nhds he [1]).trans ?_
  refine (Window.dirDerivWithin_both (F := fun u => D.lag f (u, z)) W.dst.isOpen
    (fun b => (D.reg_G f z b).mono (prod_mono Subset.rfl (W.sub b))) ht 1).trans
      (Window.both_congr ?_)
  intro b d hd
  exact ((D.reg_G f z b).regAt
    ((W.dst.isOpen.prod W.open_lags).mem_nhds ⟨ht, W.sub b hd⟩)).dirDerivWithin_left 1

private lemma ftc (ht : t ∈ W.dst.dom) :
    intervalIntegral 0 (W.stop b) (fun d => dirDerivWithin univ (0, 1) (D.G f z b) (t, d)) =
      D.lag f (t, z) b (W.stop b) - D.lag f (t, z) b 0 := by
  have hr : RegularOn (fun d => D.G f z b (t, d)) W.lags :=
    (D.reg_G f z b).holdLeft ht
  change _ = D.G f z b (t, W.stop b) - D.G f z b (t, 0)
  apply intervalIntegral_eq_sub (hr.ni.mono (W.sub b))
  intro d hd
  rw [← ((D.reg_G f z b).regAt
    ((W.dst.isOpen.prod W.open_lags).mem_nhds (x := (t, d)) ⟨ht, W.sub b hd⟩)).dirDerivWithin_right,
    dirDerivWithin_one, derivWithin_univ]
  exact (hr.regAt (W.open_lags.mem_nhds (W.sub b hd))).diff.hasDerivAt.hasDerivWithinAt

private lemma lag_part (h : D.Jump) (ht : t ∈ W.dst.dom)
    (hend : ∀ b, D.lag f (t, z) b (W.stop b) = 0) :
    W.both (fun b d => dirDerivWithin univ (0, 1) (D.G f z b) (t, d)) = -f (t, z) := by
  have hm (b) : Test (D.sym b t 0) := D.test ht W.zero_lag
  have hr := regular_row f (W.dst_sub ht)
  rw [Window.both, D.ftc f ht, D.ftc f ht, hend, hend]
  unfold lag
  rw [zero_sub, zero_sub, ← neg_add,
    sub_zero, ← Pi.add_apply, ← add_cmul (hm _) (hm _) hr,
    cmul_eq_self_of_band ((hm _).add (hm _)) hr
      (band_row f W.freq_pos rfl (W.dst_sub ht)) W.freq_pos (h ht)]
  rfl

lemma pd_time (h : D.Jump) (ht : t ∈ W.dst.dom) (hend : ∀ b, D.lag f (t, z) b (W.stop b) = 0) :
    TrigonometricField.pd dtDir (D.op f) (t, z) =
      f (t, z) + W.both (fun b d => cmul (D.dsym b t d) (row f (t - d)) z) := by
  rw [add_comm, ← sub_eq_iff_eq_add, sub_eq_add_neg, ← D.time_part f ht, ← D.lag_part f h ht hend,
    ← Window.both_add (D.ok_dirDerivWithin f ht _ _) (D.ok_dirDerivWithin f ht _ _)]
  apply Window.both_congr
  intro b d hd
  dsimp only
  rw [← dirDerivWithin_add_dir, show ((1, 0) : Space) + (0, 1) = (1, 1) by ext <;> simp]
  exact D.total f ht (W.sub b hd)

end Duhamel

/-! ## Spatial differential operators -/

section

variable {a : Tile Space} (f : TrigonometricField a)

/-- Spatial differential operator with symbol `k ^ n`. -/
def mom (n : ℕ) : TrigonometricField a →L[𝓒] TrigonometricField a :=
  ((-cI) ^ n) • TrigonometricField.pdn dzDir n

lemma mom_def (n) : mom n f = ((-cI) ^ n) • TrigonometricField.pdn dzDir n f := rfl

lemma mom_zero : mom 0 f = f := by simp [mom_def]

lemma mom_succ (n) : mom (n + 1) f = (-cI) • TrigonometricField.pd dzDir (mom n f) := by
  rw [mom_def, mom_def, pow_succ', TrigonometricField.pdn_succ', map_smul, smul_smul]

lemma mom_add (n m) : mom (n + m) f = mom n (mom m f) := by
  rw [mom_def, mom_def, mom_def, pow_add, TrigonometricField.pdn_add, map_smul, smul_smul]

lemma inter_mom {b : Tile Space} (L : TrigonometricField a →L[𝓒] TrigonometricField b)
    (h : ∀ g, TrigonometricField.pd dzDir (L g) = L (TrigonometricField.pd dzDir g)) (n) :
    mom n (L f) = L (mom n f) := by
  rw [mom_def, mom_def, TrigonometricField.pdn_map h, map_smul]

lemma pd_mom (v) (n) : TrigonometricField.pd v (mom n f) = mom n (TrigonometricField.pd v f) := by
  exact (inter_mom f _ (TrigonometricField.pd_comm _ v) n).symm

lemma mom_two : mom 2 f = -TrigonometricField.pd dzDir (TrigonometricField.pd dzDir f) := by
  rw [mom_succ, mom_succ, mom_zero, map_smul, smul_smul, neg_mul_neg, cI_mul_cI, neg_one_smul]

lemma mom_four :
    mom 4 f = TrigonometricField.pd dzDir (TrigonometricField.pd dzDir
      (TrigonometricField.pd dzDir (TrigonometricField.pd dzDir f))) := by
  rw [show 4 = 2 + 2 from rfl, mom_add, mom_two, mom_two, map_neg, map_neg, neg_neg]

end

def weight (n : ℕ) (m : 𝓡 → 𝓒) : 𝓡 → 𝓒 :=
  fun k => (k : 𝓒) ^ n * m k

variable {m : 𝓡 → 𝓒}

lemma weight_zero (m) : weight 0 m = m := by
  funext k
  rw [weight, pow_zero, one_mul]

lemma weight_test (hm : Test m) (n) : Test (weight n m) := by
  induction n with
  | zero => rwa [weight_zero]
  | succ n ih =>
    have e : weight (n + 1) m = fun k : 𝓡 => (k : 𝓒) * weight n m k := by
      funext k
      rw [weight, weight, pow_succ', mul_assoc]
    rw [e]
    exact ih.x_mul

lemma weight_jet {k : 𝓡} {A : ℝ} (hm : JetBound (testBall ‖k‖) m k A) (n) :
    JetBound (testBall ‖k‖) (weight n m) k (‖k‖ ^ n * A) :=
  (((JetBound.id le_rfl (fun _ h => h)).ofReal).pow n).mul hm

lemma cmul_neg_i_dirDerivWithin (hm : Test m) {f} (hf : Regular f) :
    cmul m ((-cI) • dirDerivWithin univ 1 f) = cmul (weight 1 m) f := by
  have hd : Regular (dirDerivWithin univ 1 f) := hf.cds_univ isOpen_univ [1]
  rw [cmul_smul hm hd, ← smul_cmul hm hd, cmul_dirDerivWithin (hm.smul _) hf]
  congr 1
  funext k
  rw [weight, map_one, mul_one, Pi.smul_apply, smul_eq_mul, pow_one,
    mul_assoc, mul_left_comm (k : 𝓒), ← mul_assoc, mul_neg, cI_mul_cI, neg_neg, one_mul]

lemma cmul_row_mom {a : Tile 𝓡} {r : ℝ} {hr : 0 < r}
    (f : TrigonometricField (a.prod (Tile.full r hr))) (ht : t ∈ a.dom) (hm : Test m) (n) :
    cmul m (row (mom n f) t) = cmul (weight n m) (row f t) := by
  induction n generalizing m with
  | zero => rw [mom_zero, weight_zero]
  | succ n ih =>
    have e : row (mom (n + 1) f) t = (-cI) • dirDerivWithin univ 1 (row (mom n f) t) := by
      rw [← pd_space_row _ ht, mom_succ]
      rfl
    rw [e, cmul_neg_i_dirDerivWithin hm (regular_row _ ht), ih (weight_test hm 1)]
    congr 1
    funext k
    unfold weight
    rw [pow_add, mul_assoc]

namespace Duhamel
variable {W : Window} (D : Duhamel W) (f : W.In)

lemma mom_lag (n) (b) (ht : t ∈ W.dst.dom) {d} (hd : d ∈ W.lags) :
    D.lag (mom n f) (t, z) b d =
      cmul (weight n (D.sym b t d)) (row f (t - d)) z :=
  congrFun (cmul_row_mom f (W.lands ht hd) (D.test ht hd) n) z

lemma mom_op (n) : mom n (D.op f) = D.op (mom n f) :=
  inter_mom f _ D.pd_space n

lemma pd_time_polynomial (n : ℕ) (c : 𝓡) (h : D.Jump)
    (ht : t ∈ W.dst.dom) (hend : ∀ b, row f (t - W.stop b) = 0)
    (hpoly : ∀ b, ∀ d ∈ W.interval b, ∀ k, D.dsym b t d k = (c * k ^ n) • D.sym b t d k) :
    TrigonometricField.pd dtDir (D.op f) (t, z) - c • mom n (D.op f) (t, z) = f (t, z) := by
  have he (b) : D.lag f (t, z) b (W.stop b) = 0 := by rw [lag, hend, cmul_zero]; rfl
  rw [D.pd_time f h ht he, sub_eq_iff_eq_add, add_right_inj, D.mom_op, D.op_apply _ ⟨ht, trivial⟩,
    act, Algebra.smul_def, ← smul_eq_mul, ← Window.both_smul (D.ok_lag _ ⟨ht, trivial⟩)]
  apply Window.both_congr
  intro b d hd
  have e : D.dsym b t d = (c : 𝓒) • weight n (D.sym b t d) := by
    funext k
    rw [hpoly b d hd, Algebra.smul_def, map_mul, map_pow, mul_assoc]
    rfl
  dsimp only
  have hd' := W.sub b hd
  rw [e, D.mom_lag f n b ht hd',
    smul_cmul (weight_test (D.test ht hd') _) (regular_row f (W.lands ht hd'))]
  rfl

end Duhamel

/-!
## Exponentials and cutoffs shared by our Duhamel symbols

Use a clipped exponential in fundamental solutions only where growth
is controlled; clipping affords global regularity and jet estimates.

`far` is a smooth step function transitioning on [1,2],
`near` the complementary cutoff.
-/

namespace Symbol

variable {x : 𝓡}

def far (x : 𝓡) := cstep (x - 1)
def near (x : 𝓡) := 1 - far x
def clip (x : 𝓡) := near (x / 2)
def E (x : 𝓡) := clip x * cexp (clip x * x)

lemma far_zero (h : x ≤ 1) : far x = 0 := cstep_zero_of_nonpos (sub_nonpos.mpr h)
lemma far_one (h : 2 ≤ x) : far x = 1 :=
  cstep_one_of_one_le (le_sub_iff_add_le.mpr (one_add_one_eq_two.trans_le h))

lemma near_zero (h : 2 ≤ x) : near x = 0 := by rw [near, far_one h, sub_self]
lemma near_one (h : x ≤ 1) : near x = 1 := by rw [near, far_zero h, sub_zero]

lemma clip_zero (h : 4 ≤ x) : clip x = 0 :=
  near_zero ((le_div_iff₀ zero_lt_two).mpr ((by norm_num : (2 : 𝓡) * 2 ≤ 4).trans h))

lemma E_cexp (h : x ≤ 2) : E x = cexp x := by
  have q : clip x = 1 := near_one ((div_le_one zero_lt_two).mpr h)
  rw [E, q, one_mul, one_mul]

lemma clip_le (x : 𝓡) : clip x * x ≤ fixed 4 := by
  have q : (fixed 4 : 𝓡) = 4 := by exact_mod_cast (fixed_natCast (𝕜 := ℝ) 4)
  rw [q]
  rcases le_total 4 x with h | h
  · rw [clip_zero h, zero_mul]
    norm_num
  apply (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (cstep_le_one _))).trans
  exact mul_le_of_le_one_left (by norm_num) (sub_le_self _ (cstep_nonneg _))

lemma clip_ok (x : 𝓡) : ExpOK (clip x * x) :=
  (ExpOK.fixed _).mono (clip_le x)

lemma regular_E : Regular E := by
  have hr : RegularOn clip univ := by
    unfold clip near far
    fun_prop (disch := exact fun _ _ => two_ne_zero)
  exact hr.mul ((hr.mul RegularOn.id).cexp (fun x _ => clip_ok x))

abbrev rad (x : 𝓡) := max 1 ‖x‖

lemma large (hx : 1 < ‖x‖) : x < 0 ∨ 4 < x := by
  apply or_iff_not_imp_left.mpr
  intro h
  apply lt_of_not_ge
  intro g
  exact hx.not_ge ((AsymptoticField.norm_mono (not_lt.mp h) g).trans_eq (norm_ofNat_col _))

lemma jet_far (x : 𝓡) : JetBound (testBall (rad x)) far x 1 := by
  rcases le_or_gt ‖x‖ 1 with h | h
  · rw [rad, max_eq_left h]
    have hj : JetBound (testBall 1) (fun x => x) x 1 := JetBound.id h (fun _ h => h)
    apply (cjet_cstep _).comp_ball
    exact (hj.sub (JetBound.const _)).mono (max_le le_rfl norm_one.le)
  rcases large h with h | h
  · apply ((JetBound.const 0).mono (norm_zero.trans_le zero_le_one)).congr
    filter_upwards [gt_mem_nhds h] with y hy
    exact far_zero ((mem_Iio.mp hy).le.trans zero_le_one)
  apply ((JetBound.const 1).mono norm_one.le).congr
  filter_upwards [lt_mem_nhds h] with y hy
  exact far_one (le_trans (by norm_num) (mem_Ioi.mp hy).le)

lemma jet_near (x : 𝓡) : JetBound (testBall (rad x)) near x 1 :=
  ((JetBound.const 1).sub (jet_far x)).mono (max_le norm_one.le le_rfl)

lemma jet_E_small (h : ‖x‖ ≤ 1) : JetBound (testBall (rad x)) E x 1 := by
  rw [rad, max_eq_left h]
  have hj : JetBound (testBall 1) (fun x => x) x 1 := JetBound.id h (fun _ h => h)
  have hc : JetBound (testBall 1) clip x 1 := by
    apply (jet_near _).comp_ball
    refine (hj.div (JetBound.const _) two_ne_zero le_rfl).mono ?_
    rw [norm_ofNat_col, div_one]
    exact le_max_left ..
  refine (hc.mul ((hc.mul hj).cexp (clip_ok x) (one_mul _).le)).mono ?_
  rw [one_mul]
  refine (norm_cexp_mono (ExpOK.fixed _) (clip_le x)).trans ?_
  rw [cexp_fixed]
  exact norm_fixed_le _

lemma jet_E_large (h : 1 < ‖x‖) : JetBound (testBall (rad x)) E x 0 := by
  apply ((JetBound.const 0).mono norm_zero.le).congr
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
  rcases large hy with h | h
  · exact (E_cexp (h.le.trans zero_le_two)).trans (cexp_eq_zero h hy)
  rw [E, clip_zero h.le, zero_mul]

lemma not_too_late (hx : x ≤ 0) (h : E x ≠ 0) : -x ≤ clogN ^ 2 := by
  rw [E_cexp (hx.trans zero_le_two), cexp_ne_zero_iff (ExpOK.of_nonpos hx)] at h
  obtain ⟨r, hr⟩ := h.exists_lt
  rw [clog_cpowN, clog_cpowN_one] at hr
  rw [sq]
  exact hr.le.trans (mul_le_mul_of_nonneg_right (fixed_lt_clogN r).le clogN_pos.le)

lemma deriv_E (h : x < 2) : HasDerivAt E (E x) x := by
  have ho := (ExpOK.one.add ExpOK.one).mono (h.le.trans_eq one_add_one_eq_two.symm)
  rw [E_cexp h.le]
  apply (hasDerivAt_cexp ho).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds h] with y hy
  exact E_cexp (mem_Iio.mp hy).le

lemma regular_far : Regular far := by unfold far; fun_prop

lemma regular_near : Regular near := (RegularOn.const _).sub regular_far

def branch : Side → 𝓡 → 𝓡
  | .past => near
  | .future => far

lemma jet_branch (b) (x) : JetBound (testBall (rad x)) (branch b) x 1 := by
  cases b
  · exact jet_near x
  · exact jet_far x

lemma regular_branch (b) : Regular (branch b) := by
  cases b
  · exact regular_near
  · exact regular_far

end Symbol

end HarmonicTransfer.Wall.Heat

end

end OAI.MathematicalPhysics.NavierStokes
