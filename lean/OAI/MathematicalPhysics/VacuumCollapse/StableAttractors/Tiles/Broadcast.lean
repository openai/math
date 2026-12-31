module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Rows
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Dial

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.FlatRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Frame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.PDO
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Current
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Tube
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControlAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportWeightShift

/-!
# Assembling the tile price lemma

1. Weyl algebra for the drift of a transported energy measurement.
2. Freezing such measurements on tiles, with localized errors,
   and a bootstrap to charge these errors only at the input.
3. The short-step row bound (`Desk.Move`).

`Shot`: one row. `Sharp`: hypotheses for its energy estimate.
`Focus`: result after closing the bootstrap.
`Expo.row`: conversion to prices.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles

set_option autoImplicit false
open scoped Accelerate FastAdditive Wave.FastMat

open scoped Matrix Matrix.Norms.Elementwise
attribute [local instance 2000] StableAttractors.Tiles.matSpace
open StableAttractors StableAttractors.Torus StableAttractors.PDO Filter Topology
open StableAttractors.Fourth.Ultra
open StableAttractors.Wave.HF (skew wc hamD)
open StableAttractors.Wave.Semi

open scoped StableAttractors.Dominance StableAttractors.Price

variable {ι : Type} [Fintype ι] {k : Scale} {v : ℝ}
local notation "K[" x "]" => (k.val ^ (x : ℝ))
local notation "P[" x "]" => (v ^ (x : ℝ))

/-! ## Weyl drift cancellation -/

section
def mix (B q : SymbM ι) := star q * B + B * q

def symWeyl (B X : SymbM ι) := (B ⋆w X) + (star X ⋆w B)

variable {m n c d : ℝ} {B B' X Y : ℋ (SymbM ι)} {p : ℋ (Phase → ℝ)}
  (b : Charge k 0 203 B)
include b

lemma symWeyl_add (x : Charge k m c X) (y : Charge k n d Y) :
    Ev (symWeyl B (X+Y) = symWeyl B X + symWeyl B Y) := by
  evt [b.sy.compM_add x.sy y.sy (1/2), x.star.sy.add_compM y.star.sy b.sy (1/2)] with i j
  unfold symWeyl joinW
  rw [i, star_add, j]
  abel

lemma symWeyl_low (x : Charge k (-1) 1 X) :
    Charge k (-1) 8000 (symWeyl B X) :=
  ((b.join x).mono (by norm_num) (by norm_num)).add
    ((x.star.join b).mono (by norm_num) (by norm_num))

lemma symWeyl_mix (x : Charge k 0 1 X) :
    Charge k (-1) 8000 (symWeyl B X - mix B X) := by
  apply Charge.congr (Charge.add ((b.rem₁ x).mono (by norm_num) (by norm_num))
    ((x.star.rem₁ b).mono (by norm_num) (by norm_num)))
  exact Ev.all (by intro; unfold symWeyl mix; abel)

variable [DecidableEq ι]

omit b in
lemma skew_eq (B : SymbM ι) (p : Phase → ℝ) :
    symWeyl B (skew p) = wc B (skew p) := by
  have h : star (skew (ι := ι) p) = (-1:ℂ) • skew p := by
    rw [neg_one_smul]
    funext z
    exact Wave.HF.conjTranspose_skew p z
  unfold symWeyl joinW wc
  rw [h, smul_compM, neg_one_smul, sub_eq_add_neg]

variable (h : Charge k 1 1 p)
include h

lemma symWeyl_skew : Charge k (-1) 8000 (symWeyl B (skew p) - hamD p B) := by
  simp only [skew_eq]
  rw [show (-1:ℝ) = 0+1-2 by norm_num]
  exact Charge.of_strong (b.strong.wc_skew h.strong le_top) .refl (by dominance only)

/-- Generator Y has principal skew p, secondary X. If the
transport equation holds, then all nonnegative orders of the
Heisenberg derivative cancel:
```
B#Y + Y*#B + ∂ₜB
 = {p,B} + BX + X*B + ∂ₜB + (order -1).
```
-/
lemma slip_charge (g : Charge k 0 1 X)
    (r : Charge k (-1) 1 (Y - skew p - X))
    (e : Ev (B' + hamD p B + mix B X = 0)) :
    Charge k 0 (-9000000) (slip B Y B') := by
  have q : Charge k 1 1 (skew (ι := ι) p) := h.strong.skew_sym
  refine Charge.shift ?_ (m := -1) (c := 8000) (by norm_num) (by norm_num)
  apply Charge.congr (((symWeyl_skew b h).add (symWeyl_mix b g)).add (symWeyl_low b r))
  evt [symWeyl_add b q g, symWeyl_add b (q.add (g.mono (by norm_num) le_rfl)) r, e]
    with i j e
  rw [show skew p + X + (Y - skew p - X) = Y by abel, i] at j
  rw [add_assoc] at e
  change _ = symWeyl B Y + B'
  rw [j, eq_neg_of_add_eq_zero_left e]
  abel

end

/-! ## Transported symbols -/

def infuse : MatR ι →L[ℝ] Mtrx ι :=
  LinearMap.toContinuousLinearMap Complex.ofRealCLM.toLinearMap.mapMatrix

lemma infuse_trans (M : MatR ι) : infuse Mᵀ = star (infuse M) :=
  Matrix.ext fun i j => (Complex.conj_ofReal (M j i)).symm

lemma infuse_mul (M N : MatR ι) : infuse (M*N) = infuse M * infuse N :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- Real-valued matrix test on spacetime phase space, viewed as a
time-dependent complex-valued symbol. -/
def glass (B : Node → MatR ι) (t : ℝ) : SymbM ι := fun z => infuse (B (t, z))

lemma transport_becomes_complex {B : Node → MatR ι} {t z} (d : DifferentiableAt ℝ B (t, z))
    (p : Phase → ℝ) (b : Phase → MatR ι)
    (e : fderiv ℝ B (t, z) (1, Ray.hamil p z) +
      ((b z)ᵀ * B (t, z) + B (t, z) * b z) = 0) :
    dt (glass B) t z + hamD p (glass B t) z +
      mix (glass B t) (Wave.Ric.cplx b) z = 0 := by
  have h : HasFDerivAt (Function.uncurry (glass B))
      (infuse.comp (fderiv ℝ B (t, z))) (t, z) :=
    infuse.hasFDerivAt.comp _ d.hasFDerivAt
  rw [← Wave.HF.material_hamil h.differentiableAt]
  refine (congrArg (· + _) (DFunLike.congr_fun h.fderiv _)).trans ?_
  apply Eq.trans _ ((congrArg (⇑infuse) e).trans (map_zero _))
  rw [map_add, map_add, infuse_mul, infuse_trans, infuse_mul]
  rfl

lemma zero_glass {B : Node → MatR ι} {t z} (h : B =ᶠ[𝓝 (t, z)] fun _ => 0) :
    glass B t =ᶠ[𝓝 z] 0 ∧ dt (glass B) t =ᶠ[𝓝 z] 0 := by
  suffices ∀ᶠ w in 𝓝 z, glass B t w = 0 ∧ dt (glass B) t w = 0 from
    ⟨this.mono fun _ h => h.1, this.mono fun _ h => h.2⟩
  have g := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.eventuallyEq_nhds
  filter_upwards [g] with w hw
  have a : (fun s => glass B s w) =ᶠ[𝓝 t] fun _ => 0 :=
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hw).mono fun _ e =>
      (congrArg (⇑infuse) e).trans (map_zero _)
  exact ⟨a.eq_of_nhds, a.deriv_eq.trans (deriv_const _ _)⟩

variable {n : ℕ} {e : Bool}

section
variable [DecidableEq ι]

section

/-- Parameters for one row estimate: a burst, the geometric prices,
and the block, sign and target tiles. -/
structure Shot (ι : Type) [Fintype ι] (v : ℝ) (n : ℕ) (e : Bool) where
  p : Burst ι v n
  F : Frame ι
  block : Block
  targets : Set (Index v)

variable (q : Shot ι v n e)

abbrev Shot.sight : Sight ι v n e := ⟨q.p.s, q.F, q.block, q.p.b, q.targets⟩
abbrev Shot.test (r : ℝ) := q.sight.test r
abbrev Shot.tube := q.sight.tube
/-- Set of tiles where the error will be charged (four times the test radius). -/
abbrev Shot.window (r t : ℝ) := q.tube t (4*r)

structure Sharp (k : Scale) (A : ℝ) (q : ℋ (Shot ι k.val n e)) : Prop where
  hot : Hot k A q.p
  clear : Ev q.sight.Clear

end

abbrev Shot.lens (q : Shot ι v n e) (r : ℝ) := glass (q.test r)

def Burst.dom (p : Burst ι v n) : TopologicalSpace.Opens ℝ :=
  ⟨{t | Short v p.b t}, isOpen_lt (by fun_prop) continuous_const⟩

namespace Sharp
variable {A : ℝ} {q : ℋ (Shot ι k.val n e)} {r t : ℋ ℝ}
  (h : Sharp k A q) (hr : Ev (Radius k.val r))
include h

lemma mild : Mild k δ q.sight.s := h.hot.start.mild

lemma dom : Ev (q.p.I ⊆ q.p.dom) := by
  evt [h.hot.dur] with d
  intro x hx
  change |q.p.b-x| < 4/k.val
  price only [hx.1, hx.2, k.pos, d.2]

lemma short (ht : Ev (t ∈ q.p.I)) : Ev (Short k.val q.sight.T t) :=
  (h.dom.and ht).mono fun g => g.1 g.2

include hr

lemma lens : Tunable k q.p.I q.p.dom (q.lens r) where
  dom := h.dom
  live := by
    refine Live.of_sym ?_ ?_
    · exact h.clear.mono fun g t _ ξ x m => congrArg (⇑infuse) (g.test_per t ξ x m)
    · intro t ht z
      exact (Sight.test_sym h.mild h.clear hr (x := (t, z)) ht).clm infuse
  self := by
    evt [h.clear, hr] with g hr
    intro t _
    funext z
    let m := q.test r (t, z)
    exact (infuse_trans m).symm.trans (congrArg (⇑infuse) (g.test_symm hr))
  low {t} ht z hz := by
    apply Plan.Flat.of_zero
    evt [h.clear, h.short ht, hr, hz] with g s hr hz
    exact (zero_glass (g.low s hr hz)).1

/-- The drift (symbol of the energy derivative) is very small.
Use the transport equation to erase all orders ≥ 0 of the Weyl expansion;
order -1 gives k^(-10^7) before paying for derivative costs. -/
lemma drift (ht : Ev (t ∈ q.p.I)) : Charge k 0 (-9000000) (q.p.drift (q.lens r) e t) := by
  let p : ℋ (Phase → ℝ) := pitch k.val q.sight.s e t
  let b : ℋ (Phase → MatR ι) := beta k.val n q.sight.s e t
  have pc : Charge k 1 1 p := Charge.of_semi (h.hot.quiet.p_strong e) t
    (by unfold cost; dominance only)
  have bc : Charge k 0 1 b := Charge.of_semi (h.hot.quiet.beta_strong e _) t
    (by unfold cost; dominance only)
  refine slip_charge ((h.lens hr).charge ht) pc (X := Wave.Ric.cplx b)
    (bc.map infuse) (Charge.of_semi (h.hot.start.graphs.generator e _) t (by dominance only)) ?_
  simp only [funext_iff]
  apply Ev.forall_iff.mpr
  intro z
  evt [(Sight.test_sym h.mild h.clear hr (x := (t, z)) (h.short ht)).uc.diff le_top,
    Sight.transported h.mild h.clear hr (x := (t, z)) (h.short ht)] with d g
  exact transport_becomes_complex d p b g

lemma dark (ht : Ev (t ∈ q.p.I)) : Dark k (q.window r t)ᶜ (q.lens r t) :=
  fun i hi x hx => .of_zero <|
    (Sight.quiet h.mild h.clear hr (h.short ht) i hi x hx).mono fun g => (zero_glass g).1

lemma dark_dt (ht : Ev (t ∈ q.p.I)) : Dark k (q.window r t)ᶜ (dt (q.lens r) t) :=
  fun i hi x hx => .of_zero <|
    (Sight.quiet h.mild h.clear hr (h.short ht) i hi x hx).mono fun g => (zero_glass g).2

lemma dark_drift (ht : Ev (t ∈ q.p.I)) : Dark k (q.window r t)ᶜ (q.p.drift (q.lens r) e t) := by
  intro i hi x hx
  have b := (h.lens hr).charge ht
  have d := h.hot.gen t e
  have f := h.dark hr ht i hi x hx
  exact ((b.flat_left d f).add (d.star.flat_right b f)).add (h.dark_dt hr ht i hi x hx)

end Sharp

end

/-! ## Energy versus measurement on tiles -/

section
open scoped ComplexConjugate

/-- Bilinear version of `qCast`. -/
def beam (M : MatR ι) (z w : ι → ℂ) :=
  (fun i => (z i).re) ⬝ᵥ (M *ᵥ fun i => (w i).re) +
  (fun i => (z i).im) ⬝ᵥ (M *ᵥ fun i => (w i).im)

lemma beam_le {M : MatR ι} (hm : Mᵀ = M) (h : ∀ x, 0 ≤ qval M x) (z w) :
    2 * beam M z w ≤ qCast M z + qCast M w := by
  have g (x y : ι → ℝ) : 2 * (x ⬝ᵥ (M *ᵥ y)) ≤ qval M x + qval M y := by
    have m : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hm, dotProduct_comm]
    have b := h (x-y)
    rw [qval, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub, m] at b
    unfold qval
    linarith only [b]
  unfold beam qCast onBoth
  rw [mul_add, add_add_add_comm (qval _ _)]
  exact add_le_add (g _ _) (g _ _)

def detect (z w : ι → ℂ) := (∑ i, conj (z i) * w i).re

lemma detect_mul (M : MatR ι) (z w : ι → ℂ) :
    detect z (infuse M *ᵥ w) = beam M z w := by
  unfold detect beam
  have eqn (i j) : infuse M i j = M i j := rfl
  simp [Matrix.mulVec, dotProduct, eqn, Finset.sum_add_distrib]

lemma detect_sub (z w u : ι → ℂ) : detect z w - detect z (w-u) = detect z u := by
  simp only [detect, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
    Complex.sub_re, sub_sub_cancel]

lemma sum_detect {g : Grid 3} {x y : ι → g.Coeff}
    (hx : (TTwo ι g).Has 0 x) (hy : (TTwo ι g).Has 0 y) :
    HasSum (fun i => detect (g.fiber x i) (g.fiber y i)) ((TTwo ι g).pair x y).re := by
  apply Complex.reCLM.hasSum
  have h := hx.pair_summable (neg_zero (G := ℝ) ▸ hy)
  refine ((Equiv.prodComm g.Idx ι).hasSum_iff.mpr h.hasSum).prod_fiberwise ?_
  exact fun _ => hasSum_fintype _

lemma area_mono {A B} (y : Tape ι v) (h : A ⊆ B) :
    area A y ≤ area B y :=
  hasSum_le (Set.indicator_le_indicator_of_subset h (fun _ => amp2_nn _))
    (area_sum ..) (area_sum ..)

section
variable (x : Four ι v) (y : Tape ι v) (a : SymbM ι)

lemma reel_has : (TTwo ι (mesh v)).Has 0 y.raw := (tape_port ..).rapid y 0

/-- Mixed energy, between Gabor synthesis of y and the observable applied to x. -/
def cross := dot (play y).raw (act a x.raw)

def packError :=
  (mesh v).packV (act a x.raw) - (mesh v).freezeM a ((mesh v).packV x.raw)

/-- Freezing error contribution to the mixed energy. -/
def glare := ((TTwo ι (mesh v)).pair y.raw (packError x a)).re

lemma cross_self :
    cross x (record x) a = meter a x.raw := by
  rw [cross, play_record, meter]

variable (hz : (LTwo ι).Has 0 (act a x.raw))
include hz

lemma cross_pair :
    cross x y a = ((TTwo ι (mesh v)).pair y.raw ((mesh v).packV (act a x.raw))).re := by
  rw [← (TTwo ι (mesh v)).pair_conj, (mesh v).packV_pair hz (by rw [neg_zero]; exact reel_has _),
    cross, play_raw, dot_swap, dot, Complex.conj_re]

lemma meter_pair : meter a x.raw =
    ((TTwo ι (mesh v)).pair (record x).raw ((mesh v).sandwich (1/2) a (record x).raw)).re := by
  rw [← cross_self x, cross_pair _ _ _ hz]
  unfold Grid.sandwich
  rw [Function.comp_apply, Function.comp_apply, ← play_raw, play_record]

/-- Freezing identity: if both tile pairings have L² factors,
their difference is sum over tiles with the symbol frozen at each center. -/
lemma cross_sum (he : (TTwo ι (mesh v)).Has 0 (packError x a)) (b : Index v → MatR ι)
    (hab : ∀ i, a (spot i) = infuse (b i)) :
    HasSum (fun i => beam (b i) (pixel y i) (pixel (record x) i))
      (cross x y a - glare x y a) := by
  rw [cross_pair x y a hz]
  have g := (mesh v).packV_op_zero.has hz
  have s := (sum_detect (reel_has y) g).sub (sum_detect (reel_has y) he)
  refine s.congr_fun fun i => ?_
  symm
  change detect _ _ - detect _ ((mesh v).fiber ((mesh v).packV (act a x.raw)) i -
    (a (spot i)).mulVec ((mesh v).fiber ((mesh v).packV x.raw) i)) =
    beam _ _ ((mesh v).fiber (record x).raw i)
  rw [detect_sub, hab, detect_mul, record_raw]
  rfl

end

lemma area_mask (A) (y : Tape ι v) :
    (TTwo ι (mesh v)).norm 0 ((mesh v).maskV A y.raw) = ‖select A y‖ := by
  rw [Rapid.norm_def, select_raw, (tape_port _).norm]

end

section
variable {a : ℋ (SymbM ι)} {x : ℋ (Four ι k.val)} {y : ℋ (Tape ι k.val)}
  {A : ℋ (Set (Index k.val))}

lemma gain : k.Bd (-6000) (K[203] * (plan k).R ^ (-(plan k).gain / 2)) := by
  change k.Bd (-6000) (K[203] * K[10000000] ^ (-(0.99 - 0.01) / 2 : ℝ))
  dominance only

lemma still (h : Charge k 0 203 a) : Grid.Still k (mesh k.val) a (-6000) := by
  refine Grid.still_of_pd (Ev.forall_iff.mpr fun z => (h.sy.jet z).uc.diff le_top) ?_
  intro z i
  have l : Ev (K[10000] ≤ (mesh k.val).res i) := Ev.all (res_lower i)
  exact ((h.dx i).bd z).dom.mono (by evt [l] with l; price +logs only [k.one_lt, l])

lemma ready_page {c} (h : Charge k 0 c a) (x : ℋ (Four ι k.val)) :
    Ev ((LTwo ι).Has 0 (act a x.raw)) := h.ready (Ready.page x) 0

lemma pack_has (h : Charge k 0 203 a) (x : ℋ (Four ι k.val)) :
    Ev ((TTwo ι (mesh k.val)).Has 0 (packError x a)) :=
  (match_plan.freeze_pack h.sy gain (still h) _).has (Ready.page x 0)

lemma sandwich {c} (h : Charge k 0 c a) :
    k.g.Op (TTwo ι (mesh k.val)) 0 (TTwo ι (mesh k.val)) 0
      ((mesh k.val).sandwich (1/2) a) K[c] := by
  have g : k.g.Op (LTwo ι) 0 (LTwo ι) 0 (act a) K[c] := by
    obtain ⟨b, d, e⟩ := h.op (r := 0) (l := 0) (by norm_num)
    exact ⟨_, d, e.mono fun p => (four_port _).push (four_port _) p⟩
  exact (packOp.comp (g.comp unpackOp)).mono (by dominance only)

variable {d : ℝ}

lemma two_mask {u w : ℋ (Tape ι k.val)} {z : ℋ ℂ}
    (a : k.Bd d (area A u)) (b : k.Bd d (area A w))
    (h : k.g.Dom z (K[-6000] *
      ((TTwo ι (mesh k.val)).norm 0 ((mesh k.val).maskV A u.raw) *
        (TTwo ι (mesh k.val)).norm 0 ((mesh k.val).maskV A w.raw)) + K[d-6000])) :
    k.Bd (d-6000) z.re := by
  simp only [area_mask] at h
  unfold area at a b
  have g : Ev (|z.re| ≤ ‖z‖) := Ev.all (Complex.abs_re_le_norm _)
  dominance only [h, g, a, b]

/-- Freezing error costs a small multiple of the local energies,
plus negligible, if overall moderate and test microsupported on A. -/
lemma glare_bound (h : Charge k 0 203 a) (g : Dark k Aᶜ a)
    (hx : k.Modt x) (hy : k.Modt y)
    (e : k.Bd d (area A (record x))) (f : k.Bd d (area A y)) :
    k.Bd (d-6000) (glare x y a) := by
  unfold glare packError
  apply two_mask e f
  simp only [record_raw]
  simpa only [compl_compl] using! match_plan.freeze_pack_pair h.sy gain (still h) g
    ((Port.raw_modt (four_port _)).mp hx)
    ((Port.raw_modt (tape_port _)).mp hy) (1/2) (d-6000)

lemma meter_low (h : Charge k 0 (-6000) a) (g : Dark k Aᶜ a)
    (hx : k.Modt x) (e : k.Bd d (area A (record x))) :
    k.Bd (d-6000) (meter a x.raw) := by
  have hy := (Port.raw_modt (tape_port _)).mp (record_fee.modt hx)
  have p := (match_plan.leak_sandwich h.sy g _).pair (sandwich h) hy hy (d-6000)
  simp only [compl_compl] at p
  exact (two_mask e e p).congr ((ready_page h x).mono fun r => (meter_pair x a r).symm)

end

/-! ## Brackets and local masses -/

variable [DecidableEq ι]

namespace Shot

variable (q : Shot ι v n e)

abbrev seed := Rapid.part e q.p.input
abbrev reel := q.p.film e
abbrev pad := q.tube q.p.a P[-1299]

/-- Local input mass on a generously enlarged tube. -/
abbrev credit := area q.pad q.seed

abbrev strip (r t : ℝ) := area (q.tube t r) (q.reel t)

def reading (r t : ℝ) (y : Tape ι v) (i : Index v) :=
  qCast (q.test r (t, spot i)) (pixel y i)

/-- Positive measurement, sum of readings on tile amplitudes. -/
def bracket (r t : ℝ) (y : Tape ι v) := ∑' i, q.reading r t y i

structure Good (r t : ℝ) : Prop where
  clear : q.sight.Clear
  radius : Radius v r
  short : Short v q.sight.T t

namespace Good
variable {q} {r t : ℝ} (h : q.Good r t) (y : Tape ι v)
include h

lemma nn (i) : 0 ≤ q.reading r t y i :=
  onBoth.nn _ _ (h.clear.test_nonneg h.radius)

lemma upper (i) : q.reading r t y i ≤ P[203] * amp2 (pixel y i) :=
  cast_upper _ (h.clear.test_upper h.radius h.short i)

lemma sum : HasSum (q.reading r t y) (q.bracket r t y) :=
  (Summable.of_nonneg_of_le (h.nn y) (h.upper y) ((sum_amp y).summable.mul_left _)).hasSum

lemma floor :
    P[-301] * q.strip r t ≤ q.bracket r t (q.reel t) := by
  refine hasSum_le ?_ ((area_sum _ _).mul_left _) (h.sum _)
  intro i
  by_cases hi : i ∈ q.tube t r
  · rw [Set.indicator_of_mem hi]
    exact cast_lower _ (h.clear.test_strict h.radius h.short hi)
  · rw [Set.indicator_of_notMem hi, mul_zero]; exact h.nn _ _

end Good

namespace Good
variable {q} {r : ℝ} (h : q.Good r q.p.a)
include h

lemma pad : q.window r q.p.a ⊆ q.pad :=
  q.sight.tube_mono _ (by
    price +logs only [h.radius.2, h.clear.large.num 4, h.clear.large.1])

lemma out {i} (hi : i ∉ q.pad) :
    q.test r (q.p.a, spot i) = 0 :=
  h.clear.test_out h.radius h.short fun gi => hi (h.pad
    (q.sight.tube_mono _ (by price only [h.radius.pos h.clear.large]) gi))

lemma initial :
    q.bracket r q.p.a q.seed ≤ P[203] * q.credit := by
  refine hasSum_le ?_ (h.sum _) ((area_sum ..).mul_left _)
  intro i
  by_cases hi : i ∈ q.pad
  · rw [Set.indicator_of_mem hi]; exact h.upper _ _
  · rw [Set.indicator_of_notMem hi, mul_zero, reading, h.out hi, zero_qCast]

end Good

abbrev page := q.p.page e

abbrev mixed (r t) (y : Tape ι v) :=
  cross (q.page t) y (q.lens r t) - glare (q.page t) y (q.lens r t)

abbrev heat (r t : ℝ) := q.p.work e (q.lens r t) t

/-- Identity converting mixed energy minus freezing error to a mixed bracket.
Self-conversion gives exact equality of real brackets; positivity
on differences gives also the one-sided inequality below. -/
structure Frozen (r t : ℝ) : Prop where
  good : q.Good r t
  sum (y : Tape ι v) : HasSum
    (fun i => beam (q.test r (t, spot i)) (pixel y i) (pixel (q.reel t) i)) (q.mixed r t y)

namespace Frozen
variable {q} {r t : ℝ} (h : q.Frozen r t)
include h

lemma self : q.bracket r t (q.reel t) = q.mixed r t (q.reel t) :=
  (h.good.sum _).unique (h.sum _)

lemma le (y : Tape ι v) :
    2 * q.mixed r t y ≤ q.bracket r t y + q.mixed r t (q.reel t) := by
  rw [← h.self]
  refine hasSum_le ?_ ((h.sum _).mul_left 2) ((h.good.sum _).add (h.good.sum _))
  exact fun i => beam_le (h.good.clear.test_symm h.good.radius)
    (h.good.clear.test_nonneg h.good.radius) _ _

end Frozen
end Shot

/-- Target inequality: bracket comparison between burst endpoints. -/
structure Focus (A : ℝ) (q : Shot ι v n e) (r : ℝ) : Prop where
  left : q.Good r q.p.a
  right : q.Good r q.p.b
  read : q.bracket r q.p.b (q.reel q.p.b) ≤ q.bracket r q.p.a q.seed
    + P[-5000] * q.credit + P[-A-5000]

/-! ## Closing on narrow tubes

A tube bootstrap to bound local mass by a moderately large multiple
of `credit + k^(-A)`. Aims for accuracy exponent A using *one*
transported observable per radius, the same one giving the sharp
bracket comparison.
-/

namespace Sharp

def Narrow (k : Scale) (r : ℋ ℝ) :=
  Ev (k.val ^ (-1600:ℝ) ≤ r) ∧ k.Bd (-1600) r

variable {A : ℝ} {q : ℋ (Shot ι k.val n e)} {r t : ℋ ℝ}

lemma Narrow.four (g : Narrow k r) : Narrow k (4*r) := by
  refine ⟨?_, by dominance only [g.2]⟩
  evt [g.1] with l; price only [l, k.pos]

lemma Narrow.rad (g : Narrow k r) : Ev (Radius k.val r) := by
  evt [g.1, g.2 (-1300) (by norm_num)] with l u
  exact ⟨l, (le_abs_self _).trans u⟩

/-- Bootstrap hypothesis: local mass bounds at exponent d, on every
narrow tube (radius k⁻¹⁶⁰⁰ times a subpower ≥ 1). -/
structure Safe (k : Scale) (A : ℝ) (q : ℋ (Shot ι k.val n e)) (d : ℝ) : Prop where
  min : -A ≤ d
  credit : k.Bd d q.credit
  strip {r t : ℋ ℝ} : Narrow k r → Ev (t ∈ q.p.I) → k.Bd d (q.strip r t)

variable (h : Sharp k A q)
include h

section
variable (g : Narrow k r)
include g

lemma good (ht : Ev (t ∈ q.p.I)) : Ev (q.Good r t) := by
  evt [h.clear, g.rad, h.short ht] with g b c
  exact ⟨g, b, c⟩

lemma freeze (ht : Ev (t ∈ q.p.I)) : Ev (q.Frozen r t) := by
  have c := (h.lens g.rad).charge ht
  evt [h.good g ht, ready_page c (q.page t), pack_has c (q.page t)] with g i j
  exact ⟨g, fun _ => cross_sum _ _ _ i j _ (fun _ => rfl)⟩

variable {d : ℝ} (s : Safe k A q d)
include s

/-- The drift symbol is very small; test it against just *local*
mass (by Gabor sandwich localization). This makes the variation of
energy much smaller than the bootstrap bound. -/
lemma heats (ht : Ev (t ∈ q.p.I)) :
    k.Bd (d-6000) (q.heat r t - q.heat r q.p.a) := by
  refine h.hot.evolution (h.lens g.rad) ht e (by price only [s.min]) fun u hu => ?_
  have low := h.drift g.rad hu
  exact (h.hot.work hu e low (.of_ev (Ev.all rfl))).bd
    (meter_low (low.mono le_rfl (by norm_num)) (h.dark_drift g.rad hu)
      (h.hot.page hu e).modt (s.strip g.four hu))

/-- Freezing comparison. We allow a left argument y different
from the reel but whose synthesis agrees modulo negligible. -/
lemma shift (ht : Ev (t ∈ q.p.I)) {y : ℋ (Tape ι k.val)} (hy : k.Modt y)
    (agree : Blur k (q.page t) (play y)) (localMass : k.Bd d (area (q.window r t) y)) :
    k.Bd (d-6000) (q.heat r t - q.mixed r t y) := by
  have c := (h.lens g.rad).charge ht
  simp only [Shot.mixed, sub_sub_eq_add_sub, add_sub_right_comm]
  exact Scale.Bd.add (h.hot.work ht e c agree _) (glare_bound c (h.dark g.rad ht)
    (h.hot.page ht e).modt hy (s.strip g.four ht) localMass)

lemma now (ht : Ev (t ∈ q.p.I)) :
    k.Bd (d-6000) (q.heat r t - q.mixed r t (q.reel t)) :=
  h.shift g s ht (h.hot.film ht e).modt (.of_ev (Ev.all (play_record ..).symm))
    (s.strip g.four ht)

lemma start :
    k.Bd (d-6000) (q.heat r q.p.a - q.mixed r q.p.a q.seed) := by
  apply h.shift g s h.hot.left (modt_part h.hot.input.modt e) (h.hot.initial e)
  refine s.credit.mono_left ((h.good g h.hot.left).mono fun f => ?_)
  rw [Real.norm_of_nonneg (area_nn ..)]
  exact (area_mono q.seed f.pad).trans (le_abs_self _)

/-- Sharp bracket comparison, via two uses of freezing at the start.
The mixed term with incoming tiles and the self term both agree (up
to errors) with the initial energy. So
```
output bracket ≈ twice mixed minus self ≤ input bracket.
```
-/
lemma compare (ht : Ev (t ∈ q.p.I)) :
    Ev (q.bracket r t (q.reel t) ≤ q.bracket r q.p.a q.seed + K[d-5900]) := by
  have start := h.start g s
  have initial := (start.add start).sub (h.now g s h.hot.left)
  have final := (h.heats g s ht).sub (h.now g s ht)
  have err := (initial.add final) (d-5900) (by price only)
  evt [h.freeze g h.hot.left, h.freeze g ht, err] with a b j
  rw [b.self]
  price only [a.le q.seed, j]

end

variable {d : ℝ}

/-- One bootstrap step: improve the local mass exponent d+1 by 1.
Use the bracket comparison and *strict* positivity on the tube. -/
lemma improve (floor : -A ≤ d) (seed : k.Bd (d-600) q.credit) (s : Safe k A q (d+1)) :
    Safe k A q d := by
  refine ⟨floor, seed.mono (by price only), fun {r t} g ht => ?_⟩
  have j : Ev (K[-301] * q.strip r t ≤ K[203] * q.credit + K[d+1-5900]) := by
    evt [h.good g h.hot.left, h.good g ht, h.compare g s ht] with a b i
    exact b.floor.trans (i.trans (add_le_add_left a.initial _))
  have nn : Ev (0 ≤ q.strip r t) := Ev.all (area_nn ..)
  dominance only [j, nn, seed]

omit [DecidableEq ι] h in
lemma area_bd {A : ℋ (Set (Index k.val))} {y : ℋ (Tape ι k.val)} (b : k.Bd d y) :
    k.Bd (2*d) (area A y) := by
  have j : Ev (|area A y| ≤ ‖y‖^2) := Ev.all (by
    intro
    rw [abs_of_nonneg (area_nn ..)]
    exact area_le ..)
  dominance only [b, j]

/-- Close by finite iteration from global moderation. -/
lemma safe (floor : -A ≤ d) (seed : k.Bd (d-600) q.credit) : Safe k A q d := by
  have f (j : ℕ) : Safe k A q (d+j) → Safe k A q d := by
    induction j with
    | zero => rw [Nat.cast_zero, add_zero]; exact id
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact fun s => ih (h.improve (by price only [floor]) (seed.mono (by price only)) s)
  obtain ⟨N, l⟩ := exists_nat_gt (2*(wageCost n + 1) - d)
  exact f N ⟨by price only [floor], seed.mono (by price only), fun _ ht =>
    (area_bd (h.hot.film ht e)).mono (by price only [l])⟩

/-- Bracket comparison with errors charged only to a wider
incoming tube and to k^(-A-5000). -/
theorem focus : Ev (Focus A q K[-1600]) := by
  have g : Narrow k K[-1600] := ⟨Ev.all le_rfl, by dominance only⟩
  have nn : Ev (0 ≤ q.credit) := Ev.all (area_nn ..)
  have seed : k.Modt q.credit := by
    obtain ⟨_, b⟩ := modt_part h.hot.input.modt e
    exact (area_bd b).modt
  obtain ⟨d, mag⟩ : ∃ d, k.Mag d (q.credit + K[-A]) :=
    Scale.Modt.mag (by dominance only [seed]) (by dominance only [nn])

  have s : Safe k A q (d+600) := by apply h.safe <;> dominance only [mag, nn]
  have fee : Ev (K[d+600-5900] ≤ K[-5000] * q.credit + K[-A-5000]) := by
    dominance only [mag, nn]
  evt [h.good g h.hot.left, h.good g h.hot.right, h.compare g s h.hot.right, fee]
    with a b i c
  refine ⟨a, b, i.trans ?_⟩
  rw [add_assoc]
  exact add_le_add le_rfl c

end Sharp

/-! ## Charging blocks on masked tiles -/

namespace Shot
variable (q : Shot ι v n e)

abbrev desk := q.sight.desk
abbrev terminal := q.desk.mass q.p.b q.p.output e q.block
abbrev offer := q.desk.offer q.p.a q.p.b q.p.input e q.block

end Shot

/-- Data for a row after the energy estimate. No sequences needed
for the conversion to prices. -/
structure Expo (A : ℝ) (q : Shot ι v n e) (r : ℝ) : Prop extends Focus A q r where
  duration : q.p.b-q.p.a ∈ Set.Icc (1/v) (2/v)
  only : Only (keep v q.p.s q.p.a) q.p.input

namespace Expo
variable {A : ℝ} {q : Shot ι v n e} {r : ℝ} (h : Expo A q r)
include h

local notation "a" => (q.p.a)
local notation "T" => (q.p.b)

lemma clear : q.sight.Clear := h.left.clear
lemma large : Large v := h.clear.large
lemma ready : q.desk.Ready := h.clear.toBoard

/- At terminal time, bracket dominates charged output on the targets. -/

lemma terminal {j} (hj : j ∈ q.targets) :
    q.terminal j ≤ q.reading r T (q.reel T) j := by
  unfold Shot.terminal Desk.mass
  rw [q.p.out, pixel, fiber_select, ite_eq_left (show j ∈ q.desk.kept T from h.clear.targets hj)]
  exact onBoth.le _ _ _ (h.clear.target h.right.radius hj)

lemma terminal_sum (s : Finset (Index v))
    (eq : q.targets = (s : Set _) ∩ q.desk.kept T) :
    ∑ j ∈ s, q.terminal j ≤ q.bracket r T (q.reel T) := by
  refine le_trans ?_ (sum_le_hasSum s (fun j _ => h.right.nn (q.reel T) j) (h.right.sum _))
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases hj' : j ∈ q.desk.kept T
  · exact h.terminal (eq.symm ▸ (show j ∈ (s : Set _) ∩ q.desk.kept T from ⟨hj, hj'⟩))
  · have : pixel (Rapid.part e q.p.output) j = 0 := q.p.out_only e j hj'
    rw [Shot.terminal, Desk.mass, this, qCast_zero]
    exact h.right.nn _ _

section

/- Geometry and prices at an input tile. -/

variable {i : Index v} (hi : i ∈ keep v q.p.s q.p.a)
include hi

lemma shortAt : q.desk.ShortAt a T i := ⟨h.ready, hi, h.duration⟩

lemma offered :
    q.reading r a q.seed i + P[-5000] * amp2 (pixel q.seed i) ≤ q.offer i := by
  unfold Shot.offer Desk.offer Desk.mass Shot.reading qCast
  rw [← amp2_len, ← onBoth.sum]
  simp only [← onBoth.mul, ← onBoth.add]
  exact onBoth.le _ _ _ (h.clear.real_price h.left.radius (h.shortAt hi))

end

/-- Taking as targets the kept tiles in the requested row, combine
* terminal bracket lower bound (by output mass on the targets)
* initial bracket plus credit charge (distributed as charges f on inputs)
* input upper bound (by offered prices; supported on tiles hopping to targets)
with the focus inequality. -/
lemma row (s : Finset (Index v))
    (eq : q.targets = (s : Set _) ∩ q.desk.kept T) :
    ∃ (f : Index v → ℝ) (total : ℝ),
      HasSum f total ∧
      ∑ j ∈ s, q.terminal j ≤ total + P[-A-5000] ∧
      ∀ i, f i ≤ q.offer i ∧ (0 < f i → ∃ j ∈ s, q.desk.edge a T e i j) := by
  refine ⟨_, _, (h.left.sum _).add ((area_sum q.pad q.seed).mul_left P[-5000]),
    (h.terminal_sum s eq).trans h.read, fun i => ?_⟩
  have nn : 0 ≤ q.offer i :=
    add_nonneg
      (mul_nonneg (Real.exp_pos _).le (h.ready.nn h.only ..))
      (mul_nonneg (Real.rpow_nonneg h.large.pos.le _)
        (Finset.sum_nonneg fun _ _ => h.ready.nn h.only ..))
  by_cases hp : i ∈ q.pad
  · rw [Set.indicator_of_mem hp]
    by_cases hi : i ∈ q.desk.kept a
    · obtain ⟨_, j, hj, hg⟩ := hp
      have mem : j ∈ (s : Set _) ∩ q.desk.kept T := eq ▸ hj
      exact ⟨h.offered hi, fun _ => ⟨j, mem.1, hi, (h.shortAt hi).flight e, h.clear.legal hj,
        hg.trans (Real.rpow_le_rpow_of_exponent_le h.large.1.le (by norm_num))⟩⟩
    rw [Shot.reading, show pixel q.seed i = 0 from h.only e i hi, qCast_zero, amp2_zero,
      mul_zero, add_zero]
    exact ⟨nn, by simp⟩
  rw [Set.indicator_of_notMem hp, mul_zero, add_zero, Shot.reading, h.left.out hp, zero_qCast]
  exact ⟨nn, by simp⟩

end Expo

/-! ## Packaging the one-step result -/

variable {s : ℋ (Setup ι)}

lemma Hot.moves {A : ℝ} {p : ℋ (Burst ι k.val n)} (h : Hot k A p)
    {F : ℋ (Frame ι)} (w : Ev (Board k.val n p.s F)) :
    Ev ((Desk.mk n p.s F).Move p.a p.b p.input p.output A) := by
  unfold Desk.Move Rows
  refine Ev.forall_finite.mpr fun e => Ev.forall_finite.mpr fun b =>
    Ev.forall_dep.mpr fun s => ?_
  let q : ℋ (Shot ι k.val n e) := ⟨p, F, b, (s : Set _) ∩ keep k.val p.s p.b⟩
  have hot : Sharp k A q :=
    ⟨h, w.mono fun g => ⟨g, Set.inter_subset_right⟩⟩

  evt [hot.focus, h.dur, h.only] with f d o
  exact Expo.row ⟨f, d, o⟩ s rfl

omit [DecidableEq ι] in
lemma admissible_local {times I : ℋ (Set ℝ)} {A} {G H : ℋ (Medium ι)}
    (h : Admissible k n 10 A G times H) (g : Ev (I ⊆ times)) :
    Admissible k n 10 A G I H where
  wave := h.wave
  level := h.level
  lower := h.lower
  low w y r t := h.low w y r ((g.and t).mono fun j => j.1 j.2)
  high t p := h.high t ((g.and p).mono fun j => j.1 j.2)

/-- A codec radio with single-burst pricing: the last input needed by
Concert's product argument. -/
public theorem broadcast (hn : 2 ≤ n) (hs : Mild k δ s)
    {F : ℋ (Frame ι)} (good : Ev (F.Good k.val s)) :
    Ev ((Desk.mk n s F).Ready (v := k.val)) ∧
      ∃ r : ℋ (Radio ι k.val), Sound k n s r ∧
        ∀ {times : ℋ (Set ℝ)} {G : ℋ (Medium ι)} {A : ℝ}, 0 ≤ A →
        Admissible k n 10 (guardCost n + A) s.base times G →
        Ev ((Desk.mk n s F).Deals r times G A) := by
  have w := board hs good n
  obtain ⟨A, T, g⟩ := (backdrop hs).graphs
  let r : ℋ (Studio ι k.val n) := ⟨A, T⟩
  have h : Prepared k s n r := ⟨hn, hs, g⟩
  refine ⟨w, _, h.sound, ?_⟩
  intro times G B nn ha
  unfold Desk.Deals
  refine Ev.forall_iff.mpr fun t => Ev.forall_iff.mpr fun u =>
    Ev.imp_iff.mpr fun d => Ev.imp_iff.mpr fun sub => Ev.forall_dep.mpr fun x =>
      Ev.imp_iff.mpr fun o => Ev.imp_iff.mpr fun p => ?_
  have hot : Hot k (n := n) B ⟨s, G, r, t, u, x⟩ :=
    ⟨h, nn, admissible_local ha sub, d, o, p⟩
  exact hot.moves w

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles
