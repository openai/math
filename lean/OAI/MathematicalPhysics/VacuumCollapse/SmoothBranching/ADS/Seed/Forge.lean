module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.FillFurnace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.AdjStatic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIProbe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet

/-!
# Casting through the gate

Construction and evolution over a filled seed cap (ADS seed).

* Geometric gluing slopes.
* Gate guide and small CEFE error at all standard orders. Use this
  smooth guide rather than the original rectangle as input for
  Overlay; the rectangle can have very large fields outside this
  gate.
* Reduction of the shroud construction to bottom CEFE data
  matched through the gate. We get a solution exactly spliced
  to the rectangle, with smallness on the late side, parity,
  nondegeneracy (constraint adjoint injective on a small
  patch).
* Implementation of those bottom data via the constraint
  implantation step (`FurnaceAPI`) and CEFE canonical injection.
* `fill`: provider of `FillAPI`.

## Leading tail on the cutting annulus

In the native coordinates for the seed fill, compute the normalized
variation of the Cauchy data. The mass/spin leading terms and signs matter
for implantation. Cf. ADS seed.

* `Box.filings`: annular data from the rectangle.
  With `Cloth`, in the small parameter, obtain
  `filings_lead` and `filings_close` (tail and jet bounds).
  To do this we pull back the tail estimate into native
  coordinates and use horizontality of the slice. We compute
  the variation with an explicit smooth map `decode`.
* `stamp`: data of a cap lifted by `makeVac`.
  On physical ground these are canonical.
  `Box.filings_pull` gives the identification used to
  supply annular data for constraint implantation.
  This includes checking chart orientation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Forge

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix DecArith RealArith
section

open _root_.Set _root_.Filter _root_.Matrix CEFE Ultra Furnace
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Normalized slice computation -/

local notation "M3" => Mat 3 3
local notation "M" => Mat 4 4
local notation "J" => M × (Fin 4 → M)
local notation "η" => eta 4

def gamma (g : M) (j : Fin 4 → M) (a b : Fin 4) : V 4 := fun i =>
  2⁻¹ * ∑ l, g⁻¹ i l * (j a b l + j b a l - j l a b)

/-- Slice variation as function of perturbation amplitude
and normalized metric jet, continued to zero amplitude. -/
def decode (z : ℝ × (J)) : M3 × M3 :=
  let g := η + z.1 • z.2.1
  (sliceMetric z.2.1, Matrix.of fun a b =>
    -bil g (sliceNormal g) (gamma g z.2.2 a.succ b.succ))

def lag (h : V 4 → M) (x : V 4) : J := (h x, fun i => pd i h x)

lemma smooth_decode {k} (j : J) : ContDiffAt ℝ k decode (0, j) := by
  let g (z : ℝ × (J)) := η + z.1 • z.2.1
  have hg : ContDiffAt ℝ k g (0, j) :=
    contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_snd.fst)
  have hs : Sliced (g (0, j)) := by simpa only [g, zero_smul, add_zero] using sliced_eta 4
  have hm : ContDiffAt ℝ k (fun z : ℝ × (J) => z.2.2) (0, j) := contDiffAt_snd.snd
  have e a b c := (contDiffAt_pi.mp hm a).matrix_elem b c
  refine contDiffAt_snd.fst.sliceMetric.prodMk (contDiffAt_matrix.mpr fun a b =>
    (hg.bil (hg.sliceNormal hs) ?_).neg)
  exact contDiffAt_pi.mpr fun i => contDiffAt_const.mul <| ContDiffAt.sum fun l _ =>
    ((hg.matrix_inv hs.det_ne).matrix_elem i l).mul (((e _ _ _).add (e _ _ _)).sub (e _ _ _))

lemma sliced_eq [SecondAPI] (s t : ℝ) (h : V 4 → M) (y : V 3) :
    Coord.sliceData (fun x => η + s • h x) t y =
      Data.euclidean y + s • decode (s, lag h (tx t y)) := by
  let x := tx t y
  let g (z) := η + s • h z
  have pdg (i) : pd i g x = s • pd i h x :=
    (by simpa only [g, pd, fderiv_const_add] using
     (pd_fun_const_smul (f := h) (x := x) (i := i) s))
  have acc (a b : Fin 3) :
    Coord.acc g (tx t) y a b = s • gamma (g x) (lag h x).2 a.succ b.succ := by
    rw [Coord.acc_tx]
    funext i
    change Coord.christ g x .. = _
    simp only [Coord.christ, pdg, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, gamma, lag]
    rw [mul_left_comm s]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rarith
  apply Prod.ext
  · change sliceMetric (η + s • h x) = 1 + s • sliceMetric (h x)
    rw [← sliceMetric_eta]; rfl
  · ext a b
    change - bil (g x) (sliceNormal (g x)) (Coord.acc g (tx t) y a b) =
       0 + s * -bil (g x) (sliceNormal (g x)) (gamma _ _ _ _)
    rw [acc, bil_smul_right, mul_neg, zero_add]; rfl

lemma decode_zero (j : J) (a b : Fin 3) :
    (decode (0, j)).2 a b =
     -2⁻¹ * (j.2 a.succ b.succ 0 + j.2 b.succ a.succ 0 - j.2 0 a.succ b.succ) := by
  have h (v : V 4) : bil η (sliceNormal η) v = -v 0 := by
    rw [sliceNormal_eta, bil_single_left]
    simp [mulVec, dotProduct, eta_apply]
  simp [decode, h, gamma, inv_eta, eta_apply]
  rarith

/-! ## Derivatives of the tail -/

lemma cd_tail {k} {z : V 4 × V 4} (h : rad (sp z.2) ≠ 0) :
    ContDiffAt ℝ k (fun z : V 4 × V 4 => tailVar z.1 z.2) z := by
  have ne : sp z.2 ≠ 0 := fun e => h (by rw [e, rad_zero])
  have x : ContDiffAt ℝ k (fun z => sp z.2) z := contDiffAt_snd.sp
  have p : ContDiffAt ℝ k Prod.fst z := contDiffAt_fst
  let Q : V 3 →L[ℝ] V 3 →L[ℝ] V 3 :=
    ((LinearMap.toContinuousLinearMap).toLinearMap.comp crossProduct).toContinuousLinearMap
  have y : ContDiffAt ℝ k (fun z => sp z.1 ⨯₃ sp z.2) z :=
    (Q.contDiff.comp_contDiffAt z p.sp).clm_apply x
  have vec {u v : V 4 × V 4 → V 4} (hu : ContDiffAt ℝ k u z) (hv : ContDiffAt ℝ k v z) :
      ContDiffAt ℝ k (fun z => vecMulVec (u z) (v z)) z :=
    contDiffAt_matrix.mpr fun i j => (contDiffAt_pi.mp hu i).mul (contDiffAt_pi.mp hv j)
  have r := (contDiffAt_rad ne).comp z x
  have u := (contDiffAt_const (c := 1)).tx ((r.inv h).neg.smul x)
  have v := (contDiffAt_const (c := 0)).tx y
  exact (((contDiffAt_pi.mp p 0).div r h).smul (vec u u)).add
    (((r.inv h).pow 3).smul ((vec u v).add (vec v u)))

section

variable (p : V 4) (t : ℝ) {y : V 3} (h : rad y ≠ 0)
include h

lemma diff_tail :
    DifferentiableAt ℝ (tailVar p) (tx t y) := by
  refine ContDiffAt.differentiableAt (n := 1) ?_ (by decide)
  exact (cd_tail (z := (p, tx t y)) (by simpa using h)).comp _ (contDiffAt_const.prodMk contDiffAt_id)

lemma time_tail :
    pd 0 (tailVar p) (tx t y) = 0 := by
  let f (v : V 3) := tailVar p (tx t v)
  have e : tailVar p = f ∘ sp := by
    funext x; simp [tailVar, f]
  have d : DifferentiableAt ℝ f (sp (tx t y)) := by
    rw [sp_tx]
    exact (diff_tail p t h).comp _ ((differentiableAt_const _).tx differentiableAt_id)
  have z : sp (Pi.single (0 : Fin 4) 1) = 0 := by
    funext i; simp [sp]
  rw [e, pd_comp d (contDiff_sp.contDiffAt.differentiableAt (n := 1) (by decide)),
      pd_sp, z, map_zero]

lemma shift (i j : Fin 3) :
    pd i.succ (tailVar p) (tx t y) j.succ 0 =
      -p 0 / rad y ^ 2 * ((1 : M3) i j - 2 * dir y i * dir y j)
      - 3 / rad y ^ 4 * dir y i * (sp p ⨯₃ y) j
      + (rad y)⁻¹ ^ 3 * (sp p ⨯₃ Pi.single i 1) j := by
  let a : V 3 →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let b := a.comp (crossProduct (sp p)).toContinuousLinearMap
  rw [← pd_tx_right (diff_tail p t h), ← pd_matrix_elem]
  swap
  · exact (diff_tail p t h).comp _ ((differentiableAt_const _).tx differentiableAt_id)
  have ne : y ≠ 0 := fun e => h (by rw [e, rad_zero])
  have r := (hasDerivAt_inv h).comp_hasFDerivAt y
     ((contDiffAt_rad (k := 1) ne).differentiableAt (by decide)).hasFDerivAt
  have d := ((((r.pow 2).const_mul (-p 0)).mul a.hasFDerivAt).add
     ((r.pow 3).mul b.hasFDerivAt))
  have e (v) : tailVar p (tx t v) j.succ 0 =
    -p 0 * (rad v)⁻¹ ^ 2 * a v + (rad v)⁻¹ ^ 3 * b v := by
    change _ = _ * v j + _ * (sp p ⨯₃ v) j
    simp [tailVar, vecMulVec]; ring
  have d' := d.congr_of_eventuallyEq (f₁ := fun v => tailVar p (tx t v) j.succ 0)
    (.of_forall e)
  rw [pd, d'.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    Function.comp_apply, smul_eq_mul, fderiv_rad ne, dotProduct_single]
  have aij : a (Pi.single i 1) = (1 : M3) i j := by
    change (Pi.single i 1 : V 3) j = _
    simp only [Pi.single_apply, one_apply, eq_comm]
  have bv (v) : b v = (sp p ⨯₃ v) j := rfl
  rw [aij, bv, bv, show a y = y j from rfl]
  simp only [dir, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  simp only [div_eq_mul_inv, ← inv_pow, Nat.reduceSub, Nat.cast_ofNat]; rarith

lemma decode_tail :
    decode (0, lag (tailVar p) (tx t y)) = tail p y := by
  apply Prod.ext
  · ext i j
    simp [decode, lag, sliceMetric, Furnace.tail, tailVar, dir, vecMulVec]
    simp only [div_eq_mul_inv, ← inv_pow]
    rarith
  ext i j
  have skew : (sp p ⨯₃ Pi.single j 1) i =
    -(sp p ⨯₃ Pi.single i 1) j := by
    have e := dot_cross_self (sp p) (Pi.single i 1 + Pi.single j 1)
    rw [map_add, add_dotProduct, dotProduct_add, dotProduct_add, dot_cross_self,
        dot_cross_self, single_dotProduct, single_dotProduct] at e
    rarith [e]
  have ij : (1 : M3) j i = (1 : M3) i j := isSymm_one.apply _ _
  rw [decode_zero]
  simp only [lag, time_tail p t h, shift p t h, Furnace.tail, Matrix.zero_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, vecMulVec, of_apply]
  rw [skew, ij]
  simp only [div_eq_mul_inv, ← inv_pow]; darith
end

/-! ## The annulus -/

section

structure Box where
  D : Deck
  good : D.Good
  U : ℝ
  span : D.Span U

namespace Box

variable (K : Box)

def a := K.D.cap - 9 * K.U
def b := K.D.cap - 8 * K.U
def c := K.D.cap - 6.2 * K.U

def lamp := K.D.sector (9.99 * K.U)
def wire := K.D.late (5.2 * K.U)

def face (g : V 4 → Mat 4 4) :=
  Coord.pullback K.D.unNative (K.D.fromEnd g)

/-- Native slice data of a rectangle. -/
def filings (g : V 4 → Mat 4 4) :=
  Coord.sliceData (K.face g) K.D.cap

def native (y : V 3) := tx K.D.cap y

theorem pos : 0 < K.U := K.span.1

theorem small : K.U < 0.001 := by
  darith [K.span.2, K.good.delta.2]

theorem inner : 1.5 < K.a := by
  unfold a Deck.cap; darith [K.small, K.good.delta.2]

theorem ab : K.a < K.b := by unfold a b; rarith [K.pos]
theorem bc : K.b < K.c := by unfold b c; darith [K.pos]
theorem outer : K.c < 2 := by unfold c Deck.cap; darith [K.pos, K.good.delta.1]

variable [SlabAPI]

lemma geom : K.D.Geometry := K.good.geometry

lemma phase {x : V 3} :
    -4 < K.D.cap - rad (K.D.floor x) ∧ K.D.phase (tx 0 x) = label (K.D.cap - rad (K.D.floor x)) := by
  have p : 0 < K.D.p (tx 0 x) := by
    unfold Deck.p R
    rarith [(K.geom.ground.above x).1, rad_nonneg (sp (tx 0 x))]
  rw [← K.geom.ground.ret]
  exact ⟨(K.geom.label_ret p).1, (K.geom.label_ret p).2.symm⟩

lemma unnative {y : V 3} (h : rad y < 3) :
    K.D.floor (K.D.unFloor y) = y ∧
      K.D.unNative (K.native y) = tx 0 (K.D.unFloor y) :=
  K.geom.ground.unFloor_eq (by unfold Deck.cap; darith [h, K.good.delta.2])

omit [SlabAPI] in
lemma jac_chart {n} {f g : V n → V n} {x} (h : ChartAt f g x) :
    jacmat g (f x) * jacmat f x = 1 := by
  rw [← jacmat_comp (h.cd_inv.differentiableAt (by decide))
      (h.cd.differentiableAt (by decide)), h.left.jacmat_eq, jacmat_id]

omit [SlabAPI] in
lemma mirror {n} {f g : V n → V n} {x} (h : ChartAt f g x) :
    ChartAt g f (f x) where
  cd := h.cd_inv
  cd_inv := by rw [h.eq]; exact h.cd
  left := h.right
  right := by rw [h.eq]; exact h.left
  det := by
    have t := congrArg Matrix.det (jac_chart h)
    intro e
    simp only [det_mul, e, zero_mul, det_one, zero_ne_one] at t

lemma chart {y : V 3} (h : rad y < 3) :
    ChartAt K.D.unFloor K.D.floor y := by
  rw [← (K.unnative h).1]
  exact mirror (K.geom.ground.chart _)

lemma chartFour {y : V 3} (h : rad y < 3) :
    ChartAt K.D.unNative K.D.native (K.native y) := by
  let x := K.D.unFloor y
  have e : K.D.native (tx 0 x) = K.native y := by
    rw [K.geom.ground.floor_eq, (K.unnative h).1]; rfl
  rw [← e]
  exact mirror (K.geom.native (K.geom.ground.above x).2.ne')

/-- Native domain for extracting filings. -/
def area (K : Box) : Set (V 3) := {y |
    K.D.cap - rad y ∈ Ioo (6.1 * K.U) (9.99 * K.U)}

omit [SlabAPI] in
lemma open_area : IsOpen K.area :=
  isOpen_Ioo.preimage (continuous_const.sub continuous_rad)

omit [SlabAPI] in
lemma area_ring : Furnace.ring K.a K.c ⊆ K.area := by
  rintro y ⟨(lo : K.D.cap - 9 * K.U ≤ rad y), (hi : rad y ≤ K.D.cap - 6.2 * K.U)⟩
  exact ⟨by darith [hi, K.pos], by darith [lo, K.pos]⟩

omit [SlabAPI] in
lemma slim {y} (h : y ∈ K.area) : 0 < rad y ∧ rad y < 3 := by
  rcases h with ⟨l, r⟩
  unfold Deck.cap at l r
  constructor <;> darith [l, r, K.small, K.pos, K.good.delta.1, K.good.delta.2]

lemma area_mem {y} (h : y ∈ K.area) :
    tx 0 (K.D.unFloor y) ∈ K.lamp ∩ K.D.late (6.1 * K.U) ∧
    tx 0 (K.D.unFloor y) ∈ K.wire := by
  have slim := K.slim h
  rcases h with ⟨l, r⟩
  have up := K.pos
  have s : tx 0 (K.D.unFloor y) ∈ slab := by
    constructor
    · rw [tx_zero]; norm_num
    · rw [R, sp_tx]
      exact le_trans (K.geom.ground.unFloor_small (by darith [l, up])).le (by norm_num)
  obtain ⟨u, v⟩ := K.phase (x := K.D.unFloor y)
  rw [(K.unnative slim.2).1] at u v
  refine ⟨⟨⟨s, ?_⟩, ⟨s, ?_⟩⟩, ⟨s, ?_⟩⟩
  · rw [v]
    exact (SlabAPI.mono_label u (u.trans r) r).le
  · rw [v]
    exact (SlabAPI.mono_label (mem_Ioi.mpr (by darith [l, up])) u l).le
  · rw [v]
    exact (SlabAPI.mono_label (mem_Ioi.mpr (by darith [l, up])) u (by darith [l, up])).le

end Box

def oil (eps : ℝ) := eps ^ (2.1 : ℝ)

/-- Constant metric in filings calculation. -/
theorem euclidean [SecondAPI] (t : ℝ) :
    Coord.sliceData (fun _ => eta 4) t = Data.euclidean := by
  funext y
  simpa only [zero_smul, add_zero] using sliced_eq 0 t 0 y

end

namespace Box

variable (K : Box) [SlabAPI]

lemma ground_native {x : V 3} :
    ∀ᶠ z in 𝓝 (K.D.native (tx 0 x)),
      0 < K.D.omg (K.D.unNative z) ∧
      ∀ g, Coord.pullback K.D.unNative (K.D.fromNative g) z = g z := by
  have ho := (K.geom.ground.above x).2
  have c := Box.mirror (K.geom.native ho.ne')
  have e := (K.geom.native ho.ne').eq
  have t := c.cd.continuousAt.tendsto
  rw [e] at t
  filter_upwards [
    t.eventually (K.geom.cd_omg.continuous.continuousAt.eventually (lt_mem_nhds ho)),
    t.eventually (K.geom.ground.defining x),
    c.left,
    c.left.eventuallyEq_nhds,
    ((c.cd.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide))).eventually (by decide)
  ] with z hz hd el el' hu
  refine ⟨hz, fun g => ?_⟩
  have n := K.geom.native hz.ne'
  have j := jacmat_comp (n.cd.differentiableAt (by decide)) (hu.differentiableAt (by decide))
  rw [el'.jacmat_eq, jacmat_id] at j
  dsimp only [id, Function.comp_apply] at el hd
  rw [Coord.pullback, Deck.fromNative, hd, one_pow, one_smul,
      Coord.pullback, ← pull_mul, ← j, pull_one, el]

theorem flat_native (x) :
    Coord.pullback K.D.unNative K.D.flat =ᶠ[𝓝 (K.D.native (tx 0 x))] fun _ => eta 4 := by
  filter_upwards [K.ground_native] with z h
  rw [Coord.pullback, ← K.geom.model.native_flat h.1.ne']
  exact h.2 _

def delta (eps : ℝ) (g : V 4 → M) : V 4 → M :=
  fun z => (oil eps)⁻¹ • (K.face g z - η)

def error (p : Tap) (eps : ℝ) (g : V 4 → M) : V 4 → M :=
  (oil eps)⁻¹ • (K.D.fromEnd g - K.D.flat - oil eps • K.D.fromNative (tailVar p.val))

lemma delta_eq {y : V 3} (hy : rad y < 3) (p : Tap) {eps : ℝ} (he : oil eps ≠ 0) (g) :
    K.delta eps g =ᶠ[𝓝 (K.native y)] fun z =>
     Coord.pullback K.D.unNative (K.error p eps g) z + tailVar p.val z := by
  have e : K.D.native (tx 0 (K.D.unFloor y)) = K.native y := by
    rw [K.geom.ground.floor_eq, (K.unnative hy).1]; rfl
  rw [← e]
  filter_upwards [K.ground_native, K.flat_native _] with z h f
  have e' := h.2 (tailVar p.val)
  rw [Coord.pullback] at f e'
  rw [Coord.pullback, error, Pi.smul_apply, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply,
     smul_pull, sub_pull, sub_pull, smul_pull, f, e', smul_sub,
     inv_smul_smul₀ he, sub_add_cancel]
  rfl

end Box

section
open Ultra.NearJet.Extensions

variable {K : Box} {eps : Hy ℝ} {g : Hy (Tap → V 4 → M)} (h : Cloth K.D K.U eps g)

/-! ## From tail estimates to jet limits -/

include h

lemma oil_pos : Ev (0 < oil eps) :=
  h.pos.mono fun he => Real.rpow_pos_of_pos he _

lemma eps_pow (r : ℝ) (hr : 0 < r) : eps ^ r ≺ 1 := by
  refine near_zero_iff.mp ?_
  simpa only [Real.zero_rpow hr.ne'] using
     (near_zero_iff.mpr h.tiny).map_nhds
       (Real.continuousAt_rpow_const _ _ (.inr hr.le))

lemma oil_tiny : oil eps ≺ 1 := eps_pow h _ (by norm_num)

lemma ratio : (oil eps)⁻¹ * eps ^ (2.2 : ℝ) ≺ 1 := by
  refine Bound.trans_strict (.of_ev_eq ?_) (eps_pow h (2.2 - 2.1) (by norm_num))
  filter_upwards [h.pos] with _ he
  rw [oil, Real.rpow_sub he, div_eq_mul_inv, mul_comm]

lemma error_near {x : Hy (V 4)}
    (hx : Ev (x ∈ K.lamp ∩ K.wire ∧ x 0 = 0))
    {x₀} (nx : Near (𝓝 x₀) x) (p : Hy Tap) (n : ℕ) :
    NearJet n (K.error p eps (g p)) (fun _ => 0) x x₀ := by
  have j := (h.tail p hx n).const_smul (.refl (oil eps)⁻¹)
  exact .of_jnorm nx j.cd (near_zero_iff.mpr
    ((Budget.bound_base.mp j.bound).trans_strict (ratio h)))

variable [SlabAPI] {p₀ : V 4} {p : Hy Tap} {y₀ : V 3} {y : Hy (V 3)}
  (hy : Ev (y ∈ K.area)) (hy₀ : y₀ ∈ K.area)
  (hp : Near (𝓝 p₀) p.val) (ny : Near (𝓝 y₀) y)
include hy hy₀ hp ny

lemma delta_near (n : ℕ) :
    NearJet n (K.delta eps (g p)) (tailVar p₀) (K.native y) (K.native y₀) := by
  have hz : Near (𝓝 (K.native y₀)) (K.native y) :=
    ny.map_nhds (continuousAt_const.tx continuousAt_id)
  have chart := K.chartFour (K.slim hy₀).2
  have u := (chart.cd.of_le (show (n : ℕ∞ω) ≤ ∞ by norm_cast; simp)).nearJet hz
  have ex : Ev (K.D.unNative (K.native y) ∈ K.lamp ∩ K.wire ∧ K.D.unNative (K.native y) 0 = 0) := by
    filter_upwards [hy] with _ t
    rw [(K.unnative (K.slim t).2).2]
    exact ⟨⟨(K.area_mem t).1.1, (K.area_mem t).2⟩, tx_zero ..⟩
  have err := u.andThen (error_near h ex u.near p n)
  have e := (err.prodMk
      ((chart.cd.jacmat (show (n : ℕ∞ω) + 1 ≤ ∞ by norm_cast; simp)).nearJet hz)).post
        (contDiffAt_fst.pull contDiffAt_snd)
  have t := ((NearJet.const (n := n) hp hz).prodMk (.id hz)).post
     (cd_tail (by simpa [Box.native] using (K.slim hy₀).1.ne'))
  refine (e.add t).congr ?_ ?_
  · filter_upwards [hy, oil_pos h] with _ s r
    exact (K.delta_eq (K.slim s).2 p r.ne' _).symm
  · exact .of_forall fun _ => by simp [zero_pull]

lemma data_near [SecondAPI] (n : ℕ) :
    NearJet n ((oil eps)⁻¹ • (K.filings (g p) - Data.euclidean)) (Furnace.tail p₀) y y₀ := by
  have d := delta_near h hy hy₀ hp ny (n + 1)
  have dj : NearJet n (lag (K.delta eps (g p))) (lag (tailVar p₀)) (K.native y) (K.native y₀) :=
    (d.of_le (by omega)).prodMk (.pi d.point fun i => d.pd i le_rfl)
  have t : NearJet n K.native K.native y y₀ :=
    (contDiffAt_const.tx contDiffAt_id).nearJet ny
  have s := ((NearJet.const (near_zero_iff.mpr (oil_tiny h)) ny).prodMk
     (t.andThen dj)).post (smooth_decode _)
  refine s.congr ?_ ?_
  · filter_upwards [oil_pos h] with _ o
    refine .of_forall fun w => ?_
    dsimp only [Pi.smul_apply, Pi.sub_apply]
    let f := K.delta eps (g p)
    have e : K.face (g p) = fun x => η + oil eps • f x := by
      funext x; simp [f, Box.delta, smul_inv_smul₀ o.ne']
    rw [Box.filings, e, sliced_eq, add_sub_cancel_left, inv_smul_smul₀ o.ne']
    rfl
  · filter_upwards [K.open_area.mem_nhds hy₀] with w s
    exact decode_tail _ _ (K.slim s).1.ne'
end

lemma compact_ring (K : Box) : IsCompact (Furnace.ring K.a K.c) :=
  (isCompact_rad_le K.c).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) fun _ h => h.2

section

variable [SlabAPI] [SecondAPI]
  {K : Box} {eps : Hy ℝ} {g : Hy (Tap → V 4 → M)} (h : Cloth K.D K.U eps g)
include h

lemma filings_lead {p₀ : V 4} {p : Hy Tap} {y₀ : V 3} {y : Hy (V 3)}
    (hy : Ev (y ∈ Furnace.ring K.a K.c))
    (hp : Near (𝓝 p₀) p.val) (ny : Near (𝓝 y₀) y) :
    Near (𝓝 (Furnace.tail p₀ y₀))
      ((oil eps)⁻¹ • (K.filings (g p) y - Data.euclidean y)) :=
  (data_near h (hy.mono fun z => K.area_ring z)
    (K.area_ring (ny.closed (compact_ring K).isClosed hy)) hp ny 0).near

lemma filings_close (p : Hy Tap) (y : Hy (V 3))
    (hy : Ev (y ∈ Furnace.ring K.a K.c)) :
    AllJetAt .base (oil eps) (K.filings (g p) - Data.euclidean) y := by
  intro n
  obtain ⟨y₀, s, ny⟩ := (compact_ring K).exists_near hy
  obtain ⟨p₀, hp⟩ := exists_near_of_compactSpace p
  have d := data_near h (hy.mono fun z => K.area_ring z) (K.area_ring s)
    (hp.map_nhds continuous_subtype_val.continuousAt) ny n
  let v : Hy Data := (oil eps)⁻¹ • (K.filings (g p) - Data.euclidean)
  obtain ⟨C, _, hc⟩ := d.jnorm.bounded
  have j : JetAt .base n 1 v y :=
    ⟨d.cd, Budget.bound_base.mpr (bound_one_iff.mpr ⟨C, hc.mono fun z => z.le⟩)⟩
  have b := j.const_smul (.refl (oil eps))
  simp only [mul_one] at b
  refine b.congr ?_
  filter_upwards [oil_pos h] with _ s
  exact .of_forall fun _ => (smul_inv_smul₀ s.ne' _).symm

end

/-! ## Horizontality -/

lemma positive_normal {g J' : M} {r : ℝ} (h : Sliced g) (d : J'.det ≠ 0)
    (e : ∀ v, (J' *ᵥ v) 0 = r * v 0) (p : 0 < r) :
    J' *ᵥ sliceNormal (pull g J') = sliceNormal g := by
  have a := h.pull_of_zero d (fun v t => by rw [e, t, mul_zero])
  have u := a.sliceNormal_unit
  rw [bil_pull] at u
  apply h.sliceNormal_unique ⟨by rw [u]; norm_num,
    (e _).symm ▸ mul_pos p a.sliceNormal_time.2⟩ u
  intro w hw
  have l : (J'⁻¹ *ᵥ w) 0 = 0 := by
    have t := e (J'⁻¹ *ᵥ w)
    rw [mulVec_inv_mulVec₀ d, hw] at t
    exact (mul_eq_zero.mp t.symm).resolve_left p.ne'
  rw [← mulVec_inv_mulVec₀ d w, ← bil_pull, a.bil_sliceNormal, l, mul_zero]

lemma base_orth {g : M} (h : Sliced g) :
    (sliceIncl 3)ᵀ *ᵥ (g *ᵥ sliceNormal g) = 0 := by
  rw [h.lower_sliceNormal, mulVec_smul, mulVec_single_one]
  funext i
  simp [sliceIncl, one_apply]

lemma horizontal [SecondAPI] {g : V 4 → M} {F : V 4 → V 4}
    {t s r : ℝ} {q : V 3 → V 3} {y : V 3}
    (c : ContDiffAt ℝ 2 F (tx t y)) (d : (jacmat F (tx t y)).det ≠ 0)
    (e : ∀ v, (jacmat F (tx t y) *ᵥ v) 0 = r * v 0) (p : 0 < r)
    (cq : ContDiffAt ℝ 2 q y)
    (eq : F ∘ tx t =ᶠ[𝓝 y] tx s ∘ q)
    (hg : Coord.IsMetricAt 1 g (tx s (q y)))
    (hs : Sliced (g (tx s (q y)))) :
    Coord.sliceData (Coord.pullback F g) t y =
      (Coord.sliceData g s).pullback q y := by
  have tx₂ (u) (v : V 3) : ContDiffAt ℝ 2 (tx u) v := contDiffAt_const.tx contDiffAt_id
  have a : F (tx t y) = tx s (q y) := eq.eq_of_nhds
  apply Prod.ext
  · have j := eq.jacmat_eq
    rw [jacmat_comp (c.differentiableAt (by decide)) ((tx₂ _ _).differentiableAt (by decide)),
      jacmat_comp ((tx₂ _ _).differentiableAt (by decide)) (cq.differentiableAt (by decide)),
      jacmat_tx_eq_sliceIncl, jacmat_tx_eq_sliceIncl] at j
    change sliceMetric (pull (g (F (tx t y))) _) =
      pull (sliceMetric (g (tx s (q y)))) _
    rw [a, ← pull_sliceIncl, ← pull_mul, j, pull_mul, pull_sliceIncl]
  change Coord.second _ _ _ (sliceNormal _) = pull (Coord.second _ _ _ _) _
  have m : Coord.IsMetricAt 1 g (F (tx t y)) := by rwa [a]
  rw [← Coord.second_postcomp m (tx₂ _ _) c d .rfl, Coord.pullback, a,
      positive_normal hs d e p, Coord.second_congr .rfl eq,
      Coord.second_precomp hg (tx₂ _ _) cq]
  rw [jacmat_tx_eq_sliceIncl]
  exact base_orth hs

namespace Box
variable (K : Box) [SlabAPI]

lemma native_pos (x : V 3) :
    0 < jacmat K.D.native (tx 0 x) 0 0 := by
  let z := tx 0 x
  let l := K.D.lapse (rad x)
  let s := K.D.T z
  let o := K.D.omg z
  have op : 0 < o := (K.geom.ground.above x).2
  have lp : 0 < l := lt_trans (by norm_num) (K.geom.lapse _).1
  have d : HasDerivAt (fun t => K.D.T (tx t x)) l 0 := by
    simp only [Deck.T, R, sp_tx, tx_zero]
    simpa only [mul_one] using (((hasDerivAt_id' (0 : ℝ)).const_mul l).const_add (K.D.bottom (rad x)))
  have r (t) : R (tx t x) = rad x := by simp [R]
  have b : HasDerivAt (fun t => K.D.omg (tx t x)) (s * l) 0 := by
    simp only [Deck.omg, r]
    have a := ((d.pow 2).sub_const (rad x ^ 2)).div_const 2
    exact a.congr_deriv (by change _ = (K.D.T (tx 0 x)) * l; ring)
  have v : HasDerivAt (fun t => K.D.native (tx t x) 0)
     ((-l * o - -s * (s * l)) / o ^ 2) 0 := by
    simp only [Deck.native, tx_zero]
    exact (d.neg.div b op.ne').sub_const 4
  have t : HasDerivAt (fun t => tx t x) (Pi.single 0 1) 0 := by
    have e : (tx 1 0 : V 4) = Pi.single 0 1 := by
      funext i; cases i using Fin.cases <;> simp
    rw [← e]; exact (hasDerivAt_id' _).tx (hasDerivAt_const _ _)
  let p : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have h : HasDerivAt (fun t => K.D.native (tx t x) 0)
      (jacmat K.D.native (tx 0 x) 0 0) 0 :=
    by
      have b : DifferentiableAt ℝ K.D.native (tx 0 x) :=
        (K.geom.native (K.geom.ground.above x).2.ne').cd.differentiableAt (by decide)
      have l' := b.hasFDerivAt.comp_hasDerivAt (f := fun t => tx t x) 0 t
      rw [jacmat_apply]
      exact p.hasFDerivAt.comp_hasDerivAt _ l'
  rw [h.unique v, show -l * o - -s * (s * l) = l * (s ^ 2 - o) by rarith]
  refine div_pos (mul_pos lp ?_) (sq_pos_of_pos op)
  have e : o = (s ^ 2 - R z ^ 2) / 2 := rfl
  rarith [op, e, sq_nonneg (R z)]

lemma native_time (x : V 3) (v : V 4) :
    (jacmat K.D.native (tx 0 x) *ᵥ v) 0 = jacmat K.D.native (tx 0 x) 0 0 * v 0 := by
  let A := jacmat K.D.native (tx 0 x)
  change (A *ᵥ v) 0 = _
  have j : A * sliceIncl 3 = sliceIncl 3 * jacmat K.D.floor x := by
    have eq : K.D.native ∘ tx 0 = tx K.D.cap ∘ K.D.floor := funext K.geom.ground.floor_eq
    have txd t y : DifferentiableAt ℝ (tx t) (y : V 3) :=
      (differentiableAt_const _).tx differentiableAt_id
    have c := K.geom.native (K.geom.ground.above x).2.ne'
    have e := jacmat_comp (c.cd.differentiableAt (by decide)) (txd _ _)
    rw [eq, jacmat_comp (txd _ _) ((K.geom.ground.chart x).cd.differentiableAt (by decide)),
        jacmat_tx_eq_sliceIncl, jacmat_tx_eq_sliceIncl] at e
    exact e.symm
  conv_lhs => rw [← prependCol_mul_sliceIncl_self A]
  rw [j, prependCol_mulVec, ← mulVec_mulVec, sliceIncl_mulVec, Pi.add_apply,
      tx_zero, add_zero, mul_comm]
  rfl

lemma unNative_time {y : V 3} (hy : rad y < 3) :
    ∃ r > 0, ∀ v, (jacmat K.D.unNative (K.native y) *ᵥ v) 0 = r * v 0 := by
  refine ⟨_, inv_pos.mpr (K.native_pos (K.D.unFloor y)), fun v => ?_⟩
  rw [eq_inv_mul_iff_mul_eq₀ (K.native_pos _).ne',
      ← native_time, mulVec_mulVec, ← (K.unnative hy).2,
      Box.jac_chart (K.chartFour hy), one_mulVec]

lemma unNative_slice [SecondAPI] {g} {y : V 3} (hy : rad y < 3)
    (hg : Coord.IsMetricAt 1 g (tx 0 (K.D.unFloor y)))
    (hs : Sliced (g (tx 0 (K.D.unFloor y)))) :
    Coord.sliceData (Coord.pullback K.D.unNative g) K.D.cap y =
      (Coord.sliceData g 0).pullback K.D.unFloor y := by
  have c := K.chartFour hy
  obtain ⟨r, p, e⟩ := K.unNative_time hy
  exact horizontal (c.cd.of_le (by decide)) c.det e p
    ((K.chart hy).cd.of_le (by decide))
    ((continuous_rad.continuousAt.eventually (gt_mem_nhds hy)).mono fun _ h => (K.unnative h).2)
    hg hs
end Box

/-! ## At the ground

A lifted slice, through points on the ground, can be read canonically.
-/

section

def stamp (c : Cartan.Cap) : Data := selector (cutSp (makeVac c) 0)

def Ground (c : Cartan.Cap) (x : V 3) : Prop :=
  ∀ᶠ z in 𝓝 (tx 0 x), TrueAt 0 (makeVac c) z ∧ Made (makeVac c) c z ∧ c.Ω z = 1

namespace Ground

variable {c : Cartan.Cap} {x : V 3} (h : Ground c x)
include h

lemma eventually : ∀ᶠ y in 𝓝 x, Ground c y :=
  (continuousAt_const.tx continuousAt_id).eventually (Eventually.eventually_nhds h)

lemma here : TrueAt 0 (makeVac c) (tx 0 x) :=
  (Eventually.self_of_nhds h).1

lemma omega : (makeVac c (tx 0 x)).I.Ω = 1 :=
  have t := Eventually.self_of_nhds h
  t.2.1.omega.trans t.2.2

lemma slicing : ∀ᶠ z in 𝓝 (tx 0 x), Sliced (c.g z) := by
  filter_upwards [h] with z t
  rw [← t.2.1.metric]; exact t.1.thread.sliced

lemma sliced : Sliced (c.g (tx 0 x)) := h.slicing.self_of_nhds

lemma metric : Coord.IsMetricAt 1 c.g (tx 0 x) where
  contDiffAt := ((cd_rawmetric h.here.cd).of_le (by decide)).congr_of_eventuallyEq
    (Eventually.mono h fun _ t => t.2.1.metric.symm)
  eventually_isSymm := h.slicing.mono fun _ t => t.isSymm
  det_ne := h.sliced.det_ne

lemma n_zero : (makeVac c (tx 0 x)).I.n = 0 := by
  have e : c.Ω =ᶠ[𝓝 (tx 0 x)] fun _ => 1 := Eventually.mono h fun _ t => t.2.2
  have d : Coord.gradUp c.g c.Ω (tx 0 x) = 0 := by
    simp [Coord.gradUp, pd, e.fderiv_eq]
    exact mulVec_zero _
  funext i
  have v := congrFun (make_I c (fun z => sliceCoframe (c.g z)) 0 (tx 0 x)) i.succ.succ
  rw [Tcr.vec, tx_succ, tx_succ, Cartan.buildI, d, Cartan.buildISlot] at v
  have ne : i.succ.succ ≠ 1 := by fin_cases i <;> decide
  simpa [Cartan.X, Cartan.Y₀, makeVac, Cartan.evalOne_zero, Pi.single_apply, ne] using v

lemma cut_cd : ContDiffAt ℝ ∞ (cutSp (makeVac c) 0) x := cd_cutSp h.here.cd

lemma cut : PhysicalCut (makeVac c) 0 0 x where
  cd := h.here.cd.of_le (by decide)
  time := h.here.thread.toTimeFrame
  nonzero := by rw [h.omega]; exact one_ne_zero
  exact := h.eventually.mono fun _ t => ⟨_, t.here.exact⟩

lemma inside : (cutSp (makeVac c) 0 x).Inside := h.cut.sol.inside

variable [InitialAPI]

lemma canonical : CanonicalSp (cutSp (makeVac c) 0 x) := by
  have f := Cartan.Framed.slice h.metric.contDiffAt h.slicing
  have a := make_cof (c := c) (m := fun z => sliceCoframe (c.g z)) (x := tx 0 x) f.det 0
  have b := make_lam (c := c) f 0
  exact canonical_of_cof h.sliced a fun i => b i.succ

lemma read :
    cutSp (makeVac c) 0 x = adm 0 (stamp c) x :=
  eq_adm h.cut.sol (h.eventually.mono fun _ t => t.canonical)
    (h.eventually.mono fun _ t => ⟨t.omega, t.n_zero⟩)

lemma cd : ContDiffAt ℝ ∞ (stamp c) x :=
  (cd_selector (k := ∞) (h.cut_cd.of_le (by simp)) h.inside).cd

lemma vac : (stamp c).VacAtΛ 0 x := by
  have e : ExactSp (cutSp (makeVac c) 0) 0 x 0 :=
     h.here.exact.cut (h.here.cd.differentiableAt (by decide))
  simpa only [stamp, mul_zero] using
    (selector_charge h.cut.sol (h.cut_cd.of_le (by decide)) e).2.mpr rfl

omit h in
lemma even (hm : Ground c (-x))
    (he : twist (makeVac c) =ᶠ[𝓝 (tx 0 x)] makeVac c) :
    stamp c (-x) = stamp c x := by
  rw [stamp, ← selector_parity (hm.cut_cd.differentiableAt (by decide)) hm.inside]
  apply selector_congr
  filter_upwards [(continuousAt_const.tx continuousAt_id).eventually he] with y t
  dsimp only [id] at t
  rw [← cutSp_twist, cutSp, cutSp, t]

lemma slice [SecondAPI] :
    stamp c x = Coord.sliceData c.g 0 x := by
  rw [stamp, h.cut.data.eq_of_nhds]
  apply Coord.sliceData_congr
  filter_upwards [h] with z hz
  change ((makeVac c z).I.Ω)⁻¹ ^ 2 • (makeVac c z).metric = _
  rw [hz.2.1.omega, hz.2.2, inv_one, one_pow, one_smul, hz.2.1.metric]

end Ground

namespace Box

variable (K : Box) [SlabAPI]

lemma ground_rect {g} (hg : Hung K.lamp (K.D.rectCap g)) {x}
    (hx : tx 0 x ∈ K.lamp) : Ground (K.D.rectCap g) x := by
  filter_upwards [Eventually.filter_mono (nhds_le_nhdsSet hx) hg.solves,
    Eventually.filter_mono (nhds_le_nhdsSet hx) hg.made,
    K.geom.ground.defining x] with _ a b c
  exact ⟨a, b, c⟩

lemma ground_mink (hg : Hung slab K.D.minkCap) {x} (hx : x ∈ foot) :
    Ground K.D.minkCap x := by
  have hx₁ : tx 0 x ∈ slab :=
    ⟨by rw [tx_zero]; norm_num, by rw [R, sp_tx]; exact hx⟩
  filter_upwards [Eventually.filter_mono (nhds_le_nhdsSet hx₁) hg.solves,
    Eventually.filter_mono (nhds_le_nhdsSet hx₁) hg.made,
    K.geom.ground.defining x] with _ a b c
  exact ⟨a, b, c⟩

omit [SlabAPI] in
lemma pull_congr {d e : Data} (q : V 3 → V 3) (x) (he : d (q x) = e (q x)) :
    d.pullback q x = e.pullback q x := by
  simp only [Data.pullback, Coord.pullback, Data.h, Data.k, he]

lemma pull_pull (d : Data) (x) :
    (d.pullback K.D.unFloor).pullback K.D.floor x = d x := by
  have c := K.geom.ground.chart x
  simp only [Data.pullback, Coord.pullback, Data.h, Data.k, ← pull_mul, jac_chart c, pull_one, c.eq]

variable [SecondAPI] [InitialAPI]

/-- Exact identification used on the annulus. -/
lemma filings_pull {g} (hg : Hung K.lamp (K.D.rectCap g)) {y}
    (hy : y ∈ K.area) :
    K.filings g y = (stamp (K.D.rectCap g)).pullback K.D.unFloor y := by
  have s := K.ground_rect hg (K.area_mem hy).1.1
  exact (K.unNative_slice (K.slim hy).2 s.metric s.sliced).trans
    (pull_congr _ _ s.slice.symm)

lemma mink_pull {x} (h : Ground K.D.minkCap x) (hx : rad (K.D.floor x) < 3) :
    Data.euclidean.pullback K.D.floor x = stamp K.D.minkCap x := by
  rw [← K.pull_pull (stamp _) x]
  apply pull_congr
  have e : K.D.unFloor (K.D.floor x) = x := (K.geom.ground.chart x).eq
  have g : Ground K.D.minkCap (K.D.unFloor (K.D.floor x)) := by rwa [e]
  rw [← euclidean K.D.cap, ← pull_congr _ _ g.slice.symm,
      ← K.unNative_slice hx g.metric g.sliced]
  exact Coord.sliceData_congr (by rw [← K.geom.ground.floor_eq x]; exact (K.flat_native x).symm)

end Box

end
end

section

open _root_.Set _root_.Filter _root_.Matrix CEFE Ultra Furnace Overlay
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Box

variable (K : Box)

/-! ## Gate geometry -/

def basin : Basin where
  top := 0.25
  k := K.U / 100
  level := label (6.6 * K.U)

abbrev inside := K.basin.inside K.D
abbrev outside := K.basin.outside K.D
abbrev gate := K.basin.gate K.D

def height (x) := K.D.gate K.basin.k x - K.basin.level

lemma turn_height (x) : K.height (turn x) = K.height x := by
  unfold height; rw [Deck.gate_turn]

lemma cyl : K.basin.cyl = slab :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, h.1.2⟩⟩

lemma admissible : K.basin.Admissible where
  top := by change (0.25 : ℝ) ∈ _; constructor <;> norm_num
  k := by change K.U / 100 ∈ _; constructor <;> darith [K.pos, K.small]
  level := by
    change |label (6.6 * K.U)| ≤ _
    unfold label
    have hp : 0 < 4 + 6.6 * K.U := by darith [K.pos]
    rw [abs_le, le_sub_comm, div_le_iff₀ hp, sub_le_comm, le_div_iff₀ hp]
    constructor <;> darith [K.pos, K.small]

lemma in_iff {x} : x ∈ K.inside ↔ x ∈ slab ∧ 0 ≤ K.height x := by
  change (x ∈ K.basin.cyl ∧ _) ↔ _
  rw [K.cyl, height, sub_nonneg]

lemma out_iff {x} : x ∈ K.outside ↔ x ∈ slab ∧ K.height x ≤ 0 := by
  change (x ∈ K.basin.cyl ∧ _) ↔ _
  rw [K.cyl, height, sub_nonpos]

lemma gate_iff {x} : x ∈ K.gate ↔ x ∈ slab ∧ K.height x = 0 := by
  change (x ∈ K.basin.cyl ∧ _) ↔ _
  rw [K.cyl, height, sub_eq_zero]

lemma gate_in : K.gate ⊆ K.inside := fun _ h => ⟨h.1, h.2.ge⟩
lemma gate_out : K.gate ⊆ K.outside := fun _ h => ⟨h.1, h.2.le⟩

lemma cover {x} (h : x ∈ slab) : x ∈ K.inside ∨ x ∈ K.outside := by
  rw [K.in_iff, K.out_iff, ← and_or_left]
  exact ⟨h, le_total ..⟩

lemma in_phase {x} (hx : x ∈ K.inside) : label (6.2 * K.U) < K.D.phase x := by
  have gap : label (6.2 * K.U) + K.U / 100 * 0.29 < K.basin.level := by
    change _ < label (6.6 * K.U)
    have h₁ : 0 < 4 + 6.2 * K.U := by darith [K.pos]
    have h₂ : 0 < 4 + 6.6 * K.U := by darith [K.pos]
    unfold label
    rw [sub_add_eq_add_sub, sub_lt_comm, lt_div_iff₀ h₁, sub_sub_eq_add_sub,
      sub_mul, add_mul, div_mul_eq_mul_div 2, add_sub_right_comm, ← lt_sub_iff_add_lt', div_lt_iff₀ h₂]
    have h : (4 + 6.2 * K.U) * (4 + 6.6 * K.U) < 25 :=
       (mul_lt_mul_of_pos_right (by darith [K.small] : 4 + 6.2 * K.U < 5) h₂).trans (by darith [K.small])
    darith [K.pos, mul_lt_mul_of_pos_left h K.pos]
  have w := hx.2
  change _ ≤ K.D.phase x + K.U / 100 * R x at w
  darith [gap, w, mul_le_mul_of_nonneg_left hx.1.1.2 K.pos.le]

lemma out_phase {x} (hx : x ∈ K.outside) : K.D.phase x ≤ label (6.6 * K.U) := by
  have w := hx.2
  change K.D.phase x + K.basin.k * R x ≤ _ at w
  exact (le_add_of_nonneg_right (mul_nonneg K.admissible.k.1 (rad_nonneg _))).trans w

lemma bottom {y} : tx 0 y ∈ slab ↔ y ∈ foot := by
  norm_num [slab, R, foot]

variable [SlabAPI]

lemma continuous_height : Continuous K.height :=
  (K.geom.continuous_gate _).sub continuous_const

lemma label_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    label (a * K.U) < label (b * K.U) :=
  SlabAPI.mono_label
    (lt_of_lt_of_le (by norm_num) (mul_nonneg ha K.pos.le))
    (lt_of_lt_of_le (by norm_num) (mul_nonneg (ha.trans hab.le) K.pos.le))
    (mul_lt_mul_of_pos_right hab K.pos)

lemma out_lamp : K.outside ⊆ K.lamp := fun _ h =>
  ⟨h.1.1, (K.out_phase h).trans (K.label_mul (by norm_num) (by norm_num)).le⟩

lemma out_sector : K.D.sector (6 * K.U) ⊆ K.outside := by
  intro x h
  rcases K.cover h.1 with i | i
  · exact False.elim ((K.in_phase i).not_ge (h.2.trans (K.label_mul (by norm_num) (by norm_num)).le))
  · exact i

lemma in_radius {y} (hy : tx 0 y ∈ K.inside) :
    rad (K.D.floor y) < K.c := by
  have w := K.in_phase hy
  rw [K.phase.2] at w
  have j := (SlabAPI.mono_label.lt_iff_lt (show -4 < 6.2 * K.U by darith [K.pos]) K.phase.1).mp w
  exact lt_sub_comm.mp j

lemma gate_radius {y} (hy : tx 0 y ∈ K.gate) :
    K.b < rad (K.D.floor y) := by
  have w : K.D.phase (tx 0 y) < label (8 * K.U) :=
     lt_of_le_of_lt (K.out_phase (K.gate_out hy)) (K.label_mul (by norm_num) (by norm_num))
  rw [K.phase.2] at w
  exact sub_lt_comm.mp ((SlabAPI.mono_label.lt_iff_lt K.phase.1 (show -4 < 8 * K.U by darith [K.pos])).mp w)

lemma in_small {y} (hy : rad y ≤ 0.1) : tx 0 y ∈ K.inside := by
  have h : tx 0 y ∈ slab := bottom.mpr (hy.trans (by norm_num))
  refine ⟨K.cyl.symm ▸ h, ?_⟩
  exact ((le_abs_self _).trans K.admissible.level).trans ((show (0.029 : ℝ) ≤ 0.03 by norm_num).trans
     (K.geom.inner h (by simpa [R]) _ K.admissible.k).le)

/-! ## Pasting through -/

section
variable {E F : Type} [TopologicalSpace E]

def fuse (q : E → V 4) (f g : E → F) (x : E) :=
  if 0 ≤ K.height (q x) then f x else g x

variable {q : E → V 4} {f g : E → F} (cq : Continuous q)
  (h : f =ᶠ[𝓝ˢ (q ⁻¹' K.gate)] g)

include h cq

lemma fuse_in : K.fuse q f g =ᶠ[𝓝ˢ (q ⁻¹' K.inside)] f := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  obtain ⟨s, b⟩ := K.in_iff.mp hx
  rcases b.eq_or_lt with b | b
  · filter_upwards [eventually_nhdsSet_iff_forall.mp h x (K.gate_iff.mpr ⟨s, b.symm⟩)] with y hy
    simp [fuse, hy]
  · filter_upwards [continuousAt_const.eventually_lt (K.continuous_height.comp cq).continuousAt b]
      with y hy
    exact ite_eq_left hy.le

lemma fuse_out : K.fuse q f g =ᶠ[𝓝ˢ (q ⁻¹' K.outside)] g := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  obtain ⟨s, b⟩ := K.out_iff.mp hx
  rcases b.eq_or_lt with b | b
  · filter_upwards [eventually_nhdsSet_iff_forall.mp h x (K.gate_iff.mpr ⟨s, b⟩)] with y hy
    simp [fuse, hy]
  · filter_upwards [(K.continuous_height.comp cq).continuousAt.eventually_lt continuousAt_const b]
      with y hy
    exact ite_eq_right hy.not_ge

end

/-! ## A guide -/

def mask (x) :=
  Real.smoothTransition ((K.D.phase x - label (5.2 * K.U)) / (label (6.2 * K.U) - label (5.2 * K.U))) *
  Real.smoothTransition ((label (9.99 * K.U) - K.D.phase x) / (label (9.99 * K.U) - label (7 * K.U)))

lemma den_l : 0 < label (6.2 * K.U) - label (5.2 * K.U) :=
  sub_pos.mpr (K.label_mul (by norm_num) (by norm_num))
lemma den_r : 0 < label (9.99 * K.U) - label (7 * K.U) :=
  sub_pos.mpr (K.label_mul (by norm_num) (by norm_num))

lemma mask_case {x} (hx : x ∈ slab) :
    x ∈ K.lamp ∩ K.wire ∨ K.mask =ᶠ[𝓝 x] 0 := by
  rcases lt_or_ge (K.D.phase x) (label (5.2 * K.U)) with h | h
  · right
    filter_upwards [K.geom.continuous_phase.continuousAt.eventually_lt continuousAt_const h] with y hy
    rw [mask, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) K.den_l.le), zero_mul]; rfl
  rcases lt_or_ge (label (9.99 * K.U)) (K.D.phase x) with i | i
  · right
    filter_upwards [continuousAt_const.eventually_lt K.geom.continuous_phase.continuousAt i] with y hy
    rw [mask, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) K.den_r.le), mul_zero]; rfl
  exact .inl ⟨⟨hx, i⟩, hx, h⟩

lemma mask_gate : ∀ᶠ x in 𝓝ˢ K.gate, K.mask x = 1 := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  have upper : K.D.phase x < label (7 * K.U) :=
    lt_of_le_of_lt (K.out_phase (K.gate_out hx)) (K.label_mul (by norm_num) (by norm_num))
  filter_upwards [K.geom.continuous_phase.continuousAt.eventually_lt continuousAt_const upper,
    continuousAt_const.eventually_lt K.geom.continuous_phase.continuousAt (K.in_phase (K.gate_in hx))]
    with y a b
  rw [mask, Real.smoothTransition.one_of_one_le
     ((one_le_div K.den_l).mpr (sub_le_sub_right b.le _)), Real.smoothTransition.one_of_one_le
     ((one_le_div K.den_r).mpr (sub_le_sub_left a.le _)), mul_one]

lemma mask_cd : ∀ᶠ x in 𝓝ˢ slab, ContDiffAt ℝ ∞ K.mask x := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  rcases K.mask_case hx with ⟨h, _⟩ | e
  · have t : x ∈ K.D.early :=
      ⟨hx, h.2.trans (SlabAPI.mono_label (show -4 < 9.99 * K.U by darith [K.pos])
        (show -4 < K.D.δ / 2 by darith [K.good.delta.1]) (by darith [K.span.2, K.pos])).le⟩
    have r : Continuous R := continuous_rad.comp continuous_sp
    filter_upwards [r.continuousAt.eventually (lt_mem_nhds (K.geom.early t).radius)] with y hy
    have c := K.geom.cd_phase ((by norm_num : (0 : ℝ) < 0.12).trans hy)
    exact (Real.smoothTransition.contDiff.comp_contDiffAt _ ((c.sub contDiffAt_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp_contDiffAt _ ((contDiffAt_const.sub c).div_const _))
  · exact e.eventuallyEq_nhds.mono fun _ he => contDiffAt_const.congr_of_eventuallyEq he

omit [SlabAPI] in
lemma mask_turn (x) : K.mask (turn x) = K.mask x := by
  unfold mask
  rw [Deck.phase_turn]

def guide (g) (x) := K.D.mink x + K.mask x • (K.D.rectRaw g x - K.D.mink x)

lemma guide_gate (g) : K.guide g =ᶠ[𝓝ˢ K.gate] K.D.rectRaw g := by
  filter_upwards [K.mask_gate] with x hx
  rw [guide, hx, one_smul, add_sub_cancel]

structure Channels (g) : Prop where
  flat : Hung slab K.D.minkCap
  rect : Hung K.lamp (K.D.rectCap g)
  spacelike : ∀ x ∈ K.lamp, K.D.Spacelike K.basin.k x (K.D.rectRaw g x).metric

namespace Channels
variable {K} {g} (h : K.Channels g)
include h

lemma guide_cd : ∀ᶠ x in 𝓝ˢ slab, ContDiffAt ℝ ∞ (K.guide g) x := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  have f : ∀ᶠ y in 𝓝 x, TrueAt 0 K.D.mink y := eventually_nhdsSet_iff_forall.mp h.flat.solves x hx
  rcases K.mask_case hx with ⟨s, _⟩ | e
  · filter_upwards [eventually_nhdsSet_iff_forall.mp K.mask_cd x hx, f,
      eventually_nhdsSet_iff_forall.mp h.rect.solves x s] with y m a b
    exact a.cd.add (m.smul (b.cd.sub a.cd))
  · filter_upwards [f, e.eventuallyEq_nhds] with y a he
    refine a.cd.congr_of_eventuallyEq ?_
    filter_upwards [he] with z hz
    simp only [guide, hz, Pi.zero_apply, zero_smul, add_zero]

lemma guide_parity [InitialAPI] : twist (K.guide g) =ᶠ[𝓝ˢ slab] K.guide g := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  have f : twist K.D.mink =ᶠ[𝓝 x] K.D.mink :=
    h.flat.parity.filter_mono (nhds_le_nhdsSet hx)
  rcases K.mask_case hx with ⟨s, _⟩ | e
  · have r : twist (K.D.rectRaw g) =ᶠ[𝓝 x] K.D.rectRaw g :=
      h.rect.parity.filter_mono (nhds_le_nhdsSet s)
    filter_upwards [f, r] with y a b
    unfold twist at a b ⊢
    rw [guide, guide, mask_turn, linear_parityRaw.map_add, linear_parityRaw.map_smul, linear_parityRaw.map_sub, a, b]
  · filter_upwards [f, e] with y a b
    rw [twist, guide, guide, mask_turn, b, Pi.zero_apply, zero_smul, zero_smul, add_zero, add_zero]
    exact a

lemma fits : Fits K.D K.basin 0 (fun _ : Unit => K.guide g) where
  admissible := K.admissible
  runs := by rw [K.cyl]; exact runs_const h.guide_cd
  solves := by
    have m : 𝓝ˢ K.gate ≤ 𝓝ˢ K.lamp := nhdsSet_mono (K.gate_out.trans K.out_lamp)
    filter_upwards [h.rect.solves.filter_mono m, (K.guide_gate g).eventually_nhdsSet]
      with x a b _ using a.congr b
  spacelike x hx _ := by
    rw [(K.guide_gate g).self_of_nhdsSet hx]
    exact h.spacelike x (K.out_lamp (K.gate_out hx))

end Channels

/-! ## Guide estimates -/

section
variable {K} {eps : Hy ℝ} {g : Hy (Tap → V 4 → Mat 4 4)}
  (h : Cloth K.D K.U eps g) (p : Hy Tap)
include h

omit [SlabAPI] in
lemma channels : Ev (K.Channels (g p)) := by
  filter_upwards [h.rect, h.spacelike] with _ r s
  exact ⟨h.flat, r p, s p⟩

lemma guide_pair {x : Hy (V 4)} (hx : Ev (x ∈ slab)) (n : ℕ) :
    PairAt .base n (oil eps) (K.guide (g p)) K.D.mink x x := by
  refine .of_right ?_ (Budget.bound_base.mpr (oil_tiny h).bound) ?_
  · exact AllJetAt.of_compact SlabAPI.compact_slab
      (fun y hy => (h.flat.solves.self_of_nhdsSet y hy).cd) hx n
  simp only [guide, add_sub_cancel_left]
  rcases ev_or.mp (hx.mono K.mask_case) with s | s
  · have j := (AllJetAt.of_compact SlabAPI.compact_slab K.mask_cd.self_of_nhdsSet hx).smul (h.close p s)
    simp only [one_mul] at j
    exact j n
  · refine JetAt.zero.congr ?_
    filter_upwards [s] with _ hs
    filter_upwards [hs] with y hy
    rw [hy, Pi.zero_apply, zero_smul]

omit h in
lemma compact_foot : IsCompact foot := by
  have e : foot = sp '' slab := Set.Subset.antisymm
    (fun y hy => ⟨_, bottom.mpr hy, sp_tx ..⟩)
    (by rintro y ⟨z, hz, rfl⟩; exact hz.2)
  rw [e]
  exact SlabAPI.compact_slab.image continuous_sp

lemma cut_pair {y : Hy (V 3)} (hy : Ev (y ∈ foot)) (n : ℕ) :
    PairAt .base n (oil eps) (cutSp (K.guide (g p)) 0) (cutSp K.D.mink 0) y y :=
  ((guide_pair h p (hy.mono fun s => bottom.mpr s) n).comp
     (.refl (AllJetAt.of_compact compact_foot (fun _ _ => contDiffAt_const.tx contDiffAt_id) hy n))).map rawSpCL

end

omit [SlabAPI] in
private lemma mismatch_pair {n : ℕ} {σ : Hy ℝ} {f g : Hy (V 4 → Raw)} {x : Hy (V 4)}
    (h : PairAt .base (n + 1) σ f g x x) :
    PairAt .base n σ (mismatch 0 f) (mismatch 0 g) x x := by
  have p : PairAt .base n σ (parts f) (parts g) x x := .pi h.pd
  have q := h.of_le n.le_succ
  let k : ℝ := 2⁻¹
  let L : Probe.Errors →L[ℝ] Probe.Errors := k • .id ℝ _
  refine ((p.map Probe.slope).add ((q.bilinear Probe.duet q).map L)).congr ?_ ?_
  · filter_upwards [h.left.cd] with _ hf
    filter_upwards [hf.eventually (by simp)] with y hy
    exact Probe.mismatch_zero_κ (hy.differentiableAt (by simp))
  · filter_upwards [h.right.cd] with _ hg
    filter_upwards [hg.eventually (by simp)] with y hy
    exact Probe.mismatch_zero_κ (hy.differentiableAt (by simp))

lemma ink {K : Box} {eps : Hy ℝ} {g : Hy (Tap → V 4 → Mat 4 4)}
    (h : Cloth K.D K.U eps g) (p : Hy Tap) :
      Ink K.D K.basin (oil eps) 1 0 (fun _ : Unit => K.guide (g p)) := by
  refine ⟨K.good, oil_pos h, oil_tiny h, .of_forall le_rfl, (channels h p).mono fun s => s.fits, ?_, ?_, ?_⟩
  · intro _ x hx
    rw [K.cyl] at hx
    obtain ⟨y, hy, n⟩ := SlabAPI.compact_slab.exists_near hx
    have t : TrueAt 0 K.D.mink y := h.flat.solves.self_of_nhdsSet y hy
    have m : Near (𝓝 (K.D.mink y)) (K.guide (g p) x) := by
      refine (n.map_nhds t.cd.continuousAt).trans_dist (near_zero_iff.mpr ?_)
      simp_rw [dist_comm (K.D.mink _), dist_eq_norm]
      exact (Budget.bound_base.mp (guide_pair h p hx 0).val).trans_strict (oil_tiny h)
    exact ⟨_, t.thread, m.map_nhds (cd_rawcof (k := 0) contDiffAt_id).continuousAt⟩
  · intro _ x hx
    rw [K.cyl] at hx
    exact .of_all (fun n => (guide_pair h p hx n).left) (.refl _)
  · intro _ x hx
    have xs := hx.mono fun z => z.1.1
    refine (mismatch_pair (guide_pair h p xs _)).sub_jet.congr ?_
    filter_upwards [xs] with _ s
    filter_upwards [eventually_nhdsSet_iff_forall.mp h.flat.solves x s] with y t
    have e : mismatch 0 K.D.mink y = 0 := Prod.ext (sub_eq_zero.mpr t.exact.normEq) t.exact.eqn
    rw [e, sub_zero]

/-! ## Sewing -/

/-- Extra conditions on the cap data. -/
structure Solid (v : V 3 → RawSp) : Prop where
  omega : ∀ᶠ y in 𝓝ˢ (tx 0 ⁻¹' K.inside), (v y).I.Ω = 1
  parity : ∀ᶠ y in 𝓝ˢ foot, paritySp (v (-y)) = v y
  detects : ∃ s, IsOpen s ∧ s.Nonempty ∧ s ⊆ {y | rad y ≤ 0.1} ∧
    ∀ f, Constraint.AdjKernel 0 (selector v) f s → EqOn f 0 s

def seam (g) (u : Unit → V 4 → Raw) := K.fuse id (u ()) (K.D.rectRaw g)

def banner (eps : ℝ) (p : Tap) (g : V 4 → Mat 4 4) (u : Unit → V 4 → Raw) : Pattern where
  U := K.U
  eps := eps
  p := p.val
  rect := g
  W := K.seam g u

structure Burnish (g) (v : V 3 → RawSp) (u : Unit → V 4 → Raw) : Prop where
  supply : K.Channels g
  solid : K.Solid v
  result : End K.D K.basin 0 (fun _ => K.guide g) (fun _ => v) u

namespace Burnish

variable {K} {g v u} (h : K.Burnish g v u)
include h

lemma gate : u () =ᶠ[𝓝ˢ K.gate] K.D.rectRaw g :=
  EventuallyEq.trans (Eventually.mono (h.result.agrees.filter_mono (nhdsSet_mono K.gate_out)) (fun _ t => t ()))
    (K.guide_gate g)

lemma inner : K.seam g u =ᶠ[𝓝ˢ K.inside] u () :=
  K.fuse_in continuous_id h.gate

lemma outer : K.seam g u =ᶠ[𝓝ˢ K.outside] K.D.rectRaw g :=
  K.fuse_out continuous_id h.gate

lemma solves : ∀ᶠ x in 𝓝ˢ slab, TrueAt 0 (K.seam g u) x := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  rcases K.cover hx with i | i
  · filter_upwards [eventually_nhdsSet_iff_forall.mp h.result.solves x i,
      (h.inner.filter_mono (nhds_le_nhdsSet i)).eventuallyEq_nhds] with z t e using (t ()).congr e
  · filter_upwards [eventually_nhdsSet_iff_forall.mp h.supply.rect.solves x (K.out_lamp i),
      (h.outer.filter_mono (nhds_le_nhdsSet i)).eventuallyEq_nhds] with z t e using t.congr e

lemma bottom_in {y} (hy : tx 0 y ∈ K.inside) :
    cutSp (K.seam g u) 0 =ᶠ[𝓝 y] v := by
  have hy' : y ∈ foot := bottom.mp hy.1.1
  filter_upwards [eventually_nhdsSet_iff_forall.mp h.result.bottom y hy',
     (continuous_const.tx continuous_id).continuousAt.eventually
       (h.inner.filter_mono (nhds_le_nhdsSet hy))] with z t e
  exact (congrArg Raw.spatial e).trans (t ())

lemma bolt : Bolt (K.seam g u) where
  solves := h.solves
  omega := by
    refine eventually_nhdsSet_iff_forall.mpr fun y hy => ?_
    rcases K.cover (bottom.mpr hy) with i | i
    · filter_upwards [h.bottom_in i, eventually_nhdsSet_iff_forall.mp h.solid.omega y i] with z e t
      rw [← e] at t
      exact t
    · filter_upwards [(K.ground_rect h.supply.rect (K.out_lamp i)).eventually,
        (continuous_const.tx continuous_id).continuousAt.eventually
          (h.outer.filter_mono (nhds_le_nhdsSet i))] with z gnd e
      change K.seam g u (tx 0 z) = _ at e
      rw [e]
      exact gnd.omega
  detects := by
    obtain ⟨s, o, n, b, d⟩ := h.solid.detects
    exact ⟨s, o, n, b, fun f hf => d f (hf.congr o fun _ hx =>
      selector_congr (h.bottom_in (K.in_small (b hx))))⟩

lemma sewn : K.seam g u =ᶠ[𝓝ˢ (K.D.sector (6 * K.U))] K.D.rectRaw g :=
  h.outer.filter_mono (nhdsSet_mono K.out_sector)

lemma parity [InitialAPI] : twist (K.seam g u) =ᶠ[𝓝ˢ slab] K.seam g u := by
  have pg := h.result.parity () (by rw [K.cyl]; exact h.supply.guide_parity) h.solid.parity
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  rcases K.cover hx with i | i
  · have j : turn x ∈ K.inside := by rwa [K.in_iff, K.turn_height, turn_mem_slab, ← K.in_iff]
    filter_upwards [h.inner.filter_mono (nhds_le_nhdsSet i),
      cd_turn.continuous.continuousAt.eventually (h.inner.filter_mono (nhds_le_nhdsSet j)),
      pg.filter_mono (nhds_le_nhdsSet i.1)] with z a b c
    rw [twist, b, a]
    exact c
  · have j : turn x ∈ K.outside := by rwa [K.out_iff, K.turn_height, turn_mem_slab, ← K.out_iff]
    filter_upwards [h.outer.filter_mono (nhds_le_nhdsSet i),
      cd_turn.continuous.continuousAt.eventually (h.outer.filter_mono (nhds_le_nhdsSet j)),
      h.supply.rect.parity.filter_mono (nhds_le_nhdsSet (K.out_lamp i))] with z a b c
    rw [twist, b, a]
    exact c

lemma basic [InitialAPI] {eps} (he : eps ∈ Ioo 0 1) (p : Tap) :
    Pattern.Basic K.D (K.banner eps p g u) := by
  refine ⟨K.span, he, p.property, h.solves, h.parity, h.sewn, ?_, ?_⟩
  · filter_upwards [h.sewn, h.supply.rect.made.filter_mono
       (nhdsSet_mono (K.out_sector.trans K.out_lamp))] with x e m
    change Made (K.seam g u) _ _
    exact ⟨by rw [e]; exact m.metric, by rw [e]; exact m.omega, by rw [e]; exact m.divided⟩
  · intro x hx
    change K.D.Spacelike _ _ (K.seam g u x).metric
    rw [h.sewn.self_of_nhdsSet hx]
    exact h.supply.spacelike x (K.out_lamp (K.out_sector hx))

end Burnish

/-! ## Casting -/

section
open scoped Ultra.Grow
variable {K} {eps : Hy ℝ} {g : Hy (Tap → V 4 → Mat 4 4)}
  (h : Cloth K.D K.U eps g)
include h

omit [SlabAPI] in
lemma loss : oil eps ≺[Budget.subpow 0 (oil eps)⁻¹] eps ^ (2.08 : ℝ) := by
  have hu : Huge 0 (oil eps)⁻¹ := by
    intro x hx
    obtain ⟨c, t⟩ := std_zero_iff.mp hx
    ugrow [oil_pos h, oil_tiny h, t]
  have k := hu.one_strict
  unfold oil at *
  ugrow [h.pos, k]

variable {p : Hy Tap} {v : Hy (V 3 → RawSp)} {u : Hy (Unit → V 4 → Raw)}
  (hf : Finish K.D K.basin (oil eps) 1 0 (fun _ => K.guide (g p)) (fun _ => v) u)
include hf

omit [SlabAPI] in
lemma improvement {x : Hy (V 4)} (hx : Ev (x ∈ slab)) :
    AllJetAt .base (eps ^ (2.08 : ℝ)) (u () - K.guide (g p)) x := by
  intro n
  have t := (hf.close () x (by rw [K.cyl]; exact hx)).jet (fun _ => .refl _) (.refl _) n
  simp only [one_pow, mul_one] at t
  have e : jnorm n (u () - K.guide (g p)) x ≺[Budget.subpow 0 (oil eps)⁻¹] eps ^ (2.08 : ℝ) :=
    fun q => loss h (q.trans t.bound)
  exact ⟨t.cd, Budget.bound_base.mpr e.strict.bound⟩

lemma seam_late (hg : Ev (K.Burnish (g p) v u)) {x : Hy (V 4)}
    (hx : Ev (x ∈ K.D.late (5.5 * K.U))) :
      AllJetAt .base (eps ^ (2.08 : ℝ)) (K.seam (g p) u - K.D.mink) x := by
  intro n
  have c := Budget.bound_base.mpr (loss h).strict.bound
  have s := hx.mono fun i => i.1
  rcases ev_or.mp (s.mono K.cover) with i | i
  · refine ((improvement h hf s n).add ((guide_pair h p s n).sub_jet.mono c)).congr ?_
    filter_upwards [hg, i] with _ k j
    filter_upwards [k.inner.filter_mono (nhds_le_nhdsSet j)] with z e
    rw [Pi.sub_apply, Pi.sub_apply, e, sub_add_sub_cancel]
  · have m : Ev (x ∈ K.lamp ∩ K.wire) := by
      have l : label (5.2 * K.U) < label (5.5 * K.U) := K.label_mul (by norm_num) (by norm_num)
      filter_upwards [i, hx] with _ j t using ⟨K.out_lamp j, t.1, l.le.trans t.2⟩
    refine ((h.close p m n).mono c).congr ?_
    filter_upwards [hg, i] with _ k j
    exact (k.outer.filter_mono (nhds_le_nhdsSet j)).sub .rfl
end

lemma cast [InitialAPI] [OverlayAPI] {eps : Hy ℝ} {g : Hy (Tap → V 4 → Mat 4 4)}
    (h : Cloth K.D K.U eps g) (p : Hy Tap) (v : Hy (V 3 → RawSp))
    (hs : Ev (K.Solid v))
    (ht : Starts K.D K.basin (oil eps) 1 0 (fun _ : Unit => K.guide (g p)) (fun _ => v)) :
     ∃ b : Hy Pattern, Shroud K.D b ∧
       Ev (b.U = K.U ∧ b.eps = eps ∧ b.p = p.val ∧ b.rect = g p ∧ Bolt b.W) := by
  obtain ⟨u, hf⟩ := OverlayAPI.solve (ink h p) ht
  have hg : Ev (K.Burnish (g p) v u) := by
    filter_upwards [channels h p, hs, hf.result] with _ a b c using ⟨a, b, c⟩
  refine ⟨K.banner eps p (g p) u, ⟨?_, fun hx => seam_late h hf hg hx⟩, ?_⟩
  · filter_upwards [hg, h.pos, (near_zero_iff.mpr h.tiny).ev_lt (Near.const 1) zero_lt_one]
      with _ k s t using k.basic ⟨s, t⟩ p
  · filter_upwards [hg] with _ k using ⟨rfl, rfl, rfl, rfl, k.bolt⟩

end Box

/-! ## Bringing the annulus into the furnace -/

namespace Box

variable (K : Box)

lemma pull_even {f : V 3 → V 3} (hf : Function.Odd f) {d : Data} {x}
    (hd : d (-(f x)) = d (f x)) :
    d.pullback f (-x) = d.pullback f x := by
  have h := fderiv_comp_smul (f := f) (x := x) (-1 : ℝ)
  simp only [neg_one_smul, hf _, fderiv_fun_neg, neg_inj] at h
  have j : jacmat f (-x) = jacmat f x := by simp only [jacmat, pd, ← h]
  simp only [Data.pullback, Coord.pullback, j, hf _, Data.h, Data.k, hd]

lemma pull_sound [CurvatureAPI] {f g : V 3 → V 3} (hf : Function.Odd f)
    {d : Data} {x} (hc : ChartAt f g x) (hd : Sound d (f x))
    (hv : ∀ᶠ y in 𝓝 (f x), d.ValidAt y) :
    Sound (d.pullback f) x where
  cd := Data.contDiffAt_pullback hd.cd hc.cd
  vac := hd.vac.pullback (hd.cd.of_le (by decide)) hv (hc.cd.of_le (by decide)) hc.det
  even := pull_even hf hd.even

lemma odd_floor : Function.Odd K.D.floor := by
  intro x
  rw [Deck.floor, ← turn_tx, Deck.native_turn, sp_turn]; rfl

lemma unFloor_eq (x) :
    K.D.unFloor x = (2 / ((K.D.cap + 4) ^ 2 - rad x ^ 2)) • x := by
  simp [Deck.unFloor, Deck.unNative, R, Deck.unBase]

lemma odd_unFloor : Function.Odd K.D.unFloor := by
  intro x
  rw [unFloor_eq, unFloor_eq, rad_neg, smul_neg]

lemma area_neg {y} (hy : y ∈ K.area) : -y ∈ K.area := by
  simpa only [area, mem_ofPred, rad_neg] using hy

variable [SlabAPI] [InitialAPI] [SecondAPI]

lemma filings_sound [CurvatureAPI] {g} (hr : Hung K.lamp (K.D.rectCap g)) {y}
    (hy : y ∈ K.area) :
    Sound (K.filings g) y := by
  have b := K.ground_rect hr (K.area_mem hy).1.1
  have bn := K.ground_rect hr (K.area_mem (K.area_neg hy)).1.1
  rw [K.odd_unFloor y] at bn
  have a := pull_sound K.odd_unFloor (K.chart (K.slim hy).2)
     ⟨b.cd, b.vac, Ground.even bn (hr.parity.filter_mono
        (nhds_le_nhdsSet (K.area_mem hy).1.1))⟩
     (b.eventually.mono fun _ j => j.vac.toValidAt)
  have e := (K.open_area.eventually_mem hy).mono fun _ j => K.filings_pull hr j
  refine ⟨a.cd.congr_of_eventuallyEq e, a.vac.congr e, ?_⟩
  rw [K.filings_pull hr hy, K.filings_pull hr (K.area_neg hy), a.even]

lemma filings_runs {g : Tap → V 4 → Mat 4 4} (hr : ∀ p, Hung K.lamp (K.D.rectCap (g p)))
    (hs : Runs (fun p => K.D.rectRaw (g p)) (K.lamp ∩ K.D.late (6.1 * K.U))) :
    Runs (fun p => K.filings (g p)) (ring K.a K.c) := by
  refine eventually_nhdsSet_iff_forall.mpr fun y h =>
    (K.open_area.eventually_mem (K.area_ring h)).mono fun z hz p => ?_
  have a := hs.here (K.area_mem hz).1 p
  let v q := cutSp (K.D.rectRaw (g q)) 0
  have b : TendsCAt ∞ (𝓝 p) v (v p) (K.D.unFloor z) :=
     ((contDiffAt_const.tx contDiffAt_id).tendsCAt.andThen a).post rawSpCL.contDiff.contDiffAt
  have c : TendsCAt ∞ (𝓝 p) (fun q => parts3 (v q)) (parts3 (v p)) (K.D.unFloor z) :=
    .pi fun _ => (b.fderiv_right (by simp)).clm_apply tendsCAt_fixed
  have d := (b.prodMk c).post (cd_selectorSlot
    (K.ground_rect (hr p) (K.area_mem hz).1.1).inside _)
  have e := d.data_pullback (K.chart (K.slim hz).2).cd.tendsCAt
  refine e.congr ?_ ?_
  · filter_upwards [tendsto_snd.eventually (K.open_area.eventually_mem hz)] with w hw
    exact (K.filings_pull (hr w.1) hw).symm
  · exact (K.open_area.eventually_mem hz).mono fun _ hw => (K.filings_pull (hr p) hw).symm

lemma input [CurvatureAPI] {eps : Hy ℝ} {g : Hy (Tap → V 4 → Mat 4 4)}
    (h : Cloth K.D K.U eps g) :
    Input K.a K.b K.c (oil eps) (fun p => K.filings (g p)) where
  inner := K.inner
  ab := K.ab
  bc := K.bc
  outer := K.outer
  pos := oil_pos h
  tiny := oil_tiny h
  runs := by
    filter_upwards [h.rect, h.runs] with _ r s using K.filings_runs r s
  sound := by
    filter_upwards [h.rect] with _ r
    exact eventually_nhdsSet_iff_forall.mpr fun _ hy =>
      (K.open_area.eventually_mem (K.area_ring hy)).mono fun _ hz p => K.filings_sound (r p) hz
  close p y := filings_close h p y
  lead := filings_lead h

end Box

/-! ## Back from the furnace -/

namespace Box

variable (K : Box)

def core (d : Data) := d.pullback K.D.floor

def mold (g) (d) := K.fuse (tx 0) (adm 0 (K.core d)) (cutSp (K.guide g) 0)

structure Ore (g) (d : Data) : Prop where
  wires : K.Channels g
  sound : ∀ᶠ y in 𝓝ˢ (disk K.c), Sound d y
  pins : Pins d
  agrees : EqOn d (K.filings g) (ring K.b K.c)

variable [SlabAPI]

namespace Ore

variable {K} {g d} (h : K.Ore g d)
include h

lemma sound_core [CurvatureAPI] :
    ∀ᶠ x in 𝓝ˢ (tx 0 ⁻¹' K.inside), Sound (K.core d) x := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  have hy := eventually_nhdsSet_iff_forall.mp h.sound _ (K.in_radius hx).le
  filter_upwards [(K.geom.ground.chart x).cd.continuousAt.eventually hy.eventually_nhds] with z hz
  exact pull_sound K.odd_floor (K.geom.ground.chart z) hz.self_of_nhds
     (hz.mono fun _ i => i.vac.toValidAt)

variable [SecondAPI] [InitialAPI]

lemma core_gate {x} (hx : tx 0 x ∈ K.gate) :
    K.core d =ᶠ[𝓝 x] stamp (K.D.rectCap g) := by
  have c := continuous_rad.continuousAt.comp (K.geom.ground.chart x).cd.continuousAt
  filter_upwards [c.eventually (Ioo_mem_nhds (K.gate_radius hx) (K.in_radius (K.gate_in hx)))]
     with z hz
  have e := (h.agrees (show K.D.floor z ∈ ring K.b K.c from ⟨hz.1.le, hz.2.le⟩)).trans
    (K.filings_pull h.wires.rect (K.area_ring ⟨(K.ab.trans hz.1).le, hz.2.le⟩))
  exact (pull_congr K.D.floor z e).trans (K.pull_pull _ z)

lemma join :
    adm 0 (K.core d) =ᶠ[𝓝ˢ (tx 0 ⁻¹' K.gate)] cutSp (K.guide g) 0 := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  have a := K.ground_rect h.wires.rect (K.out_lamp (K.gate_out hx))
  filter_upwards [(h.core_gate hx).eventuallyEq_nhds, a.eventually,
    (continuous_const.tx continuous_id).continuousAt.eventually
      ((K.guide_gate g).filter_mono (nhds_le_nhdsSet hx))] with z e v w
  exact (adm_congr e _).trans (v.read.symm.trans (congrArg Raw.spatial w.symm))

lemma mold_in :
    K.mold g d =ᶠ[𝓝ˢ (tx 0 ⁻¹' K.inside)] adm 0 (K.core d) :=
  K.fuse_in (continuous_const.tx continuous_id) h.join

lemma mold_out :
    K.mold g d =ᶠ[𝓝ˢ (tx 0 ⁻¹' K.outside)] cutSp (K.guide g) 0 :=
  K.fuse_out (continuous_const.tx continuous_id) h.join

variable [CurvatureAPI]

omit [SecondAPI] [InitialAPI] in
lemma core_data :
    ∀ᶠ x in 𝓝ˢ (tx 0 ⁻¹' K.inside), DataAt 4 (K.core d) x := by
  filter_upwards [h.sound_core.eventually_nhdsSet] with x hx
  exact ⟨hx.self_of_nhds.cd.of_le (by decide), hx.mono fun _ i => i.vac.toValidAt⟩

lemma selector_in :
    selector (K.mold g d) =ᶠ[𝓝ˢ (tx 0 ⁻¹' K.inside)] K.core d := by
  filter_upwards [h.core_data, h.mold_in.eventually_nhdsSet] with x a b
  exact (selector_congr b).trans (selector_adm (a.of_le (by decide)) 0)

lemma mold_cd :
    ∀ᶠ x in 𝓝ˢ foot, ContDiffAt ℝ ∞ (K.mold g d) x := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  rcases K.cover (bottom.mpr hx) with i | i
  · filter_upwards [eventually_nhdsSet_iff_forall.mp h.sound_core x i,
     (h.mold_in.filter_mono (nhds_le_nhdsSet i)).eventuallyEq_nhds] with z a b
    exact (cd_adm a.cd a.vac.pos 0).congr_of_eventuallyEq b
  · filter_upwards [(continuous_const.tx continuous_id).continuousAt.eventually
      (eventually_nhdsSet_iff_forall.mp h.wires.guide_cd _ (bottom.mpr hx)),
     (h.mold_out.filter_mono (nhds_le_nhdsSet i)).eventuallyEq_nhds] with z a b
    exact (cd_cutSp a).congr_of_eventuallyEq b

lemma cut :
    Cut K.D K.basin 0 (fun _ : Unit => K.guide g) (fun _ => K.mold g d) where
  runs := runs_const h.mold_cd
  agrees := Eventually.mono h.mold_out fun _ e _ => e
  solves := by
    filter_upwards [h.core_data, h.sound_core, h.mold_in.eventually_nhdsSet] with z a b e _
    have s := exact_adm a 0
    rw [(charge_zero_iff b.vac.toValidAt 0).mpr (by rw [mul_zero]; exact b.vac)] at s
    exact s.congr (EventuallyEq.symm e)

lemma parity :
    ∀ᶠ x in 𝓝ˢ foot, paritySp (K.mold g d (-x)) = K.mold g d x := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  rcases K.cover (bottom.mpr hx) with i | i
  · have j : tx 0 (-x) ∈ K.inside := by
      rwa [← turn_tx, K.in_iff, K.turn_height, turn_mem_slab, ← K.in_iff]
    filter_upwards [h.mold_in.filter_mono (nhds_le_nhdsSet i),
      continuous_neg.continuousAt.eventually (h.mold_in.filter_mono (nhds_le_nhdsSet j)),
      continuous_neg.continuousAt.eventually (eventually_nhdsSet_iff_forall.mp h.core_data _ j),
      (eventually_nhdsSet_iff_forall.mp h.sound_core x i).eventually_nhds] with z e en a b
    rw [e, en, ← adm_parity a]
    exact adm_congr (b.mono fun _ c => c.even) _
  · have j : tx 0 (-x) ∈ K.outside := by
      rwa [← turn_tx, K.out_iff, K.turn_height, turn_mem_slab, ← K.out_iff]
    filter_upwards [h.mold_out.filter_mono (nhds_le_nhdsSet i),
      continuous_neg.continuousAt.eventually (h.mold_out.filter_mono (nhds_le_nhdsSet j)),
      (continuous_const.tx continuous_id).continuousAt.eventually
        (h.wires.guide_parity.filter_mono (nhds_le_nhdsSet (bottom.mpr hx)))] with z e en a
    rw [e, en, ← cutSp_twist]
    exact congrArg Raw.spatial a

end Ore

omit [SlabAPI] in
lemma unFloor_small {y} (hy : rad y ≤ 1) : rad (K.D.unFloor y) ≤ 0.1 := by
  have a : 5 ≤ K.D.cap + 4 := by unfold Deck.cap; darith [K.good.delta.2]
  have b : 24 ≤ (K.D.cap + 4) ^ 2 - rad y ^ 2 := by
     rarith [pow_le_pow_left₀ (by norm_num) a 2, pow_le_pow_left₀ (rad_nonneg y) hy 2]
  have p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 24) b
  rw [K.unFloor_eq, rad_smul, abs_of_pos (div_pos (by norm_num) p), div_mul_eq_mul_div, div_le_iff₀ p]
  darith [hy, b]

lemma Ore.solid {K : Box} [InitialAPI] [SecondAPI] [CurvatureAPI]
    [Constraint.Adj.PullAPI] {g d} (h : K.Ore g d) :
    K.Solid (K.mold g d) := by
  refine ⟨?_, h.parity, ?_⟩
  · filter_upwards [h.mold_in] with x e
    rw [e]
    rfl
  obtain ⟨s, o, ⟨y, hy⟩, b, ker⟩ := h.pins
  let t := K.D.floor ⁻¹' s
  have ot : IsOpen t := o.preimage (continuous_iff_continuousAt.mpr fun _ =>
     (K.geom.ground.chart _).cd.continuousAt)
  have back : LeftInvOn K.D.unFloor K.D.floor t := fun _ _ => (K.geom.ground.chart _).eq
  have r : ∀ z ∈ s, rad z < 3 := fun _ hz => lt_of_le_of_lt (b hz) (by norm_num)
  have back' : LeftInvOn K.D.floor K.D.unFloor s := fun _ hz => (K.chart (r _ hz)).eq
  have m : MapsTo K.D.unFloor s t := fun z hz => show K.D.floor (K.D.unFloor z) ∈ s by rwa [back' hz]
  have bt : ∀ x ∈ t, rad x ≤ 0.1 := by
    intro x hx
    rw [← back hx]
    exact K.unFloor_small (b hx)
  refine ⟨t, ot, ⟨_, m hy⟩, fun _ hz => bt _ hz, ?_⟩
  have val : ∀ z ∈ s, Sound d z := fun z hz => h.sound.self_of_nhdsSet z
    (le_trans (b hz) ((lt_trans (by norm_num) (K.inner.trans (K.ab.trans K.bc))).le))
  have test := Constraint.Adj.PullAPI.witness_pullback ot o (fun _ hx => hx) m back back'
    (fun x _ => ((K.geom.ground.chart x).cd.of_le (by decide)).contDiffWithinAt)
    (fun z hz => ((K.chart (r z hz)).cd.of_le (by decide)).contDiffWithinAt)
    (fun z hz => ⟨(val z hz).vac.pos, (val z hz).vac.symm⟩)
    (fun z hz => ((val z hz).cd.of_le (by decide)).contDiffWithinAt) ker
  intro f hf
  exact test f (hf.congr ot fun x hx => h.selector_in.self_of_nhdsSet (K.in_small (bt x hx)))

end Box

/-! ## Estimates for the canonical injection -/

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Twin (n : ℕ) (σ : Hy ℝ) (f : Hy (V 3 → E)) (f₀ : V 3 → E)
    (x : Hy (V 3)) (z : V 3) : Prop where
  cd : ContDiffAt ℝ ∞ f₀ z
  all : AllJetAt .base 1 f x
  pair : PairAt .base n σ f f₀ x x

namespace Twin

variable {n : ℕ} {σ : Hy ℝ} {f : Hy (V 3 → E)} {f₀ : V 3 → E} {x : Hy (V 3)} {z : V 3}

lemma of_le (h : Twin n σ f f₀ x z) {m} (hm : m ≤ n) :
    Twin m σ f f₀ x z := ⟨h.cd, h.all, h.pair.of_le hm⟩

lemma refl (hx : Near (𝓝 z) x) (h : ContDiffAt ℝ ∞ f₀ z) :
    Twin n σ f₀ f₀ x z :=
  ⟨h, .of_near h hx, .refl (AllJetAt.of_near h hx n)⟩

lemma prodMk {g : Hy (V 3 → F)} {g₀ : V 3 → F} (h : Twin n σ f f₀ x z) (k : Twin n σ g g₀ x z) :
    Twin n σ (fun y => (f y, g y)) (fun y => (f₀ y, g₀ y)) x z :=
  ⟨h.cd.prodMk k.cd, h.all.prodMk k.all, h.pair.prodMk k.pair⟩

lemma d (h : Twin (n + 1) σ f f₀ x z) :
    Twin n σ (parts3 f) (parts3 f₀) x z where
  cd := contDiffAt_pi.mpr fun _ => h.cd.pd _ (by simp)
  all := .pi fun _ => h.all.pd _
  pair := .pi h.pair.pd

lemma post (h : Twin n σ f f₀ x z) (hx : Near (𝓝 z) x) (hs : σ ≺ 1) {g : E → F}
    (hg : ContDiffAt ℝ ∞ g (f₀ z)) :
    Twin n σ (fun y => g (f y)) (fun y => g (f₀ y)) x z := by
  have ny := hx.map_nhds h.cd.continuousAt
  have ny' : Near (𝓝 (f₀ z)) (f x) := by
    refine ny.trans_dist (near_zero_iff.mpr ?_)
    simp_rw [dist_comm (f₀ _), dist_eq_norm]
    exact (Budget.bound_base.mp h.pair.val).trans_strict hs
  refine ⟨hg.comp z h.cd, h.all.comp_left (.of_near hg ny'), h.pair.comp_left ?_⟩
  exact .of_near (hg.of_le (by rw [← Nat.cast_add_one]; exact WithTop.coe_le_coe.mpr le_top)) ny' ny h.pair.val

lemma pre {q : V 3 → V 3} (h : Twin n σ f f₀ (q x) (q z))
    (hx : Near (𝓝 z) x) (hc : ContDiffAt ℝ ∞ q z) :
    Twin n σ (fun y => f (q y)) (fun y => f₀ (q y)) x z where
  cd := h.cd.comp z hc
  all := (AllJetAt.of_near hc hx).comp_left h.all
  pair := h.pair.comp (.refl (AllJetAt.of_near hc hx n))

variable {u : Hy Data} {w : Data}

lemma pullback {q : V 3 → V 3} (h : Twin n σ u w (q x) (q z))
    (hx : Near (𝓝 z) x) (hs : σ ≺ 1) (hc : ContDiffAt ℝ ∞ q z) :
    Twin n σ (u.pullback q) (w.pullback q) x z :=
  ((h.pre hx hc).prodMk (refl hx (hc.jacmat (by simp)))).post hx hs
     ((contDiffAt_fst.fst.pull contDiffAt_snd).prodMk (contDiffAt_fst.snd.pull contDiffAt_snd))

lemma inject [InitialAPI] (h : Twin (n + 1 + 1) σ u w x z)
    (hx : Near (𝓝 z) x) (hs : σ ≺ 1) (hp : (w.h z).PosDef) :
    Twin n σ (adm 0 u) (adm 0 w) x z := by
  have l := h.post hx hs contDiffAt_fst
  have m := h.post hx hs contDiffAt_snd
  have o : Twin (n + 1) σ (admA 0 u) (admA 0 w) x z :=
     ((l.of_le (Nat.le_succ _)).prodMk ((m.of_le (Nat.le_succ _)).prodMk l.d)).post hx hs
       (cd_admASlot hp _ _ 0)
  exact ((o.of_le (Nat.le_succ _)).prodMk o.d).post hx hs (cd_admFromA 0).contDiffAt

end Twin
end

namespace Box

variable [SlabAPI] [InitialAPI] {K : Box}

lemma twin_core {σ : Hy ℝ} {f d : Hy Data} (hs : σ ≺ 1) (ho : Output K.b K.c σ f d)
    {x : Hy (V 3)} (hx : Ev (tx 0 x ∈ K.inside)) {z} (nx : Near (𝓝 z) x) :
    Twin 3000 σ (adm 0 (K.core d)) (adm 0 (K.core Data.euclidean)) x z := by
  have y : Ev (K.D.floor x ∈ disk K.c) := hx.mono fun i => (K.in_radius i).le
  have t : Twin 3200 σ d Data.euclidean (K.D.floor x) (K.D.floor z) :=
    ⟨contDiffAt_const, ho.bounded _ y, .mk_same (ho.bounded _ y 3200)
       (AllJetAt.of_near contDiffAt_const (nx.map_nhds (K.geom.ground.chart z).cd.continuousAt) 3200)
       (ho.close _ y)⟩
  exact ((t.pullback nx hs (K.geom.ground.chart z).cd).of_le (by decide)).inject nx hs
     (PosDef.one.pull_of_det_ne (K.geom.ground.chart z).det)

variable [SecondAPI]

lemma core_mink (h : Hung slab K.D.minkCap) {x}
    (hx : tx 0 x ∈ K.inside) :
    cutSp K.D.mink 0 =ᶠ[𝓝 x] adm 0 (K.core Data.euclidean) := by
  have g := (K.ground_mink h (bottom.mp hx.1.1)).eventually
  have r := (K.in_radius hx).trans (K.outer.trans (show (2 : ℝ) < 3 by norm_num))
  have e : K.core Data.euclidean =ᶠ[𝓝 x] stamp K.D.minkCap := by
    filter_upwards [g, (continuous_rad.continuousAt.comp (K.geom.ground.chart x).cd.continuousAt).eventually
       (gt_mem_nhds r)] with y a b using K.mink_pull a b
  filter_upwards [g, e.eventuallyEq_nhds] with y a b
  exact a.read.trans (adm_congr b.symm 0)

section

variable {eps : Hy ℝ} {g : Hy (Tap → V 4 → Mat 4 4)} {p : Hy Tap} {d : Hy Data}
  (h : Cloth K.D K.U eps g)
  (ho : Output K.b K.c (oil eps) (K.filings (g p)) d)
include h ho

omit [InitialAPI] [SecondAPI] [SlabAPI] in
lemma ore : Ev (K.Ore (g p) d) := by
  filter_upwards [channels h p, ho.sound, ho.pins, ho.agrees] with _ a b c e using ⟨a, b, c, e⟩

lemma mold_pair {x : Hy (V 3)} (hx : Ev (x ∈ foot)) :
    AllJetAt .base 1 (K.mold (g p) d) x ∧
    PairAt .base 3000 (oil eps) (K.mold (g p) d) (cutSp (K.guide (g p)) 0) x x := by
  have t := cut_pair h p hx
  rcases ev_or.mp (hx.mono fun j => K.cover (bottom.mpr j)) with hi | hi
  · obtain ⟨z, _, nx⟩ := compact_foot.exists_near hx
    have s := twin_core (oil_tiny h) ho hi nx
    have e : Ev (K.mold (g p) d =ᶠ[𝓝 x] adm 0 (K.core d)) := by
      filter_upwards [ore h ho, hi] with _ a j using a.mold_in.filter_mono (nhds_le_nhdsSet j)
    refine ⟨s.all.congr e, (s.pair.congr e ?_).trans (t 3000).symm⟩
    exact hi.mono fun j => core_mink h.flat j
  · have e : Ev (K.mold (g p) d =ᶠ[𝓝 x] cutSp (K.guide (g p)) 0) := by
      filter_upwards [ore h ho, hi] with _ a j using a.mold_out.filter_mono (nhds_le_nhdsSet j)
    exact ⟨fun n => (t n).left.congr e, (PairAt.refl (t 3000).left).congr e (.of_forall .rfl)⟩

lemma starts [CurvatureAPI] :
    Starts K.D K.basin (oil eps) 1 0 (fun _ : Unit => K.guide (g p)) (fun _ => K.mold (g p) d) where
  cut := (ore h ho).mono fun k => k.cut
  steady _ _ hx := .of_all (mold_pair h ho hx).1 (.refl _)
  close _ _ hx := (mold_pair h ho hx).2.sub_jet

end
end Box

/-! ## Assembly -/

public theorem fill [SlabAPI] [InitialAPI] [SecondAPI] [CurvatureAPI]
    [Constraint.Adj.PullAPI] [OverlayAPI] [FurnaceAPI] :
    FillAPI where
  patch := FurnaceAPI.patch
  forge {D U eps g} h := by
    let K : Box := ⟨D, h.deck, U, h.span⟩
    obtain ⟨p, d, ho⟩ := FurnaceAPI.implant (K.input h)
    exact ⟨p, K.cast h p _ ((Box.ore h ho).mono fun k => k.solid) (Box.starts h ho)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Seed.Forge.fill

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Forge
