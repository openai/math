module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.WeakAxis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Weak.Infusion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIQuartic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIThroughBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOperator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticThrough
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOptic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Two-width matrix elements

Proves `WeakTheory`.

1. Phase-space evaluation of the kernel.
2. Local symbol integration.
3. Conclusion: polarization, through expression variants, assembly.

# Part 1: Phase-space evaluation of the folded shell

ADS qpack, weak through terms. Use `raw_near`/`raw_far` for exact
phase-space selection through the kernel. In particular the cut
Wigner matrix on the faster leg stays strictly away from the apex.
Write its pairing against optical symbols as `scan`.

This leads to a `Sieve` comparison and integration of the folded,
scaled `koKip` against local optical contributions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Weak

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.Auction

section
open ZoomCalc Set Mixer
open scoped ComplexConjugate

variable [Zoom]

/-! ## Cayley formula and installation -/

theorem resize_feather (r : Drum) (x y : K) (Z W : Zond) :
    feather ((x*y) • r) Z W = feather r (x • Z) (y • W) := by
  simp only [feather, twX, twY, Prod.smul_fst, Prod.smul_snd, Sweep.conj_smul,
    KSpin.asSpin_smul, star_smul, smul_dotProduct, dotProduct_smul]
  simp only [star_trivial, smul_smul, mul_comm y x, ← smul_sub, smul_div_assoc,
    smul_mul_assoc, mul_smul_comm]

theorem kOrth_legs : KOrth legs := by
  intro x y
  simp only [legs, leg1, leg2, pairZ_prod]
  abel

private theorem lifts_feather (θ φ τ ψ : K) :
    Lifts (Function.uncurry (feather (cayFreq θ φ τ ψ))) := by
  have h : Lifts (fun v => feather (cayFreq θ φ τ ψ) (leg1 v) (leg2 v)) := by
    simp_rw [Sweep.feather_cayFreq]
    exact ((LiftsOn.const _).mul
      (((LiftsOn.const _).mul (Sweep.lifts_moment ..)).add
        ((LiftsOn.const _).mul (Sweep.lifts_moment ..)))).phase
  have l : Lifts legs := LiftsOn.id.linear kOrth_legs.linear.mk'
  exact l.post h

section

variable [LinChangeTheory] [IntegrationTheory] [PhaseTheory]
variable {x y a b : WallOsc} {θ τ : K}

theorem bare_wing (hx : SoftZ x) (ha : SoftZ a) (hy : SoftZ y) (hb : SoftZ b)
    (hne : cayDen θ τ ≠ 0) {φ ψ u v : K} {r : Drum}
    (hr : cayFreq θ φ τ ψ = (K.sqrt u * K.sqrt v) • r) :
    bare x a y b θ φ τ ψ = cayJac θ τ •
      scan (kwig x y) (fun Z => wing v a b (K.sqrt u • Z) r) := by
  refine (Sweep.cayley_soft (soft_stitch hx ha) (soft_stitch hy hb) hne φ ψ).trans ?_
  simp_rw [kwig_stitch hx ha hy hb]
  congr 1
  let g (p : PhasePair) := feather (cayFreq θ φ τ ψ) p.1 p.2 *
    (kwig x y p.1 * kwig a b p.2)
  change (∫ᶻ p, g (legs p)) = _
  have i : IntegrableZ g volumeZ :=
    ((hx.kwig hy).tensor (ha.kwig hb) (LinearMap.mul _ _)).integrableZ.mul_left
      ((lifts_feather ..).restrict _)
  rw [kOrth_legs.integralZ_comp i, volumeZ_prod i, scan]
  refine integralZ_congr (fun Z _ => ?_)
  rw [wing, ← integralZ_const_mul_c]
  exact integralZ_congr (fun W _ => by
    dsimp only [g]
    rw [hr, resize_feather, mul_left_comm])

theorem bare_winst [ElemTheory] [InstallTheory] [RotateTheory] [WingTheory]
    (hx : SoftZ x) (ha : SoftZ a) (hy : SoftZ y) (hb : SoftZ b)
    (hne : cayDen θ τ ≠ 0) {φ ψ u v : K} {r : Drum}
    (hr : cayFreq θ φ τ ψ = (K.sqrt u * K.sqrt v) • r)
    (q : K) (hu : 0 < u) :
    bare (winst q u x) a (winst q u y) b θ φ τ ψ =
      cayJac θ τ • ink (kwig x y) v a b (twLoc q u) r := by
  have wx := (install q hu).pre.soft hx
  have wy := (install q hu).pre.soft hy
  rw [bare_wing wx ha wy hb hne hr, scan]
  rw [← (kSympl_twChart hu q).integralZ_comp]
  · simp_rw [kwig_winst hx hy q hu, twChart, smul_inv_smul₀ (K.sqrt_pos.mpr hu).ne']
    rfl
  · exact (wx.kwig wy).integrableZ.mul_right
      ((((LiftsOn.const _).smul LiftsOn.id).pair (.const _)).post (lifts_wing ha hb v))

end

/-! ## Compressed fiber -/

def ket (x : Rad) (i : Fin 2) : WallOsc := fun z => x z i

def pointMass (j : Sheet) : HH := Pi.single j.1 (Pi.single j.2 1)

theorem pointMass_apply (i j : Sheet) :
    pointMass j i.1 i.2 = if i = j then 1 else 0 := by
  rcases i with ⟨k,l⟩
  rcases j with ⟨m,n⟩
  by_cases h : k = m
  · simp [h, pointMass, Pi.single_apply]
  · simp [h, pointMass]

section

variable (θ φ τ ψ : K)

theorem matrix (v : HH) (i : Sheet) :
    bothHel θ φ τ ψ v i.1 i.2 =
      ∑ j, helEntry θ φ τ ψ i j * v j.1 j.2 := by
  have eq : v = ∑ j, v j.1 j.2 • pointMass j := by
    funext k l
    simp only [Finset.sum_apply, Pi.smul_apply, pointMass_apply (k,l), smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let L := (Sweep.hel_linear true τ ψ).mk'.comp (Sweep.hel_linear false θ φ).mk'
  change L v i.1 i.2 = _
  conv_lhs => rw [eq]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem kip2_sheet (a b : Twin) :
    kip2 a b = ∑ i : Sheet, kip2 (fun z => a z i.1 i.2) (fun z => b z i.1 i.2) := by
  simp only [kip2_pi, Fintype.sum_prod_type]

theorem raw_pair (x a y b : Rad) :
    raw (pair x a) (pair y b) θ φ τ ψ =
      ∑ i, ∑ j, helEntry θ φ τ ψ i j *
        bare (ket x j.1) (ket a j.2) (ket y i.1) (ket b i.2) θ φ τ ψ := by
  rw [raw, kip2_sheet]
  refine Finset.sum_congr rfl fun i _ => ?_
  let g (j : Sheet) z := pair x a (bothPt θ φ τ ψ z) j.1 j.2
  have e : (fun z => rotBoth θ φ τ ψ (pair x a) z i.1 i.2) =
      ∑ j, helEntry θ φ τ ψ i j • g j := by
    funext z
    rw [rotBoth, matrix θ φ τ ψ _ i, Finset.sum_apply]
    rfl
  rw [e, kip2_sum_right]
  exact Finset.sum_congr rfl fun j _ => kip2_smul_right _ _ (g j)

end

/-! ## Cayley radii

`a,b` = tangents of quarter angles. For our two-width problem we
use a=k t and b=k s. Most of the formulas are only needed near
the corner a=b=0. The Jacobian root `amp` folds into the fiber matrix.
-/

def turn (a : K) : K := bend true (4*a)
def amp (a b : K) : K := (1+a^2)*gain a b

def glass : FilterTable Sheet :=
  fun a φ b ψ i j => amp a b ^ 4 • helEntry (turn a) φ (turn b) ψ i j

namespace Turn

variable {p : ℝ} {a b : K}

theorem turn_param (η t : K) : turn (η/4*t) = bend true (η*t) :=
  congrArg (bend true) (by ring)

theorem amp_comm (a b : K) : amp a b = amp b a := by
  simp only [amp, gain, mul_comm b a]; ring

private theorem lowD (a : K) : Low 0 (1+a^2) :=
  ExactPrice.one.low.of_abs_le (by
    simpa using (le_add_of_nonneg_right (sq_nonneg a)).trans
      (le_abs_self (1+a^2)))

variable [IntegrationTheory] [ElemTheory]

theorem sin (a : K) : K.sin (turn a / 2) = 2*a / (1+a^2) := by
  rw [turn, (Bender.trig_true _).1, show 4*a/4=a by ring, show 4*a/2=2*a by ring]

theorem cos (a : K) : K.cos (turn a / 2) = (1-a^2) / (1+a^2) := by
  rw [turn, (Bender.trig_true _).2, show 4*a/4=a by ring]

theorem little (hp : 0 ≤ p) (ha : Price p a) : Little p (turn a) := by
  rw [Little, sin, cos, div_sub_one ((lowD a).ne_zero), show 1-a^2-(1+a^2)= -(2*a^2) by ring]
  constructor <;> zprice [ha, lowD a, hp]

theorem big (pa : Price 0 a) (ha : Low p a) (hl : Low 0 (1-a^2)) :
    Big p (turn a) := by
  rw [Big, sin, cos]
  constructor <;> zprice [pa, ha, hl, lowD a]

variable [GenericTheory] [ArcTheory]

theorem root (ha : High 0 a) (hb : High 0 b) :
    cayDen (turn a) (turn b) ≠ 0 ∧
      2 / cayDen (turn a) (turn b) = amp a b := by
  have cancel (x y : K) : K.cos (turn x/2) * amp x y = (1-x^2)*gain x y := by
    rw [cos, amp, ← mul_assoc, div_mul_cancel₀ _ (lowD x).ne_zero]
  have e : cayDen (turn a) (turn b) * amp a b = 2 := by
    rw [cayDen, add_mul, cancel, amp_comm, cancel, gain, gain, mul_comm b a,
      ← mul_div_assoc, ← mul_div_assoc, ← add_div,
      div_eq_iff (exact_denom ha hb).ne_zero]
    ring
  have nz := left_ne_zero_of_mul (e.symm ▸ two_ne_zero)
  exact ⟨nz, (div_eq_iff nz).mpr ((mul_comm _ _).trans e).symm⟩

theorem freq {t s η : K} (ha : High 0 (η/4*t)) (hb : High 0 (η/4*s)) (φ ψ : K) :
    cayFreq (turn (η/4*t)) φ (turn (η/4*s)) ψ = η • plus (η/4) t s φ ψ := by
  let D := cayDen (turn (η/4*t)) (turn (η/4*s))
  have e (t y : K) (h : 2/D = amp (η/4*t) y) :
      4*K.sin (turn (η/4*t) / 2) / D = η * (gain (η/4*t) y * t) := by
    rw [sin, show ∀ z, 4*z/D = z * (2/D) * 2 from fun z => by ring, h, amp,
      ← mul_assoc (_ / _), div_mul_cancel₀ _ (lowD _).ne_zero]
    ring
  have r := (root ha hb).2
  apply Prod.ext
  · simp only [cayFreq, plus, beat, Prod.smul_fst, smul_smul]
    rw [e t _ r]
  · simp only [cayFreq, plus, beat, Prod.smul_snd, smul_smul]
    rw [e s _ (r.trans (amp_comm ..))]

omit [ElemTheory] in
theorem price_amp (hp : 0 < p) (ha : Price p a) (hb : Price p b) :
    Price (2*p) (amp a b ^ 4 - 1) := by
  have ea := ha.high hp
  have eb := hb.high hp
  have pg := exact_gain ea eb
  have sub : Price (2*p) (amp a b - 1) := by
    rw [amp, add_mul, one_mul, add_sub_right_comm]
    exact (price_gain_sub ea eb hb).add (by zprice [ha, pg])
  have pa : Price 0 (amp a b) := by
    unfold amp; zprice [ha, pg, hp]
  rw [show ∀ x : K, x^4 - 1 = (x-1)*(x+1)*(x^2+1) from fun _ => by ring]
  zprice [sub, pa]

omit [GenericTheory] in
private theorem path {x : K → K} (hx : Arc x) (h : ∀ t ∈ delta, High 0 (x t)) :
    Arc (fun t => turn (x t)) ∧ ∀ t ∈ delta, Price 0 (turn (x t) - turn (x 0)) := by
  have k t (ht : t ∈ delta) : High 0 (4*x t) := by zprice [h t ht]
  exact ⟨((Bender.regular_bend true).hol 0 trivial).arc ((Arc.const 4).mul hx)
      (fun t ht => mem_disc.mpr (by rw [sub_zero]; exact k t ht)),
    fun t ht => Bender.laws.price_sub _ ((k t ht).price.sub (k _ zero_mem_delta).price)⟩

theorem fitted : Fitted glass where
  lifts _ _ i j := (LiftsOn.const _).smul (((Sweep.hel_lifts true (.const _) LiftsOn.id.snd
    (Sweep.hel_lifts false (.const _) LiftsOn.id.fst (.const (pointMass j)))).apply i.1).apply i.2)
  hol φ ψ i j := by
    have small : ∀ x : K × K, x ∈ disc 0 0 → High 0 x.1 ∧ High 0 x.2 :=
      fun x h => by rw [mem_disc, sub_zero] at h; exact ⟨h.fst,h.snd⟩
    have m : Hol (Function.uncurry amp) (disc 0 0) :=
      ((Hol.const _).add (Hol.id.fst.pow _)).mul (hol_gain Hol.id.fst Hol.id.snd small)
    intro x hx h
    obtain ⟨ta,pa⟩ := path hx.fst (fun _ ht => (small _ (h ht)).1)
    obtain ⟨tb,pb⟩ := path hx.snd (fun _ ht => (small _ (h ht)).2)
    have l := Sweep.hel_arc false ta (.const φ) (.const (pointMass j)) pa (by simp)
    exact ((m.arc hx h).pow 4).smul (Sweep.hel_arc true tb (.const ψ) l pb (by simp) i.1 i.2)
  price {p} hp {a b} ha hb φ ψ i j := by
    let v := rotHel false (turn a) φ (pointMass j)
    let w := rotHel true (turn b) ψ v
    have h : Price 0 (pointMass j) := by
      intro k l
      rw [pointMass_apply (k,l)]
      split
      · exact Price.one
      · exact Price.zero
    have pv : Price 0 v := Sweep.hel_price false h _ _
    have pw : Price 0 w := Sweep.hel_price true pv _ _
    have vw : Price (2*p) (w - pointMass j) := by
      rw [← zero_add (2*p)]
      exact (Sweep.hel_price_sub true (little hp.le hb).1 pv ψ).sub_trans
        (Sweep.hel_price_sub false (little hp.le ha).1 h φ)
    rw [← pointMass_apply]
    refine Price.sub_trans ?_ (vw i.1 i.2)
    change Price _ (amp a b ^ 4 • w i.1 i.2 - w i.1 i.2)
    simpa only [sub_smul, one_smul, add_zero] using
      (price_amp hp ha hb).smul (pw i.1 i.2)

end Turn

/-! ## Cut fast Wigner matrix

The ket is split among caps; after selection only a close portion
of the bra is used on each cap. These modified Wigners suffice;
later integration against a local affine-in-momentum symbol recovers
the full unmodified moments.
-/

def fragment (p : ℝ) (x : Rad) (i j : Fin 2) (e : Cap) : Zond → KC :=
  kwig (ket (piece p e x) j) (ket (closePiece p e x) i)

theorem card_sp : Nat.card (Cart.Index Sp) = 4 := by
  exact (card_index_pi_k _).trans (by simp)

/-- As with `helEntry`, index output then input. -/
def mesh (p : ℝ) (x : Rad) (i j : Fin 2) (Z : Zond) : KC :=
  ∑ e, fragment p x i j e Z

section

variable {p : ℝ} {x : Rad} {i j : Fin 2} {Z : Zond}

theorem mesh_annular (h : mesh p x i j Z ≠ 0) : Low (2*p) Z.1 :=
  let ⟨e,_,k⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  Cap.low_kwig_close e k

variable [ElemTheory] [PhaseTheory]

theorem mesh_band (hp : 0 < p) (hx : RadBand p x) (i j : Fin 2) :
    Band (2*p) (mesh p x i j) :=
  PhaseBand.sum (fun e _ =>
    ((band_piece hp hx e).apply j).kwig ((band_closePiece hp hx e).apply i))

variable [IntegrationTheory] [KIPTheory]

theorem mesh_price (hp : 0 < p) (hx : RadSmall p x) (i j : Fin 2) :
    Price (-(10*p)) (mesh p x i j) := by
  intro Z
  refine Price.sum (fun e _ => ?_)
  have fx := (band_piece hp hx.toRadBand e).apply j
  have fy := (band_closePiece hp hx.toRadBand e).apply i
  have h := (fx.softZ.price_kwig fy.softZ
    (fx.price_knorm2 (Cap.price_ket e p (fun z => hx.price z j)))
    (fy.price_knorm2 (Cap.price_close e p (fun z => hx.price z i)))) Z
  rw [card_sp, Nat.cast_ofNat] at h
  exact h.mono (by aprice [])

theorem mesh_tint (hp : 0 < p) (hx : RadSmall p x) (i j : Fin 2) :
    Tint (10*p) (mesh p x i j) :=
  let h := mesh_band hp hx.toRadBand i j
  ⟨h.lifts, mesh_price hp hx i j,
    fun Z hZ => (h.support Z hZ).mono (by aprice [hp])⟩

end

/-! ## Double slow state as two installed profiles -/

def reverseIndex (y : Rad) : Rad := fun z j => y z j.rev

def halfProfile (y : Rad) (j : Fin 2) :=
  (K.sqrt 2)⁻¹ • (if j = 0 then y else reverseIndex y)

theorem inst_reverse (y : Rad) (q u : K) :
    inst q u (reverseIndex y) = wflip (inst q u y) := by
  funext z
  simp only [inst, wflip, Function.comp_apply, Pi.add_apply, KSpin.flip_flip]
  exact add_comm ..

section

variable {p : ℝ} {y : Rad}

theorem band_reverse (hy : Band p y) : Band p (reverseIndex y) :=
  PhaseBand.pi fun j => hy.apply j.rev

theorem half_band (hy : Band p y) (j : Fin 2) : Band p (halfProfile y j) := by
  rw [halfProfile]
  split
  · exact hy.const_smul (K.sqrt 2)⁻¹
  · exact (band_reverse hy).const_smul (K.sqrt 2)⁻¹

theorem half_price (hy : Price p y) (j : Fin 2) : Price p (halfProfile y j) := by
  have h : Price 0 (K.sqrt 2)⁻¹ := by zprice []
  intro z k
  rw [halfProfile, Pi.smul_apply, Pi.smul_apply, ← zero_add p]
  apply h.smul
  split
  · exact hy z k
  · exact hy z _

theorem double_eq [InstallTheory] (hy : Band p y) (q : K) {u : K} (hu : 0 < u) (j : Fin 2) :
    ket (double (inst q u y)) j = inst q u (halfProfile y j) := by
  funext z
  rw [ket, double_apply, halfProfile]
  split
  · rw [(install q hu).lin.smulK hy.softZ]
    rfl
  · rw [(install q hu).lin.smulK (band_reverse hy).softZ, inst_reverse]
    rfl

theorem loci_lifts (q u : K) : Lifts (twLoc q u) :=
  (LiftsOn.id.fst.pair ((LiftsOn.const u).smul LiftsOn.id.snd)).linear
    (kOrth_twMove q).linear.mk'

end

/-! ## Two-width comparison

`Shot`: in a `Scene` of two charts with separated centers, take the
first to be the faster chart (higher width valuation) and use
packets x and y respectively. Work diagonal. We always use
`k=true` in the radial model.
-/

namespace Scene

variable (S : Scene)

structure Shot (x y : Rad) : Prop where
  fast : S.V ≤ S.U
  narrow : 10^26*S.p ≤ S.V
  hx : RadSmall S.p x
  hy : RadSmall S.p y

def eta := K.sqrt S.u * K.sqrt S.v
def key := S.eta / 4
def top := bendStop true / S.eta

/-- Actual folded shell. -/
def trueShell (x y : Rad) := bent true S.eta (S.front x y) (S.rear x y)

/-- The ideal phase-space symbol (matrix to be traced). -/
def motif (x y : Rad) : Table Sheet :=
  fun i j => ink (mesh S.p x i.1 j.1) S.v
    (ket (S.slow y) j.2) (ket (S.slow y) i.2) (twLoc S.q S.u)

theorem pos_eta : 0 < S.eta :=
  mul_pos (K.sqrt_pos.mpr S.hu.pos) (K.sqrt_pos.mpr S.hv.pos)

theorem eta_sq : S.eta ^ 2 = S.u * S.v := by
  rw [eta, mul_pow, K.sq_sqrt S.hu.pos.le, K.sq_sqrt S.hv.pos.le]

theorem exact_eta : ExactPrice S.E S.eta := by
  rw [eta, E]
  zprice [S.hu.exactPrice, S.hu.pos, S.hv.exactPrice, S.hv.pos]

theorem exact_key : ExactPrice S.E S.key := by
  rw [key]; zprice [S.exact_eta]

theorem pos_top : 0 < S.top := div_pos (Bender.stop_pos _) S.pos_eta

theorem exact_top : ExactPrice (-S.E) S.top := by
  rw [top]
  zprice [Bender.exact_stop true, S.exact_eta]

theorem within {t} (ht : t ∈ uIcc 0 S.top) : S.eta*t ∈ Icc 0 (bendStop true) := by
  rw [uIcc_of_le S.pos_top.le] at ht
  exact ⟨mul_nonneg S.pos_eta.le ht.1, (le_div_iff₀' S.pos_eta).mp ht.2⟩

theorem key_mul (t : K) : S.key*t = S.eta*t/4 := by rw [key]; ring

theorem range {t} (ht : t ∈ uIcc 0 S.top) :
    Price 0 (S.key*t) ∧ Low 0 (1 - (S.key*t)^2) := by
  rw [key_mul]
  exact ⟨by zprice [Bender.price_angle (S.within ht)], Bender.low_den (S.within ht)⟩

theorem true_as (x y : Rad) (t s : K) :
    S.trueShell x y t s =
      whirl (fun φ ψ =>
        raw (S.front x y) (S.rear x y) (turn (S.key*t)) φ (turn (S.key*s)) ψ) := by
  simp_rw [key, Turn.turn_param]; rfl

abbrev loss := 10^8*(10*S.p)

theorem cut_pos : 0 < S.cut := mul_pos (by norm_num) S.hp

namespace Shot

variable {S} {x y : Rad}
variable (F : S.Shot x y)
include F

theorem room :
    0 < S.p ∧ 10^26*S.p ≤ S.V ∧ S.V ≤ S.U ∧ S.V ≤ S.E :=
  ⟨S.hp,F.narrow,F.fast,by unfold E; aprice [F.fast]⟩

variable [InstallTheory]

theorem slow_soft : SoftZ (S.slow y) :=
  soft_double ((install S.r S.hv.pos).soft F.hy.band.softZ)

theorem fast_soft : SoftZ (S.f x) :=
  soft_pre F.hx.band.softZ S.q S.hu.pos

theorem front_soft : SoftZ (S.front x y) := soft_pair F.fast_soft F.slow_soft

theorem rear_soft : SoftZ (S.rear x y) :=
  let a := F.fast_soft
  let m := soft_mirror a
  let b := F.slow_soft
  ((F.front_soft.add (soft_pair m b)).add (soft_pair b a)).add (soft_pair b m)

/-! ### Two-angle small shell -/

variable [IntegrationTheory] [ElemTheory] [PhaseTheory] [RotateTheory]
  [LinChangeTheory] [WingTheory]

private theorem fired (e : Cap) {θ φ τ ψ : K} {r : Drum}
    (hne : cayDen θ τ ≠ 0)
    (hr : cayFreq θ φ τ ψ = S.eta • r) :
    raw (S.front (piece S.p e x) y) (S.front (closePiece S.p e x) y) θ φ τ ψ =
      ∑ i, ∑ j, (cayJac θ τ • helEntry θ φ τ ψ i j) *
        ink (fragment S.p x i.1 j.1 e) S.v (ket (S.slow y) j.2) (ket (S.slow y) i.2)
          (twLoc S.q S.u) r := by
  rw [front, front, raw_pair]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, ← mul_smul_comm]
  exact congrArg (_ * ·) (bare_winst
    (((band_piece S.hp F.hx.toRadBand e).apply j.1).softZ) (F.slow_soft.apply j.2)
    (((band_closePiece S.hp F.hx.toRadBand e).apply i.1).softZ) (F.slow_soft.apply i.2)
    hne hr _ S.hu.pos)

variable {t s : K}

theorem near [GenericTheory] [ArcTheory]
    (ht : Price S.cut (S.key*t)) (hs : Price S.cut (S.key*s)) :
    S.trueShell x y t s = whirl (carded glass S.key (S.motif x y) t s) := by
  rw [true_as]
  congr 1
  funext φ ψ
  have ha := ht.high S.cut_pos
  have hb := hs.high S.cut_pos
  rw [raw_near F.fast F.hx.toRadBand F.hy.toRadBand
    (Turn.little S.cut_pos.le ht) (Turn.little S.cut_pos.le hs)]
  obtain ⟨hne,d⟩ := Turn.root ha hb
  have r : cayFreq (turn (S.key*t)) φ (turn (S.key*s)) ψ =
      S.eta • plus S.key t s φ ψ := Turn.freq ha hb φ ψ
  simp_rw [F.fired _ hne r, cayJac, d]
  rw [carded, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, glass]
  congr 1
  simp only [motif, ink, scan, mesh, Finset.sum_mul, integralZ_sum]

omit [WingTheory] [LinChangeTheory] in
theorem far (ht : t ∈ uIcc 0 S.top) (big : ¬Price S.cut (S.key*t)) (hs : High S.loss s) :
    S.trueShell x y t s = 0 ∧ S.trueShell x y s t = 0 := by
  obtain ⟨pt,dt⟩ := S.range ht
  have room := F.room
  have b : Big S.cut (turn (S.key*t)) :=
    Turn.big pt (fun h => big h.price) dt
  have ps := hs.price.mono (show (0:ℝ) ≤ S.loss by unfold loss; aprice [S.hp])
  have a : Little S.E (turn (S.key*s)) :=
    Turn.little (by aprice [room]) (by zprice [ps, S.exact_key])
  simp [true_as, whirl, raw_far F.fast F.hx.toRadBand F.hy.toRadBand (Or.inl ⟨b,a⟩),
    raw_far F.fast F.hx.toRadBand F.hy.toRadBand (Or.inr ⟨a,b⟩)]

variable [KIPTheory]

omit [RotateTheory] [LinChangeTheory] in
theorem perch (i j : Sheet) :
    Perch (10*S.p) (mesh S.p x i.1 j.1) S.v
      (ket (S.slow y) j.2) (ket (S.slow y) i.2) (twLoc S.q S.u) := by
  have c := mesh_tint S.hp F.hx i.1 j.1
  have p : 0 < 10*S.p := by aprice [S.hp]
  refine ⟨p,c,loci_lifts ..,F.slow_soft.apply _,F.slow_soft.apply _,?_⟩
  intro Z hz
  have le : S.p ≤ 10*S.p := by aprice [S.hp]
  have yb := F.hy.mono le
  simp_rw [slow, double_eq yb.band S.r S.hv.pos]
  exact wingDecay p ⟨S.hv.pos,S.hv.exactPrice,by aprice [F.room]⟩ (S.across.mono le)
    (half_band yb.band _) (half_band yb.band _)
    (half_price yb.price _) (half_price yb.price _)
    (S.hu.exactPrice.price.mono (by aprice [F.room])) (c.narrow Z hz)
    ((mesh_annular hz).mono (by aprice [S.hp])) (.inl rfl)

/-! ### Radial comparison -/

variable [ArcTheory] [GenericTheory] [MixerTheory]

variable (pa : Price (-S.cut) (knorm2 (S.front x y)))
  (pb : Price (-S.cut) (knorm2 (S.rear x y)))
include pa pb

theorem sieve : Sieve S.E S.loss S.cut S.key S.top (S.trueShell x y) glass (S.motif x y) where
  pos := S.cut_pos
  loss := by unfold cut loss; aprice [S.hp]
  scale := by unfold loss; aprice [F.room]
  pk := S.exact_key
  end_nonneg := S.pos_top.le
  range := S.range
  fit := Turn.fitted
  tenuous i j := (F.perch i j).tenuous
  even_left t s := (model_laws.even_bent F.front_soft F.rear_soft _ _ t s).1
  even_right t s := (model_laws.even_bent F.front_soft F.rear_soft _ _ t s).2
  crude _ := (ko_laws.price_mixShell F.front_soft F.rear_soft pa pb _ _).mono (by
    unfold loss cut; aprice [S.hp])
  near := F.near
  far ht big _ hs := F.far ht big hs

theorem compare {c : K} (pc : Price 0 c) :
    Price (2*S.E-5*S.loss)
      ((S.u*S.v) • koKip c (S.front x y) (S.rear x y) -
       ∑ i, ∫ᶻ t in 0..S.top, haze (cloud (S.motif x y i i)) t) := by
  rw [← S.eta_sq]
  have a := model_laws.price_sub F.front_soft F.rear_soft pa pb true S.pos_eta S.exact_eta.price pc
  refine (a.mono (by unfold loss cut; aprice [S.hp])).sub_trans ?_
  have e (t : K) : bendJac true (S.eta*t) = reweight (S.key*t) := by
    rw [S.key_mul]; rfl
  simp_rw [koModel, e]
  refine (F.sieve pa pb).compare ?_ (fun i => (F.perch i i).lifts_haze)
  have l := (smooth_haze (model_laws.smooth_bent F.front_soft F.rear_soft true S.eta)
    (model_laws.even_bent F.front_soft F.rear_soft true S.eta)).liftsOn
  simp_rw [← e]
  exact ((bend_laws.lifts_jac true).comp ((LiftsOn.const _).mul LiftsOn.id)
    (fun _ h => S.within h)).smul (l.restrict _)

end Shot

/-- Endpoint hypothesis, working symbol-by-symbol. `M` is the
local through expression on the fast cell phase space. No regularity
through z=0 required. The `1/2` accounts for the doubled state. -/
structure Endpoint (x y : Rad) (M : Zond → KC) : Prop where
  lifts (i : Fin 2) : Lifts (fun Z => mesh S.p x i i Z * M Z)
  sub (j : Fin 2) {Z : Zond} (pZ : Price (-(2*S.p)) Z) (lZ : Low (2*S.p) Z.1) :
    let a := ket (S.slow y) j
    Price (2*S.E-10^23*S.p)
      (S.v • optic a a (twLoc S.q S.u Z) - (2⁻¹:K) • M Z)

namespace Endpoint

variable [InstallTheory] [ElemTheory] [IntegrationTheory] [PhaseTheory] [WingTheory]
  [ArcTheory] [GenericTheory] [KIPTheory]
  {S} {x y : Rad} {M : Zond → KC}

theorem integrate (endpt : S.Endpoint x y M) (F : S.Shot x y) (i : Sheet) :
    Price (2*S.E-10^24*S.p)
      ((∫ᶻ t in 0..S.top, haze (cloud (S.motif x y i i)) t) -
       (2⁻¹:K) • scan (mesh S.p x i.1 i.1) M) := by
  have e (w : Zond → KC) (a : K) : a • scan w M = scan w (fun Z => a • M Z) := by
    simp only [scan, mul_smul_comm, integralZ_smul]
  rw [e]
  refine ((F.perch i i).integrate (q := 2*S.E-10^23*S.p) S.pos_top S.exact_top.low
    (by aprice [S.hp]) ?_ ?_).mono (by aprice [S.hp])
  · simp_rw [mul_smul_comm]
    exact (LiftsOn.const _).smul (endpt.lifts _)
  · exact fun Z hz => endpt.sub i.2
      ((mesh_band S.hp F.hx.toRadBand _ _).support Z hz) (mesh_annular hz)

/-- Phase-space asymptotic evaluation from the local endpoint. -/
theorem evaluate [MixerTheory] [LinChangeTheory] [RotateTheory]
    (endpt : S.Endpoint x y M) (F : S.Shot x y)
    (pa : Price (-S.cut) (knorm2 (S.front x y))) (pb : Price (-S.cut) (knorm2 (S.rear x y)))
    {c : K} (pc : Price 0 c) :
    Price (2*S.E-10^24*S.p)
      ((S.u*S.v) • koKip c (S.front x y) (S.rear x y) - ∑ i, scan (mesh S.p x i i) M) := by
  refine ((F.compare pa pb pc).mono (by unfold loss; aprice [S.hp])).sub_trans ?_
  have e (g : Fin 2 → KC) : ∑ i, g i = ∑ i : Sheet, (2⁻¹:K) • g i.1 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two, ← add_smul]
    norm_num
  rw [e, ← Finset.sum_sub_distrib]
  exact Price.sum (fun i _ => endpt.integrate F i)

end Endpoint
end Scene
end

/-!
# Part 2: Local symbol

Exactly recover the angular actions from modified Wigner scans on
the fast phase space.
-/

section
open ZoomCalc Set

variable [Zoom]

/-! ## The modified Wigner weight has exact zeroth and first moments -/

def clad (p : ℝ) (x : Rad) (Z : Zond) :=
  ∑ i, mesh p x i i Z

namespace Clad

def tail (p : ℝ) (x : Rad) (e : Cap) :=
  kwig (piece p e x) (x - closePiece p e x)

variable {p : ℝ} {x y : Rad}

theorem plus_tail (hp : 0 < p) (hx : RadBand p x) (Z : Zond) :
    clad p x Z + ∑ e, tail p x e Z = kwig x x Z := by
  simp only [clad, mesh]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  have k : ∑ e, kwig (piece p e x) x = kwig x x := by
    change ∑ e, kwigLinear.flip x (piece p e x) = _
    rw [← map_sum, sum_piece hp hx]
    rfl
  rw [← k, Finset.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [tail, kwig_sub_right, Pi.sub_apply, add_sub_left_comm]
  rw [add_eq_left, sub_eq_zero, kwig_pi, Finset.sum_apply]
  rfl

private theorem jets (h : ∀ z w, x z ≠ 0 → y w ≠ 0 → Low p (z-w))
    (z v : Sp) :
    kip (y z) (x z) = 0 ∧ momCurr x y z v = 0 := by
  have k {a : Rad} (ha : ∀ w ∈ disc p z, a w = 0) :
      a z = 0 ∧ difZ a z v = 0 := by
    have near : disc p z ∈ nhdsZ z := by rw [mem_nhdsZ]; exact .disc ..
    refine ⟨ha z mem_disc_self,(difZ_congr (Filter.eventually_of_mem near ha) v).trans ?_⟩
    simp
  by_cases hx : ∀ w ∈ disc p z, x w = 0
  · simp [momCurr, (k hx).1, (k hx).2]
  push Not at hx
  obtain ⟨u,hu,hx⟩ := hx
  have hy : ∀ w ∈ disc p z, y w = 0 := fun w hw =>
    by_contra fun ne => h u w hx ne
      ((mem_disc.mp hu).sub_trans (mem_disc.mp hw).sub_symm)
  simp [momCurr, (k hy).1, (k hy).2]

variable [ElemTheory] [PhaseTheory]

theorem tail_zero (hp : 0 < p) (hx : RadBand p x) (e : Cap) (z v : Sp) :
    (∫ᶻ w, tail p x e (z,w)) = 0 ∧
    (∫ᶻ w, pairZ w v • tail p x e (z,w)) = 0 := by
  have ha := (band_piece hp hx e).softZ
  have hb : SoftZ (x - closePiece p e x) :=
    hx.band.softZ.sub (band_closePiece hp hx e).softZ
  unfold tail
  rw [ha.marginal_kwig hb, ha.moment_kwig hb]
  refine jets (p := 2*p) (fun q w hq hw => ?_) z v
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hq
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  exact Cap.low_sub_far (x := ket x i) (y := ket x j) e hi hj

theorem marginal (hp : 0 < p) (hx : RadBand p x) (z : Sp) :
    (∫ᶻ w, clad p x (z,w)) = kip (x z) (x z) := by
  rw [← hx.band.softZ.marginal_kwig hx.band.softZ]
  simp_rw [← plus_tail hp hx, integralZ_add, integralZ_sum,
    fun e => (tail_zero hp hx e z 0).1]
  simp

theorem moment (hp : 0 < p) (hx : RadBand p x) (z v : Sp) :
    (∫ᶻ w, pairZ w v • clad p x (z,w)) = momCurr x x z v := by
  rw [momCurr, ← hx.band.softZ.moment_kwig hx.band.softZ]
  simp_rw [← plus_tail hp hx, smul_add, Finset.smul_sum,
    integralZ_add, integralZ_sum, fun e => (tail_zero hp hx e z v).2]
  simp

end Clad

/-! ## Affine-in-momentum symbols -/

/-- The three coefficient functions for testing the angular currents.
`u` multiplies both current terms. -/
structure Symbol where
  u : K
  (A T : KS2 → KC)
  I : KS2 → Fin 3 → KC

namespace Symbol

variable (f : Symbol)

structure Smooth : Prop where
  A : SmoothZ f.A univ
  T : SmoothZ f.T univ
  I : SmoothZ f.I univ

def eval (Z : Zond) : KC :=
  let n := dir Z.1
  erg Z.1 • f.A n +
    f.u • (pairZ Z.2 (tdir Z.1) • f.T n +
      ∑ i, pairZ Z.2 (bdir i Z.1) • f.I n i)

def act (x : Rad) : Rad :=
  mADens f.A x + f.u • (mATime f.T x + mAImpact f.I x)

def flux (x y : Rad) : KC :=
  (∫ᶻ n, mρ x y n * f.A n ∂kProb2) +
    f.u • (∫ᶻ n, mTime x y n * f.T n + mImpact x y n ⬝ᵥ f.I n ∂kProb2)

/-- Spatial integrand for the flux on a single packet. -/
def rate (x : Rad) (z : Sp) : KC :=
  let n := dir z
  f.A n * (erg z • kip (x z) (x z)) +
    f.u • (f.T n * momCurr x x z (tdir z) +
      ∑ i, f.I n i * momCurr x x z (bdir i z))

theorem eval_ray {Z : Zond} (he : erg Z.1 ≠ 0) :
    f.eval Z =
      erg Z.1 • (f.A (dir Z.1) + f.u •
        (twTime Z • f.T (dir Z.1) + ∑ i, twImpact Z i • f.I (dir Z.1) i)) := by
  rw [smul_add, smul_comm (erg Z.1) f.u, smul_add (erg Z.1), Finset.smul_sum]
  simp only [eval, twTime, twImpact, pairZ_eq_dot, dotProduct_comm,
    smul_smul (erg Z.1), mul_div_cancel₀ _ he]

variable {f} {p : ℝ} {x y : Rad}

theorem lifts_eval (h : f.Smooth) : LiftsOn f.eval {Z | Z.1 ≠ 0} := by
  have z : LiftsOn Prod.fst {Z : Zond | Z.1 ≠ 0} := LiftsOn.id.fst
  have n := liftsOn_dir.comp z (fun _ => id)
  refine ((z.post lifts_erg).smul (n.post h.A.liftsOn)).add
    ((LiftsOn.const _).smul
      (((LiftsOn.id.snd.pairZ (free_tdir.lifts z)).smul (n.post h.T.liftsOn)).add ?_))
  exact LiftsOn.sum (fun i _ =>
    (LiftsOn.id.snd.pairZ ((liftsOn_bdir i).comp z (fun _ => id))).smul
      ((n.post h.I.liftsOn).apply i))

section

variable [ElemTheory] [PhaseTheory]

theorem weighted (hp : 0 < p) (h : f.Smooth) (hx : RadBand p x) (i : Fin 2) :
    Lifts (fun Z => mesh p x i i Z * f.eval Z) := by
  refine LiftsOn.glue₂ (.high LiftsOn.id.fst (2*p)) (.ne LiftsOn.id.fst (.const 0)) ?_ ?_ ?_
  · intro Z _
    rcases eq_or_ne Z.1 0 with e | e
    · exact .inl (by rw [e]; exact High.zero)
    · exact .inr e
  · refine (LiftsOn.const 0).congr (fun Z hz => ?_)
    have e : mesh p x i i Z = 0 := by_contra fun ne => mesh_annular ne hz.2
    rw [e, zero_mul]
  · exact ((mesh_band hp hx i i).lifts.restrict _).mul ((lifts_eval h).mono fun _ k => k.2)

theorem slice (hp : 0 < p) (hx : RadBand p x) (z : Sp) :
    (∫ᶻ w, clad p x (z,w) * f.eval (z,w)) = f.rate x z := by
  have k (w v : Sp) (b : KC) :
      clad p x (z,w) * (pairZ w v • b) = b * (pairZ w v • clad p x (z,w)) := by
    rw [mul_smul_comm, mul_smul_comm, mul_comm]
  simp only [eval, rate, mul_add, mul_smul_comm f.u,
    Finset.mul_sum, k, integralZ_add, integralZ_smul,
    integralZ_sum, integralZ_const_mul_c, Clad.moment hp hx]
  rw [integralZ_mul_const_c, Clad.marginal hp hx, mul_smul_comm, mul_smul_comm,
    mul_comm (kip _ _)]

theorem scanned [IntegrationTheory]
    (hp : 0 < p) (h : f.Smooth) (hx : RadBand p x) :
    ∑ i, scan (mesh p x i i) f.eval = ∫ᶻ z, f.rate x z := by
  simp only [scan, ← integralZ_sum, ← Finset.sum_mul]
  change (∫ᶻ Z, clad p x Z * f.eval Z) = _
  rw [volumeZ_prod]
  · simp_rw [slice hp hx]
  · have l : Lifts (fun Z => clad p x Z * f.eval Z) := by
      simp_rw [clad, Finset.sum_mul]
      exact LiftsOn.sum (fun i _ => weighted hp h hx i)
    refine l.integrable_volumeZ ⟨-(2*p),fun Z hz => ?_⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hz)
    exact (mesh_band hp hx i i).support Z hi

end

variable [MomentTheory]

theorem kip_flux (h : f.Smooth) (hx : RadNice x) (hy : RadNice y) :
    kip2 y (f.act x) = f.flux x y := by
  rw [act, kip2_add_right, kip2_real_right, kip2_add_right,
    dens_laws.dual h.A hx hy, time_laws.dual h.T hx hy,
    impact_laws.dual h.I hx hy, flux, integralZ_add]
  simp only [mul_comm, dotProduct_comm]

theorem integral_rate (h : f.Smooth) (hx : RadBand p x) :
    (∫ᶻ z, f.rate x z) = f.flux x x := by
  have dens : AngBand p (fun z => erg z • kip (x z) (x z)) :=
    energyWt_angBand (kip_angBand hx hx)
  simp only [rate, flux, integralZ_add, integralZ_smul, dotProduct, integralZ_sum]
  rw [angVal_int dens h.A.liftsOn, angVal_int (time_angBand hx hx) h.T.liftsOn]
  simp_rw [fun i => angVal_int (impact_angBand hx hx i) (h.I.liftsOn.apply i)]
  simp only [mρ, mTime, mImpact, mul_comm]

theorem linear (h : f.Smooth) : CLinOn RadNice f.act where
  zero := by
    simp only [act, (dens_laws.act_lin h.A).zero, (time_laws.act_lin h.T).zero,
      (impact_laws.act_lin h.I).zero, add_zero, smul_zero]
  combo hx hy s t := by
    rw [act, act, act, (dens_laws.act_lin h.A).combo hx hy,
      (time_laws.act_lin h.T).combo hx hy, (impact_laws.act_lin h.I).combo hx hy]
    simp only [smul_add, smul_comm f.u s, smul_comm f.u t]
    abel

end Symbol

end

/-! # Part 3: Conclusion -/

section
namespace Scene
open ZoomCalc Wave
open scoped ComplexConjugate

variable [Zoom] (S : Scene)

/-- Full small-width hypotheses. -/
structure Fine : Prop where
  u : Narrow (10^26*S.p) S.U S.u
  v : Narrow (10^26*S.p) S.V S.v

/-- Packet hypothesis in this scene. -/
structure Good (x : Rad) : Prop extends RadSmall S.p x where
  even : rflip x = x

def reverse : Scene :=
  ⟨_,_,_,_,_,_,_, S.hp, S.hv, S.hu, S.across.symm⟩

variable {x y x' : Rad}

theorem Fine.rev {S : Scene} (h : S.Fine) : S.reverse.Fine := ⟨h.v,h.u⟩

theorem Good.rev {S : Scene} (h : S.Good x) : S.reverse.Good x :=
  ⟨h.toRadSmall, h.even⟩

theorem Good.plus {S : Scene} (hx : S.Good x) (hy : S.Good y)
    {z : KC} (hz : Price 0 z) : S.Good (x + z • y) :=
  ⟨⟨hx.toRadBand.add (hy.toRadBand.smul z), hx.price.add (by
      intro q
      rw [Pi.smul_apply, ← zero_add (-S.p)]
      exact hz.smul (hy.price q))⟩,
   by rw [rflip_linear.map_add, rflip_linear.map_smul, hx.even, hy.even]⟩

/-! ## Polarization in the first/third slots -/

private theorem polar {D C X Y : KC} {p : ℝ}
    (x : Price p X) (y : Price p Y)
    (h : ∀ z : KC, Price 0 z → Price p ((X + z*C) + conj z * (D + z*Y))) :
    Price p D := by
  have a : Price p (D+C) := by
    have e := (h 1 .one).sub (x.add y)
    rw [map_one] at e
    convert e using 1
    ring
  have b : Price p (KC.I * (C-D)) := by
    have e := (h _ .I).sub (x.add y)
    rw [KC.conj_I, neg_mul, mul_add, ← mul_assoc KC.I KC.I, KC.I_mul_I] at e
    convert e using 1
    ring
  have d : Price p (D-C) := by
    have e := Price.I.mul b
    rwa [zero_add, ← mul_assoc, KC.I_mul_I, neg_one_mul, neg_sub] at e
  have e : D = (2⁻¹:K) • ((D+C)+(D-C)) := by module
  rw [e, ← zero_add p]
  exact (show Price 0 (2⁻¹:K) by zprice []).smul (a.add d)

section

variable [OptNorm] [SecNorm]

def paired (x y x' : Rad) :=
  (2*S.u*S.v) • B (inst S.q S.u x) (inst S.r S.v y)
    (inst S.q S.u x') (inst S.r S.v y)

/-- The error given an approximating local symbol. -/
def residual (f : Symbol) (x y x' : Rad) :=
  S.paired x y x' - kip2 x' (f.act x)

private def answer (x y : Rad) :=
  (2*S.u*S.v) • G3 (inst S.q S.u x) (inst S.r S.v y) (inst S.r S.v y)

variable [QuarticTheory] [InstallTheory] {S}

private theorem reply (hx : S.Good x) (hy : S.Good y) (hx' : S.Good x') :
    S.paired x y x' = kip2 (inst S.q S.u x') (answer S x y) := by
  have a := (install S.q S.hu.pos).soft hx.band.softZ
  have b := (install S.r S.hv.pos).soft hy.band.softZ
  have c := (install S.q S.hu.pos).soft hx'.band.softZ
  rw [paired, answer, kip2_real_right, kip2_G3 a b b c, B_swap_right a b c b]

theorem pair_swap (hx : S.Good x) (hy : S.Good y) :
    S.paired x y x = S.reverse.paired y x y := by
  have a := (install S.q S.hu.pos).soft hx.band.softZ
  have b := (install S.r S.hv.pos).soft hy.band.softZ
  rw [paired, B_swap_left a b a b, B_swap_right b a a b, mul_right_comm]
  rfl

omit [OptNorm] [SecNorm] [QuarticTheory] in
private theorem install_plus (hx : S.Good x) (hx' : S.Good x') (z : KC) :
    inst S.q S.u (x + z • x') = inst S.q S.u x + z • inst S.q S.u x' := by
  simpa using (install S.q S.hu.pos).lin.combo hx.band.softZ hx'.band.softZ 1 z

private theorem answer_plus (hy : S.Good y) (hx : S.Good x) (hx' : S.Good x') (z : KC) :
    answer S (x + z • x') y = answer S x y + z • answer S x' y := by
  have a := (install S.q S.hu.pos).soft hx.band.softZ
  have b := (install S.r S.hv.pos).soft hy.band.softZ
  have c := (install S.q S.hu.pos).soft hx'.band.softZ
  have l := (G3_lin_left b b).combo a c 1 z
  simp only [one_smul] at l
  unfold answer
  rw [install_plus hx hx', l, smul_add, smul_comm _ z]

variable {w : Rad} {z : KC}

private theorem right_plus (f : Symbol) (hy : S.Good y) (hw : S.Good w)
    (hx : S.Good x) (hx' : S.Good x') (hz : Price 0 z) :
    S.residual f w y (x + z • x') = S.residual f w y x + conj z * S.residual f w y x' := by
  unfold residual
  rw [reply hw hy (hx.plus hx' hz), reply hw hy hx, reply hw hy hx', install_plus hx hx',
    kip2_add_left, kip2_add_left, kip2_smul_left, kip2_smul_left, mul_sub, add_sub_add_comm]

variable [MomentTheory] {f : Symbol}

private theorem left_plus (h : f.Smooth) (hy : S.Good y) (hw : S.Good w)
    (hx : S.Good x) (hx' : S.Good x') (hz : Price 0 z) :
    S.residual f (x + z • x') y w = S.residual f x y w + z * S.residual f x' y w := by
  have l := (Symbol.linear h).combo hx.toRadBand.nice hx'.toRadBand.nice 1 z
  simp only [one_smul] at l
  unfold residual
  rw [reply (hx.plus hx' hz) hy hw, reply hx hy hw, reply hx' hy hw,
    answer_plus hy hx hx', l,
    kip2_add_right, kip2_add_right, kip2_smul_right, kip2_smul_right, mul_sub,
    add_sub_add_comm]

theorem polarize (hy : S.Good y) (h : f.Smooth) {p : ℝ}
    (diag : ∀ a, S.Good a → Price p (S.residual f a y a))
    (hx : S.Good x) (hx' : S.Good x') :
    Price p (S.residual f x y x') := by
  refine polar (C := S.residual f x' y x) (diag _ hx) (diag _ hx') (fun z hz => ?_)
  have g := hx.plus hx' hz
  rw [← left_plus h hy hx hx hx' hz, ← left_plus h hy hx' hx hx' hz,
    ← right_plus f hy g hx hx' hz]
  exact diag _ g

end

/-! ## Two local expressions

The first retains the optical through field (`crossOpt`). The second
is symmetric in the two packets: it consists of the paired zeroth
order value plus one current contribution from each packet.
-/

section
variable [Through]

def localForm (y : Rad) (a : KS2 → KC) : Symbol :=
  ⟨S.u, a, crossTime (S.q-S.r) y y, crossImpact (S.q-S.r) y y⟩

def retained (y : Rad) :=
  S.localForm y (crossOpt S.q S.r S.v y y)

def expanded (y : Rad) :=
  S.localForm y (crossVal (S.q-S.r) y y + S.v • crossAdj (S.q-S.r) y y)

def charge (a : KS2 → KC) (x : Rad) :=
  ∫ᶻ n, mρ x x n * a n ∂kProb2

def value (x y : Rad) := charge (crossVal (S.q-S.r) y y) x

def impulse (x y : Rad) :=
  S.u • (∫ᶻ n, mTime x x n * crossTime (S.q-S.r) y y n +
                mImpact x x n ⬝ᵥ crossImpact (S.q-S.r) y y n ∂kProb2)

theorem flux (a : KS2 → KC) :
    (S.localForm y a).flux x x = charge a x + S.impulse x y := rfl

variable {S} [FieldTheory]

theorem Good.form (hy : S.Good y) {a} (ha : SmoothZ a Set.univ) :
    (S.localForm y a).Smooth :=
  let b := hy.toRadBand.nice
  ⟨ha, crossTime_laws.smooth b b _, crossImpact_laws.smooth b b _⟩

theorem Good.retained [OpticTheory] (hy : S.Good y) :
    (S.retained y).Smooth :=
  hy.form (regular_crossOpt S.hp hy.band hy.band S.hv.pos _ _).smoothZ

theorem Good.expanded (hy : S.Good y) :
    (S.expanded y).Smooth := by
  have c := crossVal_laws.regular S.hp hy.toRadBand hy.toRadBand (S.q-S.r)
  have a := crossAdj_laws.regular S.hp hy.toRadBand hy.toRadBand (S.q-S.r)
  exact hy.form
    ⟨_,c.lifts.add ((LiftsOn.const S.v).smul a.lifts),
     fun _ h => (c.hol _ h).add ((Hol.const S.v).smul (a.hol _ h))⟩

theorem value_swap (hx : S.Good x) (hy : S.Good y) :
    S.value x y = S.reverse.value y x := by
  have a := hx.toRadBand.nice
  have b := hy.toRadBand.nice
  rw [value, charge, crossVal_dual a a b b, neg_sub]
  rfl

theorem sum_flux (hx : S.Good x) (hy : S.Good y) :
    (S.expanded y).flux x x =
      S.value x y + S.reverse.impulse y x + S.impulse x y := by
  have a := hx.toRadBand.nice
  have b := hy.toRadBand.nice
  rw [expanded, flux, charge]
  simp only [Pi.add_apply, Pi.smul_apply, mul_add, mul_smul_comm]
  rw [integralZ_add, integralZ_smul, crossAdj_dual a a b b, neg_sub]
  rfl

variable [MomentTheory] [OptNorm] [SecNorm]

theorem residual_swap [InstallTheory] [QuarticTheory]
    (hx : S.Good x) (hy : S.Good y) :
    S.residual (S.expanded y) x y x =
      S.reverse.residual (S.reverse.expanded x) y x y := by
  have a := hx.toRadBand.nice
  have b := hy.toRadBand.nice
  rw [residual, residual, pair_swap hx hy,
    Symbol.kip_flux hy.expanded a a, Symbol.kip_flux hx.rev.expanded b b,
    sum_flux hx hy, sum_flux hy.rev hx.rev, value_swap hx hy,
    add_right_comm (S.reverse.value ..)]
  rfl

theorem residual_sub [OpticTheory] (hx : S.Good x) (hy : S.Good y) :
    S.residual (S.expanded y) x y x - S.residual (S.retained y) x y x =
      charge (S.retained y).A x - charge (S.expanded y).A x := by
  have a := hx.toRadBand.nice
  rw [residual, residual, sub_sub_sub_cancel_left,
    Symbol.kip_flux hy.retained a a, Symbol.kip_flux hy.expanded a a]
  exact add_sub_add_right_eq_sub _ _ (S.impulse x y)

end

/-! ## Optics of the slow state -/

open Mixer

variable {S}

theorem Good.symm [MomentTheory] (hx : S.Good x) (n : KS2) :
    mρ x x (-n) = mρ x x n := by
  have a := hx.toRadBand.nice
  rw [← (m_transport a a).ρ_rflip, hx.even]

section

variable [InstallTheory] [OpticTheory]

theorem half_optic {a : WallOsc} (ha : SoftZ a) (j : Fin 2) (Z : Zond) :
    optic (ket (double a) j) (ket (double a) j) Z = (2⁻¹:K) • optic a a Z := by
  have k {b : WallOsc} (hb : SoftZ b) :
      let x := (K.sqrt 2)⁻¹ • b
      optic x x Z = (2⁻¹:K) • optic b b Z := by
    let c := (K.sqrt 2)⁻¹
    have hbc : SoftZ (c • b) := hb.const_smul c
    change optic (c • b) _ _ = _
    have e := (optic_lin hbc Z).smulK hb c
    exact e.trans (by rw [(optic_anti hb Z).smulK hb, smul_smul,
      ← sq, show c^2 = 2⁻¹ by unfold c; rw [inv_pow, K.sq_sqrt zero_le_two]])
  have f := k (osc_laws.flip.soft ha)
  fin_cases j
  · exact k ha
  · exact f.trans (by rw [optic_wflip ha ha])

end

/-! ## Costs on the compact kernel -/

section

variable [KIPTheory]

private theorem lump [IntegrationTheory] {a b : Twin} {p : ℝ} (ha : SoftZ a) (hb : SoftZ b)
    (x : Price p (knorm2 a)) (y : Price p (knorm2 b)) :
    Price p (knorm2 (a+b)) :=
  ha.integrableZ.price_knorm2_add hb.integrableZ x y

theorem Good.norm (hx : S.Good x) : Price (-(3*S.p)) (knorm2 x) :=
  (hx.band.price_knorm2 hx.price).mono (by rw [card_sp, Nat.cast_ofNat]; aprice [])

variable [InstallTheory]

theorem Good.norm_fast (hx : S.Good x) : Price (-(3*S.p)) (knorm2 (S.f x)) := by
  rw [f, knorm2_pre hx.band.softZ _ S.hu.pos]
  exact hx.norm

variable [IntegrationTheory] [LinChangeTheory]

theorem Good.norm_slow (hy : S.Good y) : Price (-(3*S.p)) (knorm2 (S.slow y)) := by
  have h := hy.band.softZ
  have l := install S.r S.hv.pos
  rw [slow, knorm2_double (l.soft h)]
  have p : Price (-(3*S.p)) (2 * knorm2 y) := by zprice [hy.norm]
  exact p.of_le (knorm2_nonneg _) (l.norm_le h)

theorem norm_pair (F : S.Shot x y) (hx : S.Good x) (hy : S.Good y) :
    Price (-S.cut) (knorm2 (S.front x y)) ∧ Price (-S.cut) (knorm2 (S.rear x y)) := by
  have k {x y : Rad} (hx : SoftZ x) (hy : SoftZ y)
      (px : Price (-(3*S.p)) (knorm2 x)) (py : Price (-(3*S.p)) (knorm2 y)) :
      Price (-S.cut) (knorm2 (pair x y)) := by
    rw [knorm2_pair hx hy]
    exact (px.mul py).mono (by unfold cut; aprice [S.hp])
  have a := F.fast_soft
  have b := F.slow_soft
  have m := soft_mirror a
  have p := hx.norm_fast
  have q := hy.norm_slow
  have pm : Price (-(3*S.p)) (knorm2 (mirror (S.f x))) := by rw [knorm2_mirror a]; exact p
  have pc := k a b p q
  refine ⟨pc, lump ((F.front_soft.add (soft_pair m b)).add (soft_pair b a))
    (soft_pair b m) ?_ (k b m q pm)⟩
  exact lump (F.front_soft.add (soft_pair m b)) (soft_pair b a)
    (lump F.front_soft (soft_pair m b) pc (k m b pm q)) (k b a q p)

end

/-! ## Fast case -/

variable [Through] [OpticThroughTheory] [MomentTheory]

/-- Difference between the two expression choices. -/
theorem charge_switch (hs : S.Fine) (hx : S.Good x) (hy : S.Good y) :
    Price (2*S.V-10^7*S.p)
      (charge (S.retained y).A x - charge (S.expanded y).A x) := by
  rw [charge, charge, ← integralZ_sub]
  simp only [← mul_sub, expanded, localForm, retained, Pi.add_apply, Pi.smul_apply,
    ← sub_sub]
  exact crossOpt_test S.hp (hs.v.mono (by aprice [S.hp])) S.across
    hx.toRadSmall hx.toRadSmall hx.symm hy.toRadSmall hy.toRadSmall hy.symm

/-- Local optical expression for evaluation on the modified fast
matrix. In particular `retained` is accurate through U+V there. -/
theorem point (hs : S.Fine) (fast : S.V ≤ S.U) (hy : S.Good y)
    {Z : Zond} (pZ : Price (-(2*S.p)) Z) (lZ : Low (2*S.p) Z.1) :
    let a := inst S.r S.v y
    Price (2*S.E-10^23*S.p)
      (S.v • optic a a (twLoc S.q S.u Z) - (S.retained y).eval Z) := by
  have h := S.hp
  have le : S.p ≤ 2*S.p := by aprice [h]
  have j := hy.toRadSmall.mono le
  have e : erg Z.1 ≠ 0 := (erg_pos.mpr lZ.ne_zero).ne'
  dsimp only
  rw [Symbol.eval_ray _ e]
  exact (optic_through (by aprice [h])
    (hs.u.mono (by aprice [h])) (hs.v.mono (by aprice [h])) (S.across.mono le)
    j j hy.symm pZ lZ).mono (by unfold E; rw [min_eq_right fast]; aprice [h])

variable [FieldTheory] [OpticTheory] [InstallTheory] [PhaseTheory] [ElemTheory]

theorem endpoint (hs : S.Fine) (fast : S.V ≤ S.U)
    (hx : S.Good x) (hy : S.Good y) :
    S.Endpoint x y (S.retained y).eval where
  lifts := Symbol.weighted S.hp hy.retained hx.toRadBand
  sub j _ pZ lZ := by
    dsimp only
    rw [slow, half_optic ((install S.r S.hv.pos).soft hy.band.softZ), smul_comm S.v, ← smul_sub,
      ← zero_add (2*S.E-10^23*S.p)]
    exact (show Price 0 (2⁻¹:K) by zprice []).smul (point hs fast hy pZ lZ)

variable [OptNorm] [SecNorm] [KernelTheory] [MixerTheory] [WingTheory] [IntegrationTheory]
  [LinChangeTheory] [RotateTheory] [KIPTheory] [GenericTheory] [ArcTheory]

theorem fast_case (hs : S.Fine) (fast : S.V ≤ S.U)
    (hx : S.Good x) (hy : S.Good y) :
    Price (2*S.E-10^24*S.p) (S.residual (S.retained y) x y x) := by
  have E := endpoint hs fast hx hy
  have F : S.Shot x y := ⟨fast,hs.v.width,hx.toRadSmall,hy.toRadSmall⟩
  obtain ⟨c,K⟩ := KernelTheory.kernel
  have a := hx.toRadBand.ess
  have b := (install S.r S.hv.pos).pos hy.toRadBand.ess
  have fold : S.paired x y x = (S.u*S.v) • koKip c (S.front x y) (S.rear x y) := by
    have f := K.one S.q S.hu.pos S.q S.hu.pos a a b b
    change _ = koKip c (S.front x y) (S.rear x y) at f
    rw [paired, ← f, mul_assoc, mul_comm 2, mul_smul, two_smul, two_mul]
  have x' := hx.toRadBand.nice
  have y' := hy.retained
  rw [residual, fold, Symbol.kip_flux y' x' x',
    ← Symbol.integral_rate y' hx.toRadBand, ← Symbol.scanned S.hp y' hx.toRadBand]
  obtain ⟨pa,pb⟩ := norm_pair F hx hy
  exact E.evaluate F pa pb K.price

/-! ## Symmetry in the expanded case removes the ordering requirement -/

theorem expanded_fast (hs : S.Fine) (fast : S.V ≤ S.U)
    (hx : S.Good x) (hy : S.Good y) :
    Price (1.9*S.V) (S.residual (S.expanded y) x y x) := by
  let R := S.residual (S.retained y) x y x
  rw [← sub_add_cancel (S.residual (S.expanded y) x y x) R, residual_sub hx hy]
  have h := hs.v.width
  exact ((charge_switch hs hx hy).mono (by aprice [h,S.hp])).add
    ((fast_case hs fast hx hy).mono (by unfold E; aprice [S.hp,h,fast]))

variable [QuarticTheory]

theorem expanded_bound (hs : S.Fine)
    (hx : S.Good x) (hy : S.Good y) :
    Price (1.9 * min S.U S.V) (S.residual (S.expanded y) x y x) := by
  rcases le_total S.U S.V with h|h
  · rw [min_eq_left h, residual_swap hx hy]
    exact expanded_fast hs.rev h hy.rev hx.rev
  · rw [min_eq_right h]
    exact expanded_fast hs h hx hy

theorem retained_bound (hs : S.Fine)
    (hx : S.Good x) (hy : S.Good y) :
    Price (S.U + 0.9 * min S.U S.V) (S.residual (S.retained y) x y x) := by
  have v := hs.v.width
  rcases le_total S.U S.V with h|h
  · let R := S.residual (S.expanded y) x y x
    rw [← sub_sub_self R (S.residual (S.retained y) ..), residual_sub hx hy]
    exact ((expanded_bound hs hx hy).mono (by rw [min_eq_left h]; aprice [])).sub
      ((charge_switch hs hx hy).mono (by rw [min_eq_left h]; aprice [v,h,S.hp]))
  · rw [min_eq_right h]
    exact (fast_case hs h hx hy).mono (by unfold E; aprice [v,S.hp])

end Scene
end

section
open ZoomCalc Wave

variable [OptNorm] [SecNorm] [Through] [OpticThroughTheory] [MomentTheory]
  [FieldTheory] [OpticTheory] [InstallTheory] [PhaseTheory] [ElemTheory]
  [KernelTheory] [MixerTheory] [WingTheory] [IntegrationTheory] [LinChangeTheory]
  [RotateTheory] [KIPTheory] [GenericTheory] [ArcTheory] [QuarticTheory]

private theorem finish [Zoom] {p U V : ℝ} (hp : 0 < p)
    {q r u v : K} (ha : Across p q r) (hu : Narrow (10^26*p) U u) (hv : Narrow (10^26*p) V v)
    {x y x' : Rad} (hx : RadSmall p x) (hy : RadSmall p y) (hx' : RadSmall p x')
    (ex : rflip x = x) (ey : rflip y = y) (ex' : rflip x' = x') :
    let S : Scene := ⟨_,_,_,_,_,_,_,hp,hu.mono (by aprice [hp]),hv.mono (by aprice [hp]),ha⟩
    Price (U + 0.9 * min U V) (S.residual (S.retained y) x y x') ∧
      Price (1.9 * min U V) (S.residual (S.expanded y) x y x') := by
  intro S
  have hs : S.Fine := ⟨hu,hv⟩
  have a : S.Good x := ⟨hx,ex⟩
  have b : S.Good y := ⟨hy,ey⟩
  have c : S.Good x' := ⟨hx',ex'⟩
  exact ⟨Scene.polarize b b.retained (fun _ h => Scene.retained_bound hs h b) a c,
    Scene.polarize b b.expanded (fun _ h => Scene.expanded_bound hs h b) a c⟩

theorem theory : WeakTheory where
  weak_optic hp _ _ _ _ ha hu hv _ _ _ hx hy hx' ex ey ex' :=
    (finish hp ha hu hv hx hy hx' ex ey ex').1
  weak_through hp _ _ _ _ ha hu hv _ _ _ hx hy hx' ex ey ex' :=
    (finish hp ha hu hv hx hy hx' ex ey ex').2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.Weak.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Weak
