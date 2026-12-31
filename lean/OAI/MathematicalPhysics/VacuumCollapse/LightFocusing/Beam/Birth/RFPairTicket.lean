module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairNoiseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Noise
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIOContract
public import OAI.MathematicalPhysics.VacuumCollapse.BeamRFTransferDeliveryAPI

import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.PairKiosk
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairTarget
import Mathlib.Analysis.Matrix.Order

/-!
# Ticket

Drawing Gaussian noise at symbol covariance q.

Take Weyl quantization corrected by a sharp Gårding fee. Factor
its finite section on an ample frequency band through *real*
Gaussian directions (real and imaginary parts of columns of a
complex positive-semidefinite matrix factorization). No regularity
of a symbol square root is required.

This is done before atlas compression; we'll glue the signal itself,
not try to choose coherent random factors on different charts.

Next: charging the random columns and issuing the ticket — one pack
usable for any machine, given a covariance error estimate. Through
`Kiosk` we verify that criterion for disk extractions and packed
launches. We conclude with the provider for `Birth.NoiseAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
namespace Ticket
open SmoothBranching
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Auction

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf SmoothBranching.DeckStat.Rh SmoothBranching.DeckStat.Rh.Signals
open scoped ComplexConjugate ComplexOrder
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {I : Type}
local notation "N" => Freq.N

section

/-! ## Drawing on a finite section -/

structure Positive (T : FOp 3 I I) : Prop where
  herm (i j) : conj (mat T j i) = mat T i j
  real (i j) : conj (mat T (revFreq i) (revFreq j)) = mat T i j
  form (x) : FinSupp x → 0 ≤ (pair x (T x)).re

variable {T : FOp 3 I I}

theorem section_pos (h : Positive T) {D : Type} [Fintype D] (e : D → Port I) :
    (Matrix.of fun i j => mat T (e i) (e j)).PosSemidef := by
  let M := Matrix.of fun i j => mat T (e i) (e j)
  have hm : M.IsHermitian := Matrix.ext fun _ _ => h.herm _ _
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hm,
    fun x => Complex.nonneg_iff.mpr ⟨?_, (Complex.conj_eq_iff_im.mp ?_).symm⟩⟩
  · let u := ∑ i, x i • unit (e i)
    have g : pair u (T u) = star x ⬝ᵥ (M *ᵥ x) := by
      simp only [u, pair_sum_left, pair_smul_left]
      simp only [map_sum, map_smul, pair_sum_right, pair_smul_right, pair_unit_left]
      refine Finset.sum_congr rfl fun i _ => congrArg (conj (x i) * ·) ?_
      exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    exact g ▸ h.form u (.sum fun _ _ => (FinSupp.unit _).smul _)
  · rw [starRingEnd_apply, ← Matrix.star_dotProduct, Matrix.star_mulVec, hm.eq,
      Matrix.dotProduct_mulVec]

open scoped MatrixOrder in
theorem root {D K : Type} [Fintype D] [Fintype K] (ι : D ↪ K)
    {M : Matrix D D ℂ} (h : M.PosSemidef) :
    ∃ y : D → K → ℂ, ∀ i j, ∑ k, y i k * conj (y j k) = M i j := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp h.nonneg
  refine ⟨fun i => Function.extend ι (B i) 0, fun i j => ?_⟩
  beta_reduce
  rw [Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective ι ι.injective _ _ (fun k hk => ?_) (fun k => ?_)
  · rw [Function.extend_apply' _ _ _ hk, Pi.zero_apply, zero_mul]
  · rw [ι.injective.extend_apply, ι.injective.extend_apply]; rfl

def part (b : Bool) (z z' : ℂ) :=
  if b then (z + conj z') / 2 else -(z - conj z') * Complex.I / 2

theorem part_star (b : Bool) (z z' : ℂ) : conj (part b z' z) = part b z z' := by
  cases b <;> simp [part, map_ofNat] <;> ring

theorem part_sum (z z' w w' : ℂ) :
    ∑ b, part b z z' * part b w' w = (z * conj w + conj (z' * conj w')) / 2 := by
  simp [part]
  linear_combination (z - conj z') * (w' - conj w) / 4 * Complex.I_sq

structure Roll (W : Set (Port I)) (T : FOp 3 I I) (n : ℝ)
    {L : Type} [Fintype L] (A : L → FSeq 3 I) : Prop where
  supp (k) : Supported W (A k)
  real (k) : vflipConj (A k) = A k
  eq (i j) : i ∈ W → j ∈ W → cov n A (i,j) = toPair T (i,j)

theorem roll (h : Positive T) (W : Set (Port I)) (hw : ∀ i, revFreq i ∈ W ↔ i ∈ W)
    {K : Type} [Fintype K] (ι : W ↪ K) {n : ℝ} (hn : 0 < n) :
    ∃ A : Bool × K → _, Roll W T n A := by
  classical
  let := Fintype.ofInjective ι ι.injective
  have hn3 := pow_pos hn 3
  obtain ⟨y, hy⟩ := root ι ((section_pos h Subtype.val).smul (inv_pos.mpr hn3).le)
  let z (i) : K → ℂ := if hi : i ∈ W then y ⟨i,hi⟩ else 0
  have hz (i j) (hi : i ∈ W) (hj : j ∈ W) :
      ∑ k, z i k * conj (z j k) = ((n^3)⁻¹ : ℝ) * mat T i j := by
    simpa only [z, dite_eq_left hi, dite_eq_left hj] using! hy ⟨i,hi⟩ ⟨j,hj⟩
  let A (p : Bool × K) : FSeq 3 I := fun i =>
    part p.1 (z i p.2) (z (revFreq i) p.2)
  refine ⟨A, ⟨fun p i hi => ?_, fun p => ?_, fun i j hi hj => ?_⟩⟩
  · simp [A, z, part, hw, hi]
  · funext i
    change conj (A p (revFreq i)) = _
    simp only [A, revFreq_twice, part_star]
  · have hr := h.real i (revFreq j)
    rw [revFreq_twice] at hr
    simp only [cov, pairing_def, toPair_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      outer_apply, Fintype.sum_prod_type_right, A, part_sum]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← map_sum,
      hz i _ hi ((hw j).mpr hj), hz _ j ((hw i).mpr hi) hj,
      map_mul, Complex.conj_ofReal, hr, add_self_div_two, Complex.ofReal_inv,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hn3.ne')]

/-! ## Ensuring positivity -/

variable [Fintype I]

def boost (q : MSym 3 I I) (c : ℝ) : FOp 3 I I :=
  weyl q + (c : ℂ) • LinearMap.id

theorem boost_pos (q : MSym 3 I I)
    (hh : ∀ z, (q z)ᴴ = q z)
    (hr : ∀ x ξ i j, q (x, -ξ) i j = conj (q (x, ξ) i j))
    {n C : ℝ} (hn : 0 < n)
    (hg : ∀ u, Fits (vsob (1/2)) u → ∀ r, Ball 1 u r →
      (pair u (weyl (-(n : ℂ) • q) u)).re ≤ C * r^2) :
    Positive (boost q (C/n)) where
  herm i j := by
    classical
    simp only [boost, mat_add, mat_smul, mat_id, map_add, map_mul, Complex.conj_ofReal]
    rw [← mat_adj, mat_adjoint_weyl, funext hh]
    simp [unit_apply, eq_comm]
  real i j := by
    classical
    have rev : Function.Injective (revFreq (I := I)) :=
      Function.LeftInverse.injective revFreq_twice
    simp only [boost, mat_add, mat_smul, mat_id, map_add, map_mul, Complex.conj_ofReal]
    congr 1
    · have eq : RealOp (weyl q) := RealOp.qt (by intros; ext; simp [hr]) _
      have u : vflipConj (unit (revFreq j)) = unit j := by
        funext k
        change conj (unit _ (revFreq k)) = _
        simp [unit_apply, rev.eq_iff]
      have e := eq (unit (revFreq j))
      rw [u] at e
      exact congrFun e i
    · simp [unit_apply, rev.eq_iff]
  form x hx := by
    have l := hg x (hx.fits _) _ (hx.fits 1).self
    rw [map_smul, LinearMap.smul_apply, pair_smul_right, neg_mul, Complex.neg_re,
      Complex.re_ofReal_mul] at l
    rw [boost, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      pair_add_right, pair_smul_right, (hx.fits 1).pair_self, ← Complex.ofReal_mul,
      Complex.add_re, Complex.ofReal_re, div_mul_eq_mul_div]
    exact neg_le_iff_add_nonneg'.mp ((le_div_iff₀ hn).mpr (by rwa [neg_mul, mul_comm]))

variable [Freq] {Y : Mfd 3} [Beam.Pack Y] {F : PBun Y I} {q : Spect I}

theorem boosted [QTAPI] (h : Paintable F q) :
    ∃ c : Hy ℝ, c ≲[sharp] N⁻¹ ∧ Ev (Positive (boost q c)) := by
  have s : Symb sharp 1 0 1 (-(N : ℂ) • q) := by
    simp only [neg_smul]
    apply SymOn.neg
    simpa only [zero_add, Real.rpow_one] using CovCalc.scaled h.rapid 1
  have g := QTAPI.garding s .standard (r := 0) (by norm_num)
    (fun z _ v => by
      refine .trans (.of_ev_eq ?_) .zero
      filter_upwards [Freq.huge.pos, h.pos] with _ hn hp
      refine max_eq_left ?_
      rw [Pi.smul_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
      exact neg_nonpos.mpr (mul_nonneg hn.le ((hp z).re_dotProduct_nonneg v)))
  simp only [zero_div, vsob_zero] at g
  obtain ⟨C,hC,g⟩ := g
  refine ⟨C/N, by fgrow [hC], ?_⟩
  filter_upwards [h.pos,h.reality,Freq.huge.pos,g] with _ hp hr hn hg
  exact boost_pos q (fun z => (hp z).isHermitian) hr hn hg

/-! ## The frequency shell -/

variable {a b : ℝ}

def shell (a b : ℝ) : Hy (Set (Port I)) :=
  {k | eucl (freq k.1) ∈ Set.Icc (a*N) (b*N)}

omit [Fintype I] in
theorem shell_rev [UIdx] (a b : ℝ) (k : Port I) :
    revFreq k ∈ shell a b ↔ k ∈ shell a b := by
  simp only [shell, Set.mem_ofPred, revFreq, freq_neg, eucl_neg]

omit [Fintype I] in
theorem shell_size (ha : 0 < a) {k : Hy (Port I)} (hk : Ev (k ∈ shell a b)) :
    brk (freq k.1) ≲ N ∧ N ≲ brk (freq k.1) := by
  have l : Ev (a*N ≤ brk (freq k.1)) :=
    filter_all _ => (¡hk).1.trans (eucl_le_brk _)
  have u : Ev (‖freq k.1‖ ≤ b*N) :=
    filter_all _ => (norm_le_eucl _).trans (¡hk).2
  have v : Ev (brk (freq k.1) ≤ _) := .of_forall (brk_le _)
  constructor <;> fgrow [ha, l, u, v, Freq.huge.one_lt]

omit [Fintype I] in
theorem shell_roof (ha : 0 < a) (b : ℝ) :
    Ev (shell (I := I) a b ⊆ roof N) := by
  change Ev (∀ k, _)
  refine ev_forall.mpr fun k => ev_imp.mpr fun hk => ?_
  simp only [mem_fball]
  fgrow [(shell_size ha hk).1, Freq.huge.pos, Freq.large]

theorem slots (ha : 0 < a) (b : ℝ) :
    Ev (Nonempty (shell (I := I) a b ↪ Fin (⌈N^12⌉₊+1))) := by
  have hc : Ev ((Fintype.card I * (2*(N^2/2))^3 : ℝ) ≤ N^12) := by
    fgrow [Freq.huge.pos, Freq.large]
  have hn : Ev (1 ≤ N^2/2) := by fgrow [Freq.huge.pos, Freq.large]
  filter_upwards [shell_roof (I := I) ha b, hc, hn] with _ incl h hn
  have f : (roof (I := I) N).Finite := finite_fball _
  let := (f.subset incl).fintype
  refine Function.Embedding.nonempty_of_card_le ?_
  rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]
  refine (Set.ncard_le_ncard incl f).trans (Nat.le_succ_of_le ((Nat.cast_le (α := ℝ)).mp ?_))
  exact (card_fball_le hn).trans (h.trans (Nat.le_ceil _))

/-! ## Estimating the covariance

On either edge outside the shell, the covariance vanishes, but
so does one of the two end-quantizations. Thus at any given entry,
we agree either with left, Weyl, or right quantization, or the entry
is diagonal in the shell, and we differ by exactly the Gårding fee.
-/

theorem Roll.diagonal [UIdx] {q : MSym 3 I I} {c : ℝ} {A : NoiseSlot → FSeq 3 I}
    (r : Roll (shell a b) (boost q c) N A)
    (bandQ : ∀ z, q z ≠ 0 → eucl z.2 ∈ Set.Icc (a*N) (b*N)) (k l : Port I)
    (L : cov N A (k,l) ≠ toPair (qt 0 q) (k,l))
    (R : cov N A (k,l) ≠ toPair (qt 1 q) (k,l))
    (H : cov N A (k,l) ≠ toPair (weyl q) (k,l)) :
    k ∈ shell a b ∧ l ∈ shell a b ∧ k = revFreq l ∧
      (cov N A - toPair (qt 0 q)) (k,l) = c := by
  classical
  have supp := supported_pairing N r.supp r.supp
  have vanished (p : Port I) (hp : p ∉ shell a b) (α) : xhat q α (freq p.1) = 0 := by
    have e : (fun x => q (x, freq p.1)) = 0 :=
      funext fun x => by_contra fun g => hp (bandQ (x,freq p.1) g)
    rw [xhat, e, map_zero]
    rfl
  have m (t) := mat_qt t q k.1 k.2 (revFreq l).1 (revFreq l).2
  have hk : k ∈ shell a b := by
    by_contra g
    refine R ((supp (k,l) (fun h => g h.1)).trans ?_)
    rw [toPair_apply, m 1, qtCenter_one, vanished k g]
    rfl
  have hl : l ∈ shell a b := by
    by_contra g
    refine L ((supp (k,l) (fun h => g h.2)).trans ?_)
    rw [toPair_apply, m 0, qtCenter_zero, vanished _ (mt (shell_rev ..).mp g)]
    rfl
  have t := r.eq k l hk hl
  rw [boost, toPair_apply, mat_add, mat_smul, mat_id, unit_apply] at t
  split_ifs at t with e
  · refine ⟨hk, hl, e, ?_⟩
    change k = revFreq l at e
    rw [Pi.sub_apply, t, mul_one, toPair_apply, weyl, m (1/2), m 0, e,
      qtCenter_diag, qtCenter_diag, add_sub_cancel_left]
  · exact (H (by rw [t, mul_zero, add_zero, toPair_apply])).elim

theorem draw [QTAPI] (h : Paintable F q) :
    ∃ A : Family (NoiseSlot → FSeq 3 I),
      Ev (∀ k, Supported (roof N) (A k)) ∧
      Ev (∀ k, vflipConj (A k) = A k) ∧
      SmoothFast (cov N A - toPair (qt 0 q)) N⁻¹ := by
  obtain ⟨a,b,ha,g⟩ := h.band
  obtain ⟨c,hc,pos⟩ := boosted h
  obtain ⟨A,hA⟩ := ev_exists'.mp (show Ev (∃ A, Roll (shell a b) (boost q c) N A) from
    filter_all _ => roll ¡pos _ (shell_rev a b) (¡(slots ha b)).some ¡Freq.huge.pos)
  refine ⟨A, filter_all _ => fun k => ((¡hA).supp k).mono ¡(shell_roof ha b),
    filter_all _ => (¡hA).real, fun d e s k l => ?_⟩
  by_contra bad
  have fail (t) : Ev (cov N A (k,l) ≠ toPair (qt t q) (k,l)) := by
    refine ev_not.mpr fun eq => bad ?_
    have r : SmoothFast (toPair (qt t q) - toPair (qt 0 q)) N⁻¹ :=
      (CovCalc.change_raw h.rapid t).trans (by fgrow [Freq.huge.pos])
    refine .trans (.of_ev_eq ?_) (r d e s k l)
    filter_upwards [eq] with _ f
    rw [Pi.sub_apply, Pi.sub_apply, f]
  have x := filter_all _ =>
    (¡hA).diagonal ¡g k l ¡(fail 0) ¡(fail 1) ¡(fail (1/2))
  have rk := shell_size ha (filter_all _ => (¡x).1)
  have rl := shell_size ha (filter_all _ => (¡x).2.1)
  have one : Ev (brk (freq (k.1 + l.1)) = 1) := filter_all _ => by
    rw [(¡x).2.2.1]
    simp [revFreq, brk_zero]
  have eq : Ev (‖(cov N A - toPair (qt 0 q)) (k,l)‖ = |c|) := filter_all _ => by
    rw [(¡x).2.2.2, Complex.norm_real, Real.norm_eq_abs]
  apply bad
  have kp : Ev (0 < brk (freq k.1)) := .of_forall (brk_pos _)
  have lp : Ev (0 < brk (freq l.1)) := .of_forall (brk_pos _)
  refine .trans (.of_ev_eq eq) ?_
  aprice [rk, rl, one, hc, kp, lp, Freq.huge.pos]

end

section

/-! ## Charging the columns by the covariance -/

theorem sqrt_bound {K : Type} [Fintype K]
    {w : Wt I} {T : Op K I} {c : ℝ} (h : TestBd w⁻¹ w (T ∘ₗ adj T) c) :
    TestBd 1 w T (Real.sqrt c) := by
  rw [← bd_adj_iff, inv_one]
  refine .of_test (byRows_adj T) fun x hx bx => ?_
  have ha : FinSupp (adj T x) := Set.toFinite _
  have e := ha.pair_adj T x
  rw [(ha.fits 1).pair_self] at e
  refine (ha.fits 1).ball_iff.mpr (Real.le_sqrt_of_sq_le ?_)
  have g := bx.pair_le (h x hx bx)
  rw [← conj_pair, LinearMap.comp_apply, ← e, Complex.conj_ofReal, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_mul] at g
  exact g

theorem col_charge {K : Type} [Fintype K] {A : K → FSeq 3 I}
    (hr : ∀ k, vflipConj (A k) = A k)
    {n d c : ℝ} (hn : 0 < n)
    (h : Bd (vsob d)⁻¹ (vsob d) (asOp (cov n A)) c) :
    Bd 1 (vsob d) (cols A) (Real.sqrt ((n^3)⁻¹ * c)) := by
  have rev : Bd ((vsob d)⁻¹) ((vsob d)⁻¹) (reindexOp (revFreq (I := I))) 1 := by
    refine .of_unit_ball fun x hx =>
      (hx.reindex (Function.LeftInverse.injective revFreq_twice)).wmono ?_
    intro i; simp [revFreq]
  have g := (h.comp rev).test.smul (↑((n^3)⁻¹ : ℝ))
  have hn3 := pow_pos hn 3
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn3), mul_one] at g
  refine (sqrt_bound (g.congr ?_)).bd (by rw [cols_def]; exact byRows_liftK _)
  intro i j
  simp only [mat_smul, mat_comp_rev, mat_asOp, cov, pairing_def, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, outer_apply]
  rw [Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hn3.ne')]
  symm
  change cols A (adj (cols A) (unit j)) i = _
  conv => lhs; enter [1]; rw [cols_def]
  apply produces_liftK
  have e k : adj (cols A) (unit j) k = A k (revFreq j) := by
    have r : conj (A k (revFreq j)) = A k j := congrFun (hr k) j
    change mat (adj (cols A)) k j = _
    rw [mat_adj, mat_cols, ← r, starRingEnd_self_apply]
  simp only [e]
  exact hasSum_fintype _

theorem col_mask [MaskTheory] {K : Type} {A : K → FSeq 3 I} {d c : ℝ}
    (h : Bd 1 (vsob d) (cols A) c)
    {y x : Bool} (hy : y ≠ x) :
    MaskBd (mask2 y x) (fun k => rise d (A k.1) k.2) c := by
  have g := (bd_rise d).comp h
  rw [one_mul] at g
  have a : MaskBd (mask2 false true) (fun k => rise d (A k.1) k.2) c := by
    refine (MaskTheory.split (m := mask2 false true) (Equiv.prodComm ..) rfl).mpr
      (g.congr_mat (byRows_liftK _) fun i j => ?_)
    rw [rise, mat_diagOp_comp, mat_cols, mat_liftK]
    rfl
  cases y <;> cases x
  · contradiction
  · exact a
  · exact MaskTheory.flip a
  · contradiction

variable [Freq] {A : Family (NoiseSlot → FSeq 3 I)}

theorem packet [MaskTheory]
    (s : Ev (∀ k, Supported (roof N) (A k)))
    (r : Ev (∀ k, vflipConj (A k) = A k))
    (h : PairOpCost sharp (cov N A) 1)
    (S : Session) : Packet S .a (fun _ => A) := by
  refine ⟨Unit, fun _ => A,
    ⟨filter_all _ => fun _ => ¡r, filter_all _ => fun _ => ¡s, ?_⟩,
    .of_forall fun _ => ⟨(), .of_forall rfl⟩⟩
  intro y x hy d
  obtain ⟨c,b,g⟩ := h d d
  refine ⟨_, filter_all _ =>
    MaskTheory.const (col_mask (col_charge ¡r ¡Freq.huge.pos ¡b) hy), ?_⟩
  change _ ≲[sharp] N ^ lineA.price d
  simp only [priceA]
  aprice [g, Freq.huge.pos]

/-! ## Through a machine -/

variable {J K : Type}

def Follows (p q : Hy (FPair I J)) :=
  PairOpCost sharp p 1 ∧ PairOpCost sharp (p-q) N⁻¹

section

variable {p q : Hy (FPair I J)} [PairBoundsAPI]

theorem Follows.swap (h : Follows p q) : Follows (swapPair p) (swapPair q) :=
  ⟨h.1.swapOp, h.2.swapOp.congr (.of_forall (map_sub ..))⟩

theorem Follows.left (h : Follows p q) {T : Hy (FOp 3 I K)} (m : Machine 0 T) :
    Follows (onFst _ (clipped T) p) (onFst _ T q) := by
  constructor
  · simpa only [Real.rpow_zero, one_mul] using h.1.leftOp m.clip.bd
  · have g := (h.1.leftOp m.bd).leftOp spill_bd
    have a := h.2.leftOp m.bd
    simp only [Real.rpow_zero, one_mul, mul_one] at g a
    refine ((g.trans (by fgrow [Freq.huge.one_lt])).add a).congr (.of_forall ?_)
    intro
    rw [map_sub]
    change (onFst _ (clipped T) p - onFst _ T p) + _ = _
    rw [map_sub, sub_add_sub_cancel]

end

def ticket (A : Family (NoiseSlot → FSeq 3 I)) : Stock I :=
  fun _ => Blocks.mk A 0 0 0 0 0 0 0 0

variable {S : Session}

theorem ticket_pack [MaskTheory] (h : Packet S .a (fun _ => A)) :
    Signals.Pack S (ticket A) where
  packet c := by cases c <;> first | exact h | exact Packet.zero
  thin := Thin.zero

variable {T : Hy (FOp 3 I J)} {v : Stock J}

theorem at_wave (quiet : Quiet v) (ω : Toss) [UIdx] :
    (relay T (ticket A) + v) ω .a = fun i => T (A i) := by
  change _ + v ω .a = _
  rw [quiet.at_slot ω _ (by decide) (by decide), add_zero]
  rfl

theorem no_insertion (quiet : Quiet v) (ω : Toss) [UIdx] :
    hSingle ω.dice ((relay T (ticket A) + v) ω) = 0 := by
  let u := (relay T (ticket A) + v) ω
  have a k : u .h1 k = 0 := by
    change T 0 + v ω .h1 k = 0
    rw [quiet.at_slot ω _ (by decide) (by decide), map_zero, zero_add]; rfl
  have b k : u .h3 k = 0 := by
    change T 0 + v ω .h3 k = 0
    rw [quiet.at_slot ω _ (by decide) (by decide), map_zero, zero_add]; rfl
  funext i
  change hSingle _ u i = 0
  simp only [hSingle, a, b, zero_add]
  exact map_zero _

theorem launch [PairingAPI] [PairBoundsAPI] [Later] [Fintype J]
    {p : Hy (FPair I I)} (h : Follows (cov N A) p) (m : Machine 0 T)
    {r : Spect J}
    (err : PairOpCost sharp (onFst _ T (onSnd _ T p) - target N r) N⁻¹)
    (quiet : Quiet v) (pk : Signals.Pack S (relay (clipped T) (ticket A) + v)) :
    Proper S r (relay (clipped T) (ticket A) + v) where
  toPack := pk
  pairing := by
    refine .of_forall fun ω => ⟨?_, ?_⟩
    · have x : Follows (onFst _ (clipped T) (onSnd _ (clipped T) (cov N A)))
          (onFst _ T (onSnd _ T p)) :=
        (h.swap.left m).swap.left m
      have y : PairOpCost sharp (cov N ((relay (clipped T) (ticket A) + v) ω .a) -
          target N r) N⁻¹ := by
        refine (x.2.add err).congr (.of_forall ?_)
        intro
        rw [sub_add_sub_cancel, at_wave quiet ω]
        simp only [cov, onSnd_pairing, onFst_pairing]
      exact ⟨(y.mono sharp_le).trans_rel (by aprice []), y.toPairBall⟩
    · simp only [InsertOK, crossCov, no_insertion quiet, map_zero, LinearMap.zero_apply,
        add_zero]
      exact PairBall.zero

/-! ## Issuing a ticket

We get a pack with the following rule. Through a machine, even
modulo veils, we can match with any proposed covariance target
differing by a full order from the propagated raw quantization.
-/

variable [Fintype I]

structure Issued (S : Session) (q : Spect I) (u : Stock I) : Prop where
  pack : Signals.Pack S u
  useIt {J : Type} [Fintype J] {T : Hy (FOp 3 I J)} (m : Machine 0 T)
    {r : Spect J}
    (err : PairOpCost sharp (onFst _ T (onSnd _ T (toPair (qt 0 q))) - target N r) N⁻¹)
    {y : Shot (J → ℝ)} (veil : Veil S (y - send T (play u))) :
    DeckStat.Rh.Ready S r (fun ω => reel (y ω)) ∧
      ∃ v : Stock J, Veil S (y - play v) ∧
        ∃ b, ∀ᶠ ω in S.hp, Admits b r ω (v ω)

variable [QTAPI] [Later] [SmoothFastAPI] [PairingAPI] [PairBoundsAPI]
  [MaskTheory] [Harmony] [TorBoxAPI] [WickTheory]

theorem issue (S : Session) {Y : Mfd 3} [Beam.Pack Y]
    {F : PBun Y I} {q : Spect I} (h : Paintable F q) :
    ∃ u, Issued S q u := by
  obtain ⟨A,s,r,e⟩ := draw h
  have hq : SmoothFast (toPair (qt 0 q)) 1 :=
    (CovCalc.raw_fast h.rapid).trans (by fgrow [Freq.huge.pos])
  have f : Follows (cov N A) (toPair (qt 0 q)) :=
    ⟨(hq.of_sub (e.trans (by fgrow [Freq.huge.one_lt]))).pairOpCost, e.pairOpCost⟩
  have k := ticket_pack (packet s r f.1 S)
  refine ⟨_, k, ?_⟩
  intro J _ T m r' err y veil
  obtain ⟨v, qv, dv⟩ := veil
  have d := (k.display.send m).add dv
  rw [add_sub_cancel] at d
  have a := launch f m err qv d.toPack
  obtain ⟨b,hb⟩ := d.toPack.batch
  refine ⟨d.ready a, _, .paid d.owed, b, ?_⟩
  filter_upwards [hb, a.pairing, d.thin] with ω g p t
  exact ⟨g,p.1,p.2,t⟩

end

/-! ## Casting -/

open RF RF.PairPacking SmoothBranching.Stat.Rf.Hoist

variable [Freq] {Y : Mfd 3} [Beam.Pack Y]
  {J : Type} [Fintype I] [Fintype J]
  {F : PBun Y I} {G : PBun Y J}
  {q : Spect I}

local notation "χ" => pcut Y
local notation "P" => paint Y Rad.wide

variable [FIO.API] [QTAPI]
  {S : Session} {u : Stock I} {T : Hy (FOp 3 I J)}

theorem cost (hq : RapidSym 0 q) (hr : Ev (RealOp T))
    {B : Hy (FOp 3 J I)} (hb : Backs T B)
    {C D : Hy (FOp 3 J J)} (hc : RapidInk P 0 C)
    {r : Spect J} (eq : Ev (target N r = toPair (galCut N C)))
    (err : RapidInk P (-1) ((T ∘ₗ qt 0 q ∘ₗ B) - D))
    (he : Ev (toPair D = toPair C)) :
    PairOpCost sharp (onFst _ T (onSnd _ T (toPair (qt 0 q))) - target N r) N⁻¹ := by
  have sub := err.sub (clip_err hc (-1))
  have e := hb.toPair (hq.ink (p := P)).ink.ord hr
  refine ((sub.cost.trans (by fgrow [Freq.huge.pos])).congr ?_)
  filter_upwards [e, eq, he] with _ b f g
  rw [map_sub, map_sub, map_sub, toPair_comp, b, f, g, sub_sub_sub_cancel_right]

omit [Freq] in
theorem machine (h : InkOp P sharp 0 T) (r : Ev (RealOp T)) : Machine 0 T :=
  ⟨h.ord.bd, filter_all _ => fun x hx => by rw [(¡r) x, hx]⟩

omit [FIO.API] [QTAPI] in
theorem hard (h : Paintable F q) : Ev (∀ z, eucl z.2 ≤ 4 → q z = 0) := by
  obtain ⟨a,b,ha,g⟩ := h.band
  have hi : Ev (4 < a*N) := by fgrow [ha,Freq.huge.pos,Freq.large]
  exact filter_all _ => fun z hz => by_contra fun v => not_le.mpr ¡hi (((¡g) z v).1.trans hz)

variable [DeliveryAPI]

/-! ## To one disk -/

theorem to_disk [MaskTheory] (w : Issued S q u) (h : Paintable F q)
    (i : Disk Y) {p : PM Y} (hp : PMask 0.6 p) (hi : ∀ j, i ≠ j → p j = 0) :
    ∃ T : Tape I, Sound S T ∧
      Ev (∀ z : PS 3, T.q z = p i z.1 ^ 2 • q z) ∧
      Veil S (send (F.glue p χ) (play u) - play T.run) := by
  change PMask Rad.wide p at hp
  have eq : joined p = p i := by
    funext x
    unfold joined
    rw [Finset.sum_eq_single i]
    · intro j _ ne
      rw [hi j (Ne.symm ne)]; rfl
    · simp
  have sep : Separated p p 1 1 := by
    intro j k x hj hk _ _
    have g l y (hl : p l y ≠ 0) : i = l :=
      by_contra fun n => hl (by rw [hi l n]; rfl)
    exact (g j _ hj).symm.trans (g k _ hk)
  have intr : Intrinsic F q :=
    ⟨h.rapid, filter_all _ => (¡h.sync).mono Rad.wide_lt_buffer.le⟩
  let r : Spect I := fun z => (p i z.1 ^ 2) • q z
  have s := intr.sample hp hp sep
  simp only [eq, ← sq] at s
  have χok := pmask_pcut_wide Y
  have hr : Ev (RealOp (F.glue p χ)) := .of_forall (F.glue_real _ _)
  have m := machine (Y := Y) (FIO.glue F hp χok) hr
  have e := cost h.rapid hr (back_glue F hp χok)
    s.rapid.ink (r := r) (.of_forall (target_def ..))
    (s.global_error.cong_order (zero_sub _)) (.of_forall rfl)
  obtain ⟨v,g,t⟩ := (w.useIt m e (y := send _ _) (by rw [sub_self]; exact .zero)).2
  refine ⟨⟨v, r⟩, ⟨s.rapid, ?_, ?_, ?_, t⟩, .of_forall (fun _ => rfl), g⟩
  · exact filter_all _ => fun x ξ hx => by
      change _ • q (x, ξ) = _
      rw [(¡(hard h)) (x, ξ) hx, smul_zero]
  · exact filter_all _ => fun z => by
      change (_ • q z)ᴴ = _
      rw [Matrix.conjTranspose_smul, ((¡h.pos) z).isHermitian.eq, star_trivial]
  · exact filter_all _ => fun x ξ j k => by
      change r _ _ _ = conj (r _ _ _)
      simp [r, (¡h.reality), Complex.real_smul]

/-! ## Through a packed map

Commuting with the packing projection reduces the comparison to
ordinary principal multiplication. We need to know the resulting
symbol only where the packing cutoff is nonzero.
-/

theorem packed_launch (w : Issued S q u) (h : RapidSym 0 q)
    {a : Hy (MSym 3 I J)}
    (ht : FTop Y .wide sharp 0 T a)
    (real : Ev (RealOp T))
    (hs : SyncedHigh Rad.wide sharp F G a)
    {r r' : Spect J} (fc : Forecast G r r')
    (eq : Ev (∀ z, joined χ z.1 ≠ 0 → a z * q z * (a z)ᴴ = r z))
    {y : Shot (J → ℝ)}
    (hy : Veil S (y - send (T ∘ₗ F.proj) (play u))) :
    DeckStat.Rh.Ready S r' (fun ω => reel (y ω)) := by
  let b : Spect J := fun z => a z * q z * (a z)ᴴ
  have s : Shows Y 1 1 0 ((T ∘ₗ qt 0 q) ∘ₗ adj T) b := by
    simpa only [add_zero] using
      ((Shows.exact (a := 1) (b := 1) h).left ht).right ht.adj_atlas
  have off : Ev (toPair (packed G b) = toPair (packed G r)) := by
    have z := packed_zero G (s.rapid.sub fc.rapid)
      (filter_all _ => fun x hx => sub_eq_zero.mpr ((¡eq) x hx))
    simpa only [packed, map_sub, LinearMap.sub_comp, LinearMap.comp_sub, sub_eq_zero] using z
  have i : InkOp P sharp 0 T := ht.fio
  have f := (i.comp (proj F)).cong_order (zero_add _)
  have hr : Ev (RealOp (T ∘ₗ F.proj)) :=
    filter_all _ => fun _ => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, (¡real), F.proj_real]
  have backT := Backs.exact i.ord
  have old := backT.comp (back F)
  have fcEq : Ev (target N r' = toPair (galCut N (packed G r))) := by
    simpa only [galCut, packed, LinearMap.comp_assoc] using fc.exact
  refine (w.useIt (machine f hr) (cost h hr old (rapid_packed G fc.rapid) fcEq ?_ off) hy).1
  have χok := pmask_pcut_wide Y
  have move : InkOp P sharp (0-1) ((T ∘ₗ F.proj) - (G.proj ∘ₗ T)) :=
    ht.comm_glue hs χok χok
  have d := (i.adj.comp (proj G)).cong_order (zero_add _)
  have e := shake h.ink f d move ((old.sub ((back G).comp backT)).ink move)
  have g := (s.global_error.right (proj G)).left (proj G)
  simp only [zero_add, zero_sub, add_zero, LinearMap.sub_comp, LinearMap.comp_sub,
    LinearMap.comp_assoc] at e g ⊢
  exact e.sub_trans g

theorem cast_stock [MaskTheory] (w : Issued S q u) (h : Paintable F q) :
    Casted S F q u where
  pack := w.pack
  tape i hp hi := to_disk w h i hp hi
  launch {J} _ {G r r' y} a good hr sync e fc hy := by
    have sw := sync.mono Rad.wide_lt_buffer.le
    have qt : RealOp (qt 0 (homCut a)) :=
      RealOp.qt_cut (fun x ξ h => by ext; simp [hr _ _ h]) 0
    refine packed_launch w h.rapid (.of_qt (good.cut_sym 0)) (.of_forall qt)
      (.of_homCut (.of_forall fun [_] => @sw) Rad.wide.lt_one.le) fc ?_ hy
    filter_upwards [hard h,e] with _ lo g z hz
    obtain ⟨i,hi⟩ := (pmask_pcut_wide Y).joined_mem hz
    rw [← g i z hi]
    by_cases sz : 2 ≤ eucl z.2
    · rw [homCut_eq sz]
    · rw [lo z ((le_of_not_ge sz).trans (by norm_num))]
      simp

end Ticket
end

public section
open SmoothBranching Beam

theorem noiseAPI
    [FIO.API] [Micro.QTAPI] [DeliveryAPI]
    [Stat.Rf.SmoothFastAPI] [Stat.Rf.PairingAPI] [Stat.Rf.PairBoundsAPI]
    [Stat.MaskTheory] [DeckStat.Rh.Harmony] [Micro.TorBoxAPI] [Stat.WickTheory] :
    Birth.NoiseAPI where
  noise S _ _ _ _ _ _ h := by
    obtain ⟨_, w⟩ := Birth.Ticket.issue S h
    exact ⟨_, Birth.Ticket.cast_stock w h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.Birth.noiseAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth
