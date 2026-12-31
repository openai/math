module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Norm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze.Shutter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze.Iris
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohBoxAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovSpectrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfFilter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPSymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.FirstMatEntry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatVertAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Freezing the coherent response (D6): from symbol estimates to field estimates

The quadratic field is read by pushing plane approximations through
pointwise vertices, low-pass and forced response operator. Its jets
and hence the defect and cubic contraction can then be calculated.
Cf. Shutter, Iris for the rules and notation, including the unitary
pairing rule (put conjugation on the *first* leg). The `Focused`
hypothesis controls just the final algebraic answers to this
calculation, and will be arranged by angular analysis.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance StableAttractors.Price

open Stat
attribute [local instance] Run.curr
attribute [local instance] finite_mat4 -- performance

open First.Mass Tay
open scoped ComplexConjugate

/-! ## Coefficients

Use jets at wavelength scale throughout. Show actual coefficients agree with
frozen principal coefficients, allowing wavelength offsets up to exponent `.1`.
First, all coefficients in original units are still (vary little), by packet bounds.
Then rescale, using homogeneity in each slot: wavelength scale on actual side,
scale all the way to zero on frozen side.
-/

def bg [Trial] (g : Met) (x : X 4) := scale freq⁻¹ (atx g x)

variable [Run]
variable {c : ℋ Cell} {x τ : ℋ (X 4)}

lemma det (hc : Roll.Background c) (hx : Ev (x ≠ 0)) :
    Ev ((met (atx c.g x)).det ≠ 0) := by dominance [hc.det_g x hx]

lemma metric (hc : Roll.Background c) (hx : Ev (x ≠ 0)) : Ev ((c.g x).IsMetric) := by
  evt [hc.inputs.symm, det hc hx, hx] with h d hx
  rw [atx_met (h x hx)] at d
  exact ⟨h x hx, d⟩

structure Still (u v : ℋ ℝ) : Prop where
  left : N.Bd 0 u
  right : N.Bd 0 v
  err : N.Bd (-0.9) (u-v)

lemma still {f : ℋ (X 4 → ℝ)} (hx : Ev (x ≠ 0)) (ht : N.Bd 0.1 τ)
    (hf : Cost 0 0 .sup 0 f) : Still (f (move x τ)) (f x) := by
  obtain ⟨hp, hb⟩ := Cost.sup_iff.mp hf
  have hl := hx.mono fun h => len_pos.mpr h
  refine ⟨hb _, hb _, Scale.Bd.of_dom ?_⟩
  refine (Gauge.drift_segment (c := fun _ => 1 / len x) (s := freq ^ (0 : ℝ))
    (r := N.val ^ (-0.9 : ℝ)) ?_ ?_).trans (by simp only [Real.rpow_zero, one_mul]; exact .refl)
  · intro y hy
    obtain ⟨hn, hy', _⟩ := Kernel.segment_len hx ht (by price) hy
    refine ((hp.sym hb hn).drift.lower le_top).cost ?_
    intro
    simp only [Real.rpow_zero]
    dominance
  · intro i
    change N.g.Dom (1 / len x * (move x τ - x) i) _
    dominance [Kernel.move_sub (x := x) ht, Ev.all (norm_le_pi_norm (move x τ-x) i)]

lemma Still.congr {u v a b : ℋ ℝ} (h : Still u v)
    (hu : Ev (a = u)) (hv : Ev (b = v)) : Still a b :=
  ⟨h.left.congr (by evt [hu]; exact hu.symm), h.right.congr (by evt [hv]; exact hv.symm),
   h.err.congr (by evt [hu, hv]; rw [hu, hv])⟩

lemma Still.pitch {u v : ℋ ℝ} (h : Still u v) (n : ℕ) :
    Still (freq⁻¹^n * u) (0^n * v) := by
  cases n with
  | zero => simpa
  | succ n =>
    simp only [pow_succ, mul_zero, zero_mul]
    have bn := power_info.1.lo.inv.pow n
    have b := (bn.mul power_info.1.lo.inv).mul h.left
    refine ⟨b.mono (by price), .zero, ?_⟩
    simpa using b.mono (b := -0.9) (by price)

omit [Run] in
lemma scale_flat (f : Met) (x : X 4) : scale 0 (atx f x) = Tay.base (f x) := by
  rw [scale_zero, atx, mat_jet_val]

lemma still_coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hc : Roll.Background c) (hx : Ev (x ≠ 0)) (ht : N.Bd 0.1 τ)
    (F : Jt ℝ → E) (hf : Cost 0 0 .sup 0 (offty fun y => F (atx c.g y)))
    (L : E →L[ℝ] ℝ) (n : ℕ)
    (h : ∀ g, (met g).det ≠ 0 → ∀ r, L (F (scale r g)) = r^n * L (F g)) :
    Still (L (F (bg c.g (move x τ)))) (L (F (Tay.base (c.g x)))) := by
  refine ((still hx ht (hf.clm L)).pitch n).congr ?_ ?_
  · have hy := Edge.step_ne hx ht (by price)
    evt [hy, det hc hy] with hy d
    rw [bg, h _ d, offty, ite_eq_right hy]
  · evt [hx, det hc hx] with hx d
    rw [← scale_flat, h _ d, offty, ite_eq_right hx]

def atSlot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Slot) (L : E →L[ℝ] ℝ) : (Slot → E) →L[ℝ] ℝ :=
  L.comp (ContinuousLinearMap.proj i)

lemma still_q (hc : Roll.Background c) (hx : Ev (x ≠ 0)) (ht : N.Bd 0.1 τ)
    (i j : Slot) (m n : Fin 4) :
    Still (q (bg c.g (move x τ)) i j m n) (q (Tay.base (c.g x)) i j m n) := by
  refine still_coeff hc hx ht q hc.cost_q (atSlot i (atSlot j (Mat.getCLM (m, n))))
    (2 - (deg i + deg j)) ?_
  intro g d r
  change q _ i j m n = _
  rw [q_scale d]
  rfl

lemma still_t (hc : Roll.Background c) (hx : Ev (x ≠ 0))
    (i j k : Slot) (m n : Fin 4) :
    Still (t (bg c.g x) i j k m n) (t (Tay.base (c.g x)) i j k m n) := by
  conv => lhs; intro; rw [← move_zero x]
  refine still_coeff hc hx .zero t hc.cost_t (atSlot i (atSlot j (atSlot k (Mat.getCLM (m, n)))))
    (2 - (deg i + deg j + deg k)) ?_
  intro g d r
  change t _ i j k m n = _
  rw [t_scale d]
  rfl

omit [Run] in
lemma l_flat (g : Mat 4) : l (Tay.base g) = l 0 := by
  have e : gamma (Tay.base g) = gamma 0 := by
    rw [← scale_base 0, gamma_scale, zero_smul, gamma_zero]
  unfold l gc
  rw [e]

lemma still_l (hc : Roll.Background c) (hx : Ev (x ≠ 0))
    (i : Slot) (m n : Fin 4) :
    Still (l (bg c.g x) (bg c.g x) i m n) (l 0 (Tay.base (c.g x)) i m n) := by
  have h := still_coeff hc hx .zero (fun g => l g g) hc.cost_l (atSlot i (Mat.getCLM (m, n)))
    (2 - deg i) (by intro g d r; change l _ _ i m n = _; rw [l_scale d]; rfl)
  simpa only [move_zero, l_flat] using! h

/-! ## Plane expansions -/

section
omit [Run]

variable {g : Mat 4}

def jetC (k : X 4) (p : Mat 4) := plane k (cx p)

lemma jetC_neg (k : X 4) (p : Mat 4) (s : Slot) :
    jetC (-k) p s = conj (jetC k p s) := by
  rcases s with ⟨d, i, j⟩
  cases d <;> simp [jetC, plane, expo, cx, deg, Dr.word]

lemma lin_answer (hg : g.IsMetric) (k : X 4) (p : Mat 4) (i j : Fin 4) :
    lin 0 (Tay.base g) (jetC k p) i j = lsym g k p i j := by
  rw [jetC, lin_plane hg]
  rw [lsym_cx]; rfl

lemma quad_answer (hg : g.IsMetric) (k : X 4) (p : Mat 4) (h : X 4) (v : Mat 4)
    (i j : Fin 4) :
    quad (Tay.base g) (jetC k p) (jetC h v) i j = qsym g k p h v i j := by
  rw [jetC, jetC, quad_plane hg]
  rw [qsym_cx]; rfl

lemma cub_answer (hg : g.IsMetric) (k : X 4) (p : Mat 4) (h : X 4) (v : Mat 4)
    (i j : Fin 4) :
    cub (Tay.base g) (jetC (-k) p) (jetC k p) (jetC h v) i j =
      tsym g (-k) p k p h v i j := by
  rw [jetC, jetC, jetC, cub_plane hg]
  rw [tsym_cx]; rfl

variable {R : Type} [RCLike R] {I : Type} [Fintype I] (b G : Jt ℝ)

lemma lin_sum (u : Jt R) (i j : Fin 4) :
    lin b G u i j = ∑ s, u s * l b G s i j := by
  simp [lin, cx]

lemma quad_sum (u v : Jt R) (i j : Fin 4) :
    quad G u v i j = ∑ s, ∑ r, u s * v r * q G s r i j := by
  simp [quad, cx]

lemma trace_quad (u v : I → Jt R) (i j : Fin 4) :
    (∑ a, quad G (u a) (v a) i j) =
      ∑ s, ∑ r, (∑ a, u a s * v a r) * q G s r i j := by
  simp only [quad_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma trace_cub (u v : I → Jt R) (w : Jt R) (i j : Fin 4) :
    (∑ a, cub G (u a) (v a) w i j) =
      ∑ s, ∑ r, ∑ d, (∑ a, u a s * (v a r * w d)) * t G s r d i j := by
  simp only [cub, Finset.sum_apply, Pi.smul_apply, cx, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end

lemma Read.still {I : ℋ Type} [∀ [Cur], Fintype I]
    {U : ℋ (MatC I)} {f : ℋ (I → ℝ)} {p : ℋ (I → ℂ)}
    {e d : ℝ} {r s : ℋ ℝ}
    (h : Read U e d f p) (hs : Still r s) (hd : d ≤ 0.9) :
    Read U e d (fun i => f i * r) (fun i => p i * s) := by
  rw [← zero_add e]
  refine (h.mul_approx hs.left (s := fun [Cur] => (s : ℂ)) ?_ ?_).congr
    (Ev.all (funext fun i => mul_comm ..)) (Ev.all (funext fun i => mul_comm ..))
  · dominance [hs.right]
  · simp only [← Complex.ofReal_sub]
    dominance [hs.err]

/-! ## Actual fields -/

section
omit [Run]

variable [Trial] {I : Type}

def raw (c : Cell) (a : I → Met) (ij : I × I) : Met :=
  Qop c.g (a ij.1) (a ij.2)

def high (c : Cell) (a : I → Met) (ij : I × I) : Met :=
  hiI (raw c a ij)

/-- Response field in wavelength units (before multiplying by N⁻²). -/
def film (c : Cell) (b : Box) (a : I → Met) (ij : I × I) : Met :=
  fun x i j => ∑ k : Index, DSS.op (symbol (b (i, j) k))
    (fun y => high c a ij y k.1 k.2) x

def zfield (c : Cell) (b : Box) (a : I → Met) (i j : I) : Met :=
  freq⁻¹^2 • film c b a (i, j)

def jetR (x : X 4) (u : Met) : Jt ℝ := scale freq⁻¹ (jetop x u)

variable (g : Met) {x : X 4}

lemma raw_eq (hg : (met (atx g x)).det ≠ 0) (u v : Met) :
    Qop g u v x = quad (bg g x) (jetR x (freq • u)) (jetR x (freq • v)) := by
  rw [bg, jetR, jetR, quad_scale hg, ← Qop_apply]
  simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_smul]
  rw [show freq⁻¹^2 * (freq * freq) = 1 by field_simp [freq_pos.ne'], one_smul]

lemma linear_eq (hg : (met (atx g x)).det ≠ 0) (u : Met) :
    Lop g g (freq⁻¹^2 • u) x = lin (bg g x) (bg g x) (jetR x u) := by
  rw [bg, jetR, lin_scale hg, map_smul, Pi.smul_apply, Lop_apply]

lemma two_eq (hg : (met (atx g x)).det ≠ 0) (u v : Met) :
    freq • Qop g u (freq⁻¹^2 • v) x =
      quad (bg g x) (jetR x (freq • u)) (jetR x v) := by
  rw [bg, jetR, jetR, quad_scale hg, ← Qop_apply]
  simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_smul]
  rw [mul_comm]

lemma three_eq (hg : (met (atx g x)).det ≠ 0) (u v w : Met) :
    freq • Tay.Top g u v w x =
      cub (bg g x) (jetR x (freq • u)) (jetR x (freq • v)) (jetR x (freq • w)) := by
  rw [bg, jetR, jetR, jetR, cub_scale hg, ← Top_apply]
  simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_smul]
  congr 1
  field_simp [freq_pos.ne']

end

/-! ## Window setup -/

variable {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]

lemma price_window {f : ℋ (I → Met)} {l h e : ℝ}
    (hp : ∀ i : ℋ I, Packet l h (f i))
    (he : ∀ x : ℋ (X 4), Ev (x ≠ 0) →
      ∀ i j, Budget e (fun k => f k x i j)) :
    One l h .sup e f := by
  refine one_iff.mpr ⟨hp, fun x => ?_⟩
  by_cases hz : Ev (x = 0)
  · have h : Ev (∀ i, f i 0 = 0) := Ev.forall_dep.mpr fun i => (hp i).zero
    exact Budget.zero.congr (by evt [hz, h]; funext i; rw [hz, h])
  exact Budget.pi (fun i => Budget.pi (he x (Ev.not_iff.mpr hz) i))

lemma two_of_one {f : ℋ (I × I → Met)} {l h e : ℝ}
    (hp : One l h .sup e f) : Two l h .sup e (fun i j => f (i, j)) :=
  Price.sup_iff.mpr ⟨fun _ i j => (one_iff.mp hp).1 (i, j), fun _ => (one_iff.mp hp).2⟩

local notation "J" => (I × Bool)

structure SceneOK
    (c : ℋ Cell) (m b : ℋ Box) (M : ℋ MOp) (a : ℋ (I × Bool → Met)) : Prop where
  back : Roll.Background c
  focus : Focused c m b
  good : Good m
  rep : Represents m M
  few : Few N (I × Bool)
  clear : Clear c a

variable {m b : ℋ Box} {M : ℋ MOp} {a : ℋ (I × Bool → Met)}
  {U : ℋ (MatC (I × Bool))} {qs : ℋ (PlaneList I)}

structure Window (c : ℋ Cell) (m b : ℋ Box) (M : ℋ MOp) (a : ℋ (I × Bool → Met))
    (x : ℋ (X 4)) (U : ℋ (MatC (I × Bool))) (qs : ℋ (PlaneList I)) : Prop extends
    SceneOK c m b M a where
  nz : Ev (x ≠ 0)
  test : PlaneList.Test N (spectrum c) x (fun k => freq • a k) U qs

omit [∀ [Cur], Nonempty I] in
lemma SceneOK.win (h : SceneOK c m b M a) (hx : Ev (x ≠ 0)) :
    ∃ U qs, Window c m b M a x U qs := by
  obtain ⟨U, qs, t⟩ := h.clear.test x hx
  exact ⟨U, qs, h, hx, t⟩

local notation "K" => (wave (spectrum c) x qs)
local notation "P" => (pol (spectrum c) x qs)
local notation "G" => (c.g x)
local notation "V" => (tensor U U)
local notation "F" => (film c b a)

def pairK {I : Type} (k : I → X 4) : I × I → X 4 := fun ij => k ij.1 + k ij.2

def pairs {I : Type} (k : I → X 4) (p : I → Mat 4)
    (f : X 4 → Mat 4 → X 4 → Mat 4 → Mat 4) : I × I → Mat 4 :=
  fun ij => f (k ij.1) (p ij.1) (k ij.2) (p ij.2)

local notation "S" => (pairK K)
local notation "Q" => (pairs K P (qsym G))
local notation "D" => (pairs K P (drive G))
local notation "B" => (pairs K P (response G b x))
local notation "A" => (fun k => freq • a k)

/-! ## Response read

`SceneOK` is global; `Window` also fixes x and plane list as the center for `Read`.
`raw`, `high`, `film` will read as `Q`, `D`, `B` respectively with carrier `S`.
-/

namespace Window

-- Context hypotheses later used for size via Read and equation budget.

variable (h : Window c m b M a x U qs)
include h

section
omit [∀ [Cur], Nonempty I]

lemma rot : Ev (Orth U) := orth h.test

lemma rot₂ : Ev (Orth V) := by evt [h.rot] with u; exact u.tensorial u

lemma hard (i : ℋ J) : N.Bd 0 (K i) :=
  (test_hard h.test h.nz (spectrum_regular h.back) i).bd

lemma sum_soft (ij : ℋ (J × J)) : N.Bd 0 (S ij) :=
  (h.hard ij.1).add (h.hard ij.2)

end

lemma ray (ht : N.Bd 0.1 τ) (s : Slot) :
    Read U 0 0.2 (fun i => jetR (move x τ) (A i) s)
      (mode K τ (fun i => jetC (K i) (P i) s)) :=
  test_jet h.nz (spectrum_regular h.back) h.few (scaled h.clear.size) h.test s ht

lemma raw_read (ht : N.Bd 0.1 τ) (i j : Fin 4) :
    Read V 0 0.2 (fun k => raw c a k (move x τ) i j)
      (mode S τ (fun k => Q k i j)) := by
  have term (s r : Slot) := ((h.ray ht s).prod (h.ray ht r)).still
    (still_q h.back h.nz ht s r i j) (by price)
  have calc' := Read.sum Finset.univ (fun s => Read.sum Finset.univ (term s))
  rw [zero_add] at calc'
  refine calc'.congr ?_ ?_
  · evt [det h.back (Edge.step_ne h.nz ht (by price))] with d
    funext ij
    rw [raw, raw_eq _ d, quad_sum]
    rfl
  · evt [metric h.back h.nz] with d
    funext ij
    simp only [mode, pairK, pairs]
    rw [← quad_answer d, quad_sum, Torus.wave_add_left]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring!

end Window

namespace SceneOK

variable (h : SceneOK c m b M a)
include h

lemma packet (i : ℋ J) : Packet 1 1 (a i) := (one_iff.mp h.clear.size).1 i

lemma raw_price : One 0 1 .sup 0 (raw c a) := by
  apply price_window
  · intro ij
    simpa [raw] using (h.packet ij.1).Qop (h.packet ij.2) h.back
      (by price) (by price) (lo := 0) (.inl le_rfl)
  intro x hx i j
  obtain ⟨U, qs, w⟩ := h.win hx
  have r := w.raw_read (τ := 0) .zero i j
  simp only [move_zero] at r
  exact r.unrotate w.rot₂

end SceneOK

lemma pitch_ge : Ev (1 ≤ freq ^ Iexp) :=
  Ev.all (Real.one_le_rpow one_lt_freq.le (by unfold Iexp; price))

lemma high_eq {f : ℋ Met} (hf : Packet 0 1 f) (i j : Fin 4) :
    Ev (∀ x, hiI f x i j = f x i j - DSS.op (symbol screen) (fun y => f y i j) x) := by
  evt [hf.loPass_eq pitch_ge, hf.has 11, pitch_ge] with e h r
  have k := (DSS.low_temp _ r).op_clm (by unfold DSS.Ready; norm_num) h (Mat.getCLM (i, j))
  intro x
  rw [hiI, LinearMap.sub_apply, e, symbol_screen]
  exact congrArg (f x i j - ·) (congrFun k.symm x)

lemma SceneOK.high_price (h : SceneOK c m b M a) :
    One Iexp 1 .sup 0 (high c a) := by
  have i0 : 0 < Iexp := by unfold Iexp; price
  have p := h.raw_price.hiPass (h.few.prod h.few) (.const _) pitch_ge
    (r := Iexp) (by dominance [power_info])
  rw [max_eq_right i0.le] at p
  exact p

namespace Window

variable (h : Window c m b M a x U qs)
include h

lemma push {l e : ℝ} {f : ℋ (J × J → Met)} {p : ℋ (J × J → ℂ)}
    {s : ℋ (PDO.Symb 4 ℝ)}
    (hp : One l 1 .sup 0 f) (i j : Fin 4) (hs : Tame small s)
    (r : ∀ z : ℋ (X 4), N.Bd 0.1 z →
      Read V e 0.2 (fun k => f k (move x z) i j) (mode S z p))
    (ht : N.Bd 0.1 τ) :
    Read V (e+13*small) 0.2
      (fun k => DSS.op (symbol s) (fun y => f k y i j) (move x τ))
      (mode S τ (fun k => s (x, S k) * p k)) := by
  have ss : small = 1e-6 := rfl
  obtain ⟨p, b⟩ := one_iff.mp ((hp.apply i).apply j)
  exact Kernel.reading (by price) (by price) (by price) (by price)
    hs h.nz h.rot₂ (all_continuous p) b h.sum_soft r ht

lemma high_read (ht : N.Bd 0.1 τ) (i j : Fin 4) :
    Read V 0.001 0.2 (fun k => high c a k (move x τ) i j)
      (mode S τ (fun k => D k i j)) := by
  have ss : small = 1e-6 := rfl
  have lo := h.push h.raw_price i j screen_tame (fun _ hz => h.raw_read hz i j) ht
  refine (((h.raw_read ht i j).mono (by price) (by price)).sub
    (lo.mono (by price) (by price))).congr ?_ ?_
  · simp only [funext_iff]
    refine Ev.forall_dep.mpr fun k => ?_
    evt [high_eq ((one_iff.mp h.raw_price).1 k) i j] with e
    exact (e _).symm
  · refine Ev.all ?_
    intro
    funext k
    simp only [mode, pairK, pairs, screen, drive, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring

lemma film_read (ht : N.Bd 0.1 τ) (i j : Fin 4) :
    Read V 0.01 0.2 (fun k => F k (move x τ) i j)
      (mode S τ (fun k => B k i j)) := by
  have ss : small = 1e-6 := rfl
  have r := Read.sum Finset.univ fun k : Index =>
    h.push h.high_price k.1 k.2 (h.focus.tame (i, j) k)
      (fun _ hz => h.high_read hz k.1 k.2) ht
  refine (r.mono (by price) (by price)).congr (Ev.all rfl) (Ev.all ?_)
  intro
  funext ij
  simp [mode, pairs, response, pairK, apply, Finset.mul_sum]

end Window

lemma SceneOK.film_price (h : SceneOK c m b M a) : One Iexp 1 .sup 0.01 F := by
  apply price_window
  · intro r
    refine Packet.pi fun i => Packet.pi fun j => Packet.sum_fixed fun k _ => ?_
    exact h.focus.packet (i, j) k ((((one_iff.mp h.high_price).1 r).apply k.1).apply k.2)
  intro x hx i j
  obtain ⟨U, qs, w⟩ := h.win hx
  have r := w.film_read (τ := 0) .zero i j
  simp only [move_zero] at r
  exact r.unrotate w.rot₂

local notation "z*" => (zfield c b a)

lemma SceneOK.size (h : SceneOK c m b M a) : Two Iexp 1 .sup (-1.99) z* :=
  ((two_of_one h.film_price).smul (power_info.1.lo.inv.pow 2)).up (by norm_num)

/-! ## Defect read -/

namespace Window

variable (h : Window c m b M a x U qs)
include h

lemma focus_jet (s : Slot) :
    Read V 0.01 0.05 (fun k => jetR x (F k) s)
      (fun k => jetC (S k) (B k) s) := by
  have r := Edge.jet (h.few.prod h.few) h.nz h.rot₂
    (r := 0.1) (d := 0.2) (by price) (by price) (by price)
    h.film_price h.sum_soft (p := B)
    (fun i j _ ht => h.film_read ht i j) s (t := 0) .zero
  rw [show (0.05 : ℝ) = 0.2/4 by price]
  simpa only [move_zero, mode_zero] using! r

lemma pol_size : Budget 0 P := pol_budget h.test (one_iff.mp (scaled h.clear.size)).2

lemma eqn_here (i j : Fin 4) :
    Budget (-2e-9) (fun k : J × J =>
      (Lop c.g c.g (z* k.1 k.2) + high c a k) x i j) := by
  have r := Read.sum Finset.univ fun s =>
    (h.focus_jet s).still (still_l h.back h.nz s i j) (by price)
  have hh := h.high_read (τ := 0) .zero i j
  simp only [move_zero, mode_zero] at hh
  have rd : Read V 0.01 0.05 (fun k : J × J =>
      (Lop c.g c.g (z* k.1 k.2) + high c a k) x i j)
      (fun k => pairs K P (defect G b x) k i j) := by
    refine (r.add (hh.mono (by price) (by price))).congr ?_ ?_
    · evt [det h.back h.nz] with d
      funext k
      rw [Pi.add_apply, zfield, linear_eq _ d, Pi.add_apply, Pi.add_apply, lin_sum]
      rfl
    · evt [metric h.back h.nz] with d
      funext k
      have e := lin_answer d (S k) (B k) i j
      rw [lin_sum] at e
      refine (congrArg (· + (D k i j : ℂ)) e).trans ?_
      exact (Complex.ofReal_add ..).symm
  have p : Budget (-2e-9) (pairs K P (defect G b x)) :=
    (h.focus.balance h.nz h.test h.pol_size).1
  exact rd.improve h.rot₂ ((p.entry i).entry j).cx (by price)

end Window

lemma SceneOK.z_packet (h : SceneOK c m b M a) (i j : ℋ J) :
    Packet Iexp 1 (z* i j) := (Price.sup_iff.mp h.size).1 () i j

lemma SceneOK.eqn (h : SceneOK c m b M a) :
    Two Iexp 1 .sup (-2e-9) (fun i j => Lop c.g c.g (z* i j) + high c a (i, j)) := by
  refine two_of_one (f := fun k => Lop c.g c.g (z* k.1 k.2) + high c a k) ?_
  refine price_window (fun k => ((h.z_packet _ _).Lop h.back).add
    ((one_iff.mp h.high_price).1 k)) ?_
  intro x hx
  obtain ⟨U, qs, w⟩ := h.win hx
  exact w.eqn_here

/-! ## Cubic read -/

section
omit [Run]
variable [Trial] {I : Type} [Fintype I] (c : Cell)

def leg2 (b : Box) (a : I → Met) (x : X 4) (o : I) : Mat 4 :=
  ∑ i, freq • Qop c.g (a i) (zfield c b a i o) x

def leg3 (a : I → Met) (x : X 4) (o : I) : Mat 4 :=
  ∑ i, freq • Tay.Top c.g (a i) (a i) (a o) x

lemma source_eq (b : Box) (a : I → Met) (M : MOp) (x : X 4) (o : I) :
    freq • cubicSource c M a (zfield c b a) o x =
      (3 : ℝ) • leg3 c a x o + (4 : ℝ) • leg2 c b a x o - M (freq • a o) x := by
  simp [cubicSource, leg2, leg3, Finset.sum_add_distrib, Finset.smul_sum, smul_sub,
    smul_add, smul_comm freq]

end

namespace Window

variable (h : Window c m b M a x U qs)
include h

lemma ray0 (s : Slot) :
    Read U 0 0.05 (fun i => jetR x (A i) s)
      (fun i => jetC (K i) (P i) s) := by
  have r := h.ray (τ := 0) .zero s
  simp only [mode_zero, move_zero] at r
  exact r.mono le_rfl (by price)

lemma leg2_read (i j : Fin 4) :
    Read U 0.01 0.05 (fun o => leg2 c b a x o i j)
      (fun o => ∑ k, Complex.ofReal (qsym G (-(K k)) (P k) (S (k, o)) (B (k, o)) i j)) := by
  have coeff (s r : Slot) := still_q h.back h.nz (τ := 0) .zero s r i j
  simp only [move_zero] at coeff
  have rd := Read.sum Finset.univ fun s => Read.sum Finset.univ fun r =>
    ((h.ray0 s).zipWith h.rot (h.focus_jet r)).still (coeff s r) (by price)
  rw [zero_add] at rd
  refine rd.congr ?_ ?_
  · evt [det h.back h.nz] with d
    funext o
    simp only [leg2, zfield, two_eq _ d, Finset.sum_apply]
    exact (trace_quad _ _ _ i j).symm
  · evt [metric h.back h.nz] with d
    funext o
    simp only [← quad_answer d]
    rw [trace_quad]
    simp only [jetC_neg, zip]
    rfl

lemma leg3_read (i j : Fin 4) :
    Read U 0 0.05 (fun o => leg3 c a x o i j)
      (fun o => ∑ k, Complex.ofReal
        (tsym G (-(K k)) (P k) (K k) (P k) (K o) (P o) i j)) := by
  have term (s r t : Slot) := ((h.ray0 s).zipWith h.rot
    ((h.ray0 r).prod (h.ray0 t))).still (still_t h.back h.nz s r t i j) (by price)
  have rd := Read.sum Finset.univ fun s => Read.sum Finset.univ fun r =>
    Read.sum Finset.univ (term s r)
  simp only [zero_add] at rd
  refine rd.congr ?_ ?_
  · evt [det h.back h.nz] with d
    funext o
    simp only [leg3, three_eq _ d, Finset.sum_apply]
    rw [trace_cub]
    rfl
  · evt [metric h.back h.nz] with d
    funext o
    simp only [← cub_answer d]
    rw [trace_cub]
    simp only [jetC_neg, zip]
    rfl

lemma cubic_here (i j : Fin 4) :
    Budget (-1 - 1e-9) (fun k => cubicSource c M a z* k x i j) := by
  have rm := mass_read h.good h.rep h.nz (spectrum_regular h.back) h.few
    (scaled h.clear.size) h.test i j
  let ans : ℋ (J → Mat 4) := fun o =>
    (∑ k, pairs K P (loop G b x) (k, o)) - apply m x (freq • K o) (P o)
  have p : Budget (-1e-9) ans :=
    (h.focus.balance h.nz h.test h.pol_size).2
  have rd : Read U 0.01 0.05 (fun k => freq * cubicSource c M a z* k x i j)
      (fun k => ans k i j) := by
    refine (((((h.leg3_read i j).fixed 3).mono (by price) (by price)).add
      ((h.leg2_read i j).fixed 4)).sub (rm.mono (by price) (by price))).congr
      (Ev.all ?_) (Ev.all ?_)
    · intro
      funext k
      exact congrFun (congrFun (source_eq c b a M x k).symm i) j
    · intro
      funext k
      simp [ans, pairs, loop, pairK, Finset.sum_add_distrib, Finset.mul_sum]
  have e := rd.improve h.rot ((p.entry i).entry j).cx (by price)
  have he : N.Bd (-1e-9) (‖freq‖ * rss (fun k => cubicSource c M a z* k x i j)) :=
    e.bd.congr (Ev.all (rss_mul _ _))
  unfold Budget
  dominance! only [power_info.1, he]

end Window

lemma SceneOK.contract (h : SceneOK c m b M a) :
    One 0 1 .sup (-1 - 1e-9) (cubicSource c M a z*) := by
  apply price_window
  · intro k
    unfold cubicSource
    refine Packet.sub (Packet.finsetSum ?_ ?_)
      ((h.rep.packet h.good (h.packet k)).mono (by price) le_rfl)
    · simpa [Few] using h.few
    · intro i _
      have p := (h.packet i).Top (h.packet i) (h.packet k) h.back
        (by price) (by price) (by price) (lo := 0) (.inl le_rfl)
      have r := (h.packet i).Qop (h.z_packet i k) h.back (by price) (by price)
        (lo := 0) (.inl le_rfl)
      simp only [max_self] at p r
      exact (p.smul (by dominance)).add (r.smul (by dominance))
  intro x hx
  obtain ⟨U, qs, w⟩ := h.win hx
  exact w.cubic_here

public lemma Focused.lens (hf : Focused c m b) (hc : Roll.Background c)
    (hm : Good m) (hr : Represents m M) :
    Lens c M := by
  intro I _ _ hi a ha
  have h : SceneOK c m b M a := ⟨hc, hf, hm, hr, hi, ha⟩
  exact ⟨parity (spectrum_regular hc) hi ha, _, h.size, h.eqn, h.contract⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze
