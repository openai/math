module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract.Stable

import OAI.MathematicalPhysics.NewtonianGravity.Read
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Composing moves

First we handle calibration and dilation. Then we handle lists in normalized
coordinates (where each move is nominally the identity).
This is a convenient place to certify inward checks: we need them for entire
scripts, not just when traversing through reads in forward order.

A move is a primitive (lookup or dilation), in one of two directions, conjugated
by a placement `φ` (a fixed change of coordinates). For a list of legal moves
on patch K (tube width multiplier a), all prefixes are stable. We also deduce
the forward equation:

  φ(Q) = F(φ(P))

where F is the primitive in its forward direction. Here P,Q are the intermediate
states before/after the move (swapped for the inverse move). This holds exactly
as an identity of observations (`Aligned`), so also on postcomposing
with evaluation (including complex evaluation by extension, whenever the
formula makes sense). This is what we use in the linearization proof.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract
open Set Filter Metric Cplx
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast
open scoped Topology

variable {d : ℕ} {m : Machine d} {s : Scheme m}
local notation "E" => PC d
local notation "Ec" => Cplx E

namespace Scale

/-! ### Linear readout -/

/-- The linear readout on values at the two probes, including the 1/2 factor
for changing form dilation to coordinate dilation. -/
def reading (s : Scheme m) : E × E →ₗ[ℝ] ℝ where
  toFun x := (1 / 2) * (s.cal.coeff *
    (x.1.1 s.cal.axis + x.2.2 s.cal.axis))
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [add_add_add_comm, mul_add s.cal.coeff, mul_add]
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← mul_add, mul_left_comm _ r, mul_left_comm _ r]

theorem bound_reading (s : Scheme m) {δ : ℝ} {x y : E}
    (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) :
    |reading s (x, y)| ≤ |s.cal.coeff| * δ := by
  have h₁ : |x.1 s.cal.axis| ≤ δ :=
    (norm_le_pi_norm ..).trans ((le_max_left ..).trans hx)
  have h₂ : |y.2 s.cal.axis| ≤ δ :=
    (norm_le_pi_norm ..).trans ((le_max_right ..).trans hy)
  change |(1 / 2) * (s.cal.coeff * (x.1 s.cal.axis + y.2 s.cal.axis))| ≤ _
  est [h₁, h₂]

/-- Scalar real and imaginary projections. -/
def part (c : Bool) : ℂ →L[ℝ] ℝ := if c then Complex.imCLM else Complex.reCLM

theorem part_smul_real (c : Bool) (z : ℂ) (x : E) :
    proj c (z • ofReal x) = part c z • x := by
  cases c
  · change z.re • x - z.im • (0 : E) = z.re • x
    rw [smul_zero, sub_zero]
  · change z.re • (0 : E) + z.im • x = z.im • x
    rw [smul_zero, zero_add]

private def readC (s : Scheme m) (x y : Ec) : Cplx ℝ :=
  ⟨reading s (x.re, y.re), reading s (x.im, y.im)⟩

private theorem analytic_readC (s : Scheme m) (z : Ec × Ec) :
    AnalyticAt ℂ (Function.uncurry (readC s)) z := by
  let L := (reading s).toContinuousLinearMap
  have hg := (prodEquiv («E» := E) (F := E)).symm.analyticAt z
  apply (((Cplx.map L).analyticAt _).comp hg).congr
  exact Eventually.of_forall fun _ => Cplx.ext (re_map ..) (im_map ..)

def signal (P : Trial m) (v : Probe m) : Ec :=
  P.eval (lookup v.edge false) (ofReal v.site) - ofReal v.site

structure Placed (s : Scheme m) : Prop where
  q : s.cal.q.site ∈ s.cal.q.edge.K
  p : s.cal.p.site ∈ s.cal.p.edge.K

theorem placed {q : Request d} {M : ℝ} {patch holes model}
    (hp : s.Planned q M patch holes model) : Placed s :=
  ⟨interior_subset hp.cal_q.2, interior_subset hp.cal_p.2⟩

variable {A : Fam m} {u : Size} {k l : ℕ}

private theorem read_real (s : Scheme m) (T : Table m) :
    ofReal (1 : ℝ) +
        readC s (ofReal (T s.cal.q.edge s.cal.q.site - s.cal.q.site))
          (ofReal (T s.cal.p.edge s.cal.p.site - s.cal.p.site)) =
      ofReal (s.factor T) := by
  refine Cplx.ext rfl ?_
  change 0 + reading s 0 = 0
  rw [map_zero, zero_add]

theorem Placed.model (h : Placed s) (hg : A.Good k u.t u.ε) :
    AnalyticOnNhd ℂ (A.scale s) A.zone ∧
      ∀ (p : A.zone) (c : Bool),
        part c (A.scale s p - 1) = reading s
          (proj c (signal ⟨A, p⟩ s.cal.q), proj c (signal ⟨A, p⟩ s.cal.p)) := by
  let F (v : Probe m) p :=
    A.eval (lookup v.edge false) p (ofReal v.site) - ofReal v.site
  let f p := ofReal (1 : ℝ) + readC s (F s.cal.q p) (F s.cal.p p)
  have hf : AnalyticOnNhd ℂ f A.zone := by
    intro z hz
    have hv (v : Probe m) (hv : v.site ∈ v.edge.K) : AnalyticAt ℂ (F v) z :=
      ((hg.hol v.edge false (z, ofReal v.site) ⟨hz, tube_real u.tpos hv⟩).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl).sub analyticAt_const
    exact analyticAt_const.add ((analytic_readC s _).comp ((hv _ h.q).prod (hv _ h.p)))
  have eq : EqOn (extend (fun p => s.factor (A.T p))) f A.zone := by
    refine Vertical.ball.eq hf (fun p _ => ?_)
    simp only [f, F, A.eval_real, ← ofReal_sub]
    exact read_real ..
  refine ⟨fun p hp => (realEquiv.analyticAt _).comp
    (hf.congr isOpen_ball eq.symm p hp), ?_⟩
  intro p c
  rw [Fam.scale, eq p.property]
  unfold f
  rw [map_add, show realEquiv (ofReal (1 : ℝ)) = 1 by rfl, add_sub_cancel_left]
  cases c <;> rfl

variable {r : Pair m} {δ : ℝ}

/-- Calibration secant is exact. -/
theorem Placed.diff (h : Placed s) (hu : r.Usable k l u.t u.ε) (c : Bool) :
    part c (r.left.scale s - r.right.scale s) =
      reading s (r.gap c s.cal.q.edge s.cal.q.site, r.gap c s.cal.p.edge s.cal.p.site) := by
  have h1 := (h.model hu.left).2 r.left.arg c
  have h2 := (h.model hu.right).2 r.right.arg c
  have e (v : Probe m) :
      proj c (signal r.left v) - proj c (signal r.right v) =
        r.gap c v.edge v.site := by
    rw [← map_sub, signal, signal, sub_sub_sub_cancel_right]
    rfl
  rw [Trial.scale, Trial.scale, ← sub_sub_sub_cancel_right _ _ 1,
    map_sub, h1, h2, ← map_sub, ← e, ← e]
  rfl

def cost (s : Scheme m) := 2 * (|s.cal.coeff| + 1)

theorem cost_pos (s : Scheme m) : 0 < cost s := by unfold cost; positivity

private theorem via_parts (s : Scheme m) {z : ℂ} (hδ : 0 ≤ δ)
    (h : ∀ c, |part c z| ≤ |s.cal.coeff| * δ) :
    ‖z‖ ≤ cost s * δ := by
  rw [cost]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans
    ((add_le_add (h false) (h true)).trans (by est [hδ]))

theorem Placed.compare (h : Placed s) (hu : r.Usable k l u.t u.ε)
    (hc : r.Close l u.t δ) (hd : 0 < δ) :
    ‖r.left.scale s - r.right.scale s‖ ≤ cost s * δ := by
  refine via_parts s hd.le (fun c => ?_)
  rw [h.diff hu c]
  exact bound_reading s (hc.gap u.tpos c h.q).norm_le (hc.gap u.tpos c h.p).norm_le

theorem Placed.small (h : Placed s) (p : Trial m)
    (hg : p.family.Good k u.t u.ε) :
    ‖p.scale s - 1‖ ≤ cost s * u.ε := by
  refine via_parts s u.εpos.le (fun c => ?_)
  have hv (v : Probe m) (hv : v.site ∈ v.edge.K) :
      ‖proj c (signal p v)‖ ≤ u.ε :=
    (proj_le ..).trans (hg.small p.arg v.edge false _ (tube_real u.tpos hv)).norm_le
  rw [Trial.scale, (h.model hg).2]
  exact bound_reading s (hv _ h.q) (hv _ h.p)

/-- Size small enough for the calibration to be safe. -/
def Safe (s : Scheme m) (k : ℕ) (u : Size) : Prop :=
  ∀ p : Trial m, p.family.Good k u.t u.ε → ‖p.scale s - 1‖ < 1 / 2

theorem Placed.safe (h : Placed s) (k : ℕ) : ∀ᶠ u in tiny, Safe s k u := by
  filter_upwards [tiny_mul (cost_pos s) (half_pos (half_pos one_pos))] with u hu
  exact fun p hg => (h.small p hg).trans_lt (hu.trans_lt (half_lt_self (half_pos one_pos)))

theorem Safe.real (hs : Safe s k u) (hg : A.Good k u.t u.ε)
    {p : A.P} (hp : p ∈ ball A.center A.width) :
    1 / 2 < s.factor (A.T p) ∧ s.factor (A.T p) < 2 := by
  have h : ‖A.scale s (ofReal p) - 1‖ < 1 / 2 :=
    hs ⟨A, ⟨_, Fam.real_zone.mpr hp⟩⟩ hg
  rw [A.scale_real, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  constructor <;> est [h]

theorem Safe.real_ne (hs : Safe s k u) (hg : A.Good k u.t u.ε)
    {p : A.P} (hp : p ∈ ball A.center A.width) : s.factor (A.T p) ≠ 0 :=
  ((half_pos one_pos).trans (hs.real hg hp).1).ne'

theorem Safe.norm (hs : Safe s k u) (p : Trial m)
    (hg : p.family.Good k u.t u.ε) : 1 / 2 < ‖p.scale s‖ := by
  est [hs p hg, show ‖(1 : ℂ)‖ = 1 from norm_one]

theorem Safe.ne (hs : Safe s k u) (p : Trial m)
    (hg : p.family.Good k u.t u.ε) : p.scale s ≠ 0 :=
  norm_pos_iff.mp ((half_pos one_pos).trans (hs.norm p hg))

end Scale

/-! ### Stability of dilations -/

theorem conformal {φ : E ≃ E} {b : ℝ} (h : Ratio φ b) (K : Set E) :
    Conformal φ K b :=
  ⟨fun _ _ => h.analytic.contDiffAt.analyticAt, fun _ _ => Eventually.of_forall h.preserves⟩

theorem bound_csmul {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : X → Y} {k : ℕ} {x : X}
    {C B : ℝ} (h : CBound k f x C) {z : ℂ} (hz : ‖z‖ ≤ B) :
    CBound k (fun y => z • f y) x (B * C) := by
  let L : Y →L[ℝ] Y := ContinuousLinearMap.lsmul ℝ ℂ z
  have hL : ‖L‖ ≤ ‖z‖ := L.opNorm_le_bound (norm_nonneg _) (fun y => (norm_smul z y).le)
  exact (h.clm L).mono (mul_le_mul_of_nonneg_right (hL.trans hz) h.nonneg)

def dilation (s : Scheme m) (b : Bool) : Obs m := fun T => orient b (dil (s.factor T))

def sign (b : Bool) : ℤ := if b then -1 else 1

namespace Scale

variable {A : Fam m} {u : Size} {k : ℕ}

private def scalar (b : Bool) (z : ℂ) : ℂ := if b then z⁻¹ else z

private theorem dilation_model (h : Placed s) (hs : Safe s k u)
    (hg : A.Good k u.t u.ε) (b : Bool) {t : ℝ} {K : Set E} :
    A.Model t K (dilation s b) (fun p z => scalar b (A.scale s p) • z) := by
  constructor
  · intro z hz
    have ha : AnalyticAt ℂ (fun y : Cplx A.P × Ec => scalar b (A.scale s y.1)) z := by
      have hh := ((h.model hg).1 z.1 hz.1).comp (x := z) analyticAt_fst
      cases b
      · exact hh
      · exact hh.inv (hs.ne ⟨A, ⟨_, hz.1⟩⟩ hg)
    exact ha.smul analyticAt_snd
  · intro p x hp _
    have hn := hs.real_ne hg (Fam.real_zone.mp hp)
    rw [A.scale_real, dilation]
    cases b
    · rw [orient_false, dil_apply hn, ofReal_smul, ← Complex.coe_smul]
      rfl
    · rw [orient_true, dil_symm_apply hn, ofReal_smul, ← Complex.coe_smul, Complex.ofReal_inv]
      rfl

private theorem dilation_exact (h : Placed s) (hs : Safe s k u)
    (p : Trial m) (hg : p.family.Good k u.t u.ε) (b : Bool) (z : Ec) :
    p.eval (dilation s b) z = scalar b (p.scale s) • z :=
  (dilation_model h hs hg b (K := univ)).eq p.arg.property
    (tube_mem.mpr ⟨0, trivial, lt_add_one _⟩)

theorem dilation_forward (h : Placed s) (hs : Safe s k u)
    (p : Trial m) (hg : p.family.Good k u.t u.ε) (z : Ec) :
    p.eval (dilation s false) z = p.scale s • z :=
  dilation_exact h hs p hg false z

private theorem scalar_diff {x y : ℂ} {C : ℝ} (hx : 1 / 2 < ‖x‖) (hy : 1 / 2 < ‖y‖)
    (hd : ‖x - y‖ ≤ C) (b : Bool) : ‖scalar b x - scalar b y‖ ≤ 4 * C := by
  have hp := half_pos (show (0 : ℝ) < 1 from one_pos)
  cases b
  · change ‖x - y‖ ≤ _
    est [hd]
  · change ‖x⁻¹ - y⁻¹‖ ≤ _
    rw [inv_sub_inv (norm_pos_iff.mp (hp.trans hx)) (norm_pos_iff.mp (hp.trans hy)),
      norm_div, norm_sub_rev, norm_mul]
    est [hx, hy, hd]

private theorem dilation_ratio {T : Table m} (hn : s.factor T ≠ 0) (b : Bool) :
    Ratio (dilation s b T) ((s.factor T ^ 2) ^ sign b) := by
  cases b
  · rw [show sign false = 1 by rfl, zpow_one]
    exact ratio_dil hn
  · have hi := inv_ne_zero hn
    have eq : dilation s true T = dil (s.factor T)⁻¹ :=
      Equiv.ext (fun x => (dil_symm_apply hn x).trans (dil_apply hi x).symm)
    rw [show sign true = -1 by rfl, zpow_neg_one, eq, ← inv_pow]
    exact ratio_dil hi

theorem stable_dilation (h : Placed s) (b : Bool) {K : Set E} (hK : IsCompact K)
    {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Stable k a K (dilation s b) (fun T => (s.factor T ^ 2) ^ sign b) := by
  have hs := h.safe k
  refine ⟨ha, hK, ?_, ?_, ?_, ?_⟩
  · rw [dilation, s.factor_nominal, dil_one]
    cases b <;> exact Entire.id
  · filter_upwards [hs] with u hu
    exact fun hg => (dilation_model h hu hg b).evol
  · filter_upwards [hs] with u hu
    intro A hg p hp
    exact conformal (dilation_ratio (hu.real_ne hg hp) b) K
  · obtain ⟨B, hB⟩ := ((real_compact hK).cthickening (r := 1)).isBounded.subset_ball 0
    let M := max 1 B
    refine ⟨M * (4 * cost s),
      mul_pos (lt_max_of_lt_left one_pos) (mul_pos (by norm_num) (cost_pos s)), ?_⟩
    filter_upwards [hs, (tiny_width ha).eventually (eventually_Ioc one_pos)]
      with u hu ht
    intro r l δ hr hc hd z hz
    have hzB := hB (thickening_subset_cthickening _ _ (thickening_mono ht.2 _ hz))
    rw [mem_ball, dist_zero_right] at hzB
    have hId : CBound l (fun y => y) z M :=
      CBound.id.mono (max_le_max le_rfl hzB.le)
    have hdiff := scalar_diff (hu.norm _ hr.left) (hu.norm _ hr.right) (h.compare hr hc hd) b
    rw [mul_assoc, mul_assoc, mul_comm M]
    refine (bound_csmul hId hdiff).congr (Eventually.of_forall fun y => ?_)
    rw [Pair.diff, Pi.sub_apply, dilation_exact h hu _ hr.left,
      dilation_exact h hu _ hr.right, ← sub_smul]

end Scale

/-! ## Moves -/

variable {a b σ : ℝ} {φ : PC d ≃ PC d} {k : ℕ}
  {K L : Set (PC d)} {f g : Obs m} {R S : Table m → ℝ} {j : Move m}

/-- A fixed chart. -/
structure Chart (φ : E ≃ E) (σ : ℝ) : Prop where
  ratio : Ratio φ σ
  entire : Entire φ
  entire_symm : Entire φ.symm

theorem Chart.refl : Chart (Equiv.refl E) 1 :=
  ⟨IsChart.refl _, Entire.id, Entire.id⟩

theorem Chart.symm (h : Chart φ σ) : Chart φ.symm σ⁻¹ :=
  ⟨h.ratio.symm (isSymp_std d), h.entire_symm, h.entire⟩

/-- View the result through the placement. -/
def mark (f : Obs m) (φ : E ≃ E) : Obs m := post f (fun _ => φ)

theorem Chart.stable (h : Chart φ σ) (ha : 0 < a) (hK : IsCompact K) (k : ℕ) :
    Stable (m := m) k a K (fun _ => φ) (fun _ => σ) :=
  stable_fixed h.entire (conformal h.ratio K) ha hK k

theorem Stable.mark (h : Stable k a K f R) (hk : 1 ≤ k) (hc : Chart φ σ) :
    Stable k a K (mark f φ) (fun T => σ * R T) :=
  h.post_any hk (fun _ hb _ hK => hc.stable hb hK k)

theorem mark_nominal (hf : f nominal = Equiv.refl _) (φ : E ≃ E) :
    mark f φ nominal = φ :=
  congrArg (·.trans φ) hf

theorem eval_mark {t : ℝ} (hc : Chart φ σ) (p : Trial m)
    (hf : p.family.Evol t K f) {z : Ec} (hz : z ∈ tube t K) :
    p.eval (mark f φ) z = extend φ (p.eval f z) := by
  have hm : p.family.Model t K (mark f φ) (fun p' => extend φ ∘ p.family.eval f p') := by
    refine ⟨fun z hz => (hc.entire _).comp (hf z hz), fun y x _ _ => ?_⟩
    rw [Function.comp_apply, p.family.eval_real, extend_ofReal]
    rfl
  exact hm.eq p.arg.property hz

/-! ### Anatomy -/

def placement : Move m → E ≃ E
  | .read r _ => r.before
  | .inflate φ _ => φ

def flag : Move m → Bool
  | .read _ q | .inflate _ q => q

/-- The observation on the other side of the placement. The bool allows
considering both directions regardless of the move flag. -/
def primitive (s : Scheme m) : Move m → Bool → Obs m
  | .read r _ => lookup r.edge
  | .inflate _ _ => dilation s

/-- Bookkeeping: ratio is given by this power of `(s.factor T)^2`. -/
def power : Move m → Bool → ℤ
  | .read .. => fun _ => 0
  | .inflate .. => sign

def weight (j : Move m) := power j (flag j)

def factorPower (s : Scheme m) (i : ℤ) (T : Table m) := (s.factor T ^ 2) ^ i

@[simp]
theorem factorPower_zero : factorPower s 0 = fun _ => 1 :=
  funext (fun _ => zpow_zero _)

theorem factorPower_one (s : Scheme m) (T : Table m) :
    factorPower s 1 T = s.factor T ^ 2 := zpow_one _

theorem primitive_nominal (s : Scheme m) (j : Move m) (q : Bool) :
    primitive s j q nominal = Equiv.refl _ := by
  cases j
  · exact orient_nominal ..
  · rw [primitive, dilation, s.factor_nominal, dil_one]; cases q <;> rfl

def advance (s : Scheme m) (f : Obs m) (j : Move m) : Obs m :=
  fun T => (f T).trans (s.move T j)

theorem advance_eq (s : Scheme m) (f : Obs m) (j : Move m) :
    advance s f j =
      mark (post (mark f (placement j)) (primitive s j (flag j))) (placement j).symm := by
  cases j <;> rfl

/-- Nominal legality for a move. -/
def Legal (a : ℝ) (K : Set E) : Move m → Prop
  | .read r _ => (∃ σ, Chart r.before σ) ∧ Enters a K 1 r.edge.K r.before
  | .inflate φ _ => ∃ σ, Chart φ σ

/-- A detailed certificate with the target domain spelled out. -/
structure Frame (s : Scheme m) (k : ℕ) (a : ℝ) (K : Set E)
    (j : Move m) (σ b : ℝ) (L : Set E) : Prop where
  chart : Chart (placement j) σ
  enters : Enters a K b L (placement j)
  stable (q : Bool) : Stable k b L (primitive s j q) (factorPower s (power j q))

structure Setup (s : Scheme m) (k : ℕ) (a : ℝ) (K : Set E) : Prop where
  order : 1 ≤ k
  edge (e : m.Edge) : IsCompact e.K
  cal : Scale.Placed s
  pos : 0 < a
  compact : IsCompact K

theorem Setup.frame_read (h : Setup s k a K) {r : Read m} {q : Bool}
    (hc : Chart r.before σ) (he : Enters a K 1 r.edge.K r.before) :
    Frame s k a K (.read r q) σ 1 r.edge.K where
  chart := hc
  enters := he
  stable := by
    intro q
    rw [power, factorPower_zero]
    exact stable_lookup k _ q (h.edge _)

theorem Setup.frame_inflate (h : Setup s k a K) {q : Bool}
    (hc : Chart φ σ) :
    ∃ b L, Frame s k a K (.inflate φ q) σ b L := by
  obtain ⟨b, hb, L, hL, he⟩ := (hc.stable (m := m) h.pos h.compact k).exists_enters
  exact ⟨b, L, hc, he, fun q => Scale.stable_dilation h.cal q hL hb k⟩

theorem Setup.frame (h : Setup s k a K) (hj : Legal a K j) :
    ∃ σ b L, Frame s k a K j σ b L := by
  cases j with
  | read r q =>
    obtain ⟨⟨_, hc⟩, he⟩ := hj
    exact ⟨_, _, _, h.frame_read hc he⟩
  | inflate φ q =>
    obtain ⟨_, hc⟩ := hj
    exact ⟨_, h.frame_inflate hc⟩

/-- Propagate stability along a move, at fixed width multiplier. The
incoming observation is nominally identity, so legality validates entry
after postcomposing with the placement. -/
theorem Setup.advance (h : Setup s k a K) (hj : Legal a K j)
    {i : ℤ} (hf : Stable k a K f (factorPower s i)) (hn : f nominal = Equiv.refl _) :
    Stable k a K (advance s f j) (factorPower s (i + weight j)) := by
  obtain ⟨σ, b, L, hj⟩ := h.frame hj
  have he : Enters a K b L (mark f (placement j) nominal) :=
    (mark_nominal hn _).symm ▸ hj.enters
  rw [advance_eq]
  refine (((hf.mark h.order hj.chart).trans (hj.stable _) h.order he).mark
    h.order hj.chart.symm).change ?_
  filter_upwards [h.cal.safe k] with _ hu
  intro A hg p hp
  dsimp only [weight, factorPower]
  rw [zpow_add₀ (pow_ne_zero _ (hu.real_ne hg hp)),
    mul_left_comm _ σ, inv_mul_cancel_left₀ hj.chart.ratio.ne, mul_comm]

/-! ### Exact forward equation, also for inverse moves -/

/-- Forward equation in the placement coordinates. -/
def Aligned (s : Scheme m) (j : Move m) (f g : Obs m) :=
  mark g (placement j) = post (mark f (placement j)) (primitive s j false)

theorem mark_advance (s : Scheme m) (f : Obs m) (j : Move m) :
    mark (advance s f j) (placement j) =
      post (mark f (placement j)) (primitive s j (flag j)) := by
  rw [advance_eq]
  ext T x : 2
  exact (placement j).apply_symm_apply _

theorem aligned_pos (hf : flag j = false) : Aligned s j f (advance s f j) := by
  rw [Aligned, mark_advance, hf]

theorem aligned_neg (hf : flag j = true) : Aligned s j (advance s f j) f := by
  rw [Aligned, mark_advance, hf]
  ext T x : 2
  cases j <;> exact (Equiv.apply_symm_apply _ _).symm

/-! ### Paths -/

/-- Execution of any move list. -/
def path (s : Scheme m) (l : List (Move m)) : Obs m :=
  fun T => run (s.move T) l

theorem path_nominal (s : Scheme m) (l : List (Move m)) :
    path s l nominal = Equiv.refl _ :=
  s.run_nominal l

theorem path_extend (s : Scheme m) (l : List (Move m)) (j : Move m) :
    path s (l ++ [j]) = advance s (path s l) j :=
  funext fun _ => run_append _ _ _

def total (l : List (Move m)) := (l.map weight).sum

theorem total_append (u l : List (Move m)) :
    total (u ++ l) = total u + total l := by simp only [total, List.map_append, List.sum_append]

theorem total_cons (j : Move m) (l : List (Move m)) :
    total (j :: l) = weight j + total l := rfl

theorem total_extend (l : List (Move m)) (j : Move m) :
    total (l ++ [j]) = total l + weight j := by
  rw [total_append, total_cons, show total ([] : List (Move m)) = 0 by rfl, add_zero]

theorem weight_reverse (j : Move m) : weight j.reverse = -weight j := by
  cases j with
  | read => rfl
  | inflate _ b => cases b <;> rfl

theorem total_undo (l : List (Move m)) : total (undo l) = -total l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have e : undo (j :: l) = undo l ++ [j.reverse] := by
      rw [undo, List.reverse_cons, List.map_append]; rfl
    rw [e, total_extend, weight_reverse, ih, total_cons, neg_add_rev]

theorem total_pre (l : List (Move m)) (φ : E ≃ E) :
    total (l.map (Move.pre φ)) = total l := by
  unfold total
  rw [List.map_map, show weight ∘ Move.pre φ = weight (m := m) by funext j; cases j <;> rfl]

theorem total_insertions (l : List (Read m)) : total (insertions l) = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ((congrArg ((0 : ℤ) + ·) ih).trans (zero_add _))

open Scheme in
theorem total_correct (s : Scheme m) (p : m.Phase) : total (s.correct p) = 1 := by
  rw [correct, total_cons, total_insertions, add_zero]; rfl

theorem total_script (s : Scheme m) (e : m.Edge) (b : Bool) :
    total (s.script e b) = 0 := by
  have h : total (s.script e false) = 0 := by
    simp only [Scheme.script, Bool.false_eq_true, ↓reduceIte, total_append, total_correct,
      total_insertions, total_undo, total_pre, add_zero, add_neg_cancel]
  cases b
  · exact h
  · exact (total_undo (s.script e false)).trans (by rw [h, neg_zero])

def PathOK (a : ℝ) (K : Set E) (l : List (Move m)) := ∀ j ∈ l, Legal a K j

theorem Setup.path (h : Setup s k a K) {l : List (Move m)} (hl : PathOK a K l) :
    Stable k a K (path s l) (factorPower s (total l)) := by
  induction l using List.reverseRecOn with
  | nil =>
    change Stable _ _ _ _ (factorPower s 0)
    rw [factorPower_zero]
    exact Chart.refl.stable h.pos h.compact k
  | append_singleton l j ih =>
    obtain ⟨hl, hj⟩ := List.forall_mem_append.mp hl
    rw [path_extend, total_extend]
    exact h.advance (hj j (by simp)) (ih hl) (path_nominal s l)

variable {l u : List (Move m)}

theorem PathOK.sub (h : PathOK a K l) (hu : u ⊆ l) : PathOK a K u :=
  fun _ hx => h _ (hu hx)

/-! ### Simultaneous assertions for prefixes -/

section
variable {X ι : Type*} {l u : List X} {x : X}

theorem prefix_of_step (h : u ++ [x] <+: l) : u <+: l := (List.prefix_append ..).trans h

theorem mem_of_step (h : u ++ [x] <+: l) : x ∈ l :=
  h.subset (List.mem_append.mpr (.inr List.mem_cons_self))

theorem eventually_step {F : Filter ι} {P : ι → List X → X → Prop}
    (h : ∀ u x, u ++ [x] <+: l → ∀ᶠ i in F, P i u x) :
    ∀ᶠ i in F, ∀ u x, u ++ [x] <+: l → P i u x := by
  have : ∀ᶠ i in F, ∀ u ∈ l.inits, ∀ x ∈ l, u ++ [x] <+: l → P i u x :=
    (eventually_all_finite l.inits.finite_toSet).mpr fun u _ =>
      (eventually_all_finite l.finite_toSet).mpr fun x _ => eventually_all.mpr (h u x)
  exact this.mono fun _ hh u x hu =>
    hh u ((List.mem_inits ..).mpr (prefix_of_step hu)) x (mem_of_step hu) hu

end

private def ClearAt (s : Scheme m) (θ : ℝ) (K : Set E)
    (T : Table m) (u : List (Move m)) : Move m → Prop
  | .read r _ =>
    let f := mark (path s u) r.before T
    MapsTo f K (interior r.edge.K) ∧
      (∀ x ∈ K, AnalyticAt ℝ f x) ∧ Contracts f K θ
  | .inflate .. => True

/-- Checking clearances. -/
theorem Setup.clear (h : Setup s k a K) (hl : PathOK a K l)
    {θ : ℝ} (hθ : 0 < θ)
    (hd : ∀ r b, Move.read r b ∈ l → Contracts r.before K (θ / 2)) :
    ∀ᶠ v in tiny, ∀ {A : Fam m}, A.Good k v.t v.ε →
      s.Clear (A.T A.center) l K θ := by
  suffices hs : ∀ᶠ v in tiny, ∀ u j, u ++ [j] <+: l →
      ∀ {A : Fam m}, A.Good k v.t v.ε → ClearAt s θ K (A.T A.center) u j from
    hs.mono fun _ hv _ hg u r b hr => hv u (.read r b) hr hg
  refine eventually_step ?_
  intro u j hj
  cases j with
  | inflate => exact Eventually.of_forall fun _ _ _ => trivial
  | read r b =>
    have hr := mem_of_step hj
    obtain ⟨⟨_, hc⟩, he⟩ := hl _ hr
    have hs := (h.path (hl.sub (prefix_of_step hj).subset)).mark h.order hc
    have hm := hs.maps (U := interior r.edge.K) isOpen_interior
      (by rw [mark_nominal (path_nominal ..)]; exact he.maps)
    have hd := hs.contracts h.order hθ
      (by rw [mark_nominal (path_nominal ..)]; exact hd r b hr)
    filter_upwards [hs.ratio, hm, hd] with _ hs hm hd
    intro A hg
    have hx := mem_ball_self (x := A.center) A.width_pos
    exact ⟨hm hg _ hx, (hs hg _ hx).analytic, hd hg _ hx⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract
