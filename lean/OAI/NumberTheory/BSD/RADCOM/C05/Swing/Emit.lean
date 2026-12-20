module

public import OAI.Algebra.Order.MultiplicationBounds
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Trial

/-!
# The pulse of a run

We send two shots with given parameters, to the base and the endpoint.
Their readings in excess of proportional sharing, scaled, give the pulse.

Here we derive the high, integrable and release laws. Also the essential
one-sided estimates on the readings at each endpoint: lower bounds at both
from further-shifted rank, and an upper bound at the far endpoint (using
a substitute term). This is where the two-point synchronization properties
are used.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open Energy Matrix MeasureTheory

variable {B : Blocks} {v : Dims B}

private lemma range_pd {X : Form v} (hx : X.PD) {b : B} :
    Function.Surjective ((X b).mat.mulVec) := by
  change Function.Surjective ((X b).mat.mulVecLin)
  rw [← LinearMap.range_eq_top, ← LinearMap.ker_eq_bot_iff_range_eq_top]
  rw [LinearMap.ker_eq_bot']
  intro y hy
  change (X b).mat *ᵥ y = 0 at hy
  by_contra h
  have := hx b y h
  rw [SymMat.ev_eq, hy, dotProduct_zero] at this
  exact lt_irrefl _ this

private lemma source_eq {X : Form v} (hx : X.PD) {b : B} {u : v b → ℝ} {L : ℝ}
    (hp : 0 < L) (hl : L ≤ 1/2)
    (hle : (3:ℝ) • L⁻¹ • Form.sq v b u ≤ X) :
    ∃ a L₀, 0 < L₀ ∧ L₀ < 1 ∧ L⁻¹ • u = (X b).mat *ᵥ a ∧
      L⁻¹ - L₀⁻¹ = X.ev b a a := by
  obtain ⟨a, ha⟩ := range_pd hx (L⁻¹ • u)
  rw [Form.le_iff] at hle
  have ev : (X b).ev a a = L⁻¹ * (u ⬝ᵥ a) := by
    rw [SymMat.ev_eq, ha, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have z := SymMat.le_iff.mp (hle b) a
  simp only [Form.smul_apply, Form.sq_eq, Form.single_same, map_smul,
    LinearMap.smul_apply, smul_eq_mul, SymMat.ev_sq, ev] at z
  rw [mul_left_comm] at z
  have z' := le_of_mul_le_mul_left z (inv_pos.mpr hp)
  have lo : (1:ℝ)/2 < 1 - (u ⬝ᵥ a) := by nlinarith
  have hpos := hp.trans_le (hl.trans lo.le)
  refine ⟨a, L / (1 - (u ⬝ᵥ a)), div_pos hp hpos, (div_lt_one hpos).mpr (hl.trans_lt lo),
    ha.symm, ?_⟩
  rw [Form.ev_eq, ev, inv_div, div_eq_mul_inv]
  ring

namespace Trial.Run

variable {O : Orchard v} {P : O.Path} {H : P.Hull}
  {A : Trial H} (R : A.Run)

def shot (X : Form v) (k : Params v A.b) : Shot v A.b :=
  ⟨R.s • X, Real.sqrt R.s • k.1, k.2⟩

def excess (X : Form v) (k : Params v A.b) (U : O.Term) : ℝ :=
  (R.read (R.shot X k) U - k.2 * A.S.r (R.s • X) R.stage U) / R.s

/-- The pulse. -/
def pulse : Pulse v A.b where
  s := R.s
  a k t := R.excess A.D k (R.pick t)
  z k t := R.excess 0 k (R.pick t)
  q k t := (R.excess A.D k (R.pick t) - R.excess 0 k (R.pick t))/R.s +
    A.Q.net t (R.excess A.D k) (R.pick t)
  r t := O.r R.stage (R.pick t)

lemma excess_eq (X k U) :
    R.s * R.excess X k U =
      R.read (R.shot X k) U - k.2 * A.S.r (R.s • X) R.stage U :=
  mul_div_cancel₀ _ R.pos.ne'

lemma q_eq (k t) :
    R.pulse.q k t = (R.pulse.a k t - R.pulse.z k t)/R.s +
      A.Q.net t (R.excess A.D k) (R.pick t) := rfl

lemma bend_eq (X k) :
    (R.shot X k).L⁻¹ • Form.sq v A.b (R.shot X k).u = R.s • bend k := by
  simp [shot, Form.sq, bend, quad, -Form.xy_self, smul_smul,
    Real.mul_self_sqrt R.pos.le, mul_comm]

lemma src (X k) : (R.shot X k).src = R.s • (X + bend k) := by
  rw [Shot.src, R.bend_eq, smul_add]
  rfl

variable {k : Params v A.b}

lemma range (hk : Valid A.D k) {X} (hx : 0 ≤ X) (hx' : X ≤ A.D) :
    A.S.Range 1 (R.shot X k) := by
  have tgt := R.small.mem hx (hx'.trans R.small.le_add)
  have srcm := R.small.mem (add_nonneg hx hk.bend_nonneg) (add_le_add hx' hk.bend_le)
  refine ⟨⟨hk.pos, hk.half.trans_lt (by norm_num), tgt, by rwa [src], ?_⟩, ?_⟩
  · intro a
    rw [src]
    have g := A.fits.gain tgt srcm (smul_le_smul_of_nonneg_left
      (le_add_of_nonneg_right hk.bend_nonneg) R.pos.le) (A.fits.fresh_piece R.stage {a})
    rw [(A.fits.ranks tgt).r_piece, (A.fits.ranks srcm).r_piece, smul_add,
      add_sub_cancel_left, ← smul_add] at g
    have f := R.small.fee_le (smul_le_smul_of_nonneg_left
      (hk.bend_le.trans R.small.le_add) R.pos.le)
    change k.2 * _ ≤ A.S.w (R.s • X) a
    have nn := ((A.fits.ranks srcm).w_pos a).le
    linarith only [g, mul_le_mul_of_nonneg_right f nn,
      mul_le_mul_of_nonneg_right hk.half nn]
  · change ‖Real.sqrt R.s • k.1‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (Real.sqrt_le_one.mpr R.small.le) (norm_nonneg _) hk.small

lemma range₀ (hk : Valid A.D k) : A.S.Range 1 (R.shot 0 k) :=
  R.range hk le_rfl R.small.nonneg

lemma range₁ (hk : Valid A.D k) : A.S.Range 1 (R.shot A.D k) :=
  R.range hk R.small.nonneg le_rfl

/-- Lower bound via inclusion of the compared images. -/
lemma excess_lower (hk : Valid A.D k) {X} (hx : 0 ≤ X) (hx' : X ≤ A.D) {U}
    (hu : O.Fresh R.stage U) :
    k.2 * (A.S.r (R.s • (X+bend k)) R.stage U - A.S.r (R.s • X) R.stage U) ≤
      R.s * R.excess X k U := by
  rw [R.excess_eq, ← R.src, mul_sub]
  exact sub_le_sub (R.sync.lower (R.range hk hx hx') hu) le_rfl

/-- Exact on the total term. -/
lemma excess_top (hk : Valid A.D k) {X} (hx : 0 ≤ X) (hx' : X ≤ A.D) :
    R.s * R.excess X k ⊤ =
      k.2 * (A.S.r (R.s • (X+bend k)) R.stage ⊤ - A.S.r (R.s • X) R.stage ⊤) := by
  rw [R.excess_eq, ← R.src, mul_sub, R.sync.top (R.range hk hx hx')]
  rfl

/-- Source estimate at the far endpoint, using a possibly larger term V
of the same rank at zero. -/
lemma source (hk : Valid A.D k) {U} (hu : O.Fresh R.stage U) :
    ∃ j V, R.stage ≤ j ∧ O.Fresh j V ∧ U ≤ V ∧ O.r j V = O.r R.stage U ∧
      A.gain R.s A.D R.stage U + R.excess A.D k U / k.2 ≤
        A.gain R.s (A.D+bend k) j V := by
  let c := R.shot A.D k
  have srcpd : c.src.PD := by rw [R.src]; exact (hk.add_pd A.pd).smul R.pos
  have le : (3:ℝ) • c.L⁻¹ • Form.sq v A.b c.u ≤ c.src := by
    rw [R.bend_eq, R.src, smul_comm]
    apply smul_le_smul_of_nonneg_left _ R.pos.le
    rw [show (3:ℝ) = 2 + 1 by norm_num, add_smul, one_smul]
    refine add_le_add ?_ le_rfl
    apply (smul_le_smul_of_nonneg_left hk.le (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    exact smul_inv_smul₀ (by norm_num) _
  obtain ⟨a, L₀, hp, hl, e₁, e₂⟩ := source_eq srcpd hk.pos hk.half le
  obtain ⟨j, V, hj, hv, r, ri, bound⟩ :=
    R.sync.source a L₀ (R.range₁ hk) hp hl e₁ e₂ hu
  have rr : O.r j (U ⊔ V) = O.r R.stage U := by
    linarith only [r, ri, A.basic.r_val j U V, A.basic.r_stable hj hu]
  refine ⟨j, U ⊔ V, hj, A.fits.fresh_sup (A.fits.fresh_mono hj hu) hv, le_sup_left, rr, ?_⟩
  have bw := bound.trans (mul_le_mul_of_nonneg_left
    ((A.fits.ranks (R.range₁ hk).src).r_mono j (show V ≤ U ⊔ V from le_sup_right))
    (R.range₁ hk).pos.le)
  rw [R.src] at bw
  apply le_of_mul_le_mul_left _ R.pos
  rw [mul_add, A.gain_eq R.pos, A.gain_eq R.pos, rr, ← mul_div_assoc,
    R.excess_eq, ← le_sub_iff_add_le', div_le_iff₀ hk.pos]
  change _ ≤ k.2 * _ at bw
  linarith only [bw]

/-- Joint representation for the two readings; k' used at the base. -/
structure Target (k k' : Params v A.b) where
  j : O.Stage
  V : O.Term
  later : R.stage ≤ j
  fresh : O.Fresh j V
  base {U} : O.Fresh R.stage U → R.read (R.shot 0 k') U = O.r j (V ⊓ U)
  far {U} : O.Fresh R.stage U → R.read (R.shot A.D k) U =
    A.S.r (R.s • A.D) j (V ⊓ U)

lemma target_tilt (hk : Valid A.D k)
    {w} (hk' : Valid A.D (tilt A.D R.s k w)) :
    Nonempty (R.Target k (tilt A.D R.s k w)) := by
  have heq : (R.shot A.D k).u - (R.shot 0 (tilt A.D R.s k w)).u =
      ((R.shot A.D k).X A.b).mat *ᵥ (Real.sqrt R.s • w) := by
    simp [shot, tilt, smul_sub, smul_smul, mul_comm, smul_mulVec, mulVec_smul]
  have heq' : (R.shot 0 (tilt A.D R.s k w)).L - (R.shot A.D k).L =
      (R.shot A.D k).X.ev A.b (Real.sqrt R.s • w) (Real.sqrt R.s • w) := by
    simp [shot, tilt]
    linear_combination -R.s * A.D.ev A.b w w * Real.sq_sqrt R.pos.le
  obtain ⟨j,V,hj,hv,m⟩ := R.sync.target _ (R.range₀ hk') (R.range₁ hk)
    (by simp [shot]) heq heq'
  exact ⟨⟨j, V, hj, hv, fun hu => (m hu).1, fun hu => (m hu).2⟩⟩

lemma target (hk : Valid A.D k) : Nonempty (R.Target k k) := by
  simpa only [tilt_zero] using R.target_tilt hk (w := 0) (by rwa [tilt_zero])

lemma high_q (hk : Valid A.D k) : R.pulse.q k A.h = 0 := by
  obtain ⟨T⟩ := R.target hk
  have h₀ : R.excess 0 k ⊥ = 0 := by
    rw [excess, T.base (A.fits.fresh_bot _)]
    simp [A.fits.r_zero, A.basic.r_bot]
  have h₁ : R.excess A.D k ⊥ = 0 := by
    rw [excess, T.far (A.fits.fresh_bot _)]
    simp [(A.fits.ranks R.small.endpoint).r_bot]
  simp [pulse, R.high, h₀, h₁, A.Q.net_bot _ h₁]

namespace Target

variable {k' : Params v A.b} {R} (T : R.Target k k')

lemma at_far {U} (hu : O.Fresh R.stage U) :
    A.S.r (R.s • A.D) T.j (T.V ⊓ U) =
      R.s * R.excess A.D k U + k.2 * A.S.r (R.s • A.D) T.j U := by
  rw [R.excess_eq, T.far hu, (A.fits.ranks R.small.endpoint).r_stable T.later hu,
    sub_add_cancel]

lemma rate {t} (ht : t ∈ A.window) :
    R.s * R.pulse.a k t = (A.game R.s R.n).rate T.j R.pick T.V k.2 t := by
  simp only [pulse, Game.rate, game]
  rw [T.at_far (R.fresh ht), add_sub_cancel_right]

lemma at_base {U} (hu : O.Fresh R.stage U) :
    O.r T.j (T.V ⊓ U) =
      R.s * R.excess 0 k' U + k'.2 * O.r R.stage U := by
  rw [R.excess_eq, T.base hu, smul_zero, A.fits.r_zero, sub_add_cancel]

lemma net {U} (hu : O.Fresh R.stage U) (t) :
    let r := A.S.r (R.s • A.D) T.j
    A.Q.net t r (T.V ⊓ U) =
      R.s * A.Q.net t (R.excess A.D k) U + k.2 * A.Q.net t r U := by
  simp only [Charge.net, inf_assoc, T.at_far hu,
    T.at_far (A.fits.fresh_inf hu (R.ready _))]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [mul_left_comm (A.Q.c _) R.s, mul_left_comm (A.Q.c _) k.2]
  ring

lemma ob {w} (e : k' = tilt A.D R.s k w) {t} (ht : t ∈ A.window) :
    (A.game R.s R.n).ob T.j R.pick T.V k.2 t =
      R.s * R.pulse.tilted A.D k w t := by
  have hu := R.fresh ht
  simp only [Game.ob, game, obj, gain]
  rw [T.at_far hu, T.at_base hu, T.net hu, A.basic.r_stable T.later hu]
  unfold Pulse.tilted
  change _ = R.s * (R.pulse.q k t - (_ + (R.pulse.z (tilt A.D R.s k w) t - _) / R.s))
  rw [← e]
  simp only [pulse]
  rw [show k'.2 = k.2 + R.s^2 * A.D.ev A.b w w by rw [e]; rfl]
  field_simp [R.pos.ne']
  ring

end Target

lemma integrable (hk : Valid A.D k) :
    IntervalIntegrable (R.pulse.a k) volume A.l A.h := by
  obtain ⟨T⟩ := R.target hk
  have hi := (R.play.integrable T.j T.V k.2).div_const R.s
  refine hi.congr ?_
  intro t ht
  dsimp only
  apply (div_eq_iff R.pos.ne').mpr
  rw [mul_comm]
  refine (T.rate ?_).symm
  change t ∈ Set.uIoc A.l A.h at ht
  rw [Set.uIoc_of_le A.covers.lt.le] at ht
  exact ⟨ht.1.le, ht.2⟩

lemma release (hk : Valid A.D k) {w} (hk' : Valid A.D (tilt A.D R.s k w))
    {t u : ℝ} (ht : A.l ≤ t) (le : t ≤ u) (hu : u ≤ A.h) :
    R.pulse.tilted A.D k w t - R.pulse.tilted A.D k w u ≤
      (∫ v in t..u, R.pulse.a k v) + R.s := by
  obtain ⟨T⟩ := R.target_tilt hk hk'
  apply le_of_mul_le_mul_left _ R.pos
  rw [mul_sub, ← T.ob rfl ⟨ht, le.trans hu⟩, ← T.ob rfl ⟨ht.trans le, hu⟩,
    mul_add, ← sq, ← intervalIntegral.integral_const_mul]
  apply (R.play.release T.later T.fresh ⟨hk.pos.le, hk.one⟩ ht le hu).trans_eq
  apply congrArg (· + R.s^2)
  refine intervalIntegral.integral_congr fun v hv => (T.rate ?_).symm
  rw [Set.uIcc_of_le le] at hv
  exact ⟨ht.trans hv.1, hv.2.trans hu⟩

lemma release_plain (hk : Valid A.D k)
    {t u : ℝ} (ht : A.l ≤ t) (le : t ≤ u) (hu : u ≤ A.h) :
    R.pulse.q k t - R.pulse.q k u ≤ (∫ v in t..u, R.pulse.a k v) + R.s := by
  simpa [Pulse.tilted, tilt_zero] using
    R.release hk (w := 0) (by rwa [tilt_zero]) ht le hu

end Trial.Run
end OAI.NumberTheory.BSD.RADCOM.Orchard
