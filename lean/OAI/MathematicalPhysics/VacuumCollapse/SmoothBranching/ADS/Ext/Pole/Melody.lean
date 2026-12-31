module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole.Ladder

/-!
# One oscillatory packet

Supply the ladder hypotheses from squarefree solutions. For strict
subchannels of either exceptional half the exact axial metric slice
is crucial. For other proper channels we can use crude estimates,
but need a divisor bound and Cauchy widths, also with respect to
stencil nodes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open ZoomCalc
open scoped Matrix

open Solo (Cyan Swatch Scene Line Band)
open Finset (univ)
open Slit

variable {σ : Type} [Fintype σ] [DecidableEq σ]
variable {I S J : Finset σ}

omit [Fintype σ] in
theorem split_prod {R} [CommMonoid R] (f : σ → R) (e : J ⊆ S) :
    (∏ i ∈ J, f i) * (∏ i ∈ S \ J, f i) = ∏ i ∈ S, f i := by
  rw [mul_comm, Finset.prod_sdiff e]

variable [Zoom]

namespace Cue

variable (a : Cue σ) (c : Solo.Scene)

/-- Covariant and contravariant coefficients with just the phase stripped. -/
def cov (S : Finset σ) (x : Vec) : CM := c.enh S • a.line.y c S x
def con (S : Finset σ) (x : Vec) : CM := c.enh S • a.line.u c S x

def pitch (c : Solo.Scene) : KC := KC.I * c.n

def note (S : Finset σ) : Note where
  vel x := pitch c • a.k S x
  H := kinetic (a.con c S)

def ladder (d : Slit) (I : Finset σ) : Ladder σ :=
  ⟨d, I, a.note c⟩

def out (d : Slit) (I : Finset σ) (live : Bool) (u : Vec) : KC :=
  a.line.payment d.z * (a.ladder c d I).output live (d.z, u)

/-- The two tips. -/
def End (I J : Finset σ) : Prop := J = I ∨ J = Iᶜ

def axis : CV := Pi.single 0 1

def beam (c : Solo.Scene) (x : Vec) : CV := c.bg x *ᵥ axis

variable {a c} {x u : Vec} {d : Slit} {z : Phase}

namespace Good

variable (h : a.Good c d I)
include h

theorem scene : c.Good := h.line.scene

theorem center : d.z ∈ c.D := h.room d.center

theorem fees :
    0 < d.w ∧ 10^10 * d.w ≤ d.h ∧ 10^10 * d.h ≤ d.N ∧
    10^10 * d.h ≤ d.Q ∧ d.Q ≤ d.A ∧ -d.w ≤ d.r ∧ d.r ≤ d.w ∧
    d.w = c.w ∧ d.h = c.h ∧ d.N = c.N ∧
    0 < c.g ∧ 10^100*c.g ≤ c.p ∧ 10^100*c.p ≤ c.w :=
  ⟨h.slit.positive, h.slit.fee, h.slit.freq, h.slit.scale, h.slit.boost,
   h.slit.lower, h.slit.upper, h.w, h.h, h.N, h.scene.tariff.g_pos,
   h.scene.tariff.gp, h.scene.tariff.pw⟩

theorem empty : (∅ : Finset σ) ≠ univ :=
  mt (congrArg Finset.card) (by simp [h.size])

theorem card (ht : End I J) : J.card = 12 := by
  rcases ht with rfl | rfl
  · exact h.half
  · rw [Finset.card_compl, h.size, h.half]

theorem virt (ht : End I J) : Solo.Virtual J := by
  unfold Solo.Virtual
  rw [h.card ht, h.size]
  decide

theorem mid (ht : End I J) : Mid J :=
  let g := (h.virt ht).proper
  ⟨Finset.nonempty_iff_ne_empty.mpr g.ne_empty, g.ne_univ⟩

theorem small (ht : End I J) (e : S ⊆ J) : S.card ≤ 12 :=
  (Finset.card_le_card e).trans_eq (h.card ht)

theorem off (hs : S.card < 12) : ¬ End I S :=
  fun ht => ne_of_lt hs (h.card ht)

/-! ## Squarefree inverse -/

theorem phase_cov (hx : x ∈ d.room) (S) :
    a.line.phase S x • a.cov c S x = a.line.Y S x :=
  (smul_smul ..).trans (h.line.factor_y (h.room hx) S)

theorem phase_con (hx : x ∈ d.room) (S) :
    a.line.phase S x • a.con c S x = a.line.up S x :=
  (smul_smul ..).trans (h.line.factor_u (h.room hx) S)

theorem ready (hx : x ∈ d.room) : c.Ready x :=
  h.scene.ready (h.room hx)

theorem inv_bg (hx : x ∈ d.room) : d.inv x * c.bg x = 1 := by
  rw [h.inv hx, Matrix.nonsing_inv_mul _ (h.ready hx).det.isUnit]

theorem bg_inv (hx : x ∈ d.room) : c.bg x * d.inv x = 1 :=
  mul_eq_one_comm.mp (h.inv_bg hx)

theorem nominal (hx : x ∈ d.room) : a.cov c ∅ x = c.bg x := by
  simpa [Line.phase] using (h.phase_cov hx ∅).trans (h.line.bg (h.room hx))

theorem zero (hx : x ∈ d.room) : a.line.series 0 x = c.bg x := by
  rw [Line.series, ← MI.mark_empty, Series.squarefree_mark]
  exact h.line.bg (h.room hx)

section
open EE.Formal

theorem empty_up (hx : x ∈ d.room) : a.line.up ∅ x = d.inv x := by
  rw [Line.up, MI.mark_empty, upper_zero, h.zero hx, h.inv hx]

theorem empty_con (hx : x ∈ d.room) : a.con c ∅ x = d.inv x := by
  simpa [Line.phase] using (h.phase_con hx ∅).trans (h.empty_up hx)

theorem det (hx : x ∈ d.room) : (a.line.series 0 x).det ≠ 0 :=
  h.zero hx ▸ (h.ready hx).det

theorem y_symm (hx : x ∈ d.room) (S) : (a.line.y c S x).IsSymm :=
  (h.line.symm S (h.room hx)).smul _

theorem cov_symm (hx : x ∈ d.room) (S) : (a.cov c S x).IsSymm :=
  (h.y_symm hx S).smul _

theorem con_symm (hx : x ∈ d.room) (S) : (a.con c S x).IsSymm := by
  have y (m) : (a.line.series m x).IsSymm := by
    rw [Line.series]
    unfold Series.squarefree
    dsimp
    split
    · exact h.line.symm _ (h.room hx)
    exact Matrix.isSymm_zero
  have w : (packM (upper a.line.series) x).IsSymm := by
    rw [upper_eq_inv (h.det hx)]
    apply Matrix.IsSymm.inv
    ext i j m : 2
    exact (y m).apply i j
  unfold con Line.u
  apply (Matrix.IsSymm.smul · _)
  apply (Matrix.IsSymm.smul · _)
  ext i j : 1
  exact congrArg (fun f : Series σ KC => f (MI.mark S)) (w.apply i j)

theorem mul_upper (hx : x ∈ d.room) :
    pack a.line.series x * pack (upper a.line.series) x = 1 := by
  have e : packM a.line.series x * packM (upper a.line.series) x = 1 := by
    rw [upper_eq_inv (h.det hx), Matrix.mul_nonsing_inv _ (isUnit_det (h.det hx))]
  rw [← Series.mat_unmat (_ * _), Series.unmat_mul]
  exact (congrArg Series.mat e).trans Series.mat_one

theorem split (hx : x ∈ d.room) (hs : S.Nonempty) :
    ∑ J ∈ S.powerset, a.cov c J x * a.con c (S \ J) x = 0 := by
  classical
  apply (smul_right_injective _ (h.line.phase (h.room hx) S).ne_zero)
  dsimp only
  rw [Finset.smul_sum, smul_zero]
  have eqn := congrArg (fun f => Series.coeff f (MI.mark S)) (h.mul_upper hx)
  have mark : MI.mark S ≠ 0 := by rw [← MI.mark_empty]; exact mt MI.mark_inj.mp hs.ne_empty
  rw [Series.mul_mark, Series.one_apply, ite_eq_right mark] at eqn
  refine Eq.trans (Finset.sum_congr rfl fun J hj => ?_) eqn
  have phase : a.line.phase J x * a.line.phase (S \ J) x = a.line.phase S x :=
    split_prod _ (Finset.mem_powerset.mp hj)
  rw [← phase, ← smul_mul_smul_comm, h.phase_cov hx, h.phase_con hx, pack_apply,
    Line.series, Series.squarefree_mark]
  rfl

end

theorem recursion (hx : x ∈ d.room) (hs : S.Nonempty) :
    c.bg x * a.con c S x =
      -(a.cov c S x * d.inv x +
        ∑ J ∈ cuts S, a.cov c J x * a.con c (S \ J) x) := by
  have cuts' : (S.powerset.erase ∅).erase S = cuts S := by
    ext
    simp only [Finset.mem_erase, cuts, Finset.mem_filter, Finset.nonempty_iff_ne_empty]
    tauto
  have r := h.split hx hs
  rw [← Finset.add_sum_erase _ _ (show ∅ ∈ S.powerset by simp),
    ← Finset.add_sum_erase _ _ (show S ∈ S.powerset.erase ∅ by simp [hs.ne_empty]),
    cuts', h.nominal hx, Finset.sdiff_empty, Finset.sdiff_self, h.empty_con hx] at r
  exact eq_neg_of_add_eq_zero_left r

theorem hol_inv : Hol d.inv d.room := h.slit.hol.mono h.slit.room

theorem hol_cov (hs : Mid S) : Hol (a.cov c S) d.room :=
  (Hol.const (c.enh S)).smul' (h.y hs)

theorem hol_con (hs : Mid S) : Hol (a.con c S) d.room := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have w : Hol (fun x => ∑ J ∈ cuts S, a.cov c J x * a.con c (S \ J) x) d.room := by
      refine .sum fun J hj => ?_
      obtain ⟨_, e, jm, km⟩ := cut hj
      exact (h.hol_cov jm).mul (ih _ e km)
    refine (h.hol_inv.mul ((((h.hol_cov hs).mul h.hol_inv).add w).neg)).congr ?_
    intro x hx
    dsimp only
    rw [← h.recursion hx hs.1, ← mul_assoc, h.inv_bg hx, one_mul]

theorem enh (ht : End I J) (e : S ⊆ J) : c.enh S = 1 :=
  ite_eq_right (ne_of_lt ((h.small ht e).trans_lt (by decide)))

theorem reduced (ht : End I J) (e : S ⊆ J) (x) : a.cov c S x = a.line.y c S x := by
  rw [cov, h.enh ht e, one_smul]

theorem low (hs : Mid S) (ht : ¬ End I S) : Low c.p (a.hz S) :=
  h.regular hs (fun e => ht (.inl e)) (fun e => ht (.inr e))

theorem short (ht : End I J) (e : S ⊂ J) : S.card < 12 :=
  (Finset.card_lt_card e).trans_eq (h.card ht)

theorem section_eq (ht : End I J) (e : S ⊂ J) (hs : Solo.Virtual S) (hx : x ∈ d.room) :
    a.band.gauge S x = SW.Rosen.gauge ((a.hz S)⁻¹) :=
  h.gauge hs (by rcases ht with rfl | rfl; exact .inl e; exact .inr e) x hx

end Good

theorem flip {M : CM} (h : M.IsSymm) (v) : v ᵥ* M = M *ᵥ v := by
  rw [← Matrix.vecMul_transpose, h.eq]

theorem gauge_eq (z : KC) : SW.Rosen.gauge z = z • axis := by
  funext i
  fin_cases i <;> simp [SW.Rosen.gauge, SW.Rosen.vec, axis]

theorem slice_axis {M : CM} {z : KC} (hz : z ≠ 0)
    (h : SW.Slice (SW.Rosen.gauge (z⁻¹)) M) : axis ᵥ* M = 0 := by
  rw [flip h.1]
  have w := h.2
  rwa [gauge_eq, Matrix.mulVec_smul, smul_eq_zero, or_iff_right (inv_ne_zero hz)] at w

namespace Good
variable (h : a.Good c d I)
include h

section
variable [Solo.Theory]

theorem slice (hx : x ∈ d.room) (ht : End I J) (e : S ⊂ J) (hs : Mid S) :
    axis ᵥ* a.cov c S x = 0 := by
  rw [h.reduced ht e.1]
  have pb := Solo.Theory.playback h.line
  by_cases one : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp one
    exact slice_axis (h.line.pitch.tune_low i).ne_zero (pb.single i (h.room hx))
  have small := h.short ht e
  have virt : Solo.Virtual S := by
    rw [Solo.Virtual, h.size]; have := hs.1.card_pos; omega
  refine slice_axis (h.low hs (h.off small)).ne_zero ((h.section_eq ht e virt hx) ▸ ?_)
  exact pb.virtual virt (h.room hx)

theorem col (hx : x ∈ d.room) (ht : End I J) (e : S ⊆ J) (hs : Mid S) :
    beam c x ᵥ* a.con c S x = -(axis ᵥ* a.cov c S x ᵥ* d.inv x) := by
  rw [beam, ← flip (h.ready hx).bg_symm, Matrix.vecMul_vecMul, h.recursion hx hs.1,
    Matrix.vecMul_neg, Matrix.vecMul_add, Matrix.vecMul_sum]
  rw [Finset.sum_eq_zero, add_zero, Matrix.vecMul_vecMul]
  intro U hu
  obtain ⟨eu, _, um, _⟩ := cut hu
  rw [← Matrix.vecMul_vecMul, h.slice hx ht (lt_of_lt_of_le eu e) um, Matrix.zero_vecMul]

theorem strict_col (hx : x ∈ d.room) (ht : End I J) (e : S ⊂ J) (hs : Mid S) :
    beam c x ᵥ* a.con c S x = 0 := by
  rw [h.col hx ht e.1 hs, h.slice hx ht e hs, Matrix.zero_vecMul, neg_zero]

theorem beam_value (hx : x ∈ d.room) (ht : End I J) :
    beam c x ⬝ᵥ a.con c J x *ᵥ beam c x = -(a.line.y c J x 0 0) := by
  rw [Matrix.dotProduct_mulVec, h.col hx ht (by exact le_rfl) (h.mid ht), neg_dotProduct,
    ← Matrix.dotProduct_mulVec, Cue.beam, Matrix.mulVec_mulVec, h.inv_bg hx,
    Matrix.one_mulVec, h.reduced ht le_rfl]
  simp [axis]

end

theorem beam_close (hx : x ∈ d.room) (hu : d.Thick u) :
    Price (d.Q-10*d.w) (vu u - rho u • beam c x) := by
  have p : Price (d.Q-5*d.w) (d.P x u - rho u • axis) := by
    have h' := h.slit.room hx
    intro i
    rw [Pi.sub_apply, Pi.smul_apply, axis]
    induction i using axes with
    | long =>
      rw [h.slit.long h', Pi.single_eq_same, smul_eq_mul, mul_one, sub_self]
      exact .zero
    | middle j =>
      rw [Pi.single_eq_of_ne (screen_ne_zero j), smul_zero, sub_zero]
      exact h.slit.side h' (h.slit.qScale hu) j
    | last =>
      rw [Pi.single_eq_of_ne (by decide), smul_zero, sub_zero]
      exact (h.slit.tip h' hu).mono (by price [h.fees])
  have w : Price (d.Q-10*d.w) (c.bg x *ᵥ (d.P x u - rho u • axis)) := by
    zprice [p, h.scene.bg.price (h.room hx), h.fees]
  rwa [Matrix.mulVec_sub, P, Matrix.mulVec_mulVec, h.bg_inv hx, Matrix.one_mulVec,
    Matrix.mulVec_smul] at w

variable [Solo.Theory]

theorem con_cheap (hx : x ∈ d.room) (hs : Mid S) (ht : End I J) (e : S ⊆ J) :
    Price (-d.w) (a.con c S x) := by
  rw [con, h.enh ht e, one_smul]
  exact ((Solo.Theory.bounds h.line).u hs.2 |>.price (h.room hx)).mono (by price [h.fees])

theorem axis_cheap (hx : x ∈ d.room) (S) : Price (-d.w) (a.line.y c S x) :=
  ((Solo.Theory.bounds h.line).y S |>.price (h.room hx)).mono (by price [h.fees])

theorem strict (hz : z ∈ d.deck) (hs : Mid S) (ht : End I J) (e : S ⊂ J) :
    Price (2*d.Q-d.h) ((a.note c S).H z) := by
  have v := h.beam_close hz.1 hz.2
  have n := h.con_cheap hz.1 hs ht e.1
  have col := h.strict_col hz.1 ht e hs
  have right := (flip (h.con_symm hz.1 S) _).symm.trans col
  have w := v.dotZ (n.mulVec v)
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, right, smul_zero, sub_zero] at w
  rw [sub_dotProduct, smul_dotProduct, Matrix.dotProduct_mulVec (beam c z.1), col,
    zero_dotProduct, smul_zero, sub_zero] at w
  exact w.mono (by price [h.fees])

theorem tip_H (hz : z ∈ d.deck) (ht : End I J) :
    Price (-3*d.w) ((a.note c J).H z) :=
  let n := h.con_cheap hz.1 (h.mid ht) ht le_rfl
  let u := h.slit.cov hz.2
  (u.dotZ (n.mulVec u)).mono (by price [])

theorem tip_shape (hz : z ∈ d.deck) (ht : End I J) :
    Price (d.Q-d.h) ((a.note c J).H z - (rho z.2)^2 * (-(a.line.y c J z.1 0 0))) := by
  have v := h.beam_close hz.1 hz.2
  have n := h.con_cheap hz.1 (h.mid ht) ht le_rfl
  have u := h.slit.cov hz.2
  have wb : Price (-d.w) (rho z.2 • beam c z.1) := by zprice [v, u, h.fees]
  have w := (v.dotZ (n.mulVec u)).mono (show d.Q-d.h ≤ _ by price [h.fees])
  have total := w.add ((wb.dotZ (n.mulVec v)).mono (by price [h.fees]))
  rwa [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, sub_add_sub_cancel,
    smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, h.beam_value hz.1 ht,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at total

theorem tip_dp (hz : z ∈ d.deck) (ht : End I J) (j) :
    Price (-d.h) (OpticK.dp (a.note c J).H z j) := by
  rw [show (a.note c J).H = kinetic (a.con c J) from rfl, symm_p (h.con_symm hz.1 J)]
  zprice [h.con_cheap hz.1 (h.mid ht) ht le_rfl, h.slit.cov hz.2, h.fees]

omit [Solo.Theory] in
theorem hol_H (hs : Mid S) : Hol (a.note c S).H d.deck :=
  hol_kinetic ((h.hol_con hs).comp Hol.id.fst (fun _ hz => hz.1))

omit [Solo.Theory] in
theorem enhance (S : Finset σ) : Price (-c.N) (c.enh S) := by
  unfold Solo.Scene.enh
  split
  · exact h.scene.n.price
  · exact Price.one.mono (by price [h.fees])

theorem bounded (hs : Mid S) : On d.deck (-d.N-d.h) (a.note c S).H where
  hol := h.hol_H hs
  bound {z} hz :=
    let u := h.slit.cov hz.2
    let n := (h.enhance S).smul ((Solo.Theory.bounds h.line).u hs.2 |>.price (h.room hz.1))
    (u.dotZ (n.mulVec u)).mono (by price [h.fees])

end Good

/-! ## Phase gradients and divisors -/

theorem half_price : Price 0 (EE.half : KC) := by
  rw [EE.half, map_inv₀, map_ofNat]
  zprice []

theorem vec_price {p : ℝ} {l r : KC} {v : Gen.V2 KC}
    (hl : Price p l) (hv : Price p v) (hr : Price p r) :
    Price p (SW.Rosen.vec l v r) := by
  intro i
  fin_cases i
  · exact hl
  · exact hv 0
  · exact hv 1
  · exact hr

/-- Frequency-free momentum. -/
def speed (a : Cue σ) (c : Solo.Scene) (x : Vec) (i) :=
  SW.Rosen.vec 1 (a.band.v i) (SW.Rosen.omega (c.G x) (a.band.v i))

namespace Good
variable (h : a.Good c d I)
include h

theorem pitch_price : ExactPrice (-c.N) (pitch c) := by
  unfold pitch
  zprice [h.scene.n]

theorem speed_price (hx : x ∈ c.D) (i) : Price (-3*c.g) (a.speed c x i) := by
  have v := h.line.band.v i
  apply vec_price (by zprice [h.fees]) (v.mono (by price [h.fees]))
  rw [SW.Rosen.omega]
  zprice [v, half_price, h.scene.G.price hx]

theorem k_price (hx : x ∈ c.D) (S) : Price (-4*c.g) (a.k S x) := by
  refine Price.sum fun i _ => ?_
  have p : Price (-4*c.g) (a.line.detune c a.band i x) :=
    ((h.line.pitch.hz i).smul (h.speed_price hx i)).mono (by price [])
  zprice [p, h.line.pitch.detune i hx, h.fees]

theorem vel_hol (S) : Hol (fun z => (a.note c S).vel z.1) d.deck :=
  ((Hol.const (pitch c)).smul' (.sum fun i _ => h.k i)).comp Hol.id.fst (fun _ hz => hz.1)

theorem vel (S j) :
    On d.deck (-d.N-d.h) (fun z => (a.note c S).vel z.1 j) where
  hol := (h.vel_hol S).apply j
  bound hz := ((h.pitch_price.price.smul (h.k_price (h.room hz.1) S)).apply j).mono
    (by price [h.fees])

theorem long (hx : x ∈ c.D) (S) : Price (c.N-c.p) (a.k S x 0 - a.hz S) := by
  rw [Cue.k, hz, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Price.sum fun i _ => ?_
  have d := (h.line.pitch.detune i hx).apply 0
  rw [Pi.sub_apply, show a.line.detune c a.band i x 0 = a.line.hz i * 1 from rfl, mul_one] at d
  rw [← sub_add_sub_cancel _ (a.line.hz i)]
  exact (d.mono (by price [h.fees])).add (h.line.pitch.hz_sub i)

theorem hz_price (S) : Price (-c.g) (a.hz S) :=
  .sum fun i _ => h.line.band.refHz i

theorem divisor_exact (hs : Mid S) (ht : ¬ End I S) :
    ∃ p, p ≤ -d.N + 3*d.w ∧ ∀ z ∈ d.deck, ExactPrice p (d.divisor (a.note c S) z) := by
  obtain ⟨p, ep⟩ := exists_exact (h.low hs ht).ne_zero
  have hp := ep.low_iff.mp (h.low hs ht)
  refine ⟨-c.N+(p+d.r), by price [h.fees, hp], fun z hz => ?_⟩
  have hx := h.room hz.1
  have ev : (a.note c S).vel z.1 = pitch c • a.k S z.1 := rfl
  have ul : ExactPrice p (a.k S z.1 0) := by zprice [ep, h.long hx S, hp, h.fees]
  have d' := h.slit.regular hz.1 hz.2
    ((h.k_price hx S).mono (by price [h.fees])) ul (by price [h.fees, hp])
  rw [divisor_scale d ev]
  zprice [h.pitch_price, d']

variable {v : KC}

theorem lock (hx : x ∈ d.room) (hv : ExactPrice 0 v) (e : a.Shift d S v) :
    d.Lock a.node a.b v (a.k S x) :=
  ⟨h.node, h.slope, hv, e.long hx, e.side hx,
   ((h.k_price (h.room hx) S).apply 3).mono (by price [h.fees])⟩

theorem tip_shifts (ht : End I J) :
    ∃ v, ExactPrice 0 v ∧ a.Shift d J v ∧ a.Shift d Jᶜ (-v) := by
  rcases ht with rfl | rfl
  · exact ⟨_, h.unit, h.left, h.right⟩
  · exact ⟨_, h.unit.neg, h.right, by rw [neg_neg, compl_compl]; exact h.left⟩

variable [ArcTheory]

theorem tip_exact (ht : End I J) (z) (hz : z ∈ d.deck) :
    ExactPrice (-c.N + (d.Q+d.r)) (d.divisor (a.note c J) z) := by
  obtain ⟨v, hv, e, _⟩ := h.tip_shifts ht
  have ev : (a.note c J).vel z.1 = pitch c • a.k J z.1 := rfl
  rw [divisor_scale d ev]
  zprice [h.pitch_price, (h.lock hz.1 hv e).exact h.slit hz.1 hz.2]

theorem bearing (hs : Mid S) : d.Bearing (a.note c S) := by
  obtain ⟨p, hp, ep⟩ : ∃ p, d.N-d.Q-d.h ≤ -p ∧
      ∀ z ∈ d.deck, ExactPrice p (d.divisor (a.note c S) z) := by
    by_cases ht : End I S
    · exact ⟨_, by price [h.fees], h.tip_exact ht⟩
    obtain ⟨p, hp, ep⟩ := h.divisor_exact hs ht
    exact ⟨_, by price [h.fees, hp], ep⟩
  exact ⟨h.vel _, fun hz => (ep _ hz).ne_zero, (h.slit.on_key (h.vel_hol S) ep).mono hp⟩

theorem reg (hs : Mid S) (ht : ¬ End I S) : On d.deck (d.N-d.h) (d.key (a.note c S)) := by
  obtain ⟨p, hp, ep⟩ := h.divisor_exact hs ht
  exact (h.slit.on_key (h.vel_hol S) ep).mono (by price [h.fees, hp])

theorem good [Solo.Theory] : (a.ladder c d I).Good where
  slit := h.slit
  half := h.mid (.inl rfl)
  bounded hs := ⟨_, h.bounded hs⟩
  all hs := h.bearing hs
  reg hs ht := h.reg hs ht
  tip ht :=
    ⟨h.bearing (h.mid ht), ⟨h.hol_H (h.mid ht),
     fun hz => (h.tip_H hz ht).mono (show -d.h ≤ _ by price [h.fees])⟩, fun hz => h.tip_dp hz ht⟩
  sub hs ht e := ⟨h.hol_H hs, fun hz => h.strict hz hs ht e⟩

/-! ## Comparison with raw data -/

theorem charged (hx : z.1 ∈ c.D) (S) :
    Charged z (a.note c S) (fun y => a.line.phase S y.1) where
  p _ := fixed_p _ _ _
  x i := by
    change HasDifZ _ _ _ (_ * (pitch c * a.k S z.1 i))
    unfold Line.phase Cue.k
    rw [Finset.sum_apply]
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, mul_zero]
      exact .const _
    | @insert j S hj ih =>
      have t : HasDifZ (fun y => a.line.theta j y.1) z (Pi.single i 1, 0)
          (pitch c * a.line.k j z.1 i * a.line.theta j z.1) := by
        rw [pitch, ← h.line.pitch.diff j hx, Cal.D_zoom]
        have dir : HasDifZ Prod.fst z (Pi.single i 1, 0) (Pi.single i 1) :=
          (HasDifZ.id (x := z) (v := (Pi.single i 1, 0))).fst
        exact dir.comp (h.line.pitch.hol j hx)
      simp only [Finset.prod_insert hj, Finset.sum_insert hj]
      exact (t.mul ih).congr_value (by ring)

variable [Solo.Theory] {p : Plate} {r : Raw σ} {leaf : σ → KC}

theorem reads (hu : d.Spot u) (t : r.Tunes d u p a.line leaf) :
    (a.ladder c d I).Reads r u p (fun S => ∏ i ∈ S, leaf i) a.line.phase where
  good := h.good
  spot := hu
  live := t.toLive
  charged _ hz := h.charged (h.room hz.1) _
  phase _ hz := (h.line.phase (h.room hz.1) _).ne_zero
  product hi _ := by
    have e := (cut hi).fst.1
    rw [Ladder.dress, Ladder.dress, Ladder.dress, Line.phase, Line.phase, Line.phase,
      mul_mul_mul_comm, split_prod _ e, split_prod _ e]
  bg hz := by
    rw [t.ties h.empty hz, Finset.prod_empty, one_mul, h.empty_up hz.1]
    rfl
  read hs hz := by
    rw [t.ties hs.2 hz, ← h.phase_con hz.1, quad, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, ← mul_assoc]
    rfl

theorem exact (hu : d.Spot u) (t : r.Tunes d u p a.line leaf) :
    p.scale * r.gain (p.launch (d.z, u)) = (∏ i, leaf i) * a.out c d I true u :=
  ((h.reads hu t).output (z := (d.z, u)) ⟨d.center, d.thin_self _⟩).trans (mul_assoc ..)

theorem hol_out (live) : Hol (a.out c d I live) d.thick :=
  (Hol.const _).mul ((h.good.output live).comp ((Hol.const d.z).pair Hol.id)
    (fun _ hu => ⟨d.center, hu⟩))

end Good
end Cue

variable {d : Slit}

lemma hol_rho {D : Set Vec} : Hol rho D :=
  ((Hol.id.linear vuₗ).apply 3).neg

lemma Slit.Good.hol_Z [ArcTheory] (h : d.Good) : Hol d.Z d.thick := by
  have p := h.P.comp ((Hol.const d.z).pair (Hol.id (U := d.thick))) (fun _ hu => ⟨d.center, hu⟩)
  exact hol_pi_iff.mpr fun i => (p.apply (screen i)).div (hol_rho.mul (.const d.q))
    (fun _ hu => (Thick.radial hu).mul h.displacement)

theorem Cue.Good.hol_leading [ArcTheory] {a : Cue σ} {c : Solo.Scene} (h : a.Good c d I) :
    Hol (a.leading c d I) d.thick := by
  have g : Hol (d.inc a.node a.b) d.thick :=
    (Hol.const _).add ((Hol.const _).dotZ h.slit.hol_Z)
  exact (Hol.const _).mul ((hol_rho.pow 2).mul
    ((g.inv fun _ => inc_exact h.node h.slope).pow 2))

/-! ## Regularity across nodes -/

variable {ι : Type} [Fintype ι] {s : Swatch ι} {p q : ℝ}

theorem dot_cyan {n : Type} [Fintype n] {u v : ι → n → KC}
    (hu : Cyan s p u) (hv : Cyan s q v) :
    Cyan s (p+q) (fun t => u t ⬝ᵥ v t) :=
  .sum fun i _ => (hu.apply i).mul (hv.apply i)

theorem mulVec_cyan {n : Type} [Fintype n] {u : ι → Matrix n n KC} {v : ι → n → KC}
    (hu : Cyan s p u) (hv : Cyan s q v) :
    Cyan s (p+q) (fun t => u t *ᵥ v t) :=
  Cyan.pi_iff.mpr fun i => dot_cyan (Cyan.pi_iff.mpr (hu.entry i)) hv

theorem vec_cyan {l r : ι → KC} {v : ι → Gen.V2 KC}
    (hl : Cyan s p l) (hv : Cyan s p v) (hr : Cyan s p r) :
    Cyan s p (fun t => SW.Rosen.vec (l t) (v t) (r t)) := by
  refine Cyan.pi_iff.mpr fun i => ?_
  fin_cases i
  · exact hl
  · exact hv.apply 0
  · exact hv.apply 1
  · exact hr

theorem reduce {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    {u : ι → A} (h : Cyan s p u) : Cyan (halfStep s) p u :=
  h.step _ (by price [s.nonneg])

namespace Staged
open Cue

variable {a : ι → Cue σ} {c : Solo.Scene} {x u : Vec} {z : Phase}
variable (h : Staged s c d I a)
include h

section

variable (r : ι)
include r

theorem velocity (hx : x ∈ c.D) (i) :
    Cyan s (-3*c.g) (fun t => (a t).speed c x i) := by
  have v := h.ink.v i
  have g := Cyan.const (s := s) ((h.good r).scene.G.price hx)
  apply vec_cyan
  · exact Cyan.one.mono (by price [(h.good r).fees])
  · exact v.mono (by price [(h.good r).fees])
  exact ((Cyan.const half_price).mul (dot_cyan v (mulVec_cyan g v))).mono (by price [])

theorem hz (i) : Cyan s (-c.g) (fun t => (a t).line.hz i) :=
  (((h.ink.hz i).mono (by price [(h.good r).fees])).add (h.ink.refHz i)).congr
    fun _ => sub_add_cancel _ _

theorem k (hx : x ∈ c.D) (S) :
    Cyan s (-4*c.g) (fun t => (a t).k S x) := by
  refine Cyan.sum fun i _ => ?_
  have v : Cyan s (-4*c.g) (fun t => (a t).line.detune c (a t).band i x) :=
    ((h.hz r i).smul (h.velocity r hx i)).mono (by price [])
  exact (((h.ink.detune i hx).mono (by price [(h.good r).fees])).add v).congr
    fun _ => sub_add_cancel _ _

theorem vel (hx : x ∈ d.room) (S) :
    Cyan s (-d.N-d.w) (fun t => ((a t).note c S).vel x) :=
  ((Cyan.const (h.good r).pitch_price.price).smul
    (h.k r ((h.good r).room hx) S)).mono (by price [(h.good r).fees])

theorem divisor (hz : z ∈ d.deck) (S) :
    Cyan s (-d.N-3*d.w) (fun t => d.divisor ((a t).note c S) z) := by
  have p := (h.slit.price (h.slit.room hz.1)).mulVec (h.slit.cov hz.2)
  exact ((Cyan.const (show Price 0 (2 : KC) by zprice [])).mul
    (dot_cyan (h.vel r hz.1 S) (.const p))).mono (by price [])

theorem key (hz : z ∈ d.deck) (hs : Mid S) (ht : ¬ End I S) :
    Cyan (halfStep s) (d.N-d.h) (fun t => d.key ((a t).note c S) z) := by
  have low (t) : Low (-d.N + 3*d.w) (d.divisor ((a t).note c S) z) := by
    obtain ⟨p, hp, ep⟩ := (h.good t).divisor_exact hs ht
    exact (ep _ hz).low_iff.mpr hp
  unfold halfStep
  exact ((h.divisor r hz S).inv low _ (by price [s.nonneg])
    (by price [h.width, h.slit.positive])).mono (by price [h.slit.fees])

variable [Solo.Theory]

theorem H (hz : z ∈ d.deck) (hs : Mid S) :
    Cyan s (-d.N-d.h) (fun t => ((a t).note c S).H z) := by
  have g := h.good r
  have e := (Cyan.const (g.enhance S)).smul
    ((Solo.Theory.regular h.ink).u hs.2 (g.room hz.1))
  have v := Cyan.const (s := s) (h.slit.cov hz.2)
  exact (dot_cyan v (mulVec_cyan e v)).mono (by price [g.fees])

theorem tint [ArcTheory] : Tinted d (halfStep s) I (fun t => (a t).note c) where
  good := h.slit
  size := (h.good r).size
  vel {S} _ j :=
    ⟨fun t => ((h.good t).vel S j).hol, fun hz =>
     reduce (((h.vel r hz.1 S).apply j).mono (by price [h.slit.fees]))⟩
  H hs := ⟨fun t => (h.good t).hol_H hs, fun hz => reduce (h.H r hz hs)⟩
  key hs e₁ e₂ :=
    let ht := not_or.mpr ⟨e₁, e₂⟩
    ⟨fun t => ((h.good t).reg hs ht).hol, fun hz => h.key r hz hs ht⟩

end

theorem regular [ArcTheory] [Solo.Theory] (hu : d.Thick u) :
    Cyan (halfStep s) (-d.fee) (fun t => (a t).out c d I false u) := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact .of_price (fun i => isEmptyElim i)
  | inr hr =>
    obtain ⟨r⟩ := hr
    have hz : (d.z, u) ∈ d.deck := ⟨d.center, hu⟩
    exact ((reduce (h.ink.payment (h.good r).center)).mul
      ((h.tint r).output.cyan hz)).mono (by price [])

end Staged

/-! ## Calibration to an optical source -/

namespace Cue

theorem metric_price {M : Gen.M2 KC} (h : Price p M) (hp : p ≤ 0) :
    Price p (SW.Rosen.metric M) := by
  have n := ((Price.one (A := KC)).mono hp).neg
  intro i
  change Price p ((SW.Rosen.metric M) i)
  fin_cases i
  · exact vec_price .zero .zero n
  · exact vec_price .zero (h 0) .zero
  · exact vec_price .zero (h 1) .zero
  · exact vec_price n .zero .zero

theorem screen_block (c : Solo.Scene) (x i j) :
    c.u x (screen i) (screen j) = c.G x i j := by
  fin_cases i <;> fin_cases j <;> rfl

def yaw (a : Cue σ) (c : Solo.Scene) (d : Slit) (J : Finset σ) : KC :=
  (∏ i ∈ J, c.amp d.z * a.seed i) *
    Gen.opticRow (c.Γ d.z) (c.G d.z) (c.pol d.z) a.band.v a.freq J a.word

/-- Incidence test for both tips in actual geometry. -/
structure Tuned (a : Cue σ) (c : Solo.Scene) (d : Slit) (I : Finset σ) : Prop
    extends a.Good c d I where
  axis {J : Finset σ} : End I J → Price (d.h/4) (-(a.line.y c J d.z 0 0) - a.yaw c d J)

omit [Zoom] in
theorem End.compl (ht : End I J) : End I Jᶜ := by
  rcases ht with rfl | rfl
  · exact .inr rfl
  · rw [compl_compl]; exact .inl rfl

variable {a : Cue σ} {c : Solo.Scene} {u : Vec}

namespace Good
variable (h : a.Good c d I)
include h

theorem m_price : Price (-c.g) (c.m d.z) :=
  metric_price (h.scene.Γ.price h.center) (by price [h.fees])

theorem u_price : Price (-c.g) (c.u d.z) :=
  metric_price (h.scene.G.price h.center) (by price [h.fees])

theorem stretch : Price (-c.g) (Gen.stretch (c.G d.z) a.b) := by
  rw [Gen.stretch]
  zprice [h.scene.G.price h.center, h.slope]

theorem pay : Price 0 (a.line.payment d.z) := (h.line.payment h.center).price

theorem inc (hu : d.Thick u) : ExactPrice 0 (d.inc a.node a.b u) :=
  inc_exact h.node h.slope hu

theorem coef_eq :
    a.coef c d I =
      a.line.payment d.z * (Gen.stretch (c.G d.z) a.b / 2) * a.yaw c d I * a.yaw c d Iᶜ := by
  have pr : (c.amp d.z)^24 * (∏ i, a.seed i) =
      (∏ i ∈ I, c.amp d.z * a.seed i) * (∏ i ∈ Iᶜ, c.amp d.z * a.seed i) := by
    rw [Finset.prod_mul_prod_compl, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, h.size]
  rw [coef, mul_assoc (a.line.payment ..), pr, Wy, yaw, yaw]
  ring

variable [SW.Theory]

theorem formal : c.m d.z * c.u d.z = 1 :=
  let g := h.ready d.center
  (SW.Theory.setup_rosen g.symm g.inv (one_mul 1) 0).inv

theorem inverse : (c.m d.z)⁻¹ = c.u d.z := Matrix.inv_eq_right_inv h.formal

theorem stretch_gap : Price d.N
    (Gen.stretch (d.transverse d.z) a.b - Gen.stretch (c.G d.z) a.b) := by
  have b := (h.ready d.center).bg
  have y : Price d.N (d.inv d.z - c.u d.z) := by
    have e := (((h.slit.price h.slit.center).mul b.neg).mul h.u_price).mono
      (show d.N ≤ _ by price [h.fees])
    rwa [neg_sub, mul_sub, sub_mul, mul_assoc, h.formal, h.inv_bg d.center, one_mul,
      mul_one] at e
  have s : Price d.N (d.transverse d.z - c.G d.z) := by
    intro i j
    rw [Matrix.sub_apply, ← screen_block]
    exact y (screen i) (screen j)
  rw [Gen.stretch, Gen.stretch, ← dotProduct_sub, ← Matrix.sub_mulVec]
  zprice [h.slope, s]

end Good

theorem via {x y z : KC} (h : Price p (x-y)) (k : Price p (y-z)) : Price p (x-z) := by
  rw [← sub_add_sub_cancel x y z]
  exact h.add k

namespace Tuned
variable [Solo.Theory] (h : a.Tuned c d I)
include h

theorem shape_price (ht : End I J) : Price (-d.w) (a.yaw c d J) := by
  zprice [h.axis ht, h.toGood.axis_cheap d.center J, h.toGood.fees]

theorem coef_price : Price (-d.h/100) (a.coef c d I) := by
  have g := h.toGood
  rw [g.coef_eq]
  zprice [g.pay, g.stretch, h.shape_price (.inl rfl), h.shape_price (.inr rfl), g.fees]

theorem aligned (hu : d.Thick u) (ht : End I J) :
    Near (d.h/10) (-d.h/100) ((a.note c J).H (d.z, u)) (rho u^2 * a.yaw c d J) := by
  have g := h.toGood
  have hz : (d.z, u) ∈ d.deck := ⟨d.center, hu⟩
  refine Near.mk_left ((g.tip_H hz ht).mono (by price [g.fees])) ?_ g.slit.positive_error.le
  rw [← sub_add_sub_cancel _ (rho u^2 * -(a.line.y c J d.z 0 0)), ← mul_sub]
  exact ((g.tip_shape hz ht).mono (by price [g.fees])).add
    (by zprice [hu.radial, h.axis ht, g.fees])

variable [ArcTheory] [SW.Theory]

theorem double (hu : d.Thick u) (ht : End I J) :
    Price (d.h/16)
      (d.q^2 * d.double (a.note c J) (a.note c Jᶜ) (d.z, u) -
        rho u^2 * ((d.inc a.node a.b u)⁻¹)^2 *
          (Gen.stretch (c.G d.z) a.b / 2) * a.yaw c d J * a.yaw c d Jᶜ) := by
  have g := h.toGood
  have hz : (d.z, u) ∈ d.deck := ⟨d.center, hu⟩
  obtain ⟨v, hv, e₁, e₂⟩ := g.tip_shifts ht
  have adj := g.slit.adjust hz g.pitch_price.ne_zero rfl rfl
    (g.lock d.center hv e₁) (g.lock d.center hv.neg e₂) (neg_neg v).symm
    (h.aligned hu ht) (h.aligned hu ht.compl)
  refine via adj ?_
  dsimp only
  rw [← sub_mul, ← sub_mul, ← mul_sub, ← sub_div]
  zprice [g.inc hu, hu.radial, g.stretch_gap, h.shape_price ht, h.shape_price ht.compl, g.fees]

theorem paid (hu : d.Thick u) (ht : End I J) :
    Price (d.h/16)
      (a.line.payment d.z * (d.q^2 * d.double (a.note c J) (a.note c Jᶜ) (d.z, u)) -
        a.leading c d I u) := by
  have e : a.leading c d I u =
      a.line.payment d.z *
        (rho u^2 * ((d.inc a.node a.b u)⁻¹)^2 *
          (Gen.stretch (c.G d.z) a.b / 2) * a.yaw c d J * a.yaw c d Jᶜ) := by
    rw [leading, h.toGood.coef_eq]
    rcases ht with rfl | rfl
    · ring
    · rw [compl_compl]; ring
  rw [e, ← mul_sub]
  exact (h.toGood.pay.mul (h.double hu ht)).mono (by price [])

theorem central (hu : d.Thick u) :
    Price (d.h/16)
      (a.line.payment d.z * (d.q^2 * ((a.ladder c d I).principal (d.z, u) / 2)) -
        a.leading c d I u) := by
  have r := h.paid hu (.inr rfl)
  rw [compl_compl] at r
  have pr := (h.paid hu (.inl rfl)).add r
  rw [sub_add_sub_comm, ← mul_add, ← mul_add] at pr
  have w := (pr.mul (show Price 0 (2⁻¹ : KC) by zprice [])).mono
    (show d.h/16 ≤ _ by price [])
  rw [show ∀ a b c d : KC, a * (b * (c/2)) - d = (a * (b*c) - (d+d)) * 2⁻¹ by intros; ring]
  exact w

theorem output : a.Output c d I (a.out c d I true) (a.out c d I false) where
  hol := h.toGood.hol_out _
  hol_reg := h.toGood.hol_out _
  hol_leading := h.toGood.hol_leading
  coef := h.coef_price
  exact hu live := h.toGood.exact hu live
  error {u} hu := by
    refine via ?_ (h.central hu)
    rw [out, out, ← mul_sub, mul_left_comm, ← mul_sub, ← mul_sub]
    have g := h.toGood
    have w := g.good.gap (z := (d.z, u)) ⟨d.center, hu⟩
    exact (g.pay.mul ((g.slit.displacement.price.pow 2).mul w)).mono
      (show _ ≤ 0 + (_ + (100*d.h - 2*d.Q)) by price [g.fees])

end Tuned
end Cue

end

open ZoomCalc
open scoped Matrix

/-! ## Reading the optical source in a tree

Translate the relevant longitudinal frequencies **back onto**
exact incidence. We need not re-run a microscopic or a transport
solution at these translated frequencies. Translate only the algebraic
tree, controlling the fees. -/

section
open Ext.Tree
open scoped Classical

variable {R σ : Type} [Field R] [CharZero R] [Finite σ]
variable {I S : Finset σ} {g : Tree.M R} {p : σ → V R} {h : σ → Tree.M R}
variable {D : Set (Finset σ)} {v : Finset σ → V R} {u : V R}

/-- Through strict subtrees, identify the recursion configured just
for this optical source. -/
theorem strict_build
    (cover : ∀ J, J ⊆ I → J ∈ D)
    (gauge : ∀ J, J ⊂ I → v J = ray p u J)
    (e : S ⊂ I) :
    build g p h D v S = build g p h {J | J ⊂ I} (ray p u) S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have trunc : (fun J => if J ⊂ S then build g p h D v J else 0) =
        (fun J => if J ⊂ S then build g p h {J | J ⊂ I} (ray p u) J else 0) := by
      funext J
      split
      · rename_i lt; exact ih J lt (lt_trans lt e)
      · rfl
    rw [build_eq, build_eq g p h _ (ray p u),
      ite_eq_left (cover _ e.1), ite_eq_left (show S ∈ {J | J ⊂ I} from e), gauge _ e, trunc]

theorem propagator_axis (g J : Tree.M R) {k : V R} (e : k ⬝ᵥ u = 0) (y : V R) :
    u ⬝ᵥ propagator g k y J *ᵥ u =
      -(Tree.sq g k)⁻¹ • (u ⬝ᵥ revLower g J *ᵥ u) := by
  have proj : ((1 : Tree.M R) - Matrix.vecMulVec y k) *ᵥ u = u := by
    simp [Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, e]
  rw [propagator, Matrix.smul_mulVec, dotProduct_smul,
    ← Matrix.mulVec_mulVec, proj, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, proj]

theorem optic_eq [Tree.Theory] (two : 2 ≤ I.card)
    (cover : ∀ J, J ⊆ I → J ∈ D)
    (gauge : ∀ J, J ⊂ I → v J = ray p u J)
    (inc : mom p I ⬝ᵥ u = 0) :
    optic g p h u I = -(u ⬝ᵥ build g p h D v I *ᵥ u) := by
  have ne : I ≠ ∅ := (Finset.card_pos.mp (by omega)).ne_empty
  have many : I.card ≠ 1 := by omega
  have trunc : tip g p h (ray p u) I =
      current p (fun J => if J ⊂ I then build g p h D v J else 0) I := by
    refine (maps_output (φ := RingHom.id R) (Y := build g p h {J | J ⊂ I} (ray p u))
      (p := p) (fun _ _ => rfl) ?_).current
    intro J hj
    change build g p h {J | J ⊂ I} (ray p u) J = if _ then _ else _
    rcases lt_or_eq_of_le hj with lt | rfl
    · rw [ite_eq_left (show J ⊂ I from lt), strict_build cover gauge lt]
    · rw [ite_eq_right (by simp), build_eq, ite_eq_right ne, ite_eq_right many, ite_eq_right (by simp)]
  rw [optic, build_eq, ite_eq_right ne, ite_eq_right many, ite_eq_left (cover I le_rfl), trunc,
    propagator_axis _ _ inc, propagator_axis _ _ inc]

end

section
open scoped Classical

variable {R σ A B : Type} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B] {I : Finset σ}

lemma scale_multi {f : (σ → A) → B} (m : Tree.Multi R I f)
    (w : σ → R) (a : σ → A) :
    f (fun i => w i • a i) = (∏ i ∈ I, w i) • f a := by
  let b (S : Finset σ) (j) := if j ∈ S then w j • a j else a j
  have scale (S) (e : S ⊆ I) : f (b S) = (∏ i ∈ S, w i) • f a := by
    induction S using Finset.induction_on with
    | empty => simp [b]
    | @insert i S hi ih =>
      obtain ⟨iI, sI⟩ := Finset.insert_subset_iff.mp e
      have step : f (b (insert i S)) = w i • f (b S) + (0:R) • f (b S) :=
        m.lin iI (by simp [b, hi]) fun j _ ne => by simp [b, ne]
      rw [step, zero_smul, add_zero, ih sI, Finset.prod_insert hi, smul_smul]
  rw [← scale I le_rfl]
  exact m.congr fun i hi => by simp [b, hi]

end

namespace Cue
open Finset (univ)
open Solo (Line Band)

variable [Zoom] {σ : Type} [Fintype σ] [DecidableEq σ]

section
variable (a : Cue σ) (c : Solo.Scene) (d : Slit)

/-- Momenta with exact incidence. -/
def targetMom : σ → CV := Gen.momenta (c.G d.z) a.band.v a.freq

/-- Use the ray gauge through strict subtrees; at the whole label `J`
leave the original gauge (we won't need it normalized at the new
momenta). -/
def renew (J S : Finset σ) : CV :=
  if S = J then a.band.gauge S d.z else Tree.ray (a.targetMom c d) axis S

def replay (J : Finset σ) : CM :=
  Tree.build (c.m d.z) (a.targetMom c d) (a.line.seed c a.band d.z)
    (Tree.channel univ) (a.renew c d J) J

def freqSum (S : Finset σ) : KC := ∑ i ∈ S, a.freq i

def target (S) := Tree.mom (a.targetMom c d) S

omit [Fintype σ] [DecidableEq σ]

theorem target_long (S) : a.target c d S 0 = a.freqSum S := by
  rw [target, Tree.mom, Finset.sum_apply, freqSum]
  exact Finset.sum_congr rfl fun i _ => mul_one (a.freq i)

theorem ray (S) :
    Tree.ray (a.targetMom c d) axis S = SW.Rosen.gauge ((a.freqSum S)⁻¹) := by
  rw [Tree.ray, gauge_eq, axis, dotProduct_single, mul_one, ← target, target_long]

end

variable {a : Cue σ} {c : Solo.Scene} {d : Slit} {I J S : Finset σ}

namespace Good
variable (h : a.Good c d I)
include h

theorem seed_eq :
    a.line.seed c a.band d.z = fun i =>
      (c.amp d.z * a.seed i) • Gen.basis (c.Γ d.z) (c.pol d.z) a.band.v a.word i := by
  funext i
  rw [Line.seed, h.seed, Solo.Scene.render, SW.writeTT, Finset.sum_eq_single (a.word i)]
  · rw [Pi.single_eq_same, smul_smul]
    rfl
  · intro _ _ ne; rw [Pi.single_eq_of_ne ne, zero_smul]
  · simp

theorem channel (ht : End I J) (e : S ⊆ J) : S ∈ Tree.channel univ := by
  refine ⟨Finset.subset_univ _, ?_⟩
  rw [Finset.card_univ, h.size]
  exact (Nat.add_le_add_right (h.small ht e) 2).trans (by decide)

theorem virtual (ht : End I J) (e : S ⊆ J) (two : 2 ≤ S.card) : Solo.Virtual S :=
  ⟨two, by rw [← Finset.card_univ]; exact (h.channel ht e).2⟩

theorem incident (ht : End I J) : Tree.mom (a.targetMom c d) J ⬝ᵥ axis = 0 := by
  rw [axis, dotProduct_single, mul_one, ← target, target_long]
  exact h.incidence J ht

theorem yaw_eq [Tree.Theory] (ht : End I J) :
    a.yaw c d J = -(a.replay c d J 0 0) := by
  have gauge : SW.Rosen.gauge (1 : KC) = axis := by rw [gauge_eq, one_smul]
  have shape : Tree.optic (c.m d.z) (a.targetMom c d)
      (a.line.seed c a.band d.z) axis J = a.yaw c d J := by
    rw [yaw, Gen.opticRow, gauge, h.seed_eq]
    exact scale_multi ((Tree.treeFacts ..).multi_optic axis (h.virt ht).1)
      (fun i => c.amp d.z * a.seed i) _
  have ray (S) (e : S ⊂ J) : a.renew c d J S = Tree.ray (a.targetMom c d) axis S :=
    ite_eq_right (Finset.ssubset_iff_subset_ne.mp e).2
  rw [← shape, optic_eq (h.virt ht).1 (fun _ => h.channel ht) ray (h.incident ht),
    ← replay, axis]
  simp

end Good

namespace Good
variable (h : a.Good c d I)
include h

/-- Relation with a fee counted by degree. -/
def rel (h : a.Good c d I) : EE.Rel KC KC where
  r p := Near (d.h/3) ((p : ℝ) * (-2*d.w))
  mono ha e :=
    ha.mono (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr e) (by price [h.fees]))
  add := Near.add
  mul ha hb := (ha.mul hb).mono (by price [])
  neg := Near.neg
  zero := .refl .zero
  one := .refl (Price.one.mono (by price []))
  half := .refl (half_price.mono (by price []))

def test (h : a.Good c d I) : EE.Rel (Unit → KC) (Unit → KC) := Tree.pointRel h.rel

theorem lift {x y} (v : Near (d.h/3) (-d.w) x y) : h.rel.r 1 x y :=
  v.mono (by price [h.fees])

theorem lift_self {x} (v : Price (-d.w) x) : h.rel.r 1 x x :=
  h.lift (.refl v)

theorem lift_inv {x y} (diff : Price (d.h/3 - d.w/2) (x-y)) (low : Low c.p x) :
    h.rel.r 1 x⁻¹ y⁻¹ := by
  obtain ⟨p, hp⟩ := exists_exact low.ne_zero
  have g := hp.low_iff.mp low
  have hy : ExactPrice p y := by zprice [diff, hp, g, h.fees]
  refine h.lift ⟨by zprice [hp, g, h.fees], by zprice [hy, g, h.fees], ?_⟩
  rw [inv_sub_inv hp.ne_zero hy.ne_zero]
  zprice [hp, hy, diff.sub_symm, g, h.fees]

theorem frequency (i) : Near (d.h/3) (-c.g) (a.band.refHz i) (a.freq i) :=
  Near.mk_left (h.line.band.refHz i) ((h.freq i).mono (by price [h.fees])) (by price [h.fees])

theorem long_sum (S) : Near (d.h/3) (-c.g) (a.hz S) (a.freqSum S) :=
  Near.sum fun i _ => h.frequency i

theorem momentum (i j) :
    Near (d.h/3) (-4*c.g) (a.band.mom c d.z i j) (a.targetMom c d i j) :=
  ((h.frequency i).mul (.refl ((h.speed_price h.center i).apply j))).mono (by price [])

theorem total (S j) :
    Near (d.h/3) (-4*c.g) (a.band.total c S d.z j) (a.target c d S j) := by
  rw [Band.total, Tree.mom, target, Tree.mom, Finset.sum_apply, Finset.sum_apply]
  exact Near.sum fun i _ => h.momentum i j

theorem square (S) :
    Near (d.h/3) (-9*c.g)
      (a.band.sq c S d.z) (SW.sq (c.u d.z) (a.target c d S)) := by
  unfold Band.sq SW.sq
  rw [show -9*c.g = -4*c.g + (-c.g + -4*c.g) by ring]
  exact Near.sum fun i _ => (h.total S i).mul
    (Near.sum (s := univ) fun j _ => (Near.refl (h.u_price i j)).mul (h.total S j))

theorem sq_low (hs : Solo.Virtual S) : Low c.p (a.band.sq c S d.z) := by
  obtain ⟨p, ep⟩ := exists_exact (h.line.band.sq_ne hs h.center)
  have le := ep.inv.price_iff.mp ((h.line.band.iq hs).price h.center)
  exact ep.low_iff.mpr (by price [le, h.fees])

theorem square_rel [SW.Theory] (hs : Solo.Virtual S) :
    h.rel.r 1 (Tree.sq (c.m d.z) (Tree.mom (a.band.mom c d.z) S))⁻¹
      (Tree.sq (c.m d.z) (Tree.mom (a.targetMom c d) S))⁻¹ := by
  rw [Tree.sq, Tree.sq, Tree.dot, Tree.dot, h.inverse]
  exact h.lift_inv ((h.square S).err.mono (by price [h.fees])) (h.sq_low hs)

theorem gauge_rel (ht : End I J) (e : S ⊆ J) (two : 2 ≤ S.card) (i) :
    h.rel.r 1 (a.band.gauge S d.z i) (a.renew c d J S i) := by
  have hs := h.virtual ht e two
  by_cases eqn : S = J
  · rw [renew, ite_eq_left eqn]
    exact h.lift_self (((h.line.band.gauge hs).price h.center).apply i |>.mono (by price [h.fees]))
  have lt := Finset.ssubset_iff_subset_ne.mpr ⟨e, eqn⟩
  rw [renew, ite_eq_right eqn, ray, h.section_eq ht lt hs d.center]
  have mid : Mid S := ⟨Finset.card_pos.mp (by omega), hs.proper.ne_univ⟩
  rw [gauge_eq, gauge_eq, axis, Pi.smul_apply, Pi.smul_apply]
  by_cases i0 : i = 0
  · rw [i0, Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    exact h.lift_inv ((h.long_sum S).err.mono (by price [h.fees]))
      (h.low mid (h.off (h.short ht lt)))
  rw [Pi.single_eq_of_ne i0, smul_zero, smul_zero]
  exact h.lift_self .zero

variable [SW.Theory]

theorem det_mul : (c.u d.z).det * (c.m d.z).det = 1 := by
  rw [mul_comm, ← Matrix.det_mul, h.formal, Matrix.det_one]

theorem across :
    Tree.Across h.test J (fun _ => c.m d.z) (fun _ => c.m d.z)
      (fun _ => a.band.mom c d.z) (fun _ => a.targetMom c d) where
  metric i j := h.lift_self ((h.m_price i j).mono (by price [h.fees]))
  di := by
    apply h.lift_self
    rw [← left_inv_eq_right_inv h.det_mul
      (mul_inv_cancel₀ (right_ne_zero_of_mul_eq_one h.det_mul))]
    exact h.u_price.detZ.mono (by rw [Fintype.card_fin]; price [h.fees])
  unit := by
    change h.rel.r 0 (_ * _) (_ * _)
    rw [inv_mul_cancel₀ (right_ne_zero_of_mul_eq_one h.det_mul)]
    exact h.rel.one
  momenta i _ j := h.lift ((h.momentum i j).mono (by price [h.fees]))

variable [Solo.Theory]

omit [SW.Theory] in
theorem leading (small : S.card ≤ 12) : Price (d.h/2)
    (a.line.y c S d.z - a.line.build c a.band d.z S) := by
  have e : S ≠ univ := by
    rintro rfl
    rw [Finset.card_univ, h.size] at small; omega
  rw [h.h]
  exact (Solo.Theory.leading h.line).build e (by omega) h.center h.taper

omit [SW.Theory] in
theorem seed_price (i) : Price (-d.w) (a.line.seed c a.band d.z i) := by
  have w := h.leading (S := {i}) (by simp)
  rw [Line.build, Tree.build_singleton] at w
  zprice [h.axis_cheap d.center {i}, w, h.fees]

variable [Tree.Theory]

theorem compare (ht : End I J) :
    Price (d.h/4) (a.line.build c a.band d.z J 0 0 - a.replay c d J 0 0) := by
  have w : Near (d.h/3) ((Tree.fee J : ℝ) * (-2*d.w))
      (a.line.build c a.band d.z J 0 0) (a.replay c d J 0 0) :=
    (Tree.Theory.acrossBuild (h := fun _ => a.line.seed c a.band d.z)
      (h' := fun _ => a.line.seed c a.band d.z)
      (v := fun _ S => a.band.gauge S d.z)
      (v' := fun _ => a.renew c d J)
      (D := Tree.channel univ)
      (h.across (J := J))
      (fun i _ j k => h.lift_self (h.seed_price i j k))
      (fun _ e _ two => h.square_rel (h.virtual ht e two))
      (fun _ e _ two => h.gauge_rel ht e two)).metric 0 0
  exact w.err.mono (by rw [Tree.fee, h.card ht]; price [h.fees])

theorem tuned : a.Tuned c d I := by
  refine ⟨h, fun {J} ht => ?_⟩
  rw [h.yaw_eq ht, neg_sub_neg]
  exact (via ((h.leading (h.card ht).le 0 0).mono (by price [h.fees])) (h.compare ht)).sub_symm

end Good
end Cue

/-! ## Conclusion -/

theorem makeTheory [SW.Theory] [Tree.Theory] [Solo.Theory] [ArcTheory] : Theory where
  expansion h :=
    ⟨_, _, h.slit, (fun t => (h.good t).tuned.output), fun hu => h.regular hu⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Pole.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole
