module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Calibrate
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Goal
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Restrict
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Bare
import OAI.NumberTheory.HeckeWeil.T.Score.Base

/-!
# Ringing in the printer's base web

An `Echo` gives aligned decks on both sides, valuations and errors
under control; a `Cross` on two echoes then measures exact printed distance
and bounds the exponential moment.
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays
open OAI.NumberTheory.RankCircuits Filter Topology
open CT Fan Print Stamp Moment
open OAI.NumberTheory.HeckeWeil AR G T MeasureTheory

variable {τ : Type}

/-- One room of the concert with a tuned scale.
`D` is the physical TPM optics, `Δ` is the decoration. -/
structure Bell (D : TPM.Deck E) (M : Tape.WeightPlan)
    (p : Nat.Primes) (i : ℕ) (Δ : Decor τ) where
  F : Printer (primeWorld p M i).setup Δ
  works : F.Works
  s : Spec (primeWorld p M i).setup
  rib : Ribbon s Δ
  test : F.Tested rib
  cal {A : Rows ℕ} {x y : Vox p A} {w} (h : x.Cross D M 1 y w) {J} (hJ : 0 < J) :
    simpleQ s Δ (row A) J (x.slip M i) (y.slip M i) =
      ↑(Money.cast s.u (rate i ^ 2 * w / (2*J)))

attribute [instance] Bell.works

abbrev gate {A B : Rows ℕ} (g : A.Gate B) : rackReg A ⟶ᵍ rackReg B :=
  fun j => g j.n

namespace Vox
variable {D : TPM.Deck E} {M : Tape.WeightPlan} {p : Nat.Primes} {A : Rows ℕ}
  {x y : Vox p A} {v : ℝ}

lemma Echo.full (h : x.Echo D M N v) : (x.rep N).Echo D M 1 v := by
  simpa only [one_mul] using h.rep Fraction.full

lemma Cross.full (h : x.Cross D M N y v) : (x.rep N).Cross D M 1 (y.rep N) v := by
  simpa only [one_mul] using h.rep Fraction.full

end Vox

namespace Bell

variable {D : TPM.Deck E} {M : Tape.WeightPlan} {p : Nat.Primes} {i : ℕ} {Δ : Decor τ}
  (b : Bell D M p i Δ)
  {A B : Rows ℕ} {x y : Vox p A} {z : Vox p B} {u v w : ℝ}

abbrev meter := restriction b.F.W
abbrev web := Mark.base b.meter
abbrev desk (A : Rows ℕ) := b.F.bare (row A)

def key (x : Vox p A) := b.F.deck (row A) (x.slip M i)

/-- The point. -/
def pt (x : Vox p A) : b.web (rackReg A) :=
  b.F.point (b.key x)

lemma key_origin (A : Rows ℕ) : b.key (Vox.origin p A) = (b.F.X _).o := by
  rw [key, funext (Vox.slip_origin M i), Printer.Ink.deck_wire]

lemma pt_origin (A : Rows ℕ) : b.pt (Vox.origin p A) = 0 := by
  rw [pt, key_origin]
  exact b.F.point_o _

-- Live from a single contraction (no estimate).
private lemma live_simple {K : Type} [Field K] [CharZero K] {I : Type 1}
    {S : Setup K I} (s : Spec S) {A : Rows I} {x y : ∀ i, Gen K (A i)} {J : ℝ}
    (h : simpleQ s Δ A J x y ≠ ⊥) :
    Live S.u y := by
  unfold simpleQ at h
  rw [Ne, WithBot.add_eq_bot, not_or] at h
  rw [← s.map]
  apply (Money.bill_ne_bot.mp h.1).mono
  intro t ht he
  apply ht
  simp only [Gen.pin, he, Matrix.zero_apply, mul_zero, finsum_zero]
  exact Price.sc_zero ..

include b in
lemma live (hx : x.Echo D M 1 v) : Live ui (x.slip M i) :=
  live_simple b.s ((b.cal hx.self zero_lt_one).trans_ne WithBot.coe_ne_bot)

lemma Q (hx : x.Close) (hy : y.Close) (h : x.Cross D M 1 y w)
    {J : ℝ} (hJ : 0 < J) :
    (b.desk A).Q (b.key x) (b.key y) J =
      ENNReal.ofReal (Real.exp ((rate i ^ 2 * w / 2) * (J^2)⁻¹)) := by
  calc
    _ = Money.ruler _ _ := b.test.bare hJ (hx.near M i) (hy.near M i)
    _ = _ := by rw [b.cal h hJ, Money.ruler_cast hJ]; congr 2; field_simp

lemma R (hx : x.Close) (hy : y.Close) (h : x.Cross D M 1 y w)
    {J : ℝ} (hJ : 0 < J) :
    (b.desk A).R (b.key x) (b.key y) J =
      Real.exp ((rate i ^ 2 * w / 2) * (J^2)⁻¹) := by
  rw [Moment.Desk.R, b.Q hx hy h hJ, ENNReal.toReal_ofReal (Real.exp_pos _).le]

lemma align (h : x.Echo D M 1 v) :
    (b.desk A).Align (b.key x) (b.key x) where
  left J hJ := by
    rw [← b.key_origin, b.Q h.close Vox.close_origin h.left hJ]
    exact ENNReal.ofReal_ne_top
  right J hJ := by
    rw [← b.key_origin, Moment.Desk.rev_Q, b.Q Vox.close_origin h.close h.right hJ]
    exact ENNReal.ofReal_ne_top
  eq_one J hJ := by rw [b.Q h.close h.close h.self hJ]; simp

lemma scale_T (hx : x.Close) (hy : y.Close) (h : x.Cross D M 1 y w) :
    Tendsto (fun J => J * (b.desk A).T (b.key x) (b.key y) J) atTop
      (𝓝 (rate i ^ 2 * w / 2)) := by
  let c := rate i ^ 2 * w / 2
  have ds : HasDerivAt (fun z => Real.exp (c*z)) c 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul c).exp
  have t : Tendsto (fun J : ℝ => (J^2)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_pow_atTop (by decide : 2 ≠ 0)).inv_tendsto_atTop,
      (eventually_gt_atTop 0).mono fun _ hJ => inv_ne_zero (pow_ne_zero _ hJ.ne')⟩
  refine (ds.tendsto_slope.comp t).congr' ((eventually_gt_atTop 0).mono fun J hJ => ?_)
  dsimp only
  rw [Function.comp_apply, slope_def_field, mul_zero, Real.exp_zero, sub_zero, div_inv_eq_mul,
    Desk.T, b.R hx hy h hJ]
  dsimp only [c]
  ring

lemma T (hx : x.Close) (hy : y.Close) (h : x.Cross D M 1 y w) :
    Tendsto ((b.desk A).T (b.key x) (b.key y)) atTop (𝓝 0) :=
  ((b.scale_T hx hy h).div_atTop (tendsto_id (α := ℝ))).congr'
    ((eventually_gt_atTop 0).mono fun _ hJ => mul_div_cancel_left₀ _ hJ.ne')

lemma lv (h : x.Echo D M 1 v) : (b.desk A).v (b.key x) = 0 := by
  rw [Desk.v, ← b.key_origin]
  exact (b.T h.close Vox.close_origin h.left).limUnder_eq

lemma rv (h : x.Echo D M 1 v) : (b.desk A).rev.v (b.key x) = 0 := by
  rw [Desk.v, ← b.key_origin]
  exact (b.T Vox.close_origin h.close h.right).limUnder_eq

/-- The reverse-desk error. -/
lemma err (hx : x.Echo D M 1 u) (hy : y.Echo D M 1 v) (h : x.Cross D M 1 y w) :
    Tendsto ((b.desk A).rev.err (b.key y) (b.key x)) atTop (𝓝 (rate i ^ 2 * w / 2)) := by
  rw [Desk.rev_err]
  unfold Desk.err
  simpa only [b.lv hx, b.rv hy, add_zero, sub_zero] using
    b.scale_T hx.close hy.close h

lemma lit (h : x.Echo D M 1 v) : b.F.Lit (b.key x) where
  toGood := (b.align h).rev.good
  bounded := by
    rw [← b.key_origin]
    exact ⟨_, (b.err Vox.echo_origin h h.right).eventually_le_const
      (lt_add_of_pos_right _ one_pos)⟩

lemma len_pt (h : x.Echo D M 1 v) : len (b.pt x) = 0 :=
  (b.F.len_point (b.lit h)).trans (b.rv h)

lemma dist_pt (hx : x.Echo D M 1 u) (hy : y.Echo D M 1 v) (h : x.Cross D M 1 y w) :
    dist (b.pt x) (b.pt y) ^ 2 = rate i ^ 2 * w := by
  exact (div_left_inj' (two_ne_zero' ℝ)).mp (tendsto_nhds_unique
    ((b.F.bare_match _).exact (b.align hx).rev (b.align hy).rev) (b.err hx hy h))

lemma size_pt (h : x.Echo D M 1 v) : size (b.pt x) ^ 2 = rate i ^ 2 * v := by
  rw [size, ← b.pt_origin]
  exact b.dist_pt h Vox.echo_origin h.left

lemma mgf (hx : x.Echo D M 1 u) (hy : y.Echo D M 1 v) (h : x.Cross D M 1 y w)
    {J : ℝ} (hJ : 0 < J) :
    Integrable (fun t => Real.exp (t / J)) (displ (b.pt x) (b.pt y)) ∧
      (∫ t, Real.exp (t / J) ∂(displ (b.pt x) (b.pt y))) ≤
        Real.exp ((rate i ^ 2 * w / 2) * (J^2)⁻¹) := by
  rw [← b.R hx.close hy.close h hJ]
  exact (b.F.bare_match _).mgf (b.align hx).rev (b.lit hy) hJ

lemma pt_eq (hx : x.Echo D M 1 u) (hy : y.Echo D M 1 v) (h : x.Cross D M 1 y 0) :
    b.pt x = b.pt y := by simpa using b.dist_pt hx hy h

lemma pt_like (hx : x.Echo D M 1 u) (h : x.Like D y) (hy : y.Close) :
    b.pt x = b.pt y :=
  b.pt_eq hx (hx.like h hy) (hx.self.like .refl h)

lemma key_act (hx : x.Close) (g : A.Gate B) :
    b.key (x.act g) = b.F.perm (inputGate (gate g)) (b.key x) := by
  rw [key, funext (Vox.slip_act M i g x)]
  exact Printer.Ink.deck_perm (inputGate (gate g)) (hx.near M i)

lemma key_tensor (hx : x.Close) (hz : z.Close) :
    b.key (x.tensor z) = b.F.prod (b.key x) (b.key z) := by
  rw [key, funext (Vox.slip_tensor M i x z)]
  exact Printer.Ink.deck_prod (F := b.F) (A := row A) (B := row B) (hx.near M i) (hz.near M i)

lemma pt_act (hx : x.Echo D M 1 v) (g : A.Gate B) :
    b.pt (x.act g) = gate g ▷ᵍ b.pt x := by
  rw [pt, b.key_act hx.close]
  exact b.F.point_perm _ (b.lit hx)

lemma pt_tensor (hx : x.Echo D M 1 u) (hz : z.Echo D M 1 v) :
    b.pt (x.tensor z) = b.pt x ⊗ᵍ b.pt z := by
  rw [pt, b.key_tensor hx.close hz.close]
  exact b.F.point_prod (b.lit hx) (b.lit hz)

lemma center (h : x.Echo D M 1 v) : Center (b.pt x) := by
  rw [Center, ← b.pt_tensor h h, b.size_pt (h.tensor h), b.size_pt h]
  ring

/-- The full point with repetitions. -/
def out (x : Vox p A) := b.pt (x.rep N)

lemma out_origin (A : Rows ℕ) : b.out (Vox.origin p A) = 0 :=
  (b.pt_like Vox.echo_origin.full (Vox.like_origin_rep N) Vox.close_origin).trans (b.pt_origin _)

lemma out_like (hx : x.Echo D M N u) (h : x.Like D y) (hy : y.Close) :
    b.out x = b.out y :=
  b.pt_like hx.full (h.rep N) (hy.rep _)

lemma out_dist (hx : x.Echo D M N u) (hy : y.Echo D M N v) (h : x.Cross D M N y w) :
    dist (b.out x) (b.out y) ^ 2 = rate i ^ 2 * w :=
  b.dist_pt hx.full hy.full h.full

lemma out_eq (hx : x.Echo D M N u) (hy : y.Echo D M N v) (h : x.Cross D M N y 0) :
    b.out x = b.out y :=
  b.pt_eq hx.full hy.full h.full

lemma out_act (hx : x.Echo D M N u) (g : A.Gate B) :
    gate (repeatGate N g) ▷ᵍ b.out x = b.out (x.act g) := by
  rw [out, ← b.pt_act hx.full]
  exact b.pt_like (hx.full.act _) (Vox.like_repeatGate ..) (hx.act g).full.close

lemma out_zip (hx : x.Echo D M N u) (hz : z.Echo D M N v)
    {C : Rows ℕ} (g : (A.prod B).Gate C) :
    gate (zip N g) ▷ᵍ (b.out x ⊗ᵍ b.out z) = b.out ((x.tensor z).act g) := by
  rw [out, out, ← b.pt_tensor hx.full hz.full, ← b.pt_act (hx.full.tensor hz.full)]
  exact b.pt_like ((hx.full.tensor hz.full).act _) (Vox.like_zip ..)
    ((hx.tensor hz).act g).full.close

end Bell
end OAI.NumberTheory.BSD.RADCOM.Rays
