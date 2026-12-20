module
public import OAI.NumberTheory.BSD.C11.E.Harvest.Permit
public import OAI.NumberTheory.BSD.C05.Frame.Bench
public import OAI.NumberTheory.BSD.C05.Frame.StudioAPI
public import OAI.NumberTheory.BSD.C11.D.Joint.Part

/-!
# The two-column voucher

Using a state in a bench, read real planes of probes obtained by using
the same-vector pair in the first block and the left (x,0) in the
second block in a frame. This supplies a voucher: per-cell marks,
budget lines for variances. For realizing the planes given integer
tests we allow a denominator in the second.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped Matrix RealInnerProductSpace

namespace OAI.NumberTheory.BSD.Degree

lemma Permit.through {L : Type*} [RankLat L] {D E : Degree L}
    {g : Grading L} {b : ℝ}
    (h : D.Permit g b) (p : D.CallPart E) : E.Permit g b :=
  h.transfer
    (fun i => ⟨p.reg (h.reg i).1, p.reg (h.reg i).2⟩)
    (fun i => p.callBetween (h.reg i).1 (h.reg i).2 (g.le i))
    (p.d D.reg_top)

end OAI.NumberTheory.BSD.Degree

open scoped OAI.NumberTheory.BSD.GFrame.Studio.Fast

namespace OAI.NumberTheory.BSD.GFrame.Studio.State
open Paints

variable {T : Studio} (s : T.State) {X : T.P.Swatch} (hX : 0 ≤ X)

include hX

theorem permit :
    (T.d.view X).Permit s.grade (size (s.G X)^2) := by
  have ok : s.d.OK (bare X) := s.ei.finite.ok (bare_nonneg hX)
  refine ⟨s.regular, ?_⟩
  rw [s.G_eq hX, ok.size_sq, MatrixDegree.energy_bare, mul_div_cancel_left₀ _ two_ne_zero,
    ← T.d.view_graded hX s.regular]
  exact (s.ei.finite hX).bound

lemma earn {D : Degree T.L} (p : (T.d.view X).CallPart D) (i : s.grade.I) :
    D.d (s.grade.hi i) - D.d (s.grade.lo i) = s.w i * (X ⬝ₘ s.mean i) := by
  have g := (s.permit hX).reg
  rw [← p.d (g i).1, ← p.d (g i).2, ← Degree.cellMean_mul_total, T.d.cellMean_view hX, mul_comm]
  rfl

end OAI.NumberTheory.BSD.GFrame.Studio.State

namespace OAI.NumberTheory.BSD.C11.E
open Paints GFrame Walk

def inject : Bool → Vec →ₗ[ℝ] Pair (Fin 2)
  | false => (LinearMap.id).prod LinearMap.id
  | true => (LinearMap.id).prod 0

def input {ι : Type} (F : Frame ι 2) (b : Bool) : Vec →ₗ[ℝ] Pair ι :=
  (run F).comp (inject b)

structure Paymaster where
  B : Bench
  U : Frame B.ι 2
  s : B.State
  vol : total B.L = 1

namespace Paymaster

variable (t : Paymaster)

def axis (b : Bool) := (t.B.Z b).comp (input t.U b)
def X (b) (x : Vec) := t.B.test b (input t.U b x)
def Y (b : Bool) : Vec →ₗ[ℝ] Vec →ₗ[ℝ] t.B.P.Swatch :=
  (t.B.P.mixB (t.B.block b)).compl₁₂ (t.axis b) (t.axis b)

lemma Y_comm (b) (x y : Vec) : t.Y b x y = t.Y b y x :=
  t.B.P.mix_comm _ _ _

lemma Y_self (b) (x : Vec) : t.Y b x x = t.X b x :=
  t.B.P.mix_self _ _

lemma X_smul (b) (c : ℝ) (x) : t.X b (c • x) = c^2 • t.X b x := by
  rw [← Y_self, ← Y_self, map_smul, map_smul, LinearMap.smul_apply, smul_smul, pow_two]

lemma nonneg (b x) : 0 ≤ t.X b x := t.B.P.probe_nonneg _ _

def view (b x) := t.B.d.view (t.X b x)

def purse (b x) := size (t.s.G (t.X b x)) ^ 2

def score (b : Bool) (i : t.s.grade.I) : Mat :=
  ⟨Matrix.of (fun j k => (t.Y b (unit j) (unit k)) ⬝ₘ t.s.mean i),
   Matrix.ext fun j k => by simp [Y_comm]⟩

private lemma reconstruct (x : Vec) : ∑ j, x j • unit j = x := by
  ext i
  simp [unit, Pi.single_apply]

lemma bill (b i x y) :
    x ⬝ᵥ (t.score b i).mat *ᵥ y = t.Y b x y ⬝ₘ t.s.mean i := by
  conv_rhs => rw [← reconstruct x, map_sum]
  simp_rw [LinearMap.sum_apply, Paint.dot_sum_left]
  unfold Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, Paint.dot_smul_left]
  congr 1
  conv_rhs => rw [← reconstruct y, map_sum]
  rw [Paint.dot_sum_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Paint.dot_smul_left, mul_comm]
  rfl

lemma earning (b i x) : (t.score b i).quad x = t.X b x ⬝ₘ t.s.mean i := by
  rw [Herm.quad_eq, star_trivial, bill, Y_self]

def voucher : Voucher t.B.L where
  toGrading := t.s.grade
  vol := t.vol
  z i := (t.score false i, t.score true i)
  capital j := t.purse false (unit j)
  bank w := t.purse true (rvec w)

section
variable [Palette]

lemma purse_smul (b x) (c : ℝ) : t.purse b (c • x) = c^4 * t.purse b x := by
  rw [purse, purse, X_smul, t.s.G_smul (sq_nonneg c) (t.nonneg _ _), size_dil (sq_nonneg c)]
  ring

set_option backward.isDefEq.respectTransparency false in
theorem payableH {ι : Type} [Fintype ι] {A : HChart ι t.B.L} {m : HPlane ι}
    (all : ∀ x, ∃ U, 0 ≤ U ∧ (t.B.d.view U).CallPart (A.D.probe x))
    (here : ∀ x, (t.view false x).CallPart (A.D.probe (ray m x))) :
    t.voucher.H A m where
  funds x := by obtain ⟨U,hU,c⟩ := all x; exact ⟨_, (t.s.permit hU).through c⟩
  capital c i := by
    change Degree.Permit _ _ (_ * t.purse _ _)
    rw [← purse_smul]
    exact (t.s.permit (t.nonneg _ _)).through (here _)
  score x i := by
    change _ = _ * (t.score false i).quad x
    rw [earning]
    exact t.s.earn (t.nonneg _ _) (here x) i

set_option backward.isDefEq.respectTransparency false in
theorem payableD {B : ℕ} {d : VecZ → Degree t.B.L}
    (here : ∀ w, (t.view true ((B:ℝ) • rvec w)).CallPart (d w)) :
    t.voucher.D B d where
  bank w := by
    change Degree.Permit _ _ (_ * t.purse _ _)
    rw [← purse_smul]
    exact (t.s.permit (t.nonneg _ _)).through (here w)
  score w i := by
    rw [← SoundH.quad_scale]
    change _ = _ * (t.score true i).quad _
    rw [earning]
    exact t.s.earn (t.nonneg _ _) (here w) i

end

def amount (b : Bool) (z : Mark) (x : Vec) : ℝ :=
  if b then z.2.quad x else z.1.quad x

set_option backward.isDefEq.respectTransparency false in
lemma amount_voucher (b i x) :
    amount b (t.voucher.z i) x = t.X b x ⬝ₘ t.s.mean i := by
  rw [← earning]
  cases b <;> rfl

def vv (b b' : Bool) (x y : Vec) : ℝ :=
  ⟪t.s.g (t.X b x), t.s.g (t.X b' y)⟫

def pairErr (x y : Vec) : ℝ :=
  t.s.b (t.X false x) (t.X false y) - t.vv false false x y

lemma purse_sub [Palette] (b x) :
    t.purse b x - t.vv b b x x = t.s.res (t.s.G (t.X b x)) ^ 2 := by
  rw [purse, t.s.size_split, t.s.cen_G (t.nonneg _ _), vv,
    real_inner_self_eq_norm_sq, add_sub_cancel_left]

/-- Observable equations at a voucher (without mentioning its grading). -/
structure Receipt {L : Type*} [RankLat L] (v : Voucher L) : Prop where
  capital (i) : v.capital i = t.purse false (unit i)
  bank (w) : v.bank w = t.purse true (rvec w)
  av (b b' x y) :
    v.av (fun z => amount b z x * amount b' z y) = t.vv b b' x y
  fee (x y) :
    t.B.e (t.X false x) (t.X false y) -
      v.av (fun z => Walk.bill (t.B.κ false) x y z.1) = t.pairErr x y

lemma rebate (x y) :
    t.s.b (t.X false x) (t.X false y) =
      t.B.e (t.X false x) (t.X false y) +
      t.B.κ false * ‖t.s.g (t.Y false x y)‖ ^ 2 :=
  t.s.b_same (t.B.block false) (t.axis false x) (t.axis false y)

set_option backward.isDefEq.respectTransparency false in
theorem receipt : t.Receipt t.voucher where
  capital _ := rfl
  bank _ := rfl
  av b c x y := by
    rw [Voucher.av, vv, t.s.inner_g]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [amount_voucher, amount_voucher, ← mul_assoc]
    rfl
  fee x y := by
    rw [pairErr, rebate, ← sub_sub_eq_add_sub, ← real_inner_self_eq_norm_sq]
    -- e + bonus - dot = e - (dot - bonus)
    rw [vv, t.s.inner_g, t.s.inner_g, Finset.mul_sum]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change t.s.w i * Walk.bill _ _ _ (t.score false i) = _
    rw [Walk.bill, earning, earning, bill]
    ring

end Paymaster
end OAI.NumberTheory.BSD.C11.E
