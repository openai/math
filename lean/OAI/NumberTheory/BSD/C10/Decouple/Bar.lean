module
public import OAI.NumberTheory.BSD.C10.Decouple.Scene
public import OAI.NumberTheory.BSD.C10.DSL.Floor
public import OAI.NumberTheory.BSD.C10.DSL.Omission
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.QMx.Tactic
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Function
open scoped Quaternion Matrix

namespace OAI.NumberTheory.BSD.C10.Decoupling

open QHerm

/-- Batch injectivity input (derived later). -/
def WideInjective (e : Engine) : Prop :=
  ∀ (p : PConfig) (I : Idx) (u : I ↪ p.A) {D d : ℝ}, 0 < D → 0 ≤ d →
    (∀ i, (e.a:ℝ) * (D - (p.floor.m (u i) (u i)).re) ≤ d) →
    Injective (e.exit (Batch.face p.cfg I u D) (Batch.exit I D d)).lim

private theorem residue_down {A J : Idx} (U : AuxList J) (f : J ↪ A)
    (M I : Idx) (u : M → A) (v : I → A) (D c : ℝ) (X : QHerm A) :
    residue M I u v D c ((U.push A f).down X) =
      residue M I u v D c X +
        (U.tilt (-X.submatrix f)).cong (Matrix.fromRows (X.off f u)ᴴ (X.off f v)ᴴ) := by
  rw [AuxList.down, AuxList.up_eq, AuxList.tilt_push, show (-X).submatrix f = -X.submatrix f from rfl]
  unfold residue
  qmx

private theorem pair_add (a : ℕ) (S : Seed) (J I : Idx) (B : Matrix J I ℍ)
    (n : ℕ) (K : QHerm J) :
    pair a n (S.right • (1 : QHerm I)) S.ε +
      K.cong (Matrix.fromRows
        (√S.δ • (B * (fan I n)ᴴ))ᴴ (√S.δ • B)ᴴ) =
    pair a n (S.barred (K.cong Bᴴ)) S.ε := by
  unfold Seed.barred pair
  rw [pool_eq, pool_eq]
  have h := Real.sq_sqrt S.δ_pos.le
  qmx
  all_goals cash only [h]

variable {c C : Cfg} {b : Pack palette}

/-! Fixed data after dropping groups. -/
namespace Bar

def U (L : Face c C b) : AuxList C.A :=
  L.auxList.push C.A L.anc

def payload {I : Type} (L : Face c C b) (X : QHerm C.A)
    (B : Matrix C.A I ℍ) : QHerm I :=
  ((U L).tilt (-X)).cong Bᴴ

def ratio (e : Engine) (L : Face c C b) (X : QHerm C.A) : ℝ :=
  e.N.mixedV b.bg (L.res (L.down X))

def load (e : Engine) (L : Face c C b) (w : Exit b) (X : QHerm C.A) : ℝ :=
  (e.out w).lim.vol / ratio e L X

@[implicit_reducible] def omitP (q : PConfig) (L : Face c C b) (f : C.Hom q.cfg) : PConfig :=
  q.ofHom (L.pullBack f).toHom

theorem omit_floor (q : PConfig) (L : Face c C b) (f : C.Hom q.cfg) :
    (omitP q L f).floor = ((U L).push q.A f.anc).down q.floor := by
  have h : L.anc.trans f.anc = (L.pullHom f).anc :=
    congrArg (·.anc) (L.pull_sq f).comm
  rw [← (L.pullBack f).down_floor (omitP q L f) q, Face.down,
    (L.pull_sq f).auxList, U, AuxList.push_push, h]
  rfl

theorem omit_load [EliminationLaws] (e : Engine) [e.Good] [e.N.CenterBasic]
    (q : PConfig) (L : Face c C b) (w : Exit b) (f : C.Hom q.cfg)
    {X : QHerm C.A} (hX : q.floor.submatrix f.anc = X) :
    (e.sec (omitP q L f).cfg).lim.vol * (e.out w).lim.vol =
      (e.sec q.cfg).lim.vol * load e L w X := by
  have s := L.pull_sq f
  have h : (e.sec q.cfg).lim.vol =
      (e.sec (omitP q L f).cfg).lim.vol * ratio e L X := by
    rw [e.sec_elim (omitP q L f) (L.pullBack f), s.res,
      s.down_floor (omitP q L f) q, hX]
    rfl
  have nz : ratio e L X ≠ 0 := (mul_ne_zero_iff.mp (h ▸ (e.sec_pos q).ne')).2
  rw [load, h, mul_assoc, mul_div_cancel₀ _ nz]

end Bar

/-!
Apply to a scene at the right endpoint.
-/

namespace Scene

open Bar
variable {e : Engine} {p : PConfig} {I : Idx} {S : Seed} {n : ℕ}
  {l : Layout e p I S n} {X : QHerm p.A} {B : Matrix p.A I ℍ}
  (s : Scene l X B S.right) (L : Face c p.cfg b)

abbrev bar := omitP s.q L s.f.hom

theorem bar_joint :
    residue l.M I s.u s.v l.D l.c (s.bar L).floor =
      pair e.a n (S.barred (payload L X B)) S.ε := by
  have hf : s.q.floor.submatrix s.f.hom.anc = X := s.pre_cov
  have hu : s.q.floor.off s.f.hom.anc s.u = √S.δ • (B * (fan I n)ᴴ) :=
    (congrArg (·.off l.old.anc l.u) s.m.cov).trans (l.Y_cross_u X B _)
  have hv : s.q.floor.off s.f.hom.anc s.v = √S.δ • B :=
    (congrArg (·.off l.old.anc l.v) s.m.cov).trans (l.Y_cross_v X B _)
  unfold bar
  rw [omit_floor, residue_down, s.joint, hf, hu, hv, pair_add]
  rfl

theorem bar_u :
    l.D • (1 : QHerm l.M) - (s.bar L).floor.submatrix s.u =
      pool e.a n (S.barred (payload L X B) + S.ε • 1) :=
  congrArg (·.submatrix Sum.inl) (s.bar_joint L)

variable (w : Exit b) (cert : S.BarCert e.N I n (payload L X B) (load e L w X))

include cert in
theorem bar_injective (wide : WideInjective e) :
    Injective (e.exit (Batch.face (s.bar L).cfg l.M s.u l.D) l.x.long).lim := by
  refine wide _ _ _ l.hD (S.long_pos n).le (fun i => ?_)
  have h := cert.wide i
  rw [← s.bar_u L, diag_sub, diag_smul, Pi.sub_apply, Pi.smul_apply,
    show (1 : QHerm l.M).diag i = 1 by rw [diag, one_m, Matrix.one_apply_eq]; rfl,
    smul_eq_mul, mul_one] at h
  exact h

variable [DSL] [e.Good] [e.N.CenterBasic]

include cert in
theorem bar_kernel :
    len (e.exit (Axis.face (Batch.add (s.bar L).cfg l.M s.u l.D) I s.v l.hc)
      l.x.aux).lim.ker * (e.out w).lim.vol ≤ S.h * s.postDiv := by
  obtain ⟨k,-,hk,cost⟩ := cert.aux
  refine le_trans (mul_le_mul_of_nonneg_right
    (cost.sound e (s.bar L) l.M I s.u s.v l.hD l.hc l.pivot (s.bar_joint L))
    (Obj.vol_nonneg (e.out w).lim)) ?_
  have h : (e.sec (s.bar L).cfg).lim.vol * (e.out w).lim.vol =
      s.vol * load e L w X := omit_load e _ _ _ _ s.pre_cov
  rw [mul_comm _ k, mul_assoc k, h, postDiv, s.vol'_eq, mul_assoc s.vol,
    mul_left_comm k, mul_left_comm S.h]
  exact mul_le_mul_of_nonneg_left hk s.vol_pos.le

include cert in
theorem excess (wide : WideInjective e) {E : e.External} (V : Formula e p.cfg E) :
    let K := V ⊓ Formula.exitPull L w ⊥
    s.roof.tRank s.postDiv V - s.roof.tRank s.postDiv K ≤
      s.roof.pRank l.x s.postDiv V - s.roof.pRank l.x s.postDiv K + S.h * E.lim.vol :=
  s.health.excess (s.bar_kernel L w cert)
    (Roof.bridge_bar s.q.cfg s.f.hom l.M s.u l.D s.lift.toAuxList l.x L w
      (s.bar_injective L w cert wide) V)

end Scene

end OAI.NumberTheory.BSD.C10.Decoupling
