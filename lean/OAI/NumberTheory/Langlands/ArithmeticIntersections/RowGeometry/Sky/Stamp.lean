module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Sky

/-!
# Prefix representatives

`Stamp d x a`: cuts x on windows [-d,0], representing a point a in
the sky after prefix inclusion. Keep in mind we work dually to the
input cuts; prefix is the last interval in primal time. Dual rank is
evaluated colength.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Sky

open Arith Filter
open scoped Ac

variable {R : Arith} {v : R.Place} (e : v.Eval)
open scoped Topology

variable {X Y : ℕ → R.C}

def extend (d : ℝ) (x : ∀ n, Cuts v d (X n)) : ∀ n, Slice v X n :=
  fun n => OrderDual.toDual ((slide v n d _).pull (x n))

def point (d : ℝ) (x : ∀ n, Cuts v d (X n)) : Sky e X :=
  (meter e X).lim (extend d x)

variable {e} {d r z : ℝ}

def Stamp (d : ℝ) (x : ∀ n, Cuts v d (X n)) (a : Sky e X) : Prop :=
  (meter e X).Rep (extend d x) a

lemma far_large (d : ℝ) : ∀ᶠ (n : ℕ) in far, d ≤ (n:ℝ) :=
  (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d)).filter_mono far_le

lemma slide_epic (v : R.Place) (dr : d ≤ r) (A : R.C) : (slide v r d A).Epic :=
  v.slide_suffix_epic (neg_le_neg dr) _ _

lemma meter_extend (e : v.Eval) (x : ∀ n, Cuts v d (X n)) {n : ℕ} (dn : d ≤ n) :
    (meter e X).r n (extend d x n) = e.gap ⊤ (x n) := by
  have h := gap_epi e (v.isLocal_reduce ..) (v.isLocal_reduce ..)
    (slide_epic v dn (X n)) ⊤ (x n)
  rw [Mor.pull_top] at h
  exact h

lemma point_stamp {x : ∀ n, Cuts v d (X n)} {C : ℝ}
    (b : ∀ᶠ n in far, e.gap ⊤ (x n) ≤ C) : Stamp d x (point e d x) := by
  refine Scale.Bdd.rep ⟨C,?_⟩
  filter_upwards [far_large d,b] with n dn bn
  exact (meter_extend e x dn).trans_le bn

variable {x y : ∀ n, Cuts v d (X n)} {a b : Sky e X}

lemma of_rep {w} (k : (meter e X).Rep w a)
    (eq : ∀ᶠ n in far, extend d x n = w n) : Stamp d x a := by
  have t := (k.bdd.of_le (eq.mono fun _ u => u.le)).rep
  rw [← t.of_eq k eq]; exact t

lemma stamp_bot : Stamp d (fun _ => ⊤) (⊥ : Sky e X) :=
  of_rep (meter e X).rep_bot (Eventually.of_forall fun _ =>
    congrArg OrderDual.toDual (Mor.pull_top _))

namespace Stamp

variable (h : Stamp d x a) (k : Stamp d y b)
include h

lemma rep : (meter e X).Rep (extend d x) a := h

lemma cong (eq : ∀ᶠ n in far, y n = x n) : Stamp d y a :=
  of_rep h.rep (eq.mono fun _ u => by unfold extend; rw [u])

lemma rank : Tendsto (fun n => e.gap ⊤ (x n)) far (𝓝 (rk a)) :=
  h.rep.rank.congr' ((far_large d).mono fun _ dn => meter_extend e x dn)

lemma skip (z0 : 0 ≤ z) (ok : d ≤ r+z) :
    Stamp r (fun n => grab v r z (x n)) (skip z a) := by
  refine of_rep ((drop_contract e X z).map h.rep) ?_
  filter_upwards [far_large d, far_large r] with n dn rn
  have h₁ := grab_comp z0 le_rfl (rn.trans_eq (add_zero _).symm) ok (x n)
  have h₂ := grab_comp le_rfl z0 (le_add_of_nonneg_right z0)
    (dn.trans_eq (add_zero _).symm) (x n)
  rw [grab_zero, add_zero] at h₁
  rw [grab_zero, zero_add] at h₂
  exact congrArg OrderDual.toDual (h₁.trans h₂.symm)

lemma widen (dr : d ≤ r) :
    Stamp r (fun n => (slide v r d _).pull (x n)) a := by
  simpa only [grab_zero,skip_zero] using h.skip le_rfl (dr.trans_eq (add_zero _).symm)

lemma pull (f : ∀ n, Mor (Y n) (X n)) :
    Stamp d (fun n => (mp v d (f n)).pull (x n)) (pull e f a) := by
  refine of_rep ((pull_contract e f).map h.rep) (Eventually.of_forall fun n => ?_)
  unfold extend pullFn
  change OrderDual.toDual ((v.slide _ _ _ _ _).pull _) =
    OrderDual.toDual (((v.reduce _ _).map (f n)).pull ((v.slide _ _ _ _ _).pull _))
  unfold mp
  rw [← Mor.seq_pull, ← v.slide_nat,Mor.seq_pull]

include k

lemma sup : Stamp d (fun n => x n ⊓ y n) (a ⊔ b) :=
  of_rep (h.rep.sup k.rep) (Eventually.of_forall fun n =>
    congrArg OrderDual.toDual (Mor.pull_inf _ (x n) (y n)))

lemma inf : Stamp d (fun n => x n ⊔ y n) (a ⊓ b) :=
  of_rep (h.rep.inf k.rep) ((far_large d).mono fun n dn =>
    congrArg OrderDual.toDual ((slide_epic v dn _).pull_sup (x n) (y n)))

lemma gap : Tendsto (fun n => e.gap (y n) (x n)) far (𝓝 (gap a b)) := by
  refine (h.rep.gap k.rep).congr' ?_
  filter_upwards [far_large d] with n dn
  exact (meter_gap e X ..).trans (gap_epi e (v.isLocal_reduce ..) (v.isLocal_reduce ..)
    (slide_epic v dn _) (y n) (x n))

lemma le (hy : ∀ᶠ n in far, e.gap (y n) (x n) = 0) : a ≤ b :=
  gap_nonpos.mp (le_of_tendsto (h.gap k) (hy.mono fun _ u => u.le))

lemma mono (hy : ∀ᶠ n in far, y n ≤ x n) : a ≤ b :=
  h.le k (hy.mono fun _ u => e.gap_of_le u)

lemma eq (hy : ∀ᶠ n in far, x n = y n) : a = b :=
  (k.cong hy).rep.unique h.rep |>.symm

end Stamp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Sky
