module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rebound.Systems
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rebound.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Rebound SharedCat
open scoped ENNReal

open Log P2

variable {R : Realization} {X Y : Raw R.A}

abbrev chip (p : Nat.Primes) (n : ℕ) := CoeffMod.cyc (p.val ^ n)

structure Extension (p : Nat.Primes) (a b : ℕ) where
  incl : chip p a ⟶ chip p (a+b)
  proj : chip p (a+b) ⟶ chip p b
  zero : incl ≫ proj = 0
  mono : Mono incl
  exact : (ShortComplex.mk _ _ zero).Exact

/-- Pullback compatibility (one side) in the exceptional prime, considered
along every short exact extension presented by cyclic groups. -/
def Loyal (p : Nat.Primes) (U : Family X) : Prop :=
  ∀ a b (E : Extension p a b),
    (U p (a+b)).pull ((R.eval.map E.incl).app X) ≤ U p a

variable {p : Nat.Primes} {U : Family X}

lemma Loyal.pull (h : Loyal p U) (f : Y ⟶ X) : Loyal p (pull f U) := by
  intro a b E
  unfold Rebound.pull
  rw [← Subobject.pull_comp]
  erw [← (R.eval.map E.incl).naturality f, Subobject.pull_comp]
  exact Subobject.pull_mono _ (h a b E)

lemma loyal_inf {ι : Type*} {V : ι → Family X}
    (h : ∀ i, Loyal p (V i)) (s : Finset ι) : Loyal p (s.inf V) := by
  intro a b E
  simp only [Finset.inf_apply, Subobject.pull_finset_inf]
  exact Finset.inf_mono_fun (fun i _ => h i a b E)

private lemma has_Extension (p : Nat.Primes) (a b : ℕ) : Nonempty (Extension p a b) := by
  suffices ∀ d : ℕ, d = p.val ^ b * p.val ^ a →
      ∃ (i : chip p a ⟶ CoeffMod.cyc d) (q : CoeffMod.cyc d ⟶ chip p b) (w : i ≫ q = 0),
        Mono i ∧ (ShortComplex.mk i q w).Exact by
    obtain ⟨i,q,w,mono,h⟩ := this (p.val ^ (a+b)) ((pow_add _ a b).trans (mul_comm ..))
    exact ⟨⟨i,q,w,mono,h⟩⟩
  rintro _ rfl
  let K := CoeffMod.block (p.val ^ b) (p.val ^ a)
  exact ⟨K.f,K.g,K.zero,CoeffMod.mono_times (pow_ne_zero _ p.2.ne_zero) _,CoeffMod.block_exact _ _⟩

variable {a b : ℕ}

abbrev Extension.i (E : Extension p a b) (X : Raw R.A) :
    (R.eye p a).obj X ⟶ (R.eye p (a+b)).obj X :=
  (R.eval.map E.incl).app X

abbrev Extension.q (E : Extension p a b) (X : Raw R.A) :
    (R.eye p (a+b)).obj X ⟶ (R.eye p b).obj X :=
  (R.eval.map E.proj).app X

private lemma Extension.mono_i (E : Extension p a b) (X : Raw R.A) : Mono (E.i X) := by
  have := E.mono
  change Mono ((R.eval.flip.obj X).map E.incl)
  infer_instance

private lemma Extension.img_i (E : Extension p a b) (X : Raw R.A) :
    imageSubobject (E.i X) = kernelSubobject (E.q X) :=
  (ShortComplex.exact_iff_image_eq_kernel _).mp (E.exact.map (R.eval.flip.obj X))

lemma Loyal.inf {V : Family X} (h : Loyal p U) (k : Loyal p V) : Loyal p (U ⊓ V) := by
  intro a b E
  simp only [Pi.inf_apply, Subobject.pull_inf]
  exact inf_le_inf (h a b E) (k a b E)

lemma loyal_ker (p) (f : Y ⟶ X) : Loyal p (ker f) := by
  have h : Loyal p (⊥ : Family X) := by
    intro a b E
    change Subobject.pull (E.i X) ⊥ ≤ _
    rw [Subobject.pull_bot, Subobject.kernel_eq_bot_iff.mpr (E.mono_i X)]
    exact bot_le
  have e : ker f = pull f ⊥ := by
    funext q n
    exact (Subobject.pull_bot _).symm
  exact e.symm ▸ h.pull f

lemma Loyal.subadditive (h : Loyal p U) (sys : PP U) (a b : ℕ) :
    esize (U p (a+b)) ≤ esize (U p a) + esize (U p b) := by
  obtain ⟨E⟩ := has_Extension p a b
  have := E.mono_i X
  rw [← esize_inf_add_esize_push (E.q X), ← E.img_i, inf_comm, ← Subobject.push_pull,
    esize_push_of_mono]
  exact add_le_add (esize_mono (h a b E)) (esize_mono (sys.natural E.proj))

/-- A way to certify pullback compatibility: exhibit just this prime's tower as
the ranges of coefficient-compatible copies of a single map, staying monic. -/
lemma loyal_of_range (f : Y ⟶ X)
    (hm : ∀ n, Mono ((R.eye p n).map f))
    (hu : ∀ n, U p n = range f p n) : Loyal p U := by
  intro a b E
  have := E.mono_i X
  have nat : (R.eye p a).map f ≫ E.i X = E.i Y ≫ (R.eye p (a+b)).map f :=
    (R.eval.map E.incl).naturality f
  have nat' : (R.eye p (a+b)).map f ≫ E.q X = E.q Y ≫ (R.eye p b).map f :=
    (R.eval.map E.proj).naturality f
  change (U p (a+b)).pull (E.i X) ≤ _
  rw [hu, hu, range, range,
    ← Subobject.push_le_push_iff (E.i X), Subobject.push_pull, inf_comm,
    ← Subobject.push_pull, E.img_i, ← Subobject.kernel_comp, nat',
    Subobject.kernel_comp]
  simp only [Subobject.kernel_eq_bot_iff.mpr (hm b),Subobject.pull_bot, ← E.img_i,
    ← Subobject.image_comp, nat, le_refl]

open Filter

private lemma normal_bound (sys : PP U) (h : Loyal p U) (n : ℕ) (hn : 0 < n) :
    (esize (U p n)).toReal ≤ n * (esize (U p 1)).toReal := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨finite_family _ _ _,finite_family _ _ _⟩) (h.subadditive sys n 1)
    rw [ENNReal.toReal_add (finite_family _ _ _) (finite_family _ _ _)] at hh
    rw [Nat.cast_succ,add_mul,one_mul]
    exact hh.trans (add_le_add ih le_rfl)

lemma Loyal.shift (h : Loyal p U) (sys : PP U) {B : ℝ}
    (hB : esize (U p 1) < ENNReal.ofReal (B * Real.log p.val))
    (q : Nat.Primes) : ∀ᶠ n : ℕ in atTop,
      esize (U q n) < ENNReal.ofReal (B * Real.log (q.val ^ n : ℕ)) := by
  obtain ⟨r,X,Y,F⟩ := sys.length_formula
  rw [ENNReal.lt_ofReal_iff_toReal_lt (finite_family _ _ _)] at hB
  have lt : r < B := by
    by_contra! high
    have gap : 0 < r * Real.log p.val - (esize (U p 1)).toReal :=
      sub_pos.mpr (hB.trans_le (mul_le_mul_of_nonneg_right high
        (Real.log_pos (by exact_mod_cast p.2.one_lt)).le))
    obtain ⟨n,hn,large⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop ((elen Y).toReal / (r * Real.log p.val - (esize (U p 1)).toReal))))).exists
    have large := (div_lt_iff₀ gap).mp large
    have hf := F.formula p n
    rw [Nat.cast_pow,Real.log_pow] at hf
    linarith only [hf,large, normal_bound sys h n hn,Vol.torsLen_nonneg X (p.val ^ n),
      Vol.torsLen_bound F.finite' (p.val ^ n)]

  have gap : 0 < (B-r) * Real.log q.val :=
    mul_pos (sub_pos.mpr lt) (Real.log_pos (by exact_mod_cast q.2.one_lt))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((elen X).toReal / ((B-r) * Real.log q.val)))] with n hn
  rw [ENNReal.lt_ofReal_iff_toReal_lt (finite_family _ _ _), F.formula, Nat.cast_pow, Real.log_pow]
  linarith only [(div_lt_iff₀ gap).mp hn, Vol.torsLen_bound F.finite (q.val ^ n),
    Vol.torsLen_nonneg Y (q.val ^ n)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest
