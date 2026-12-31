module

public import OAI.NumberTheory.Langlands.Study.StudyWitt
public import OAI.NumberTheory.Langlands.Digit.Moves
public import OAI.NumberTheory.Langlands.Fr.Path
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Twist
import OAI.NumberTheory.Langlands.Study.StudyWittBasic
import OAI.NumberTheory.Langlands.Fr.Clear

/-!
# Rolling sheets

* `Brush`: replace sheet turn factors legwise, by analytic coefficients
  in frame image of Ainf, each shallow-linked to p (in both directions,
  through fixed fraction of turn depth).
* `Wet.bounds`: traceLeg paths all fit a common denominator (any duration).
* `Wet.ink`: cumulative coefficients regular.
* `Roller`: contract including existence of physical digit motion.

## Linked through a depth
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period Digit Fr

namespace Roll

variable {p : ℕ} [Fact p.Prime]
local notation "R" => FrameC p
local notation "A" => AinfC p
local notation "P" => logP p
local notation "K" => Tilt p (Cp p)

def Linked (d : ℝ) (x y : Rˣ) := Fits d x y ∧ Fits d y x

variable {d : ℝ} {x y z : (FrameC p)ˣ}

@[refl] lemma Linked.refl (x : Rˣ) : Linked d x x := ⟨.refl _, .refl _⟩

lemma Linked.mono (h : Linked d x y) {t} (l : t ≤ d) : Linked t x y :=
  ⟨h.1.mono l, h.2.mono l⟩

lemma Linked.trans (h : Linked d x y) (k : Linked d y z) : Linked d x z :=
  ⟨h.1.trans k.1,k.2.trans h.2⟩

lemma Linked.symm (h : Linked d x y) : Linked d y x := ⟨h.2,h.1⟩

lemma links {ι : Type} {s : Finset ι} {x y : ι → Rˣ}
    (h : ∀ i ∈ s, Linked d (x i) (y i)) :
    Linked d (∏ i ∈ s, x i) (∏ i ∈ s, y i) :=
  ⟨Fits.prod fun i hi => (h i hi).1,Fits.prod fun i hi => (h i hi).2⟩

def Wrap (a : A) (x : Rˣ) := x.val = algebraMap A R a

lemma Wrap.fits {a : A} (h : Wrap a x) : Fits d x 1 :=
  Fits.one (by rw [h]; exact isInt_algebraMap _)

lemma wraps {ι : Type} {s : Finset ι} {a : ι → A} {x : ι → Rˣ}
    (h : ∀ i ∈ s, Wrap (a i) (x i)) :
    Wrap (∏ i ∈ s, a i) (∏ i ∈ s, x i) := by
  change Units.coeHom R _ = algebraMap _ _ _
  rw [map_prod,map_prod]
  exact Finset.prod_congr rfl h

lemma dull (m : ℕ) : Wrap ((p:A)^m) (ruby p ^ m) := by
  rw [Wrap,map_pow,map_natCast,Units.val_pow_eq_pow_val]
  rfl

private lemma deeper {r : R} (h : r ∈ ideal p d) (k : ℕ) :
    r^(k+1) ∈ ideal p ((k+1) * d) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul, Nat.cast_succ, ideal, add_div]
    exact Witt.Frame.mul_mem_ideal ih h

lemma repeat_fits {a b : A} (i : Wrap a x) (j : Wrap b y)
    (h : Fits d x y) (k : ℕ) (hk : 0 < k) :
    Fits (k*d) (x^k) y := by
  obtain _|k := k
  · exact absurd hk (lt_irrefl _)
  obtain ⟨c,t⟩ := h
  have m := Ideal.mul_mem_right y.val _ t
  rw [sub_mul, ← Units.val_mul, div_mul_cancel, i, j, ← map_mul, ← map_sub] at m
  have dvd := sub_dvd_pow_sub_pow a (a - c*b) (k+1)
  rw [sub_sub_cancel,mul_comm c] at dvd
  obtain ⟨e,w⟩ := dvd
  apply Fits.ofApprox (c*e)
  rw [Units.val_pow_eq_pow_val,i,j,mul_comm (algebraMap _ _ _), ← map_pow, ← map_mul,
    ← mul_assoc, ← w, mul_comm b, ← map_sub, sub_sub_cancel,map_pow,Nat.cast_succ]
  exact deeper m _

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Rolling the turn product
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period Digit Fr

namespace Roll

variable {p : ℕ} [Fact p.Prime]
local notation "R" => FrameC p
local notation "A" => AinfC p
local notation "P" => logP p
local notation "K" => Tilt p (Cp p)

open Classical
variable {ι κ : Type} [Fintype κ]

def curve (p : ℕ) [Fact p.Prime] (S : Sheet ι κ) (θ : Equiv.Perm ι)
    {X : Type} [CommMonoid X] (f : κ → ℤ → X) (u : ℝ) (i : ι) :=
  ∏ a, ∏ n ∈ turns (logP p) (S.lo a) (S.hi a) u,
    if (θ ^ n) (S.color a) = i then f a n else 1

variable {S : Sheet ι κ} {θ : Equiv.Perm ι}

lemma curve_wrap {X : κ → ℤ → A} {Y : κ → ℤ → Rˣ}
    (w : ∀ a n, Wrap (X a n) (Y a n)) (u i) :
    Wrap (curve p S θ X u i) (curve p S θ Y u i) := by
  refine wraps fun a _ => wraps fun n _ => ?_
  split
  · exact w a n
  · rw [Wrap,map_one]; rfl

lemma curve_at (f : ℤ → Rˣ) (u i) :
    curve p S θ (fun _ => f) u i = S.fold P θ f u i :=
  (S.fold_prod θ f (logP_pos p) u i).symm

def Lead (p : ℕ) [Fact p.Prime] (S : Sheet ι κ) (c : ℝ) : Prop :=
  0 < c ∧ ∀ a, c ≤ logP p * Real.exp (S.lo a)

lemma through {c m t : ℝ} (l : Lead p S c) (hm : 0 ≤ m) (ht : t ≤ m*c)
    {a n u} (hn : n ∈ turns P (S.lo a) (S.hi a) u) :
    t * Real.exp (-u) ≤ m * bite p n := by
  apply le_trans (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (S.bite_le u n l.2 (S.turns_subset _ u a hn)) hm

lemma paint_base {c m t : ℝ} (l : Lead p S c) (hm : 0 ≤ m) (ht : t ≤ m*c)
    {X : κ → ℤ → Rˣ}
    (h : ∀ a n, Linked (m * bite p n) (X a n) (ruby p)) (u i) :
    Linked (t * Real.exp (-u)) (curve p S θ X u i)
      (ruby p ^ S.times P θ u i) := by
  rw [← S.fold_const θ (logP_pos p), ← curve_at]
  refine links fun a _ => links fun n hn => ?_
  split
  · exact (h a n).mono (through l hm ht hn)
  · exact .refl _

lemma paint_spin {c m t : ℝ} (l : Lead p S c) (hm : 0 ≤ m) (ht : t ≤ m*c)
    (k : κ → ℤ) (r : ∀ a, θ ^ k a = 1)
    {X : κ → ℤ → Rˣ}
    (h : ∀ a n, Linked (m * bite p n) (X a n) (betaU p (n+k a))) (u i) :
    Linked (t * Real.exp (-u)) (curve p S θ X u i)
      ((S.translate (fun a => k a * logP p)).fold (logP p) θ (betaU p) u i) := by
  rw [Sheet.fold_prod _ _ _ (logP_pos p)]
  refine links fun a _ => ?_
  dsimp only [Sheet.translate]
  let e : ℤ ≃ ℤ := Equiv.addRight (k a)
  nth_rw 2 [← Finset.prod_equiv e (s := turns P (S.lo a) (S.hi a) u)
    (f := fun n => if (θ ^ n) (S.color a) = i then betaU p (n+k a) else 1)]
  · refine links fun n hn => ?_
    split
    · exact (h a n).mono (through l hm ht hn)
    · exact .refl _
  · intro n
    rw [mem_turns (logP_pos p),mem_turns (logP_pos p),show e n = n+k a from rfl,
      Int.cast_add,add_mul,← add_assoc]
    simp
  · intro n _
    rw [show e n = n+k a from rfl,zpow_add,r,mul_one]
    split <;> simp_all

lemma curve_step (S : Sheet ι κ) (θ : Equiv.Perm ι) {X : Type} [CommMonoid X]
    (f : K → κ → ℤ → X) :
    StepOn (fun u z => curve p S θ (f z) u) (slit p) := by
  let g := fun a n z => f z a n
  let leg := fun a => Sheet.single (S.color a) (S.lo a) (S.hi a)
  have h : StepOn (fun u a => (leg a).fold P θ (g a) u) (slit p) := .pi fun a =>
    ((leg a).step_fold θ (g a) (logP_pos p) _ _).mono Set.Ioc_subset_Icc_self
  convert h.map (fun b z i => ∏ a, b a i z) using 1
  ext u z i
  simp only [curve,leg,Sheet.fold_single _ _ (logP_pos p),Finset.prod_apply]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun n _ => ?_
  split <;> rfl

lemma times_bound [Finite ι] (p : ℕ) [Fact p.Prime] (S : Sheet ι κ) (θ : Equiv.Perm ι) :
    ∃ m, ∀ u ∈ slit p, ∀ i, S.times (logP p) θ u i ≤ m := by
  have h : StepOn (S.times (logP p) θ) (slit p) :=
    (S.step_times θ (logP_pos p) _ _).mono Set.Ioc_subset_Icc_self
  obtain ⟨j,hj⟩ := h.finite_image.bddAbove
  obtain ⟨m,hm⟩ := (Set.finite_range j).bddAbove
  exact ⟨m,fun u hu i => (hj ⟨u,hu,rfl⟩ i).trans (hm ⟨i,rfl⟩)⟩

omit [Fintype κ] in
lemma get_lead [Finite κ] (p : ℕ) [Fact p.Prime] (S : Sheet ι κ) : ∃ c, Lead p S c := by
  obtain ⟨x,hx⟩ := (Set.finite_range S.lo).bddBelow
  exact ⟨_, mul_pos (logP_pos p) (Real.exp_pos x),
    fun a => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hx ⟨a,rfl⟩)) (logP_pos p).le⟩

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Rolling a sheet
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period Digit Fr

namespace Roll

variable {p : ℕ} [Fact p.Prime]
local notation "R" => FrameC p
local notation "A" => AinfC p
local notation "P" => logP p
local notation "K" => Tilt p (Cp p)

open BLine

structure Brush (p : ℕ) [Fact p.Prime] (κ : Type) where
  el : Tilt p (Cp p) → κ → ℤ → (FrameC p)ˣ
  ink : Tilt p (Cp p) → κ → ℤ → AinfC p

variable {κ : Type}

structure Wet (σ : Study K) (V : Set (BLine K)) (B : Brush p κ) (d : ℝ) : Prop where
  damp : 0 < d
  reg (a : κ) (n : ℤ) : σ.WRegOn V (fun z => B.ink z a n)
  wrap (z) : pt z ∈ V → ∀ a n, Wrap (B.ink z a n) (B.el z a n)
  base (z) : pt z ∈ V → ∀ a n,
    Linked (d * bite p n) (B.el z a n) (ruby p)

/-- Rotation matched at one disk point. -/
def Stamp (B : Brush p κ) (z : K) (k : κ → ℤ) (m : ℝ) :=
  ∀ a n, Linked (m * bite p n) (B.el z a n) (betaU p (n + k a))

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {S : Sheet ι κ} {θ : Equiv.Perm ι} {U : Fr p ι} {g : GL ι ℚ_[p]}

def traceLeg (S : Sheet ι κ) (θ : Equiv.Perm ι) (U : Fr p ι) (g : GL ι ℚ_[p])
    (B : Brush p κ) (z : K) (u : ℝ) :=
  twist U g (curve p S θ (B.el z) u)

def Touch (t : ℝ) (M N : ℝ → Fr p ι) := SubTo t M N ∧ SubTo t N M

variable {B : Brush p κ} {σ : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
    {c d m t : ℝ} {z : Tilt p (Cp p)}

private lemma touch (f : FrSplit U g) {S' : Sheet ι κ}
    (j : ∀ u i, Linked (t * Real.exp (-u))
      (curve p S θ (B.el z) u i) (S'.fold P θ (betaU p) u i)) :
    Touch t (traceLeg S θ U g B z) (S'.path p θ U g) :=
  ⟨fun u _ => f.subAt (fun i => (j u i).1), fun u _ => f.subAt (fun i => (j u i).2)⟩

lemma Stamp.touch (f : FrSplit U g) (l : Lead p S c)
    {k} (r : ∀ a, θ ^ k a = 1) (h : Stamp B z k m) (hm : 0 ≤ m) (ht : t ≤ m*c) :
    Touch t (traceLeg S θ U g B z)
      ((S.translate (fun a => k a * logP p)).path p θ U g) :=
  Roll.touch f (paint_spin l hm ht k r h)

lemma Wet.touch (f : FrSplit U g) (l : Lead p S c)
    (b : Wet σ V B d) (hz : pt z ∈ V)
    (ht : t ≤ d*c) (hc : t ≤ c) :
    Touch t (traceLeg S θ U g B z) (S.path p θ U g) :=
  Roll.touch f (fun u i => (paint_base l b.damp.le ht (b.base z hz) u i).trans
    (Linked.symm (S.fits_base θ u i (fun a => hc.trans (l.2 a)))))

lemma Wet.bounds (f : FrSplit U g) (b : Wet σ V B d) (t : ℝ) :
    ∃ a, ∀ z : K, pt z ∈ V → Bounds g a (traceLeg S θ U g B z) t := by
  obtain ⟨c,l⟩ := get_lead p S
  obtain ⟨n,hn⟩ := times_bound p S θ
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (t / (d*c)))
  obtain ⟨kp,h⟩ := max_lt_iff.mp hk
  have lt := (div_lt_iff₀ (mul_pos b.damp l.1)).mp h
  refine ⟨_,fun z hz => ⟨?_,lat_uniform_pow g (n*k),?_,?_⟩⟩
  · exact (curve_step S θ B.el).map fun g' => twist U g (g' z)
  · intro u hu
    rw [← twist_ruby_pow U]
    apply f.subAt
    intro i
    rw [pow_mul]
    have q := paint_base (θ := θ) l b.damp.le le_rfl (b.base z hz) u i
    apply Fits.mono
      (repeat_fits (dull n) (curve_wrap (b.wrap z hz) u i)
        ((fits_ruby.pow_mono (hn u hu i)).trans q.2) k (by exact_mod_cast kp))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right lt.le (Real.exp_pos _).le
  · intro u _
    rw [← twist_one U]
    exact f.subAt (fun i => (curve_wrap (b.wrap z hz) u i).fits)

omit [Fintype ι] [DecidableEq ι] in
lemma Wet.ink (b : Wet σ V B d) (u i) :
    σ.WRegOn V (fun z => curve p S θ (B.ink z) u i) := by
  classical
  have c (a : κ) (n) :
      (if (θ ^ n) (S.color a) = i then fun z => B.ink z a n else 1) ∈ σ.wReg V := by
    split
    · exact (b.reg _ _).mem
    · exact one_mem _
  have h := prod_mem (t := Finset.univ) (fun (a : κ) _ =>
    prod_mem (t := turns P (S.lo a) (S.hi a) u) (fun n _ => c a n))
  change (fun z => curve p S θ (B.ink z) u i) ∈ σ.wReg V
  convert h using 1
  funext z
  simp only [curve,Finset.prod_apply]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun n _ => ?_
  split <;> rfl

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Analytic sheet-motion contract
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period Digit Fr

namespace Roll


/-- For some denominator usable on the whole disk for this duration,
the twisted path realizes an analytic family. -/
class Roller : Prop where
  moves {p : ℕ} [Fact p.Prime] [IsAlgClosed (Tilt p (Cp p))]
      {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
      {σ : Study (Tilt p (Cp p))} {V} {B : Brush p κ} {d}
      (adm : σ.Admissible) (op : IsOpen V) (sub : V ⊆ σ.region)
      (b : Wet σ V B d)
      (S : Sheet ι κ) (θ : Equiv.Perm ι)
      {U : Fr p ι} {g} (f : FrSplit U g) {T : ℝ} (t : 0 < T) :
    ∃ a, (∀ z, BLine.pt z ∈ V → Bounds g a (traceLeg S θ U g B z) T) ∧
      MovesOn σ V (fun z => path g a (traceLeg S θ U g B z) T)

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
