module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Defs
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Filter AG

namespace AG.Line
variable {X : Space KB} [X.Group] {r : RP} {v : Abs r}
variable {s t : X.Fn} {L M : Line X} {a b c : ℝ}

namespace LE

lemma mono (hs : L.LE v s a) (h : a ≤ b) : L.LE v s b :=
  fun x => (hs x).trans h

lemma nonneg (hs : L.LE v s a) : 0 ≤ a :=
  (L.size_nonneg ..).trans (hs 0)

lemma zero (h : 0 ≤ a) : L.LE v 0 a := fun x => by simpa

lemma neg (hs : L.LE v s a) : L.LE v (-s) a :=
  fun x => by rw [size_neg]; exact hs x

lemma add (hs : L.LE v s a) (ht : L.LE v t a) : L.LE v (s+t) (archLoss r 2 * a) :=
  fun x => (L.size_add_le ..).trans <|
    mul_le_mul_of_nonneg_left (max_le (hs x) (ht x)) (archLoss_nonneg _ (by norm_num))

lemma sub (hs : L.LE v s a) (ht : L.LE v t a) : L.LE v (s-t) (archLoss r 2 * a) := by
  rw [sub_eq_add_neg]; exact hs.add ht.neg

lemma smul (hs : L.LE v s a) {c : KB} (h : v.abs c ≤ b) : L.LE v (c • s) (b*a) :=
  fun x => by rw [size_smul]; exact mul_le_mul h (hs x) (L.size_nonneg ..) ((v.abs.nonneg _).trans h)


lemma sum {ι : Type*} {s : Finset ι} {f : ι → X.Fn}
    (ha : 0 ≤ a) (h : ∀ i ∈ s, L.LE v (f i) a) :
    L.LE v (∑ i ∈ s, f i) (archLoss r s.card * a) :=
  fun _ => size_sum_le s ha fun i hi => h i hi _

lemma one : (0 : Line X).LE v 1 1 := fun _ => by simp

lemma mul (hs : L.LE v s a) (ht : M.LE v t b) :
    (L+M).LE v (s*t) (a*b) :=
  fun x => by rw [size_mul]; exact mul_le_mul (hs x) (ht x) (M.size_nonneg ..) hs.nonneg

lemma pow (hs : L.LE v s a) (n : ℕ) : (n • L).LE v (s^n) (a^n) :=
  fun x => by rw [size_pow]; exact pow_le_pow_left₀ (L.size_nonneg ..) (hs x) _

variable {p : Nat.Primes} {v : Abs (some p)}

lemma add' (hs : L.LE v s a) (ht : L.LE v t a) : L.LE v (s+t) a := by
  simpa using hs.add ht

lemma sub' (hs : L.LE v s a) (ht : L.LE v t a) : L.LE v (s-t) a := by
  simpa using hs.sub ht

end LE

namespace Small
variable {p : Nat.Primes} {v : Abs (some p)}

lemma mem (hs : L.Small v s) : s ∈ L.sects := hs.1
lemma le (hs : L.Small v s) : L.LE v s 1 := hs.2

lemma zero : L.Small v 0 := ⟨Submodule.zero_mem _, .zero zero_le_one⟩

lemma neg (hs : L.Small v s) : L.Small v (-s) :=
  ⟨Submodule.neg_mem _ hs.mem, hs.le.neg⟩


lemma add (hs : L.Small v s) (ht : L.Small v t) : L.Small v (s+t) :=
  ⟨Submodule.add_mem _ hs.mem ht.mem, hs.le.add' ht.le⟩

lemma sub (hs : L.Small v s) (ht : L.Small v t) : L.Small v (s-t) :=
  ⟨Submodule.sub_mem _ hs.mem ht.mem, hs.le.sub' ht.le⟩

lemma smul (hs : L.Small v s) {c : KB} (h : v.abs c ≤ 1) : L.Small v (c • s) :=
  ⟨L.sects.smul_of_tower_mem _ hs.mem, by simpa using hs.le.smul h⟩

lemma one : (0 : Line X).Small v 1 := ⟨one_mem, .one⟩

lemma mul (hs : L.Small v s) (ht : M.Small v t) : (L+M).Small v (s*t) :=
  ⟨mul_mem hs.mem ht.mem, by simpa using hs.le.mul ht.le⟩

lemma pow (hs : L.Small v s) (n : ℕ) : (n • L).Small v (s^n) :=
  ⟨pow_mem hs.mem n, by simpa using hs.le.pow n⟩

end Small

namespace Nice

lemma small (hs : L.Nice s a) {p} (v : Abs (some p)) : L.Small v s :=
  ⟨hs.mem, by simpa using hs.le v⟩

lemma mono (hs : L.Nice s a) (h : a ≤ b) : L.Nice s b :=
  ⟨hs.mem, fun v => (hs.le v).mono (archLoss_mono _ (Real.exp_le_exp.mpr h))⟩

lemma zero : L.Nice 0 a :=
  ⟨L.sects.zero_mem, fun _ => .zero (archLoss_nonneg _ (Real.exp_pos _).le)⟩


lemma neg (hs : L.Nice s a) : L.Nice (-s) a :=
  ⟨L.sects.neg_mem hs.mem, fun v => (hs.le v).neg⟩

lemma add (hs : L.Nice s a) (ht : L.Nice t a) : L.Nice (s+t) (a+1) := by
  refine ⟨L.sects.add_mem hs.mem ht.mem, fun v => ((hs.le v).add (ht.le v)).mono ?_⟩
  rw [add_comm, Real.exp_add, ← archLoss_mul]
  apply archLoss_mono
  exact mul_le_mul_of_nonneg_right (by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1) (Real.exp_pos _).le

lemma sub (hs : L.Nice s a) (ht : L.Nice t a) : L.Nice (s-t) (a+1) := by
  rw [sub_eq_add_neg]; exact hs.add ht.neg

lemma sum {ι : Type*} {s : Finset ι} {f : ι → X.Fn}
    (h : ∀ i ∈ s, L.Nice (f i) a) (hb : s.card ≤ Real.exp b) :
    L.Nice (∑ i ∈ s, f i) (a+b) := by
  refine ⟨Submodule.sum_mem _ fun i hi => (h i hi).mem, fun {r} v => ?_⟩
  refine (LE.sum (archLoss_nonneg r (Real.exp_pos _).le) (fun i hi => (h i hi).le v)).mono ?_
  rw [add_comm, Real.exp_add, ← archLoss_mul]
  exact archLoss_mono _ (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)



lemma smul (hs : L.Nice s a) {c : KB}
    (h : ∀ {r} (v : Abs r), v.abs c ≤ archLoss r (Real.exp b)) :
    L.Nice (c • s) (a+b) := by
  refine ⟨L.sects.smul_of_tower_mem _ hs.mem, fun v => ?_⟩
  rw [add_comm, Real.exp_add, archLoss_mul]
  exact (hs.le v).smul (h v)

lemma one : (0 : Line X).Nice 1 0 :=
  ⟨one_mem, fun _ => by rw [Real.exp_zero, archLoss_one]; exact .one⟩

lemma mul (hs : L.Nice s a) (ht : M.Nice t b) :
    (L+M).Nice (s*t) (a+b) :=
  ⟨mul_mem hs.mem ht.mem, fun v => by
    rw [Real.exp_add, archLoss_mul]; exact (hs.le v).mul (ht.le v)⟩

lemma pow (hs : L.Nice s a) (n : ℕ) : (n • L).Nice (s^n) (n*a) :=
  ⟨pow_mem hs.mem n, fun v => by
    rw [Real.exp_nat_mul, archLoss_pow]; exact (hs.le v).pow n⟩

end Nice
end AG.Line

namespace Curve

variable (E : Curve) {A B : HMat ℕ}

@[simp] lemma wLine_zero : E.wLine 0 = 0 := width_zero ..

lemma wLine_add (h : B.Standard True color) :
    E.wLine (A+B) = E.wLine A + E.wLine B := width_add _ _ h



lemma wLine_sub (h : B.Standard True color) :
    E.wLine (A-B) = E.wLine A - E.wLine B := width_sub _ _ h

lemma wLine_neg (h : B.Standard True color) :
    E.wLine (-B) = - E.wLine B := width_neg _ _ h

lemma wLine_nsmul (h : B.Standard True color) (n : ℕ) :
    E.wLine (n • B) = n • E.wLine B := width_nsmul _ _ h n

@[simp] lemma dLine_zero (D) : E.dLine D 0 = 0 := by simp [dLine]

lemma dLine_add {D} (h : (D^2 • B).Standard True color) :
    E.dLine D (A+B) = E.dLine D A + E.dLine D B := by
  rw [dLine, smul_add, wLine_add E h]

lemma dLine_sub {D} (h : (D^2 • B).Standard True color) :
    E.dLine D (A-B) = E.dLine D A - E.dLine D B := by
  rw [dLine, smul_sub, wLine_sub E h]

lemma eventually_dLine_add (h : B.Allowed) :
    ∀ᶠ D in divFilter, E.dLine D (A+B) = E.dLine D A + E.dLine D B :=
  h.eventually_doubled_sq.mono fun _ h => E.dLine_add h.standard

lemma eventually_dLine_sub (h : B.Allowed) :
    ∀ᶠ D in divFilter, E.dLine D (A-B) = E.dLine D A - E.dLine D B :=
  h.eventually_doubled_sq.mono fun _ h => E.dLine_sub h.standard

end Curve


namespace LitMult

variable {E : Curve} {A B : HMat ℕ} {s t : LitMult E} {a b : ℝ}

namespace Good

lemma congr (hs : Good A s a) (e : s =ᶠ[divFilter] t) : Good A t a where
  allowed := hs.allowed
  mem := (e.and hs.mem).mono fun _ h => h.1 ▸ h.2
  over := hs.over.imp fun _ h => (e.and h).mono fun _ h => h.1 ▸ h.2
  bound := hs.bound.imp fun _ h => ⟨h.1, (e.and h.2).mono fun _ h => h.1 ▸ h.2⟩

lemma mono (hs : Good A s a) (h : a ≤ b) : Good A s b := by
  refine ⟨hs.allowed, hs.mem, hs.over, ?_⟩
  refine hs.bound.imp fun _ hn => ⟨hn.1, hn.2.mono fun _ hd _ v => (hd v).mono ?_⟩
  exact mul_le_mul_of_nonneg_left (archLoss_mono _
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (sq_nonneg _)))) (kCost_nonneg ..)

lemma adm (hs : Good A s a) : Adm A s := ⟨_,hs⟩

lemma zero (h : A.Allowed) : Good A (0 : LitMult E) a where
  allowed := h
  mem := .of_forall fun _ => Submodule.zero_mem _
  over := ⟨⊥, .of_forall fun _ => .zero⟩
  bound := ⟨1, one_pos, .of_forall fun _ _ _ =>
    .zero (mul_nonneg (kCost_nonneg ..) (archLoss_nonneg _ (Real.exp_pos _).le))⟩


lemma neg (hs : Good A s a) : Good A (-s) a where
  allowed := hs.allowed
  mem := hs.mem.mono fun _ h => Submodule.neg_mem _ h
  over := hs.over.imp fun _ h => h.mono fun _ h => h.neg
  bound := hs.bound.imp fun _ h => ⟨h.1, h.2.mono fun _ h _ v => (h v).neg⟩

lemma one : Good 0 (1 : LitMult E) 0 where
  allowed := .zero
  mem := .of_forall fun _ => by rw [Curve.dLine_zero]; exact Line.one_mem
  over := ⟨⊥, .of_forall fun _ => .one⟩
  bound := ⟨1, one_pos, .of_forall fun _ _ _ => by
    simpa using (Line.LE.one (X := E.world))⟩

lemma mul (hs : Good A s a) (ht : Good B t b) : Good (A+B) (s*t) (a+b) where
  allowed := hs.allowed.add ht.allowed
  mem := by
    filter_upwards [hs.mem, ht.mem, E.eventually_dLine_add (A := A) ht.allowed]
      with D hs ht h
    rw [h]; exact Line.mul_mem hs ht
  over := by
    obtain ⟨F,hF⟩ := hs.over
    obtain ⟨G,hG⟩ := ht.over
    exact ⟨F⊔G, (hF.and hG).mono fun _ h => (h.1.mono le_sup_left).mul (h.2.mono le_sup_right)⟩

  bound := by
    obtain ⟨n,hn,h⟩ := hs.bound
    obtain ⟨m,hm,j⟩ := ht.bound
    refine ⟨n*m, mul_pos hn hm, ?_⟩
    filter_upwards [h, j, E.eventually_dLine_add (A := A) ht.allowed] with D h j l
    intro r v
    rw [l, kCost_mul, add_mul, Real.exp_add, archLoss_mul, mul_mul_mul_comm]
    exact (h v).mul (j v)

lemma add (hs : Good A s a) (ht : Good A t a) : Good A (s+t) a where
  allowed := hs.allowed
  mem := (hs.mem.and ht.mem).mono fun _ h => Submodule.add_mem _ h.1 h.2
  over := by
    obtain ⟨F,hF⟩ := hs.over
    obtain ⟨G,hG⟩ := ht.over
    exact ⟨F⊔G, (hF.and hG).mono fun _ h => (h.1.mono le_sup_left).add (h.2.mono le_sup_right)⟩
  bound := by
    obtain ⟨n,hn,h⟩ := hs.bound
    obtain ⟨m,hm,j⟩ := ht.bound
    have p := mul_pos hn hm
    refine ⟨2*(n*m), mul_pos (by decide) p, ?_⟩
    filter_upwards [h,j] with D h j
    intro r v
    let f := archLoss r (Real.exp (a * D ^ 2))
    have hf : 0 ≤ f := archLoss_nonneg _ (Real.exp_pos _).le

    have h := (h v).mono <|
      mul_le_mul_of_nonneg_right (kCost_mono _ p (dvd_mul_right ..)) hf
    have j := (j v).mono <|
      mul_le_mul_of_nonneg_right (kCost_mono _ p (dvd_mul_left ..)) hf
    rw [kCost_mul, mul_assoc]
    have h2 : archLoss r 2 ≤ kCost r 2 := by
      simpa using archLoss_le_kCost r (by decide : 0 < 2)
    exact (h.add j).mono (mul_le_mul_of_nonneg_right h2 (mul_nonneg (kCost_nonneg ..) hf))

lemma sub (hs : Good A s a) (ht : Good A t a) : Good A (s-t) a := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

lemma smul (hs : Good A s a) (c : KB) : Good A (c • s) a where
  allowed := hs.allowed
  mem := hs.mem.mono fun _ h => Submodule.smul_of_tower_mem _ c h
  over := by
    obtain ⟨F,hF⟩ := hs.over
    obtain ⟨G,hG⟩ := NF.exists_mem c
    exact ⟨F⊔G, hF.mono fun _ h => (h.mono le_sup_left).smul
      ((le_sup_right (a := F) (b := G)) hG)⟩
  bound := by
    obtain ⟨n,hn,h⟩ := hs.bound
    obtain ⟨m,hm,j⟩ := Abs.exists_le_kCost c
    refine ⟨m*n, mul_pos hm hn, h.mono fun _ h r v => ?_⟩
    rw [kCost_mul, mul_assoc]
    exact (h v).smul (j _ v)

lemma pow (hs : Good A s a) (n : ℕ) : Good (n • A) (s^n) (n*a) := by
  induction n with
  | zero => simpa using (Good.one (E := E))
  | succ n ih =>
    rw [pow_succ, succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hs

lemma sum {ι : Type*} {s : Finset ι} {f : ι → LitMult E}
    (ha : A.Allowed) (h : ∀ i ∈ s, Good A (f i) a) :
    Good A (∑ i ∈ s, f i) a :=
  Finset.sum_induction _ (fun x => Good A x a) (fun _ _ => add) (zero ha) h



lemma prod {ι : Type*} {s : Finset ι} {f : ι → LitMult E}
    {A : ι → HMat ℕ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Good (A i) (f i) (a i)) :
    Good (∑ i ∈ s, A i) (∏ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (Good.one (E := E))
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Finset.prod_insert hb]
    rw [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

lemma of_nice (ha : A.Allowed)
    (ho : ∃ F : NF, ∀ᶠ D in divFilter, (s D).Over F)
    (hn : ∀ᶠ D in divFilter, (E.dLine D A).Nice (s D) (a*D^2)) :
    Good A s a where
  allowed := ha
  mem := hn.mono fun _ h => h.mem
  over := ho
  bound := ⟨1, one_pos, hn.mono fun _ h _ v => by simpa using h.le v⟩

end Good

namespace Adm

lemma allowed (hs : Adm A s) : A.Allowed :=
  hs.elim fun _ h => h.allowed

lemma mem (hs : Adm A s) :
    ∀ᶠ D in divFilter, s D ∈ (E.dLine D A).sects :=
  hs.elim fun _ h => h.mem


lemma congr (hs : Adm A s) (e : s =ᶠ[divFilter] t) : Adm A t :=
  hs.imp fun _ h => h.congr e

lemma zero (h : A.Allowed) : Adm A (0 : LitMult E) :=
  ⟨0,.zero h⟩

lemma one : Adm 0 (1 : LitMult E) :=
  ⟨0,.one⟩

lemma neg (hs : Adm A s) : Adm A (-s) :=
  hs.imp fun _ h => h.neg

lemma add (hs : Adm A s) (ht : Adm A t) : Adm A (s+t) := by
  obtain ⟨a,h⟩ := hs
  obtain ⟨b,j⟩ := ht
  exact ((h.mono (le_max_left a b)).add (j.mono (le_max_right ..))).adm

lemma sub (hs : Adm A s) (ht : Adm A t) : Adm A (s-t) := by
  rw [sub_eq_add_neg]; exact hs.add ht.neg

lemma smul (hs : Adm A s) (c : KB) : Adm A (c • s) :=
  hs.imp fun _ h => h.smul c

lemma mul (hs : Adm A s) (ht : Adm B t) : Adm (A+B) (s*t) :=
  hs.elim fun _ h => ht.elim fun _ j => (h.mul j).adm

lemma pow (hs : Adm A s) (n : ℕ) : Adm (n • A) (s^n) :=
  hs.elim fun _ h => (h.pow _).adm

lemma sum {ι : Type*} {s : Finset ι} {f : ι → LitMult E}
    (ha : A.Allowed) (h : ∀ i ∈ s, Adm A (f i)) :
    Adm A (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (zero ha) h


lemma prod {ι : Type*} {s : Finset ι} {f : ι → LitMult E}
    {A : ι → HMat ℕ}
    (h : ∀ i ∈ s, Adm (A i) (f i)) :
    Adm (∑ i ∈ s, A i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (one (E := E))
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.prod_insert hb]
    rw [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

end Adm

lemma eventually_nice_bake {f : E.world.Fn}
    (h : A.Standard True color) (hf : (E.wLine A).Nice f a) {r : ℚ} (hr : 0 ≤ r) :
    ∀ᶠ D in divFilter, (E.dLine D (r • A)).Nice (bake f r D) (r*a*D^2) := by
  filter_upwards [eventually_k_smul hr A, eventually_k_real hr] with D hk he
  rw [Curve.dLine, ← hk, E.wLine_nsmul h, mul_right_comm, ← he]
  exact hf.pow _

end LitMult
end OAI.NumberTheory.BSD.RADCOM
