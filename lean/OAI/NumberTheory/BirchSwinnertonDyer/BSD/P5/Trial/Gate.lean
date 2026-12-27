module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Crop
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Preadditive
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject (MapsTo)

/--
Two chains at one sensor; baseline mass M. First chain V admits
a pin of duration t; second W has a fixed disjoint pin of duration u.
-/
structure Gate (C : Type*) [Category* C] [Abelian C] extends P3.CropSystem C where
  M : ℝ
  u : ℝ
  u_nonneg : 0 ≤ u
  V (t a p z : ℝ) : Subobject (piece p z)
  W (a p z : ℝ) : Subobject (piece p z)

namespace Gate
variable {C : Type*} [Category* C] [Abelian C] (G : Gate C)

structure Laws : Prop where
  shorter {p t a y z} : p ≤ G.M → 0 ≤ t → 0 < a → p ≤ y → y ≤ z →
    (G.V t a p z).push (G.crop p z p y) = G.V t a p y
  later {p q t a z} : q ≤ p → p ≤ G.M → 0 ≤ t → 0 < a → p ≤ z →
    (G.V t a q z).pull (G.crop p z q z) = G.V t a p z
  mono {p t t' a b z} : p ≤ G.M → 0 ≤ t → t ≤ t' → 0 < a → a ≤ b → p ≤ z →
    G.V t a p z ≤ G.V t' b p z
  up {p a b z} : p ≤ G.M → 0 < a → a ≤ b → p ≤ z → G.W a p z ≤ G.W b p z
  start {p a z} : p ≤ G.M → 0 < a → p ≤ z → G.V 0 a p z ≤ G.W a p z
  detect {p t a y z} : p ≤ G.M → 0 ≤ t → 0 < a → G.M + t + a ≤ y → y ≤ z →
    G.V t a p z ⊓ kernelSubobject (G.crop p z p y) ≤ ⊥
  meet {p t a z} : p ≤ G.M → 0 ≤ t → 0 < a → G.M + t + G.u + a ≤ z →
    G.V t a p z ⊓ G.W a p z ≤ G.V 0 a p z

/-- Dyadic cutoff-return operator: d times the rebanding minus
an operator saving up to a on the first pin. -/
def Turns (H : ℝ) (d : ℕ) : Prop :=
  ∀ {p t t' a z}, p ≤ G.M → 0 ≤ t' → t' ≤ t → 0 < a → t ≤ t' + a →
    G.M + t + G.u + (H+1)*a ≤ z →
    ∃ f, MapsTo f (G.V t a p z) (G.V t' a (p-H*a) (z-H*a)) ∧
      MapsTo (d • G.crop p z (p-H*a) (z-H*a) - f)
        (G.W (2*a) p z) (G.W a (p-H*a) (z-H*a))

variable {G}

lemma backtrack {X Y : C} (f : X ⟶ Y) {A B S : Subobject X} (h : A ≤ B)
    (k : B ⊓ kernelSubobject f ≤ ⊥)
    (b : S ≤ B) (p : S.push f ≤ A.push f) : S ≤ A := by
  refine (le_inf b (Subobject.push_le_iff_le_pull.mp p)).trans ?_
  have im : imageSubobject B.arrow = B := (Subobject.push_top _).symm.trans B.push_arrow_top
  rw [Subobject.pull_push, ← im, ← Subobject.push_pull,
    Subobject.pull_sup_of_le _ (h.trans im.ge), Subobject.push_sup,
    Subobject.push_pull, Subobject.push_pull, im]
  exact sup_le (k.trans bot_le) inf_le_right

variable (w : G.Laws) {H : ℝ} (nh : 0 ≤ H) {d : ℕ} (r : G.Turns H d)
    {p z a t : ℝ} (hp : p ≤ G.M)
include w nh r hp

/-- One strip of the first pin, at one doubling step. -/
lemma strip {t' : ℝ} (nt' : 0 ≤ t') (ht : t' ≤ t) (ha : 0 < a)
    (span : t ≤ t' + a) (long : G.M + t + G.u + (H+1)*a ≤ z) :
    MapsTo (d • 𝟙 _) (G.V t a p z ⊓ G.W (2*a) p z) (G.V t' a p z) := by
  let S := G.V t a p z ⊓ G.W (2*a) p z
  let q := p-H*a
  let y := z-H*a
  have hn := mul_nonneg nh ha.le
  have qp : q ≤ p := sub_le_self _ hn
  have hq := qp.trans hp
  have nt := nt'.trans ht
  have len : G.M + t + G.u + a ≤ y := by unfold y; linarith
  have det : G.M + t + a ≤ y := by linarith [G.u_nonneg]
  have py : p ≤ y := by linarith
  have qy := qp.trans py
  have yz : y ≤ z := sub_le_self _ hn
  have seq : G.crop p z p y ≫ G.crop p y q y = G.crop p z q y :=
    G.crop_comp fun _ h => ⟨h.1.1,h.2.2⟩
  have crop : MapsTo (G.crop p z q y) S (G.V t a q y) := by
    rw [← seq, Subobject.MapsTo.comp_pull, w.later qp hp nt ha py]
    exact (show MapsTo _ _ _ from (w.shorter hp nt ha py yz).le).mono_left inf_le_left
  obtain ⟨f,drop,back⟩ := r hp nt' ht ha span long
  have f' := drop.mono_left (show S ≤ _ from inf_le_left)
  have f'' := f'.mono_right (w.mono hq nt' ht ha le_rfl qy)
  have both := MapsTo.inf_right_iff.mpr
    ⟨(crop.nsmul d).sub f'', back.mono_left inf_le_right⟩
  have small := (both.mono_right (w.meet hq nt ha len)).mono_right
    (w.mono hq le_rfl nt' ha le_rfl qy)
  have total := small.add f'
  rw [sub_add_cancel, ← seq, ← nsmul_comp, MapsTo.comp_pull, w.later qp hp nt' ha py] at total

  refine backtrack (G.crop p z p y) (w.mono hp nt' ht ha le_rfl (py.trans yz))
    (w.detect hp nt ha det yz)
    ((MapsTo.of_le inf_le_left).nsmul d) ?_
  rw [← Subobject.push_comp, nsmul_comp, Category.id_comp, w.shorter hp nt' ha py yz]
  exact total

omit w nh r hp in
private lemma mul {X : C} {k j : ℕ} {S T U : Subobject X}
    (h : MapsTo (k • 𝟙 _) S T) (h' : MapsTo (j • 𝟙 _) T U) :
    MapsTo ((k*j) • 𝟙 _) S U := by
  simpa only [nsmul_comp, Category.id_comp, smul_smul] using h.comp h'

lemma strips (nt : 0 ≤ t) (ha : 0 < a) (long : G.M + t + G.u + (H+1)*a ≤ z)
    (k : ℕ) (len : t ≤ k*a) :
    MapsTo (d^k • 𝟙 _) (G.V t a p z ⊓ G.W (2*a) p z) (G.V 0 a p z) := by
  induction k generalizing t with
  | zero =>
    have hz : t = 0 := le_antisymm (by simpa using len) nt
    rw [pow_zero, one_smul, hz]
    exact MapsTo.of_le inf_le_left
  | succ k ih =>
    let b := max (t-a) 0
    have hb : 0 ≤ b := le_max_right ..
    have h : b ≤ t := max_le (by linarith) nt
    have k' : b ≤ k*a := max_le (by push_cast at len; linarith) (by positivity)
    have cut := strip w nh r hp hb h ha (sub_le_iff_le_add.mp (le_max_left ..)) long
    rw [pow_succ']
    exact mul (MapsTo.inf_right_iff.mpr ⟨cut, (MapsTo.of_le inf_le_right).nsmul d⟩)
      (ih hb (by linarith) k')

lemma across (nt : 0 ≤ t) {b : ℝ} (ha : 0 < a) (ab : a ≤ b)
    (long : G.M + t + G.u + (H+1)*b ≤ z) :
    ∃ k : ℕ, k*a ≤ 2*t + 2*b ∧
      MapsTo (d^k • 𝟙 _) (G.V t a p z ⊓ G.W b p z) (G.V 0 a p z) := by
  have pz : p ≤ z := by
    have := mul_nonneg (by linarith : 0 ≤ H+1) (ha.le.trans ab)
    linarith [G.u_nonneg]
  obtain ⟨n,hn⟩ := exists_nat_gt (b/a)
  rw [div_lt_iff₀ ha] at hn
  induction n generalizing a with
  | zero => push_cast at hn; exfalso; linarith
  | succ n ih =>
    have next : ∃ k : ℕ, k*a ≤ t+b ∧
        MapsTo (d^k • 𝟙 _) (G.V t a p z ⊓ G.W b p z) (G.W (2*a) p z) := by
      rcases le_total b (2*a) with h|h
      · refine ⟨0, by push_cast; linarith, ?_⟩
        rw [pow_zero, one_smul]
        exact MapsTo.of_le (inf_le_right.trans (w.up hp (ha.trans_le ab) h pz))
      · have hn' : b < n * (2*a) := by push_cast at hn; linarith
        have ha' : 0 < 2*a := by positivity
        obtain ⟨k,le,s⟩ := ih ha' h hn'
        exact ⟨k, by linarith, s.mono
          (inf_le_inf (w.mono hp nt le_rfl ha (by linarith) pz) le_rfl)
          (w.start hp ha' pz)⟩

    obtain ⟨k,le,s⟩ := next
    have cost : (⌈t/a⌉₊:ℝ)*a ≤ t+a := by
      have h := Nat.ceil_lt_add_one (div_nonneg nt ha.le)
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ ha] at h
      linarith
    refine ⟨k + ⌈t/a⌉₊, by push_cast; linarith, ?_⟩
    rw [pow_add]
    refine mul (MapsTo.inf_right_iff.mpr ⟨(MapsTo.of_le inf_le_left).nsmul _, s⟩)
      (strips w nh r hp nt ha ?_ _ ((div_le_iff₀ ha).mp (Nat.le_ceil _)))
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ab (by linarith))) long

omit w nh r hp in
lemma trade {ℓ n m s : ℕ} (prime : ℓ.Prime) (hp' : 0 < s) (hs : s ≤ ℓ^n)
    {X : C} (tors : ℓ^m • 𝟙 X = 0)
    {A B : Subobject X} (h : MapsTo (s • 𝟙 _) A B) :
    MapsTo (ℓ^n • 𝟙 _) A B := by
  have dvd : s.gcd (ℓ^m) ∣ ℓ^n := by
    obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow prime).mp (Nat.gcd_dvd_right s (ℓ^m))
    have le := (Nat.gcd_le_left (ℓ^m) hp').trans hs
    rw [e] at le ⊢
    exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ prime.one_lt).mp le)
  obtain ⟨b,e⟩ := dvd
  have gc : MapsTo (s.gcd (ℓ^m) • 𝟙 _) A B := by
    rw [← Nat.cast_smul_eq_nsmul ℤ, Nat.gcd_eq_gcd_ab,
      add_smul, mul_comm (s:ℤ), mul_comm ((ℓ^m : ℕ):ℤ),
      mul_smul, mul_smul ((s.gcdB (ℓ^m))), Nat.cast_smul_eq_nsmul,
      Nat.cast_smul_eq_nsmul, tors, smul_zero, add_zero]
    exact h.zsmul _
  rw [e,mul_comm, mul_smul]
  exact gc.nsmul _

/--
Crossing for the two-prime correction. At exponent 2n we budget
a loss of n powers of the prime, so when b>a we keep both ratios t/a
and b/a at most n/(4d).
-/
lemma crossing {ℓ n : ℕ} (prime : ℓ.Prime) (tors : ℓ^(n+n) • 𝟙 (G.piece p z) = 0)
    (pd : 0 < d) (nt : 0 ≤ t) {b : ℝ} (ha : 0 < a) (ab : a ≤ b)
    (budget : a < b → d * (2*t + 2*b) ≤ n*a)
    (long : G.M + t + G.u + (H+1)*b ≤ z) :
    MapsTo (ℓ^n • 𝟙 _) (G.V t a p z ⊓ G.W b p z) (G.V 0 a p z) := by
  rcases ab.eq_or_lt with rfl|lt
  · exact (MapsTo.of_le (w.meet hp nt ha (by linarith [mul_nonneg nh ha.le]))).nsmul _
  obtain ⟨k,hk,m⟩ := across w nh r hp nt ha ab long
  apply trade prime (pow_pos pd k) _ tors m
  have e : (d:ℝ) * k ≤ n := (mul_le_mul_iff_left₀ ha).mp (by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans (budget lt))
  calc
    d^k ≤ (2^d)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2^(d*k) := (pow_mul ..).symm
    _ ≤ ℓ^n := by
      have := prime.two_le
      gcongr
      · exact prime.pos
      · exact_mod_cast e

end Gate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
