module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.BetaImpl

/-!
# Evaluation kernels and branch tags
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable (j i : ℤ) (σ : K →+* CPlus p)

namespace Ink

open Twist

lemma exists_beta :
    ∃ b : Twist (Ink p) K, ∀ {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A],
      ∀ x : Twist (Font p A) K, base _ b ∣ x ↔ eval 0 σ x = 0 := by
  exact exists_beta_impl σ

def beta : Twist (Ink p) K :=
  phi (-j) (exists_beta σ).choose

lemma phi_beta : phi i (beta j σ) = beta (j-i) σ := by
  rw [beta, beta, ← phi_add, show i + -j = -(j-i) by abel]

lemma base_beta_dvd {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
    (x : Twist (Font p A) K) :
    base _ (beta j σ) ∣ x ↔ eval j σ x = 0 := by
  have h := (exists_beta σ).choose_spec (phi j x)
  rw [eval_phi, zero_add] at h
  rw [← h, beta, ← phi_base]
  nth_rw 1 [← map_dvd_iff (phi (p := p) (A := A) (K := K) j)]
  simp [← phi_add]

lemma beta_dvd (x : Twist (Ink p) K) :
    beta j σ ∣ x ↔ eval j σ x = 0 := by simpa using base_beta_dvd j σ x

@[simp] lemma eval_beta : eval j σ (beta j σ) = 0 := (beta_dvd ..).mp dvd_rfl

end Ink

namespace Twist

open Ink
variable {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]

def Tag (m : ℕ) (x : Twist (Font p A) K) : Prop :=
  base _ (beta j σ)^m ∣ x

def Tint (m : ℕ) (b : ℝ) (x : Twist (Font p A) K) : Prop :=
  ∃ y, Tag j σ m (x - shade p b • y)

variable {j σ} {m n : ℕ} {a b : ℝ} {x y : Twist (Font p A) K}

namespace Tag

lemma mono (hx : Tag j σ m x) (hm : n ≤ m) : Tag j σ n x :=
  dvd_trans (pow_dvd_pow _ hm) hx

@[simp] lemma zero : Tag j σ m (0 : Twist (Font p A) K) := dvd_zero _

@[simp] lemma zero_order : Tag j σ 0 x := by simp [Tag]

lemma one_order : Tag j σ 1 x ↔ eval j σ x = 0 := by rw [Tag, pow_one, base_beta_dvd]

lemma self : Tag j σ m (base (Font p A) (beta j σ)^m) := dvd_rfl

lemma ink {x : Twist (Ink p) K} : Tag j σ m x ↔ beta j σ ^ m ∣ x := by rw [Tag, base_self]

lemma eval_zero (hx : Tag j σ m x) (hm : 0 < m) : eval j σ x = 0 :=
  one_order.mp (hx.mono hm)

lemma add (hx : Tag j σ m x) (hy : Tag j σ m y) : Tag j σ m (x+y) := dvd_add hx hy

lemma sub (hx : Tag j σ m x) (hy : Tag j σ m y) : Tag j σ m (x-y) := dvd_sub hx hy

lemma neg (hx : Tag j σ m x) : Tag j σ m (-x) := dvd_neg.mpr hx


lemma iff_of_sub (h : Tag j σ m (x-y)) : Tag j σ m x ↔ Tag j σ m y :=
  ⟨fun hx => by simpa using hx.sub h, fun hy => by simpa using h.add hy⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Twist (Font p A) K} (h : ∀ i ∈ s, Tag j σ m (f i)) :
    Tag j σ m (∑ i ∈ s, f i) := Finset.dvd_sum h

lemma mul_left (hy : Tag j σ m y) (x : Twist (Font p A) K) : Tag j σ m (x*y) :=
  dvd_mul_of_dvd_right hy _

lemma mul_right (hx : Tag j σ m x) (y : Twist (Font p A) K) : Tag j σ m (x*y) :=
  dvd_mul_of_dvd_left hx _

lemma smul (hx : Tag j σ m x) (y : Ink p) : Tag j σ m (y • x) := by
  rw [smul_eq]; exact hx.mul_left _

lemma mul (hx : Tag j σ m x) (hy : Tag j σ n y) : Tag j σ (m+n) (x*y) := by
  rw [Tag, pow_add]; exact mul_dvd_mul hx hy

lemma pow (hx : Tag j σ m x) (n : ℕ) : Tag j σ (m*n) (x^n) := by
  rw [Tag, pow_mul]; exact pow_dvd_pow_of_dvd hx _

lemma phi : Tag (j-i) σ m (phi i x) ↔ Tag j σ m x := by
  rw [Tag, ← phi_beta, ← phi_base, ← map_pow, map_dvd_iff, Tag]

lemma base {x : Twist (Ink p) K} (hx : Tag j σ m x) :
    Tag j σ m (base (Font p A) x) := by
  rw [Tag, ← map_pow]; exact map_dvd _ (ink.mp hx)


lemma map {B : Type} [NormedCommRing B] [WNice B] [NormedAlgebra (CPlus p) B] [FontFrame p B]
    (hx : Tag j σ m x) (f : Font p A →ₗ[Ink p] Font p B) :
    Tag j σ m (mapLinear f x) := by
  rw [Tag, ← map_pow] at hx ⊢
  obtain ⟨y,rfl⟩ := hx
  rw [mapLinear_base_mul]; exact dvd_mul_right ..

lemma tint (hx : Tag j σ m x) : Tint j σ m b x := ⟨0,by simpa⟩

end Tag

namespace Tint

lemma mono (hx : Tint j σ m b x) (hm : n ≤ m) (hab : a ≤ b) : Tint j σ n a x := by
  obtain ⟨y,hy⟩ := hx
  obtain ⟨z,hz⟩ := shade_dvd p hab
  rw [hz, mul_smul] at hy
  exact ⟨_,hy.mono hm⟩

@[simp] lemma zero : Tint j σ m b (0 : Twist (Font p A) K) := Tag.zero.tint

@[simp] lemma zero_order : Tint j σ 0 b x := Tag.zero_order.tint

lemma nonpos (hb : b ≤ 0) : Tint j σ m b x :=
  ⟨x,by rw [shade_of_nonpos p hb, one_smul, sub_self]; exact Tag.zero⟩

@[simp] lemma zero_bound : Tint j σ m 0 x := nonpos le_rfl

@[simp] lemma posPart : Tint j σ m b⁺ x ↔ Tint j σ m b x := by simp [Tint]

lemma shade_smul (x : Twist (Font p A) K) : Tint j σ m b (shade p b • x) := ⟨x,by simp⟩


lemma add (hx : Tint j σ m b x) (hy : Tint j σ m b y) : Tint j σ m b (x+y) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  exact ⟨u+v,by rw [smul_add, add_sub_add_comm]; exact hu.add hv⟩

lemma neg (hx : Tint j σ m b x) : Tint j σ m b (-x) := by
  obtain ⟨u,hu⟩ := hx
  exact ⟨-u,by rw [smul_neg]; simpa [sub_eq_add_neg, add_comm] using hu.neg⟩

lemma sub (hx : Tint j σ m b x) (hy : Tint j σ m b y) : Tint j σ m b (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma iff_of_sub (h : Tint j σ m b (x-y)) : Tint j σ m b x ↔ Tint j σ m b y :=
  ⟨fun hx => by simpa using hx.sub h, fun hy => by simpa using h.add hy⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Twist (Font p A) K}
    (h : ∀ i ∈ s, Tint j σ m b (f i)) : Tint j σ m b (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma mul_left (hy : Tint j σ m b y) (x : Twist (Font p A) K) : Tint j σ m b (x*y) := by
  obtain ⟨v,hv⟩ := hy
  exact ⟨x*v, by rw [← mul_smul_comm, ← mul_sub]; exact hv.mul_left x⟩


lemma mul_right (hx : Tint j σ m b x) (y : Twist (Font p A) K) : Tint j σ m b (x*y) := by
  rw [mul_comm]; exact hx.mul_left y

lemma smul (hx : Tint j σ m b x) (y : Ink p) : Tint j σ m b (y • x) := by
  rw [smul_eq]; exact hx.mul_left _

lemma mul_order (hx : Tint j σ m b x) (hy : Tint j σ n b y) :
    Tint j σ (m+n) b (x*y) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  refine ⟨u*y+(x-shade p b • u)*v, ?_⟩
  rw [smul_add, ← smul_mul_assoc, sub_add_eq_sub_sub, ← sub_mul, ← mul_smul_comm, ← mul_sub]
  exact hu.mul hv

lemma mul (hx : Tint j σ m a x) (hy : Tint j σ m b y) :
    Tint j σ m (a+b) (x*y) := by
  rcases le_total a 0 with h|h
  · exact (hy.mul_left x).mono le_rfl (by linarith)
  rcases le_total b 0 with h'|h'
  · exact (hx.mul_right y).mono le_rfl (by linarith)
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  refine ⟨u*v, ?_⟩
  rw [shade_add p h h', mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
  simpa only [sub_mul, mul_sub, sub_add_sub_cancel] using
    (hu.mul_right y).add (hv.mul_left (shade p a • u))


lemma phi : Tint (j-i) σ m ((p:ℝ)^i*b) (phi i x) ↔ Tint j σ m b x := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨u,rfl⟩ := (Twist.phi i).surjective u
    rw [← phi_shade, ← phi_ink_smul, ← map_sub, Tag.phi] at h
    exact ⟨u,h⟩
  · rintro ⟨u,h⟩
    exact ⟨Twist.phi i u,by rw [← phi_shade, ← phi_ink_smul, ← map_sub, Tag.phi]; exact h⟩

lemma base {x : Twist (Ink p) K} (hx : Tint j σ m b x) :
    Tint j σ m b (base (Font p A) x) := by
  obtain ⟨u,h⟩ := hx
  exact ⟨Twist.base _ u,by rw [← base_smul, ← map_sub]; exact h.base⟩

lemma map {B : Type} [NormedCommRing B] [WNice B] [NormedAlgebra (CPlus p) B] [FontFrame p B]
    (hx : Tint j σ m b x) (f : Font p A →ₗ[Ink p] Font p B) :
    Tint j σ m b (mapLinear f x) := by
  obtain ⟨u,h⟩ := hx
  exact ⟨mapLinear f u,by rw [← map_smul, ← map_sub]; exact h.map f⟩

end Tint

variable (j σ) (A : Type) [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
  [FontFrame p A]

def tagIdeal (m : ℕ) : Ideal (Twist (Font p A) K) :=
  Ideal.span {base _ (beta j σ)^m}

def tintIdeal (m : ℕ) (b : ℝ) : Ideal (Twist (Font p A) K) :=
  tagIdeal j σ A m ⊔ Ideal.span {algebraMap _ _ (shade p b)}

variable {j σ A} {x : Twist (Font p A) K}

lemma mem_tagIdeal : x ∈ tagIdeal j σ A m ↔ Tag j σ m x :=
  Ideal.mem_span_singleton

lemma mem_tintIdeal : x ∈ tintIdeal j σ A m b ↔ Tint j σ m b x := by
  rw [tintIdeal, Submodule.mem_sup]
  simp only [mem_tagIdeal, Ideal.mem_span_singleton, Tint, smul_eq]
  constructor
  · rintro ⟨u,h,_,⟨v,rfl⟩,rfl⟩
    exact ⟨v,by simpa⟩
  · exact fun ⟨v,h⟩ => ⟨_,h,_,⟨v,rfl⟩,sub_add_cancel ..⟩

end Twist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
