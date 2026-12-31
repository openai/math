module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Credit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalyst.Target

/-!
The binomial expression, built with a finite per-factor surcharge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Gauze

open Oscillator OC Literal Filter
open scoped NNRat
variable {p : ℕ} [Fact p.Prime] {N L L' : Type}
variable [Finite L] [Finite L']

open Catalyst
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L} {x : Book N}
variable {z : Plane} {b d t s W η ε : ℝ} {q h : ℚ≥0} {D : Pieces → Signal p L}

variable [Process] [Helpers]

lemma Nib.sum {ι : Type} [Fintype ι] {v : Waves c.s p L} (g : K.Good)
    (f : ι → Waves c.s p L) {τ : ι → ℝ}
    (hf : ∀ i, PriceTag c P K x b (f i) (τ i))
    (hv : Proper K.osc v)
    (e : ∀ l, ∀ᶠ j in c.s.U, ∑ i, f i l j = v l j) :
    PriceTag c P K x b v (∑ i, τ i) := by
  obtain ⟨A,h,p,k⟩ := Nib.collect (S := Finset.univ) g (fun i _ => hf i)
  refine h.write p hv ?_
  have u : A.Makes c.frame b (∑ i, f i) := by
    refine Tray.makes_sum fun i hi => ?_
    obtain ⟨j,hj,eq⟩ := k i hi
    rw [eq]
    exact (Tray.makes_item j).mono hj
  exact u.congr fun l => by simpa [EventuallyEq] using e l

omit [Process] [Helpers] in
lemma stock {v : Waves c.s p L} (g : K.Good) (h : ⟨x,b,v⟩ ∈ K.stock) :
    PriceTag c P K x b v 0 :=
  Nib.tag (Available.of_mem g h)

variable {R : Radix} {f g τ y : ℝ} {V : Pieces → Signal p L}

private lemma bead (hk : K.Good) (a : Bool)
    (ha : PriceTag c P K x (h*b) (power c.frame h (sum2 D a)) τ)
    (hp : parts c R h D V x f y ⊆ K.stock) (j : R.Digit) :
    PriceTag c P K x (R.old j * (h*b) + f)
      (fun l i ↦ R.bead (c.frame.len h i) j (sum2 D a l) (sum2 V a l))
      (R.old j * τ) := by
  have hc : PriceTag c P K x f (crumbs c R h D V (some (a,j))) 0 :=
    stock hk (hp (.inl ⟨_,rfl⟩))
  have ht : PriceTag c P K x (R.old j * (h*b)) (fun l i ↦
      sum2 D a l ^ (R.old j * c.frame.len h i)) (R.old j * τ) := by
    convert ha.pow (R.old j) using 1
    funext l i
    simp [power,← pow_mul,Nat.mul_comm]
  simpa only [add_zero] using! ht.mul hc

private lemma couple (hk : K.Good) (a : Bool)
    (ha : PriceTag c P K x (h*b) (power c.frame h (sum2 D a)) τ)
    (hp : parts c R h D V x f y ⊆ K.stock)
    (j : R.J) :
    PriceTag c P K x (R.count j * (h*b) + (f+f)) (fun l i ↦
      R.couple (c.frame.len h i) j (sum2 D a l) (sum2 V a l))
      (R.count j * τ) := by
  rw [Radix.count,Nat.cast_add,add_mul,add_add_add_comm,add_mul]
  exact (bead hk a ha hp _).mul (bead hk a ha hp _)

private def piles (c : LocalScene p N) (R : Radix) (h : ℚ≥0)
    (D V : Pieces → Signal p L) (j : R.J) : Waves c.s p L :=
  fun l i ↦ R.term (c.frame.len h i) j
    (sum2 D false l) (sum2 D true l) (sum2 V false l) (sum2 V true l)


omit [Finite L] [Process] [Helpers] in
private theorem block_eq (a : Bool) (l : L) :
    sum2 (V+D) a l = sum2 D a l + sum2 V a l := by
  simp [sum2]; abel

private theorem term_tag (hk : K.Good)
    (ha : ∀ a, PriceTag c P K x (h*b) (power c.frame h (sum2 D a)) τ)
    (hp : parts c R h D V x f y ⊆ K.stock)
    (hh : haul c R h (V+D) x g ⊆ K.stock)
    (j : R.J) :
    PriceTag c P K x (R.total j * (h*b) + 5*f + g) (piles c R h D V j)
      (R.total j * τ) := by
  have head : PriceTag c P K x f (crumbs c R h D V none) 0 :=
    stock hk (hp (.inl ⟨_,rfl⟩))
  have blk : PriceTag c P K x g (fun l i ↦ block (c.frame.len h i) j
      (sum2 D false l + sum2 V false l) (sum2 D true l + sum2 V true l)) 0 := by
    simp_rw [← block_eq]
    exact stock hk (hh ⟨j,rfl⟩)
  have pile := (((couple hk false (ha _) hp j).mul
      (couple hk true (ha _) hp (R.flip j))).mul blk).mul head
  rw [add_zero,add_zero,← add_mul] at pile
  rw [Radix.total,Nat.cast_add]
  exact pile.cheaper (by exact le_of_eq (by ring))


def size (R : Radix) : ℝ := ∑ j, R.total j

theorem target_price (hk : K.Good)
    (ha : ∀ a, PriceTag c P K x (h*b) (power c.frame h (sum2 D a)) τ)
    (hp : parts c R h D V x f y ⊆ K.stock)
    (hh : haul c R h (V+D) x g ⊆ K.stock)
    (he : q = h*R.length)
    (hl : Proper K.osc (power c.frame q (sum2 D false + sum2 D true)))
    (scores : ∀ j, q*(b-η) ≤ R.total j * (h*b) + 5*f + g)
    (high : q*(b-η) ≤ y) :
    PriceTag c P K x (q*(b-η))
      (power c.frame q (sum2 D false + sum2 D true)) (size R * τ) := by
  have mop₀ : PriceTag c P K x y (mop c R h D V) 0 := stock hk (hp (.inr rfl))
  rw [show size R * τ = ∑ j : Option R.J, j.elim 0 (fun i => R.total i * τ) by
    rw [Fintype.sum_option,size,Finset.sum_mul]
    exact (zero_add _).symm]
  refine Nib.sum hk (fun j => j.elim (mop c R h D V) (piles c R h D V)) ?_ hl ?_
  · rintro (_ | j)
    · exact mop₀.cheaper high
    · exact (term_tag hk ha hp hh j).cheaper (scores j)
  · intro l
    filter_upwards [he.symm ▸ c.frame.len_mul_natCast h R.length] with i hi
    rw [Fintype.sum_option]
    simp [power,mop,piles,Radix.tail,hi,Nat.mul_comm]

end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
