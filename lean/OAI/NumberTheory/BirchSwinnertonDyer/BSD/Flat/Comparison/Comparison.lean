module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Compact


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

namespace Comparison

variable {S : Type*} [CommSemiring S] {R : S → S → Prop}

/-- Preorder and integer bounds. -/
structure Positive (R : S → S → Prop) : Prop where
  refl (a) : R a a
  trans {a b c} : R a b → R b c → R a c
  plus {a b} : R a b → ∀ c, R (a+c) (b+c)
  times {a b} : R a b → ∀ c, R (a*c) (b*c)
  zero (a) : R 0 a
  lower {a} : a ≠ 0 → R 1 a
  upper (a) : ∃ n : ℕ, R a n

/-- Nontrivial additively cancellative order -/
structure Proper (R : S → S → Prop) : Prop extends Positive R where
  cancel {a b c} : R (a+c) (b+c) → R a b
  nontriv : ¬ R 1 0

namespace Positive

variable (h : Positive R)
include h

theorem add {a b c d} (p : R a b) (q : R c d) : R (a+c) (b+d) :=
  h.trans (h.plus p c) (by simpa [add_comm b] using h.plus q b)

theorem mul {a b c d} (p : R a b) (q : R c d) : R (a*c) (b*d) :=
  h.trans (h.times p c) (by simpa [mul_comm b] using h.times q b)

theorem more (a b) : R a (a+b) := by simpa using h.add (h.refl a) (h.zero b)

theorem cast {m n : ℕ} (p : m ≤ n) : R m n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
  simpa using h.more m k

/-- Repeat comparison, retaining catalyst. -/
theorem repeat_aux {a b w} (p : R (a+w) (b+w)) (n : ℕ) :
    R (a*n+w) (b*n+w) := by
  induction n with
  | zero => simpa using h.refl w
  | succ n ih =>
    push_cast
    simpa only [mul_add,mul_one,add_assoc] using h.trans
      (h.add (h.refl (a*n)) p)
      (by simpa only [add_comm b, ← add_assoc] using h.plus ih b)

end Positive

/-- Adjoin `x ≤ y` and allow cancellation of common summands. -/
def force (R : S → S → Prop) (x y a b : S) : Prop :=
  ∃ d w, R (a+y*d+w) (b+x*d+w)

theorem le_force (x y : S) : R ≤ force R x y :=
  fun a b h => ⟨0,0, by simpa⟩

theorem force_le (h : Positive R) (x y : S) : force R x y x y :=
  ⟨1,0,by simpa [add_comm y x] using h.refl (x+y)⟩

theorem proper_force (h : Positive R) (x y : S) (hn : ¬ force R x y 1 0) :
    Proper (force R x y) where
  refl _ := le_force x y _ _ (h.refl _)
  trans := by
    rintro a b c ⟨d,w,p⟩ ⟨e,v,q⟩
    refine ⟨d+e,w+b+v,?_⟩
    convert h.add p q using 1 <;> ring
  plus := by
    rintro a b ⟨d,w,p⟩ c
    refine ⟨d,w,?_⟩
    convert h.plus p c using 1 <;> ring
  times := by
    rintro a b ⟨d,w,p⟩ c
    refine ⟨d*c,w*c,?_⟩
    convert h.times p c using 1 <;> ring
  zero _ := le_force x y _ _ (h.zero _)
  lower p := le_force x y _ _ (h.lower p)
  upper a := (h.upper a).imp (fun _ => le_force x y _ _)
  cancel := by
    rintro a b c ⟨d,w,p⟩
    refine ⟨d,c+w,?_⟩
    convert p using 1 <;> ring
  nontriv := hn

theorem Proper.not_both (h : Proper R) (x y : S) :
    ¬ (force R x y 1 0 ∧ force R y x 1 0) := by
  rintro ⟨⟨d,w,p⟩,⟨e,v,q⟩⟩
  have p' : R (1+y*d) (x*d) := by simpa using h.cancel p
  have q' : R (1+x*e) (y*e) := by simpa using h.cancel q
  have hn : d ≠ 0 := fun hd => h.nontriv (by simpa [hd] using p')
  apply h.nontriv
  apply h.trans (h.lower hn)
  apply h.trans (h.more d e)
  apply h.cancel (c := (x+y)*d*e)
  convert h.add (h.times p' e) (h.times q' d) using 1 <;> ring

structure Linear (R : S → S → Prop) : Prop extends Proper R where
  total (a b) : R a b ∨ R b a

theorem proper_extension (h : Proper R) :
    ∃ R', R ≤ R' ∧ Linear R' := by
  have : ∃ R', R ≤ R' ∧ Maximal Proper R' := by
    refine zorn_le_nonempty₀ {T | Proper T} ?_ R h
    intro c hc hd T hT
    change ∀ ⦃U⦄, U ∈ c → Proper U at hc
    refine ⟨fun a b => ∃ U ∈ c, U a b, ?_, fun U hU _ _ p => ⟨U,hU,p⟩⟩
    exact {
      refl := fun a => ⟨_,hT,(hc hT).refl a⟩
      trans := by
        rintro _ _ _ ⟨U,hU,p⟩ ⟨V,hV,q⟩
        obtain ⟨W,hW,hu,hv⟩ := hd.directedOn U hU V hV
        exact ⟨W,hW,(hc hW).trans (hu _ _ p) (hv _ _ q)⟩
      plus := fun ⟨_,m,p⟩ a => ⟨_,m,(hc m).plus p a⟩
      times := fun ⟨_,m,p⟩ a => ⟨_,m,(hc m).times p a⟩
      zero := fun a => ⟨_,hT,(hc hT).zero a⟩
      lower := fun p => ⟨_,hT,(hc hT).lower p⟩
      upper := fun a => ((hc hT).upper a).imp fun _ p => ⟨_,hT,p⟩
      cancel := fun ⟨_,m,p⟩ => ⟨_,m,(hc m).cancel p⟩
      nontriv := fun ⟨_,m,p⟩ => (hc m).nontriv p
    }
  obtain ⟨T,le,g,hm⟩ := this
  have step (a b) (ha : ¬ force T a b 1 0) : T a b :=
    hm (proper_force g.toPositive a b ha) (le_force a b) _ _ (force_le g.toPositive ..)
  refine ⟨T,le,g,fun a b => ?_⟩
  by_cases hf : force T a b 1 0
  · exact Or.inr (step _ _ fun hf' => g.not_both a b ⟨hf,hf'⟩)
  · exact Or.inl (step _ _ hf)

/-! Read a character from a total extension. -/

namespace Linear

open Filter Topology
variable (h : Linear R)
include h

theorem cast_le {m n : ℕ} (p : R m n) : m ≤ n := by
  by_contra! hm
  apply h.nontriv
  apply h.cancel (c := n)
  simpa [add_comm (_ : S) 1] using h.trans (h.cast (Nat.succ_le_of_lt hm)) p

private theorem bracket (x : S) : ∃ m : ℕ, R m x ∧ R x (m+1) := by
  obtain ⟨n,p⟩ := h.upper x
  induction n with
  | zero =>
    rw [Nat.cast_zero] at p
    exact ⟨0, by simpa using h.zero x, h.trans p (h.zero _)⟩
  | succ n ih =>
    obtain q|q := h.total n x
    · exact ⟨n,q,by simpa using p⟩
    · exact ih q

omit h in
private def cut (R : S → S → Prop) (x : S) : Set ℝ :=
  {r | ∃ m n : ℕ, 0 < n ∧ R m (x*n) ∧ r = m/(n : ℝ)}

private theorem ne_cut (x : S) : (cut R x).Nonempty :=
  ⟨_,0,1,by decide, by simpa using h.zero x, rfl⟩

private theorem bound {x : S} {m n : ℕ} (hn : 0 < n) (p : R (x*n) m) :
    m/(n : ℝ) ∈ upperBounds (cut R x) := by
  rintro _ ⟨a,b,hb,q,rfl⟩
  have : R ((a*n : ℕ) : S) (m*b : ℕ) := by
    push_cast
    exact h.trans (h.times q n) (by rw [mul_right_comm x]; exact h.times p b)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h.cast_le this

private theorem bdd (x : S) : BddAbove (cut R x) := by
  obtain ⟨m,p⟩ := h.upper x
  exact ⟨_, h.bound Nat.zero_lt_one (m := m) (by simpa)⟩

private def value (h : Linear R) (x : S) : ℝ :=
  let _ := h
  sSup (cut R x)

private theorem value_upper {x : S} {m n : ℕ} (hn : 0 < n) (p : R (x*n) m) :
    h.value x ≤ m/(n : ℝ) :=
  csSup_le (h.ne_cut x) (h.bound hn p)

private theorem value_lower {x : S} {m n : ℕ} (hn : 0 < n) (p : R m (x*n)) :
    m/(n : ℝ) ≤ h.value x :=
  le_csSup (h.bdd x) ⟨m,n,hn,p,rfl⟩

private theorem value_cast (m : ℕ) : h.value m = m := by
  have h1 : 0 < 1 := Nat.zero_lt_one
  simpa using le_antisymm
    (h.value_upper h1 (m := m) (x := m) (by simpa using h.refl m))
    (h.value_lower h1 (by simpa using h.refl m))

private theorem value_le {x y : S} (p : R x y) : h.value x ≤ h.value y := by
  apply csSup_le (h.ne_cut x)
  rintro _ ⟨m,n,hn,q,rfl⟩
  exact h.value_lower hn (h.trans q (h.times p n))

omit h in
private theorem shrink {x y : ℝ} (B : ℝ)
    (h : ∀ n : ℕ, 0 < n → |x*n - y*n| ≤ B) : x = y := by
  by_contra q
  have hpos : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr q)
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (B / |x-y|))
  have hn' := lt_of_le_of_lt (le_max_left ..) hn
  have hi := h n (by exact_mod_cast hn')
  rw [← sub_mul,abs_mul,abs_of_pos hn',mul_comm] at hi
  exact hi.not_gt ((div_lt_iff₀ hpos).mp (lt_of_le_of_lt (le_max_right ..) hn))

private theorem bounds {x : S} {n a b : ℕ} (hn : 0 < n)
    (p : R a (x*n)) (q : R (x*n) b) :
    a ≤ h.value x * n ∧ h.value x * n ≤ b :=
  ⟨(div_le_iff₀ (by positivity)).mp (h.value_lower hn p),
    (le_div_iff₀ (by positivity)).mp (h.value_upper hn q)⟩

private theorem value_add (x y : S) : h.value (x+y) = h.value x + h.value y := by
  apply shrink 2
  intro n hn
  obtain ⟨a,p,q⟩ := h.bracket (x*n)
  obtain ⟨b,p',q'⟩ := h.bracket (y*n)
  have v := h.bounds (b := a+1) hn p (by simpa)
  have w := h.bounds (b := b+1) hn p' (by simpa)
  have u := h.bounds (x := x+y) (a := a+b) (b := a+1+(b+1)) hn
    (by simpa [add_mul] using h.add p p')
    (by simpa [add_mul] using h.add q q')
  push_cast at v w u
  rw [abs_le]
  constructor <;> linarith only [u,v,w]

private theorem value_scale (x : S) (n : ℕ) : h.value (x*n) = h.value x * n := by
  induction n with
  | zero => simpa using h.value_cast 0
  | succ n ih => simp [mul_add,h.value_add,ih]

private theorem value_mul (x y : S) : h.value (x*y) = h.value x * h.value y := by
  apply shrink (h.value x)
  intro n hn
  obtain ⟨b,p,q⟩ := h.bracket (y*n)
  have v := h.value_le (h.mul (h.refl x) p)
  have w := h.value_le (h.mul (h.refl x) q)
  rw [← mul_assoc,h.value_scale,h.value_scale] at v
  rw [← mul_assoc,mul_add,mul_one,h.value_add,h.value_scale,h.value_scale] at w
  have hx : 0 ≤ h.value x :=
    le_trans (by simpa using (h.value_cast 0).ge) (h.value_le (h.zero x))
  have l := mul_le_mul_of_nonneg_left (h.value_le p) hx
  have u := mul_le_mul_of_nonneg_left (h.value_le q) hx
  rw [h.value_cast,h.value_scale] at l
  rw [h.value_scale,h.value_add,h.value_cast,
    show h.value 1 = 1 by simpa using h.value_cast 1] at u
  rw [abs_le]
  constructor <;> linarith only [l,u,v,w]

theorem character : ∃ f : S →+* ℝ, ∀ a b, R a b → f a ≤ f b :=
  ⟨{ toFun := h.value
     map_zero' := by simpa using h.value_cast 0
     map_one' := by simpa using h.value_cast 1
     map_add' := h.value_add
     map_mul' := h.value_mul }, fun _ _ => h.value_le⟩

end Linear

/-- Strict comparison at all characters yields exact catalyst.
Present the catalyst as 1+c (so it is nonzero for our application). -/
theorem catalyst (h : Positive R) (x y : S) (hy : y ≠ 0)
    (strict : ∀ f : S →+* ℝ, (∀ a b, R a b → f a ≤ f b) → f x < f y) :
    ∃ c, R (x * (1+c)) (y * (1+c)) := by
  -- Forcing y ≤ x would collapse 1 ≤ 0. This supplies a
  -- strict margin in the comparison after common summands.
  have hf : force R y x 1 0 := by
    by_contra hn
    obtain ⟨T,hle,g⟩ := proper_extension (proper_force h y x hn)
    obtain ⟨f,hf⟩ := g.character
    exact (strict f (fun _ _ p => hf _ _ (hle _ _ (le_force _ _ _ _ p)))).not_ge
      (hf y x (hle _ _ (force_le h y x)))
  obtain ⟨d,w,p⟩ := hf
  rw [zero_add] at p
  -- Absorb the common summand using the margin on enough copies.
  obtain ⟨b,hb⟩ := h.upper w
  have hb' : R w (y*(1+b)) := by
    apply h.trans hb
    conv_lhs => rw [← one_mul (b : S)]
    exact h.mul (h.lower hy) (by simpa [add_comm] using h.more (b : S) 1)
  obtain ⟨n,hn⟩ := h.upper (x*(1+b))
  refine ⟨b + d*n, ?_⟩
  rw [← add_assoc,mul_add]
  apply h.trans (h.plus hn _)
  rw [show n + x*(d*n) = (1+x*d)*n by ring]
  apply h.trans (h.more _ w)
  apply h.trans (h.repeat_aux p n)
  rw [mul_assoc,mul_add y,add_comm (y*(1+b))]
  exact h.add (h.refl _) hb'

end Comparison
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
