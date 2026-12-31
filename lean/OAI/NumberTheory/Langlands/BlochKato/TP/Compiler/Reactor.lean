module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.StencilTools

/-!
# Mesh actors in the compilation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler

/-- The input environment. -/
structure Reactor (ι R : Type) [CommRing R] (N : ℕ) where
  shift : R → Box ι → Prop
  laws : Laws shift
  move : (ι → ℤ) → R
  move_zero : move 0 = 1
  move_add (z z') : move (z + z') = move z * move z'
  move_shift (z) : shift (move z) (post N z)

namespace Reactor

variable {ι R : Type} [CommRing R] {N : ℕ} (r : Reactor ι R N)

lemma move_neg (z) : r.move z * r.move (-z) = 1 := by
  rw [← move_add, add_neg_cancel, move_zero]

/-- Equal up to a unit charged zero in both directions. -/
def Twin (x y : R) : Prop :=
  ∃ a b, r.shift a 0 ∧ r.shift b 0 ∧ a * b = 1 ∧ x = y * a

lemma Twin.refl (x : R) : r.Twin x x :=
  ⟨_,_,r.laws.one,r.laws.one,mul_one _,(mul_one _).symm⟩

variable {r} {x y z u v : R}

lemma Twin.symm (h : r.Twin x y) : r.Twin y x := by
  obtain ⟨a,b,ha,hb,he,rfl⟩ := h
  exact ⟨_,_,hb,ha,(mul_comm ..).trans he,by rw [mul_assoc, he, mul_one]⟩

lemma small_mul (hx : r.shift x 0) (hy : r.shift y 0) :
    r.shift (x*y) 0 := by simpa only [add_zero] using r.laws.mul hx hy

lemma Twin.trans (h : r.Twin x y) (k : r.Twin y z) : r.Twin x z := by
  obtain ⟨a,b,ha,hb,he,rfl⟩ := h
  obtain ⟨c,d,hc,hd,hf,rfl⟩ := k
  exact ⟨_,_,small_mul hc ha,small_mul hd hb,
    by rw [mul_mul_mul_comm,he,hf,mul_one],mul_assoc ..⟩

lemma Twin.mul (h : r.Twin x y) (k : r.Twin u v) :
    r.Twin (x*u) (y*v) := by
  obtain ⟨a,b,ha,hb,he,rfl⟩ := h
  obtain ⟨c,d,hc,hd,hf,rfl⟩ := k
  exact ⟨_,_,small_mul ha hc,small_mul hb hd,
    by rw [mul_mul_mul_comm,he,hf,mul_one],mul_mul_mul_comm ..⟩

lemma Twin.pow (h : r.Twin x y) (n : ℕ) : r.Twin (x^n) (y^n) := by
  induction n with
  | zero => simpa using Twin.refl r 1
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h

lemma Twin.left (h : r.Twin x y) {b : Box ι} (hy : r.shift y b) :
    r.shift x b := by
  obtain ⟨a,_,ha,_,_,rfl⟩ := h
  simpa only [add_zero] using r.laws.mul hy ha

/-- An actor with a thin stencil decomposition. -/
def Particle (r : Reactor ι R N) (D : ℝ) (x : R) (b : Box ι) : Prop :=
  ∃ s : Stencil ι R, s.total = x ∧ s.Thin ∧ s.Fits r.shift N D b

variable {D : ℝ} {b c : Box ι}

lemma Particle.mono (hx : r.Particle D x b) (hb : b ≤ c) :
    r.Particle D x c := by
  obtain ⟨s,h,ht,hf⟩ := hx
  exact ⟨s,h,ht,hf.mono r.laws le_rfl hb⟩

lemma Particle.zero [Nonempty ι] (r : Reactor ι R N) (D : ℝ) (b : Box ι) :
    r.Particle D 0 b :=
  ⟨0, Stencil.total_zero, Stencil.thin_zero, Stencil.fits_zero r.laws⟩

lemma Particle.mul_small (hx : r.Particle D x b) (hy : r.shift y 0) :
    r.Particle D (x*y) b := by
  obtain ⟨s,rfl,⟨i,a,ht⟩,hf⟩ := hx
  let t : Stencil ι R := s.mapRange (· * y) (zero_mul _)
  have support v (hv : t v ≠ 0) : s v ≠ 0 :=
    fun hz => hv (show s v * y = 0 by rw [hz, zero_mul])
  refine ⟨t,?_,⟨i,a, fun v hv => ht v (support v hv)⟩,?_,?_⟩
  · rw [Stencil.total, Finsupp.sum_mapRange_index (by simp)]
    simp only [Stencil.total, Finsupp.sum, Finset.sum_mul]
  · exact fun v hv => hf.price v (support v hv)
  · intro v
    simpa only [add_zero] using! r.laws.mul (hf.piece v) hy

lemma Twin.particle (h : r.Twin x y) (hy : r.Particle D y b) :
    r.Particle D x b := by
  obtain ⟨_,_,ha,_,_,rfl⟩ := h
  exact hy.mul_small ha

end Reactor
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
