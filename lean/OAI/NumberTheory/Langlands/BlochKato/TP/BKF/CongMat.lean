module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit

/-!
## Matrix coefficient calculations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF


universe u
variable {R : Type u} [CommRing R] {S : Type*} [CommRing S] {ι κ μ : Type*}

section
variable {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)

lemma mmap_zero : (0 : Matrix ι κ R).map f = 0 :=
  Matrix.map_zero _ (map_zero f)

lemma mmap_one [DecidableEq ι] : (1 : Matrix ι ι R).map f = 1 :=
  Matrix.map_one _ (map_zero f) (map_one f)

lemma mmap_smul (r : R) (A : Matrix ι κ R) : (r • A).map f = f r • A.map f :=
  Matrix.map_smulₛₗ _ _ _ (map_mul f r) _

lemma mmap_sub (A B : Matrix ι κ R) : (A - B).map f = A.map f - B.map f :=
  Matrix.map_sub _ (map_sub f) _ _

omit [CommRing R] [CommRing S] [RingHomClass F R S] in
lemma mmap_surj (hs : Function.Surjective f) (A : Matrix ι κ S) :
    ∃ B : Matrix ι κ R, B.map f = A := by
  choose b hb using fun i j => hs (A i j)
  exact ⟨Matrix.of b, Matrix.ext hb⟩

end

lemma mmap_comp {T : Type*} [CommRing T] (f : R →+* S) (g : S →+* T)
    (A : Matrix ι κ R) : (A.map f).map g = A.map (g.comp f) := rfl

abbrev red (d : R) := Ideal.Quotient.mk (Ideal.span {d})

lemma red_zero (d : R) : red d d = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)

namespace CongMat

variable {d : R} {A B C : Matrix ι κ R}


lemma entry (h : CongMat d A B) (i j) : d ∣ A i j - B i j :=
  h.elim fun C e => ⟨C i j, Matrix.ext_iff.mpr e i j⟩

lemma of_entry (h : ∀ i j, d ∣ A i j - B i j) : CongMat d A B := by
  choose c hc using h
  exact ⟨Matrix.of c, Matrix.ext hc⟩

section
variable {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)

lemma map (h : CongMat d A B) : CongMat (f d) (A.map f) (B.map f) := by
  obtain ⟨C, e⟩ := h
  exact ⟨C.map f, by rw [← mmap_sub, e, mmap_smul]⟩

lemma spec (h : CongMat d A B) (hf : f d = 0) : A.map f = B.map f := by
  obtain ⟨C, e⟩ := h.map f
  simpa [hf, sub_eq_zero] using e

end

lemma iff_red : CongMat d A B ↔ A.map (red d) = B.map (red d) :=
  ⟨fun h => h.spec _ (red_zero _), fun h => of_entry fun i j =>
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Matrix.ext_iff.mpr h i j))⟩

lemma check (h : ∀ {S : Type u} [CommRing S] (f : R →+* S), f d = 0 → A.map f = B.map f) :
    CongMat d A B := iff_red.mpr (h _ (red_zero d))

lemma mono {d'} (h : CongMat d A B) (hd : d' ∣ d) : CongMat d' A B :=
  of_entry fun _ _ => hd.trans (h.entry _ _)

lemma refl : CongMat d A A := iff_red.mpr rfl


lemma symm (h : CongMat d A B) : CongMat d B A := iff_red.mpr (iff_red.mp h).symm

lemma trans (h : CongMat d A B) (g : CongMat d B C) : CongMat d A C :=
  iff_red.mpr ((iff_red.mp h).trans (iff_red.mp g))

lemma mul [Fintype κ] {X Y : Matrix κ μ R} (h : CongMat d A B) (g : CongMat d X Y) :
    CongMat d (A * X) (B * Y) := by
  rw [iff_red, Matrix.map_mul, Matrix.map_mul, iff_red.mp h, iff_red.mp g]

lemma smul (h : CongMat d A B) (r : R) : CongMat d (r • A) (r • B) := by
  rw [iff_red, mmap_smul, mmap_smul, iff_red.mp h]

end CongMat

lemma smul_cancel {d : R} (hd : IsRegular d) {A B : Matrix ι κ R}
    (h : d • A = d • B) : A = B :=
  Matrix.ext fun i j => hd.left (Matrix.ext_iff.mpr h i j)

variable [Fintype κ] [DecidableEq κ]

lemma mul_mat_cancel {d : R} (hd : IsRegular d) {X Y : Matrix κ κ R}
    (h : X * Y = d • 1) {A B : Matrix ι κ R} (e : A * X = B * X) : A = B := by
  have := congrArg (· * Y) e
  simp only [Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.mul_one] at this
  exact smul_cancel hd this


lemma mat_mul_cancel {d : R} (hd : IsRegular d) {X Y : Matrix κ κ R}
    (h : X * Y = d • 1) {A B : Matrix κ ι R} (e : Y * A = Y * B) : A = B := by
  have := congrArg (X * ·) e
  simp only [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul] at this
  exact smul_cancel hd this

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
