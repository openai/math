module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Thick
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finding free lattices over A_inf

Given a matrix over a test ring, invertible up to a scalar s, we descend its
column span to a free lattice over A_inf, provided s has nonzero reduction
and s-truncation is preserved.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk

open Common Hodge

/-! ## The span relation -/

variable {ι κ α β : Type}

section
variable {R S : Type*} [CommRing R] [CommRing S]
  [Fintype κ]

/-- The columns of X are linear combinations of those of G. -/
def Spans (G : Matrix ι κ R) (X : Matrix ι α R) : Prop := ∃ C, X = G * C

namespace Spans

variable {G : Matrix ι κ R} {X Y : Matrix ι α R}

lemma refl (G : Matrix ι κ R) : Spans G G := by
  classical
  exact ⟨1,(Matrix.mul_one _).symm⟩

lemma product (G : Matrix ι κ R) (C : Matrix κ α R) : Spans G (G * C) := ⟨_,rfl⟩

lemma trans [Fintype α] {Y : Matrix ι β R} (h : Spans G X) (k : Spans X Y) : Spans G Y := by
  obtain ⟨C,rfl⟩ := h
  obtain ⟨D,rfl⟩ := k
  exact ⟨_,Matrix.mul_assoc ..⟩

lemma add (h : Spans G X) (k : Spans G Y) : Spans G (X + Y) := by
  obtain ⟨C,rfl⟩ := h
  obtain ⟨D,rfl⟩ := k
  exact ⟨C+D,(Matrix.mul_add ..).symm⟩

lemma sub (h : Spans G X) (k : Spans G Y) : Spans G (X - Y) := by
  obtain ⟨C,rfl⟩ := h
  obtain ⟨D,rfl⟩ := k
  exact ⟨C-D,(Matrix.mul_sub ..).symm⟩

lemma smul (h : Spans G X) (a : R) : Spans G (a • X) := by
  obtain ⟨C,rfl⟩ := h
  exact ⟨a • C,(Matrix.mul_smul ..).symm⟩

lemma of_smul {a : R} (u : IsUnit a) (h : Spans G (a • X)) : Spans G X := by
  obtain ⟨a,rfl⟩ := u
  simpa only [smul_smul, Units.inv_mul, one_smul] using h.smul (↑(a⁻¹) : R)

lemma mul [Fintype α] (h : Spans G X) (D : Matrix α β R) : Spans G (X * D) :=
  h.trans (product ..)

lemma submatrix (G : Matrix ι κ R) (c : α → κ) : Spans G (G.submatrix id c) := by
  classical
  refine ⟨(1 : Matrix κ κ R).submatrix id c, ?_⟩
  exact (congrArg (fun A => A.submatrix id c) (Matrix.mul_one G)).symm

lemma map (h : Spans G X) (f : R →+* S) : Spans (G.map f) (X.map f) := by
  obtain ⟨C,rfl⟩ := h
  exact ⟨_, Matrix.map_mul ..⟩

lemma fromCols {Y : Matrix ι β R} (h : Spans G X) (k : Spans G Y) :
    Spans G (X.fromCols Y) := by
  obtain ⟨C,rfl⟩ := h
  obtain ⟨D,rfl⟩ := k
  exact ⟨C.fromCols D,(Matrix.mul_fromCols ..).symm⟩

end Spans

lemma map_scale (f : R →+* S) (a : R) (X : Matrix ι α R) :
    (a • X).map f = f a • X.map f :=
  Matrix.ext fun _ _ => map_mul f a _

end

section
variable {R : Type*} [CommRing R]

lemma exists_of_dvd (a : R) (X : Matrix ι κ R) (h : ∀ i j, a ∣ X i j) :
    ∃ Y, X = a • Y := by
  choose y hy using h
  exact ⟨Matrix.of y, Matrix.ext hy⟩

lemma cancel_scale {a : R} (ha : IsRegular a) {X Y : Matrix ι κ R}
    (e : a • X = a • Y) : X = Y :=
  Matrix.ext fun i j => ha.left (congrArg (fun M => M i j) e)

end

namespace Saturation

variable {p : Nat.Primes}
variable [Fintype ι] [DecidableEq ι]

/-! ## Pivoting modulo p -/

/-- Has a full-rank minor modulo p. -/
private def Full (G : Matrix ι κ (AInf p)) : Prop :=
  ∃ c : ι → κ, ((G.submatrix id c).map AInf.red).det ≠ 0

omit [Fintype ι] [DecidableEq ι] in
private lemma kernel (X : Matrix ι κ (AInf p)) (h : X.map AInf.red = 0) :
    ∃ Y, X = (p : AInf p) • Y :=
  exists_of_dvd _ _ fun i j => (AInf.red_eq_zero _).mp (congrArg (fun M => M i j) h)

private lemma pivot [Fintype κ] (G : Matrix ι κ (AInf p)) (h : Full G) :
    ∃ (P : Matrix ι ι (AInf p)) (C E : Matrix ι κ (AInf p)),
      (P.map AInf.red).det ≠ 0 ∧ Spans G P ∧ G = P * C + (p : AInf p) • E := by
  let g := G.map AInf.red
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,-,hc⟩ := Finset.univ.exists_min_image
    (fun c : ι → κ => Tilt.v (g.submatrix id c).det.val) ⟨b, Finset.mem_univ _⟩
  let P := g.submatrix id c
  have min (d) : P.det ∣ (g.submatrix id d).det :=
    (valp_le_iff_dvd p _ _).mp (hc d (Finset.mem_univ _))
  have ne : P.det ≠ 0 := ne_zero_of_dvd_ne_zero hb (min b)
  let Q := Matrix.of (fun i j => P.cramer (g.col j) i)
  have e : P * Q = P.det • g :=
    Matrix.ext_col fun j => P.mulVec_cramer (g.col j)
  obtain ⟨C,hC⟩ := exists_of_dvd P.det Q (by
    intro i j
    unfold Q
    rw [Matrix.of_apply, Matrix.cramer_apply,
      show P.updateCol i (g.col j) = g.submatrix id (Function.update c i j) from ?_]
    · exact min _
    ext k l
    rcases eq_or_ne l i with rfl|h
    · rw [Matrix.updateCol_self, Matrix.submatrix_apply, Function.update_self]; rfl
    · rw [Matrix.updateCol_ne h, Matrix.submatrix_apply, Function.update_of_ne h]; rfl)
  rw [hC, Matrix.mul_smul] at e
  have hg := cancel_scale (IsRegular.of_ne_zero ne) e
  choose a ha using fun i j => AInf.red_surjective p (C i j)
  let A := Matrix.of a
  obtain ⟨E,hE⟩ := kernel (G - G.submatrix id c * A) (by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, sub_eq_zero,
      show A.map AInf.red = C from Matrix.ext ha]
    exact hg.symm)
  exact ⟨_,A,E,ne, Spans.submatrix G c, sub_eq_iff_eq_add'.mp hE⟩

private lemma enlarge [Fintype κ]
    (P : Matrix ι ι (AInf p)) (C E : Matrix ι κ (AInf p))
    (ne : (P.map AInf.red).det ≠ 0) (X : Matrix ι α (AInf p))
    (h : Spans (P * C + (p : AInf p) • E) ((p : AInf p) • X)) :
    Spans (P.fromCols E) X := by
  obtain ⟨Y,e⟩ := h
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.smul_mul] at e
  have k : (P.map AInf.red) * ((C * Y).map AInf.red) = 0 := by
    rw [← Matrix.map_mul, eq_sub_of_add_eq e.symm, ← smul_sub, map_scale,
      map_natCast, CharP.cast_eq_zero, zero_smul]
  obtain ⟨Z,hZ⟩ := kernel (C * Y) (by
    apply cancel_scale (IsRegular.of_ne_zero ne)
    rw [smul_zero, ← Matrix.one_mul ((C * Y).map _), ← Matrix.smul_mul,
      ← Matrix.adjugate_mul, Matrix.mul_assoc, k, Matrix.mul_zero])
  refine ⟨Z.fromRows Y, ?_⟩
  rw [Matrix.fromCols_mul_fromRows]
  rw [hZ, Matrix.mul_smul, ← smul_add] at e
  exact cancel_scale (IsRegular.of_ne_zero (by exact_mod_cast p.2.ne_zero)) e

omit [DecidableEq ι] in
private lemma nak [Fintype κ] {G E : Matrix ι κ (AInf p)}
    {P : Matrix ι ι (AInf p)} {C : Matrix ι κ (AInf p)}
    (e : G = P * C + (p : AInf p) • E) (h : Spans G E) :
    Spans P G := by
  classical
  obtain ⟨Y,rfl⟩ := h
  let U := 1 - (p : AInf p) • Y
  have u : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff AInf.red, RingHom.map_det]
    change IsUnit ((1 - (p : AInf p) • Y).map AInf.red).det
    rw [Matrix.map_sub _ (map_sub _), map_scale, map_natCast, CharP.cast_eq_zero,
      zero_smul, sub_zero, Matrix.map_one _ (map_zero _) (map_one _), Matrix.det_one]
    exact isUnit_one
  have k : P * C = G * U := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
    exact eq_sub_of_add_eq e.symm
  refine ⟨C * (↑(u.unit⁻¹) : Matrix κ κ (AInf p)),?_⟩
  rw [← Matrix.mul_assoc, k, Matrix.mul_assoc, u.mul_val_inv, Matrix.mul_one]

/-! ## Saturating a finite bound -/

variable {D : Type} [CommRing D]

/-- Good means landing in the forward span after mapping to D. A generating
bound for all good columns. -/
private def Bound (f : AInf p →+* D) (U : Matrix ι ι D)
    (k : ℕ) [Fintype κ] (G : Matrix ι κ (AInf p)) : Prop :=
  ∀ {α : Type} (X : Matrix ι α (AInf p)), Spans U (X.map f) →
    Spans G ((p : AInf p)^k • X)

variable (f : AInf p →+* D) (U : Matrix ι ι D) (hp : IsUnit (p : D))

include hp in
private lemma saturate (k : ℕ) [Fintype κ]
    (G : Matrix ι κ (AInf p)) (h : Full G) (g : Spans U (G.map f)) (b : Bound f U k G) :
    ∃ P : Matrix ι ι (AInf p), Spans U (P.map f) ∧ Bound f U 0 P := by
  induction k using Nat.strong_induction_on generalizing κ with
  | h k ih =>
    obtain ⟨P,C,E,ne,s,e⟩ := pivot G h
    have gP := g.trans (s.map f)
    have gE : Spans U (E.map f) := by
      refine Spans.of_smul hp ?_
      have m : (p : AInf p) • E = G - P * C := by rw [e, add_sub_cancel_left]
      rw [← map_natCast f, ← map_scale, m, Matrix.map_sub _ (map_sub _), Matrix.map_mul]
      exact g.sub (gP.mul _)
    cases k with
    | zero =>
      have gen := nak e (by simpa only [pow_zero, one_smul] using b _ gE)
      exact ⟨P,gP, fun X hx => gen.trans (b X hx)⟩
    | succ k =>
      refine ih k (by omega) (P.fromCols E) ⟨Sum.inl,ne⟩ ?_ ?_
      · rw [Matrix.fromCols_map]
        exact gP.fromCols gE
      intro α X hx
      refine enlarge P C E ne _ ?_
      rw [← e, smul_smul, ← pow_succ']
      exact b X hx

/-! ## Producing a finite bound -/

variable {f U} {s : AInf p}

omit [DecidableEq ι] in
private lemma approx (h : Thick p s f) (M : Matrix ι ι D) :
    ∃ (a : ℕ) (F : Matrix ι ι (AInf p)) (A : Matrix ι ι D), (p : D)^a • M - F.map f = f s • A := by
  obtain ⟨a,F,hF⟩ := h.clears_many (fun ij : ι × ι => M ij.1 ij.2)
  refine ⟨a, Matrix.of (fun i j => F (i,j)), exists_of_dvd _ _ ?_⟩
  exact fun i j => hF (i,j)

omit [Fintype ι] [DecidableEq ι] in
private lemma pull (h : Thick p s f) (r : IsRegular (f s))
    (X : Matrix ι α (AInf p)) (Y : Matrix ι α D) (e : X.map f = f s • Y) :
    ∃ Z, X = s • Z ∧ Z.map f = Y := by
  obtain ⟨Z,hZ⟩ := exists_of_dvd s X (fun i j =>
    h.reflects _ ⟨Y i j, congrArg (fun M => M i j) e⟩)
  exact ⟨Z, hZ, cancel_scale r (by rw [← map_scale, ← hZ, e])⟩

private lemma exists_bound (h : Thick p s f) (r : IsRegular (f s))
    {V : Matrix ι ι D} (vu : V * U = f s • 1)
    {a : ℕ} {F : Matrix ι ι (AInf p)} {A : Matrix ι ι D}
    (e : (p : D)^a • U - F.map f = f s • A) :
    ∃ k : ℕ, Bound f U k (F.fromCols (s • (1 : Matrix ι ι (AInf p)))) := by
  obtain ⟨b,G,B,g⟩ := approx (h.pow 2 r) V
  rw [map_pow] at g
  refine ⟨a+b, ?_⟩
  rintro α X ⟨Y,y⟩
  obtain ⟨Z,-,z⟩ := pull h r (G * X) ((p : D)^b • Y - f s • (B * X.map f)) (by
    rw [Matrix.map_mul, eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp g).symm, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.smul_mul, y, ← Matrix.mul_assoc V, vu, Matrix.smul_mul, Matrix.one_mul,
      smul_sub, smul_comm _ (f s), smul_smul (f s) (f s), sq])
  have y' : (p : D)^(a+b) • X.map f = ((p : D)^a • U) * ((p : D)^b • Y) := by
    rw [y, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]
  obtain ⟨T,t,-⟩ := pull h r ((p : AInf p)^(a+b) • X - F * Z)
    (((p : D)^a • U) * (B * X.map f) + A * Z.map f) (by
      rw [Matrix.map_sub _ (map_sub _), map_scale, map_pow, map_natCast, y',
        Matrix.map_mul, eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp e).symm, Matrix.sub_mul,
        ← sub_add, ← Matrix.mul_sub,
        Matrix.smul_mul (f s), smul_add]
      rw [z, sub_sub_cancel, Matrix.mul_smul])
  refine ⟨Z.fromRows T, ?_⟩
  rw [Matrix.fromCols_mul_fromRows, Matrix.smul_mul, Matrix.one_mul]
  exact sub_eq_iff_eq_add'.mp t

private lemma via_scalar (s : D) (M : Matrix ι ι D) :
    Spans (s • (1 : Matrix ι ι D)) (s • M) :=
  ⟨M, by rw [Matrix.smul_mul, Matrix.one_mul]⟩

/-- Free-lattice descent. -/
theorem descend (h : Thick p s f) (r : IsRegular (f s)) (hs : AInf.red s ≠ 0)
    (U V : Matrix ι ι D) (uv : U * V = f s • 1) (vu : V * U = f s • 1) :
    ∃ P : Matrix ι ι (AInf p), Spans P (s • (1 : Matrix ι ι (AInf p))) ∧
      Spans U (P.map f) ∧ Spans (P.map f) U := by
  let S := s • (1 : Matrix ι ι (AInf p))
  have Se : S.map f = f s • 1 := by
    rw [map_scale, Matrix.map_one _ (map_zero _) (map_one _)]
  have Su : Spans U (f s • (1 : Matrix ι ι D)) := ⟨_,uv.symm⟩
  have gS : Spans U (S.map f) := Se.symm ▸ Su
  obtain ⟨a,F,A,e⟩ := approx h U
  have gF : Spans U (F.map f) := by
    rw [eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp e).symm]
    exact ((Spans.refl U).smul _).sub (Su.trans (via_scalar ..))
  obtain ⟨k,b⟩ := exists_bound h r vu e
  have full : Full (F.fromCols S) := by
    refine ⟨Sum.inr, ?_⟩
    change (S.map AInf.red).det ≠ 0
    rw [map_scale, Matrix.map_one _ (map_zero _) (map_one _), Matrix.det_smul,
      Matrix.det_one, mul_one]
    exact pow_ne_zero _ hs
  obtain ⟨P,gP,bP⟩ := saturate f U h.unit k _ full
    (by rw [Matrix.fromCols_map]; exact gF.fromCols gS) b
  have SP : Spans P S := by simpa only [pow_zero, one_smul] using bP _ gS
  have FP : Spans P F := by simpa only [pow_zero, one_smul] using bP _ gF
  refine ⟨P,SP,gP,.of_smul (h.unit.pow a) ?_⟩
  rw [sub_eq_iff_eq_add'.mp e]
  have t := SP.map f
  rw [Se] at t
  exact (FP.map f).add (t.trans (via_scalar ..))

end Saturation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
