module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Gantry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Rectangular

/-!
# Paths with marks

Cusp or interior endpoints. Variation of Eichler integral.
Right action by integral matrices of positive determinant.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Modular Modular.Auto
open Filter _root_.Matrix Matrix
open Nat (Primes)
open scoped Topology UpperHalfPlane Real ComplexConjugate OnePoint

open Polar Gantry CongruenceSubgroup

lemma cast_det (R : Type) [CommRing R] (A : Mat ℤ) :
    (A.castInt R).det = A.det := by simp [det_fin_two]

/-- Adjugate, defined loosely outside positive determinants. -/
def back (A : Mat ℤ) : GQ :=
  if h : 0 < A.det then .mk (A.adjugate.castInt ℚ) (by simpa [cast_det, det_adjugate]) else 1

lemma mat_back {A : Mat ℤ} (h : 0 < A.det) :
    (back A).mat = A.adjugate.castInt ℚ := by rw [back, _root_.dite_eq_left h]; rfl

lemma back_mul {A B : Mat ℤ} (hA : 0 < A.det) (hB : 0 < B.det) :
    back (A * B) = back B * back A := by
  apply GQ.mat_injective
  rw [mat_back (by rw [det_mul]; positivity), GQ.mat_mul, mat_back hA, mat_back hB]
  simp [adjugate_mul_distrib]

lemma back_mob (γ : Mob) : back γ.val = (GQ.int γ)⁻¹ := by
  rw [← map_inv]
  exact GQ.mat_injective (mat_back (by rw [γ.property]; decide))

lemma back_roof {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (j) :
    back (roof u v j) = EC.shuttle u v (-j) := by
  ext i k
  rw [mat_back (by rw [det_roof]; positivity), EC.shuttle_mat hu hv]
  fin_cases i <;> fin_cases k <;> simp [roof, adjugate_fin_two]

inductive Buoy
  | port (u : OnePoint ℚ)
  | sea (z : ℍ)

namespace Buoy

instance : SMul GQ Buoy where
  smul g
  | port u => port (g • u)
  | sea z => sea (g.real • z)

lemma smul_port (g : GQ) (u) : g • port u = port (g • u) := rfl
lemma smul_sea (g : GQ) (z) : g • sea z = sea (g.real • z) := rfl

instance : MulAction GQ Buoy where
  one_smul x := by cases x <;> simp [smul_port, smul_sea]
  mul_smul g h x := by cases x <;> simp [smul_port, smul_sea, mul_smul]

lemma scalar_smul (a : ℚˣ) (x : Buoy) : GQ.scalar a • x = x := by
  cases x <;> simp [smul_port, smul_sea]
  ext; simp [GQ.moeb]

variable (E : EC ℚ)

def depth : Buoy → ℂ
  | port u => E.bob u
  | sea z => E.spool z

lemma gamma {γ : Mob} (h : γ ∈ Gamma0 E.conductor) (x) :
    depth E (GQ.int γ • x) = depth E x + E.bob (GQ.int γ • ∞) := by
  cases x
  · exact E.bob_gamma h _
  · rw [smul_sea, GQ.real_int]
    exact E.spool_gamma h _

private lemma hecke_all (d : ℕ) (hd : 0 < d) (x) :
    (∑ r ∈ d.divisorsAntidiagonal, if r.2.Coprime E.conductor then
      ∑ j ∈ Finset.range r.1, depth E (EC.shuttle r.1 r.2 j • x) else 0)
      = E.an d * depth E x := by
  cases x with
  | sea => exact E.spool_hecke d hd _
  | port u =>
    simp only [smul_port, depth]
    cases u with
    | infty =>
      rw [E.bob_infty, mul_zero]
      refine Finset.sum_eq_zero fun r hr => ?_
      obtain ⟨ha, hb⟩ := EC.halves_pos hr
      simp [GQ.smul_infty, EC.shuttle_mat ha hb, E.bob_infty]
    | coe =>
      rw [← E.bob_hecke d hd]
      refine Finset.sum_congr rfl fun r hr => ?_
      obtain ⟨ha, hb⟩ := EC.halves_pos hr
      simp_rw [EC.shuttle_cusp ha hb]

lemma hecke (p : Primes) (x) :
    (∑ j ∈ Finset.range p.val, depth E (EC.shuttle p.val 1 j • x)) +
      (if p.val ∣ E.conductor then 0 else depth E (EC.shuttle 1 p.val 0 • x)) =
      E.ap p * depth E x := by
  have h := hecke_all E p.val p.prop.pos x
  rw [Nat.sum_divisorsAntidiagonal (fun u v => if v.Coprime E.conductor then
    ∑ j ∈ Finset.range u, depth E (EC.shuttle u v j • x) else 0),
    p.prop.divisors, Finset.sum_insert (by simp [p.prop.ne_one.symm]), add_comm] at h
  simpa [E.an_prime, Nat.div_self p.prop.pos, p.prop.coprime_iff_not_dvd] using h

end Buoy

abbrev Leg := Buoy × Buoy

def span (E : EC ℚ) (z : Leg) := z.2.depth E - z.1.depth E

lemma span_hecke (E : EC ℚ) (p : Primes) (z : Leg) :
    (∑ j ∈ Finset.range p.val, span E (EC.shuttle p.val 1 j • z)) +
      (if p.val ∣ E.conductor then 0 else span E (EC.shuttle 1 p.val 0 • z)) =
      E.ap p * span E z := by
  simp only [span, Prod.smul_fst, Prod.smul_snd, Finset.sum_sub_distrib]
  rw [mul_sub, ← Buoy.hecke, ← Buoy.hecke]
  split <;> abel

variable {E : EC ℚ} {R D B M : ℕ} {t : Style}

abbrev Cargo (D : ℕ) := Mat (ZMod D) × Leg

def course : Orbit (Cargo D) where
  act s A := (s.1 * A.castInt (ZMod D), back A • s.2)
  one := by
    have h : back 1 = 1 := by simpa using back_mob 1
    simp [h]
  mul _ _ _ hA hB := by simp [back_mul hA hB, mul_smul, mul_assoc]

lemma course_step (X : Mat (ZMod D)) (z) (A) :
    course.act (X, z) A = (X * A.castInt (ZMod D), back A • z) := rfl

namespace Band
variable [NeZero R] (b : Band E.conductor R D)

/-- Path variation at a marking. Specializes to hop for cusps. -/
def stride (Y : Label D) (z : Leg) : ℂ :=
  span E (shaft R (b.pick Y) • z)

lemma stride_align {Y γ} (h : b.Align Y γ) (z : Leg) :
    b.stride Y z = span E (shaft R γ • z) := by
  obtain ⟨g, hg, eq⟩ := b.compare (b.pick_align Y) h
  rw [stride, eq, mul_smul]
  simp only [span, Prod.smul_fst, Prod.smul_snd, Buoy.gamma E hg]
  abel

end Band

namespace Yard

variable (s : Yard E.conductor t B M D)

open scoped Classical in
/-- Extend to rectangular markings, zero on degenerates. -/
def chain (q : Cargo D) : ℂ :=
  if h : s.Valid q.1 then s.band.stride h.lift.choose q.2 else 0

lemma chain_bad {X} (h : ¬ s.Valid X) (z) : s.chain (X, z) = 0 := _root_.dite_eq_right h

lemma chain_agree {X} (h : s.Valid X) {γ} (a : s.Agree X γ) (z) :
    s.chain (X, z) = span E (shaft t.level γ • z) := by
  rw [chain, _root_.dite_eq_left h]
  exact s.band.stride_align (s.lifted a h.lift.choose_spec) _

lemma chain_lift {X} {Y : Label D} (h : s.Ink X Y) (z) :
    s.chain (X, z) = s.band.stride Y z := by
  obtain ⟨γ, a⟩ := s.band.exists_aligned Y
  have hx := h.symm.valid (s.label Y)
  rw [chain, _root_.dite_eq_left hx, s.band.stride_align a]
  exact s.band.stride_align (s.lifted ⟨a.top, a.bottom⟩
    (h.symm.trans hx.lift.choose_spec)) _

lemma stable : course.Stable s.chain := by
  rintro ⟨X, z⟩ g
  rw [course_step, back_mob]
  change s.chain (X * (tagger D g).val, _) = _
  by_cases h : s.Valid X
  · obtain ⟨Y, hY⟩ := h.lift
    obtain ⟨γ, a⟩ := s.band.exists_aligned Y
    rw [s.chain_lift (Y := Y * tagger D g) (hY.right _), s.chain_lift hY,
      s.band.stride_align (s.band.right a g), s.band.stride_align a,
      shaft_mul, mul_smul, smul_inv_smul]
  rw [s.chain_bad h, s.chain_bad ((s.valid_mul ..).not.mpr h)]

end Yard

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param
