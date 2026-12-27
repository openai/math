module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Font

/-!
# Functoriality in families for Fontaine rings

A map on families of elements of A induces maps on families of
elements of its tilt and Fontaine rings, commuting with sharp/digits/ghosts.
We directly construct on compatible systems to avoid extra Banach
instances on products. The argument works for infinite families too.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WNice A] [WPrime p A]
  {B : Type*} [NormedCommRing B] [WNice B] [WPrime p B]
  {I : Type*}

namespace Tilt

lemma ext_all {x y : Tilt p A}
    (h : ∀ i : ℤ, sharp (phi i x) = sharp (phi i y)) : x = y :=
  sharp_ext fun n => h (-n)

lemma all_surj (f : ℤ → A) (hf : ∀ i, f i ^ (p : ℕ) = f (i+1))
    (h : ∀ i, ‖f i‖ ≤ 1) :
    ∃ x : Tilt p A, ∀ i : ℤ, sharp (phi i x) = f i := by
  obtain ⟨x, hx⟩ := sharp_surj (fun n => f (-n))
    (by intro n; rw [hf]; congr 1; omega) (fun n => h _)
  refine ⟨x, ?_⟩
  intro i
  by_cases hi : i < 0
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -n := ⟨(-i).toNat, by omega⟩
    exact hx _
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, by omega⟩
  clear hi
  induction n with
  | zero => simpa using hx 0
  | succ n ih =>
    rw [Nat.cast_succ, ← hf, add_comm, phi_add, phi_one, map_pow, ih]

end Tilt

namespace Font

/-- Carries pointwise integral families to integral elements. -/
def Conserves (f : (I → A) →+* B) : Prop :=
  ∀ x : I → A, (∀ i, ‖x i‖ ≤ 1) → ‖f x‖ ≤ 1

variable (f : (I → A) →+* B) (hf : Conserves f)
include hf

namespace MapAux

lemma exists_tilt (x : I → Tilt p A) :
    ∃ y : Tilt p B, ∀ j : ℤ,
      Tilt.sharp (Tilt.phi j y) = f (fun i => Tilt.sharp (Tilt.phi j (x i))) := by
  apply Tilt.all_surj
  · intro j
    rw [← map_pow]
    congr 1
    ext i
    rw [add_comm, Tilt.phi_add, Tilt.phi_one, map_pow]
    rfl
  · intro j
    exact hf _ (fun _ => Tilt.sharp_norm_le_one _)

def tm (x : I → Tilt p A) : Tilt p B := (exists_tilt f hf x).choose

def fm (x : I → Font p A) : Font p B :=
  ofDigits fun n => tm f hf (fun i => (x i).digit n)

lemma fm_drop (x : I → Font p A) :
    (fm f hf x).drop = fm f hf (fun i => (x i).drop) := by
  apply Font.ext; simp [fm]

lemma fm_lead (x : I → Font p A) (j : ℤ) :
    ghost j (teich (lead (fm f hf x))) = f (fun i => ghost j (teich (lead (x i)))) := by
  simp only [ghost_teich, fm, lead_eq_digit, digit_ofDigits]
  exact (exists_tilt f hf _).choose_spec _

lemma ghost_fm_aux (x : I → Font p A) (j : ℤ) (n : ℕ) :
    ‖ghost j (fm f hf x) - f (fun i => ghost j (x i))‖ ≤ (p : ℝ)⁻¹ ^ n := by
  induction n generalizing x with
  | zero =>
    rw [sub_eq_add_neg, pow_zero]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (norm_ghost_le ..) (by rw [norm_neg]; exact hf _ (fun _ => norm_ghost_le ..)))
  | succ n ih =>
    have h : (fun i => ghost j (x i)) =
        (fun i => ghost j (teich (lead (x i)))) + (p : I → A) * fun i => ghost j (x i).drop := by
      ext i
      nth_rw 1 [← cons_drop (x i)]
      simp only [map_add, map_mul, map_natCast, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply]
    rw [← cons_drop (fm ..), map_add, map_mul, map_natCast, h, map_add, map_mul, map_natCast,
      fm_lead, add_sub_add_left_eq_sub, fm_drop, ← mul_sub, WPrime.norm_mul_p, pow_succ']
    exact mul_le_mul_of_nonneg_left (ih (fun i => (x i).drop)) (by positivity)

lemma ghost_fm (x : I → Font p A) (j : ℤ) :
    ghost j (fm f hf x) = f (fun i => ghost j (x i)) :=
  sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto' (WPrime.tendsto_pow p) (ghost_fm_aux f hf x j)))

def ghostFamily (j : ℤ) : (I → Font p A) →+* (I → A) :=
  RingHom.pi fun i => (ghost j).comp (Pi.evalRingHom _ i)

lemma ghost_fm' (x : I → Font p A) (j : ℤ) :
    ghost j (fm f hf x) = (f.comp (ghostFamily j)) x := ghost_fm f hf x j

end MapAux
open MapAux

def familyMap : (I → Font p A) →+* Font p B where
  toFun := fm f hf
  map_one' := ext_ghost fun j => by rw [ghost_fm', map_one, map_one]
  map_mul' x y := ext_ghost fun j => by rw [ghost_fm', map_mul, map_mul, ghost_fm', ghost_fm']
  map_zero' := ext_ghost fun j => by rw [ghost_fm', map_zero, map_zero]
  map_add' x y := ext_ghost fun j => by rw [ghost_fm', map_add, map_add, ghost_fm', ghost_fm']

lemma ghost_familyMap (x : I → Font p A) (j : ℤ) :
    ghost j (familyMap f hf x) = f (fun i => ghost j (x i)) := ghost_fm ..

lemma familyMap_phi (x : I → Font p A) (j : ℤ) :
    familyMap f hf (fun i => phi j (x i)) = phi j (familyMap f hf x) := by
  apply ext_ghost
  intro k
  simp only [ghost_familyMap, ghost_phi]

lemma sharp_digit_familyMap (x : I → Font p A) (n : ℕ) (j : ℤ) :
    Tilt.sharp (Tilt.phi j ((familyMap f hf x).digit n)) =
    f (fun i => Tilt.sharp (Tilt.phi j ((x i).digit n))) := by
  change Tilt.sharp (Tilt.phi j ((ofDigits _).digit n)) = _
  rw [digit_ofDigits]
  exact (exists_tilt f hf _).choose_spec _

lemma lead_familyMap_raw (x : I → Font p A) :
    lead (familyMap f hf x) = tm f hf (fun i => lead (x i)) := by
  change lead (fm f hf x) = _
  simp only [lead_eq_digit, fm, digit_ofDigits]

def piLead : (I → Font p A) →+* I → Tilt p A :=
  RingHom.pi fun i => lead.comp (Pi.evalRingHom _ i)

omit hf in
lemma piLead_surj :
    Function.Surjective (piLead : (I → Font p A) →+* _) :=
  fun x => ⟨fun i => teich (x i), funext fun _ => lead_teich _⟩

def tiltFamilyMap : (I → Tilt p A) →+* Tilt p B :=
  RingHom.liftOfSurjective piLead piLead_surj
    ⟨lead.comp (familyMap f hf), by
      intro x hx
      have h : piLead x = piLead 0 := by rw [RingHom.mem_ker.mp hx, map_zero]
      rw [RingHom.mem_ker, ← map_zero (lead.comp (familyMap f hf))]
      simp only [RingHom.comp_apply, lead_familyMap_raw]
      exact congrArg (tm f hf) h⟩

lemma tfm_apply (x : I → Tilt p A) : tiltFamilyMap f hf x = tm f hf x := by
  obtain ⟨y, rfl⟩ := piLead_surj x
  rw [tiltFamilyMap, RingHom.liftOfSurjective_comp_apply]
  exact lead_familyMap_raw ..

lemma digit_familyMap (x : I → Font p A) (i : ℕ) :
    (familyMap f hf x).digit i = tiltFamilyMap f hf (fun a => (x a).digit i) := by
  rw [tfm_apply]
  change (ofDigits _).digit _ = _
  rw [digit_ofDigits]

lemma sharp_phi_tiltFamilyMap (x : I → Tilt p A) (j : ℤ) :
    Tilt.sharp (Tilt.phi j (tiltFamilyMap f hf x)) =
      f (fun i => Tilt.sharp (Tilt.phi j (x i))) := by
  rw [tfm_apply]
  exact (exists_tilt f hf _).choose_spec _

lemma familyMap_teich (x : I → Tilt p A) :
    familyMap f hf (fun i => teich (x i)) = teich (tiltFamilyMap f hf x) := by
  apply ext_ghost; intro j
  simp only [ghost_familyMap, ghost_teich, sharp_phi_tiltFamilyMap]

omit hf

lemma exists_maps (g : A →+* B) (hg : ∀ x, ‖x‖ ≤ 1 → ‖g x‖ ≤ 1) :
    ∃ (t : Tilt p A →+* Tilt p B) (m : Font p A →+* Font p B),
      (∀ x j, Tilt.sharp (Tilt.phi j (t x)) = g (Tilt.sharp (Tilt.phi j x))) ∧
      (∀ x j, ghost j (m x) = g (ghost j x)) ∧
      (∀ x i, (m x).digit i = t (x.digit i)) := by
  let f := g.comp (Pi.evalRingHom (fun _ : Unit => A) ())
  have hf : Conserves f := fun x hx => hg (x ()) (hx ())
  exact ⟨(tiltFamilyMap f hf).comp (Pi.constRingHom _ _),
    (familyMap f hf).comp (Pi.constRingHom _ _),
    fun x j => sharp_phi_tiltFamilyMap f hf (fun _ => x) j,
    fun x j => ghost_familyMap f hf (fun _ => x) j,
    fun x i => digit_familyMap f hf (fun _ => x) i⟩

end Font

namespace Tilt

lemma norm_phi_nat (x : Tilt p A) (n : ℕ) : ‖phi n x‖ = ‖x‖ ^ ((p:ℕ)^n) := by
  rw [phi_nat, norm_pow]

lemma norm_phi_neg (x : Tilt p A) (n : ℕ) :
    ‖phi (-n) x‖ ^ ((p:ℕ)^n) = ‖x‖ := by rw [← norm_pow, pow_phi_neg]

variable {C : Type*} [NormedField C] [WNice C] [WPrime p C]

instance : NormMulClass (Tilt p C) where
  norm_mul x y := by rw [← norm_sharp, map_mul, norm_mul, norm_sharp, norm_sharp]

variable [NormedAlgebra C A]

lemma norm_map_mul
    (t : Tilt p C →+* Tilt p A) (ht : ∀ x, sharp (t x) = algebraMap C A (sharp x))
    (x : Tilt p C) (y : Tilt p A) :
    ‖t x * y‖ = ‖x‖ * ‖y‖ := by
  rw [← norm_sharp, map_mul, ht, ← Algebra.smul_def, norm_smul, norm_sharp, norm_sharp]

lemma map_dvd
    (t : Tilt p C →+* Tilt p A)
    (ht : ∀ x j, sharp (phi j (t x)) = algebraMap C A (sharp (phi j x)))
    (x : Tilt p C) (y : Tilt p A) :
    t x ∣ y ↔ ‖y‖ ≤ ‖x‖ := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [norm_map_mul t (fun a => by simpa using ht a 0)]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one z)
  intro h
  by_cases hx : x = 0
  · have hy : y = 0 := by simpa [hx] using h
    simp [hy]

  have hxx (n : ℕ) : sharp (phi (-n) x) ≠ 0 := by
    rw [← norm_pos_iff, norm_sharp, norm_pos_iff]
    simpa using hx
  obtain ⟨z, hz⟩ := sharp_surj (fun n => (sharp (phi (-n) x))⁻¹ • sharp (phi (-n) y)) (by
    intro n
    rw [smul_pow, inv_pow, ← map_pow sharp, ← map_pow sharp, ← phi_one, ← phi_one, ← phi_add, ← phi_add,
      show 1 + -(n+1:ℕ) = -(n:ℤ) by omega]) (by
      intro n
      rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (hxx n)), mul_one,
        norm_sharp, norm_sharp]
      apply le_of_pow_le_pow_left₀ (pow_ne_zero n p.2.ne_zero) (norm_nonneg _)
      rwa [norm_phi_neg, norm_phi_neg])
  refine ⟨z, sharp_ext fun n => ?_⟩
  rw [map_mul, map_mul, hz, ht, ← Algebra.smul_def, smul_inv_smul₀ (hxx _)]

instance : IsDomain (Tilt p C) := NoZeroDivisors.to_isDomain _

lemma dvd_iff (x y : Tilt p C) : x ∣ y ↔ ‖y‖ ≤ ‖x‖ :=
  map_dvd (RingHom.id _) (fun _ _ => rfl) x y

lemma unit_iff (x : Tilt p C) : IsUnit x ↔ ‖x‖ = 1 := by
  rw [isUnit_iff_dvd_one, dvd_iff, norm_one]
  exact ⟨le_antisymm (norm_le_one x), Eq.ge⟩

end Tilt
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
