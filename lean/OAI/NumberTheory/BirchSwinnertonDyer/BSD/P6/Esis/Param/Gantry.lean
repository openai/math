module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Test

/-!
# Right Hecke recurrence

Right Hermite representatives, sums invariant under their choice,
composition on the right with prime cosets,
and a criterion for eigenvalues of the full family.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param

open Common Modular Modular.Auto
open Filter _root_.Matrix Matrix
open Nat (Primes)
open scoped Topology UpperHalfPlane Real ComplexConjugate OnePoint

open Polar

abbrev Fork (d : ℕ) := ↥d.divisorsAntidiagonal

namespace Fork
variable {d : ℕ} (x : Fork d)

def u := x.val.1
def v := x.val.2

theorem uv : x.u * x.v = d := (Nat.mem_divisorsAntidiagonal.mp x.property).1

instance : NeZero x.u := ⟨(EC.halves_pos x.property).1.ne'⟩
instance : NeZero x.v := ⟨(EC.halves_pos x.property).2.ne'⟩

/-- Positive determinant matrix. -/
def A (j : ZMod x.u) : Mat ℤ := !![x.u, j.val; 0, x.v]

theorem det_A (j) : (x.A j).det = d := by
  simpa [A, det_fin_two] using congrArg (fun n : ℕ => (n : ℤ)) x.uv

abbrev Index (d : ℕ) := (x : Fork d) × ZMod x.u

def rep (d : ℕ) (i : Index d) : Heap d := ⟨i.fst.A i.snd, det_A ..⟩

private theorem triangular (M : Mat ℤ) (h : 0 < M.det) :
    ∃ γ : Mob, (M * γ.val) 1 0 = 0 ∧ 0 < (M * γ.val) 1 1 := by
  have hg : 0 < Int.gcd (M 1 0) (M 1 1) := by
    refine Nat.pos_of_ne_zero fun e => ?_
    obtain ⟨e, f⟩ := Int.gcd_eq_zero_iff.mp e
    simp [det_fin_two, e, f] at h
  obtain ⟨g, a, b, pos, c, ha, hb⟩ := Int.exists_gcd_one' hg
  obtain ⟨k, l, e⟩ : ∃ k l, a * k + b * l = 1 := by
    have h := Int.gcd_eq_gcd_ab a b
    rw [c, Nat.cast_one] at h
    exact ⟨_, _, h.symm⟩
  refine ⟨⟨!![b, k; -a, l], by simp [det_fin_two]; linear_combination e⟩, ?_, ?_⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
    convert! Int.natCast_pos.mpr pos using 1
    linear_combination (g : ℤ) * e

private theorem exists_rep_aux (hd : 0 < d) (M : Mat ℤ) (h : M.det = d)
    (z : M 1 0 = 0) (pos : 0 < M 1 1) :
    ∃ (i : Index d) (γ : Mob), (rep d i).val * γ.val = M := by
  rw [det_fin_two, z, mul_zero, sub_zero] at h
  have p : 0 < M 0 0 := pos_of_mul_pos_left (h.symm ▸ Int.natCast_pos.mpr hd) pos.le
  have e := Int.toNat_of_nonneg p.le
  have e' := Int.toNat_of_nonneg pos.le
  let x : Fork d := ⟨((M 0 0).toNat, (M 1 1).toNat),
    Nat.mem_divisorsAntidiagonal.mpr ⟨by
      apply Int.ofNat_inj.mp
      simpa only [Nat.cast_mul, e, e'] using h, hd.ne'⟩⟩
  have e : (x.u : ℤ) = M 0 0 := e
  have e' : (x.v : ℤ) = M 1 1 := e'
  let j : ZMod x.u := M 0 1
  obtain ⟨k, hk⟩ : (x.u : ℤ) ∣ M 0 1 - j.val :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [j])
  refine ⟨⟨x, j⟩, shear k, ?_⟩
  change x.A j * _ = _
  ext i l
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases l
  · simpa [A, shear] using e
  · simpa [A, shear] using (sub_eq_iff_eq_add.mp hk).symm
  · simp [A, shear, z]
  · simpa [A, shear] using e'

private theorem universal (hd : 0 < d) (M : Heap d) :
    ∃ i γ, swing (rep d i) γ = M := by
  obtain ⟨δ, h, h'⟩ := triangular M.val (by rw [M.property]; omega)
  obtain ⟨i, γ, e⟩ := exists_rep_aux hd _ (by simp [M.property]) h h'
  refine ⟨i, γ * δ⁻¹, Subtype.ext ?_⟩
  simp [swing, ←mul_assoc, e]
  rw [mul_assoc, mul_adjugate]
  simp

private theorem unique {i i' : Index d} {γ : Mob}
    (h : (rep d i).val * γ.val = (rep d i').val) :
    i = i' ∧ γ = 1 := by
  obtain ⟨x, j⟩ := i
  obtain ⟨y, k⟩ := i'
  change x.A j * _ = y.A k at h
  have e (r s) := congrArg (fun z : Mat ℤ => z r s) h
  simp only [Matrix.mul_apply, Fin.sum_univ_two, A] at e
  have z : γ.val 1 0 = 0 := by simpa [NeZero.ne x.v] using e 1 0
  have eu : (x.u : ℤ) * (γ.val 0 0) = y.u := by simpa [z] using e 0 0
  have det := γ.property
  rw [det_fin_two, z, mul_zero, sub_zero] at det
  have a : γ.val 0 0 = 1 :=
    Int.eq_one_of_mul_eq_one_right (pos_of_mul_pos_right
      (eu.symm ▸ Int.natCast_pos.mpr (NeZero.pos y.u)) (Int.natCast_nonneg _)).le det
  rw [a, one_mul] at det
  have eq : x = y := by
    have eu : x.u = y.u := by simpa [a] using eu
    have ev : x.v = y.v := by simpa [det] using e 1 1
    exact Subtype.ext (Prod.ext eu ev)
  subst y
  have ek : (x.u : ℤ) * γ.val 0 1 + j.val = k.val := by simpa [det] using e 0 1
  have jk : j = k := by simpa using congrArg (fun t : ℤ => (t : ZMod x.u)) ek
  subst k
  have b : γ.val 0 1 = 0 := by simpa [NeZero.ne x.u] using ek
  refine ⟨rfl, ?_⟩
  ext r s
  fin_cases r <;> fin_cases s <;> assumption

theorem covers (hd : 0 < d) : Covers (rep d) := by
  constructor
  · rintro ⟨i, γ⟩ ⟨j, δ⟩ h
    have e : (rep d i).val * γ.val = (rep d j).val * δ.val := congrArg Subtype.val h
    have ⟨ij, eq⟩ := unique (i := i) (i' := j) (γ:=γ * δ⁻¹) (by
      rw [Matrix.SpecialLinearGroup.coe_mul, ←mul_assoc, e, mul_assoc,
        ←Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, mul_one])
    exact Prod.ext ij (mul_inv_eq_one.mp eq)
  · intro M
    obtain ⟨i, γ, h⟩ := universal hd M
    exact ⟨⟨i, γ⟩, h⟩

end Fork

namespace Gantry

open Polar Common Matrix Finset

variable {V : Type} [AddCommMonoid V]

def roof (u v j : ℕ) : Mat ℤ := !![u, j; 0, v]
def panes (d : ℕ) (f : Mat ℤ → V) :=
  ∑ x ∈ d.divisorsAntidiagonal, ∑ j ∈ range x.1, f (roof x.1 x.2 j)

variable {d p : ℕ}

theorem panes_index (f : Mat ℤ → V) :
    panes d f = ∑ i : Fork.Index d, f (Fork.rep d i).val := by
  rw [panes, ← sum_attach, Fintype.sum_sigma]
  refine sum_congr attach_eq_univ (fun x _ => ?_)
  exact (EC.sum_zmod_range (n := Fork.u x) _).symm

theorem panes_one (f : Mat ℤ → V) :
    panes 1 f = f 1 := by
  simp [panes]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [roof]

theorem panes_prime (hp : p.Prime) (f : Mat ℤ → V) :
    panes p f = (∑ j ∈ range p, f (roof p 1 j)) + f (roof 1 p 0) := by
  unfold panes
  rw [Nat.sum_divisorsAntidiagonal (fun u v => ∑ j ∈ range u, f (roof u v j)),
    hp.divisors, sum_insert (by simp [hp.ne_one.symm])]
  simpa [Nat.div_self hp.pos] using add_comm _ _

theorem det_roof (u v j) : (roof u v j).det = (u : ℤ) * v := by simp [roof, det_fin_two]

def Pillar (f : Mat ℤ → V) := ∀ A (g : Mob), f (A * g.val) = f A

variable {f : Mat ℤ → V}

theorem Pillar.change (h : Pillar f) (hd : 0 < d) (g : Mob) :
    panes d (fun A => f (g.val * A)) = panes d f := by
  rw [panes_index, panes_index]
  let R (i : Fork.Index d) := (Fork.rep d i).val
  have rep (i) : ∃ j, ∃ γ : Mob, g.val * R i = R j * γ.val := by
    obtain ⟨⟨j, γ⟩, eq⟩ := (Fork.covers hd).2
      ⟨g.val * R i, by rw [Matrix.det_mul, g.property, one_mul]; exact (Fork.rep d i).property⟩
    exact ⟨j, γ, congrArg Subtype.val eq.symm⟩
  choose e γ he using rep
  have bij : Function.Injective e := by
    intro i j eij
    suffices (i, (γ i)⁻¹) = (j, (γ j)⁻¹) from congrArg Prod.fst this
    apply (Fork.covers hd).1
    apply Subtype.ext
    change R i * ((γ i)⁻¹).val = R j * ((γ j)⁻¹).val
    have H a : R a * ((γ a)⁻¹).val = (g⁻¹).val * R (e a) := by
      calc
        _ = ((g⁻¹).val * (g.val * R a)) * ((γ a)⁻¹).val := by
          rw [← mul_assoc (g⁻¹).val, ← Matrix.SpecialLinearGroup.coe_mul]
          simp
        _ = _ := by
          rw [he, mul_assoc, mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul]
          simp
    rw [H, H, eij]
  exact Fintype.sum_equiv (Equiv.ofBijective _ bij.bijective_of_finite) _ _ fun i => by
    change f (g.val * R i) = _
    rw [he, h]; rfl

private theorem blocks (n k : ℕ) (g : ℕ → V) :
    ∑ i ∈ range (k * n), g i =
      ∑ i ∈ range k, ∑ j ∈ range n, g (j + n * i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, Nat.mul_comm k]
    simp [Nat.add_comm]

variable {u : ℕ}

omit [AddCommMonoid V] in
private theorem congr_roof (h : Pillar f) (v : ℕ) {j k : ℕ}
    (e : (j : ZMod u) = k) : f (roof u v j) = f (roof u v k) := by
  obtain ⟨r, hr⟩ : (u : ℤ) ∣ j - k := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [e])
  rw [show roof u v j = roof u v k * (shear r).val by
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, shear, roof]
    linear_combination hr]
  exact h _ _

private theorem last (h : Pillar f) [NeZero u] (hp : p.Coprime u) (v : ℕ) :
    ∑ j ∈ range u, f (roof u v (j * p)) =
      ∑ j ∈ range u, f (roof u v j) := by
  rw [← EC.sum_zmod_range, ← EC.sum_zmod_range]
  obtain ⟨x, hx⟩ := (ZMod.isUnit_iff_coprime ..).mpr hp
  exact Fintype.sum_equiv x.mulRight _ _ fun j =>
    congr_roof h v (by simp [hx])

private theorem extra (h : Pillar f) (p u v : ℕ) :
    ∑ j ∈ range (p * u), f (roof (p * u) (p * v) (j * p)) =
      p • ∑ j ∈ range u, f (p • roof u v j) := by
  rw [blocks]
  have e i j : f (roof (p * u) (p * v) ((j + u * i) * p)) = f (p • roof u v j) := by
    rw [show p • roof u v j = roof (p * u) (p * v) (j * p) by
      ext s t; fin_cases s <;> fin_cases t <;> simp [roof, mul_comm]]
    apply congr_roof h
    rw [show (j + u * i) * p = j * p + (p * u) * i by ring, Nat.cast_add, Nat.cast_mul (p * u)]
    simp
  simp [e]

/-- Split off factorizations with left factor divisible by p. -/
private theorem peel (hp : 0 < p) (d : ℕ) (g : ℕ → ℕ → V) :
    ∑ x ∈ (p * d).divisorsAntidiagonal with p ∣ x.1, g x.1 x.2 =
      ∑ x ∈ d.divisorsAntidiagonal, g (p * x.1) x.2 := by
  symm
  apply sum_bij (fun x _ => (p * x.1, x.2))
  · simp [Nat.mem_divisorsAntidiagonal, hp.ne', mul_assoc]
  · intro x _ y _ e
    simpa [hp.ne', Prod.ext_iff] using e
  · rintro ⟨a, b⟩ hab
    simp only [mem_filter] at hab
    obtain ⟨c, rfl⟩ := hab.2
    exact ⟨(c, b), by simpa [Nat.mem_divisorsAntidiagonal, mul_assoc, hp.ne'] using hab.1, rfl⟩
  · intros; rfl

private theorem tail (hp : p.Prime) (d : ℕ) (g : ℕ → ℕ → V) :
    ∑ x ∈ (p * d).divisorsAntidiagonal with ¬ p ∣ x.1, g x.1 x.2 =
      ∑ x ∈ d.divisorsAntidiagonal with ¬ p ∣ x.1, g x.1 (p * x.2) := by
  symm
  have law (a b : ℕ) : (a, p * b) ∈ (p * d).divisorsAntidiagonal ↔
      (a, b) ∈ d.divisorsAntidiagonal := by
    simp [Nat.mem_divisorsAntidiagonal, mul_left_comm a, hp.ne_zero]
  apply sum_bij (fun x _ => (x.1, p * x.2))
  · rintro ⟨a, b⟩ h
    rw [mem_filter]
    rw [mem_filter] at h
    exact ⟨(law ..).mpr h.1, h.2⟩
  · intro x _ y _ e
    simpa [hp.ne_zero, Prod.ext_iff] using e
  · rintro ⟨a, b⟩ h
    rw [mem_filter] at h
    have m : p ∣ a * b := by rw [(Nat.mem_divisorsAntidiagonal.mp h.1).1]; simp
    obtain ⟨c, rfl⟩ := (hp.dvd_mul.mp m).resolve_left h.2
    exact ⟨(a, c), mem_filter.mpr ⟨(law ..).mp h.1, h.2⟩, rfl⟩
  · intros; rfl

private theorem duo (hp : p.Prime) (f : Mat ℤ → V) (u v : ℕ) :
    ∑ j ∈ range u, panes p (fun B => f (roof u v j * B)) =
      (∑ j ∈ range (p * u), f (roof (p * u) v j)) +
      ∑ j ∈ range u, f (roof u (p * v) (j * p)) := by
  have e i j : roof u v j * roof p 1 i = roof (p * u) v (j + u * i) := by
    ext s t; fin_cases s <;> fin_cases t <;>
      simp [roof, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, add_comm]
  have t j : roof u v j * roof 1 p 0 = roof u (p * v) (j * p) := by
    ext s t; fin_cases s <;> fin_cases t <;>
      simp [roof, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  simp_rw [panes_prime hp, e, t]
  rw [blocks, sum_add_distrib, sum_comm]

private theorem center (hp : p.Prime) (h : Pillar f) (d : ℕ) :
    ∑ x ∈ d.divisorsAntidiagonal with p ∣ x.1,
      ∑ j ∈ range x.1, f (roof x.1 (p * x.2) (j * p)) =
      if p ∣ d then p • panes (d / p) (fun A => f (p • A)) else 0 := by
  split
  · next yes =>
      obtain ⟨n, rfl⟩ := yes
      rw [peel hp.pos n (fun u v => ∑ j ∈ range u, f (roof u (p * v) (j * p))),
        Nat.mul_div_cancel_left _ hp.pos, panes]
      simp_rw [extra h]
      rw [smul_sum]
  · refine sum_eq_zero (fun x hx => False.elim ?_)
    rw [mem_filter, Nat.mem_divisorsAntidiagonal] at hx
    exact ‹¬ p ∣ d› (hx.1.1 ▸ dvd_mul_of_dvd_left hx.2 _)

theorem recurrence (hp : p.Prime) (h : Pillar f) (d : ℕ) :
    panes d (fun A => panes p (fun B => f (A * B))) =
      panes (p * d) f + if p ∣ d then p • panes (d / p) (fun A => f (p • A)) else 0 := by
  conv_rhs => lhs; rw [panes]
  rw [panes]
  let g (u v) := ∑ j ∈ range u, f (roof u v j)
  simp_rw [duo hp]
  rw [← sum_filter_add_sum_filter_not (p * d).divisorsAntidiagonal (fun x => p ∣ x.1),
    peel hp.pos d g, tail hp d g, add_assoc, sum_add_distrib]
  refine congrArg (_ + ·) ?_
  rw [← center hp h,
    ← sum_filter_add_sum_filter_not d.divisorsAntidiagonal (fun x => p ∣ x.1),
    add_comm]
  refine congrArg (· + _) (sum_congr rfl (fun x hx => ?_))
  rw [mem_filter] at hx
  have : NeZero x.1 := ⟨(EC.halves_pos hx.1).1.ne'⟩
  exact last h (hp.coprime_iff_not_dvd.mpr hx.2) _

open Nat (Primes)

/-- Prime identities in each orbit, and action of central scalars. -/
structure Eigen (E : EC ℚ) {m : ℕ} (χ : DirichletCharacter ℂ m) (f : Mat ℤ → ℂ) : Prop where
  pillar : Pillar f
  prime (A : Mat ℤ) (h : 0 < A.det) (p : Primes) :
    panes p.val (fun B => f (A * B)) = χ p.val * (E.ap p : ℂ) * f A
  center (A : Mat ℤ) (h : 0 < A.det) (p : Primes) :
    f (p.val • A) =
      (if p.val ∣ E.conductor then 0 else χ p.val ^ 2) * f A

variable {E : EC ℚ} {m : ℕ} {χ : DirichletCharacter ℂ m} {f : Mat ℤ → ℂ}

private theorem scale {g : Mat ℤ → ℂ} {c : ℂ} (h : ∀ A, 0 < det A → g A = c * f A) :
    panes d g = c * panes d f := by
  simp only [panes, mul_sum]
  refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => h _ ?_
  rw [det_roof]
  have pos := EC.halves_pos hx
  exact mul_pos (by exact_mod_cast pos.1) (by exact_mod_cast pos.2)

theorem Eigen.value (h : Eigen E χ f) (d : ℕ) :
    panes d f = χ d * (E.an d : ℂ) * f 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases eq_or_ne d 0 with rfl | hd
    · simp [panes]
    rcases eq_or_ne d 1 with rfl | hne
    · simp [panes_one]
    obtain ⟨q, hq, r, rfl⟩ := Nat.exists_prime_and_dvd hne
    let p : Primes := ⟨q, hq⟩
    change panes (p.val * r) f = χ (p.val * r : ℕ) * (E.an (p.val * r) : ℂ) * _
    have lt : r < p.val * r :=
      lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul hd)) p.prop.one_lt
    rw [← sub_eq_iff_eq_add.mpr (recurrence p.prop h.pillar r),
      scale (g := fun A => panes p.val (fun B => f (A * B))) (fun A hA => h.prime A hA p),
      scale (g := fun A => f (p.val • A)) (fun A hA => h.center A hA p),
      ih r lt, ih (r / p.val) (lt_of_le_of_lt (Nat.div_le_self ..) lt),
      E.an_mul p r, Nat.cast_mul, map_mul]
    by_cases hv : p.val ∣ r
    · have e : χ r = χ p.val * χ ((r / p.val : ℕ) : ZMod m) := by
        conv_lhs => rw [←Nat.mul_div_cancel' hv]
        rw [Nat.cast_mul, map_mul]
      rw [_root_.ite_eq_left hv, _root_.ite_eq_left hv, e, E.detCoeff_eq]
      split <;> push_cast <;> simp only [nsmul_eq_mul] <;> ring
    · rw [_root_.ite_eq_right hv, _root_.ite_eq_right hv, sub_zero, sub_zero, Int.cast_mul]; ring

/-! ### Right trajectories -/

structure Orbit (S : Type) where
  act : S → Mat ℤ → S
  one (s) : act s 1 = s
  mul (s) {A B : Mat ℤ} (hA : 0 < det A) (hB : 0 < det B) :
    act s (A * B) = act (act s A) B

namespace Orbit

variable {S : Type} (o : Orbit S)

def Stable (F : S → V) :=
  ∀ s (g : Mob), F (o.act s g.val) = F s

def draw (F : S → V) (s : S) (A : Mat ℤ) : V := if 0 < det A then F (o.act s A) else 0

def H (d : ℕ) (F : S → V) (s : S) : V := panes d (fun A => F (o.act s A))

private theorem draw_pillar {F : S → V} (h : o.Stable F) (s) :
    Pillar (o.draw F s) := by
  intro A g
  rw [draw, draw, det_mul, g.property, mul_one]
  split
  · next hA =>
      rw [o.mul _ hA (by rw [g.property]; decide)]
      exact h _ _
  · rfl

private theorem panes_draw (F : S → V) (s) (A : Mat ℤ) (hA : 0 < det A) :
    panes d (fun B => o.draw F s (A * B)) = o.H d F (o.act s A) := by
  rw [H, panes, panes]
  refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
  have hb : 0 < det (roof x.1 x.2 j) := by
    rw [det_roof]
    obtain ⟨_, _⟩ := EC.halves_pos hx
    positivity
  rw [draw, det_mul, _root_.ite_eq_left (mul_pos hA hb), o.mul _ hA hb]

theorem Stable.H {F : S → V} (h : o.Stable F) (hd : 0 < d) :
    o.Stable (o.H d F) := by
  intro s g
  rw [← o.panes_draw _ _ _ (by rw [g.property]; decide),
      (o.draw_pillar h s).change hd g]
  simpa [o.one] using o.panes_draw (d := d) F s 1 (by simp)

theorem spectral {F : S → ℂ} (h : o.Stable F)
    (prime : ∀ (p : Primes) s, o.H p.val F s = χ p.val * E.ap p * F s)
    (center : ∀ (p : Primes) s, F (o.act s (p.val • (1 : Mat ℤ))) =
      (if p.val ∣ E.conductor then 0 else χ p.val ^ 2) * F s) (d) (s) :
    o.H d F s = χ d * E.an d * F s := by
  suffices Eigen E χ (o.draw F s) by
    have e := o.panes_draw (d := d) F s 1 (by simp)
    simp_rw [one_mul] at e
    rw [this.value] at e
    simpa [draw, o.one] using e.symm
  refine ⟨o.draw_pillar h s, fun A hA p => ?_, fun A hA p => ?_⟩
  · rw [o.panes_draw _ _ _ hA, prime, draw, _root_.ite_eq_left hA]
  · have t : 0 < det (p.val • (1 : Mat ℤ)) := by
      rw [← Nat.cast_smul_eq_nsmul ℤ, det_smul]
      simp
      exact pow_pos (by exact_mod_cast p.prop.pos) _
    rw [← congrArg (p.val • ·) (mul_one A), ← mul_smul_comm,
      draw, draw]
    rw [det_mul, _root_.ite_eq_left (mul_pos hA t), _root_.ite_eq_left hA, o.mul _ hA t, center]

end Orbit

end Gantry

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param
