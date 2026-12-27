module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Round.Cyclo

/-!
Move the analytic Hecke relation to a lower cusp.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open Filter Topology
open scoped Real Manifold
open Function.Periodic (qParam)

namespace Round

variable {S U : Finset Nat.Primes} {a : ℕ → ℤ} (h : Eigen S U a)
variable {q : ℕ} [Fact q.Prime]

private theorem pos (q : ℕ) [Fact q.Prime] : 0 < q := (Fact.out (p:=q.Prime)).pos
private theorem nz (q : ℕ) [Fact q.Prime] : (q:ℂ) ≠ 0 := by exact_mod_cast (pos q).ne'

private def stretch (q : ℕ) [Fact q.Prime] (z : ℍ) : ℍ :=
  ⟨q*z,by simpa using mul_pos (by exact_mod_cast pos q : (0:ℝ) < q) z.im_pos⟩

private def shrink (q : ℕ) [Fact q.Prime] (z : ℍ) : ℍ :=
  ⟨(z:ℂ)/q,by simpa using div_pos z.im_pos (by exact_mod_cast pos q : (0:ℝ) < q)⟩

private def point (q : ℕ) [Fact q.Prime] (z : ℍ) (m : ℤ) : ℍ :=
  ((m:ℝ)/q) +ᵥ shrink q z

private theorem coe_point (z) (m) : (point q z m : ℂ) = ((z:ℂ) + m)/q := by
  simp [point,shrink,add_div,add_comm]


def Good (S U : Finset Nat.Primes) (q : ℕ) [Fact q.Prime] : Prop :=
  (⟨q,Fact.out⟩ : Nat.Primes) ∉ S ∧ (⟨q,Fact.out⟩ : Nat.Primes) ∉ U

include h in
private theorem raw (g : Good S U q) :
    (a q : ℂ) • f a =
      (q:ℂ) • (fun z => f a (stretch q z)) +
        (fun z => slice 1 (0:ZMod q) (f a) (shrink q z)) := by
  have r := h.series
  have b := (r.stretch (pos q) (R:=stretch q) (fun _ => rfl)).smul (q:ℂ)
  have c := r.compress (d:=q) one_ne_zero (R:=shrink q) (fun _ => rfl)
  refine (r.smul (a q : ℂ)).ext ?_
  convert b.add c using 1
  funext n
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  have t := h.spherical _ g.1 g.2 n
  dsimp at t
  rw [t]
  split <;> simp


include h in
private theorem analytic (g : Good S U q) (r : ZMod q → ℤ)
    (hr : Function.Injective (fun u => (r u : ZMod q))) (τ : ℍ) :
    (q:ℂ) * a q * f a τ =
      (q:ℂ)^2 * f a (stretch q τ) + ∑ u, f a (point q τ (r u)) := by
  have t := congrFun (raw h g) τ
  simp [slice, -ZMod.natCast_val] at t
  rw [mul_assoc,t,mul_add,sq,mul_assoc,mul_inv_cancel_left₀ (nz q)]
  rw [add_right_inj]
  rw [← (Finite.injective_iff_bijective.mp hr).sum_comp]
  apply Finset.sum_congr rfl
  intro u _
  let m := (r u : ZMod q).val
  have d : (q:ℤ) ∣ m - r u := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [m]
  obtain ⟨k,e⟩ := d
  rw [← h.expF.period.int_mul k (point ..),mul_one, point, ← add_vadd]
  have eq : (m:ℝ) - r u = q * k := by exact_mod_cast e
  have nq : (q:ℝ) ≠ 0 := by exact_mod_cast (pos q).ne'
  rw [show (m:ℝ)/q = k + r u/q by field_simp; linarith]


/-- Test matrix parameters, with b = N B. -/
structure Test (q N : ℕ) where
  B : ℤ
  c : ℤ
  d : ℤ
  det : q*d - (N*B)*c = 1
  pos : 0 < c
  dvd : (N:ℤ) ∣ c

open Matrix

variable {N : ℕ} {k : ℚ}
namespace Test
variable (t : Test q N)

def b := (N:ℤ)*t.B

def alpha : SL(2,ℤ) :=
  ⟨!![(q:ℤ), t.b; t.c, t.d], by rw [det_fin_two]; exact t.det⟩

omit [Fact q.Prime] in
theorem alpha_pos : 0 < t.alpha 1 0 := t.pos

private def etaZero : SL(2,ℤ) :=
  ⟨!![t.d, t.b; t.c, q], by simpa [b,det_fin_two,mul_comm] using t.det⟩

private theorem mod : (1:ZMod q) + (t.b : ZMod q) * (t.c:ZMod q) = 0 := by
  have e : (1:ℤ) + t.b*t.c = q*t.d := by unfold b; linarith [t.det]
  simpa using congrArg (Int.cast (R:=ZMod q)) e

private theorem bne : (t.b:ZMod q) ≠ 0 := fun e => by simpa [e] using t.mod

theorem B_ne : (t.B:ZMod q) ≠ 0 := right_ne_zero_of_mul
  (show ((N:ℤ):ZMod q) * (t.B:ZMod q) ≠ 0 by rw [← Int.cast_mul]; exact t.bne)

private def R (u : ZMod q) := t.b*(1-(u⁻¹).val:ℤ)
private def E (u) := 1 + t.R u * t.c
private def Sft (u : ZMod q) := t.b*u.val


private theorem shifts : Function.Injective (fun u => (t.R u : ZMod q)) := by
  intro u v h
  simp [R,t.bne] at h
  exact h

private def P (u) := (t.b - t.Sft u * t.E u) / q + t.R u * t.d

private theorem peq {u} (hu : u ≠ 0) :
    t.P u * q = t.b - t.Sft u * t.E u + t.R u * t.d * q := by
  have e : (t.E u:ZMod q) = u⁻¹ := by
    simp [E,R]
    linear_combination (1-u⁻¹) * t.mod
  rw [P,add_mul,Int.ediv_mul_cancel]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [Sft,e,mul_assoc,hu]

private def eta (u : ZMod q) (hu : u ≠ 0) : SL(2,ℤ) :=
  ⟨!![t.E u, t.P u; q * t.c, q*t.d - t.c*t.Sft u], by
    simp [det_fin_two]
    rw [← mul_assoc (t.P u),t.peq hu,E]
    have d : (q:ℤ)*t.d - t.b*t.c = 1 := t.det
    linear_combination d⟩

private theorem eta_one : t.eta 1 one_ne_zero = lower (q*t.c) := by
  have d : (q:ℤ)*t.d - t.c*t.b = 1 := by rw [mul_comm t.c]; exact t.det
  simp [eta,E,P,R,Sft,d,lower,-ZMod.natCast_val,ZMod.val_one]


private theorem act (γ : SL(2,ℤ)) (z : ℍ) :
    ((γ • z : ℍ):ℂ) = (γ 0 0 * z + γ 0 1)/J γ z := by
  rw [ModularGroup.sl_moeb,coe_smul_of_det_pos (by simp)]
  rfl

private def W (z : ℍ) := (t.b:ℝ)+ᵥ stretch q z
private def base (z) := lower t.c • t.W z
private def D (z) := J (lower t.c) (t.W z)

private theorem w (z) : (t.W z : ℂ) = q*z + t.b := by
  simp [W,stretch,add_comm]

private theorem value (z) : (t.base z : ℂ) = t.W z / t.D z := by
  rw [base,act,D]
  simp [lower]

private theorem dn (z) : t.D z ≠ 0 := J_ne _ _
private theorem de (z) : t.D z = t.c * t.W z + 1 := by simp [D,J,lower]

omit [Fact q.Prime] in
private theorem dc : (q:ℂ)*t.d - (t.b:ℂ)*t.c = 1 := by exact_mod_cast t.det

private theorem dj (z) : t.D z = q * ((t.c:ℂ)*z+t.d) := by
  rw [de,w]; linear_combination - t.dc

private theorem da (z) : t.D z = q * J t.alpha z := t.dj z

private theorem alpha_point (z) : stretch q (t.base z) = t.alpha • z := by
  ext
  rw [act]
  change (q:ℂ)*_ = _
  rw [t.value,t.da,t.w, ← mul_div_assoc,mul_div_mul_left _ _ (nz q)]
  simp [alpha]


private theorem zero_j (z) :
    J t.etaZero (stretch q (t.W z)) = q * t.D z := by
  rw [t.de]; simp [J,etaZero,stretch]; ring

private theorem zero_point (z) :
    point q (t.base z) (t.R 0) = t.etaZero • stretch q (t.W z) := by
  ext
  rw [coe_point,act,zero_j,t.value,
    div_add' _ _ _ (t.dn z), div_div, mul_comm (t.D z)]
  congr 1
  rw [t.de]
  simp [etaZero,stretch,R]
  linear_combination -(t.W z : ℂ) * t.dc

private def shift (u) (z : ℍ) := ((t.Sft u:ℝ)/q)+ᵥ z

private theorem eta_j (z) (u) (hu) :
    J (t.eta u hu) (t.shift u z) = t.D z := by
  rw [t.dj]
  simp [shift,J,eta]
  have := nz q
  field_simp
  ring

private theorem eta_point (z) (u) (hu) :
    point q (t.base z) (t.R u) = t.eta u hu • t.shift u z := by
  ext
  rw [coe_point,act,eta_j,t.value]
  have := nz q
  have := t.dn z
  simp [eta,shift]
  field_simp

  rw [t.dj,t.w]
  have e := congrArg (Int.cast (R:=ℂ)) (t.peq hu)
  unfold E at *
  push_cast at *
  linear_combination -e

end Test

def factor (q : ℕ) (k : ℚ) := (q:ℂ) ^ ((2-k:ℚ):ℂ)

private theorem positive_mul_pow {w : ℂ} (ne : w ≠ 0) (k : ℂ) :
    ((q:ℂ)*w)^k = (q:ℂ)^k * w^k := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (nz q) ne),
    Complex.cpow_def_of_ne_zero (nz q),Complex.cpow_def_of_ne_zero ne,
    ← Complex.ofReal_natCast,Complex.log_ofReal_mul (by exact_mod_cast pos q) ne,
    add_mul,Complex.exp_add, Complex.ofReal_log (by positivity)]

private theorem power_factor :
    (q:ℂ)^(k:ℂ) * factor q k = (q:ℂ)^2 := by
  rw [factor, ← Complex.cpow_add _ _ (nz q)]
  push_cast
  rw [add_sub_cancel,Complex.cpow_ofNat]

namespace Test
variable (t : Test q N)

private def piece (k : ℚ) (g : ℍ → ℂ) (u : ZMod q) : ℍ → ℂ :=
  if hu : u ≠ 0 then turn k g (t.eta u hu) ∘ t.shift u
  else ((q:ℂ)^(k:ℂ)) • ((turn k g t.etaZero ∘ stretch q) ∘ t.W)

private theorem pieces (k : ℚ) (g : ℍ → ℂ) (u) (z) :
    g (point q (t.base z) (t.R u)) = t.D z ^ (k:ℂ) * t.piece k g u z := by
  unfold piece
  split
  · rename_i hu
    rw [t.eta_point z u hu,turn_eval k g,eta_j]; rfl
  · rename_i hu
    rw [not_ne_iff.mp hu,t.zero_point,turn_eval k g,zero_j,positive_mul_pow (t.dn z),
      mul_comm ((q:ℂ)^(k:ℂ)),mul_assoc]; rfl

include h in
private theorem scaled (s : Cycle k (f a) N) (g : Good S U q) :
    ((q:ℂ) * a q) • (f a ∘ t.W) =
      factor q k • turn k (f a) t.alpha + ∑ u, t.piece k (f a) u := by
  funext z
  simp only [Pi.smul_apply,Pi.add_apply,Finset.sum_apply,smul_eq_mul,Function.comp_apply]
  have base : f a (t.base z) = t.D z ^ (k:ℂ) * f a (t.W z) := by
    rw [Test.base,turn_eval k (f a),s.lower_eq t.dvd]; rfl
  have e := analytic h g _ t.shifts (t.base z)
  rw [base,t.alpha_point,turn_eval k (f a)] at e
  simp only [t.pieces k, ← Finset.mul_sum] at e
  apply mul_left_cancel₀ (show t.D z ^ (k:ℂ) ≠ 0 from
    Complex.cpow_ne_zero_iff.mpr (Or.inl (t.dn z)))
  rw [mul_left_comm _ ((q:ℂ)*a q),e,mul_add]
  congr 1
  rw [t.da,positive_mul_pow (J_ne _ _), ← power_factor (k:=k)]
  ring



private theorem vanish {g b} (w : QSeries N g b) {n} (hn : ¬ q ∣ n) :
    ∃ c, QSeries N (g ∘ t.W) c ∧ c n = 0 := by
  have w' := (w.shift t.b).stretch (Round.pos q) (R:=stretch q) (fun _ => rfl)
  exact ⟨_,w',by simp [hn]⟩

private def probe (k : ℚ) (g : ℍ → ℂ) (n : ℕ) (u : ZMod q) :=
  if hu : u ≠ 0 then qcoef N (turn k g (t.eta u hu)) n else 0

private theorem eta_mem (k g u hu) : turn k g (t.eta u hu) ∈ orbit k g :=
  turn_mem (show 0 < q*t.c from
    mul_pos (by exact_mod_cast Round.pos q) t.pos)

private theorem probe_one {g} (s : Cycle k g N) (n) :
    t.probe k g n 1 = qcoef N g n := by
  rw [probe,_root_.dite_eq_left one_ne_zero,eta_one,s.lower_eq (dvd_mul_of_dvd_right t.dvd _) ]

private theorem piece_series {g} (s : Cycle k g N) {n} (hn : ¬ q ∣ n) (u) :
    ∃ b, QSeries N (t.piece k g u) b ∧
      b n = t.probe k g n u * ZMod.stdAddChar (u * ((n:ZMod q) * (t.B:ZMod q))) := by
  unfold piece probe
  split
  · rename_i hu
    refine ⟨_,(s.series (t.eta_mem _ _ u hu)).shift ((t.Sft u:ℝ)/q),?_⟩
    congr 1
    have e : (((t.Sft u:ℝ)/q:ℝ):ℂ) =
        ((N:ℝ):ℂ) * ((t.B * u.val:ℤ):ℂ) / q := by
      unfold Sft b
      push_cast
      ring
    rw [e,qParam_div s.real.ne', ← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
    push_cast
    rw [ZMod.natCast_zmod_val]
    congr 1
    ring
  · have m : turn k g t.etaZero ∈ orbit k g := turn_mem t.pos
    obtain ⟨c,r,z⟩ := t.vanish ((s.series m).stretch
      (Round.pos q) (R:=stretch q) (fun _ => rfl)) hn
    exact ⟨_,r.smul _,by simp [z]⟩


include h in
/-- Coefficient comparison at frequency n/N, q not dividing n. -/
theorem echo (s : Cycle k (f a) N) (g : Good S U q) (w : Twist q)
    {n : ℕ} (hn : ¬ q ∣ n)
    (static : ∀ x ∈ orbit k (f a), Static w (qcoef N x n)) :
    Echo w ((n:ZMod q)*(t.B:ZMod q)) (factor q k)
      (qcoef N (turn k (f a) t.alpha) n) (qcoef N (f a) n) := by
  have m : turn k (f a) t.alpha ∈ orbit k (f a) := turn_mem t.alpha_pos
  refine ⟨mul_ne_zero (by simpa [ZMod.natCast_eq_zero_iff]) t.B_ne,static _ m,
    t.probe k (f a) n,by simp [probe],t.probe_one s n,?_,?_⟩
  · intro u
    unfold probe
    split
    · exact static _ (t.eta_mem ..)
    · exact Static.zero _
  choose c w' v using t.piece_series s hn
  have rhs := ((s.series m).smul (factor q k)).add
    (QSeries.sum (s:=Finset.univ) (fun u _ => w' u))
  rw [← scaled h t s g] at rhs
  obtain ⟨b,bw,bz⟩ := t.vanish (s.series s.mem) hn
  have e := congrFun (rhs.unique (bw.smul _) s.real) n
  simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,v,bz,mul_zero] at e
  exact eq_neg_of_add_eq_zero_left e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Round.Test
