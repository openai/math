module

public import Mathlib.Analysis.Normed.Ring.Ultra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Graph

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter

namespace BSD.H.Mat

open P2 P2.H

universe u

/-! Paying denominators and extending matrix actions. -/

open Category BSD.SharedCat

variable {σ : Speed} {F : Level} {a b : ℕ → F} {r : Rate} {M N : Family F r}
  {A : Arith.{u}}

lemma Tag.one : Tag σ (1 : ℕ → F) := by
  rw [Tag,map_one]; exact .one

lemma Tag.mul (h : Tag σ a) (k : Tag σ b) : Tag σ (a*b) := by
  rw [Tag,map_mul]; exact Eligible.mul h k

lemma times_comm (M : Family F r) (a : ℕ → F) :
    M * times r a = times r a * M := by
  funext n; change M n * Matrix.scalar _ (a n) = Matrix.scalar _ (a n) * M n
  ext i j
  simp [Matrix.scalar, mul_comm]

/-- Exponential-size positive integer sequence as denominator. -/
structure Den (σ : Speed) (a : ℕ → F) : Prop where
  tag : Tag σ a
  nat : ∀ n, ∃ m : ℕ, 0 < m ∧ a n = m

lemma Den.one : Den σ (1 : ℕ → F) :=
  ⟨Tag.one, fun _ => ⟨1,by simp⟩⟩

lemma Den.mul (h : Den σ a) (k : Den σ b) : Den σ (a*b) :=
  ⟨h.tag.mul k.tag, fun n =>
    let ⟨m,mp,me⟩ := h.nat n
    let ⟨l,lp,le⟩ := k.nat n
    ⟨_,Nat.mul_pos mp lp,by simp [me,le]⟩⟩

lemma over_prime (F : Level) (p : Nat.Primes) : ∃ v : FPlace F, v.p = p :=
  let ⟨v,h⟩ := FPlace.below_surjective ℚ F (ratPlace p)
  ⟨v,v.below_rat.symm.trans h⟩

lemma prime_norm (v : FPlace F) (p : Nat.Primes) (h : v.p = p) :
    ‖(p.val : v.Completion)‖ = (p.val : ℝ)⁻¹ := by
  subst p
  rw [← map_natCast (algebraMap ℚ_[v.p] v.Completion), norm_algebraMap', Padic.norm_p]

lemma tag_nat_iff (d : ℕ → ℕ) :
    Tag σ (F := F) (fun n => d n) ↔
    ∃ t, ∀ᶠ n in σ.u.toFilter, d n ≤ radial n t := by
  simp [Tag,times_label_iff]
  intro _ _; exact Eventually.of_forall fun n => isIntegral_natCast (R := ℤ) _

lemma Tag.nat_of_le {d e : ℕ → ℕ} (hd : Tag σ (F := F) (fun n => d n)) (le : ∀ n, e n ≤ d n) :
    Tag σ (F := F) (fun n => e n) := by
  rw [tag_nat_iff] at *
  obtain ⟨t,h⟩ := hd
  exact ⟨t,h.mono fun n hn => (Nat.cast_le.mpr (le n)).trans hn⟩

namespace Input

variable (i : Input A F)

lemma zero {r : Rate} : i.act (0 : Family F r) = 0 := by
  simpa using (i.add (M := (0 : Family F r)) .zero .zero).symm

lemma sub (h : Eligible i.speed M) (k : Eligible i.speed N) :
    i.act (M-N) = i.act M - i.act N := by
  rw [eq_sub_iff_add_eq, sub_eq_add_neg, ← i.add (h.add k.neg) k]
  simp

private lemma ne_one {v : FPlace F} {t : ℝ} (ht : 0 < t)
    (ha : Tag i.speed a) (h : Deep i.speed a v t) :
    i.act (times 1 a) ≠ 𝟙 _ := by
  intro eq
  have top := i.lands ha 1 (v := v) (t := t) (fun s hs =>
    h.mono fun n hn => hn.trans (radial_mono _ (neg_le_neg hs.le)))
    (𝟙 _) (𝟙 _) (by rw [eq,comp_id])
  rw [Subobject.image_eq_top_iff.mpr inferInstance, top_le_iff] at top
  have deg := Depth.subdeg_down (i.place v t) (i.obj 1)
  rw [top,subdeg_top,i.rank,one_mul,Shift.cost_apply _ ht.le] at deg
  linarith [mul_pos (i.place v).weight_pos ht]

private lemma iso_prime (p : Nat.Primes) (d : ℕ → ℕ) (cp : ∀ n, (d n).Coprime p.val)
    (hd : Tag i.speed (F := F) (fun n => d n)) (r : Rate) :
    IsIso (i.act (times r (fun n => d n))) := by
  let a (n) : F := d n
  have p1 : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  obtain ⟨v,hp⟩ := over_prime F p
  choose x hx he using fun n => Nat.exists_mul_mod_eq_one_of_coprime
    ((cp n).pow_right (n+1)) (one_lt_pow₀ p.prop.one_lt (by omega))
  have xb : Tag i.speed (F := F) (fun n => x n) := by
    rw [tag_nat_iff]
    refine ⟨Real.log p.val,Eventually.of_forall fun n => ?_⟩
    rw [radial,Real.exp_nat_mul,Real.exp_log (by linarith)]
    exact_mod_cast (hx n).le
  let b (n) : F := x n
  have htag : Tag i.speed (1-a*b) := by
    rw [Tag,map_sub,map_one,sub_eq_add_neg]
    exact Eligible.one.add (hd.mul xb).neg
  have h : Deep i.speed (1-a*b) v (Real.log p.val) := by
    apply Eventually.of_forall
    intro n
    let q := d n * x n / p.val ^ (n+1)
    have hq : 1 + p.val ^ (n+1) * q = d n * x n := by
      simpa only [he n] using Nat.mod_add_div (d n * x n) (p.val ^ (n+1))
    have hr : (1-a*b) n = -(p.val ^ (n+1) * (q:F)) := by
      change 1 - (d n : F) * x n = _
      rw [← (show (1:F) + p.val ^ (n+1)*q = d n * (x n:F) by exact_mod_cast hq)]; ring
    rw [hr,map_neg,map_mul,map_pow,map_natCast,map_natCast,norm_neg,norm_mul,norm_pow,
      prime_norm v p hp,radial,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by linarith)]
    exact mul_le_of_le_one_right (by positivity)
      (IsUltrametricDist.norm_natCast_le_one _ _)
  have ne : i.act (times 1 a) ≠ 0 := by
    intro f
    apply i.ne_one (Real.log_pos p1) htag h
    rw [map_sub,map_mul,map_one,i.sub .one (Eligible.mul hd xb),i.mul hd xb,
      f,comp_zero,sub_zero,i.one]
  rw [i.compatible _ hd]
  refine @isIso_byScalar _ _ (isIso_scalar fun e => ne ?_) _
  rw [← cancel_mono (A.η.map i.unit.hom), ← cancel_epi (A.η.map i.unit.inv)]
  exact e.trans (by simp)

lemma iso_den (r : Rate) (h : Den i.speed a) :
    IsIso (i.act (times r a)) := by
  choose d hd he using h.nat
  have eq := funext he
  subst a
  choose k x odd e using fun n => Nat.exists_eq_pow_mul_and_not_dvd
    (hd n).ne' 2 (by decide)
  let y (n) := 2 ^ k n
  have hy := h.tag.nat_of_le (e := y) fun n =>
    Nat.le_of_dvd (hd n) (Dvd.intro _ (e n).symm)
  have hx := h.tag.nat_of_le (e := x) fun n =>
    Nat.le_of_dvd (hd n) (Dvd.intro _ ((mul_comm ..).trans (e n).symm))
  rw [show (fun n => (d n : F)) = (fun n => (y n : F)) * (fun n => (x n : F)) from
      funext fun n => by rw [e, Nat.cast_mul]; rfl,
    map_mul, i.mul (hy.times r) (hx.times r)]
  have := i.iso_prime ⟨3,by decide⟩ y
    (fun n => (show Nat.Coprime 2 3 by decide).pow_left _) hy r
  have := i.iso_prime ⟨2,Nat.prime_two⟩ x
    (fun n => (Nat.prime_two.coprime_iff_not_dvd.mpr (odd n)).symm) hx r
  infer_instance

@[reassoc] lemma act_times_comm (h : Tag i.speed a) (f : GenHom (i.obj r) (i.obj r)) :
    i.act (times r a) ≫ f = f ≫ i.act (times r a) := by
  rw [i.compatible _ h,byScalar_comm]

end Input

/-- Affordable labels after inverting positive integer sequences. -/
def Paid (σ : Speed) (M : Family F r) : Prop :=
  ∃ a, Den σ a ∧ Eligible σ (times r a * M)

lemma Eligible.paid (h : Eligible σ M) : Paid σ M :=
  ⟨1,Den.one, by simpa⟩

lemma Paid.congr (h : Paid σ M) (eq : ∀ᶠ n in σ.u.toFilter, M n = N n) :
    Paid σ N := by
  obtain ⟨a,d,k⟩ := h
  refine ⟨a,d,k.congr ?_⟩
  filter_upwards [eq] with n e
  rw [Pi.mul_apply,Pi.mul_apply,e]

lemma times_mul_mul (a b : ℕ → F) (M N : Family F r) :
    times r (a*b) * (M*N) = (times r a * M)*(times r b*N) := by
  rw [map_mul,mul_assoc,mul_assoc,← mul_assoc M,
    times_comm,mul_assoc]

lemma Paid.mul (h : Paid σ M) (k : Paid σ N) :
    Paid σ (M*N) := by
  obtain ⟨a,d,x⟩ := h
  obtain ⟨b,e,y⟩ := k
  exact ⟨a*b,d.mul e, by rw [times_mul_mul]; exact x.mul y⟩

lemma Paid.common (h : Paid σ M) (k : Paid σ N) :
    ∃ a, Den σ a ∧ Eligible σ (times r a * M) ∧ Eligible σ (times r a * N) := by
  obtain ⟨a,d,x⟩ := h
  obtain ⟨b,e,y⟩ := k
  refine ⟨a*b,d.mul e,?_,?_⟩
  · rw [mul_comm a b,map_mul,mul_assoc]; exact (e.tag.times r).mul x
  · rw [map_mul,mul_assoc]; exact (d.tag.times r).mul y

lemma Paid.add (h : Paid σ M) (k : Paid σ N) :
    Paid σ (M+N) :=
  let ⟨a,d,x,y⟩ := h.common k
  ⟨a,d, by rw [mul_add]; exact x.add y⟩

namespace Input

variable (i : Input A F)

lemma exists_rent (M : Family F r) :
    ∃ f : GenHom (i.obj r) (i.obj r),
      ∀ a, Den i.speed a → Eligible i.speed (times r a*M) →
        f ≫ i.act (times r a) = i.act (times r a*M) := by
  by_cases h : Paid i.speed M
  · obtain ⟨b,d,y⟩ := h
    have := i.iso_den r d
    refine ⟨i.act (times r b*M) ≫ inv (i.act (times r b)), ?_⟩
    intro a e x
    rw [← cancel_mono (i.act (times r b)),assoc,i.act_times_comm e.tag,assoc,
      IsIso.inv_hom_id_assoc,← i.mul (e.tag.times r) y,← i.mul (d.tag.times r) x,
      ← mul_assoc,← mul_assoc,← map_mul,← map_mul,mul_comm a b]
  · exact ⟨0, fun a d x => (h ⟨a,d,x⟩).elim⟩

def rent (M : Family F r) : GenHom (i.obj r) (i.obj r) :=
  (i.exists_rent M).choose

@[reassoc] lemma rent_times_act (h : Den i.speed a) (k : Eligible i.speed (times r a*M)) :
    i.rent M ≫ i.act (times r a) = i.act (times r a*M) :=
  (i.exists_rent M).choose_spec a h k

lemma rent_act (h : Eligible i.speed M) : i.rent M = i.act M := by
  simpa [i.one] using i.rent_times_act (M := M) Den.one (by simpa)

lemma rent_one : i.rent (1 : Family F r) = 𝟙 _ := (i.rent_act .one).trans i.one
lemma rent_zero : i.rent (0 : Family F r) = 0 := (i.rent_act .zero).trans i.zero

lemma rent_congr (h : Paid i.speed M) (eq : ∀ᶠ n in i.speed.u.toFilter, M n = N n) :
    i.rent M = i.rent N := by
  obtain ⟨a,d,x,y⟩ := h.common (h.congr eq)
  have := i.iso_den r d
  rw [← cancel_mono (i.act (times r a)),i.rent_times_act d x,i.rent_times_act d y]
  apply i.congr x
  filter_upwards [eq] with n e
  rw [Pi.mul_apply,Pi.mul_apply,e]

lemma rent_add (h : Paid i.speed M) (k : Paid i.speed N) :
    i.rent (M+N) = i.rent M + i.rent N := by
  obtain ⟨a,d,x,y⟩ := h.common k
  have := i.iso_den r d
  rw [← cancel_mono (i.act (times r a)),i.rent_times_act d,Preadditive.add_comp,
    i.rent_times_act d x,i.rent_times_act d y,mul_add,i.add x y]
  rw [mul_add]; exact x.add y

lemma rent_mul (h : Paid i.speed M) (k : Paid i.speed N) :
    i.rent (M*N) = i.rent N ≫ i.rent M := by
  obtain ⟨a,d,x⟩ := h
  obtain ⟨b,e,y⟩ := k
  have := i.iso_den r (d.mul e)
  rw [← cancel_mono (i.act (times r (a*b))),i.rent_times_act (d.mul e),
    times_mul_mul,i.mul x y, map_mul,i.mul (d.tag.times r) (e.tag.times r),assoc,
    ← i.act_times_comm_assoc e.tag,i.rent_times_act d x,i.rent_times_act_assoc e y]
  rw [times_mul_mul]; exact x.mul y

def cash (a : ℕ → F) : Scalar A :=
  A.η.map i.unit.inv ≫ i.rent (times 1 a) ≫ A.η.map i.unit.hom

lemma rent_times (h : Paid i.speed (times 1 a)) (r : Rate) :
    i.rent (times r a) = byScalar (i.cash a) (i.obj r) := by
  obtain ⟨b,d,x⟩ := h
  have y : Tag i.speed (b*a) := by rw [Tag,map_mul]; exact x
  have := i.iso_den r d
  rw [← cancel_mono (i.act (times r b)),i.rent_times_act d,← map_mul,i.compatible r y,
    i.compatible r d.tag,byScalar_comp,cash,
    assoc,assoc, ← Functor.map_comp_assoc,Iso.hom_inv_id, A.η.map_id,id_comp,
    i.rent_times_act_assoc d x,map_mul]
  rw [← map_mul]
  exact y.times r

lemma rent_times_carries (h : Paid i.speed (times 1 a)) (r : Rate)
    {d e : Depth A} (k : Carries d e (i.rent (times 1 a))) :
    Carries d e (i.rent (times r a)) := by
  rw [i.rent_times h]
  exact carries_byScalar ((Carries.map _).comp (k.comp (Carries.map _))) _

end Input

end BSD.H.Mat

end OAI.NumberTheory.BirchSwinnertonDyer
