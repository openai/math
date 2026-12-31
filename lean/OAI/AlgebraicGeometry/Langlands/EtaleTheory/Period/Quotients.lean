module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Prism
public import OAI.ArithmeticGeometry.Langlands.Adic.AdicRegular

/-! Finite-level coefficient rings extracted from a prism. -/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open ArithmeticGeometry.Langlands

variable {p : ℕ} {S : Type} [CommRing S]

/-- Reduction modulo `p^(n+1)`, for a p-adically complete ring. -/
def Glass (p : ℕ) (S : Type) [CommRing S] (n : ℕ) :=
  S ⧸ Ideal.span {(p : S) ^ (n+1)}

namespace Glass

variable (p S) (n : ℕ)

@[no_expose] instance : CommRing (Glass p S n) :=
  inferInstanceAs (CommRing (S ⧸ Ideal.span {(p : S) ^ (n+1)}))

def mk : S →+* Glass p S n := Ideal.Quotient.mk _

lemma surj : Function.Surjective (mk p S n) := Ideal.Quotient.mk_surjective

lemma mk_zero (x) : mk p S n x = 0 ↔ (p : S) ^ (n+1) ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

lemma mk_eq (x y) : mk p S n x = mk p S n y ↔ (p : S) ^ (n+1) ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, mk_zero]

lemma power : (p : Glass p S n) ^ (n+1) = 0 := by
  rw [← map_natCast (mk p S n), ← map_pow, mk_zero]

lemma killed (x : Glass p S n) : (p ^ (n+1) : ℕ) • x = 0 := by
  rw [nsmul_eq_mul, Nat.cast_pow, power, zero_mul]

def step : Glass p S (n+1) →+* Glass p S n :=
  Ideal.Quotient.lift _ (mk p S n) fun _ h =>
    (mk_zero ..).mpr ((pow_dvd_pow _ (Nat.le_succ _)).trans
      (Ideal.mem_span_singleton.mp h))

lemma step_mk (x) : step p S n (mk p S (n+1) x) = mk p S n x := by
  exact Ideal.Quotient.lift_mk ..

lemma ext [IsHausdorff (Ideal.span {(p : S)}) S] {x y : S}
    (h : ∀ n, mk p S n x = mk p S n y) : x = y := by
  rw [← sub_eq_zero]
  exact (Adic.isHausdorff_iff_dvd _).mp inferInstance _ fun n =>
    (pow_dvd_pow _ (Nat.le_succ _)).trans ((mk_eq ..).mp (h n))

lemma complete [IsPrecomplete (Ideal.span {(p : S)}) S]
    (x : ∀ n, Glass p S n) (h : ∀ n, step p S n (x (n+1)) = x n) :
    ∃ y, ∀ n, mk p S n y = x n := by
  choose z hz using fun n => surj p S n (x n)
  have s n : (p : S) ^ (n+1) ∣ z n - z (n+1) := by
    rw [← mk_eq, hz, ← h, ← hz, step_mk]
  have compat {m n : ℕ} (le : m ≤ n) : (p : S) ^ m ∣ z m - z n := by
    induction le with
    | refl => simp
    | @step n le ih =>
      rw [← sub_add_sub_cancel _ (z n)]
      exact dvd_add ih ((pow_dvd_pow _ (Nat.le_succ_of_le le)).trans (s n))
  obtain ⟨y,hy⟩ := (Adic.isPrecomplete_iff_dvd _).mp inferInstance z compat
  refine ⟨y, fun n => ?_⟩
  rw [← hz, eq_comm, mk_eq, ← sub_add_sub_cancel _ (z (n+1))]
  exact dvd_add (s n) (hy _)

end Glass

namespace Prism

variable [Fact p.Prime] (c : Prism p)

/-- Integral jets. -/
def Obj (d : ℕ) := c.B ⧸ Ideal.span {c.ξ ^ d}

variable (d : ℕ)

@[no_expose] instance : CommRing (c.Obj d) :=
  inferInstanceAs (CommRing (c.B ⧸ Ideal.span {c.ξ ^ d}))

def obj : c.B →+* c.Obj d := Ideal.Quotient.mk _

lemma obj_surj : Function.Surjective (c.obj d) := Ideal.Quotient.mk_surjective

lemma obj_zero (x) : c.obj d x = 0 ↔ c.ξ ^ d ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

def objLift (f : c.B →+* S) (h : f c.ξ ^ d = 0) : c.Obj d →+* S :=
  Ideal.Quotient.lift _ f fun _ hx => by
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_pow, h, zero_mul]

lemma lift_obj (f : c.B →+* S) (h : f c.ξ ^ d = 0) (x) :
    c.objLift d f h (c.obj d x) = f x :=
  Ideal.Quotient.lift_mk ..

/-- Two extra hypotheses on the prism. -/
structure Complete : Prop where
  reg : IsRegular (p : c.B)
  adic : IsAdicComplete (Ideal.span {(p : c.B)}) c.B

lemma regularPair (hc : c.Complete) :
    Adic.RegularPair (p : c.B) (c.ξ ^ d) := by
  refine ⟨hc.reg,?_⟩
  induction d with
  | zero => simp
  | succ d ih =>
    intro x
    rw [pow_succ', mul_assoc]
    intro h
    apply ih
    simpa using (c.crystal 1).regular _ (by simpa using h)

lemma regular_obj (hc : c.Complete) : IsRegular (p : c.Obj d) := by
  simpa using (c.regularPair d hc).regular_quotient _ (c.obj_surj d) (c.obj_zero d)

lemma complete_obj (hc : c.Complete) :
    IsAdicComplete (Ideal.span {(p : c.Obj d)}) (c.Obj d) := by
  have := hc.adic
  simpa using (c.regularPair d hc).complete_quotient _ (c.obj_surj d) (c.obj_zero d)

abbrev Q (n : ℕ) := Glass p (c.Obj d) n

abbrev q (n) : c.B →+* c.Q d n := (Glass.mk ..).comp (c.obj d)

variable (n : ℕ)

lemma q_surj : Function.Surjective (c.q d n) :=
  (Glass.surj _ _ _).comp (c.obj_surj d)

lemma q_ker :
    RingHom.ker (c.q d n) = Ideal.span {c.ξ ^ d, c.σ ((p : ℤ_[p]) ^ (n+1))} := by
  rw [map_pow, map_natCast]
  apply le_antisymm
  · intro x h
    obtain ⟨y,e⟩ := (Glass.mk_zero ..).mp h
    obtain ⟨y,rfl⟩ := c.obj_surj d y
    obtain ⟨z,hz⟩ := (c.obj_zero d (x - (p : c.B) ^ (n+1) * y)).mp (by
      rw [map_sub, map_mul, map_pow, map_natCast, e, sub_self])
    exact Ideal.mem_span_pair.mpr ⟨z,y, by rw [mul_comm z, mul_comm y, ← hz, sub_add_cancel]⟩
  · rw [Ideal.span_le]
    rintro _ (rfl|rfl)
    · change c.q d n _ = 0
      rw [RingHom.comp_apply, (c.obj_zero ..).mpr dvd_rfl, map_zero]
    · change c.q d n _ = _
      rw [map_pow, map_natCast, Glass.power]

variable {d n} {e m : ℕ}

def changeQ (h : e ≤ d) (l : m ≤ n) (g : c.B →+* c.B) (hg : c.ξ ∣ g c.ξ) :
    c.Q d n →+* c.Q e m :=
  RingHom.liftOfSurjective _ (c.q_surj d n)
    ⟨(c.q e m).comp g, by
      rw [q_ker, Ideal.span_le]
      rintro _ (rfl|rfl)
      · change Glass.mk _ _ _ (c.obj e (g _)) = 0
        rw [map_pow, (c.obj_zero ..).mpr ((pow_dvd_pow _ h).trans (pow_dvd_pow_of_dvd hg d)),
          map_zero]
      · change (_ : _ →+* _) (c.σ _) = _
        rw [map_pow, map_natCast, map_pow, map_natCast]
        exact zero_dvd_iff.mp (Glass.power p (c.Obj e) m ▸
          pow_dvd_pow _ (Nat.succ_le_succ l))⟩

lemma change_q (h : e ≤ d) (l : m ≤ n) (g : c.B →+* c.B) (hg : c.ξ ∣ g c.ξ) (x) :
    c.changeQ h l g hg (c.q d n x) = c.q e m (g x) :=
  RingHom.liftOfSurjective_comp_apply ..

lemma step_q (d n : ℕ) (x) : Glass.step _ _ _ (c.q d (n+1) x) = c.q d n x :=
  Glass.step_mk ..

end Prism
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
