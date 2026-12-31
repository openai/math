module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Complete
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
## Formal completions over a regular bench
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

structure Bench (p : ℕ) (R : Type*) [CommRing R] where
  z : R
  ok : Pair (p : R) z
  pClosed : Closed (p : R)
  zClosed : Closed z

variable {p : ℕ} {R : Type*} [CommRing R]

namespace Bench

variable (b : Bench p R)

/-- Rational coefficients. -/
abbrev Coeff (_b : Bench p R) := Localization.Away (p : R)

abbrev loc := algebraMap R b.Coeff

abbrev ideal := Ideal.span {b.loc b.z}

abbrev E := AdicCompletion b.ideal b.Coeff

def rational : b.Coeff →+* b.E := algebraMap _ _

def base : R →+* b.E := b.rational.comp b.loc

abbrev Z := b.base b.z

lemma fg : b.ideal.FG := Submodule.fg_span_singleton _

lemma closed : Closed b.Z := by
  have : IsAdicComplete (b.ideal.map (algebraMap _ b.E)) b.E :=
    (IsAdicComplete.map_algebraMap_iff ..).2 (AdicCompletion.isAdicComplete b.fg)
  exact .of_mem (I := b.ideal.map (algebraMap _ b.E))
    (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.mpr dvd_rfl))

lemma loc_punit : IsUnit (b.loc p) := IsLocalization.Away.algebraMap_isUnit _

lemma punit : IsUnit (p : b.E) := by simpa using b.loc_punit.map b.rational

abbrev ev (n) := AdicCompletion.evalₐ b.ideal n

lemma ev_rational (n x) : b.ev n (b.rational x) = Ideal.Quotient.mk _ x :=
  AdicCompletion.evalₐ_of ..

lemma mem_ideal {n : ℕ} {x} : x ∈ b.ideal ^ n ↔ b.loc b.z ^ n ∣ x := by
  rw [ideal, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

lemma ev_zero {n : ℕ} {x} : b.ev n x = 0 ↔ b.Z ^ n ∣ x := by
  constructor
  · intro h
    have hm : x ∈ LinearMap.ker (AdicCompletion.eval b.ideal b.Coeff n) := by
      rw [LinearMap.mem_ker, ← AdicCompletion.factor_evalₐ_eq_eval _ _ (by simp), h, map_zero]
    rw [← AdicCompletion.pow_smul_top_eq_ker_eval b.fg] at hm
    have he : b.ideal ^ n = Ideal.span {b.loc b.z ^ n} := Ideal.span_singleton_pow ..
    rw [he, Submodule.ideal_span_singleton_smul] at hm
    obtain ⟨u, -, e⟩ := hm
    change (b.loc b.z ^ n) • u = x at e
    rw [Algebra.smul_def, map_pow] at e
    exact ⟨u, e.symm⟩
  · rintro ⟨u, rfl⟩
    have : b.Z ^ n = b.rational (b.loc b.z ^ n) := (map_pow b.rational (b.loc b.z) n).symm
    rw [map_mul, this, b.ev_rational, Ideal.Quotient.eq_zero_iff_mem.mpr
      (b.mem_ideal.mpr dvd_rfl), zero_mul]

lemma approx (x : b.E) (n : ℕ) : ∃ q, b.Z ^ n ∣ x - b.rational q := by
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (b.ev n x)
  exact ⟨q, by rw [← b.ev_zero, map_sub, b.ev_rational, hq, sub_self]⟩

lemma dvd_rational {x} {n : ℕ} :
    b.Z ^ n ∣ b.rational x ↔ b.loc b.z ^ n ∣ x := by
  rw [← b.ev_zero, b.ev_rational, Ideal.Quotient.eq_zero_iff_mem, b.mem_ideal]

lemma dvd_base {x} {n : ℕ} : b.Z ^ n ∣ b.base x ↔ b.z ^ n ∣ x := by
  rw [base, RingHom.comp_apply, b.dvd_rational, ← map_pow]
  exact ⟨(b.ok.symm.pow_left n).dvd_of_away _, map_dvd _⟩

lemma rational_inj : Function.Injective b.rational := by
  intro x y e
  refine sub_eq_zero.mp ((b.ok.symm.sep_away _ b.zClosed.sep) _ (fun n =>
    b.dvd_rational.mp ?_))
  rw [map_sub, e, sub_self]
  exact dvd_zero _

lemma base_inj : Function.Injective b.base :=
  b.rational_inj.comp (away_inj _ b.ok.fst)

lemma loc_reg : IsRegular (b.loc b.z) := reg_away _ b.ok.snd b.ok.fst

lemma reg : IsRegular b.Z := by
  apply reg_of_zero
  intro x hx
  refine b.closed.sep _ fun n => ?_
  obtain ⟨q, d⟩ := b.approx x n
  have h : b.loc b.z ^ (n + 1) ∣ b.loc b.z * q := by
    rw [← b.dvd_rational, map_mul]
    change _ ∣ b.Z * _
    have := mul_dvd_mul_left b.Z d
    rw [mul_sub, hx, zero_sub, dvd_neg, ← pow_succ'] at this
    exact this
  rw [pow_succ'] at h
  exact (dvd_sub_left (b.dvd_rational.mpr (dvd_cancel b.loc_reg h))).mp d

lemma finite_lift {A : Type*} [CommRing A] (f : b.Coeff →+* A)
    (hf : IsNilpotent (f (b.loc b.z))) :
    ∃ g : b.E →+* A, ∀ q, g (b.rational q) = f q := by
  obtain ⟨n, e⟩ := hf
  have ker : b.ideal ^ n ≤ RingHom.ker f := by
    intro x hx
    obtain ⟨u, rfl⟩ := b.mem_ideal.mp hx
    rw [RingHom.mem_ker, map_mul, map_pow, e, zero_mul]
  refine ⟨(Ideal.Quotient.lift _ f ker).comp (b.ev n).toRingHom, fun q => ?_⟩
  change Ideal.Quotient.lift _ f ker (b.ev n (b.rational q)) = _
  rw [b.ev_rational]
  rfl

lemma finite_ext {A : Type*} [CommRing A] {f g : b.E →+* A}
    (hf : IsNilpotent (f b.Z))
    (eq : ∀ q, f (b.rational q) = g (b.rational q)) : f = g := by
  obtain ⟨n, e⟩ := hf
  have ez : f b.Z = g b.Z := eq _
  ext x
  obtain ⟨q, u, h⟩ := b.approx x n
  rw [sub_eq_iff_eq_add] at h
  rw [h, map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← ez, e, eq, zero_mul, zero_mul]

variable {S : Type*} [CommRing S]

/-- Extension along a map carrying z to a topologically nilpotent element. -/
lemma extend_rational (c : Bench p S) (f : b.Coeff →+* c.Coeff)
    (hf : ∃ N : ℕ, c.loc c.z ∣ f (b.loc b.z) ^ N) :
    ∃ g : b.E →+* c.E, ∀ q, g (b.rational q) = c.rational (f q) := by
  have nil n : IsNilpotent (Ideal.Quotient.mk (c.ideal ^ n) (f (b.loc b.z))) := by
    obtain ⟨N, d⟩ := hf
    exact ⟨N * n, by
      rw [← map_pow, pow_mul, Ideal.Quotient.eq_zero_iff_mem, c.mem_ideal]
      exact pow_dvd_pow_of_dvd d n⟩
  choose g hg using fun n => b.finite_lift
    ((Ideal.Quotient.mk (c.ideal ^ n)).comp f) (nil n)
  have compat {m n} (le : m ≤ n) :
      (Ideal.Quotient.factorPow c.ideal le).comp (g n) = g m := by
    refine (b.finite_ext ?_ fun q => ?_).symm
    · change IsNilpotent (g m (b.rational (b.loc b.z)))
      rw [hg]
      exact nil _
    · rw [RingHom.comp_apply, hg, hg]; rfl
  refine ⟨AdicCompletion.liftRingHom _ g compat, fun q => AdicCompletion.ext_evalₐ fun n => ?_⟩
  rw [AdicCompletion.evalₐ_liftRingHom, hg]
  exact (c.ev_rational _ _).symm

lemma extend (c : Bench p S) (f : R →+* S) (hf : ∃ N : ℕ, c.z ∣ f b.z ^ N) :
    ∃ g : b.E →+* c.E, ∀ r, g (b.base r) = c.base (f r) := by
  let L : b.Coeff →+* c.Coeff := IsLocalization.Away.lift _ (g := c.loc.comp f)
    (by rw [RingHom.comp_apply, map_natCast]; exact c.loc_punit)
  have h r : L (b.loc r) = c.loc (f r) := IsLocalization.Away.lift_eq ..
  obtain ⟨N, hd⟩ := hf
  obtain ⟨g, hg⟩ := b.extend_rational c L ⟨N, by rw [h, ← map_pow]; exact map_dvd _ hd⟩
  exact ⟨g, fun _ => (hg _).trans (congrArg c.rational (h _))⟩

lemma ext (c : Bench p S) {f g : b.E →+* c.E}
    (hf : ∃ N : ℕ, c.Z ∣ f b.Z ^ N)
    (h : ∀ r, f (b.base r) = g (b.base r)) : f = g := by
  have hq : f.comp b.rational = g.comp b.rational :=
    IsLocalization.ringHom_ext (Submonoid.powers (p : R)) (RingHom.ext (fun r => h r))
  obtain ⟨N, d⟩ := hf
  refine RingHom.ext fun x => ?_
  apply AdicCompletion.ext_evalₐ
  intro n
  let k := (c.ev n).toRingHom
  have : k.comp f = k.comp g := b.finite_ext
    ⟨N * n, by
      rw [RingHom.comp_apply, ← map_pow, pow_mul]
      exact c.ev_zero.mpr (pow_dvd_pow_of_dvd d _)⟩
    (fun q => congrArg k (DFunLike.congr_fun hq q))
  exact DFunLike.congr_fun this x

end Bench
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
