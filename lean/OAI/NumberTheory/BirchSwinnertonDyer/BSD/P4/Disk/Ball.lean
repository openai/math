module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PComp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Adic
public import Mathlib.Algebra.Polynomial.Monic

/-!
# Integral disk algebra

`Ball p z` is the p-completion of the ring R[T]/(pT-z). R here
is an arbitrary commutative ring and `z : R`. The good properties
require that p, z form a regular pair; see also `Disc`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
open Polynomial BSD.P3 BSD.Common.Hodge

variable (p : Nat.Primes) {R S : Type} [CommRing R] [CommRing S] (z : R)

private structure BallSpec where
  B : Type
  [ring : CommRing B]
  [complete : IsAdicComplete (pIdeal p B) B]
  of : R →+* B
  T : B
  rel : (p : B) * T = of z
  regular : Pair (p : R) z → IsRegular (p : B)
  approx (b : B) (n : ℕ) : ∃ f : R[X], (p : B)^n ∣ b - eval₂RingHom of T f
  extend {S : Type} [CommRing S] [IsAdicComplete (pIdeal p S) S]
    (i : R →+* S) (x : S) (hx : (p : S) * x = i z) :
    ∃ j : B →+* S, j.comp of = i ∧ j T = x

private lemma poly_pair (h : Pair (p : R) z) :
    Pair (p : R[X]) (C z - (p : R[X]) * X) := by
  rw [← map_natCast C]
  constructor
  · refine (Commute.isRegular_iff (fun _ => mul_comm ..)).mpr ?_
    intro f g e
    refine Polynomial.ext fun n => h.regular.left ?_
    simpa only [coeff_C_mul] using congrArg (fun P : R[X] => P.coeff n) e
  intro f d
  rw [sub_mul, mul_assoc, dvd_sub_left (dvd_mul_right ..), C_dvd_iff_dvd_coeff] at d
  rw [C_dvd_iff_dvd_coeff]
  exact fun n => h.mod _ (by simpa using d n)

private lemma exists_ballSpec : Nonempty (BallSpec p z) := by
  let I := Ideal.span {C z - (p : R[X]) * X}
  let q := Ideal.Quotient.mk I
  let f := (PComp.of p).comp q
  refine ⟨{
    B := PComp p (R[X] ⧸ I)
    of := f.comp C
    T := f X
    rel := ?_
    regular := ?_
    approx := ?_
    extend := ?_
  }⟩
  · have e : q (C z) = q ((p : R[X]) * X) :=
      Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
    rw [← map_natCast f, ← map_mul]; exact congrArg (PComp.of p) e.symm
  · intro h; apply PComp.isRegular
    rw [← map_natCast q]
    exact (poly_pair p z h).regular_quotient q Ideal.Quotient.mk_surjective
      (fun _ => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton)
  · intro b n
    have eq : eval₂RingHom (f.comp C) (f X) = f :=
      ringHom_ext (by simp) (by simp)
    rw [eq]
    obtain ⟨a, d⟩ := PComp.approx p b n
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨a, d⟩
  · intro S _ _ i x hx
    have zero : ∀ P ∈ I, eval₂RingHom i x P = 0 := by
      intro P h
      obtain ⟨_, rfl⟩ := Ideal.mem_span_singleton.mp h
      simp [hx]
    refine ⟨PComp.lift p (Ideal.Quotient.lift _ _ zero), RingHom.ext fun a => ?_, ?_⟩
    · simp [f, q]
    · simp [f, q]

private opaque ballSpec : BallSpec p z := Classical.choice (exists_ballSpec p z)

/-- Integral disk algebra pT = z. -/
def Ball : Type := (ballSpec p z).B

namespace Ball
@[no_expose] instance : CommRing (Ball p z) := (ballSpec p z).ring
instance : IsAdicComplete (pIdeal p (Ball p z)) (Ball p z) := (ballSpec p z).complete

def of : R →+* Ball p z := (ballSpec p z).of
def T : Ball p z := (ballSpec p z).T
lemma rel : (p : Ball p z) * T p z = of p z z := (ballSpec p z).rel
lemma dvd_of : (p : Ball p z) ∣ of p z z := ⟨_, (rel p z).symm⟩
lemma approx (b : Ball p z) (n : ℕ) :
    ∃ f : R[X], (p : Ball p z)^n ∣ b - eval₂RingHom (of p z) (T p z) f :=
  (ballSpec p z).approx ..

instance [Algebra ℤ_[p] R] : Algebra ℤ_[p] (Ball p z) :=
  ((of p z).comp (algebraMap _ R)).toAlgebra

lemma regular (h : Pair (p : R) z) : IsRegular (p : Ball p z) := (ballSpec p z).regular h

lemma ext [IsHausdorff (pIdeal p S) S] {f g : Ball p z →+* S}
    (he : ∀ a, f (of p z a) = g (of p z a)) (hT : f (T p z) = g (T p z)) : f = g := by
  let e := eval₂RingHom (of p z) (T p z)
  have eq : f.comp e = g.comp e :=
    ringHom_ext (fun a => by simpa [e] using he a) (by simpa [e] using hT)
  refine RingHom.ext fun b => adic_eq (p : S) (fun n => ?_)
  obtain ⟨P, d⟩ := approx p z b n
  change _ ∣ b - e P at d
  have F := map_dvd f d
  have G := map_dvd g d
  have : f (e P) = g (e P) := RingHom.congr_fun eq P
  rw [map_pow, map_natCast, map_sub] at F G
  rw [this] at F
  simpa only [sub_sub_sub_cancel_right] using dvd_sub F G

lemma ext_of [IsHausdorff (pIdeal p S) S] {f g : Ball p z →+* S}
    (hp : IsRegular (p : S)) (he : ∀ a, f (of p z a) = g (of p z a)) : f = g :=
  ext p z he (hp.left (by simpa [← rel] using he z))

lemma extend [IsAdicComplete (pIdeal p S) S] (i : R →+* S) (x : S)
    (hx : (p : S) * x = i z) :
    ∃ j : Ball p z →+* S, j.comp (of p z) = i ∧ j (T p z) = x :=
  (ballSpec p z).extend i x hx

lemma exists_lift [IsAdicComplete (pIdeal p S) S] (i : R →+* S) (h : (p : S) ∣ i z) :
    ∃ j : Ball p z →+* S, j.comp (of p z) = i := by
  obtain ⟨x, e⟩ := h
  obtain ⟨j, hj, -⟩ := extend p z i x e.symm
  exact ⟨j, hj⟩

def lift [IsAdicComplete (pIdeal p S) S] (i : R →+* S) (h : (p : S) ∣ i z) :
    Ball p z →+* S :=
  (exists_lift p z i h).choose

@[simp] lemma lift_of [IsAdicComplete (pIdeal p S) S] (i : R →+* S) (h : (p : S) ∣ i z)
    (a : R) : lift p z i h (of p z a) = i a :=
  RingHom.congr_fun (exists_lift p z i h).choose_spec a

private lemma complete_zero (e : (p : S) = 0) : IsAdicComplete (pIdeal p S) S := by
  simp [pIdeal, e]
  infer_instance

private lemma red_exists (a : R) :
    ∃ (K : Type) (_ : CommRing K) (f : Ball p z →+* K[X]),
      f (T p z - of p z a) = X ∧ ∀ b, (p : Ball p z) ∣ b ↔ f b = 0 := by
  let q := Ideal.Quotient.mk (pIdeal p (Ball p z))
  let K := Ball p z ⧸ pIdeal p (Ball p z)
  have ker (b) : q b = 0 ↔ (p : Ball p z) ∣ b :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hp : (p : K) = 0 := by rw [← map_natCast q, ker]
  have hp' : (p : K[X]) = 0 := by rw [← map_natCast C, hp, map_zero]
  let := complete_zero p hp
  let := complete_zero p hp'
  let i := q.comp (of p z)
  have iz : i z = 0 := (ker _).mpr (dvd_of p z)
  obtain ⟨f, e, t⟩ := extend p z (C.comp i) (X + C (i a))
    (by rw [hp', zero_mul, RingHom.comp_apply, iz, map_zero])
  have ii (r) : f (of p z r) = C (i r) := RingHom.congr_fun e r
  have ev : (evalRingHom (q (T p z) - i a)).comp f = q :=
    ext p z (fun r => by simp [ii, i]) (by simp [t])
  refine ⟨K, inferInstance, f, by rw [map_sub, t, ii, add_sub_cancel_right], fun b => ⟨?_, ?_⟩⟩
  · intro d
    have := map_dvd f d
    rwa [map_natCast, hp', zero_dvd_iff] at this
  · intro h; rw [← ker, ← ev, RingHom.comp_apply, h, map_zero]

variable (h : Pair (p : R) z)
include h

lemma pair_sub (a : R) : Pair (p : Ball p z) (T p z - of p z a) := by
  refine ⟨regular p z h, ?_⟩
  obtain ⟨K, _, f, t, e⟩ := red_exists p z a
  intro b
  rw [e, e, map_mul, t, monic_X.isRegular.left.mul_left_eq_zero_iff]
  exact id

lemma pair : Pair (p : Ball p z) (T p z) := by simpa using pair_sub p z h 0

lemma haus_sub (a : R) (b : Ball p z) (d : ∀ n : ℕ, (T p z - of p z a)^n ∣ b) :
    b = 0 := by
  refine adic_zero (p : Ball p z) (fun k => ?_)
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    have dp : (p : Ball p z) ∣ b := by
      obtain ⟨K, _, f, t, e⟩ := red_exists p z a
      rw [e]
      refine Polynomial.ext fun n => ?_
      obtain ⟨P, eq⟩ := map_dvd f (d (n+1))
      rw [eq, map_pow, t, coeff_X_pow_mul', _root_.ite_eq_right (Nat.not_succ_le_self _), coeff_zero]
    obtain ⟨b, rfl⟩ := dp
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih b fun n =>
      (((pair_sub p z h a).pow_right n).cancel' b).mp (d n))

lemma source_pair (a : R) : Pair (p : R) (z - (p : R) * a) :=
  ⟨h.regular, fun b d => h.mod b (by rwa [sub_mul, mul_assoc, dvd_sub_left (dvd_mul_right ..)] at d)⟩

omit h in
lemma rel_sub (a : R) :
    of p z (z - (p : R)*a) = (p : Ball p z)*(T p z - of p z a) := by simp [← rel, mul_sub]

omit h in
private lemma complete_quot [IsAdicComplete (pIdeal p R) R] (hp : Pair (p : R) z) :
    IsAdicComplete (pIdeal p (R ⧸ Ideal.span {z})) (R ⧸ Ideal.span {z}) := by
  unfold pIdeal
  rw [← map_natCast (Ideal.Quotient.mk _)]
  exact hp.isAdicComplete _ Ideal.Quotient.mk_surjective fun _ =>
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

variable [IsAdicComplete (pIdeal p R) R]

/-- The specialization T = a. -/
lemma specialization (a : R) :
    ∃ (K : Type) (_ : CommRing K) (q : Ball p z →+* K),
      (∀ b, q b = 0 ↔ T p z - of p z a ∣ b) ∧
      (∀ r, q (of p z r) = 0 ↔ z - (p : R)*a ∣ r) ∧
      Function.Surjective (q.comp (of p z)) := by
  let src := z - (p : R)*a
  let dst := T p z - of p z a
  let q := Ideal.Quotient.mk (Ideal.span {src})
  let r := Ideal.Quotient.mk (Ideal.span {dst})
  have ker (x) : q x = 0 ↔ src ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have ker' (x) : r x = 0 ↔ dst ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  let := complete_quot p src (source_pair p z h a)
  let := complete_quot p dst (pair_sub p z h a)
  obtain ⟨f, e, t⟩ := extend p z q (q a) (by symm; simpa [src, sub_eq_zero] using (ker _).mpr dvd_rfl)
  have of_eq (x) : f (of p z x) = q x := RingHom.congr_fun e x
  refine ⟨_, inferInstance, f, ?_, fun x => by rw [of_eq, ker],
    by rw [e]; exact Ideal.Quotient.mk_surjective⟩
  let g := Ideal.Quotient.lift (Ideal.span {src}) (r.comp (of p z)) (fun x hx =>
    (ker' _).mpr (dvd_trans (by dsimp [src]; rw [rel_sub]; exact dvd_mul_left ..)
      (map_dvd (of p z) (Ideal.mem_span_singleton.mp hx))))
  have gf : g.comp f = r :=
    ext p z (fun x => by rw [RingHom.comp_apply, of_eq]; rfl)
      (by
        rw [RingHom.comp_apply, t]
        change r (of p z a) = _
        symm; rw [← sub_eq_zero, ← map_sub, ker'])
  intro b
  constructor
  · intro hb; change dst ∣ b; rw [← ker', ← gf, RingHom.comp_apply, hb, map_zero]
  · rintro ⟨_, rfl⟩
    rw [map_mul, map_sub, t, of_eq, sub_self, zero_mul]

lemma dvd_sub_iff (a r : R) : T p z - of p z a ∣ of p z r ↔ z - (p : R)*a ∣ r := by
  obtain ⟨_, _, _, e, k, -⟩ := specialization p z h a
  rw [← e, k]

lemma surj_sub (a : R) (b : Ball p z) : ∃ r, T p z - of p z a ∣ b - of p z r := by
  obtain ⟨_, _, f, e, -, s⟩ := specialization p z h a
  obtain ⟨r, d⟩ := s (f b)
  exact ⟨r, (e _).mp (by rw [map_sub, sub_eq_zero]; exact d.symm)⟩

lemma T_dvd_iff (r : R) : T p z ∣ of p z r ↔ z ∣ r := by
  simpa using dvd_sub_iff p z h 0 r

lemma surj (b : Ball p z) : ∃ r, T p z ∣ b - of p z r := by
  simpa using surj_sub p z h 0 b

lemma approx_mul (b : Ball p z) :
    ∃ f : R[X], of p z z ∣ b - eval₂RingHom (of p z) (T p z) f := by
  obtain ⟨r, c, e⟩ := surj p z h b
  obtain ⟨f, d⟩ := approx p z c 1
  rw [pow_one] at d
  refine ⟨C r + X * f, ?_⟩
  rw [map_add, map_mul, ← sub_sub, ← rel, mul_comm]
  simp only [coe_eval₂RingHom, eval₂_C, eval₂_X]
  rw [e, ← mul_sub]
  exact mul_dvd_mul_left _ d

end Ball
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
