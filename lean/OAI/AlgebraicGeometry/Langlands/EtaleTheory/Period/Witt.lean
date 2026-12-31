module

public import Mathlib.RingTheory.WittVector.TeichmullerSeries

/-!
# Witt maps into infinitesimal thickenings

For a perfect characteristic-`p` ring `R`, maps `W(R) → A` to a ring with
nilpotent p correspond to maps from R to any characteristic-p quotient of A
by a nilpotent ideal. Elementary proof via ghost components.

Used in the period construction for geometric consequences (P8 Hasse).
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open WittVector

variable {p : ℕ} [Fact p.Prime] {R A B : Type} [CommRing R] [CommRing A] [CommRing B]

private lemma descGhost (q : A →+* B) (hq : Function.Surjective q)
    {n : ℕ} (hn : RingHom.ker q ^ n = 0) (hp : (p : B) = 0) :
    ∃ g : WittVector p B →+* A, ∀ a : A, g (teichmuller p (q a)) = a ^ p ^ n := by
  have hk : RingHom.ker (map q) ≤ RingHom.ker (ghostComponent (p := p) n) := by
    intro x hx
    rw [RingHom.mem_ker, WittVector.map_eq_zero_iff] at hx
    rw [RingHom.mem_ker, ghostComponent_apply, aeval_wittPolynomial]
    refine Finset.sum_eq_zero fun i _ => ?_
    have a : (p : A) ∈ RingHom.ker q := RingHom.mem_ker.mpr (by rw [map_natCast, hp])
    have b := Ideal.mul_mem_mul (Ideal.pow_mem_pow a i)
      (Ideal.pow_mem_pow (RingHom.mem_ker.mpr (hx i)) (p ^ (n-i)))
    rw [← pow_add] at b
    have h : n ≤ i + p ^ (n-i) := by
      have := Nat.lt_pow_self (n := n-i) (Fact.out : p.Prime).one_lt
      omega
    have e := Ideal.pow_le_pow_right h b
    rwa [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at e
  refine ⟨RingHom.liftOfSurjective _ (map_surjective _ hq) ⟨_, hk⟩, fun a => ?_⟩
  rw [← map_teichmuller, RingHom.liftOfSurjective_comp_apply]
  exact ghostComponent_teichmuller ..

variable [CharP R p] [PerfectRing R p]

public lemma witt_ext (hn : IsNilpotent (p : A))
    {f g : WittVector p R →+* A} (h : ∀ x, f (teichmuller p x) = g (teichmuller p x)) :
    f = g := by
  obtain ⟨n, hn⟩ := hn
  ext x
  have a := map_dvd f (dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n)
  have b := map_dvd g (dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n)
  rw [map_pow, map_natCast, pow_succ, hn, zero_mul, zero_dvd_iff,
    map_sub, sub_eq_zero, map_sum] at a b
  simp only [map_mul, map_pow, map_natCast, h] at a b
  exact a.trans b.symm

/-- Existence/uniqueness in terms of the map on Teichmüller representatives. -/
public lemma witt_lift (q : A →+* B) (hq : Function.Surjective q)
    (hn : IsNilpotent (RingHom.ker q)) (hp : (p : B) = 0) (u : R →+* B) :
    ∃! f : WittVector p R →+* A, ∀ x, q (f (teichmuller p x)) = u x := by
  obtain ⟨n, hn⟩ := hn
  obtain ⟨g, hg⟩ := descGhost q hq hn hp
  let i := (iterateFrobeniusEquiv R p n).symm
  have hi (x : R) : i x ^ p ^ n = x :=
    (iterateFrobeniusEquiv R p n).apply_symm_apply x
  have hn' : (p : A) ^ n = 0 := by
    have a : (p : A) ∈ RingHom.ker q := RingHom.mem_ker.mpr (by rw [map_natCast, hp])
    simpa [hn, Ideal.zero_eq_bot] using Ideal.pow_mem_pow a n
  refine ⟨g.comp (map (u.comp i.toRingHom)), fun x => ?_, fun f hf => witt_ext ⟨n, hn'⟩ ?_⟩
  · obtain ⟨a, ha⟩ := hq (u (i x))
    rw [RingHom.comp_apply, map_teichmuller]
    change q (g (teichmuller p (u (i x)))) = _
    rw [← ha, hg, map_pow, ha, ← map_pow, hi]
  · intro x
    rw [RingHom.comp_apply, map_teichmuller]
    change _ = g (teichmuller p (u (i x)))
    rw [← hf, hg, ← map_pow, ← map_pow, hi]

public lemma nilp_ker_comp {C : Type} [CommRing C] (f : A →+* B) (g : B →+* C)
    (h : IsNilpotent (RingHom.ker f)) (k : IsNilpotent (RingHom.ker g)) :
    IsNilpotent (RingHom.ker (g.comp f)) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, k⟩ := k
  have e : RingHom.ker (g.comp f) ^ m ≤ RingHom.ker f := by
    change Ideal.comap f (RingHom.ker g) ^ m ≤ Ideal.comap f ⊥
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact (Ideal.pow_right_mono Ideal.map_comap_le _).trans (le_of_eq k)
  refine ⟨m*n, ?_⟩
  rw [pow_mul]
  exact le_bot_iff.mp ((Ideal.pow_right_mono e n).trans (le_of_eq h))

public lemma witt_universal (g : A →+* B) (gs : Function.Surjective g)
    (gn : IsNilpotent (RingHom.ker g)) (gp : (p : B) = 0)
    (u : R →+* B) (f : WittVector p R →+* A) (hf : ∀ x, g (f (teichmuller p x)) = u x)
    {T : Type} [CommRing T] (q : T →+* A) (qs : Function.Surjective q)
    (qn : IsNilpotent (RingHom.ker q)) :
    ∃! h : WittVector p R →+* T, q.comp h = f := by
  obtain ⟨h, hh, hU⟩ := witt_lift (g.comp q) (gs.comp qs) (nilp_ker_comp q g qn gn) gp u
  refine ⟨h,(witt_lift g gs gn gp u).unique hh hf, ?_⟩
  intro i hi
  change q.comp i = f at hi
  subst f
  exact hU i hf

public lemma witt_teich_sub (x : WittVector p R) :
    (p : WittVector p R) ∣ x - teichmuller p (x.coeff 0) := by
  have z : Finset.Iic (0 : ℕ) = {0} := by ext; simp
  simpa [z] using dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x 0

public lemma witt_p_dvd (x : WittVector p R) :
    (p : WittVector p R) ∣ x ↔ x.coeff 0 = 0 := by
  constructor
  · intro h
    change constantCoeff x = _
    simpa using map_dvd constantCoeff h
  · intro h
    simpa [h] using witt_teich_sub x

public lemma witt_regular [IsDomain R] (s : WittVector p R) (hs : s.coeff 0 ≠ 0)
    (m : ℕ) {x : WittVector p R} (h : (p : WittVector p R) ^ m ∣ s * x) :
    (p : WittVector p R) ^ m ∣ x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have z := (witt_p_dvd _).mp ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans h)
    rw [mul_coeff_zero, mul_eq_zero] at z
    obtain ⟨y, rfl⟩ := (witt_p_dvd x).mpr (z.resolve_left hs)
    rw [mul_left_comm, pow_succ', mul_dvd_mul_iff_left (p_nonzero p R)] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih h)

/-- If images of `s` generate ker mod p, they generate up to every level jointly
with p-powers, assuming the target p-regular up to that level. -/
public lemma witt_kernel (f : WittVector p R →+* A)
    (s : WittVector p R) (hs : f s = 0) (n : ℕ)
    (hbase : ∀ x, (p : A) ∣ f x → s.coeff 0 ∣ x.coeff 0)
    (hp : ∀ m < n, ∀ a, (p : A) ^ (m+1) ∣ (p : A) * a → (p : A) ^ m ∣ a)
    {x} (hx : (p : A) ^ n ∣ f x) :
    ∃ b, (p : WittVector p R) ^ n ∣ x - s*b := by
  induction n generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := hbase x ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans hx)
    have hz' : (p : WittVector p R) ∣ x - s * teichmuller p z := by
      rw [witt_p_dvd]
      change constantCoeff (x - s * teichmuller p z) = _
      rw [map_sub, map_mul, sub_eq_zero]
      simpa using hz
    obtain ⟨y, hy⟩ := hz'
    rw [sub_eq_iff_eq_add] at hy
    subst x
    rw [map_add, map_mul, map_mul, map_natCast, hs, zero_mul, add_zero] at hx
    obtain ⟨b, hb⟩ := ih (fun k hk => hp k (by omega)) (hp m (by omega) _ hx)
    refine ⟨p*b + teichmuller p z, ?_⟩
    rw [pow_succ', mul_add, mul_left_comm s, add_sub_add_right_eq_sub, ← mul_sub]
    exact mul_dvd_mul_left _ hb

omit [Fact p.Prime] in
/-- Surjectivity modulo p suffices with p nilpotent. -/
public lemma surj_nilp (f : A →+* B) (hp : IsNilpotent (p : B))
    (h : ∀ b, ∃ a, (p : B) ∣ b - f a) : Function.Surjective f := by
  have claim (n : ℕ) (b : B) : ∃ a, (p : B) ^ n ∣ b - f a := by
    induction n generalizing b with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨x, y, hx⟩ := h b
      obtain ⟨z, hz⟩ := ih y
      refine ⟨x + p*z, ?_⟩
      rw [map_add, map_mul, map_natCast, sub_add_eq_sub_sub, hx, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ hz
  obtain ⟨n, hp⟩ := hp
  intro b
  obtain ⟨a, ha⟩ := claim n b
  rw [hp, zero_dvd_iff, sub_eq_zero] at ha
  exact ⟨a, ha.symm⟩


public lemma witt_formalEtale (f : WittVector p R →+* A)
    (hn : IsNilpotent (p : A))
    (q : B →+* A) (qs : Function.Surjective q) (qn : IsNilpotent (RingHom.ker q)) :
    ∃! h : WittVector p R →+* B, q.comp h = f := by
  let g := Ideal.Quotient.mk (Ideal.span {(p : A)})
  have hp : (p : A ⧸ Ideal.span {(p : A)}) = 0 := by
    rw [← map_natCast g]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have gn : IsNilpotent (RingHom.ker g) := by
    obtain ⟨n, hn⟩ := hn
    refine ⟨n, ?_⟩
    rw [Ideal.mk_ker, Ideal.span_singleton_pow, hn, Ideal.span_singleton_eq_bot.mpr rfl]
    rfl
  have step (x : WittVector p R) : g (f x) = g (f (teichmuller p (x.coeff 0))) := by
    have d := map_dvd (g.comp f) (witt_teich_sub x)
    rwa [map_natCast, hp, zero_dvd_iff, map_sub, sub_eq_zero] at d
  let u : R →+* _ := {
    toFun x := g (f (teichmuller p x))
    map_zero' := by simp
    map_one' := by simp
    map_add' x y := by
      rw [← map_add, ← map_add]
      conv_rhs => rw [step]
      rw [add_coeff_zero, teichmuller_coeff_zero, teichmuller_coeff_zero]
    map_mul' _ _ := by simp [map_mul]
  }
  exact witt_universal g Ideal.Quotient.mk_surjective gn hp u f (fun _ => rfl) q qs qn

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
