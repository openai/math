module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.WC
public import Mathlib.Algebra.Polynomial.Derivative
/-!
# Integration from 0 to p in absolute dagger

The p-*normalized* integral on dagger polynomials takes values in the
ring. We construct by extending a linear functional whose monomial
values belong to ℤ_p. (No p-torsion freeness needed.)
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.Arc

open OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer Polynomial Weak DaggerRing

variable {p : ℕ} {R : Type} [CommRing R]

private lemma bounds (s : Set R) (w : DaggerRing p ℤ) :
    Bound s 0 ((DaggerRing.map p (Int.castRingHom R)) w) := by
  obtain ⟨x,hx,rfl⟩ := exists_series w
  rw [DaggerRing.map,Weak.map_series]
  exact ⟨Int.castRingHom R ∘ x, fun i => Deg.intCast _, fun _ => rfl⟩

private lemma coeff_growth {x : ℕ → R[X]} (h : Growth ⊥ x) :
    ∃ s : Set R, s.Finite ∧ ∀ n i, Deg ⊥ s (n+1) ((x n).coeff i) := by
  obtain ⟨t,ft,ht⟩ := h
  let s := ⋃ z ∈ t, z.coeff '' (z.support : Set ℕ)
  have aux (z : R[X]) (d : ℕ) (hz : Deg ⊥ t d z) (i : ℕ) :
      Deg ⊥ s d (z.coeff i) := by
    induction hz generalizing i with
    | const h =>
        obtain ⟨a,rfl⟩ := Subring.mem_bot.mp h
        rw [← map_intCast (C (R := R)),coeff_C]
        split
        · exact Deg.intCast a
        · exact .zero
    | @step n y z hy _ ih =>
        rw [coeff_mul]
        refine Deg.sum fun j _ => ?_
        by_cases h : y.coeff j.1 = 0
        · rw [h,zero_mul]; exact .zero
        exact Deg.step (Set.mem_iUnion₂.mpr
          ⟨y,hy,j.1,mem_support_iff.mpr h,rfl⟩) (ih _)
    | add _ _ ih jh =>
        rw [coeff_add]
        exact (ih i).add (jh i)
  exact ⟨s,ft.biUnion (fun _ _ => (Finset.finite_toSet _).image _),
    fun n => aux _ _ (ht n)⟩

private lemma extend_moment (wc : WC p R) (w : ℕ → DaggerRing p ℤ) :
    ∃ (j : DaggerRing p ℤ →+* R) (L : DaggerRing p R[X] →+ R),
      ∀ n a, L (unit p _ (monomial n a)) = j (w n) * a := by
  let k := DaggerRing.map p (Int.castRingHom R)
  let f : R[X] →+ DaggerRing p R :=
    .mk' (fun z => z.sum fun i a => k (w i) * unit p R a) (fun _ _ =>
      sum_add_index _ _ _ (by simp) (by simp [mul_add]))
  obtain ⟨g,hg⟩ := Weak.exists_add_extension (p := p) (S := ⊥) f (by
    intro x hx
    obtain ⟨s,fs,hb⟩ := coeff_growth hx
    have hi (i) : Bound s (1+i) (f (x i)) := by
      unfold f
      rw [AddMonoidHom.mk'_apply, Polynomial.sum]
      refine Finset.sum_induction _ _ (fun _ _ => Bound.add) ?_ ?_
      · simpa using Bound.of_deg (p := p) (S := ⊥) (s := s) (d := 1+i) Deg.zero
      · exact fun j _ => ((bounds s (w j)).mul (Bound.of_deg (hb i j))).mono (by omega)
    obtain ⟨_,_,hh⟩ := Bound.exists_sum fs hi
    exact ⟨_,hh⟩)
  let ℓ := wc.lift (.id R)
  refine ⟨ℓ.comp k,ℓ.toAddMonoidHom.comp g,fun n a => ?_⟩
  change ℓ (g (inWeak p ⊥ _)) = _
  rw [hg]
  unfold f
  rw [AddMonoidHom.mk'_apply,sum_monomial_index _ _ (by simp), map_mul]
  simp [ℓ]

/-- Absorb the integration denominator. -/
private lemma weight_dvd (wc : WC p R) (hp : p.Prime) (n : ℕ) :
    (↑(n+1 : ℕ) : R) ∣ (p : R) ^ n := by
  suffices ∀ m : ℕ, 0 < m → m ≤ n+1 → (m : R) ∣ (p : R) ^ n from
    this _ (by omega) le_rfl
  induction n with
  | zero =>
      intro m hm h
      have : m = 1 := by omega
      simp [this]
  | succ n ih =>
      intro m hm h
      by_cases hd : p ∣ m
      · obtain ⟨l,rfl⟩ := hd
        rw [Nat.cast_mul,pow_succ']
        have hl := Nat.pos_of_mul_pos_left hm
        have : l < p*l := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hl
        exact mul_dvd_mul_left _ (ih l hl (by omega))
      have : IsCoprime (p : R) m := by
        simpa using (hp.coprime_iff_not_dvd.mpr hd).isCoprime.map (Int.castRingHom R)
      obtain ⟨a,b,e⟩ := this
      have : IsUnit (b*m) := by
        rw [eq_sub_of_add_eq' e,mul_comm a]
        exact wc.isUnit _
      exact (isUnit_of_mul_isUnit_right this).dvd

lemma primitive_moment (wc : WC p R) (hp : p.Prime) :
    ∃ L : DaggerRing p R[X] →+ R,
      ∀ z : R[X], p * L (unit p _ (derivative z)) = z.eval (p : R) - z.eval 0 := by
  choose w hw using weight_dvd (DaggerRing.wc p ℤ) hp
  obtain ⟨j,L,hL⟩ := extend_moment wc w
  refine ⟨L,fun z => ?_⟩
  induction z using Polynomial.induction_on' with
  | add _ _ ih jh =>
      rw [map_add,map_add,map_add,mul_add,ih,jh,eval_add,eval_add]; ring
  | monomial n a =>
      rw [derivative_monomial,hL,eval_monomial,eval_monomial]
      cases n with
      | zero => simp
      | succ n =>
          have h := congrArg j (hw n)
          rw [map_pow,map_mul,map_natCast,map_natCast] at h
          rw [Nat.succ_sub_one,pow_succ,h, zero_pow (by omega)]
          ring

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.Arc
