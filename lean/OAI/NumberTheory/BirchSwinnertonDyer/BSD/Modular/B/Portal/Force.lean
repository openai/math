module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Criterion

/-!
# Forcing an eigenpacket
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)


variable {p : Primes} {R T V : Type} [CommRing T] [Algebra ℤ_[p] T]
    [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup V] [Module ℤ_[p] V]
    {Q : Finset Primes} {m : ℕ}

namespace Portal

open Function

def scale (p : Primes) (q b N d : ℕ) :=
  threshold (q+2) (10*(b*Stage.penalty q d))
    (Stage.penalty q d * p.val) (Stage.bound q b N) + 1

def cost (p : Primes) (q b N d : ℕ) := Stage.penalty q d * scale p q b N d

lemma cost_pos (p : Primes) (q b N d : ℕ) : 0 < cost p q b N d :=
  Nat.mul_pos (Stage.penalty_pos ..) (Nat.succ_pos _)

variable {kR : Residue p R} (hr : kR.Local) (P : Plan kR) (ev : R →ₐ[ℤ_[p]] ℤ_[p])

include hr in
private lemma eval (i : ℕ) (x) (hx : x ∈ P.w (10*i)) :
    (p : ℤ_[p])^i ∣ ev x := by
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  have le : Ideal.map ev kR.ker ≤ Ideal.span {(p : ℤ_[p])} := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap,Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd,
      ← red_eq_zero]
    exact (hr.map ev (Algebra.ofId ..) y).trans hy
  apply Ideal.pow_right_mono le
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (P.le_pow i hx)

private lemma adjust {W : Type} [AddCommGroup W] (L : AddSubgroup W)
    (r : ℕ) {x} (hx : x ∈ L) (hne : p.val^r • x ≠ 0) (he : p.val^m • x = 0) :
    ∃ y ∈ L, p.val^r • y ≠ 0 ∧ p.val^(r+1) • y = 0 := by
  induction m generalizing x with
  | zero => simp only [pow_zero,one_smul] at he; simp [he] at hne
  | succ m ih =>
    by_cases h : p.val^(r+1) • x = 0
    · exact ⟨_,hx,hne,h⟩
    rw [pow_succ,mul_nsmul'] at he h
    exact ih (L.nsmul_mem hx p.val) h he

variable {H : AddSubgroup V} {a : Deck p m Q → AddMonoid.End V}
    {t : Gℚ → AddMonoid.End V} {e : Gℚ → ZMod p} {b N d : ℕ}
    {f : AddMonoid.End V} {k : Residue p T} {τ : Gℚ → T}
    (h : Portal H a t e b N d f k τ) {q : ℕ} (hq : Q.card = q)
    (π : R →ₐ[ℤ_[p]] T) (onto : Surjective π) {r : ℕ}

include h hr hq onto in
private lemma eigen (C : Cover P.w (q+2)) (full : C.Full)
    (hm : cost p q b N d * (r+1) ≤ m) :
    ∃ x ∈ H.map f, Shallow p a (cost p q b N d * (r+1)) x ∧
      addOrderOf x = p.val^(r+1) ∧ ∀ z ∈ RingHom.ker ev, h.s (π z) x = 0 := by
  rw [cost,mul_assoc] at hm ⊢
  let n := scale p q b N d * (r+1)
  have _ := h.finite
  obtain ⟨L,l,sh,st,grow,small⟩ := h.toStage.piece
    (by rw [Nat.card_eq_fintype_card,Fintype.card_coe];exact hq)
    h.deck h.tv h.lit (show 0 < n by unfold n scale; positivity) hm
  let := h.scalars l st π
  have : Finite L := Finite.of_injective _ (AddSubgroup.inclusion_injective (l.trans h.le))
  have nil (x : L) : x ∈ kernelOf L (P.w (10*(b*Stage.penalty q d)*n)) := by
    intro z hz
    refine Subtype.ext (h.nil (l x.prop) (sh x.prop) (π z) ?_)
    rw [mul_assoc,mul_assoc] at hz
    have le : Ideal.map π kR.ker ≤ k.ker := Ideal.map_le_iff_le_comap.mpr
      (fun _ hx => (hr.map π k _).trans hx)
    apply Ideal.pow_right_mono le
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (P.le_pow _ hz)
  have soc : Nat.card (kernelOf L (P.w 1)) ≤ Stage.bound q b N := by
    rw [P.one]
    have : Finite ↥(L ⊓ B.fiber t e) := Finite.of_injective _
      (AddSubgroup.inclusion_injective inf_le_left)
    have fib (x : kernelOf L kR.ker) : Fiber t e x.val.val := by
      apply h.fiber (l x.val.prop)
      intro y hy
      obtain ⟨z,rfl⟩ := onto y
      exact congrArg Subtype.val (x.prop z ((hr.map π k z).symm.trans hy))
    exact (Nat.card_le_card_of_injective (fun x => ⟨_, x.val.prop,fib x⟩)
      (fun x y e => by rw [Subtype.ext_iff] at e; exact Subtype.ext (Subtype.ext e))).trans small
  have u z : z ∈ P.w 1 ∨ IsUnit z := by rw [P.one]; exact or_iff_not_imp_left.mpr fun hz => hr hz
  obtain ⟨x,hx,hne⟩ := C.force full u ev.toRingHom (eval hr P ev) nil grow soc
    (r := r) (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _))
  obtain ⟨y,hy,ne,zero⟩ := adjust _ r hx hne
    (Subtype.ext (h.killed _ ((l.trans h.le) x.prop)))
  exact ⟨y,l y.prop,sh y.prop,
    addOrderOf_eq_prime_pow (fun e => ne (Subtype.ext e)) (congrArg Subtype.val zero),
    fun z hz => congrArg Subtype.val (hy z hz)⟩

include h hr hq onto

/-- Force an eigenpacket agreeing with the evaluation after reduction. -/
theorem force (C : Cover P.w (q+2)) (full : C.Full) (pos : 0 < r)
    (hm : cost p q b N d * r ≤ m) :
    ∃ x ∈ H, Shallow p a (cost p q b N d * r) x ∧ addOrderOf x = p.val^r ∧
      ∃ j : T →ₐ[ℤ_[p]] Mini p r,
        (∀ z, j (π z) = algebraMap ℤ_[p] _ (ev z)) ∧
        ∀ g, Mini.Act (j (τ g)) x (t g x) := by
  obtain ⟨x,hx,sh,ord,ann⟩ : ∃ x ∈ H.map f, Shallow p a (cost p q b N d * r) x ∧
      addOrderOf x = p.val^r ∧ ∀ z ∈ RingHom.ker ev, h.s (π z) x = 0 := by
    cases r with
    | zero => omega
    | succ _ => exact eigen hr P ev h hq π onto C full hm
  let w : R →ₐ[ℤ_[p]] Mini p r := (Algebra.ofId ..).comp ev
  have act z : Mini.Act (w z) x (h.s (π z) x) := by
    have e := ann (z - algebraMap ℤ_[p] R (ev z)) (by simp)
    rw [map_sub,AlgHom.commutes,h.s_sub hx,h.s_base hx,sub_eq_zero] at e
    rw [e]
    exact Mini.Act.of_map (by rw [← ord,addOrderOf_nsmul_eq_zero]) _
  have le : RingHom.ker π ≤ RingHom.ker w := by
    intro z (hz : π z = 0)
    have u := act z
    rw [hz,h.s_zero hx] at u
    exact u.faithful ord
  refine ⟨x,h.le hx,sh,ord,π.liftOfSurjective onto w le,π.liftOfSurjective_apply onto w le,fun g => ?_⟩
  obtain ⟨z,hz⟩ := onto (τ g)
  rw [← h.s_tr hx g,← hz,AlgHom.liftOfSurjective_apply]
  exact act _

end Portal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
