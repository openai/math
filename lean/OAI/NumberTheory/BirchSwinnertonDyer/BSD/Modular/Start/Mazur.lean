module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.H.BadAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.HeckeAPI

/-!
# A Mazur-style level lowering statement

Apply the weak geometric statement after a Weyl translate at an auxiliary
spherical prime ℓ to get control modulo old of the Hecke operator at ℓ:
there the integral SL₂ translates are indistinguishable, so we get (ℓ+1)
times the Weyl translate.

By bigness and density we can choose ℓ with ℓ+1 ≡ 0 but nonzero residual
trace. This forces the desired vector to be old, by induction on p-depth.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace Start

open Auto Common B Filter Topology

variable {p q : Nat.Primes} (X : Start p)

private theorem minus_trace :
    ∃ g, (X.r g).det = -1 ∧ X.r.tr g ≠ 0 := by
  by_contra! he
  have eqd (g : Gℚ) (hg : (X.r g).det = 1) : X.r g 0 0 = X.r g 1 1 := by
    have h := he (qbarConj * g) (by
      rw [map_mul, Matrix.det_mul, hg, X.conj]
      simp [signMat, Matrix.det_fin_two])
    rw [GRep.tr, map_mul, X.conj, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply] at h
    simpa [signMat, Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using h
  obtain ⟨x,y,hx,hy,h⟩ := X.big
  have eq := eqd (x*y) (by rw [map_mul, Matrix.det_mul, hx, hy, mul_one])
  rw [map_mul] at eq
  have comm : X.r x * X.r y = X.r y * X.r x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, eqd _ hx, eqd _ hy] at eq ⊢
    · linear_combination eq
    · ring
    · ring
    · linear_combination -eq
  simp [comm] at h

theorem frequent_minus : ∃ᶠ l : Nat.Primes in cofinite,
    p.val ∣ l.val + 1 ∧ X.r.tr (Frob l) ≠ 0 := by
  obtain ⟨g,hd,ht⟩ := X.minus_trace
  have h : ∀ᶠ u in 𝓝 g, X.r g = X.r u :=
    (X.r.continuous.tendsto g).eventually (mem_nhds_discrete.mpr rfl)
  apply ((frequent_frob h).and_eventually (eventually_cofinite_ne p)).mono
  rintro l ⟨⟨u,hu⟩,hne⟩
  symm at hu
  refine ⟨?_, by rwa [← X.r.tr_conj u, GRep.tr, hu]⟩
  rw [← hu, X.cyclo, map_mul, map_inv, map_mul,
    mul_comm (cyc ℚ p u), mul_inv_cancel_right, cyc_Frob hne, map_natCast] at hd
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, hd, Nat.cast_one, neg_add_cancel]

/-- Invertibility of t(g) on additive quotients. -/
theorem of_t_mem (S : AddSubgroup X.H) {g} (hg : X.r.tr g ≠ 0)
    (hS : ∀ x ∈ S, X.t g x ∈ S) {x} (hx : X.t g x ∈ S) : x ∈ S := by
  let k := (X.r.tr g).val
  have unit : IsUnit (k : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
    rw [← red_eq_zero, map_natCast, ZMod.natCast_zmod_val]
    exact hg
  let D := X.t g - (k : AddMonoid.End X.H)
  obtain ⟨n,hn⟩ := X.t_nil g x
  have eq (x) : D x = X.t g x - k • x := by
    unfold D
    rw [← nsmul_one]
    rfl
  change (D ^ n) x = 0 at hn
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hn
    change x = 0 at hn
    exact hn ▸ S.zero_mem
  | succ n ih =>
    rw [pow_succ, Auto.end_mul_apply] at hn
    have d := ih (x := D x) (by
      rw [eq, map_sub, map_nsmul]
      exact S.sub_mem (hS _ hx) (S.nsmul_mem hx _)) hn
    have hm : (k : ℤ_[p]) • x ∈ S := by
      rw [Nat.cast_smul_eq_nsmul, ← sub_sub_self (X.t g x) (k • x)]
      exact S.sub_mem hx (by rwa [← eq])
    have hh := X.smul_mem S ↑(unit.unit⁻¹) hm
    rwa [← mul_smul, IsUnit.val_inv_mul, one_smul] at hh

private theorem old_of_diff {l : Nat.Primes} (hp : l ≠ p) (hl : l ≠ q)
    (hd : p.val ∣ l.val + 1) (ht : X.r.tr (Frob l) ≠ 0)
    {y : X.H} (hy : FixedAt l ⊤ y)
    (he : ∀ g : GL2 ℤ_[l], g.det = 1 →
      OldAt q (hereK l g • (weyl l • y) - weyl l • y)) :
    OldAt q y := by
  obtain ⟨n,hn⟩ := X.primary y
  induction n generalizing y with
  | zero =>
    rw [pow_zero, one_smul] at hn
    exact hn ▸ .zero
  | succ n ih =>
    have hy' : OldAt q (p.val • y) := by
      refine ih (hy.smul _) (fun g hg => ?_) (by rwa [← mul_smul, ← pow_succ])
      rw [smul_comm (weyl l), smul_comm (hereK l g), ← smul_sub]
      exact (he g hg).smul _
    apply X.of_t_mem (oldSpace X.H ℤ q).toAddSubgroup ht
    · apply X.t_mem
      intro g x hx
      exact OldAt.smul hx g
    change OldAt q (X.t (Frob l) y)
    rw [X.t_frob hp hy, ← hy.trK_weyl_eq]
    let v := weyl l • y
    have hv : FixedAt l (iw l) v := (hy.mono le_top).weyl
    have hav : OldAt q ((l.val + 1) • v) := by
      obtain ⟨k,hk⟩ := hd
      unfold v
      rw [hk, mul_comm p.val, mul_smul, smul_comm p.val]
      exact (hy'.away (weyl_ne hl.symm)).smul _
    have hs : OldAt q (∑ i, ((unip l i * hereK l GL2.swap) • v - v)) := by
      apply OldAt.sum
      intro i _
      let d := GL2.diag (R := ℤ_[l]) (-1) 1
      have hdv := hv d (by simp [mem_iw,d])
      rw [unip, ← map_mul]
      convert he (GL2.upper (i.val : ℤ_[l]) * GL2.swap * d) (by simp [d]) using 2
      rw [map_mul (hereK l) _ d, mul_smul, hdv]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card] at hs
    rw [add_smul, one_smul] at hav
    change OldAt q (trK l v)
    rw [trK_apply]
    convert hs.add hav using 1
    abel

private theorem fast_translate (q : Nat.Primes) (g : G) (x : X.H) :
    fast q (g • x) = g • fast q x := by
  rw [fast_apply, fast_apply, smul_comm _ g, smul_comm (_ ^ _) g, smul_sub]

/-- Mazur's principle form: on Iwahori-level inertia invariants,
an explicit polynomial operator lands in the old space. -/
theorem mazur (hne : q ≠ p) {τ : Gq q} (ht : IsTameGen τ) {x : X.H}
    (hx : FixedAt q (iw q) x) (he : loc q τ • x = x) :
    OldAt q (fast q (fast q x)) := by
  obtain ⟨l,⟨⟨⟨hd,tr⟩,hp⟩,hl⟩,hy⟩ :=
    (((X.frequent_minus.and_eventually (eventually_cofinite_ne p)).and_eventually
      (eventually_cofinite_ne q)).and_eventually (fast q (fast q x)).smooth.eventually).exists
  apply X.old_of_diff hp hl hd tr hy
  intro g hg
  simp only [← X.fast_translate, ← map_sub]
  exact H.mazur_diff hne ht (hx.away (weyl_ne hl.symm)) (by rw [smul_comm, he]) hl hg

end Start
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
