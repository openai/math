module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta.Series
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation

/-! # Counting the log lattice and log kernel -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta
open Nat (Primes)
open Common P6.Patch Function CategoryTheory
open PowerSeries
open scoped PowerSeries.WithPiTopology
open Neron.Congruence IsLocalRing

variable {p : Primes} {S : Type} [CommRing S]

open AddSubgroup

section Group
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

lemma index_cut (C : AddSubgroup A) (f : A →+ B) (h : C ⊓ f.ker = ⊥) :
    Nat.card f.ker * (C.map f).relIndex f.range = C.index := by
  rw [← index_comap, comap_map_eq]
  have hmul := relIndex_mul_index (show C ≤ C ⊔ f.ker from le_sup_left)
  rwa [relIndex_sup_left, ← inf_relIndex_right, h, relIndex_bot_left] at hmul

lemma index_onto (f : A →+ B) (hf : Surjective f) : f.ker.index = Nat.card B := by
  rw [index_ker, AddMonoidHom.range_eq_top.mpr hf]
  simp

lemma count_onto (f : A →+ B) (hf : Surjective f) :
    Nat.card A = Nat.card f.ker * Nat.card B := by
  rw [← index_onto f hf, card_mul_index]

lemma pair_step {A' R R' : Type} [AddCommGroup A'] [CommRing R] [CommRing R']
    {a b : ℕ} (h : a * Nat.card A = b * Nat.card R)
    (f : A' →+ A) (g : R' →+* R) (hf : Surjective f) (hg : Surjective g)
    (e : f.ker ≃+ RingHom.ker g) :
    a * Nat.card A' = b * Nat.card R' := by
  let e' : f.ker ≃ g.toAddMonoidHom.ker := e.toEquiv
  rw [count_onto _ hf, count_onto g.toAddMonoidHom hg, Nat.card_congr e', mul_left_comm,
    h, mul_left_comm]

end Group

lemma count_quot [IsDomain S] [IsDiscreteValuationRing S]
    (H : GS S) [H.IsSmooth] (b : Axis H)
    (J : Ideal S) (ht : J ≠ ⊤) (hb : J ≠ ⊥) :
    Nat.card (ResidueField S) * Nat.card (H.pts (S ⧸ J)) =
      Nat.card (H.pts (ResidueField S)) * Nat.card (S ⧸ J) := by
  obtain ⟨x,hx⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨n,(rfl : J = modulus x n)⟩ :=
    IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hb hx
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp [modulus] at ht)
  clear ht hb
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show modulus x 1 = maximalIdeal S by
      simp [modulus, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hx]]
    exact mul_comm _ _
  | succ n hn ih =>
    exact pair_step ih (proj H x n.le_succ) (pi x n.le_succ)
      (proj_surjective _ _ n.le_succ (by omega)) (pi_surjective _ n.le_succ)
      (step _ b x hn)

variable {G : GS ℤ_[p]}

lemma count_residue {k : Type} [Field k] (i : ℤ_[p] →+* k) (e : k ≃+* ZMod p) :
    Nat.card (G.pt i) = Nat.card (G.pt PadicInt.toZMod) := by
  have : Finite k := Finite.of_injective e e.injective
  let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let : TopologicalSpace (ZMod p) := ⊥
  have : DiscreteTopology (ZMod p) := ⟨rfl⟩
  have := Tight.of_discrete k
  have := Tight.of_discrete (ZMod p)
  apply Nat.card_congr
  refine ⟨G.map ↑e (z_ext p _ _), G.map ↑e.symm (z_ext p _ _), fun _ => ?_, fun _ => ?_⟩
  · refine Eq.trans ?_ (G.map_id _)
    apply G.map_map_eq; exact RingHom.ext e.symm_apply_apply
  · refine Eq.trans ?_ (G.map_id _)
    apply G.map_map_eq; exact RingHom.ext e.apply_symm_apply

variable [G.IsSmooth]
variable [IsDomain S] [IsDiscreteValuationRing S] [TopologicalSpace S] [Tight S]
  [FormalBase p S] [Algebra ℤ_[p] S]

lemma good_modulus :
    modulus (p.val : S) 2 ≠ ⊤ ∧ modulus (p.val : S) 2 ≠ ⊥ :=
  ⟨Ideal.span_singleton_eq_top.not.mpr
      (Ideal.pow_mem_of_mem _ (Tight.prime_mem S p) _ (by decide)),
   Ideal.span_singleton_eq_bot.not.mpr
      (pow_ne_zero _ (FormalBase.regular (p := p)).ne_zero)⟩

lemma finite_O : Finite (O (p.val : S) 2) := by
  obtain ⟨x,hx⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨n,h⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (good_modulus (p := p) (S := S)).2 hx
  unfold O
  rw [h, ← Ideal.span_singleton_pow,
    ← (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hx]
  exact Tight.finite_level _ _

lemma count_E (b : Axis G) (k : ResidueField S ≃+* ZMod p) :
    p.val * (E b (A := S)).range.index =
      Nat.card (G.pt PadicInt.toZMod) * Nat.card (O (p.val : S) 2) := by
  have r : (E b).range = (red (over G S) (p.val : S) 2).ker :=
    AddSubgroup.ext fun y => E_red b y
  have hk : Nat.card (ResidueField S) = p.val :=
    (Nat.card_congr k.toEquiv).trans (by rw [Nat.card_eq_fintype_card, ZMod.card])
  have hd : Nat.card ((over G S).pts (ResidueField S)) = Nat.card (G.pt PadicInt.toZMod) :=
    count_residue _ k
  have := FormalBase.complete (p := p) (R := S)
  rw [r, index_onto _ (red_surjective _ _ (by decide))]
  simpa only [hk, hd] using count_quot (over G S) (G.lieBasisOver S b)
    (modulus (p.val : S) 2) good_modulus.1 good_modulus.2

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

omit [IsDomain S] [IsDiscreteValuationRing S] [TopologicalSpace S] [Tight S]
  [FormalBase p S] [Algebra ℤ_[p] S] in
lemma index_small (j : S →+ B) (hj : Injective j) :
    (p.val^2 • j).range.relIndex j.range = Nat.card (O (p.val : S) 2) := by
  let I := modulus (p.val : S) 2
  have e : (p.val^2 • j).range = I.toAddSubgroup.map j := by
    ext y
    change (∃ x, p.val^2 • j x = y) ↔ ∃ x ∈ modulus (p.val : S) 2, j x = y
    simp only [← map_nsmul, nsmul_eq_mul, Nat.cast_pow, modulus, Ideal.mem_span_singleton,
      dvd_def]
    aesop
  rw [e, AddMonoidHom.range_eq_map j, relIndex_map_map_of_injective _ _ hj, relIndex_top_right]
  rfl

theorem volume (b : Axis G) (k : ResidueField S ≃+* ZMod p)
    (j : S →+ B) (hj : Injective j)
    (u : G.pts S ≃+ A) (log : A →+ B)
    (h : ∀ x, log (u (E b x)) = p.val^2 • j x) :
    let L := log.range
    let D := (p.val^2 • j).range
    D ≤ L ∧ D.relIndex j.range ≠ 0 ∧
    p.val * Nat.card log.ker * D.relIndex L =
      Nat.card (G.pt PadicInt.toZMod) * D.relIndex j.range := by
  dsimp only
  rw [index_small j hj]
  have := finite_O (p := p) (S := S)
  let f := u.toAddMonoidHom.comp (E b)
  rw [show p.val^2 • j = log.comp f from (DFunLike.ext _ _ h).symm, AddMonoidHom.range_comp]
  refine ⟨map_le_range .., Nat.card_pos.ne', ?_⟩
  rw [mul_assoc, index_cut _ log ?_, ← count_E b k]
  · rw [show f.range = _ from AddMonoidHom.range_comp u.toAddMonoidHom _]
    congr 1
    exact index_map_equiv _ u
  · apply bot_unique
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    change log (u (E b x)) = 0 at hx
    rw [h, ← map_nsmul, ← map_zero j] at hx
    have := hj hx
    rw [nsmul_eq_mul, Nat.cast_pow, mul_eq_zero] at this
    rw [this.resolve_left (pow_ne_zero _ (FormalBase.regular (p := p)).ne_zero), map_zero]
    exact zero_mem _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta
