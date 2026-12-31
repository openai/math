module

public import OAI.NumberTheory.Langlands.CFT.World
import OAI.NumberTheory.Langlands.CFT.World.Tower
import OAI.NumberTheory.Langlands.LocalFieldArch

/-! Archimedean seeds: both degree and H² have size one or two. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Function

namespace World

variable {W : World} {K L K' L' : W.Obj}

private theorem inverse (i : Emb K K') (hi : i.degree = 1) :
    ∃ i' : Emb K' K, i'.comp i = .id K := by
  let e := RingEquiv.ofBijective i.hom
    ⟨i.hom.injective, (RingHom.degree_eq_one_iff).mp hi⟩
  have he : e.symm.toRingHom.comp i.hom = .id _ :=
    RingHom.ext fun x => e.symm_apply_apply x
  exact ⟨⟨e.symm.toRingHom, W.over i.valid (by rw [he]; exact W.valid_id _)⟩, Emb.ext he⟩

theorem System.res_injective_of_one {A : System W} (hb : A.Bound)
    {f : Emb K L} (hf : f.IsGalois) {g : Emb K' L'} (hg : g.IsGalois)
    (i : Emb K K') (j : Emb L L') (sq : j.comp f = g.comp i)
    (hi : i.degree = 1) : Injective (A.res hf g i j sq) := by
  obtain ⟨i', hi'⟩ := inverse i hi
  obtain ⟨N, u, k, _, hu, hk, -⟩ := common (g.comp i) f
  have sq' : k.comp g = u.comp i' := by
    apply Emb.ext
    have he : (k.comp g).comp i = (u.comp i').comp i := by
      rw [Emb.comp_assoc, hk, Emb.comp_assoc, hi', Emb.comp_id]
    ext x
    obtain ⟨x, rfl⟩ := RingHom.degree_eq_one_iff.mp hi x
    exact DFunLike.congr_fun (congrArg Emb.hom he) x
  have h (a : Emb K K) (ha : a = .id K) (e) :
      Injective (A.res hf u a (k.comp j) e) := by
    subst a
    exact A.infl_injective _ e hf hu (hb _ (Emb.tower hu _ _ e))
  intro x y hxy
  have hxy' := congrArg (A.res hg u i' k sq') hxy
  rw [A.res_res, A.res_res] at hxy'
  exact h _ hi' _ hxy'

end World

namespace Local

open Analysis.Langlands Langlands

section Small

variable {A : Type} [Group A]

private theorem order_injective (hc : Nat.card A ∣ 2) :
    Injective (orderOf : A → ℕ) := by
  have hm : Nat.card A ≠ 0 := ne_zero_of_dvd_ne_zero (by decide) hc
  have := Nat.finite_of_card_ne_zero hm
  intro x y h
  by_cases hx : x = 1
  · rw [hx, orderOf_one] at h
    exact hx.trans (orderOf_eq_one_iff.mp h.symm).symm
  have hy : y ≠ 1 := by rwa [ne_eq, ← orderOf_eq_one_iff.not, ← h, orderOf_eq_one_iff]
  by_contra hxy
  classical
  have hle : ({1, x, y} : Finset A).card ≤ Nat.card A := by
    let := Fintype.ofFinite A
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have h' := hle.trans (Nat.le_of_dvd (by decide) hc)
  simp [Ne.symm hx, Ne.symm hy, hxy] at h'

theorem order_zpow_eq {B : Type} [Group B] {x : A} {y : B} (h : orderOf x = orderOf y) (k : ℤ) :
    orderOf (x ^ k) = orderOf (y ^ k) := by
  have he (n : ℕ) : orderOf (x ^ k) ∣ n ↔ orderOf (y ^ k) ∣ n := by
    simp only [orderOf_dvd_iff_pow_eq_one]
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
      ← orderOf_dvd_iff_zpow_eq_one, h, orderOf_dvd_iff_zpow_eq_one]
  exact Nat.dvd_antisymm ((he _).mpr dvd_rfl) ((he _).mp dvd_rfl)

end Small

variable {K L : Type}
  [NontriviallyNormedField K] [LocalFld K]
  [NontriviallyNormedField L] [LocalFld L]
  {f : K →+* L}

theorem arch_degree_dvd [IsArch K] (cf : Continuous f) : f.degree ∣ 2 := by
  have := (f.isArch_iff cf).mp inferInstance
  have h : absDegree K * f.degree = absDegree L := by
    let := normedAlgebraOfIsometry f (f.isometry_of_continuous_local cf)
    exact absDegree_mul_finrank K L
  apply dvd_trans (dvd_of_mul_left_eq _ h)
  rcases absDegree_arch L with he | he <;> simp [he]

theorem arch_unique [IsArch K] (hb : system.Bound) (cf : Continuous f) (hf : f.IsGalois) :
    Injective (orderOf : Br f → ℕ) :=
  order_injective <| (br_bound hb cf hf).trans (by
    rw [hf.card_gal (f.finite_of_continuous_local cf)]
    exact arch_degree_dvd cf)

theorem arch_exists [IsArch K] (hpw : PowerLaw) (cf : Continuous f) (hf : f.IsGalois) :
    ∃ y : Br f, orderOf y = orderOf (mfrac f.degree) := by
  have fin := f.finite_of_continuous_local cf
  rw [order_mfrac fin.degree_pos.ne']
  rcases (Nat.dvd_prime Nat.prime_two).mp (arch_degree_dvd cf) with he | he
  · exact ⟨1, by rw [he, orderOf_one]⟩
  have hp : f.degree.Prime := he.symm ▸ Nat.prime_two
  have : Fact f.degree.Prime := ⟨hp⟩
  have := fin.gal
  let := Fintype.ofFinite f.Gal
  have := isCyclic_of_prime_card (hf.card_gal fin)
  have h : Nat.card (Br f) = f.degree :=
    (unitNormPair hf fin).card.trans (prime_index hpw cf hf hp)
  have := isCyclic_of_prime_card h
  obtain ⟨y, hy⟩ := IsCyclic.exists_generator (α := Br f)
  exact ⟨y, (orderOf_eq_card_of_forall_mem_zpowers hy).trans h⟩

open World

theorem arch_scale (hb : system.Bound)
    {A B A' B' : world.Obj} [IsArch (world.F A)]
    {u : Emb A B} (hu : u.IsGalois) {v : Emb A' B'} (hv : v.IsGalois)
    (i : Emb A A') (j : Emb B B') (sq : j.comp u = v.comp i)
    {y : system.H u} {x : Multiplicative QZ} (hy : orderOf y = orderOf x) :
    orderOf (system.res hu v i j sq y) = orderOf (x ^ i.degree) := by
  rcases (Nat.dvd_prime Nat.prime_two).mp
    (show i.degree ∣ 2 from arch_degree_dvd (f := i.hom) i.valid) with hi | hi
  · rw [orderOf_injective _ (System.res_injective_of_one hb hu hv i j sq hi), hy, hi, pow_one]
  have h : v.degree = 1 := by
    have hc : (v.comp i).degree ∣ 2 :=
      arch_degree_dvd (f := (v.comp i).hom) (v.comp i).valid
    rw [Emb.degree_comp, hi] at hc
    have := Nat.le_of_dvd (by decide) hc
    have := v.degree_pos
    omega
  have hx : x ^ 2 = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← hy]
    exact (orderOf_dvd_natCard y).trans <| (hb u hu).dvd.trans (by
      rw [u.card hu]; exact arch_degree_dvd (f := u.hom) u.valid)
  rw [hi, hx, orderOf_one, ← Nat.dvd_one]
  refine (orderOf_dvd_natCard _).trans ((hb v hv).dvd.trans ?_)
  rw [v.card hv, h]

end Local
end OAI.NumberTheory.Langlands.CFT
