module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rill.Residue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Prism.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Z

/-!
A Fourier image counting lemma for the primed estimates.
-/

public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
open Function P6.Rill

namespace Dial
variable {K : Type*} [Field K]
variable {q : ℕ} {I D : Type*}
variable (F : Kˣ → I → D → ZMod q)
variable (mul : ∀ x y i, F (x*y) i = F x i + F y i)
include mul

private def f' : Kˣ →* Multiplicative (I → D → ZMod q) where
  toFun x := Multiplicative.ofAdd (F x)
  map_one' := Multiplicative.toAdd.injective (funext fun i => by simpa using mul 1 1 i)
  map_mul' x y := Multiplicative.toAdd.injective (funext fun i => mul x y i)

private def f : Modulus K q →* Multiplicative (I → D → ZMod q) := QuotientGroup.lift _ (f' F mul) (by
  rintro _ ⟨x, rfl⟩
  rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
  apply Multiplicative.toAdd.injective
  funext i g
  change (q • F x i g) = 0
  simp [nsmul_eq_mul])

variable (ker : ∀ x, (∀ i, F x i = 0) → ∃ y, y^q=x)
include ker

private lemma inj : Injective (f F mul) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨x⟩ h
  exact QuotientGroup.eq_one_iff _ |>.mpr (ker x (congrFun (congrArg Multiplicative.toAdd h)))

private lemma count [NumberField K] (p : Nat.Primes) (a : ℕ) (r : Kˣ) (hr : (r : K) = p.val ^ a)
    (cop : q.Coprime (a * Module.finrank ℚ K))
    (H : Subgroup (Modulus K q)) (le : H ≤ V K q)
    (P : I → (D → ZMod q) → Prop)
    [Fintype I] [∀ i, Finite {y // P i y}]
    (h : ∀ (x:Kˣ), (x : Modulus K q) ∈ H →
      ∀ (k : ℕ) i, P i (F (x*r^k) i)) :
    Nat.card H * q ≤ ∏ i, Nat.card {y // P i y} := by
  let t (g : H × Fin q) :=
    (f F mul ((g.1 : Modulus K q) * (r : Modulus K q) ^ g.2.val)).toAdd
  have ht : Injective t :=
    Multiplicative.toAdd.injective.comp ((inj F mul ker).comp (boost p hr cop le))
  have hp (g : H × Fin q) (i : I) : P i (t g i) := by
    rcases g with ⟨⟨⟨x⟩,hx⟩,k⟩
    exact h x hx k.val i
  suffices Nat.card (H × Fin q) ≤ Nat.card (∀ i, {y // P i y}) by
    simpa [Nat.card_prod, Nat.card_pi] using this
  refine Nat.card_le_card_of_injective (fun g i => ⟨t g i, hp g i⟩)
    (fun _ _ e => ht (funext fun i => congrArg Subtype.val (congrFun e i)))

variable (z : I → D → ZMod q)

/-- All readings in given cyclic groups. -/
private def spins : Subgroup (Modulus K q) where
  carrier := {x | ∀ i, (f F mul x).toAdd i ∈ AddSubgroup.zmultiples (z i)}
  one_mem' := by intro i; rw [map_one]; exact zero_mem _
  mul_mem' hx hy i := by rw [map_mul]; exact add_mem (hx i) (hy i)
  inv_mem' hx i := by rw [map_inv]; exact neg_mem (hx i)

private lemma count_spins [NumberField K] [Fintype I] [NeZero q]
    (p : Nat.Primes) (a : ℕ) (r : Kˣ) (hr : (r : K) = p.val ^ a)
    (cop : q.Coprime (a * Module.finrank ℚ K))
    (H : Subgroup (Modulus K q)) (le : H ≤ V K q)
    (sub : H ≤ spins F mul z) (mem : (r : Modulus K q) ∈ spins F mul z) :
    Nat.card H * q ≤ ∏ i, addOrderOf (z i) := by
  have (i : I) : Finite {x // x ∈ AddSubgroup.zmultiples (z i)} := by
    apply Nat.finite_of_card_ne_zero
    rw [Nat.card_zmultiples]
    have h : addOrderOf (z i) ∣ q := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      ext
      simp [nsmul_eq_mul]
    exact ne_zero_of_dvd_ne_zero (NeZero.ne q) h
  apply (count F mul ker p a r hr cop H le (fun i x => x ∈ AddSubgroup.zmultiples (z i)) ?_).trans
  · exact le_of_eq (Finset.prod_congr rfl fun _ _ => Nat.card_zmultiples _)
  · intro x hx k
    change (↑x * (r : Modulus K q)^k) ∈ spins F mul z
    exact mul_mem (sub hx) (pow_mem mem _)

end Dial

namespace Dial

open NumberField Subgroup

private lemma friction {A : Type*} [CommGroup A] (H T : Subgroup A) [Finite T]
    (p k : ℕ) (hi : (H ⊔ T).index ≠ 0)
    (h : (H ⊔ T).index.factorization p ≤ k) :
    H.index ≠ 0 ∧ H.index.factorization p ≤ (Nat.card T).factorization p + k := by
  rw [← relIndex_mul_index (show H ≤ H ⊔ T from le_sup_left), relIndex_sup_left]
  have d := relIndex_dvd_card H T
  have e := ne_zero_of_dvd_ne_zero Nat.card_pos.ne' d
  rw [Nat.factorization_mul e hi, Finsupp.add_apply]
  exact ⟨mul_ne_zero e hi,
    Nat.add_le_add ((Nat.factorization_le_iff_dvd e Nat.card_pos.ne').mpr d p) h⟩

open Common Glass Brand
variable (p : Nat.Primes)

private abbrev hub := closure (Set.range (u p))
private def h :=
  (Units.torsionOrder (K p)).factorization p.val +
    (classNumber (K p)).factorization p.val

private lemma indexH (hp : p.val ≠ 2) :
    (hub p).index ≠ 0 ∧ (hub p).index.factorization p.val ≤ h p := by
  apply friction
  · rw [Glass.index]
    exact mul_ne_zero (by positivity) (classNumber_ne_zero _)
  rw [Glass.index, Nat.factorization_mul (by positivity) (classNumber_ne_zero _),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hp, smul_zero, zero_add]

private lemma rankP (hp : p.val ≠ 2) : period p = Units.rank (K p) + 1 := by
  rw [period_odd p hp, ← Glass.finrank, Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank,
    Nat.sub_add_cancel Module.finrank_pos]

private def r : (K p)ˣ := ∏ a, βa p a
private lemma val_r : (r p : K p) = p.val ^ 2 := by
  change (Units.coeHom _) (∏ a, βa p a) = _
  rw [map_prod]
  exact prod_βa p

private lemma cop (hp : p.val ≠ 2) (n : ℕ) :
    Nat.Coprime (p.val ^ n) (2 * Module.finrank ℚ (K p)) := by
  rw [Glass.finrank]
  exact (((Nat.coprime_primes p.prop Nat.prime_two).mpr hp).mul_right
    (by rw [Nat.coprime_self_sub_right p.prop.pos]; simp)).pow_left _

private lemma hub_size (hp : p.val ≠ 2) {n : ℕ} (hn : h p ≤ n) :
    (p.val ^ n) ^ period p ≤
    p.val ^ h p * (Nat.card ((hub p).map (ray _ (p.val ^ n))) * p.val ^ n) := by
  obtain ⟨hi,hb⟩ := indexH p hp
  have ht := hn
  unfold h at ht
  rw [rankP p hp, pow_succ, ← mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  rw [← pow_mul, mul_comm (p.val ^ h p)]
  have img := card_image _ p (hub p) hi (hb.trans hn) (by omega)
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p.prop.pos hb))
  rw [img]
  exact Nat.pow_le_pow_right p.prop.pos (Nat.le_add_right ..)

private lemma space_size (hp : p.val ≠ 2) {n : ℕ} (hn : h p ≤ n) :
    Nat.card (V (K p) (p.val ^ n)) * p.val ^ n =
      (p.val ^ n) ^ period p * p.val ^ h p := by
  unfold h at *
  rw [card_V_pow _ p n (by omega) (by omega), rankP p hp, pow_succ, ← pow_mul,
    ← pow_add, ← pow_add, ← pow_add]
  congr 1
  omega

private lemma from_orbit {q : ℕ} (J : Subgroup (Modulus (K p) q))
    (m : ∀ a, (βa p a : Modulus _ q) ∈ J) :
    (hub p).map (ray _ q) ≤ J ∧ (r p : Modulus _ q) ∈ J := by
  constructor
  · rw [hub, map_le_iff_le_comap, closure_le]
    rintro _ ⟨a,rfl⟩
    have e : rise (K p) (u p a) = βa p a / βa p 1 := by
      rw [βa_one]
      apply Units.ext
      rw [Units.val_div_eq_div_val]
      exact val_u p a
    change ray _ q (u p a) ∈ J
    rw [ray, MonoidHom.comp_apply, e, map_div]
    exact J.div_mem (m a) (m 1)
  · change QuotientGroup.mk' _ (∏ a, βa p a) ∈ J
    rw [map_prod]
    exact prod_mem fun a _ => m a

open scoped LocalNorm

private lemma local_r {q : ℕ} (x : (K p)ˣ) (hx : (x : Modulus _ q) ∈ V (K p) q)
    (a : ℕ) (l : Nat.Primes) (hl : l ≠ p) (j : K p →+* AlgebraicClosure ℚ_[l]) :
    ∃ y : (K p)ˣ, ‖j ↑(x * r p ^ a)‖ = ‖j y‖ ^ q := by
  obtain ⟨y,hy⟩ := mem_V_norm j hx
  have e : ‖(p.val : AlgebraicClosure ℚ_[l])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] (AlgebraicClosure ℚ_[l])), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff, Nat.coprime_primes l.prop p.prop]
    exact fun h => hl (Subtype.ext h)
  exact ⟨y, by rw [Units.val_mul, Units.val_pow_eq_pow_val, val_r, map_mul,
    map_pow, map_pow, map_natCast, norm_mul, norm_pow, norm_pow,
    e, one_pow, one_pow, mul_one, hy]⟩

open Prism

theorem primed {p : Nat.Primes} (hp : p.val ≠ 2) : Primed (p:=p) z := by
  obtain ⟨n,hn⟩ : ∃ n, h p < n := exists_gt _
  refine ⟨h p,n,hn,?_,?_⟩
  · apply (hub_size p hp hn.le).trans
    refine Nat.mul_le_mul_left _ ?_
    have hb := from_orbit p (spins (F hp n) (F_mul hp n) (fun i => PadicInt.toZModPow n ∘ z i))
      (F_mem_beta hp n)
    refine count_spins (F hp n) (F_mul hp n) (F_kernel hp n) _ p _ _ (val_r p) (cop p hp n)
      _ ?_ hb.1 hb.2
    exact (map_le_range ..).trans (ray_le ..)
  · rw [← space_size p hp hn.le]
    intro b
    let := b
    exact count (F hp n) (F_mul hp n) (F_kernel hp n) p _ _ (val_r p) (cop p hp n)
      _ le_rfl (fun i => Beats i n) (fun x hx k i => F_rel hp n _ i (local_r p x hx k))

end Dial

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
