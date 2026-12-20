module

public import OAI.NumberTheory.BSD.C02.Tape.Run
public import OAI.NumberTheory.BSD.C02.Entropy.Pages
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.BSD.C02.Entropy.BookOps

/-!
# Matrix expansion in an integral basis

Expansion is additive and multiplicative for tables over number fields,
and preserves the exponential bound, giving the basic action laws.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open Filter RankCircuits Classical

variable {K F : NF}

namespace NF

private lemma arch (K : NF) :
    ∃ σ : K.Gal → ℂ ≃+* ℂ, ∀ g (x : K), σ g x = g x := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  choose σ hσ using fun g : K.Gal =>
    EC.extend_pair K.field.val.toRingHom (K.field.val.comp g.toAlgHom).toRingHom
  exact ⟨σ, hσ⟩

private lemma extract {σ : K.Gal → ℂ ≃+* ℂ}
    (hσ : ∀ g (x : K), σ g x = g x) (a : K.Ix → ℤ) {x : ℂ}
    (hx : ∑ i, (a i : ℂ) * K.ib i = x) (j : K.Ix) :
    (a j : ℂ) = ∑ g, σ g x * σ g (K.ib.traceDual j) := by
  have mat (i : K.Ix) :
      ∑ g, σ g (K.ib i) * σ g (K.ib.traceDual j) = if i = j then 1 else 0 := by
    have h := (trace_eq_sum_automorphisms (K := ℚ) (K.ib i * K.ib.traceDual j)).symm
    rw [K.ib.trace_mul_traceDual i j] at h
    simpa only [map_sum, map_mul, apply_ite, map_zero, map_one, hσ] using!
      congrArg K.field.val h
  rw [← hx]
  simp only [map_sum, map_mul, map_intCast, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, mat]
  simp

lemma unique_expn (a b : K.Ix → ℤ)
    (h : ∑ i, (a i : ℂ) * K.ib i = ∑ i, (b i : ℂ) * K.ib i) (j : K.Ix) :
    a j = b j := by
  obtain ⟨_, hσ⟩ := arch K
  exact Int.cast_injective (α := ℂ) ((extract hσ a h j).trans (extract hσ b rfl j).symm)

private lemma expansion_bound (K F : NF) :
    ∃ c : ℝ, ∀ R : ℝ, 0 ≤ R → ∀ x : ℂ, (∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ R) →
      ∀ l : F.Ix, ∀ a : K.Ix → ℤ, ∑ i, (a i : ℂ) * K.ib i = x * F.ib l →
        ∀ j, |(a j : ℝ)| ≤ R * c := by
  obtain ⟨σ, hσ⟩ := arch K
  let v (i : F.Ix × K.Ix) := ∑ g, ‖σ g (F.ib i.1)‖ * ‖σ g (K.ib.traceDual i.2)‖
  obtain ⟨c,hc⟩ := (Set.finite_range v).bddAbove
  refine ⟨c, fun R hR x hx l a h j => ?_⟩
  calc
    _ = ‖(a j : ℂ)‖ := by simp
    _ ≤ R * v (l,j) := by
      unfold v
      rw [extract hσ a h j, Finset.mul_sum]
      apply norm_sum_le_of_le
      intro g _
      rw [map_mul, norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hx _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hc (Set.mem_range_self _)) hR

end NF

variable {s : Scale} {X Y Z : Coord s}

namespace Tbl

lemma Price.small_expand {a : Tbl X Y ℂ} {u : ℝ} (ha : a.Price K u) (h : F ≤ K) :
    (a.expand K F).Small u := by
  obtain ⟨c,hc⟩ := NF.expansion_bound K F
  intro ε hε
  have he := half_pos hε
  filter_upwards [expand_spec h ha.intg, ha.bound _ he, eventually_const_exp c he]
    with n hex hb hn
  rintro ⟨i,j⟩ ⟨k,l⟩
  apply (hc _ (Real.exp_pos _).le _ (hb i k) l _ (hex i k l) j).trans
  apply (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  cash

lemma expand_congr (K F : NF) {a b : Tbl X Y ℂ} (h : ∀ᶠ n in divF, a n = b n) :
    ∀ᶠ n in divF, a.expand K F n = b.expand K F n :=
  h.mono fun _ he => by simp [expand, he]

lemma expand_eq (h : F ≤ K) {a : Tbl X Y ℂ} (ha : a.Intg K)
    (b : Tbl (X.base K) (Y.base F) ℤ)
    (hb : ∀ᶠ n in divF, ∀ i j l, ∑ k, (b n (i,k) (j,l) : ℂ) * K.ib k = a n i j * F.ib l) :
    ∀ᶠ n in divF, a.expand K F n = b n := by
  filter_upwards [expand_spec h ha, hb] with n he hb
  ext ⟨i,k⟩ ⟨j,l⟩
  exact NF.unique_expn _ _ ((he i j l).trans (hb i j l).symm) k

lemma expand_add {a b : Tbl X Y ℂ} (ha : a.Intg K) (hb : b.Intg K) (h : F ≤ K) :
    ∀ᶠ n in divF, expand K F (a + b) n = a.expand K F n + b.expand K F n :=
  expand_eq h (ha.add hb) (a.expand K F + b.expand K F) <| by
    filter_upwards [expand_spec h ha, expand_spec h hb] with n ha hb i j l
    simp only [Pi.add_apply, Matrix.add_apply, Int.cast_add, _root_.add_mul, Finset.sum_add_distrib]
    rw [ha i j l, hb i j l]

lemma sum_base {R : Type} [AddCommMonoid R] {n : ℕ+}
    (f : X.base K n → R) : ∑ i, f i = ∑ i, ∑ j, f (i,j) :=
  Fintype.sum_prod_type f

lemma expand_mul {a : Tbl X Y ℂ} {b : Tbl Y Z ℂ}
    (ha : a.Intg K) (hb : b.Intg K) :
    ∀ᶠ n in divF, expand K K (a.mul b) n = (a.expand K K n) * (b.expand K K n) :=
  expand_eq le_rfl (ha.mul hb) ((a.expand K K).mul (b.expand K K)) <| by
    filter_upwards [expand_spec le_rfl ha, expand_spec le_rfl hb] with n ha hb i j l
    simp only [mul_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [sum_base]
    refine Finset.sum_congr rfl fun z _ => ?_
    calc
      _ = ∑ t : K.Ix, (a n i z) * ((b.expand K K n (z,t) (j,l) : ℂ) * K.ib t) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [mul_right_comm _ ((b.expand K K n (z,t) (j,l)) : ℂ), ← Finset.sum_mul]
        rw [ha i z t]
        ring
      _ = _ := by rw [← Finset.mul_sum, hb z j l]; ring

lemma expand_radix (K : NF) (X : Coord s) (p : Nat.Primes) (t : ℝ) :
    ∀ᶠ n in divF,
      expand K K (radix X ℂ p t) n = radix (X.base K) ℤ p t n := by
  apply expand_eq le_rfl (intg_radix _ _ _ _)
  refine .of_forall fun n i j l => ?_
  rw [Finset.sum_eq_single l]
  · rw [radix_apply, Matrix.diagonal_apply, radix_apply, Matrix.diagonal_apply]
    have e : ((i,l) : X.base K n) = (j,l) ↔ i = j := Prod.mk.injEq .. ▸ and_iff_left rfl
    simp only [e]
    split
    · rw [Int.cast_natCast]
    · rw [Int.cast_zero]
  · intro k _ hk
    have ne : ((i,k) : X.base K n) ≠ (j,l) := fun h => hk (congrArg Prod.snd h)
    rw [radix_apply, Matrix.diagonal_apply, ite_eq_right ne, Int.cast_zero]
    simp
  · simp

set_option backward.isDefEq.respectTransparency false in
lemma expand_ident (K : NF) (X : Coord s) :
    ∀ᶠ n in divF,
      expand K K (ident X ℂ) n = ident (X.base K) ℤ n := by
  simpa only [radix_zero] using expand_radix K X ⟨2,Nat.prime_two⟩ 0

end Tbl

open HeckeWeil.Ent ShaFiniteness

private lemma tiny_zero_source {w : ℝ} (hw : w ≤ 0) {A : Reg s.ent}
    (f : Value (X.lab (.standard w)) A) : Tiny f :=
  Tiny.of_factor (by rw [Coord.lab_rate, Modulus.standard_w, max_eq_right hw, mul_zero])
    (Value.id (X.lab (.standard w))) f (.of_forall fun _ _ => rfl)

namespace Book

variable (P : Book s.ent)

lemma write_ident (K : NF) (X : Coord s) (w : ℝ) :
    P.map (Tbl.write K w w (Tbl.ident X ℂ)) = (P.ob (X.tape K w)).id := by
  unfold Tbl.write
  rw [P.map_congr (Tbl.run_congr _ _ (Tbl.expand_ident K X)), Tbl.run_self,
    Tbl.dmap_ident, P.map_id]

lemma write_congr (K : NF) (w w' : ℝ) {a b : Tbl X Y ℂ}
    (h : ∀ᶠ n in divF, a n = b n) :
    P.map (a.write K w w') = P.map (b.write K w w') :=
  P.map_congr (Tbl.run_congr _ _ (Tbl.expand_congr K K h))

lemma write_add (w w' : ℝ) {a b : Tbl X Y ℂ} (ha : a.Intg K) (hb : b.Intg K) :
    P.map (Tbl.write K w w' (a + b)) = P.map (a.write K w w') + P.map (b.write K w w') :=
  (P.map_congr (Tbl.run_congr (b := a.expand K K + b.expand K K) _ _
    (Tbl.expand_add ha hb le_rfl))).trans <| by
    rw [Tbl.run_add, P.map_add (Tbl.quasi_run ..) (Tbl.quasi_run ..)]
    rfl

lemma write_mul (w : ℝ) {w' w'' : ℝ} {a : Tbl X Y ℂ} {b : Tbl Y Z ℂ}
    (ha : a.Intg K) (hb : b.Price K (w' - w'')) :
    P.map ((a.mul b).write K w w'') =
      (P.map (b.write K w' w'')).comp (P.map (a.write K w w')) := by
  unfold Tbl.write
  rw [← P.map_comp (Tbl.quasi_run ..) (Tbl.quasi_run ..)]
  apply P.map_congr
  refine (Tbl.run_congr (b := (a.expand K K).mul (b.expand K K)) _ _
    (Tbl.expand_mul ha hb.intg)).trans ?_
  rcases le_total w'' 0 with h|h
  · exact tiny_zero_source h _
  · apply Tiny.symm
    apply Tbl.run_run _ _ _ _ _ (hb.small_expand le_rfl)
    rw [Modulus.standard_w, Modulus.standard_w]
    cash

lemma write_radix (K : NF) (X : Coord s) (w w' : ℝ) (p : Nat.Primes) (t : ℝ) :
    P.map ((Tbl.radix X ℂ p t).write K w w') =
      P.map ((Tbl.radix (X.base K) ℤ p t).run (.standard w) (.standard w')) :=
  P.map_congr (Tbl.run_congr _ _ (Tbl.expand_radix K X p t))

lemma ker_two {A B D : Reg s.ent} {f : Value A D} {g : Value B D}
    (hf : Quasi f) (hg : Quasi g) (ho : Onto (f.row g)) :
    (P.map f).ker ⊓ (P.map g).ker = ⊥ := by
  unfold Stage.Obj.Hom.ker
  rw [← P.row_comap_prod hf hg]
  simp only [prod, Stage.Obj.Hom.map_bot, sup_bot_eq]
  exact Stage.Obj.Hom.ker_eq_bot.mpr (P.map_injective ho)

lemma write_crt (K : NF) (X : Coord s) {p q : Nat.Primes} {w u t : ℝ}
    (hpq : p ≠ q) (hu : 0 ≤ u) (ht : 0 ≤ t) (hw : w = u + t) :
    (P.map ((Tbl.radix X ℂ p (w-u)).write K w u)).ker ⊓
      (P.map ((Tbl.radix X ℂ q (w-t)).write K w t)).ker = ⊥ := by
  rw [P.write_radix, P.write_radix]
  apply P.ker_two (Tbl.quasi_run ..) (Tbl.quasi_run ..)
  apply Tbl.onto_crt _ hpq <;> rw [Modulus.standard_w] <;> cash

lemma send_dmap (h : F ≤ K) (N : Modulus) {a : Tbl X Y ℂ}
    {w w' : ℝ} (ha : a.Price K (w-w')) :
    (P.map ((Y.base F).read (.standard w') N)).comp
      (P.map ((a.expand K F).dmap N)) =
    (P.map ((a.expand K F).run (.standard w) (.standard w'))).comp
      (P.map ((X.base K).read (.standard w) N)) := by
  rw [← P.map_comp (Tbl.quasi_dmap ..) (Coord.quasi_read ..),
    ← P.map_comp (Coord.quasi_read ..) (Tbl.quasi_run ..)]
  symm
  apply P.map_congr
  rcases le_total w' 0 with h'|h'
  · exact tiny_zero_source h' _
  · exact Tbl.read_run _ (.standard w) (.standard w') N (ha.small_expand h)
      (by rw [Modulus.standard_w, Modulus.standard_w]; cash)

end Book


namespace NF

open Module

private lemma clear_den {ι : Type} [Fintype ι] (q : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = d * q i := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, fun i => ?_⟩
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  refine ⟨k * (q i).num, ?_⟩
  rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num]
  ring

private lemma clear_repr {I : Type} [Fintype I] (b : Basis I ℚ K) :
    ∃ d : ℕ, 0 < d ∧ ∃ r : I → K.Ix → ℤ, ∀ k,
      ∑ i, (r i k : ℂ) * b i = (d : ℂ) * K.ib k := by
  obtain ⟨d,hd,h⟩ := clear_den fun p : I × K.Ix => b.repr (K.ib p.2) p.1
  choose r hr using fun (i : I) (k : K.Ix) => h (i,k)
  refine ⟨d,hd,r,fun k => ?_⟩
  have e : ∑ i, (r i k : ℚ) • b i = (d : ℚ) • K.ib k := by
    simp_rw [hr, mul_smul, ← Finset.smul_sum]
    rw [b.sum_repr]
  simpa only [map_sum, Algebra.smul_def, map_mul, map_intCast, map_natCast] using!
    congrArg K.field.val e

private lemma rel_basis (K F : NF) [Algebra F K] :
    ∃ (I : Type) (_ : Fintype I) (b : Basis I F K), ∀ i, IsIntegral ℤ (b i) := by
  have hspan := Submodule.span_le_restrictScalars ℚ F (Set.range K.ib)
  rw [K.ib.span_eq] at hspan
  have hs : ⊤ ≤ Submodule.span F (Set.range K.ib) := fun x _ => hspan trivial
  have aux {I : Type} (b : Basis I F K) : Fintype I := by
    letI : Module.Finite F K := Module.Finite.of_restrictScalars_finite ℚ F K
    exact Fintype.ofEquiv _ ((Module.finBasis F K).indexEquiv b)
  refine ⟨_, aux (Basis.ofSpan hs), Basis.ofSpan hs, fun i => ?_⟩
  obtain ⟨k,hk⟩ := Basis.ofSpan_subset hs (Set.mem_range_self i)
  rw [← hk]
  exact K.ib_integral k

private lemma rel_certificate (h : F ≤ K) :
    ∃ (I : Type) (_ : Fintype I) (b : I → K),
      (Fintype.card I * F.deg = K.deg) ∧ (∀ i, IsIntegral ℤ (b i)) ∧
      ∃ d : ℕ, 0 < d ∧ ∃ r : I → F.Ix → K.Ix → ℤ, ∀ k,
        ∑ i, ∑ j, ((b i : ℂ) * F.ib j) * r i j k = (d : ℂ) * K.ib k := by
  let := (inclusion h).toAlgebra
  obtain ⟨I,hI,b,hb⟩ := rel_basis K F
  let c := F.ib.smulTower b
  obtain ⟨d,hd,r,hr⟩ := clear_repr c
  refine ⟨I,hI,b,?_,hb,d,hd,(fun i j => r (j,i)),fun k => ?_⟩
  · rw [mul_comm, ← F.card_ix, ← Fintype.card_prod]
    exact (Module.finrank_eq_card_basis c).symm
  · rw [← hr, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have e : (c (j,i) : ℂ) = (F.ib j : ℂ) * b i := by
      unfold c
      rw [Basis.smulTower_apply, Algebra.smul_def]
      rfl
    rw [e]
    ring

end NF

namespace Tbl

variable {I : Type} [Fintype I]

private def beta (b : I → K) (X : Coord s) : Tbl X (X.times I) ℂ :=
  fun _ => Matrix.of fun i j => if i = j.1 then (b j.2 : ℂ) else 0

private lemma price_beta (b : I → K) (hb : ∀ i, IsIntegral ℤ (b i)) (X : Coord s) :
    (beta b X).Price K 0 := by
  refine ⟨⟨.of_forall fun n i j => ?_, .of_forall fun n i j => ?_⟩, le_rfl, fun ε hε => ?_⟩
  · rw [beta, Matrix.of_apply]; split
    · exact (b _).property
    · exact zero_mem _
  · rw [beta, Matrix.of_apply]; split
    · exact (K.isIntegral_coe _).mpr (hb _)
    · exact isIntegral_zero
  · obtain ⟨c,hc⟩ := (Set.finite_range
      (fun z : (K →+* ℂ) × I => ‖z.1 (b z.2)‖)).bddAbove
    rw [zero_add]
    filter_upwards [eventually_const_exp c hε] with n h i j σ
    rw [beta, Matrix.of_apply]; split
    · exact (hc (Set.mem_range_self
        (σ.toRingHom.comp K.field.val.toRingHom,j.2))).trans h
    · rw [map_zero, norm_zero]; positivity

private lemma eval_prod (h : F ≤ K) {a : Tbl X Y ℂ} (ha : a.Intg K)
    (r : Tbl (Y.base F) Z ℤ) :
    ∀ᶠ n in divF, ∀ i z,
      ∑ k, (((a.expand K F).mul r n (i,k) z : ℤ) : ℂ) * K.ib k =
        ∑ j, ∑ l, (a n i j * F.ib l) * r n (j,l) z := by
  filter_upwards [expand_spec h ha] with n he i z
  simp only [mul_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm, sum_base]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [mul_right_comm _ (↑(r n (j,l) z) : ℂ), ← Finset.sum_mul]
  rw [he i j l]

private def gamma (r : I → F.Ix → K.Ix → ℤ) (X : Coord s) :
    Tbl ((X.times I).base F) (X.base K) ℤ :=
  fun _ => Matrix.of fun i j => if i.1.1 = j.1 then r i.1.2 i.2 j.2 else 0

private lemma sum_times {n : ℕ+} (f : X.times I n → ℂ) :
    ∑ z, f z = ∑ j, ∑ i, f (j,i) :=
  Fintype.sum_prod_type f

private lemma beta_gamma (h : F ≤ K) (b : I → K) (hb : ∀ i, IsIntegral ℤ (b i))
    (r : I → F.Ix → K.Ix → ℤ) (d : ℕ)
    (hr : ∀ k, ∑ i, ∑ j, ((b i : ℂ) * F.ib j) * r i j k = (d : ℂ) * K.ib k)
    (X : Coord s) :
    ∀ᶠ n in divF, ((beta b X).expand K F).mul (gamma r X) n =
      scalar _ (fun _ => (d : ℤ)) n := by
  filter_upwards [eval_prod h (price_beta b hb X).intg (gamma r X)] with n he
  ext ⟨x,i⟩ ⟨y,k⟩
  refine NF.unique_expn (K := K)
    (fun i => ((beta b X).expand K F).mul (gamma r X) n (x,i) (y,k))
    (fun i => scalar (X.base K) (fun _ => (d : ℤ)) n (x,i) (y,k)) ?_ i
  rw [he x (y,k), sum_times, scalar_apply, Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single k]
    · simp only [beta, gamma, Matrix.of_apply, ↓reduceIte, Matrix.diagonal_apply]
      have e : ((x,k) : X.base K n) = (y,k) ↔ x = y := Prod.mk.injEq .. ▸ and_iff_left rfl
      simp only [e]
      split
      · rw [hr, Int.cast_natCast]
      · simp
    · intro i _ hne
      have ne : ((x,i) : X.base K n) ≠ (y,k) := fun h => hne (congrArg Prod.snd h)
      simp [ne]
    · simp
  · intro z _ hne
    simp [beta, hne.symm]
  · simp

/-- Transfer from a K tape to an F tape of equal volume, by a table with
integral entries and bounded (asymptotically free) norms. Dually on labels
this is a surjection up to tiny errors, hence the categorical transfer
is an isomorphism by length. -/
lemma exists_transfer (h : F ≤ K) (X : Coord s) :
    ∃ (Y : Coord s) (a : Tbl X Y ℂ),
      a.Price K 0 ∧ Y.mult * F.deg = X.mult * K.deg ∧
      ∀ M : Modulus, Onto ((a.expand K F).run M M) := by
  obtain ⟨I,hI,b,hm,hb,d,hd,r,hr⟩ := NF.rel_certificate h
  refine ⟨X.times I,beta b X,price_beta b hb X,?_,fun M => ?_⟩
  · rw [Coord.mult_times, _root_.mul_assoc, ← Nat.cast_mul, hm]
  · rw [run_self]
    obtain ⟨σ,hσ⟩ := (onto_fixed (X.base K) M hd).section_exists
    refine ⟨quasi_dmap _ _, (gamma r X).dmap M ∘ₑ σ, ?_⟩
    rw [← Value.comp_assoc, ← dmap_mul]
    exact ((dmap_congr M (beta_gamma h b hb r d hr X)).pre_sub σ).trans hσ

end Tbl
end OAI.NumberTheory.BSD.C02
