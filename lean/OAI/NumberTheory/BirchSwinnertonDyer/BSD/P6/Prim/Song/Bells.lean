module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Talk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QModZ.Fraction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalCupCharacter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm

/-! Finite-level local invariant formula via splitting each label into a whole row.
The rational cup and pulse calculations give the row formula in `rings`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
open Common Filter Function Topology
open scoped Nat

namespace Song

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
local notation "G" => GalAbs K
local notation "Ka" => AlgebraicClosure K
local notation "Qb" => AlgebraicClosure ℚ
open scoped LocalNorm

section Root

open Polynomial

variable {F : Type} [NormedField F] {δ : ℝ} {L : ℕ} [NeZero L]

private lemma prod_aux (hδ : 0 < δ) (m : Multiset F)
    (h : ∀ y ∈ m, δ ≤ ‖y - 1‖) :
    δ ^ m.card ≤ ‖(m.map (1 - ·)).prod‖ := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul,
        norm_sub_rev 1 a]
    exact mul_le_mul (h a (by simp)) (ih (fun y hy => h y (by simp [hy]))) (by positivity)
      (norm_nonneg _)

private lemma root_exists [IsAlgClosed F] (hδ : 0 < δ)
    {x : F} (hx : ‖x - 1‖ < δ ^ L) :
    ∃ y : F, y ^ L = x ∧ ‖y - 1‖ < δ := by
  let P := X ^ L - C x
  have hm : P.Monic := monic_X_pow_sub_C _ (NeZero.ne L)
  have hs := IsAlgClosed.splits P
  have hd : P.natDegree = L := natDegree_X_pow_sub_C
  have hd' : P.roots.card = L := hs.natDegree_eq_card_roots.symm.trans hd
  have he : P.eval 1 = 1 - x := by simp [P]
  by_contra! hy
  refine hx.not_ge ?_
  rw [norm_sub_rev, ← he, hs.eval_eq_prod_roots_of_monic hm]
  conv_lhs => rw [← hd']
  refine prod_aux hδ _ ?_
  intro y h
  have H : P.eval y = 0 := (mem_roots hm.ne_zero).mp h
  simp only [P, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at H
  exact hy y H

private lemma unique_aux [CharZero F] (L : ℕ) [NeZero L] :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : F, ‖x - 1‖ < δ → ‖y - 1‖ < δ → x ^ L = y ^ L → x = y := by
  let b (z : F × F) := ∑ i ∈ Finset.range L, z.1 ^ i * z.2 ^ (L - 1 - i)
  have hc : Continuous b := by unfold b; fun_prop
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.eventually_ne (show b (1,1) ≠ 0 by simpa [b] using NeZero.ne L))
  refine ⟨δ, hδ, fun x y hx hy hh => ?_⟩
  have hn : b (x,y) ≠ 0 := h (show (x,y) ∈ Metric.ball _ _ by
    simp [Metric.mem_ball, dist_eq_norm, hx, hy])
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_left hn
  unfold b
  rw [geom_sum₂_mul, hh, sub_self]

end Root

variable {I : Type}

/-- Kummer roots with prescribed cocycle, per label.
`τ` is the **right** action (of the inverse automorphism). -/
@[expose] def HasRoot (e : Qb →+* Ka) {L : ℕ} [NeZero L]
    (τ : G → Equiv.Perm I) (a : I → Ka) (k : G → I → ZMod L) : Prop :=
  ∃ r : I → Ka, (∀ i, r i ^ L = a i) ∧
    (∀ g : G, ∀ i, g (r (τ g i)) = r i * e (bettiRoot L) ^ (k g i).val)

/-- With a small equivariant change in the units we can keep the same cocycle. -/
lemma shift (e : Qb →+* Ka) (L : ℕ) [NeZero L] :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ {I : Type} {τ : G → Equiv.Perm I} {a b : I → Ka} {k : G → I → ZMod L},
      HasRoot e τ a k → (∀ g : G, ∀ i, g (a (τ g i)) = a i) →
      (∀ g : G, ∀ i, g (b (τ g i)) = b i) →
      (∀ i, a i ≠ 0) → (∀ i, ‖b i / a i - 1‖ < ε) → HasRoot e τ b k := by
  obtain ⟨δ, hδ, hu⟩ := unique_aux (F := Ka) L
  refine ⟨δ ^ L, pow_pos hδ L, ?_⟩
  rintro I τ a b k ⟨r, hr, he⟩ ha hb hn hb'
  choose s hs hsd using fun i => root_exists hδ (hb' i)
  refine ⟨fun i => s i * r i, fun i =>
    by rw [mul_pow, hs, hr, div_mul_cancel₀ _ (hn _)], fun g i => ?_⟩
  rw [map_mul, he, mul_assoc]
  congr 1
  refine hu _ _ ?_ (hsd _) ?_
  · rw [← map_one g, ← map_sub]
    exact lt_of_eq_of_lt (BSD.norm_algHom g.toAlgHom _) (hsd _)
  · rw [← map_pow, hs, map_div₀, hb, ha, hs]

local notation "U" => unitsRep K
section Split

open unitsRep
variable {L : ℕ} [NeZero L]

omit [LocalFld K] in
private lemma val_sum {J : Type} (s : Finset J) (f : J → U) :
    val (∑ j ∈ s, f j) = ∏ j ∈ s, val (f j) := by
  classical
  induction s using Finset.induction_on <;> simp_all

omit [LocalFld K] in
private lemma row {J : Type} [Fintype J] [Nonempty J] (r : Ka) (b : J → Ka)
    (hr : r ≠ 0) (hb : ∏ j, b j = r ^ L) :
    ∃ s : J → U, (∀ j, val (L • s j) = b j) ∧ val (∑ j, s j) = r := by
  classical
  have ha : ∀ j, ∃ a : U, val (L • a) = b j := by
    intro j
    have hn : ∏ j, b j ≠ 0 := by rw [hb]; exact pow_ne_zero _ hr
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (b j) (Nat.pos_of_ne_zero (NeZero.ne L))
    have hx' : x ≠ 0 := by
      rintro rfl
      rw [zero_pow (NeZero.ne L)] at hx
      exact Finset.prod_ne_zero_iff.mp hn _ (Finset.mem_univ j) hx.symm
    exact ⟨unitsRep.mk x hx', by rw [val_nsmul, val_mk, hx]⟩
  choose a ha using ha
  let c := unitsRep.mk r hr - ∑ j, a j
  have hc : L • c = 0 := by
    unfold c
    rw [nsmul_sub, sub_eq_zero]
    apply unitsRep.ext
    rw [Finset.smul_sum, val_sum, val_nsmul, val_mk]
    simp only [ha, hb]
  obtain ⟨j₀⟩ := ‹Nonempty J›
  refine ⟨fun j => (if j = j₀ then c else 0) + a j, fun j => ?_, ?_⟩
  · rw [nsmul_add]
    split <;> simp only [hc, smul_zero, zero_add, ha]
  · rw [Finset.sum_add_distrib]
    rw [show (∑ j, if j = j₀ then c else 0) = c by simp]
    unfold c
    rw [sub_add_cancel, val_mk]
end Split

variable {p : Nat.Primes} [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

/-- Character on the local absolute Galois group given on inertia by a multiple of log cyclotomic,
and invariant of its symbol.
(Uses the constructions in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalCupCharacter`.) -/
private lemma exists_char (κ : G →* ℤ_[p]ˣ) (hκ : Continuous κ)
    (hI : ∀ g ∈ localInertia K, κ g = cyc K p g)
    (v : ℚ_[p]) (u : Kˣ) (hu : ‖u.val‖ = 1) :
    ∃ χ : Br.Char K,
      (∀ g, χ.val g =
        QModZ.ofPadic (v * ulog p ((κ g).val : ℚ_[p]))) ∧
      - Br.bhn.inv K (χ.symbol u) =
        QModZ.ofPadic (v * Algebra.trace ℚ_[p] K (ulog p u.val)) := by
  let w (a : ℤ_[p]ˣ) := ulog p (a.val : ℚ_[p])
  let f (a : ℤ_[p]ˣ) := QModZ.ofPadic (v * w a)
  have lm (a : ℤ_[p]ˣ) : IsLogUnit (a.val : ℚ_[p]) :=
    isLogUnit_of_norm_one (PadicInt.isUnit_iff.mp a.isUnit)
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun a =>
    ((lm a).continuousAt_ulog p).comp (f := fun a : ℤ_[p]ˣ => (a.val : ℚ_[p]))
      ((continuous_algebraMap ℤ_[p] ℚ_[p]).comp Units.continuous_val).continuousAt
  have hc : IsLocallyConstant f :=
    QModZ.ofPadic_lc.comp_continuous (continuous_const.mul hw)
  have hm (a b) : f (a*b) = f a + f b := by
    unfold f w
    rw [Units.val_mul, PadicInt.coe_mul, ulog_mul p (lm _) (lm _), mul_add, map_add]
  have hf : f 1 = 0 := by simpa using hm 1 1
  let χ (τ : G →* ℤ_[p]ˣ) (hτ : Continuous τ) : Br.Char K :=
    ⟨⟨⟨fun g => .ofAdd (f (τ g)), by rw [map_one, hf]; rfl⟩,
      fun g h => Multiplicative.toAdd.injective
        (show f _ = _ from (congrArg f (map_mul ..)).trans (hm ..))⟩,
      (hc.comp_continuous hτ).isOpen_fiber 0⟩
  refine ⟨χ κ hκ, fun _ => rfl, ?_⟩
  let χ₁ := χ (κ / cyc K p) (hκ.div' (cyc_continuous K p))
  let χ₂ := χ (cyc K p) (cyc_continuous K p)
  have add (g : G) : (χ κ hκ).val g = χ₁.val g + χ₂.val g := by
    change f _ = f (κ g / cyc K p g) + f _
    rw [← hm, div_mul_cancel]
  have unr : χ₁.Unram := by
    intro g hg
    change f (κ g / cyc K p g) = 0
    simp [hI _ hg, hf]
  rw [Br.Char.add_symbol _ _ _ add, χ₁.unram_iff_units.mp unr u hu, zero_add]
  have hy : ‖Algebra.norm ℚ_[p] u.val‖ = 1 := by rw [LocalFld.norm_norm_eq, hu, one_pow]
  let y : ℤ_[p] := ⟨_,hy.le⟩
  let a := ((PadicInt.isUnit_iff (z := y)).mpr hy).unit
  rw [Br.inv_symbol_cyc p χ₂ f hm hc (fun _ => rfl) u a rfl, neg_neg,
      ← ulog_norm_eq_trace p hu]
  rfl

open unitsRep
attribute [local instance 1500] AddCommGroup.toIntModule

/-- Evaluate a local invariant by splitting each label as a product (over a row of
sublabels). The character condition only has to be checked on the smaller stabilizers
of the sublabels. -/
lemma rings
    {e : Qb →+* Ka} {L : ℕ} [NeZero L] [Fintype I]
    {τ : G → Equiv.Perm I} {a : I → Ka} {k : G → I → ZMod L}
    (root : HasRoot e τ a k)
    (u : K) (hu : ‖u‖ = 1) (ha : ∏ i, a i = algebraMap K Ka u)
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    (t : ∀ g i, J i ≃ J (τ g i))
    (b : ∀ i, J i → Ka)
    (hb : ∀ i, ∏ j, b i j = a i)
    (he : ∀ g : G, ∀ i j, g (b (τ g i) (t g i j)) = b i j)
    (v : ℚ_[p])
    (κ : G →* ℤ_[p]ˣ) (hκ : Continuous κ)
    (hI : ∀ g ∈ localInertia K, κ g = cyc K p g)
    (d : G → I → ZMod L)
    (add : ∀ g h i, d (g*h) i = d g i + d h (τ g i)) :
    let T (g : G) := Equiv.sigmaCongr (τ g) (t g)
    (∀ g h x, T (g*h) x = T h (T g x)) →
    (∀ x, IsLocallyConstant (fun g => T g x)) →
    (∀ g x, T g x = x → QModZ.ofZMod L (d g x.1) =
      QModZ.ofPadic (v * ulog p ((κ g).val : ℚ_[p]))) →
    Br.talk e L (fun g h => ∑ i, k g i * d h (τ g i)) =
      QModZ.ofPadic (v * Algebra.trace ℚ_[p] K (ulog p u)) := by
  intro T hT hlc stab
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  let c := Units.mk0 u hn
  obtain ⟨χ,hχ,H⟩ := exists_char κ hκ hI v c hu
  obtain ⟨r,hr,hk⟩ := root
  have hrn (i) : r i ≠ 0 := by
    have h : ∏ i, a i ≠ 0 := by rw [ha]; exact (map_ne_zero _).mpr hn
    have h := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)
    intro hh
    exact h (by rw [← hr, hh, zero_pow (NeZero.ne L)])
  choose s hs hs' using fun i => row (r i) (b i) (hrn i) ((hb i).trans (hr i).symm)
  let S (x : Sigma J) := s x.1 x.2
  have total : ∑ x, L • S x = includeBase (.ofMul c) := by
    apply unitsRep.ext
    rw [Fintype.sum_sigma, val_sum, val_includeBase]
    refine Eq.trans ?_ ha
    apply Finset.prod_congr rfl
    intro i _
    change val (∑ j, L • s i j) = _
    rw [← Finset.smul_sum, val_nsmul, hs', hr]
  have an (g) (x : Sigma J) : L • ((U).ρ g (S (T g x)) - S x) = 0 := by
    obtain ⟨i,j⟩ := x
    change L • ((U).ρ g (s _ (t g i j)) - s i j) = 0
    rw [nsmul_sub, ← map_nsmul, sub_eq_zero]
    apply unitsRep.ext
    rw [val_ρ, hs, hs, he]
  have h := Br.pulse_cross_of_stabilizers T hT hlc χ c L S total an
    (fun g x => (d g x.1).val) (fun g x => QModZ.ofZMod _ (d g x.1))
    (by intros; rw [Int.cast_natCast, ← QModZ.ofZMod_val])
    (by intro g h x; rw [add, map_add]; rfl)
    (by intro g x hx; rw [hχ, stab g x hx])
  rw [Br.talk_apply]
  refine Eq.trans (congrArg (Br.pulse K) ?_) (h.trans H)
  funext g h
  rw [map_sum, map_sum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  change _ = ∑ j, ((d h (τ g i)).val : ℤ) • ((U).ρ g (s _ (t g i j)) - s i j)
  rw [← Finset.smul_sum, natCast_zsmul, Finset.sum_sub_distrib, ← map_sum,
    Equiv.sum_comp (t g i) (s _)]
  apply unitsRep.ext
  rw [muRep.val_toUnits, mul_comm, muRep.val_orient_mul, muRep.val_orient,
    val_nsmul, val_sub, val_ρ, hs', hs', hk, mul_div_cancel_left₀ _ (hrn _)]

end Song
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
