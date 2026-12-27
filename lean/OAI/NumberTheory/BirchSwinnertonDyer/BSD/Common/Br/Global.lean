module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BrauerArtinDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AdeleGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.UnramCohom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Completion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct

/-!
# Global Brauer exact sequence

Vanishing of the restriction kernel by cyclic descent and the Hasse
norm theorem. Then for a proposed local family, choose an auxiliary
character with sufficiently large local degrees on support. Any global
lift must itself be a symbol for this character (use vanishing over its
cyclic extension), so liftability reduces to the idelic norm criterion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br

open Function

variable {K L : Type} [Field K] [NumberField K] [Places K]
    [Field L] [NumberField L] [Places L]

abbrev loc (v : Place K) := res v.prolong
abbrev Char.atPlace (χ : Char K) (v : Place K) := χ.restrict v.prolong

lemma loc_finite (b : Br K) : {v : Place K | loc v b ≠ 0}.Finite := by
  obtain ⟨n,h⟩ := exists_cost b
  have : NeZero n := ⟨h.pos.ne'⟩
  obtain ⟨x,rfl⟩ := (muRep.mem_range_toBr K n b).mpr h.smul
  change ∀ᶠ v : Place K in Filter.cofinite, loc v _ = 0
  filter_upwards [(muRep K n).eventually_restH_loc_zero (Ref.canon K) 2 (by decide) x]
    with v hv
  unfold loc
  rw [← muRep.toBr_res₂, muRep.res₂_apply]
  change (muRep K n).restH (GalAbs.restrict v.prolong) 2 x = 0 at hv
  rw [hv,map_zero,map_zero]

private lemma loc_res_zero [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (b : Br K)
    (hb : ∀ v, loc v b = 0 ∨
       ∃ χ : Char K, (GalAbs.restrict i).range ≤ χ.hom.ker ∧
         ∃ x, loc v b = (χ.atPlace v).symbol x)
    (w : Place L) : loc w (res i b) = 0 := by
  let v := w.below K
  let := w.baseAlg K
  let := w.completionAlg (show w.below K = v from rfl)
  have := w.baseAlg_tower K
  have : IsScalarTower K v.Completion w.Completion :=
    .of_algebraMap_eq (fun x => ((w.isCompletionTower rfl).comm x).symm)
  let j := GalAbs.lift v.Completion w.Completion
  let k := GalAbs.lift K w.Completion
  rw [loc, res_trans _ _ k, ← res_trans v.prolong j k]
  change res j (loc v b) = 0
  rcases hb v with h|⟨χ,he,x,hx⟩
  · rw [h,map_zero]
  · rw [hx, Char.res_symbol, Char.atPlace, Char.restrict_trans _ _ k,
      ← Char.restrict_trans i w.prolong k]
    exact ((χ.restrict i).restrict w.prolong).symbol_trivial (fun g =>
      (χ.mem_ker _).mp (he ⟨GalAbs.restrict w.prolong g,rfl⟩)) _

abbrev inclUnit (v : Place K) := Units.map (algebraMap K v.Completion).toMonoidHom

lemma loc_symbol (v : Place K) (χ : Char K) (x : Kˣ) :
    loc v (χ.symbol x) = (χ.atPlace v).symbol (inclUnit v x) :=
  χ.res_symbol v.prolong x

lemma symbol_zero_of_loc (χ : Char K) (x : Kˣ) (h : ∀ v, loc v (χ.symbol x) = 0) :
    χ.symbol x = 0 := by
  rw [χ.symbol_zero, hasse_norm _ χ.open_ker]
  exact fun v => ((χ.atPlace v).symbol_zero _).mp
    ((loc_symbol v χ x).symm.trans (h v))

theorem inject_global (b : Br K) (h : ∀ v, loc v b = 0) : b = 0 := by
  obtain ⟨n,hb⟩ := exists_cost b
  induction n using Nat.strong_induction_on generalizing K with
  | h n ih =>
    by_cases hb0 : b = 0
    · exact hb0
    refine eq_zero_of_forall_prime b fun p hp => ?_
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨m,hlt,E,hE,i,hm,he⟩ := hb.decrease p hb0
    have := NumberField.of_module_finite K E
    have hi := ih m hlt (res i b) (loc_res_zero i b (fun v => .inl (h v))) hm
    rcases he with hd|⟨χ,hχ⟩
    · exact ⟨_, hd, smul_res_kernel i b hi⟩
    · obtain ⟨x,rfl⟩ := (χ.res_eq_zero_iff_symbol i hχ b).mp hi
      exact (hb0 (symbol_zero_of_loc χ x h)).elim

lemma global_symbol_of_loc (χ : Char K) (b : Br K)
    (h : ∀ v, ∃ x, loc v b = (χ.atPlace v).symbol x) :
    ∃ x, χ.symbol x = b := by
  have := χ.finite_ext
  have := NumberField.of_module_finite K χ.extField
  obtain ⟨i,hi⟩ := exists_prolong_fixed _ χ.open_ker
  rw [← χ.res_eq_zero_iff_symbol i hi]
  exact inject_global _ (loc_res_zero i b (fun v => .inr ⟨χ,hi.le,h v⟩))

lemma lift_symbol_iff (χ : Char K) (y : ∀ v : Place K, v.Completionˣ) :
    (∃ b, ∀ v, loc v b = (χ.atPlace v).symbol (y v)) ↔
    ∃ x : Kˣ, ∀ v, NormFrom (χ.atPlace v).hom (y v / inclUnit v x) := by
  simp only [← Char.symbol_zero, Char.symbol_div, sub_eq_zero, ← loc_symbol]
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨x,rfl⟩ := global_symbol_of_loc χ b (fun v => ⟨_,h v⟩)
    exact ⟨x,fun v => (h v).symm⟩
  · rintro ⟨x,h⟩
    exact ⟨_,fun v => (h v).symm⟩

lemma unram_finite (χ : Char K) (v : FPlace K) :
    (χ.atPlace (.finite v)).Unram ↔ v.inertia ≤ χ.hom.ker :=
  (Subgroup.map_le_iff_le_comap (f := v.loc.toMonoidHom)
    (K := localInertia v.Completion) (H := χ.hom.ker)).symm

open LocalFld

lemma frob_formula (χ : Char K) (v : FPlace K) (hv : v.inertia ≤ χ.hom.ker)
    (x : v.Completionˣ) :
    invariant v.Completion ((χ.atPlace (.finite v)).symbol x) =
      (ord v.Completion x).toAdd • χ.val v.arithFrob := by
  rw [invariant_local]
  exact localInv_unram (F := v.Completion) _ ((unram_finite χ v).mpr hv) x

lemma norm_iff (v : FPlace K) (x : v.Completionˣ) (m : ℤ) :
    ‖(x : v.Completion)‖ ^ v.localDegree = (v.q : ℝ) ^ (-m) ↔
    (ord v.Completion x).toAdd = m := by
  have h : ‖(x : v.Completion)‖ ^ v.localDegree =
      (v.q : ℝ) ^ (-(ord v.Completion x).toAdd) := by
    rw [← v.card_localRes]
    exact norm_pow_finrank v.Completion v.p x
  have hq : 1 < (v.q : ℝ) := by exact_mod_cast v.one_lt_q
  rw [h, (zpow_right_strictMono₀ hq).injective.eq_iff, neg_inj]

section Aux
variable {S : Finset (FPlace K)} {n : ℕ} (a : CyclicAux S n)

private def aux : Char K := ⟨a.char, a.open_ker⟩

private lemma represent_finite (v : FPlace K) (hv : v ∈ S)
    (b : Br v.Completion) (hb : n • b = 0) :
    ∃ x, ((aux a).atPlace (.finite v)).symbol x = b ∧
      (a.loc (.finite v) x).toAdd = invariant v.Completion b := by
  let χ : Char v.Completion := (aux a).atPlace (.finite v)
  have hd : n ∣ χ.order := by
    apply dvd_trans (a.high v hv)
    change addOrderOf (χ.val (localFrob v.Completion)) ∣ χ.order
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (χ.order_val _)
  have ht : χ.order • invariant v.Completion b = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_trans
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [← map_nsmul,hb,map_zero])) hd)
  obtain ⟨x,hx⟩ := (invariant_symbol_range (.finite v) χ _).mpr ((χ.mem_range _).mpr ht)
  refine ⟨x, invariant_injective (.finite v) hx, ?_⟩
  rw [a.loc_finite v hv x _ ((norm_iff v x _).mpr rfl)]
  exact (frob_formula (aux a) v (a.unram v hv) x).symm.trans hx

private lemma finprod_iff {ι : Type} (f : ι → QModZ) :
    (∏ᶠ i, Multiplicative.ofAdd (f i)) = 1 ↔ (∑ᶠ i, f i) = 0 := by
  by_cases h : (support f).Finite
  · have h' : HasFiniteMulSupport (fun i => Multiplicative.ofAdd (f i)) := h
    rw [finsum_eq_sum _ h, finprod_eq_prod _ h', ← ofAdd_sum]
    rfl
  · rw [finsum_of_infinite_support h, finprod_of_infinite_mulSupport]
    · simp
    · exact h

include a in
private lemma exact_of_aux (b : ∀ v : Place K, Br v.Completion)
    (hb : {v | b v ≠ 0}.Finite)
    (hS : ∀ v, b (.finite v) ≠ 0 → v ∈ S) (hn : ∀ v, n • b v = 0) :
    (∃ x, ∀ v, loc v x = b v) ↔ (∑ᶠ v : Place K, invariant v.Completion (b v)) = 0 := by
  have step (v : Place K) :
      ∃ y, ((aux a).atPlace v).symbol y = b v ∧
        a.loc v y = .ofAdd (invariant v.Completion (b v)) ∧ (b v = 0 → y = 1) := by
    by_cases h : b v = 0
    · rw [h,map_zero]
      exact ⟨1,Char.symbol_one _,map_one _,fun _ => rfl⟩
    suffices ∃ y, ((aux a).atPlace v).symbol y = b v ∧
        (a.loc v y).toAdd = invariant v.Completion (b v) by
      obtain ⟨y,h1,h2⟩ := this
      exact ⟨y,h1,h2,fun h0 => (h h0).elim⟩
    cases v with
    | finite v => exact represent_finite a v (hS _ h) _ (hn _)
    | infinite v => exact represent_arch v _ _ (a.char_real v) (a.loc_real v) _
  choose y hy hl hy0 using step
  have hf : {v | y v ≠ 1}.Finite :=
    hb.subset fun v hv h => hv (hy0 v h)
  calc
    _ ↔ ∃ x, ∀ v, loc v x = ((aux a).atPlace v).symbol (y v) := by simp only [hy]
    _ ↔ _ := by
      rw [lift_symbol_iff]
      refine (a.norm_iff y hf).trans ?_
      rw [finprod_congr hl]
      exact finprod_iff _

end Aux

theorem exact_global (b : ∀ v : Place K, Br v.Completion)
    (hb : {v | b v ≠ 0}.Finite) :
    (∃ x, ∀ v, loc v x = b v) ↔ (∑ᶠ v : Place K, invariant v.Completion (b v)) = 0 := by
  have hs : {v | b (.finite v) ≠ 0}.Finite :=
    hb.preimage (f := Place.finite) (fun _ _ _ _ => Place.finite.inj)
  let n := ∏ v ∈ hb.toFinset, addOrderOf (b v)
  have hn : 0 < n := Finset.prod_pos fun _ _ => finite_order _
  obtain ⟨a⟩ := exists_cyclicAux hs.toFinset hn
  refine exact_of_aux a b hb (fun _ hv => hs.mem_toFinset.mpr hv) (fun v => ?_)
  by_cases hz : b v = 0
  · rw [hz,smul_zero]
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (Finset.dvd_prod_of_mem (fun w => addOrderOf (b w)) (hb.mem_toFinset.mpr hz))

lemma res_loc (r : Ref K) (v : Place K) : res (r v) = loc v :=
  res_independent _ _

/-- Normalized local invariants. -/
def normalized : BHN :=
  {
    inv := invariant
    bijective_local := fun F _ _ => by
      rw [invariant_local]; exact (localInv F).bijective
    res_local := by
      intro _ _ _ _ _ _ _ _ i x
      rw [invariant_local,invariant_local]
      exact localInv_res i x
    arch := invariant_arch
    injective_global := fun r x h =>
      inject_global x (by simpa only [res_loc] using h)
    finite_support := fun r x => by
      simpa only [res_loc] using loc_finite x
    exact_global := fun r y hy => by
      simpa only [res_loc] using exact_global y hy
    res_independent := res_independent
  }

namespace Char
variable (χ : Char K)

private def art (v : Place K) : v.Completionˣ →* Multiplicative QModZ where
  toFun x := .ofAdd (invariant v.Completion ((χ.atPlace v).symbol x))
  map_one' := by rw [symbol_one,map_zero]; rfl
  map_mul' _ _ := by rw [symbol_mul,map_add]; rfl

private lemma art_trivial (v : Place K) (x) :
    χ.art v x = 1 ↔ (χ.atPlace v).symbol x = 0 :=
  map_eq_zero_iff (invariant v.Completion) (invariant_injective v)

theorem artinLift : Nonempty (ArtinLift χ.hom) := by
  refine ⟨⟨χ.art, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v
    ext t
    exact invariant_symbol_range v (χ.atPlace v) t.toAdd
  · intro v x
    exact (χ.art_trivial v x).trans ((χ.atPlace v).symbol_zero x)
  · intro v
    exact ((unram_finite χ v).symm.trans (unram_iff_units (F := v.Completion) _)).trans
      (forall_congr' fun x => imp_congr_right fun _ => (χ.art_trivial (.finite v) x).symm)
  · intro v hv x m hm
    obtain rfl := (norm_iff _ _ _).mp hm
    exact congrArg Multiplicative.ofAdd (frob_formula χ v hv x)
  · intro x
    change {v : Place K | ¬ χ.art v (inclUnit v x) = 1}.Finite
    simp only [art_trivial, ← loc_symbol]
    exact loc_finite _
  · intro x
    change (∏ᶠ v : Place K, Multiplicative.ofAdd
      (invariant v.Completion ((χ.atPlace v).symbol (inclUnit v x)))) = 1
    rw [finprod_iff]
    simp only [← loc_symbol]
    exact (exact_global _ (loc_finite _)).mp ⟨_, fun _ => rfl⟩

end Char
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br
