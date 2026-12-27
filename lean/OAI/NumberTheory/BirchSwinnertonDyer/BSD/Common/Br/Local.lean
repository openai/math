module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Descent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AdeleLocal

/-!
# Local Brauer invariant (nonarchimedean)

Uniformizer symbols identify ℚ/ℤ with a subgroup of the Brauer group.
Comparing kernels for cyclic extensions and using splitting descent
shows there is nothing else.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br

open Function Topology LocalFld
open scoped LocalNorm

variable {F E : Type} [NontriviallyNormedField F] [LocalFld F]
  [NontriviallyNormedField E] [LocalFld E]

namespace Char
variable (χ : Char F)
attribute [local instance] finite_ext galois_ext cyclic_ext


lemma ker_index : χ.symbolHom.ker.index = χ.order := by
  have h : χ.symbolHom.ker =
      (Units.map (Algebra.norm F (S := χ.extField))).range := by
    ext x
    exact χ.symbol_zero x
  rw [h]
  exact (@local_cyclic_norm_index F χ.extField _ _ _ _ _ χ.finite_ext χ.galois_ext χ.cyclic_ext).trans
    χ.finrank_ext

lemma card_symbol : Nat.card χ.symbolHom.range = χ.order :=
  (Nat.card_congr (QuotientGroup.quotientKerEquivRange χ.symbolHom).symm.toEquiv).trans
    χ.ker_index

def Unram : Prop := localInertia F ≤ χ.hom.ker

lemma unram_iff_ram : χ.Unram ↔ localRam F χ.extField = 1 := by
  obtain ⟨i,hi⟩ := exists_prolong_fixed _ χ.open_ker
  unfold Unram
  refine Iff.trans ?_ (localInertia_le_iff i)
  exact ⟨fun h => le_trans h hi.ge, fun h => le_trans h hi.le⟩

lemma unram_iff_deg : χ.Unram ↔ localDeg F χ.extField = χ.order := by
  rw [unram_iff_ram, ← χ.finrank_ext, ← localRam_mul_localDeg]
  constructor
  · intro h; rw [h,one_mul]
  · intro h
    exact mul_right_cancel₀ (localDeg_pos F χ.extField).ne' (h.symm.trans (one_mul _).symm)

variable (F) in
private def ordSub (n : ℕ) : Subgroup Fˣ :=
  ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp (ord F)).ker

private lemma mem_ordSub (x : Fˣ) (n : ℕ) :
    x ∈ ordSub F n ↔ (n : ℤ) ∣ (ord F x).toAdd :=
  ZMod.intCast_zmod_eq_zero_iff_dvd _ _

private lemma ordSub_index (F : Type) [NontriviallyNormedField F] [LocalFld F] (n : ℕ)
    [NeZero n] : (ordSub F n).index = n := by
  let f := (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp (ord F)
  have hf : Surjective f := by
    intro m
    obtain ⟨i,hi⟩ := ZMod.intCast_surjective m.toAdd
    obtain ⟨x,hx⟩ := ord_surjective F (.ofAdd i)
    exact ⟨x, Multiplicative.toAdd.injective
      (show ((ord F x).toAdd : ZMod n) = m.toAdd by rw [hx]; exact hi)⟩
  exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv).trans
    (show Nat.card (ZMod n) = n by rw [Nat.card_eq_fintype_card, ZMod.card])

private lemma ord_norm_ext (x : (χ.extField)ˣ) :
    (ord F (Units.map (Algebra.norm F) x)).toAdd =
      localDeg F χ.extField * (ord χ.extField x).toAdd := by
  have h := congrArg Multiplicative.toAdd (ord_norm F χ.extField x)
  rw [toAdd_pow, nsmul_eq_mul] at h
  exact h

private lemma ker_le_ordSub : χ.symbolHom.ker ≤ ordSub F (localDeg F χ.extField) := by
  intro x hx
  obtain ⟨y,rfl⟩ := (χ.symbol_zero x).mp hx
  exact (mem_ordSub ..).mpr ⟨_,χ.ord_norm_ext y⟩

lemma symbol_zero_unram (hu : χ.Unram) (x : Fˣ) :
    χ.symbol x = 0 ↔ (χ.order : ℤ) ∣ (ord F x).toAdd := by
  let A := χ.symbolHom.ker
  let B := ordSub F χ.order
  have h : A ≤ B := by
    unfold B
    rw [← χ.unram_iff_deg.mp hu]
    exact χ.ker_le_ordSub
  have he := Subgroup.relIndex_mul_index h
  rw [show B.index = χ.order from ordSub_index ..,
      show A.index = χ.order from χ.ker_index] at he
  have h1 : A.relIndex B = 1 :=
    mul_right_cancel₀ (NeZero.ne χ.order) (he.trans (one_mul _).symm)
  have hab : A = B := le_antisymm h (Subgroup.relIndex_eq_one.mp h1)
  change x ∈ A ↔ _
  rw [hab]
  exact mem_ordSub ..

lemma unram_iff_units : χ.Unram ↔ ∀ x : Fˣ, ‖(x : F)‖ = 1 → χ.symbol x = 0 := by
  constructor
  · intro hu x hx
    rw [symbol_zero_unram χ hu, (ord_eq_one F).mpr hx]
    exact dvd_zero _
  · intro hu
    rw [unram_iff_deg, ← χ.ker_index, ← ordSub_index F (localDeg F χ.extField)]
    refine congrArg Subgroup.index (le_antisymm ?_ χ.ker_le_ordSub)
    intro x hx
    obtain ⟨m,hm⟩ := (mem_ordSub ..).mp hx
    obtain ⟨y,hy⟩ := ord_surjective χ.extField (.ofAdd m)
    let z := Units.map (Algebra.norm F) y
    have hz : χ.symbol z = 0 := (χ.symbol_zero _).mpr ⟨y,rfl⟩
    have he : ord F x = ord F z :=
      Multiplicative.toAdd.injective (hm.trans (by rw [χ.ord_norm_ext, hy]; rfl))
    have h := hu (x/z) ((ord_eq_one F).mp (by rw [map_div,he,div_self']))
    rw [symbol_div,hz,sub_zero] at h
    exact h

end Char

lemma order_pos (t : QModZ) : 0 < addOrderOf t := by
  let q := rep t
  apply Nat.pos_of_dvd_of_pos _ q.den_pos
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  calc
    _ = q.den • (q : QModZ) := congrArg _ (coe_rep t).symm
    _ = 0 := by
      rw [← AddCircle.coe_nsmul]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨q.num, by
        change q.num • (1 : ℚ) = _
        rw [zsmul_eq_mul,mul_one,nsmul_eq_mul,mul_comm,q.mul_den_eq_num]⟩

variable (F)

lemma exists_unram (t : QModZ) :
    ∃ χ : Char F, χ.Unram ∧ χ.val (localFrob F) = t := by
  let n : ℕ+ := ⟨_, order_pos t⟩
  let h : { f : ℤ →+ QModZ // f n.val = 0 } :=
    ⟨zmultiplesHom _ t,
      (natCast_zsmul t n.val).trans (addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl)⟩
  let c := (ZHat.evalMul n).comp (localDegreeMap F)
  let f := AddMonoidHom.toMultiplicative (ZMod.lift n.val h)
  refine ⟨⟨f.comp c.toMonoidHom,
    (isOpen_discrete (f.ker : Set (Multiplicative (ZMod n.val)))).preimage c.continuous⟩,
    ?_, ?_⟩
  · intro g hg
    change f (ZHat.evalMul n (localDegreeMap F g)) = 1
    rw [localDegreeMap_eq_one_iff.mpr hg, map_one, map_one]
  · change ZMod.lift n.val h (ZHat.eval n (localDegreeMap F (localFrob F)).toAdd) = t
    rw [localDegreeMap_frob]
    change ZMod.lift n.val h (ZHat.eval n 1) = t
    rw [map_one, ← (Int.cast_one (R := ZMod n.val)), ZMod.lift_coe]
    exact one_smul ℤ t

def unram (t : QModZ) : Char F := (exists_unram F t).choose

variable {F}

lemma unram_prop (F : Type) [NontriviallyNormedField F] [LocalFld F] (t : QModZ) :
    (unram F t).Unram := (exists_unram F t).choose_spec.1

lemma unram_frob (F : Type) [NontriviallyNormedField F] [LocalFld F] (t : QModZ) :
    (unram F t).val (localFrob F) = t := (exists_unram F t).choose_spec.2

private lemma val_dense (χ : Char F) (hu : χ.Unram) (n : ℕ) (g : localInertia F) :
    χ.val (localFrob F ^ n * g.val) = n • χ.val (localFrob F) := by
  rw [Char.val_mul, (χ.mem_ker _).mp (hu g.prop), add_zero]
  exact congrArg Multiplicative.toAdd (map_pow χ.hom (localFrob F) n)

lemma unram_unique (χ : Char F) (hu : χ.Unram) :
    unram F (χ.val (localFrob F)) = χ := by
  refine Char.ext fun g => ?_
  obtain ⟨⟨n,i⟩,h1,h2⟩ := (dense_localFrob_inertia F).mem_nhds
    (((unram F (χ.val (localFrob F))).eventual g).and (χ.eventual g))
  refine h1.symm.trans (Eq.trans ?_ h2)
  rw [val_dense _ (unram_prop ..), val_dense _ hu, unram_frob]

private lemma unram_dense (s : QModZ) (n : ℕ) (g : localInertia F) :
    (unram F s).val (localFrob F ^ n * g.val) = n • s := by
  rw [val_dense _ (unram_prop ..), unram_frob]

lemma unram_add (s t : QModZ) (g : GalAbs F) :
    (unram F (s+t)).val g = (unram F s).val g + (unram F t).val g := by
  obtain ⟨⟨n,i⟩,h1,h2,h3⟩ := (dense_localFrob_inertia F).mem_nhds
    (((unram F (s+t)).eventual g).and
      (((unram F s).eventual g).and ((unram F t).eventual g)))
  refine h1.symm.trans (Eq.trans ?_ (congrArg₂ (· + ·) h2 h3))
  rw [unram_dense, unram_dense, unram_dense, smul_add]

lemma restricted_frob (χ : Char F) (hu : χ.Unram) [NormedAlgebra F E]
    (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E) :
    (χ.restrict i).Unram ∧
      (χ.restrict i).val (localFrob E) = localDeg F E • χ.val (localFrob F) := by
  have heq (a b : GalAbs F) (h : localDegreeMap F a = localDegreeMap F b) :
      χ.val a = χ.val b := by
    have hh : χ.hom (a/b) = 1 := hu (localDegreeMap_eq_one_iff.mp (by rw [map_div,h,div_self']))
    rw [map_div, div_eq_one] at hh
    exact congrArg Multiplicative.toAdd hh
  refine ⟨fun g hg => hu ((restrict_mem_localInertia i g).mpr hg), ?_⟩
  rw [Char.val_restrict, heq _ (localFrob F ^ localDeg F E)
    (by rw [localDegreeMap_restrict, localDegreeMap_frob, map_pow, localDegreeMap_frob])]
  exact congrArg Multiplicative.toAdd (map_pow χ.hom _ _)

variable (F)

def uniformizer : Fˣ := (ord_surjective F (.ofAdd 1)).choose

lemma ord_uni : ord F (uniformizer F) = .ofAdd 1 :=
  (ord_surjective F (.ofAdd 1)).choose_spec

/-- The inverse invariant, defined on all ℚ/ℤ using unramified symbols. -/
def uninv : QModZ →+ Br F where
  toFun t := (unram F t).symbol (uniformizer F)
  map_add' _ _ := Char.add_symbol _ _ _ (unram_add _ _) _
  map_zero' := (unram F 0).symbol_trivial (fun g => by
    have h := unram_add 0 0 g
    rwa [add_zero, left_eq_add] at h) _

lemma uninv_injective : Injective (uninv F) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  have h := ((unram F t).symbol_zero_unram (unram_prop ..) _).mp ht
  rw [ord_uni] at h
  have hd : (unram F t).order ∣ 1 := by
    exact_mod_cast (show ((unram F t).order : ℤ) ∣ 1 from h)
  have hv := (unram F t).order_val (localFrob F)
  rwa [Nat.eq_one_of_dvd_one hd, one_smul, unram_frob] at hv

variable {F}

lemma symbol_unram (χ : Char F) (hu : χ.Unram) (x : Fˣ) :
    χ.symbol x = uninv F ((ord F x).toAdd • χ.val (localFrob F)) := by
  rw [map_zsmul]
  change _ = _ • (unram F _).symbol (uniformizer F)
  rw [unram_unique χ hu, ← χ.symbol_zpow, ← sub_eq_zero, ← χ.symbol_div,
    χ.symbol_zero_unram hu, map_div, toAdd_div, map_zpow, toAdd_zpow, ord_uni]
  simp

section Extension
variable [NormedAlgebra F E] (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)

lemma res_uninv (t : QModZ) :
    res i (uninv F t) = uninv E (Module.finrank F E • t) := by
  obtain ⟨hu,h⟩ := restricted_frob _ (unram_prop F t) i
  change res i ((unram F t).symbol _) = _
  rw [Char.res_symbol, symbol_unram _ hu, h, unram_frob, ord_algebraMap, ord_uni, toAdd_pow]
  have one : (Multiplicative.ofAdd (1 : ℤ)).toAdd = 1 := rfl
  rw [one, nsmul_one, natCast_zsmul, ← mul_smul, localRam_mul_localDeg]

private lemma res_uninv_exists (t : QModZ) :
    ∃ s, res i (uninv F s) = uninv E t := by
  have := LocalFld.finiteDimensional F E
  let q := rep t / Module.finrank F E
  refine ⟨↑q, ?_⟩
  rw [res_uninv, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  unfold q
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'), coe_rep]

private lemma degree_descent (b : Br F) (hb : res i b ∈ (uninv E).range) :
    Module.finrank F E • b ∈ (uninv F).range := by
  have := LocalFld.finiteDimensional F E
  obtain ⟨t,ht⟩ := hb
  obtain ⟨s,hs⟩ := res_uninv_exists i t
  have h := smul_res_kernel i (uninv F s - b) (by rw [map_sub,hs,ht,sub_self])
  rw [smul_sub, sub_eq_zero, ← map_nsmul] at h
  exact ⟨_,h⟩

private lemma cyclic_kernel (χ : Char F) (hi : (GalAbs.restrict i).range = χ.hom.ker)
    (b : Br F) (hb : res i b = 0) : b ∈ (uninv F).range := by
  have := LocalFld.finiteDimensional F E
  have kern (x : Br F) (hx : res i x = 0) :
      Multiplicative.ofAdd x ∈ χ.symbolHom.range := by
    obtain ⟨y,rfl⟩ := (χ.res_eq_zero_iff_symbol i hi x).mp hx
    exact ⟨y,rfl⟩
  let f (t : QModZ.torsion χ.order) : χ.symbolHom.range :=
    ⟨.ofAdd (uninv F t), kern _ (by
      rw [res_uninv, χ.finrank_of_cut i hi, QModZ.mem_torsion.mp t.2,map_zero])⟩
  have : Finite χ.symbolHom.range :=
    Nat.finite_of_card_ne_zero (by rw [χ.card_symbol]; exact NeZero.ne _)
  have hf : Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h => Subtype.ext (uninv_injective F (congrArg Subtype.val h)),
     by rw [QModZ.card_torsion,χ.card_symbol]⟩
  obtain ⟨t,ht⟩ := hf.2 ⟨_,kern _ hb⟩
  exact ⟨t.val, congrArg (fun x : χ.symbolHom.range => x.val.toAdd) ht⟩

private lemma cyclic_descent (χ : Char F) (hi : (GalAbs.restrict i).range = χ.hom.ker)
    (b : Br F) (hb : res i b ∈ (uninv E).range) : b ∈ (uninv F).range := by
  obtain ⟨t,ht⟩ := hb
  obtain ⟨s,hs⟩ := res_uninv_exists i t
  have h := cyclic_kernel i χ hi (b - uninv F s) (by rw [map_sub,hs,ht,sub_self])
  rw [← sub_add_cancel b (uninv F s)]
  exact (uninv F).range.add_mem h ⟨_,rfl⟩

end Extension

lemma uninv_surjective (F : Type) [NontriviallyNormedField F] [LocalFld F] :
    Surjective (uninv F) := by
  intro b
  obtain ⟨n,hn⟩ := exists_cost b
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    by_cases hb : b = 0
    · exact ⟨0,(map_zero _).trans hb.symm⟩
    refine mem_of_forall_prime (uninv F).range b fun p hp => ?_
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨m,hlt,L,hL,i,hm,he⟩ := hn.decrease p hb
    have hv := ih m hlt L (res i b) hm
    rcases he with hd|⟨χ,hχ⟩
    · exact ⟨_,hd,degree_descent i b hv⟩
    · exact ⟨1,hp.not_dvd_one,(one_smul ℕ b).symm ▸ cyclic_descent i χ hχ b hv⟩

/-- Invariant of nonarchimedean local fields, normalized by arithmetic Frobenius. -/
def localInv (F : Type) [NontriviallyNormedField F] [LocalFld F] : Br F ≃+ QModZ :=
  (AddEquiv.ofBijective (uninv F) ⟨uninv_injective F, uninv_surjective F⟩).symm

lemma localInv_uninv (t : QModZ) : localInv F (uninv F t) = t :=
  (localInv F).apply_symm_apply _

lemma localInv_res [NormedAlgebra F E] (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
    (b : Br F) : localInv E (res i b) = Module.finrank F E • localInv F b := by
  obtain ⟨t,rfl⟩ := uninv_surjective F b
  rw [res_uninv, localInv_uninv, localInv_uninv]

lemma localInv_unram (χ : Char F) (hu : χ.Unram) (x : Fˣ) :
    localInv F (χ.symbol x) = (ord F x).toAdd • χ.val (localFrob F) := by
  rw [symbol_unram χ hu, localInv_uninv]

lemma localInv_symbol_range (χ : Char F) (t : QModZ) :
    (∃ x, localInv F (χ.symbol x) = t) ↔ ∃ g, χ.val g = t := by
  let A : AddSubgroup (Br F) := Subgroup.toAddSubgroup χ.symbolHom.range
  let B := A.map (localInv F).toAddMonoidHom
  have hc : Nat.card B = χ.order := by
    unfold B
    rw [AddSubgroup.card_map_of_injective]
    · exact χ.card_symbol
    · exact (localInv F).injective
  have : Finite B := Nat.finite_of_card_ne_zero (by rw [hc]; exact NeZero.ne _)
  change _ ↔ Multiplicative.ofAdd t ∈ χ.hom.range
  rw [χ.mem_range, ← QModZ.mem_torsion, ← hc, ← eq_torsion B]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,show χ.symbol x ∈ A from ⟨x,rfl⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,hx⟩ := hy
    exact ⟨x, congrArg (localInv F) hx⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br
