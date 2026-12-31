module

public import OAI.NumberTheory.Langlands.AdeleLevel
public import OAI.NumberTheory.Langlands.CFT.World
public import OAI.NumberTheory.Langlands.GlobalDescent
public import OAI.NumberTheory.Langlands.CFT.ExistenceAPI
public import OAI.NumberTheory.Langlands.CFT.LocalAPI
public import OAI.NumberTheory.Langlands.PNT.IndexBound.Index
public import OAI.NumberTheory.Langlands.RamificationIndices
import OAI.NumberTheory.Langlands.Place.ProductFormula
import OAI.NumberTheory.Langlands.SUnit
import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import OAI.NumberTheory.Langlands.CFT.Unram
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram
import OAI.NumberTheory.Langlands.FinPlace.Indices
import OAI.NumberTheory.Langlands.LocalGalois
import OAI.NumberTheory.Langlands.FinitePlace
import OAI.NumberTheory.Langlands.NormModulus
import OAI.NumberTheory.Langlands.OpenNumberField

/-! Truncating idèle classes by the tail product of unit groups. -/

open OAI.NumberTheory.Langlands

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open Function _root_.Filter

variable {K : Type} [Field K] [NumberField K]

def tail (s : Finset (Place K)) : Subgroup (Idele K) where
  carrier := {x | x ∈ Idele.level (s : Set (Place K)) ∧ ∀ v ∈ s, x v = 1}
  one_mem' := ⟨one_mem _, fun _ _ => rfl⟩
  mul_mem' {x y} h k := ⟨mul_mem h.1 k.1, fun v hv => by
    change x v * y v = 1
    rw [h.2 v hv, k.2 v hv, mul_one]⟩
  inv_mem' {x} h := ⟨inv_mem h.1, fun v hv => by change (x v)⁻¹ = 1; rw [h.2 v hv, inv_one]⟩

abbrev Tail (s : Finset (Place K)) : Subgroup (IdeleClass K) :=
  (tail s).map (IdeleClass.mk K)

abbrev Stage (s : Finset (Place K)) : Type :=
  IdeleClass K ⧸ Tail s

abbrev proj (s : Finset (Place K)) : IdeleClass K →* Stage s :=
  QuotientGroup.mk' _

/-- Local product at stage. -/
abbrev Head (s : Finset (Place K)) : Type :=
  (v : s) → (v : Place K).Compˣ

def head (s : Finset (Place K)) : Idele K →* Head s :=
  MonoidHom.pi fun v => (Idele.eval v.val).toMonoidHom

variable {s : Finset (Place K)}

theorem mem_tail {x : Idele K} :
    x ∈ tail s ↔ x ∈ Idele.level s ∧ head s x = 1 :=
  and_congr_right' ⟨fun h => funext fun v => h _ v.2, fun h v hv => congrFun h ⟨v,hv⟩⟩

theorem mem_tail' {x : Idele K} :
    x ∈ tail s ↔ ∀ v, x v ∈ v.ringUnits ∧ (v ∈ s → x v = 1) := by
  constructor
  · intro h v
    refine ⟨?_, h.2 v⟩
    by_cases hv : v ∈ s
    · rw [h.2 v hv]; exact one_mem _
    exact h.1 v hv
  · intro h
    exact ⟨fun v _ => (h v).1, fun v => (h v).2⟩

theorem head_principal_injective (hs : s.Nonempty) :
    Injective ((head s).comp (Idele.principal K)) := by
  intro a b h
  obtain ⟨v,hv⟩ := hs
  apply Units.ext
  apply (algebraMap K v.Comp).injective
  exact congrArg Units.val (congrFun h ⟨v,hv⟩)

def tailMk (s : Finset (Place K)) : tail s →* IdeleClass K :=
  (IdeleClass.mk K).toMonoidHom.comp (tail s).subtype

theorem tailMk_injective (hs : s.Nonempty) : Injective (tailMk s) := by
  refine (injective_iff_map_eq_one _).mpr ?_
  rintro ⟨x, hx⟩ h
  obtain ⟨a, rfl⟩ := (IdeleClass.mk_eq_one x).mp h
  have : a = 1 := head_principal_injective hs (by rw [map_one]; exact (mem_tail.mp hx).2)
  exact Subtype.ext ((congrArg _ this).trans (map_one _))

def expand (s : Finset (Place K)) : Head s →* Idele K :=
  MonoidHom.mk' (fun x => ∏ v : s, Idele.single v.1 (x v)) fun x y => by
    simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

theorem head_expand (x : Head s) : head s (expand s x) = x := by
  funext v
  change Idele.eval v.1 (∏ w : s, Idele.single w.1 (x w)) = _
  rw [map_prod, Fintype.prod_eq_single v]
  · simp
  · intro w hw
    exact Idele.single_of_ne (Subtype.coe_injective.ne hw.symm) _

theorem expand_notMem (x : Head s) {v} (hv : v ∉ s) : expand s x v = 1 := by
  change Idele.eval v (∏ w : s, Idele.single w.1 (x w)) = _
  rw [map_prod]
  refine Finset.prod_eq_one fun w _ => Idele.single_of_ne ?_ _
  exact ne_of_mem_of_not_mem w.2 hv |>.symm

theorem expand_level (x : Head s) : expand s x ∈ Idele.level s := by
  intro v hv
  rw [expand_notMem x hv]
  exact one_mem _

def diag (s : Finset (Place K)) : sUnits (s : Set (Place K)) →* Head s :=
  ((head s).comp (Idele.principal K)).comp (sUnits _).subtype

theorem diag_injective (hs : s.Nonempty) : Injective (diag s) :=
  (head_principal_injective hs).comp Subtype.val_injective

def onto (s : Finset (Place K)) : Head s →* Stage s :=
  (proj s).comp ((IdeleClass.mk K).toMonoidHom.comp (expand s))

theorem proj_one (x : IdeleClass K) : proj s x = 1 ↔ x ∈ Tail s :=
  QuotientGroup.eq_one_iff _

theorem proj_surjective (s : Finset (Place K)) : Surjective (proj s) :=
  QuotientGroup.mk'_surjective _

theorem onto_head {x : Idele K} (hx : x ∈ Idele.level (s : Set (Place K))) :
    onto s (head s x) = proj s (IdeleClass.mk K x) := by
  change proj s (IdeleClass.mk K (expand s (head s x))) = _
  rw [← div_eq_one, ← map_div, proj_one, ← map_div]
  refine ⟨_, mem_tail.mpr ⟨div_mem (expand_level _) hx, ?_⟩, rfl⟩
  rw [map_div, head_expand, div_eq_one]

theorem onto_surjective (hs : IdeleClass.level (s : Set (Place K)) = ⊤) :
    Surjective (onto s) := by
  intro z
  obtain ⟨z, rfl⟩ := proj_surjective s z
  have : z ∈ IdeleClass.level (s : Set (Place K)) := hs.ge trivial
  obtain ⟨x,hx,rfl⟩ := IdeleClass.mem_level.mp this
  exact ⟨_, onto_head hx⟩

theorem diag_range : (diag s).range = (onto s).ker := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    rw [MonoidHom.mem_ker]
    exact (onto_head a.2).trans (by rw [IdeleClass.mk_principal, map_one])
  · intro x hx
    obtain ⟨t, ht, he⟩ := (proj_one (s := s) (IdeleClass.mk K (expand s x))).mp hx
    obtain ⟨a, ha⟩ := (IdeleClass.mk_eq_one (expand s x / t)).mp (by
      rw [map_div, div_eq_one]; exact he.symm)
    refine ⟨⟨a, mem_sUnits.mpr (ha.symm ▸ div_mem (expand_level _) ht.1)⟩, ?_⟩
    change head s (Idele.principal K a) = _
    rw [ha, map_div, head_expand, (mem_tail.mp ht).2, div_one]

end OAI.NumberTheory.Langlands.CFT.Global

end
end

/-!
The Fredholm ratio of a sufficiently large class stage under p-th powers is p.
Combines S-unit rank, local power index, and product formula.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open Function _root_.Filter

variable {K : Type} [Field K] [NumberField K]

open GroupTheory.Langlands.Fredholm _root_.NumberField

private theorem powQ_free (p : ℕ) (hp : p ≠ 0)
    (M : Type) [AddCommGroup M] [Module ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M] :
    powQ p (Multiplicative M) = p ^ Module.finrank ℤ M := by
  let e : Multiplicative M ≃* (Fin (Module.finrank ℤ M) → Multiplicative ℤ) :=
    (Module.finBasis ℤ M).equivFun.toAddEquiv.toMultiplicative.trans
      (MulEquiv.piMultiplicative _)
  rw [powQ_iso p e, powQ_pi]
  simp [powQ_int hp]

private theorem powQ_fg (p : ℕ) (hp : p ≠ 0)
    (M : Type) [AddCommGroup M] [Module.Finite ℤ M] :
    powQ p (Multiplicative M) = p ^ Module.finrank ℤ M := by
  let T := Submodule.torsion ℤ M
  have : Finite T := Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion ..)
  let : Module ℤ (M ⧸ T) := Submodule.Quotient.module _
  have : Module.Finite ℤ (M ⧸ T) := Module.Finite.of_surjective T.mkQ T.mkQ_surjective
  have : Module.Free ℤ (M ⧸ T) := Module.free_of_finite_type_torsion_free'
  let f := T.subtype.toAddMonoidHom.toMultiplicative
  let g := T.mkQ.toAddMonoidHom.toMultiplicative
  rw [powQ_exact p f g T.subtype_injective T.mkQ_surjective, powQ_finite, one_mul,
    powQ_free p hp, finrank_quotient_eq_of_le_torsion le_rfl]
  · ext x
    exact show x.toAdd ∈ LinearMap.range T.subtype ↔ x.toAdd ∈ LinearMap.ker T.mkQ by simp
  · left; rw [powQ_finite]; exact one_ne_zero

variable {p : ℕ}

/-- Sufficiently large w.r.t. p. -/
structure Good (p : ℕ) (s : Finset (Place K)) : Prop where
  arch : ∀ v : InfinitePlace K, v.toPlace ∈ s
  level : IdeleClass.level (s : Set (Place K)) = ⊤
  outside : ∀ v ∉ s, modulus v.Comp p = 1

theorem eventually_outside {α : Type*} {P : α → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ s : Finset α in atTop, ∀ v ∉ s, P v := by
  have fin : {v | ¬ P v}.Finite := h
  filter_upwards [eventually_finset_atTop_subset fin.toFinset] with s hs v hv
  by_contra h'
  exact hv (hs (fin.mem_toFinset.mpr h'))

theorem eventually_good (K : Type) [Field K] [NumberField K] (hp : p ≠ 0) :
    ∀ᶠ s : Finset (Place K) in atTop, Good p s := by
  have h : ∀ᶠ v : Place K in cofinite, modulus v.Comp p = 1 := by
    simpa only [map_natCast] using Place.eventually_modulus_eq_one
      (K := K) (Nat.cast_ne_zero.mpr hp)
  filter_upwards [eventually_all.mpr (fun v : InfinitePlace K =>
      eventually_finset_mem_atTop v.toPlace),
    IdeleClass.eventually_level_eq_top K, eventually_outside h]
    with s ha hl ho
  exact ⟨ha, hl, ho⟩

namespace Good

variable {s : Finset (Place K)}

theorem nonempty (hs : Good p s) : s.Nonempty :=
  ⟨_, hs.arch (Classical.ofNonempty)⟩

theorem powQ_units (hs : Good p s) (hp : p ≠ 0) :
    powQ p (sUnits (s : Set (Place K))) = p ^ (s.card - 1) := by
  have ha : ∀ v : InfinitePlace K, v.toPlace ∈ (s : Set (Place K)) := hs.arch
  have := sUnits.finite ha
  have h := powQ_fg p hp (Additive (sUnits (s : Set (Place K))))
  rw [sUnits.finrank ha, show Fintype.card (s : Set (Place K)) = s.card by simp] at h
  exact h

theorem powQ_head (hs : Good p s) (hpw : Local.PowerLaw) (hp : p.Prime) :
    powQ p (Head s) = p ^ s.card := by
  let m := fun v : Place K => (modulus v.Comp p : ℝ)
  have h : ∏ᶠ v, m v = 1 := by
    simpa only [m, map_natCast] using Place.product_formula_real
      (K := K) (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hsupp : mulSupport m ⊆ (s : Set (Place K)) := by
    intro v hv
    by_contra h'
    exact hv (by simp [m, hs.outside v h'])
  have h' : ∏ v : s, m v.1 = 1 :=
    (s.prod_attach m).trans ((finprod_eq_prod_of_mulSupport_subset m hsupp).symm.trans h)
  unfold Head
  rw [powQ_pi]
  simp only [hpw _ p hp, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  change _ / (∏ v : s, m v.1) = _
  rw [h', div_one]

theorem rate (hs : Good p s) (hpw : Local.PowerLaw) (hp : p.Prime) :
    powQ p (Stage s) = p := by
  have he : (p : ℝ) ^ (s.card - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  apply mul_left_cancel₀ he
  calc
    _ = powQ p (Head s) := by
      rw [powQ_exact p (diag s) (onto s) (diag_injective hs.nonempty)
        (onto_surjective hs.level) diag_range, hs.powQ_units hp.ne_zero]
      left; rw [hs.powQ_units hp.ne_zero]; exact he
    _ = _ := by
      rw [hs.powQ_head hpw hp, ← pow_succ, Nat.sub_add_cancel hs.nonempty.card_pos]

end Good

end OAI.NumberTheory.Langlands.CFT.Global

end
end

/-! Openness and upper bound for norm groups. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open Function _root_.Filter

variable {K : Type} [Field K] [NumberField K]

open _root_.NumberField GroupTheory.Langlands.Fredholm

variable {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
  {f : K →+* L}

/-- Finite and unramified. -/
def MildAt (v : Place K) (w : Place L) : Prop :=
  ∃ (a : FinPlace K) (b : FinPlace L), v = a.toPlace ∧ w = b.toPlace ∧
    ramIndex a.Comp b.Comp = 1

def Mild (f : K →+* L) (v : Place K) : Prop :=
  ∀ w : Place L, w.restrict f = v → MildAt v w

theorem eventually_mild (f : K →+* L) : ∀ᶠ v in cofinite, Mild f v := by
  let := f.toAlgebra
  rw [Place.eventually_iff_finite]
  filter_upwards [FinPlace.almost_every_unram f] with v hv
  rintro (w | w) h
  · have hw : w.restrict (algebraMap K L) = v := Place.finite.inj h
    exact ⟨_, _, rfl, rfl, (FinPlace.ramIndex_comp hw).trans (hv w hw)⟩
  · cases h

open _root_.RestrictedProduct Langlands.RestrictedProduct in
theorem mem_of_closed_single {H : Subgroup (IdeleClass K)}
    (hc : IsClosed (H : Set (IdeleClass K))) {x : Idele K}
    (hx : ∀ v, IdeleClass.single v (x v) ∈ H) :
    IdeleClass.mk K x ∈ H := by
  classical
  let y := Idele.equiv K x
  let g := (IdeleClass.mk K).comp
    ⟨(Idele.equiv K).symm.toMulEquiv.toMonoidHom, (Idele.equiv K).symm.continuous⟩
  suffices g y ∈ H by
    change IdeleClass.mk K ((Idele.equiv K).symm (Idele.equiv K x)) ∈ H at this
    simpa using this
  refine hc.mem_of_tendsto ((g.continuous.tendsto y).comp (tendsto_mulCut y))
    (Eventually.of_forall fun s => ?_)
  change g (mulCut (s : Set (Place K)) y) ∈ H
  induction s using Finset.induction with
  | empty => simp
  | @insert v s hv ih =>
    rw [Finset.coe_insert, mulCut_insert hv, map_mul]
    exact mul_mem (hx v) ih

theorem normGroup_closed (f : K →+* L) : IsClosed (normGroup f : Set (IdeleClass K)) := by
  have h : IsProperMap (IdeleClass.norm f) := isProperMap_of_comp_of_t2
    (IdeleClass.norm f).continuous (show Continuous (IdeleClass.time K) from (IdeleClass.time K).continuous) (by
      rw [show _ ∘ _ = _ from funext (IdeleClass.time_norm f)]
      exact IdeleClass.isProperMap_time L)
  exact h.isClosedMap.isClosed_range

theorem normGroup_comp (f : K →+* L) (g : L →+* M) :
    normGroup (g.comp f) ≤ normGroup f := by
  rintro _ ⟨x,rfl⟩; exact ⟨_, (IdeleClass.norm_comp g f x).symm⟩

theorem normGroup_pow (f : K →+* L) (x : IdeleClass K) : x ^ f.degree ∈ normGroup f :=
  ⟨_, IdeleClass.norm_map _ _⟩

theorem normGroup_single {v : Place K} {w : Place L} (hw : w.restrict f = v) {x : v.Compˣ}
    (hx : x ∈ (Place.map f hw).normUnits.range) : IdeleClass.single v x ∈ normGroup f := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_, IdeleClass.norm_single _ hw y⟩

theorem tail_norm_of_mild [LocalFormation] (hf : f.IsGalois) {s : Finset (Place K)}
    (hs : ∀ v ∉ s, Mild f v) : Tail s ≤ normGroup f := by
  rintro _ ⟨x,hx,rfl⟩
  refine mem_of_closed_single (normGroup_closed _) fun v => ?_
  by_cases hv : v ∈ s
  · rw [hx.2 v hv, map_one]; exact one_mem _
  obtain ⟨w,hw⟩ := Place.restrict_surjective f v
  obtain ⟨v,w,rfl,rfl,hr⟩ := hs v hv w hw
  apply normGroup_single hw
  rw [Local.unram_norm_iff (Place.continuous_map _ _) (Place.isGalois_map hf hw) hr,
    (v.mem_ringUnits_iff_ordInt _).mp (hx.1 _ hv)]
  exact dvd_zero _

theorem eventually_tail_norm [LocalFormation] (f : K →+* L) :
    ∀ᶠ s in atTop, Tail s ≤ normGroup f := by
  obtain ⟨M,_,_,j,h⟩ := overextension f
  filter_upwards [eventually_outside (eventually_mild (j.comp f))] with s hs
  exact (tail_norm_of_mild h hs).trans (normGroup_comp f j)

theorem eventually_rate (K : Type) [Field K] [NumberField K] (hpw : Local.PowerLaw)
    (n : ℕ) (hn : 0 < n) : ∀ᶠ s : Finset (Place K) in atTop, powQ n (Stage s) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · subst n
      refine Eventually.of_forall fun s => ?_
      rw [Nat.cast_one]
      apply ratio_bijective
      change Bijective (fun x : Stage s => x ^ 1)
      simp only [pow_one]; exact bijective_id
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd he
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    filter_upwards [eventually_good K hp.ne_zero,
      ih m (by simpa using (Nat.mul_lt_mul_right hm).mpr hp.one_lt) hm] with s hs he
    have hp' := hs.rate hpw hp
    unfold powQ at *
    rw [show (powMonoidHom (p*m) : Stage s →* _) =
      (powMonoidHom m).comp (powMonoidHom p) from MonoidHom.ext (fun x => pow_mul x p m),
      ratio_comp, hp', he, Nat.cast_mul]
    left; rw [hp']; exact Nat.cast_ne_zero.mpr hp.ne_zero

open Subgroup

theorem proj_index {s : Finset (Place K)} {H : Subgroup (IdeleClass K)} (h : Tail s ≤ H) :
    (H.map (proj s)).index = H.index := by
  rw [index_map, MonoidHom.range_eq_top.mpr (proj_surjective s)]
  rw [show (proj s).ker = Tail s from QuotientGroup.ker_mk' _, sup_eq_left.mpr h,
    index_top, mul_one]

theorem norm_index_ne [LocalFormation] (hpw : Local.PowerLaw) (f : K →+* L) :
    (normGroup f).index ≠ 0 := by
  classical
  have hd := f.finite_of_numberField.degree_pos
  obtain ⟨s,hs,he⟩ := ((eventually_tail_norm f).and (eventually_rate K hpw _ hd)).exists
  have hn : powQ f.degree (Stage s) ≠ 0 := by rw [he]; exact Nat.cast_ne_zero.mpr hd.ne'
  rw [← proj_index hs]
  refine ne_zero_of_dvd_ne_zero ((ratio_ne_zero _).mp hn).1 (index_dvd_of_le ?_)
  rintro _ ⟨x,rfl⟩
  obtain ⟨x,rfl⟩ := proj_surjective s x
  exact ⟨_, normGroup_pow f x, map_pow ..⟩

theorem norm_open [LocalFormation] (hpw : Local.PowerLaw) : GlobalNormOpen := by
  refine ⟨fun f => ?_⟩
  have : (normGroup f).FiniteIndex := ⟨norm_index_ne hpw f⟩
  exact isOpen_of_isClosed_of_finiteIndex _ (normGroup_closed _)

theorem normUnits_map {F E : Type} [Field F] [Field E] (i : F →+* E) (x : Fˣ) :
    i.normUnits (Units.map i.toMonoidHom x) = x ^ i.degree := by
  let := i.toAlgebra
  apply Units.ext
  exact Algebra.norm_algebraMap (S := E) (x : F)

theorem norm_degreeOne (f : K →+* L) :
    ∀ᶠ w : FinPlace L in degreeOne L, ∀ x,
      IdeleClass.single (w.restrict f).toPlace x ∈ normGroup f := by
  let := f.toAlgebra
  change ∀ᶠ w : FinPlace L in degreeOne L, ∀ x,
    IdeleClass.single (w.restrict (algebraMap K L)).toPlace x ∈ normGroup (algebraMap K L)
  filter_upwards [eventually_degreeOne,
    (FinPlace.almost_every_ramIdx (algebraMap K L)).degreeOne] with w hw hr x
  have hd : w.inertiaDeg K = 1 :=
    Nat.Prime.eq_one_of_pow (x := (w.restrict (algebraMap K L)).q) (by
      rw [FinPlace.q_pow_inertiaDeg rfl, hw]
      exact w.p.property)
  apply normGroup_single (w := w.toPlace)
    (v := (w.restrict (algebraMap K L)).toPlace) rfl
  exact ⟨_, (normUnits_map _ x).trans (by
    rw [FinPlace.degree_map (K := K) (w := w) rfl, hd,
      show w.ramIdx K = 1 from hr, mul_one, pow_one])⟩

theorem upper [GlobalNormOpen] [PNT.IndexBound] (f : K →+* L) :
    (normGroup f).index ≤ f.degree := by
  let := f.toAlgebra
  exact PNT.IndexBound.upper K L _ (GlobalNormOpen.isOpen f) (norm_degreeOne f)

end OAI.NumberTheory.Langlands.CFT.Global
