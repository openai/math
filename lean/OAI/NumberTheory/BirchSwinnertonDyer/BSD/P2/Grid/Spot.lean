module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
public import Mathlib.RingTheory.PowerSeries.Order

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins


namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

namespace BSD.P2.Grid

noncomputable section

open Real PowerSeries

structure Spot (F : Level) where
  v : FPlace F
  w : AbsPlace
  res : w.res F = Place.finite v
  ultra : IsNonarchimedean w.abs
  integral : ∀ {a : Qbar}, IsIntegral ℤ a → w.abs a ≤ 1

variable {F : Level}

def IntAt (F : Level) (a : Qbar) : Prop := a ∈ F.toIntermediateField ∧ IsIntegral ℤ a

namespace Spot

variable (S : Spot F) {a b : Qbar}

abbrev abs := S.w.abs
abbrev place := Place.finite S.v

def step : ℝ := log S.v.q / S.v.localDegree

def OK (a : Qbar) : Prop := a ∈ F.toIntermediateField ∧ S.abs a ≤ 1

lemma int_ok (h : IntAt F a) : S.OK a := ⟨h.1,S.integral h.2⟩

lemma zero_ok : S.OK 0 := ⟨zero_mem _, by rw [map_zero]; exact zero_le_one⟩

lemma one_ok : S.OK 1 := ⟨one_mem _, (map_one _).le⟩

def OKSeries (f : Qbar⟦X⟧) : Prop := ∀ n, S.OK (coeff n f)

variable {S} {f g : Qbar⟦X⟧}

lemma OK.add (ha : S.OK a) (hb : S.OK b) : S.OK (a+b) :=
  ⟨add_mem ha.1 hb.1, (S.ultra a b).trans (max_le ha.2 hb.2)⟩

lemma OK.neg (ha : S.OK a) : S.OK (-a) := ⟨neg_mem ha.1, (S.abs.map_neg a).trans_le ha.2⟩

lemma OK.sub (ha : S.OK a) (hb : S.OK b) : S.OK (a-b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

lemma OK.mul (ha : S.OK a) (hb : S.OK b) : S.OK (a*b) :=
  ⟨mul_mem ha.1 hb.1,
    (map_mul S.abs _ _).trans_le
      ((mul_le_of_le_one_left (S.abs.nonneg _) ha.2).trans hb.2)⟩

lemma OK.inv (ha : S.OK a) (h : S.abs a = 1) : S.OK a⁻¹ :=
  ⟨F.toIntermediateField.inv_mem ha.1, by rw [map_inv₀, h, inv_one]⟩

lemma OK.sum {I : Type*} {s : Finset I} {x : I → Qbar} (h : ∀ i ∈ s, S.OK (x i)) :
    S.OK (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ OK.add) S.zero_ok h

namespace OKSeries

lemma zero : S.OKSeries 0 := by intro n; rw [map_zero]; exact S.zero_ok

lemma one : S.OKSeries 1 := by
  intro n; rw [PowerSeries.coeff_one]; split
  · exact S.one_ok
  · exact S.zero_ok

lemma add (hf : S.OKSeries f) (hg : S.OKSeries g) : S.OKSeries (f+g) := by
  intro n; rw [map_add]; exact (hf n).add (hg n)

lemma smul (hf : S.OKSeries f) (ha : S.OK a) : S.OKSeries (a • f) := by
  intro n; rw [map_smul]; exact ha.mul (hf n)

lemma sum {I : Type*} {s : Finset I} {x : I → Qbar⟦X⟧} (h : ∀ i ∈ s, S.OKSeries (x i)) :
    S.OKSeries (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ add) zero h

lemma mul (hf : S.OKSeries f) (hg : S.OKSeries g) : S.OKSeries (f*g) := by
  intro n; rw [PowerSeries.coeff_mul]; exact OK.sum (fun _ _ ↦ (hf _).mul (hg _))

lemma pow (hf : S.OKSeries f) (n : ℕ) : S.OKSeries (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

end OKSeries

end Spot

structure Digits (S : Spot F) where
  k : Type
  [field : Field k]
  [fin : Finite k]
  card : Nat.card k = S.v.q
  red : Qbar → k
  zero : red 0 = 0
  one : red 1 = 1
  add {a b} : S.OK a → S.OK b → red (a+b) = red a + red b
  mul {a b} : S.OK a → S.OK b → red (a*b) = red a * red b
  zero_iff {a} : S.OK a → (red a = 0 ↔ S.abs a < 1)
  onto (x : k) : ∃ a, S.OK a ∧ red a = x
  clear (xs : Finset Qbar) : (∀ a ∈ xs, S.OK a) →
    ∃ d, IntAt F d ∧ S.abs d = 1 ∧ ∀ a ∈ xs, IntAt F (d*a)
  pos : 0 < S.step
  uniformizer : ∃ a ∈ F.toIntermediateField, S.abs a = exp (-S.step)
  jump {a} : a ∈ F.toIntermediateField → S.abs a < 1 → S.abs a ≤ exp (-S.step)

namespace Digits

attribute [instance] field fin

variable {S : Spot F} (D : Digits S) {a b : Qbar}

lemma unit_iff (ha : S.OK a) : D.red a ≠ 0 ↔ S.abs a = 1 :=
  (not_congr (D.zero_iff ha)).trans (by rw [not_lt]; exact ⟨ha.2.antisymm, fun h ↦ h.ge⟩)

lemma sub (ha : S.OK a) (hb : S.OK b) : D.red (a-b) = D.red a - D.red b := by
  rw [eq_sub_iff_add_eq, ← D.add (ha.sub hb) hb, sub_add_cancel]

lemma sum {I : Type*} {s : Finset I} {x : I → Qbar} (h : ∀ i ∈ s, S.OK (x i)) :
    D.red (∑ i ∈ s, x i) = ∑ i ∈ s, D.red (x i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, D.zero]
  | @insert i s hi ih =>
    have h' := fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, D.add (h i (by simp)) (Spot.OK.sum h'),
      ih h', Finset.sum_insert hi]

include D
lemma clear_family {I : Type*} [Finite I] {x : I → Qbar} (h : ∀ i, S.OK (x i)) :
    ∃ d, IntAt F d ∧ S.abs d = 1 ∧ ∀ i, IntAt F (d*x i) := by
  classical
  have := Fintype.ofFinite I
  obtain ⟨d,hd,hv,hx⟩ := D.clear (Finset.univ.image x) (by
    intro a ha; obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp ha; exact h i)
  exact ⟨d,hd,hv, fun i ↦ hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

end Digits

end

end BSD.P2.Grid

end

public section

namespace BSD.P2.Grid
open Filter

/-- Off any finite set of finite places. -/
@[expose] noncomputable def Spot.large (F : Level) : Filter (Spot F) := comap Spot.v cofinite

end BSD.P2.Grid

namespace BSD.P2.Grid.Spread

open Filter PowerSeries

variable {F : Level}

lemma tendsto_v : Tendsto Spot.v (Spot.large F) cofinite := tendsto_comap

lemma tendsto_place : Tendsto Spot.place (Spot.large F) cofinite :=
  (show Function.Injective (Place.finite (K := F)) from
    fun _ _ h ↦ Place.finite.inj h).tendsto_cofinite.comp tendsto_v

lemma abs_coe (S : Spot F) (a : F) : S.abs a = ‖algebraMap F S.place.Completion a‖ := by
  rw [S.w.abs_coe, S.res]

/-- Off finitely many places a pole is zero on the entire cell. -/
lemma eventually_off (p : Pole) :
    ∀ᶠ S in Spot.large F, ∀ w : AbsPlace, w.res F = S.place → p (.inl w) = 0 := by
  filter_upwards [tendsto_place.eventually (p.finite_baseSupport.biUnion
    (fun v _ ↦ F.finite_base v)).eventually_cofinite_notMem] with S h w hw
  by_contra ne
  exact h (Set.mem_biUnion (Pole.mem_baseSupport ne)
    (show S.place.below ℚ = w.base by rw [← hw,w.below]))

end BSD.P2.Grid.Spread

end

/-! Supply of good spots; discrete arithmetic at one. -/

namespace BSD.P2.Grid.Spread

open Filter NumberField Real

variable {F : Level} (S : Spot F)

public theorem large_neBot (F : Level) : (Spot.large F).NeBot := by
  apply comap_neBot
  intro t ht
  obtain ⟨v,hv⟩ := Filter.nonempty_of_mem ht
  obtain ⟨w,hw⟩ := AbsPlace.surjective_res F (.finite v)
  have h := AbsPlace.not_isArch_of_res hw
  exact ⟨⟨v,w,hw,AbsPlace.nonarch h,AbsPlace.abs_le_one h⟩,hv⟩

public theorem mass_le (v : Place F) : F.mass v ≤ 1 := by
  rw [← ENNReal.ofReal_le_one, ← AbsPlace.massSpec.measure_res,
    ← AbsPlace.massSpec.measure_base (v.below ℚ)]
  apply MeasureTheory.measure_mono
  intro x (h : x.res F = v)
  exact show x.base = v.below ℚ by rw [← h, x.below]

lemma qlog : 0 < log S.v.q := log_pos (by exact_mod_cast S.v.one_lt_q)

lemma LD : 0 < (S.v.localDegree : ℝ) := by exact_mod_cast S.v.localDegree_pos

public theorem step (F : Level) : Tendsto Spot.step (Spot.large F) atTop := by
  have deg : 0 < (F.degree : ℝ) := by exact_mod_cast F.degree_pos
  have q : Tendsto (fun S : Spot F ↦ S.v.q) (Spot.large F) atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [(FPlace.asIdeal_injective.tendsto_cofinite.comp tendsto_v).eventually
      (_root_.Ideal.finite_setOfPred_absNorm_le n).eventually_cofinite_notMem] with S h
    rw [S.v.q_eq]; exact (lt_of_not_ge h).le
  exact tendsto_atTop_mono (fun S ↦ div_le_div_of_nonneg_left (qlog S).le (LD S)
    ((div_le_one deg).mp (mass_le S.place)))
    ((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp q)).atTop_div_const deg)

open IsDedekindDomain.HeightOneSpectrum

lemma norm_coe (a : F) : S.abs a = ‖algebraMap F S.v.Completion a‖ := abs_coe S a

lemma uniformizer_norm {p : F} (hp : valuation F S.v.toPrime p = WithZero.exp (-1)) :
    S.abs p = exp (-S.step) := by
  have q : 0 < (S.v.q : ℝ) := by exact_mod_cast S.v.q_pos
  rw [← pow_left_inj₀ (S.abs.nonneg _) (exp_pos _).le S.v.localDegree_pos.ne',
    ← exp_nat_mul, mul_neg, Spot.step, mul_div_cancel₀ _ (LD S).ne', exp_neg,exp_log q,
    norm_coe,S.v.norm_pow_localDegree,FinitePlace.mk_apply,FinitePlace.norm_embedding',hp,S.v.q_eq,
    WithZeroMulInt.toNNReal_neg_apply]
  · change ((((Ideal.absNorm S.v.asIdeal : NNReal) ^ (-1 : ℤ)) : NNReal) : ℝ) = _
    simp
  · simp

lemma pred {w : WithZero (Multiplicative ℤ)} (h : w < 1) : w ≤ WithZero.exp (-1) := by
  by_cases e : w = 0
  · simp [e]
  rw [← WithZero.exp_log e, WithZero.exp_le_exp]
  rw [← WithZero.log_lt_log e one_ne_zero, WithZero.log_one] at h
  omega

lemma jump {a : F} (h : S.abs a < 1) : S.abs a ≤ exp (-S.step) := by
  obtain ⟨p,hp⟩ := valuation_exists_uniformizer F S.v.toPrime
  rw [← uniformizer_norm S hp, norm_coe, norm_coe, S.v.norm_algebraMap_le_iff,hp]
  rw [norm_coe,S.v.norm_lt_one_iff] at h
  exact pred h

lemma to_int (a : 𝓞 F) : IntAt F ((a : F) : Qbar) :=
  ⟨(a : F).prop, a.prop.map F.toIntermediateField.val⟩

lemma single_den {a : Qbar} (h : S.OK a) :
    ∃ d, IntAt F d ∧ S.abs d = 1 ∧ IntAt F (d*a) := by
  let x : F := ⟨a,h.1⟩
  obtain ⟨n,d,e⟩ := exists_primeCompl_mul_eq_of_integer S.v.toPrime x
    ((S.v.norm_le_one_iff _).mp ((norm_coe S x).symm.trans_le h.2))
  refine ⟨_,to_int d, ?_, ?_⟩
  · rw [norm_coe]
    exact (S.v.norm_algebraMap_int_le d).antisymm (not_lt.mp fun h ↦ d.prop
      ((S.v.norm_algebraMap_int_lt d).mp h))
  · rw [mul_comm]
    exact Eq.mpr (congrArg (fun t : F ↦ IntAt F t) e) (to_int n)

lemma clear (xs : Finset Qbar) (h : ∀ a ∈ xs, S.OK a) :
    ∃ d, IntAt F d ∧ S.abs d = 1 ∧ ∀ a ∈ xs, IntAt F (d*a) := by
  classical
  have mul : ∀ {a b}, IntAt F a → IntAt F b → IntAt F (a*b) :=
    fun ha hb ↦ ⟨mul_mem ha.1 hb.1,ha.2.mul hb.2⟩
  induction xs using Finset.induction with
  | empty => exact ⟨1,⟨one_mem _,isIntegral_one⟩,map_one _,by simp⟩
  | @insert a xs _ ih =>
    obtain ⟨d,hd,h1,hxs⟩ := ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)
    obtain ⟨e,he,h2,ha⟩ := single_den S (h a (by simp))
    refine ⟨d*e,mul hd he,by rw [map_mul,h1,h2,one_mul],?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · rw [mul_assoc]; exact mul hd ha
    · rw [mul_comm d,mul_assoc]; exact mul he (hxs _ hb)

open IsLocalRing

open Classical in
noncomputable def localize (a : Qbar) : LocalInt S.v.Completion :=
  if h : S.OK a then
    let x : F := ⟨a,h.1⟩
    ⟨algebraMap F S.v.Completion x,(norm_coe S x).symm.trans_le h.2⟩
  else 0

public theorem digits : Nonempty (Digits S) := by
  obtain ⟨p,hp⟩ := valuation_exists_uniformizer F S.v.toPrime
  exact ⟨{
    k := LocalRes S.v.Completion
    card := S.v.card_localRes
    red a := residue (LocalInt S.v.Completion) (localize S a)
    zero := by
      rw [← map_zero (residue (LocalInt S.v.Completion)), localize,_root_.dite_eq_left S.zero_ok]
      exact congrArg _ (Subtype.ext (map_zero (algebraMap F S.v.Completion)))
    one := by
      rw [← map_one (residue (LocalInt S.v.Completion)), localize,_root_.dite_eq_left S.one_ok]
      exact congrArg _ (Subtype.ext (map_one (algebraMap F S.v.Completion)))
    add {a b} ha hb := by
      rw [← map_add (residue (LocalInt S.v.Completion)),
        localize,_root_.dite_eq_left (ha.add hb),localize,_root_.dite_eq_left ha,localize,_root_.dite_eq_left hb]
      exact congrArg _ (Subtype.ext (map_add (algebraMap F S.v.Completion) ⟨a,ha.1⟩ ⟨b,hb.1⟩))
    mul {a b} ha hb := by
      rw [← map_mul (residue (LocalInt S.v.Completion)),
        localize,_root_.dite_eq_left (ha.mul hb),localize,_root_.dite_eq_left ha,localize,_root_.dite_eq_left hb]
      exact congrArg _ (Subtype.ext (map_mul (algebraMap F S.v.Completion) ⟨a,ha.1⟩ ⟨b,hb.1⟩))
    zero_iff {a} ha := by
      rw [residue_eq_zero_iff,LocalInt.mem_maximalIdeal_iff,localize,_root_.dite_eq_left ha]
      exact Iff.of_eq (congrArg (· < 1) (norm_coe S ⟨a,ha.1⟩).symm)
    onto x := by
      obtain ⟨a,e⟩ := S.v.residue_intMap_surjective x
      refine ⟨((a : F) : Qbar), S.int_ok (to_int a), ?_⟩
      rw [localize, _root_.dite_eq_left (S.int_ok (to_int a))]
      exact e
    clear := clear S
    pos := div_pos (qlog S) (LD S)
    uniformizer := ⟨_,p.prop,uniformizer_norm S hp⟩
    jump ha := jump S (a := ⟨_,ha⟩)
  }⟩

end BSD.P2.Grid.Spread

public section

namespace BSD.P2.Grid

open Filter

variable {F : Level}

instance : (Spot.large F).NeBot := Spread.large_neBot F

noncomputable def Spot.digits (S : Spot F) : Digits S := Classical.choice (Spread.digits S)

end BSD.P2.Grid
end
end OAI.NumberTheory.BirchSwinnertonDyer
