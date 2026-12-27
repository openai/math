module
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Field.Ultra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Poles
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAbsolute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Completion
import Mathlib.Analysis.Normed.Algebra.GelfandMazur

/-! Pole dictionary, including levels and absolute places. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

open NumberField

@[instance_reducible] def level : Level ≃ P2.Level where
  toFun F := ⟨{ toIntermediateField := F.K, finiteDimensional := inferInstance, isGalois := F.normal }, ⟨fun _ => InfinitePlace.not_isReal_iff_isComplex.mp
    fun h => F.imaginary.false (InfinitePlace.embedding_of_isReal h)⟩⟩
  invFun F := ⟨F.toIntermediateField, by
    refine ⟨fun f => ?_⟩
    apply InfinitePlace.not_isReal_of_mk_isComplex
      (φ := Complex.ofRealHom.comp f) (F.isTotallyComplex.isComplex _)
    rw [ComplexEmbedding.isReal_iff]
    ext; simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma res_eq (F : Level) (g) : (level F).res g = F.res g := rfl

/-! ## Places -/

lemma Padic.nat_le {p : ℕ} {v} (h : Padic p v) (n : ℕ) : v n ≤ 1 := by
  have : Fact p.Prime := ⟨h.1⟩
  rw [h.2, ← Padic.eq_padicNorm, Rat.cast_natCast]
  exact isUltrametricDist_iff_forall_norm_natCast_le_one.mp inferInstance n

lemma Padic.not_arch {p : ℕ} {v} (h : Padic p v) : ¬Arch v := by
  intro k
  have := h.nat_le 2
  rw [k] at this
  norm_num at this


lemma Padic.unique {p q : ℕ} {v} (h : Padic p v) (k : Padic q v) : p = q := by
  have : Fact p.Prime := ⟨h.1⟩
  have : Fact q.Prime := ⟨k.1⟩
  have e := (h.2 p).symm.trans (k.2 p)
  rw [← Padic.eq_padicNorm, ← Padic.eq_padicNorm, Rat.cast_natCast, Rat.cast_natCast] at e
  have hlt := Padic.norm_natCast_lt_one_iff.mpr (dvd_refl p)
  rw [e, Padic.norm_natCast_lt_one_iff] at hlt
  exact ((Nat.prime_dvd_prime_iff_eq k.1 h.1).mp hlt).symm

variable {K : Type} [Field K]

lemma lift_arch [CharZero K] (a : AbsoluteValue K ℝ)
    (ha : Arch (fun x => a (x : K))) :
    ∃ j : K →+* ℂ, ∀ x, ‖j x‖ = a x := by
  let := a.toNormedField
  let F := UniformSpace.Completion K
  let i : K →+* F := UniformSpace.Completion.coeRingHom
  have hi (x) : ‖i x‖ = a x := UniformSpace.Completion.norm_coe x
  obtain ⟨f,hf,_⟩ := BSD.exists_extend_norm (E := F) (Rat.castHom ℝ) Rat.denseRange_cast
    (i.comp (Rat.castHom K)) (by intro x; exact (hi _).trans (ha x))
  let := f.toAlgebra
  let : NormedAlgebra ℝ F := {
    norm_smul_le x y := by
      rw [Algebra.smul_def, norm_mul]
      exact le_of_eq (congrArg (· * ‖y‖) (hf x)) }

  have : Algebra.IsAlgebraic ℝ F := by
    constructor
    intro x
    obtain ⟨f,hf,h⟩ := NormedAlgebra.Real.exists_isMonicOfDegree_two_and_aeval_eq_zero x
    exact ⟨f,hf.ne_zero,h⟩
  let j : F →ₐ[ℝ] ℂ := IsAlgClosed.lift
  exact ⟨j.toRingHom.comp i, fun x => (BSD.norm_algHom j (i x)).trans (hi x)⟩

variable [NumberField K] [Places K]

lemma at_finite (v : FPlace K) : Padic v.p (fun x => v.abs (x : K)) := by
  refine ⟨v.p.prop, fun x => ?_⟩
  dsimp only
  rw [FPlace.abs_apply, ← Padic.eq_padicNorm, map_ratCast,
    ← map_ratCast (algebraMap ℚ_[v.p] v.Completion), norm_algebraMap']

lemma at_infinite (v : IPlace K) : Arch (fun x => v.abs (x : K)) := by
  intro x
  dsimp only
  rw [IPlace.abs_eq, ← IPlace.norm_complexEmbedding, map_ratCast,
    ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

def valPlace (v : BSD.Place K) : Place K :=
  ⟨v.abs, by
    cases v with
    | finite v => exact .inr ⟨_, at_finite v⟩
    | infinite v => exact .inl (at_infinite v)⟩

lemma bijective_valPlace : Function.Bijective (valPlace (K := K)) := by
  refine ⟨fun _ _ h => BSD.Place.abs_injective (congrArg Subtype.val h), ?_⟩
  rintro ⟨a,h|⟨p,h⟩⟩
  · obtain ⟨j,hj⟩ := lift_arch a h
    refine ⟨.infinite (IPlace.equivInfinite.symm (.mk j)), Subtype.ext ?_⟩
    change (IPlace.equivInfinite.symm (.mk j)).abs = a
    ext x
    rw [IPlace.abs_eq, IPlace.toInfinite, Equiv.apply_symm_apply]
    exact hj x
  · have : Fact p.Prime := ⟨h.1⟩
    have hu : IsNonarchimedean a := by
      let := a.toNormedField
      have : IsUltrametricDist K :=
        isUltrametricDist_iff_forall_norm_natCast_le_one.mpr
          fun n => by change a n ≤ 1; simpa using h.nat_le n
      exact fun x y => IsUltrametricDist.norm_add_le_max x y
    have ha : a (p : K) = (p : ℝ)⁻¹ := by
      simpa [← Padic.eq_padicNorm, Padic.norm_p] using h.2 p
    obtain ⟨v,hv⟩ := FPlace.exists_abs a hu ⟨p,h.1⟩ ha
    exact ⟨.finite v, Subtype.ext hv⟩

def places : BSD.Place K ≃ Place K :=
  Equiv.ofBijective _ bijective_valPlace

lemma base_places (v : BSD.Place K) : base (places v) = (v.below ℚ).abs :=
  funext (v.abs_algebraMap ·)

lemma places_symm_val (v : Place K) : (places.symm v).abs = v.val :=
  congrArg Subtype.val (places.apply_symm_apply v)


lemma mass_places (F : Level) (v : BSD.Place F) :
    placeMass F (places v) = (level F).mass v := by
  rw [placeMass, one_div, P2.Level.mass_eq_card]
  congr 2
  exact (Nat.card_congr (places.subtypeEquiv (fun _ => by
    rw [base_places, base_places, DFunLike.coe_fn_eq, BSD.Place.abs_injective.eq_iff]))).symm

/-! ## Absolute places -/

lemma res_abs (w : P2.AbsPlace) {F : P2.Level} (x : F) :
    w.abs x = (w.res F).abs x :=
  w.abs_coe x

lemma abs_rat (w : P2.AbsPlace) (x : ℚ) : w.abs x = w.base.abs x := by
  let F := (Classical.ofNonempty : P2.Level)
  rw [← w.below F, ← BSD.Place.abs_algebraMap, ← res_abs]
  exact congrArg w.abs (map_ratCast F.toIntermediateField.val x).symm

def valAbsolute (w : P2.AbsPlace) : Place Qbar :=
  ⟨w.abs, by
    simp_rw [abs_rat]
    simpa [places,valPlace] using (places w.base).property⟩

def resPlace (w : Place Qbar) (j : K →+* Qbar) : Place K :=
  ⟨w.val.comp j.injective, by
    change Arch (fun x => w.val (j x)) ∨ ∃ p, Padic p (fun x => w.val (j x))
    simpa only [map_ratCast] using w.property⟩

lemma bijective_valAbsolute : Function.Bijective valAbsolute := by
  constructor
  · intro w v h
    have : w.abs = v.abs := congrArg Subtype.val h
    exact P2.AbsPlace.ext (fun F => BSD.Place.ext_abs fun x => by
      rw [← res_abs, ← res_abs, this])
  · intro w
    let b := resPlace w (Rat.castHom Qbar)
    let r (F : P2.Level) := resPlace w F.toIntermediateField.val.toRingHom
    refine ⟨⟨places.symm b,w.val,fun F => places.symm (r F),?_,?_⟩,Subtype.ext rfl⟩
    · intro F
      exact BSD.Place.ext_abs (fun x => by
        rw [← BSD.Place.abs_algebraMap, places_symm_val, places_symm_val]
        exact congrArg w.val (map_ratCast F.toIntermediateField.val x))
    · intro F x
      change _ = (places.symm (r F)).abs x
      rw [places_symm_val]
      rfl

def absolute : P2.AbsPlace ≃ Place Qbar := Equiv.ofBijective _ bijective_valAbsolute

lemma base_absolute (w : P2.AbsPlace) : base (absolute w) = w.base.abs :=
  funext (abs_rat w)


lemma arch_absolute (w : P2.AbsPlace) :
    Arch (base (absolute w)) ↔ w.IsArch := by
  refine ⟨?_, fun h => h.abs_ratCast⟩
  rw [base_absolute, P2.AbsPlace.IsArch]
  exact fun h => BSD.Place.ext_abs fun x =>
    (h x).trans (by simpa using (at_infinite ratInf x).symm)

lemma absolute_res (w : P2.AbsPlace) (F : Level) (v : BSD.Place F) :
    (∀ x : F, (absolute w).val x = (places v).val x) ↔ w.res (level F) = v := by
  change (∀ x : level F, w.abs x = v.abs x) ↔ _
  simp_rw [res_abs]
  exact ⟨fun h => BSD.Place.ext_abs h, by rintro rfl _; rfl⟩

/-! ## Poles -/

def clock : P2.TimeAxis ≃ Time := P2.TimeType.equivProd

def labels : P2.Label ≃ Label := Equiv.sumCongr absolute clock

def bands : Band ≃ P2.TimeCell where
  toFun c := ⟨level c.F,c.g,c.a,c.b,c.lt⟩
  invFun c := ⟨level.symm c.F,c.g,c.a,c.b,c.lt⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma mem_band (c : Band) (z) : clock z ∈ c.set ↔ z ∈ (bands c).set := Iff.rfl

def cells : Cell → P2.Cell
  | .time c => .time (bands c)
  | .place F v => .place (level F) (places.symm v)

lemma cells_place (F : Level) (v : BSD.Place F) :
    cells (.place F (places v)) = .place (level F) v := by
  exact congrArg (P2.Cell.place (level F)) (places.symm_apply_apply v)

lemma cells_surjective : Function.Surjective cells := by
  rintro (⟨F,v⟩ | c)
  · obtain ⟨F,rfl⟩ := level.surjective F
    exact ⟨_,cells_place _ v⟩
  · exact ⟨.time (bands.symm c), rfl⟩

lemma mass_cells (c : Cell) : c.mass = (cells c).mass := by
  cases c with
  | time => rfl
  | place F v =>
    obtain ⟨v,rfl⟩ := places.surjective v
    rw [cells_place]
    exact mass_places F v


lemma mem_cell (c : Cell) (l) : labels l ∈ c.set ↔ l ∈ (cells c).set := by
  cases c with
  | time =>
    cases l <;> simp [labels,Cell.set,cells,P2.Cell.set,mem_band]
  | place F v =>
    obtain ⟨v,rfl⟩ := places.surjective v
    rw [cells_place]
    cases l <;> simp [labels,Cell.set,P2.Cell.set,-Subtype.forall,absolute_res]

lemma mem_infinity (l) :
    labels l ∈ infinity ↔ l ∈ P2.Label.baseSet (.infinite ratInf) := by
  cases l <;>
    simp [labels,infinity,P2.Label.baseSet,arch_absolute,P2.AbsPlace.IsArch]

lemma cell_indicator (c : Cell) : c.pole.val ∘ labels = (cells c).pole.toFun := by
  ext l
  simp [Cell.pole,P2.Cell.pole,Set.indicator]
  classical
  exact ite_cond_congr (propext (mem_cell c l))

lemma infinity_indicator : H.val ∘ labels = P2.Pole.H.toFun := by
  ext l
  simp [H,P2.Pole.H,P2.Pole.atBase,Set.indicator]
  classical
  exact ite_cond_congr (propext (mem_infinity l))


lemma generated (p : Pole) : P2.Pole.Generated (p.val ∘ labels) := by
  refine Submodule.span_induction (p := fun x _ => P2.Pole.Generated (x ∘ labels))
    ?_ .zero (fun _ _ _ _ => P2.Pole.Generated.map₂ _ (add_zero _))
    (fun r _ _ h => P2.Pole.Generated.map₂ (fun a _ => r * a) (mul_zero _) h h) p.property
  rintro x (rfl | ⟨c,rfl⟩)
  · change P2.Pole.Generated (H.val ∘ labels)
    rw [infinity_indicator]
    exact P2.Pole.H.generated
  · change P2.Pole.Generated (c.pole.val ∘ labels)
    rw [cell_indicator]
    exact (cells c).pole.generated

def poles : Pole →ₗ[ℝ] P2.Pole where
  toFun p := ⟨_,generated p⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma poles_apply (p : Pole) (l) : poles p l = p.val (labels l) := rfl

@[simp] lemma poles_cell (c : Cell) : poles c.pole = (cells c).pole :=
  P2.Pole.toFun_injective (cell_indicator _)

@[simp] lemma poles_H : poles H = P2.Pole.H :=
  P2.Pole.toFun_injective infinity_indicator

@[simp] lemma poles_le (p q : Pole) : poles p ≤ poles q ↔ p ≤ q :=
  (labels.surjective.forall (p := fun l => p.val l ≤ q.val l)).symm

@[simp] lemma poles_nonneg (p : Pole) : 0 ≤ poles p ↔ 0 ≤ p := poles_le 0 p

@[simp] lemma poles_pin (p : Pole) : (poles p).IsPin ↔ Pin p :=
  (clock.surjective.forall (p := fun z => p.val (.inr z) = 0)).symm

lemma poles_injective : Function.Injective poles :=
  fun _ _ e => le_antisymm ((poles_le ..).mp e.le) ((poles_le ..).mp e.ge)

lemma poles_surjective : Function.Surjective poles := by
  intro p
  induction p using P2.Pole.induction with
  | zero => exact ⟨0,rfl⟩
  | cell c r =>
    obtain ⟨c,rfl⟩ := cells_surjective c
    exact ⟨_, by rw [← poles_cell, ← map_smul]⟩
  | add _ _ hp hq =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hq
    exact ⟨a+b,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
