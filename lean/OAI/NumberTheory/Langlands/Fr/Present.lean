module

public import OAI.NumberTheory.Langlands.Fr.Span
import OAI.NumberTheory.Langlands.Digit.DABasic

/-!
Proofs of the presentation isomorphism and map compatibility.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fr

open Matrix Digit LatticeModifications.Period

variable {p : ℕ} [Fact p.Prime] {ι κ : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p

lemma DA_padic {D : Type} [AddCommGroup D] [Module ℤ_[p] D] [PPower p D] (c : ℤ_[p]) (x : D) :
    DA.ι p (c • x) = algebraMap _ A c • DA.ι p x := by
  obtain ⟨n, hn⟩ := PPower.exists_kill (p := p) (D := D)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec n c)
  have e : c = b * ((p^n : ℕ) : ℤ_[p]) + (c.appr n : ℤ_[p]) := by
    rw [Nat.cast_pow, hb, sub_add_cancel]
  rw [e, add_smul, map_add, map_add, map_mul, map_natCast, map_natCast, add_smul,
    mul_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, hn]
  simp only [smul_zero, map_zero, map_nsmul]

variable [Fintype ι] [DecidableEq ι] (g b : GL ι ℚ_[p])

lemma cols_inj (x : Fr p ι) : Function.Injective (cols x.val) := by
  intro u v h
  have e : algebraMap A R ∘ u = algebraMap A R ∘ v := (lin x).injective h
  exact funext fun i => Witt.Frame.algebraMap_injective (congrFun e i)

lemma present_single (i : ι) :
    present g b (Pi.single i 1) = DA.ι p (digit g b (ratCol g i)) := by
  conv_lhs => rw [present, ← Pi.basisFun_apply]
  exact (Pi.basisFun A ι).constr_basis ..

omit [Fintype ι] [DecidableEq ι] in
private def incl : (ι → ℚ_[p]) →+ (ι → R) where
  toFun x := algebraMap _ R ∘ x
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

omit [Fintype ι] [DecidableEq ι] in
private lemma incl_smul (c : ℤ_[p]) (x : ι → ℚ_[p]) :
    incl (c • x) = algebraMap _ A c • incl x := by
  ext i
  change algebraMap _ R ((c : ℚ_[p]) * x i) = algebraMap _ A c • algebraMap _ R (x i)
  rw [map_mul, Algebra.smul_def, algebraMap_padic]

private lemma cols_incl (i : ι) :
    cols (rat g).val (Pi.single i 1) = incl (ratCol g i).val := by
  rw [cols_single]
  change _ = incl (lin g (Pi.single i 1))
  rw [lin_apply]
  simp only [Matrix.mulVec_single_one]
  rfl

private lemma express (x : lat g) : ∃ c : ι → ℤ_[p], x = ∑ i, c i • ratCol g i := by
  let y := (lin g).symm x.val
  let c (i : ι) : ℤ_[p] :=
    ⟨y i, (norm_le_pi_norm y i).trans (mem_lat.mp x.prop)⟩
  refine ⟨c, Subtype.ext ?_⟩
  rw [Submodule.coe_sum]
  change x.val = ∑ i, y i • lin g (Pi.single i 1)
  simp_rw [← map_smul, ← map_sum]
  have h : ∑ i, y i • Pi.single i (1 : ℚ_[p]) = y := by
    simpa using (Pi.basisFun ℚ_[p] ι).sum_repr y
  rw [h, LinearEquiv.apply_symm_apply]

private lemma cols_sum (c : ι → ℤ_[p]) :
    cols (rat g).val (∑ i, algebraMap _ A (c i) • Pi.single i 1) =
      incl (∑ i, c i • ratCol g i).val := by
  rw [map_sum, Submodule.coe_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, cols_incl]
  exact (incl_smul ..).symm

lemma chart [PPower p (Rel g b)] (x : lat g) :
    ∃ a : ι → A, cols (rat g).val a = algebraMap _ R ∘ x.val ∧
      present g b a = DA.ι p (digit g b x) := by
  obtain ⟨c, rfl⟩ := express g x
  refine ⟨_, cols_sum g c, ?_⟩
  rw [map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, present_single, map_smul, DA_padic]

lemma present_surjective [PPower p (Rel g b)] : Function.Surjective (present g b) := by
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← DA.span_range_ι, Submodule.span_le]
  rintro _ ⟨d, rfl⟩
  obtain ⟨x, rfl⟩ : ∃ x, digit g b x = d := Submodule.mkQ_surjective _ d
  obtain ⟨a, _, h⟩ := chart g b x
  exact ⟨a, h⟩

private lemma range_le_single {M : Type} [AddCommGroup M] [Module A M]
    (f : (ι → A) →ₗ[A] M) (U : Submodule A M)
    (h : ∀ i, f (Pi.single i 1) ∈ U) : LinearMap.range f ≤ U := by
  rintro _ ⟨x, rfl⟩
  rw [← (Pi.basisFun A ι).sum_repr x, map_sum]
  apply sum_mem
  intro i _
  rw [map_smul, Pi.basisFun_apply]
  exact U.smul_mem _ (h i)

private lemma descent :
    let B := LinearMap.range (cols (rat b).val)
    ∃ f : DA p (Rel g b) →ₗ[A] ((ι → R) ⧸ B),
      B.mkQ ∘ₗ cols (rat g).val = f ∘ₗ present g b := by
  intro B
  let j := B.mkQ.toAddMonoidHom.comp (incl.comp (lat g).subtype.toAddMonoidHom)
  let I := ((lat b).comap (lat g).subtype).toAddSubgroup
  have h : I ≤ j.ker := by
    intro x hx
    change B.mkQ (incl x.val) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    let y : lat b := ⟨x.val, hx⟩
    obtain ⟨c, hc⟩ := express b y
    change incl y.val ∈ B
    rw [hc]
    exact ⟨_, cols_sum b c⟩
  let f : Rel g b →+ ((ι → R) ⧸ B) := QuotientAddGroup.lift I j h
  refine ⟨DA.extend p f, (Pi.basisFun A ι).ext ?_⟩
  intro i
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, cols_incl, present_single,
    DA.extend_ι]
  rfl

lemma ker_image [PPower p (Rel g b)] (hbg : lat b ≤ lat g) :
    (LinearMap.ker (dp g b)).map (cols (rat g).val) =
      LinearMap.range (cols (rat b).val) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f, h⟩ := descent g b
    rintro _ ⟨x, hx, rfl⟩
    have e : present g b x = 0 := DA.inc_injective p (Rel g b)
      ((LinearMap.mem_ker.mp hx).trans (map_zero _).symm)
    rw [← Submodule.ker_mkQ (LinearMap.range (cols (rat b).val)), LinearMap.mem_ker,
      ← LinearMap.comp_apply, h, LinearMap.comp_apply, e, map_zero]
  · apply range_le_single
    intro i
    let x : lat g := ⟨_, hbg (ratCol b i).prop⟩
    obtain ⟨a, ha, hp⟩ := chart g b x
    rw [cols_incl]
    refine ⟨a, ?_, ha⟩
    have h : digit g b x = 0 := by
      rw [digit, ← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact (ratCol b i).prop
    change dp g b a = 0
    rw [dp, LinearMap.comp_apply, hp, h, map_zero, map_zero]

lemma ker_preimage [PPower p (Rel g b)] (hbg : lat b ≤ lat g) :
    LinearMap.ker (dp g b) =
      (LinearMap.range (cols (rat b).val)).comap (cols (rat g).val) := by
  rw [← ker_image g b hbg, Submodule.comap_map_eq_self]
  rw [LinearMap.ker_eq_bot.mpr (cols_inj _)]
  exact bot_le

lemma shape_carries [Fintype κ] [DecidableEq κ]
    {g b : GL ι ℚ_[p]} {g' b' : GL κ ℚ_[p]} [PPower p (Rel g' b')]
    {X : Submodule A (ι → R)} {Y : Submodule A (κ → R)}
    (m : Matrix κ ι ℚ_[p]) (f : Rel g b →+ Rel g' b')
    (hm : ∀ x : lat g, ∃ y : lat g',
      (y : κ → ℚ_[p]) = m *ᵥ x.val ∧ f (digit g b x) = digit g' b' y)
    (h : ∀ x ∈ X, m.map (algebraMap _ R) *ᵥ x ∈ Y) :
    (shape g b X).map (DA.loc p f) ≤ shape g' b' Y := by
  let φ := (Matrix.mulVecLin (m.map (algebraMap _ R))).restrictScalars A
  let e := (φ ∘ₗ cols (rat g).val).prod (DA.loc p f ∘ₗ dp g b)
  let e' := (cols (rat g').val).prod (dp g' b')
  have H : LinearMap.range e ≤ LinearMap.range e' := by
    apply range_le_single
    intro i
    obtain ⟨y, hy, hd⟩ := hm (ratCol g i)
    obtain ⟨a, ha, hp⟩ := chart g' b' y
    refine ⟨a, Prod.ext ?_ ?_⟩
    · change cols (rat g').val a = (m.map (algebraMap _ R)) *ᵥ cols (rat g).val (Pi.single i 1)
      rw [ha, hy, cols_incl]
      exact funext ((algebraMap ℚ_[p] R).map_mulVec m (ratCol g i).val)
    · change inc _ _ (present g' b' a) =
        DA.loc p f (inc _ _ (present g b (Pi.single i 1)))
      rw [hp, present_single, DA.loc, locMap_inc, DA.map_ι, hd]
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  obtain ⟨a', ha'⟩ := H (LinearMap.mem_range_self e a)
  refine ⟨a', ?_, congrArg Prod.snd ha'⟩
  change (e' a').1 ∈ Y
  rw [ha']
  exact h _ ha

end OAI.NumberTheory.Langlands.Fr
