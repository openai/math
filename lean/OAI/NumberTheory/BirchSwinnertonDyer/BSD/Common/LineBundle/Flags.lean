module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineDual

/-!
# Independent jet conditions on curves
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.Common

open PowerSeries
namespace LineBundle

variable {K : Type} [Field K] {X : Sch K} {I : Type*}
variable {L M : LineBundle X}

namespace Section

/-- The section has exactly the given K-rational zeros (weights may include zero). -/
structure Realizes (s : L.Section) (x : I → X.pts K) (m : I → ℕ) : Prop where
  ne : s ≠ 0
  inj : Function.Injective x
  order (i : I) : s.order (x i) = m i
  out (y : X.pts K) : y ∉ Set.range x → s.order y = 0


variable {s : L.Section} {x : I → X.pts K} {m : I → ℕ}

lemma Realizes.all (h : s.Realizes x m) (y : X.pts K) (hy : s.app y = 0) :
    ∃ i, x i = y := by
  by_contra he
  exact order_eq_zero.mp (h.out y he) hy

variable [Fintype I] [X.IsCurve] [IsAlgClosed K]

lemma realizes_iff_zeros (hs : s ≠ 0) (hx : Function.Injective x) :
    s.Realizes x m ↔ s.zeros = (Finsupp.equivFunOnFinite.symm m).mapDomain x := by
  constructor
  · intro h
    ext y
    by_cases e : y ∈ Set.range x
    · obtain ⟨i,rfl⟩ := e
      rw [Finsupp.mapDomain_apply_of_injective hx]
      exact Nat.cast_injective (R := ℕ∞) ((order_eq_zeros hs _).symm.trans (h.order i))
    · rw [_root_.Finsupp.mapDomain_of_notMem_range _ _ e]
      simpa [order_eq_zeros hs] using h.out y e
  · intro h
    refine ⟨hs,hx,?_,?_⟩
    · intro i; rw [order_eq_zeros hs, h, Finsupp.mapDomain_apply_of_injective hx]; rfl
    · intro y e
      rw [order_eq_zeros hs, h, _root_.Finsupp.mapDomain_of_notMem_range _ _ e, Nat.cast_zero]

lemma Realizes.degree (h : s.Realizes x m) : L.degree = ↑(∑ i, m i) := by
  rw [degree_eq_zeroCount h.ne, zeroCount, (realizes_iff_zeros h.ne h.inj).mp h,
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

lemma realizes_of_le (hs : s ≠ 0) (hx : Function.Injective x)
    (hd : L.degree = ↑(∑ i, m i)) (h : ∀ i, m i ≤ s.order (x i)) :
    s.Realizes x m := by
  let f := (Finsupp.equivFunOnFinite.symm m).mapDomain x
  have hle : f ≤ s.zeros := by
    intro y
    unfold f
    by_cases e : y ∈ Set.range x
    · obtain ⟨i,rfl⟩ := e
      rw [Finsupp.mapDomain_apply_of_injective hx]
      simpa [order_eq_zeros hs] using h i
    · rw [_root_.Finsupp.mapDomain_of_notMem_range _ _ e]
      exact Nat.zero_le _
  obtain ⟨d,he⟩ := exists_add_of_le hle
  have hdeg : Finsupp.degree s.zeros = Finsupp.degree f := by
    rw [degree_eq_zeroCount hs, Int.ofNat_inj] at hd
    change s.zeroCount = f.sum (fun _ n => n)
    unfold f
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact hd
  rw [he, map_add, add_eq_left, Finsupp.degree_eq_zero_iff] at hdeg
  exact (realizes_iff_zeros hs hx).mpr (by rw [he,hdeg,add_zero])

lemma exists_realizes (hx : Function.Injective x) (m : I → ℕ) :
    ∃ (L : LineBundle X) (s : L.Section), s.Realizes x m := by
  obtain ⟨L,s,hs,h⟩ := exists_section_with_zeros ((Finsupp.equivFunOnFinite.symm m).mapDomain x)
  exact ⟨_, _, (realizes_iff_zeros hs hx).mpr h⟩

end Section

lemma exists_residual (L M : LineBundle X) :
    ∃ N : LineBundle X, Nonempty ((M * N).Iso L) := by
  refine ⟨M⁻¹ * L, ⟨(Iso.assoc ..).symm.trans ?_⟩⟩
  exact ((Iso.mulInv M).tensor (.refl L)).trans (.lid L)


section Jets
variable (m : I → ℕ) {x : I → X.pts K}
    (p : ∀ i, X.Param (x i)) (e : ∀ i, (L.fiber (p i).arc).Frame)

/-- Jets at a collection of points with multiplicities. -/
def jets : L.Section →ₗ[K] ((Σ i, Fin (m i)) → K) :=
  LinearMap.pi fun j => (coeff j.2.val).comp (L.taylor (p j.1).arc (e j.1))

lemma jets_apply (s : L.Section) (i : I) (j : Fin (m i)) :
    jets m p e s ⟨i,j⟩ = (L.taylor (p i).arc (e i) s).coeff j := rfl

variable [X.IsCurve]

lemma jets_eq_zero (s : L.Section) :
    jets m p e s = 0 ↔ ∀ i, m i ≤ s.order (x i) := by
  simp_rw [funext_iff, Sigma.forall, jets_apply, Pi.zero_apply]
  refine forall_congr' fun i => ?_
  rw [s.order_param (p i) (e i)]
  exact ⟨fun h => nat_le_order _ _ (fun j hj => h ⟨j,hj⟩),
    fun h j => coeff_of_lt_order _ ((Nat.cast_lt.mpr j.isLt).trans_le h)⟩


variable [Fintype I]

lemma jets_surjective_closed [IsAlgClosed K] (hx : Function.Injective x)
    (hd : 2 * (X.genus : ℤ) - 2 + ↑(∑ i, m i) < L.degree) :
    Function.Surjective (jets m p e) := by
  obtain ⟨M,s,hs⟩ := Section.exists_realizes hx m
  obtain ⟨N,⟨iso⟩⟩ := exists_residual L M
  let f : N.Section →ₗ[K] L.Section :=
    iso.sections.toLinearMap.comp (Section.mulLinear s)
  have hker : (jets m p e).ker ≤ f.range := by
    intro t ht
    obtain ⟨u,hu⟩ : ∃ u, iso.symm.sections t = s.mul u := by
      apply s.divides
      intro y
      rw [Iso.order_sections]
      by_cases hy : y ∈ Set.range x
      · obtain ⟨i,rfl⟩ := hy
        rw [hs.order]
        exact (jets_eq_zero _ _ _ _).mp ht i
      · rw [hs.out y hy]
        exact bot_le
    refine ⟨u,?_⟩
    change iso.sections (s.mul u) = _
    rw [← hu, Iso.symm_sections, LinearEquiv.apply_symm_apply]
  have hn := iso.degree_eq
  rw [degree_mul, hs.degree] at hn
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  have hb := (Submodule.finrank_mono hker).trans f.finrank_range_le
  have := (jets m p e).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have := L.finrank_lower
  have := N.finrank_large (by omega)
  omega

end Jets

variable [X.IsCurve] [IsAlgClosed K]

lemma exists_order_at (L : LineBundle X) (x : X.pts K) (m : ℕ)
    (hd : 2 * (X.genus : ℤ) + m ≤ L.degree) :
    ∃ s : L.Section, s.order x = m := by
  let p : X.Param x := Classical.ofNonempty
  let e : (L.fiber p.arc).Frame := Classical.ofNonempty
  obtain ⟨s,hs⟩ := jets_surjective_closed (fun _ : Unit => m+1) (fun _ => p)
    (fun _ => e) (Function.injective_of_subsingleton _)
    (by simp; omega) (fun j => if j.2.val = m then 1 else 0)
  refine ⟨s,?_⟩
  rw [s.order_param p e]
  have h (i : ℕ) (hi : i ≤ m) : (L.taylor p.arc e s).coeff i =
      if i = m then 1 else 0 :=
    congrFun hs ⟨(),i,Nat.lt_succ_of_le hi⟩
  apply le_antisymm
  · by_contra! e
    simpa [h] using coeff_of_lt_order _ e
  · exact nat_le_order _ _ (fun i hi => by rw [h i hi.le, _root_.ite_eq_right hi.ne])


omit [X.IsCurve] [IsAlgClosed K] in
lemma exists_avoid_pencil {D : Set (X.pts K)} (hD : D.Finite)
    [Infinite K] (s t : L.Section) (h : ∀ x ∈ D, s.app x = 0 → t.app x ≠ 0) :
    ∃ a : K, ∀ x ∈ D, (s - a • t).app x ≠ 0 := by
  suffices ∀ᶠ a : K in cofinite, ∀ x ∈ D, (s - a • t).app x ≠ 0 from this.exists
  apply (eventually_all_finite hD).mpr
  intro x hx
  simp only [Section.sub_app, Section.smul_app, Algebra.algebraMap_self, RingHom.id_apply,
    Ne, sub_eq_zero]
  rw [Filter.eventually_cofinite]
  simp only [not_not]
  exact Set.Subsingleton.finite fun a ha b hb =>
    (smul_left_injective K (by
      intro htx
      exact h x hx (ha.trans (by rw [htx, smul_zero])) htx))
      (ha.symm.trans hb)

lemma exists_avoid (L : LineBundle X) (hd : 2 * (X.genus : ℤ) ≤ L.degree)
    {D : Set (X.pts K)} (hD : D.Finite) :
    ∃ s : L.Section, ∀ x ∈ D, s.app x ≠ 0 := by
  induction D, hD using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x D _ hD ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := L.exists_order_at x 0 (by simpa)
    obtain ⟨a,ha⟩ := exists_avoid_pencil (hD.insert x) s t (by
      simp +contextual [hs, ← Section.order_eq_zero, ht])
    exact ⟨_, ha⟩

namespace Section

variable {s : L.Section}

lemma finite_vanish (hs : s ≠ 0) : {x : X.pts K | s.app x = 0}.Finite := by
  apply s.zeros.support.finite_toSet.subset
  intro x hx
  simpa [s.order_eq_zeros hs, Order.one_le_iff_ne_zero] using
    (Section.one_le_order_iff.mpr hx)

lemma realizes_simple (hs : s ≠ 0) (n : ℕ) (hd : L.degree = n)
    (h : ∀ x, s.order x ≤ 1) :
    ∃ x : Fin n → X.pts K, s.Realizes x (fun _ => 1) := by
  let D := {x : X.pts K | s.app x = 0}
  have : Fintype D := (s.finite_vanish hs).fintype
  have ho (x : D) : s.order x = ↑(1 : ℕ) :=
    le_antisymm (h x) (Section.one_le_order_iff.mpr x.2)
  have hr : s.Realizes (fun x : D => x.1) (fun _ => 1) := by
    refine ⟨hs, Subtype.val_injective, ho, ?_⟩
    exact fun x hx => order_eq_zero.mpr fun he => hx ⟨⟨_,he⟩,rfl⟩
  have hn : Fintype.card D = n := by
    simpa using hr.degree.symm.trans hd
  let e := (Fintype.equivFinOfCardEq hn).symm
  exact ⟨Subtype.val ∘ e,
    realizes_of_le hs (Subtype.val_injective.comp e.injective) (by simpa)
      (fun i => (ho _).ge)⟩


omit [X.IsCurve] [IsAlgClosed K] in
lemma Realizes.vanish {x : I → X.pts K} {m : I → ℕ}
    (h : s.Realizes x m) (i) (hi : 0 < m i) : s.app (x i) = 0 := by
  rw [← one_le_order_iff, h.order]
  exact_mod_cast hi

omit [X.IsCurve] [IsAlgClosed K] in
lemma Realizes.iso {x : I → X.pts K} {m : I → ℕ}
    (h : s.Realizes x m) (e : L.Iso M) : (e.sections s).Realizes x m :=
  ⟨(map_ne_zero_iff _ e.sections.injective).mpr h.ne, h.inj,
    fun i => by rw [Iso.order_sections, h.order],
    fun y hy => by rw [Iso.order_sections, h.out y hy]⟩

lemma Realizes.mul [Fintype I] {J : Type*} [Fintype J] {t : M.Section}
    {x : I → X.pts K} {y : J → X.pts K} {m : I → ℕ} {n : J → ℕ}
    (hs : s.Realizes x m) (ht : t.Realizes y n)
    (h : ∀ i j, x i ≠ y j) :
    (s.mul t).Realizes (Sum.elim x y) (Sum.elim m n) := by
  apply realizes_of_le
  · simp [mul_eq_zero, hs.ne, ht.ne]
  · exact Sum.elim_injective.mpr ⟨hs.inj, ht.inj, h⟩
  · simp [degree_mul, hs.degree, ht.degree, Fintype.sum_sum_type]
  · rintro (i | j)
    · simp [order_mul, hs.order]
    · simp [order_mul, ht.order]

end Section
end LineBundle
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
