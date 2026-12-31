module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Mirror.Surface

/-!
Pasting smooth fiber bases.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

namespace Mirror

open _root_.Matrix Filter Topology

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G]

variable {X : FRep (QpBar p) G} (r : Mirror p G)
variable {I : Type} [Fintype I] [DecidableEq I]
variable (b : Module.Basis I (QpBar p) X) (σ : Gp p)

open scoped TensorProduct

abbrev Glass (p : ℕ) [Fact p.Prime] := QpBar p ⊗[ℚ_[p]] BdR p

private lemma notch (s : Gp p) (hne : s ≠ σ) :
    ∃ a : Glass p, barEval (BdR p) σ a = 1 ∧ barEval (BdR p) s a = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ s x := by
    by_contra! h
    exact hne (DFunLike.ext _ _ (fun x => (h x).symm))
  let y := algebraMap _ (BdR p) (σ x - s x)
  have hy : y ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hx)
  exact ⟨x ⊗ₜ y⁻¹ - (1 : QpBar p) ⊗ₜ (algebraMap _ _ (s x) * y⁻¹), by
    rw [map_sub, barEval_tmul, barEval_tmul, map_one, map_one, one_mul, ← sub_mul, ← map_sub]
    exact mul_inv_cancel₀ hy, by simp⟩

private lemma cut {S : Set (Gp p)} (h : IsCompact S) (hm : σ ∉ S) :
    ∃ a : Glass p, barEval (BdR p) σ a = 1 ∧ ∀ s ∈ S, barEval (BdR p) s a = 0 := by
  refine h.induction_on ⟨1, map_one _, by simp⟩ ?_ ?_ ?_
  · rintro _ _ sub ⟨a, e, h⟩; exact ⟨a, e, fun s hs => h s (sub hs)⟩
  · rintro _ _ ⟨a, e, h⟩ ⟨b, d, h'⟩
    refine ⟨a * b, by rw [map_mul, e, d, one_mul], ?_⟩
    rintro s (hs|hs)
    · rw [map_mul, h s hs, zero_mul]
    · rw [map_mul, h' s hs, mul_zero]
  · intro s hs
    obtain ⟨a, e, z⟩ := notch σ s (by rintro rfl; contradiction)
    refine ⟨{t | barEval (BdR p) t a = 0}, mem_nhdsWithin_of_mem_nhds ?_, a, e, fun _ ht => ht⟩
    exact (seeLC s a).mono fun _ he => he.trans z

lemma paste (f : Gp p → BdR p) (h : ∀ s, ∀ᶠ t in 𝓝 s, f t = f s) :
    ∃ x : Glass p, ∀ s, barEval (BdR p) s x = f s := by
  let e := barEval (p := p) (BdR p)
  obtain ⟨x, y, hx, hy⟩ : ∃ x y, (∀ s, e s x = e s y * f s) ∧ ∀ s ∈ Set.univ, e s y = 1 := by
    refine isCompact_univ.induction_on ⟨0, 0, by simp, by simp⟩ ?_ ?_ ?_
    · rintro _ _ sub ⟨x, y, hx, hy⟩; exact ⟨x, y, hx, fun s hs => hy s (sub hs)⟩
    · rintro _ _ ⟨x, y, hx, hy⟩ ⟨u, v, hu, hv⟩
      refine ⟨x + (1 - y) * u, y + (1 - y) * v, ?_, ?_⟩
      · intro s; rw [map_add, map_add, map_mul, map_mul, hx, hu, add_mul, mul_assoc]
      · intro s hs
        rw [map_add, map_mul, map_sub, map_one]
        rcases hs with h|h
        · rw [hy s h]; ring
        · rw [hv s h]; ring
    · intro s _
      obtain ⟨V, sub, o, m⟩ := mem_nhds_iff.mp (h s)
      obtain ⟨a, ha, hs⟩ := cut s o.isClosed_compl.isCompact (by simpa)
      refine ⟨{t | e t a = 1}, mem_nhdsWithin_of_mem_nhds ?_, a * ((1 : QpBar p) ⊗ₜ f s), a, ?_,
        fun _ hh => hh⟩
      · exact (seeLC s a).mono fun _ ht => ht.trans ha
      · intro t
        rw [map_mul, show e t ((1 : QpBar p) ⊗ₜ f s) = _ from barEval_tmul ..,
          map_one, map_one, one_mul]
        by_cases ht : t ∈ V
        · rw [show f t = f s from sub ht]
        · rw [show e t a = 0 from hs t ht, zero_mul, zero_mul]
  exact ⟨x, fun s => (hx s).trans (by rw [hy s (Set.mem_univ _), one_mul])⟩

def carry (g : G) (Y : Sq p I) : Sq p I :=
  showAt b (r.i g * σ) g * Y.map (r.op g)

variable [PeriodRingFacts]

omit [PeriodRingFacts] in
lemma carry_one (Y) : r.carry b σ 1 Y = Y := by
  rw [carry, map_one, one_mul]
  ext i j
  change r.i 1 • Y i j = _
  rw [map_one, one_smul]

lemma carry_mul (g h : G) (Y) :
    r.carry b σ (g * h) Y = r.carry b (r.i h * σ) g (r.carry b σ h Y) := by
  have eq : (showAt b (r.i h * σ) h).map (r.op g) =
      showAt b (r.i g * (r.i h * σ)) h := by
    ext i j
    exact BdR.smul_bar _ _
  rw [carry, carry, carry, map_mul, map_mul, mul_assoc (r.i g), Matrix.map_mul, eq,
    ← mul_assoc (showAt _ _ _)]
  congr 1
  ext i j
  change r.i (g * h) • Y i j = _
  rw [map_mul, mul_smul]
  rfl

omit [PeriodRingFacts] in
lemma carry_lc (g : G) (Y) : ∀ᶠ t in 𝓝 σ, r.carry b t g Y = r.carry b σ g Y := by
  have h : Tendsto (fun s => r.i g * s) (𝓝 σ) (𝓝 (r.i g * σ)) :=
    (continuous_const.mul continuous_id).tendsto σ
  filter_upwards [h.eventually (eventually_all.mpr fun i =>
    eventually_all.mpr fun j =>
      seeLC (r.i g * σ) (algebraMap _ _ (X.toMatrix b g i j)))] with t ht
  simp only [barEval_algebraMap] at ht
  rw [carry, carry]
  exact congrArg (· * _) (Matrix.ext ht)

variable [IsTopologicalGroup G]

lemma carry_calm {Y} (h : r.Calm (showAt b σ) Y) :
    ∀ᶠ g in 𝓝 1, r.carry b σ g Y = Y := by
  have hi : Tendsto (fun g : G => g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using continuous_inv.tendsto (1 : G)
  filter_upwards [hi.eventually h] with g hg
  have hy : r.carry b (r.i g * σ) g⁻¹ Y = Y := by
    rwa [carry, map_inv r.i, inv_mul_cancel_left]
  have := r.carry_mul b (r.i g * σ) g g⁻¹ Y
  rw [mul_inv_cancel, carry_one, hy, map_inv, inv_mul_cancel_left] at this
  exact this.symm

lemma coherent (hi : Function.Injective r.i) (h : ∀ s, r.Clear (showAt b s)) :
    ∃ f : Gp p → Sq p I, (∀ s, IsUnit (f s)) ∧ (∀ s, ∀ᶠ t in 𝓝 s, f t = f s) ∧
      ∀ s g, f (r.i g * s) = r.carry b s g (f s) := by
  let R : Setoid (Gp p) := {
    r := fun s t => ∃ g, r.i g * s = t
    iseqv := ⟨fun s => ⟨1, by simp⟩, by rintro s _ ⟨g, rfl⟩; exact ⟨g⁻¹, by simp⟩,
      by rintro s _ _ ⟨g, rfl⟩ ⟨k, rfl⟩; exact ⟨k * g, by rw [map_mul, mul_assoc]⟩⟩}
  let a (s : Gp p) := (Quotient.mk R s).out
  have ha (s : Gp p) : ∃ g, r.i g * a s = s :=
    Quotient.exact (s := R) (Quotient.out_eq (Quotient.mk R s))
  choose γ hγ using ha
  choose Y u c using h
  let f s := r.carry b (a s) (γ s) (Y (a s))
  have eq s g : f (r.i g * a s) = r.carry b (a s) g (Y (a s)) := by
    have e : a (r.i g * a s) = a s :=
      congrArg Quotient.out
        ((Quotient.sound (s := R) (a := a s) ⟨g, rfl⟩).symm.trans (Quotient.out_eq _))
    have hp := hγ (r.i g * a s)
    rw [e] at hp
    unfold f
    rw [e, hi (mul_right_cancel hp)]
  refine ⟨f, fun s => ?_, fun s => ?_, fun s g => ?_⟩
  · exact ((Group.isUnit (γ s)).map (showAt b _)).mul ((u _).map (r.op _).mapMatrix)
  · have ho : IsOpenMap (fun g => r.i (γ s * g) * a s) :=
      (isOpenMap_mul_right _).comp (r.isOpen.comp (isOpenMap_mul_left _))
    have he := ho.nhds_le 1
    rw [mul_one, hγ] at he
    apply he
    change ∀ᶠ g in 𝓝 1, f (r.i (γ s * g) * a s) = f s
    have ht : Tendsto (fun g => r.i g * a s) (𝓝 1) (𝓝 (a s)) := by
      simpa using! (r.continuous.mul (continuous_const (y := a s))).tendsto 1
    filter_upwards [r.carry_calm b (a s) (c _),
      ht.eventually (r.carry_lc b _ (γ s) (Y (a s)))] with g hg hh
    rw [eq, carry_mul, hg, hh]
  · have := eq s (g * γ s)
    rwa [carry_mul, map_mul, mul_assoc, hγ] at this

omit [IsTopologicalGroup G] [PeriodRingFacts] [Fintype I] [DecidableEq I] in
lemma pasteMat (f : Gp p → Sq p I) (h : ∀ s, ∀ᶠ t in 𝓝 s, f t = f s) :
    ∃ M : Matrix I I (Glass p), ∀ s, M.map (barEval (BdR p) s) = f s := by
  have aux (i j : I) := paste (fun s => f s i j) (fun s => (h s).mono fun _ e => congrArg (· i j) e)
  choose x hx using aux
  exact ⟨of x, fun s => Matrix.ext fun i j => hx i j s⟩

lemma dr_of_clear (hi : Function.Injective r.i) (h : ∀ s, r.Clear (showAt b s)) :
    X.DRAdmissible r.i := by
  obtain ⟨f, u, hf, eq⟩ := r.coherent b hi h
  obtain ⟨M, m⟩ := pasteMat f hf
  refine X.admissible_of_matrix (BdR.rep r.i) b (M := M) ?_ ?_
  · obtain ⟨N, n⟩ := pasteMat (fun s => (f s)⁻¹) fun s => (hf s).mono fun _ e => congrArg Inv.inv e
    apply IsUnit.of_mul_eq_one N
    refine Matrix.ext fun i j => barEval_ext fun s => ?_
    have em : (M * N).map (barEval (BdR p) s) =
        (1 : Matrix I I (Glass p)).map (barEval (BdR p) s) := by
      rw [Matrix.map_mul, m, n, Matrix.map_one _ (map_zero _) (map_one _)]
      exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (u s))
    exact congrArg (· i j) em
  · intro g
    refine Matrix.ext fun i j => barEval_ext fun t => ?_
    obtain ⟨s, rfl⟩ : ∃ s, r.i g * s = t := ⟨_, mul_inv_cancel_left _ _⟩
    have e := eq s g
    rw [carry, ← m, ← m] at e
    rw [← map_apply (f := barEval (BdR p) _) (M := M), e, mul_apply, mul_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_apply, barEval_algebraMap, map_apply, r.move]
    rfl

end Mirror
end OAI.NumberTheory.Langlands.BlochKato.GCC
