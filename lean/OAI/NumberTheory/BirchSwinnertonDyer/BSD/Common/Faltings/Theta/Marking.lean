module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Rigidity

/-!
# Marking periods
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta

open Set Metric ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Admissible (α B C ε : ℝ) (D : AddSubgroup E) (f : E → ℂ) : Prop
    extends Good α B f where
  cov : cover D C
  sep : separated D ε
  int : ∀ x ∈ D, ∀ y ∈ D, χ x y = 1
  per : ∀ d ∈ D, Period f d

namespace Marking

variable {C R : ℝ} {D : AddSubgroup E}

private lemma shortInduction (hc : 0 < C) (hr : 4*C ≤ R) (cov : cover D C)
    (P : E → Prop) (small : ∀ d ∈ D, ‖d‖ ≤ R → P d)
    (add : ∀ x y, P x → P y → P (x+y)) (d : E) (hd : d ∈ D) : P d := by
  obtain ⟨n,hn⟩ := exists_nat_gt (‖d‖ / C)
  have hh : ‖d‖ ≤ (n+4:ℝ)*C := by linarith [(div_lt_iff₀ hc).mp hn]
  clear hn
  induction n generalizing d with
  | zero =>
      push_cast at hh
      exact small d hd (by linarith)
  | succ n ih =>
      push_cast at hh
      let y := (2:ℝ)⁻¹ • d
      have yy : d-y = y := by
        apply sub_eq_iff_eq_add.mpr
        rw [← add_smul]; norm_num
      have yn : ‖y‖ + C ≤ ((n:ℝ)+4)*C := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith [show 0 ≤ (n:ℝ)*C by positivity]
      obtain ⟨x,hx,h⟩ := cov y
      rw [← sub_add_cancel d x]
      refine add _ _ (ih _ (D.sub_mem hd hx) ?_) (ih _ hx ?_)
      · apply (norm_sub_le_norm_sub_add_norm_sub d y x).trans
        rw [yy]
        linarith
      · rw [norm_sub_rev] at h
        linarith [norm_le_insert' x y]

structure ListOk (C R : ℝ) (D : AddSubgroup E) {ι : Type} (l : ι → E) : Prop where
  pos : 0 < C
  large : 4*C ≤ R
  cov : cover D C
  mem : ∀ i, l i ∈ D
  norm : ∀ i, ‖l i‖ ≤ R
  all : ∀ d ∈ D, ‖d‖ ≤ R → d ∈ range l

variable {ι : Type} {l m : ι → E}

private lemma ListOk.map_mem (hl : ListOk C R D l) (S : E ≃ₗ[ℝ] E) (D' : AddSubgroup E)
    (h : ∀ i, S (l i) ∈ D') : ∀ d ∈ D, S d ∈ D' :=
  shortInduction hl.pos hl.large hl.cov _
    (by intro d hd hn; obtain ⟨i,rfl⟩ := hl.all _ hd hn; exact h i)
    (by intro _ _ hx hy; rw [map_add]; exact D'.add_mem hx hy)

variable [FiniteDimensional ℂ E]

private lemma ListOk.bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hl : ListOk C R D l) {b : ℝ} (hb : 0 ≤ b) (S : E →ₗ[ℝ] F)
    (h : ∀ i, ‖S (l i)‖ ≤ R * b) (x : E) :
    ‖S x‖ ≤ (2*b) * ‖x‖ := by
  let := FiniteDimensional.trans ℝ ℂ E
  let T := S.toContinuousLinearMap
  refine (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hc := hl.pos
  have hr := hl.large
  have hr' : 0 < R := by linarith
  have hr'' : 0 < R-C := by linarith
  have ht : ‖T‖ ≤ (R*b+‖T‖*C)/(R-C) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro y hy
    let z := (R-C) • y
    have hz : ‖z‖ = R-C := by rw [norm_smul, Real.norm_of_nonneg hr''.le, hy, mul_one]
    obtain ⟨d,hd,he⟩ := hl.cov z
    have hn : ‖d‖ ≤ R := by rw [norm_sub_rev] at he; linarith [norm_le_insert' d z]
    obtain ⟨i,rfl⟩ := hl.all d hd hn
    rw [le_div_iff₀' hr'', ← Real.norm_of_nonneg hr''.le, ← norm_smul, ← map_smul]
    refine (norm_le_insert' (T z) (T (l i))).trans (add_le_add (h i) ?_)
    rw [← map_sub]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  rw [le_div_iff₀ hr''] at ht
  apply le_of_mul_le_mul_right _ hr'
  linarith [mul_le_mul_of_nonneg_left hr (norm_nonneg T)]

private lemma ListOk.ext (hl : ListOk C R D l) (S T : E →ₗ[ℝ] ℝ)
    (h : ∀ i, S (l i) = T (l i)) (x : E) : S x = T x := by
  simpa [sub_eq_zero] using hl.bound (le_refl 0) (S-T) (by intro; simp [h]) x

variable {D' : AddSubgroup E}

private lemma linear_match (hl : ListOk C R D l) (hm : ListOk C R D' m)
    (h : ∀ i j, alt (l i) (l j) = alt (m i) (m j)) :
    ∃ S : E ≃ₗ[ℝ] E, symplectic S ∧ ∀ i, S (l i) = m i := by
  let J (f : ι → E) : E →ₗ[ℝ] (ι → ℝ) := LinearMap.pi (fun i => altL (f i))
  have hinj : Function.Injective (J m) := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
    have hz (x) : alt x y = 0 := hm.ext (altL.flip y) 0 (fun i => congrFun hy i) x
    exact norm_le_zero_iff.mp (alt_dual fun _ _ => (hz _).le)
  obtain ⟨A,hA⟩ := (J m).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let S := A.comp (J l)
  have hs (i) : S (l i) = m i := by
    have e : J l (l i) = J m (m i) := funext fun j => h j i
    rw [LinearMap.comp_apply, e]
    exact LinearMap.congr_fun hA _
  have hs₁ (i y) : alt (S (l i)) (S y) = alt (l i) y := by
    refine hl.ext ((altL (S (l i))).comp S) (altL (l i)) (fun j => ?_) y
    rw [LinearMap.comp_apply, hs, hs]
    exact (h i j).symm
  have hs₂ (x y) : alt (S x) (S y) = alt x y :=
    hl.ext ((altL.flip (S y)).comp S) (altL.flip y) (fun i => hs₁ i y) x
  have hi : Function.Injective S := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
    refine norm_le_zero_iff.mp (alt_dual fun x _ => ?_)
    rw [← hs₂, hy, ← altL_apply, map_zero]
  let := FiniteDimensional.trans ℝ ℂ E
  exact ⟨.ofBijective S ⟨hi, LinearMap.surjective_of_injective hi⟩, hs₂, hs⟩

private def rigid (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (α B t : ℝ) :=
  ∀ (f g : E → ℂ) (S : E ≃ₗ[ℝ] E),
    Good α B f → Good α B g → symplectic S → (∀ x, ‖S x‖ ≤ 2 * ‖x‖) →
    (∀ x, ∃ a, ‖x-a‖ ≤ t ∧ f a = g (S a)) →
    ∀ (z : ℂ) (x : E), S (z • x) = z • S x

variable {α B ε t : ℝ} {f g : E → ℂ}

private def code (q : ℝ) (l : ι → E) (f : E → ℂ) :=
  (fun ij : ι × ι => alt (l ij.1) (l ij.2), fun i => f (q⁻¹ • l i))

private lemma code_match (ht : rigid E α B t) {q : ℝ} (hq : 0 < q) (hq' : C ≤ q*t)
    (hr : q*C+C ≤ R)
    (hf : Admissible α B C ε D f) (hg : Admissible α B C ε D' g)
    (hl : ListOk C R D l) (hm : ListOk C R D' m)
    (he : code q l f = code q m g) :
    ∃ S : E ≃ₗ[ℂ] E, ∀ x, S x ∈ D' ↔ x ∈ D := by
  obtain ⟨S,hs,h⟩ := linear_match hl hm
    (fun i j => congrFun (congrArg Prod.fst he) (i,j))
  have h₁ : ∀ x ∈ D, S x ∈ D' :=
    hl.map_mem S _ fun i => by rw [h]; exact hm.mem i
  have h₂ : ∀ x ∈ D', S.symm x ∈ D :=
    hm.map_mem S.symm _ fun i => by rw [← h, S.symm_apply_apply]; exact hl.mem i
  have hn (x) : ‖S x‖ ≤ 2 * ‖x‖ := by
    rw [← mul_one (2:ℝ)]
    apply hl.bound zero_le_one S.toLinearMap
    intro i
    change ‖S (l i)‖ ≤ _
    rw [h,mul_one]
    exact hm.norm _
  suffices hlin : ∀ (z : ℂ) x, S (z • x) = z • S x by
    let T : E ≃ₗ[ℂ] E := { S.toAddEquiv with map_smul' := hlin }
    refine ⟨T, fun x => ⟨fun hx => ?_, h₁ x⟩⟩
    rw [← S.symm_apply_apply x]
    exact h₂ _ hx
  refine ht _ _ _ hf.toGood hg.toGood hs hn (fun x => ?_)
  obtain ⟨d,hd,hx⟩ := hf.cov x
  obtain ⟨e,hd',hx'⟩ := hf.cov (q • (x-d))
  have hen : ‖e‖ ≤ R := by
    refine (norm_le_insert' e (q • (x-d))).trans ?_
    rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hq.le]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx hq.le) hx').trans hr
  obtain ⟨i,rfl⟩ := hl.all e hd' hen
  refine ⟨q⁻¹ • l i + d, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hq
    refine le_trans ?_ (hx'.trans hq')
    rw [add_comm, ← sub_sub]
    conv_lhs =>
      lhs; rw [← Real.norm_of_nonneg hq.le]
    rw [← norm_smul, smul_sub, smul_inv_smul₀ hq.ne']
  · rw [map_add, (hf.per _ hd).equation, (hg.per _ (h₁ _ hd)).equation, hs.χ_eq, map_smul, h]
    congr 1
    exact congrFun (congrArg Prod.snd he) i

variable (E) in
private lemma list (hc : 0 < C) (hr : 4*C ≤ R) (hε : 0 < ε) :
    ∃ (ι : Type), Finite ι ∧ ∀ (D : AddSubgroup E), cover D C → separated D ε →
      ∃ l : ι → E, ListOk C R D l := by
  obtain ⟨s,hs⟩ := finite_net (E := E) R (half_pos hε)
  refine ⟨↥s, inferInstance, fun D cov sep => ?_⟩
  have step (x : E) : ∃ d ∈ D, ‖d‖ ≤ R ∧
      ∀ e ∈ D, ‖e‖ ≤ R → ‖e-x‖ < ε/2 → d = e := by
    by_cases h : ∃ d ∈ D, ‖d‖ ≤ R ∧ ‖d-x‖ < ε/2
    · obtain ⟨d,hd,hn,hx⟩ := h
      refine ⟨d,hd,hn, fun e he _ he' => ?_⟩
      by_contra hne
      have hy := sep _ (D.sub_mem hd he) (sub_ne_zero.mpr hne)
      rw [norm_sub_rev] at he'
      linarith [norm_sub_le_norm_sub_add_norm_sub d x e]
    · exact ⟨0, D.zero_mem, by rw [norm_zero]; linarith,
        fun e he hn he' => (h ⟨e,he,hn,he'⟩).elim⟩
  choose d hd hn hx using step
  refine ⟨fun x => d x, hc,hr,cov,fun _ => hd _, fun _ => hn _, ?_⟩
  intro e he he'
  obtain ⟨x,hx',h⟩ := hs e he'
  exact ⟨⟨x,hx'⟩,hx x e he he' h⟩

omit [FiniteDimensional ℂ E] in
private lemma finite_alt (R : ℝ) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ (x y : E), ‖x‖ ≤ R → ‖y‖ ≤ R → χ x y = 1 → alt x y ∈ s := by
  obtain ⟨N,hN⟩ := exists_int_gt (R*R/Real.pi)
  refine ⟨(fun n : ℤ => (n:ℝ)*Real.pi) '' Icc (-N) N, (finite_Icc ..).image _, ?_⟩
  intro x y hx hy h
  rw [χ_alt, Complex.exp_eq_one_iff] at h
  obtain ⟨n,hn⟩ := h
  have he : alt x y = n * Real.pi := by
    rw [← mul_assoc] at hn
    have he := mul_right_cancel₀ Complex.I_ne_zero hn
    have he' : 2 * alt x y = n * (2 * Real.pi) := by exact_mod_cast he
    linarith
  have ha : |(n:ℝ)| ≤ N := by
    refine le_trans ?_ hN.le
    rw [le_div_iff₀ Real.pi_pos, ← abs_of_pos Real.pi_pos, ← abs_mul, ← he]
    exact (abs_alt ..).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  refine ⟨n, abs_le.mp ?_, he.symm⟩
  exact_mod_cast ha

universe u

private lemma reps {X : Type u} {Y : Type} (f : X → Y) {s : Set Y}
    (hs : s.Finite) (h : ∀ x, f x ∈ s) :
    ∃ t : Set X, t.Finite ∧ ∀ x, ∃ y ∈ t, f y = f x := by
  choose g hg using (fun y : range f => y.property)
  have hf : (range f).Finite := hs.subset (range_subset_iff.mpr h)
  let := hf.fintype
  exact ⟨range g, finite_range _, fun x =>
    ⟨_,mem_range_self _,hg ⟨_,mem_range_self x⟩⟩⟩

end Marking

open Marking

universe u

variable (E) in
/-- Finiteness of lattices from a finite set of theta values on a fixed grid. -/
theorem finite_classes [FiniteDimensional ℂ E] {α B C ε : ℝ}
    (ha : 0 < α) (hb : 0 < B) (hc : 0 < C) (hε : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧ ∀ (I : Type u) (D : I → AddSubgroup E) (f : I → E → ℂ),
      (∀ i, Admissible α B C ε (D i) (f i)) →
      (∃ s : Set ℂ, s.Finite ∧ ∀ i, ∀ d ∈ D i, f i ((q:ℝ)⁻¹ • d) ∈ s) →
      ∃ s : Set I, s.Finite ∧ ∀ i, ∃ j ∈ s, ∃ S : E ≃ₗ[ℂ] E, ∀ x, S x ∈ D i ↔ x ∈ D j := by
  obtain ⟨t,ht,h⟩ := rigidity E ha hb
  obtain ⟨q,hq⟩ := exists_nat_gt (C/t)
  have hq' : 0 < (q:ℝ) := (by positivity : 0<C/t).trans hq
  refine ⟨q, by exact_mod_cast hq', ?_⟩
  rintro I D f had ⟨s,hs,hf⟩
  let R := ((q:ℝ)+10)*C
  have hr : 4*C ≤ R := by unfold R; linarith [mul_pos hq' hc]
  have hr' : q*C+C ≤ R := by unfold R; linarith
  obtain ⟨ι,hι,L⟩ := list E hc hr hε
  choose l hl using fun i => L (D i) (had i).cov (had i).sep
  obtain ⟨s',hs',ha'⟩ := finite_alt (E := E) R
  let u := {a : ι × ι → ℝ | ∀ k, a k ∈ s'} ×ˢ {b : ι → ℂ | ∀ k, b k ∈ s}
  have hu : u.Finite := (Finite.pi' fun _ => hs').prod (Finite.pi' fun _ => hs)
  have hmem (i : I) : code q (l i) (f i) ∈ u :=
    ⟨fun _ => ha' _ _ ((hl i).norm _) ((hl i).norm _)
        ((had i).int _ ((hl i).mem _) _ ((hl i).mem _)),
      fun _ => hf i _ ((hl i).mem _)⟩
  obtain ⟨v,hv,hrep⟩ := reps _ hu hmem
  refine ⟨v,hv,fun i => ?_⟩
  obtain ⟨j,hj,he⟩ := hrep i
  exact ⟨j,hj,code_match h hq' ((div_le_iff₀ ht).mp hq.le) hr'
    (had j) (had i) (hl j) (hl i) he⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta
