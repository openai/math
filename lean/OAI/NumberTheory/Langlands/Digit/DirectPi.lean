module

public import OAI.NumberTheory.Langlands.Digit.Direct

/-!
# Finite direct sums
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open ArithmeticGeometry.Langlands

/-! ## Product coordinates -/

section

open Function
open AddMonoidHom (single)
open Pi (evalAddMonoidHom)

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {D : ι → Type}
  [∀ i, AddCommGroup (D i)]

namespace DA

lemma loc_eval_single (i : ι) (x : DLoc p (D i)) :
    loc p (evalAddMonoidHom D i) (loc p (single D i) x) = x := by
  have h : (evalAddMonoidHom D i).comp (single D i) = AddMonoidHom.id _ :=
    AddMonoidHom.ext fun _ => Pi.single_eq_same ..
  rw [← LinearMap.comp_apply, ← loc_comp, h, loc_id]
  rfl

lemma loc_eval_single_of_ne {i j : ι} (h : i ≠ j) (x : DLoc p (D j)) :
    loc p (evalAddMonoidHom D i) (loc p (single D j) x) = 0 := by
  have hz : (evalAddMonoidHom D i).comp (single D j) = 0 :=
    AddMonoidHom.ext fun _ => Pi.single_eq_of_ne h _
  rw [← LinearMap.comp_apply, ← loc_comp, hz, loc_zero]
  rfl

lemma loc_sum_single [Fintype ι] (x : DLoc p (∀ i, D i)) :
    ∑ i, loc p (single D i) (loc p (evalAddMonoidHom D i) x) = x := by
  let F : ((∀ i, D i) →+ (∀ i, D i)) →+ DLoc p (∀ i, D i) := {
    toFun := fun f => loc p f x
    map_zero' := by rw [loc_zero]; rfl
    map_add' := by intros; rw [loc_add]; rfl }
  have h : ∑ i, (single D i).comp (evalAddMonoidHom D i) = AddMonoidHom.id _ :=
    AddMonoidHom.ext fun y => by rw [AddMonoidHom.finsetSum_apply]; exact Finset.univ_sum_single y
  simp_rw [← LinearMap.comp_apply (loc _ _), ← loc_comp]
  change ∑ i, F ((single D i).comp _) = _
  rw [← map_sum, h]
  change loc p _ x = x
  rw [loc_id]
  rfl

end DA

def dPi (U : ∀ i, DRaw p (D i)) : DRaw p (∀ i, D i) :=
  ⨆ i, (U i).map (DA.loc p (single D i))

variable {U V : ∀ i, DRaw p (D i)}

lemma dPi_mono (h : U ≤ V) : dPi U ≤ dPi V :=
  iSup_mono fun i => Submodule.map_mono (h i)

lemma dPi_sup : dPi (U ⊔ V) = dPi U ⊔ dPi V := by
  refine le_antisymm ?_ (sup_le (dPi_mono le_sup_left) (dPi_mono le_sup_right))
  unfold dPi
  refine iSup_le fun i => ?_
  rw [Pi.sup_apply, Submodule.map_sup]
  exact sup_le_sup (le_iSup_of_le i le_rfl) (le_iSup_of_le i le_rfl)

lemma single_mem_dPi (i : ι) {x : DLoc p (D i)} (hx : x ∈ U i) :
    DA.loc p (single D i) x ∈ dPi U :=
  Submodule.mem_iSup_of_mem i ⟨x, hx, rfl⟩

lemma dPi_eval_le (i : ι) : dPi U ≤ (U i).comap (DA.loc p (evalAddMonoidHom D i)) := by
  apply iSup_le
  rintro j _ ⟨x, hx, rfl⟩
  rw [Submodule.mem_comap]
  obtain rfl | h := eq_or_ne i j
  · rwa [DA.loc_eval_single]
  rw [DA.loc_eval_single_of_ne h]
  exact (U i).zero_mem

lemma dPi_single (i : ι) : (dPi U).comap (DA.loc p (single D i)) = U i := by
  refine le_antisymm ?_ (fun _ h => single_mem_dPi i h)
  intro x hx
  have := dPi_eval_le i (Submodule.mem_comap.mp hx)
  rwa [Submodule.mem_comap, DA.loc_eval_single] at this

lemma dPi_eval (i : ι) : (dPi U).map (DA.loc p (evalAddMonoidHom D i)) = U i :=
  le_antisymm (Submodule.map_le_iff_le_comap.mpr (dPi_eval_le i))
    (fun _ h => ⟨_, single_mem_dPi i h, DA.loc_eval_single ..⟩)

lemma mem_dPi [Finite ι] {x : DLoc p (∀ i, D i)} :
    x ∈ dPi U ↔ ∀ i, DA.loc p (evalAddMonoidHom D i) x ∈ U i := by
  refine ⟨fun h i => dPi_eval_le i h, fun h => ?_⟩
  let := Fintype.ofFinite ι
  rw [← DA.loc_sum_single x]
  exact Submodule.sum_mem _ fun i _ => single_mem_dPi i (h i)

lemma dPi_shift [Finite ι] (t : ℝ) :
    dPi (fun i => shift t (U i)) = shift t (dPi U) := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rw [map_shift]
    exact shift_mono (le_iSup_of_le i le_rfl)
  · intro x hx
    rw [mem_dPi]
    intro i
    rw [← dPi_eval (U := U) i, ← map_shift]
    exact ⟨x, hx, rfl⟩

section
variable [Finite ι]

lemma dPi_std : dPi (fun i => std p (DA p (D i))) = std p _ := by
  apply le_antisymm
  · exact iSup_le fun i => map_std_le _
  rintro _ ⟨x, rfl⟩
  exact mem_dPi.mpr fun i => ⟨_, (DA.loc_inc ..).symm⟩

lemma Between.dPi {a b : ℝ} (h : ∀ i, Between a b (U i)) : Between a b (dPi U) := by
  rw [Between, ← dPi_std, ← dPi_shift, ← dPi_shift]
  exact ⟨dPi_mono fun i => (h i).1, dPi_mono fun i => (h i).2⟩

lemma IsLat.dPi (h : ∀ i, IsLat (U i)) : IsLat (dPi U) := by
  choose a b hi using h
  obtain ⟨x, hx⟩ := (Set.finite_range a).bddBelow
  obtain ⟨y, hy⟩ := (Set.finite_range b).bddAbove
  exact (Between.dPi (fun i => (hi i).mono
    (hx (Set.mem_range_self i)) (hy (Set.mem_range_self i)))).isLat

end

private lemma dPi_quotient (i : ι) (h : ∀ j, j ≠ i → U j = V j) :
    let g := DA.loc p (QuotientAddGroup.mk' (single D i).range)
    (dPi U).map g = (dPi V).map g := by
  intro g
  have hex : Exact (DA.loc p (single D i)) g :=
    DA.loc_exact p (exact_range_quotient _)
  rw [dPi, dPi, Submodule.map_iSup, Submodule.map_iSup]
  apply iSup_congr
  intro j
  obtain rfl | hn := eq_or_ne j i
  · rw [← Submodule.map_comp, ← Submodule.map_comp,
      show g ∘ₗ DA.loc p (single D j) = 0 from LinearMap.ext hex.apply_apply_eq_zero,
      Submodule.map_zero, Submodule.map_zero]
  · rw [h j hn]

variable [FiberAPI] [Fintype ι] [∀ i, Finite (D i)] [∀ i, PPower p (D i)]

private lemma gap_dPi_aux (s : Finset ι)
    (hU : ∀ i, IsLat (U i)) (hV : ∀ i, IsLat (V i))
    (h : ∀ i ∉ s, U i = V i) :
    boxGap p (dPi U) (dPi V) = ∑ i ∈ s, boxGap p (U i) (V i) := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    rw [Finset.sum_empty, show U = V from funext fun i => h i (Finset.notMem_empty i)]
    exact (fiber p _).gap_self (IsLat.dPi hV)
  | @insert i s hi ih =>
    let W : ∀ j, DRaw p (D j) := fun j => if j = i then V j else U j
    have hW (j) : IsLat (W j) := by
      unfold W
      split
      · exact hV j
      · exact hU j
    have hne (j) (hn : j ≠ i) : U j = W j := (ite_eq_right hn).symm
    have hwi : W i = V i := ite_eq_left rfl
    have hwv (j) (hj : j ∉ s) : W j = V j := by
      obtain rfl | hn := eq_or_ne j i
      · exact hwi
      · exact (hne _ hn).symm.trans (h _ (by simp [hn, hj]))
    rw [Finset.sum_insert hi,
      Finset.sum_congr (s₂ := s) (g := fun j => boxGap p (W j) (V j)) rfl
        (fun j hj => by rw [hne j (by rintro rfl; contradiction)]),
      ← ih hW hwv]
    have hex := DA.loc_exact p (exact_range_quotient (single D i))
    have aux {X : ∀ j, DRaw p (D j)} (hX : ∀ j, IsLat (X j)) :
        boxGap p ((dPi X ⊔ dPi V).comap (DA.loc p (single D i)))
          ((dPi V).comap (DA.loc p (single D i))) =
        boxGap p (X i) (V i) := by
      rw [← dPi_sup, dPi_single, dPi_single]
      exact (fiber p _).gap_sup (hX i) (hV i)
    rw [FiberFacts.gap_exact hex (IsLat.dPi hU) (IsLat.dPi hV),
      FiberFacts.gap_exact hex (IsLat.dPi hW) (IsLat.dPi hV),
      aux hU, aux hW, hwi,
      show boxGap p (V i) (V i) = 0 from (fiber p _).gap_self (hV i),
      zero_add, dPi_quotient i hne]

lemma gap_dPi (hU : ∀ i, IsLat (U i)) (hV : ∀ i, IsLat (V i)) :
    boxGap p (dPi U) (dPi V) = ∑ i, boxGap p (U i) (V i) :=
  gap_dPi_aux _ hU hV (fun i hi => (hi (Finset.mem_univ i)).elim)

lemma rank_dPi (hU : ∀ i, IsLat (U i)) (hV : ∀ i, IsLat (V i)) :
    (fiber p _).rank (dPi U) (dPi V) = ∑ i, (fiber p _).rank (U i) (V i) := by
  change boxGap p _ _ + boxGap p _ _ = _
  rw [gap_dPi hU hV, gap_dPi hV hU, ← Finset.sum_add_distrib]
  rfl

end

/-! ## Finite direct sums -/

section

open Set Filter MeasureTheory
open scoped Topology

open Function
open AddMonoidHom (single)
open _root_.Pi (evalAddMonoidHom)

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {D : ι → Type}
  [∀ i, AddCommGroup (D i)]

variable {a b h k : ℝ} {U V : ∀ i, DShell p (D i)}

lemma directPi_apply (U : ∀ i, DShell p (D i)) (u : ℝ) :
    directPi U u = dPi (fun i => U i u) := by
  rw [directPi, iSup_apply]
  rfl

lemma directPi_single (i : ι) : restrict (single D i) (directPi U) = U i := by
  funext u
  rw [restrict, directPi_apply, dPi_single]

lemma directPi_eval (i : ι) : project (evalAddMonoidHom D i) (directPi U) = U i := by
  funext u
  rw [project, directPi_apply, dPi_eval]

section
variable [Finite ι]

lemma directPi_delta (t : ℝ) :
    directPi (fun i => delta t (U i)) = delta t (directPi U) := by
  funext u
  rw [directPi_apply]
  change dPi (fun i => shift _ (U i u)) = shift _ (directPi U u)
  rw [directPi_apply, dPi_shift]

lemma directPi_std : directPi (fun i _ => std p (DA p (D i))) = (fun _ => std p _) := by
  funext u
  rw [directPi_apply, dPi_std]

lemma BetweenOn.directPi (hU : ∀ i, BetweenOn h k (U i) a b) :
    BetweenOn h k (directPi U) a b := by
  intro u hu
  rw [directPi_apply]
  exact Between.dPi fun i => hU i hu

end

variable [ShellAPI] [∀ i, Finite (D i)] [∀ i, PPower p (D i)]

lemma IsShellOn.directPi [Finite ι] (hU : ∀ i, IsShellOn (U i) a b) :
    IsShellOn (directPi U) a b := by
  constructor
  · choose h k hb using fun i => (hU i).bounded
    obtain ⟨x, hx⟩ := (Set.finite_range h).bddBelow
    obtain ⟨y, hy⟩ := (Set.finite_range k).bddAbove
    exact ⟨x, y, BetweenOn.directPi (fun i => (hb i).mono
      (hx (Set.mem_range_self i)) (hy (Set.mem_range_self i)))⟩
  · choose X hs hl ht using fun i => (hU i).approx
    refine ⟨fun n u => dPi (fun i => X i n u),
      fun n => (StepOn.pi (fun i => hs i n)).map dPi,
      fun n u hu => IsLat.dPi fun i => hl i n u hu, ?_⟩
    filter_upwards [ae_all_iff.mpr ht, ae_restrict_mem measurableSet_Ioc] with u ht hu
    let := Fintype.ofFinite ι
    rw [directPi_apply, ← Finset.sum_const_zero (s := Finset.univ (α := ι))]
    exact (tendsto_finsetSum _ (fun i _ => ht i)).congr fun n =>
      (rank_dPi (fun i => hl i n u hu) (fun i => (hU i).isLat hu)).symm

variable [Fintype ι]

lemma gapOn_directPi (hU : ∀ i, IsShellOn (U i) a b) (hV : ∀ i, IsShellOn (V i) a b) :
    gapOn (directPi U) (directPi V) a b = ∑ i, gapOn (U i) (V i) a b := by
  unfold gapOn
  rw [← integral_finsetSum Finset.univ
    (fun i _ => ShellFacts.integrable_gap (hU i) (hV i))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [directPi_apply, directPi_apply,
    gap_dPi (fun i => (hU i).isLat hu) (fun i => (hV i).isLat hu), Finset.mul_sum]

lemma cost_directPi (hU : ∀ i, IsShellOn (U i) a b) :
    (shellOn p _ a b).cost (directPi U) = ∑ i, (shellOn p _ a b).cost (U i) := by
  change gapOn (fun _ => std p _) _ a b - gapOn _ (fun _ => std p _) a b = _
  have hs : ∀ i, IsShellOn (fun _ => std p (DA p (D i))) a b :=
    fun _ => isShellOn_std
  rw [← directPi_std, gapOn_directPi hs hU, gapOn_directPi hU hs, ← Finset.sum_sub_distrib]
  rfl

lemma dSq_directPi (hU : ∀ i, IsShellOn (U i) a b) (hV : ∀ i, IsShellOn (V i) a b) :
    (shellOn p _ a b).dSq (directPi U) (directPi V) =
      ∑ i, (shellOn p _ a b).dSq (U i) (V i) := by
  simp only [dSq_shell]
  rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ
    (fun i _ => pair_integrable (hU i) (hV i))]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [← directPi_delta, ← directPi_delta,
    gapOn_directPi (fun i => (hU i).delta _) hV,
    gapOn_directPi (fun i => (hV i).delta _) hU,
    Finset.sum_add_distrib]

end

end OAI.NumberTheory.Langlands.Digit
