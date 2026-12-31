module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Higher partial derivatives

Symmetry, linearity, agreement, change of axes; compatibility with
mathlib iterated derivatives. See also `Calc.Leibniz` for nonlinear rules.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι κ : Type} [Axes E ι]
  {n : ℕ} {x : E} {f g : E → F}

theorem iter_axis (hf : CAt n f x) (a : Fin n → ι) :
    iteratedFDeriv ℝ n f x (fun j => axis E (a j)) = pds (List.ofFn a) f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hd := hf.differentiableAt_iteratedFDeriv (m := n)
      (by exact_mod_cast Nat.lt_succ_self n)
    rw [hd.iteratedFDeriv_succ_apply_left', List.ofFn_succ, pds_cons]
    have he : (fun z => iteratedFDeriv ℝ n f z (Fin.tail fun j => axis E (a j)))
        =ᶠ[𝓝 x] pds (List.ofFn fun j => a j.succ) f :=
      hf.ev_nat.mono fun _ hg => ih (hg.lower (by exact_mod_cast Nat.le_succ n)) _
    rw [he.fderiv_eq]; rfl

theorem pds_eq_iter (w : List ι) (hf : CAt w.length f x) :
    pds w f x = iteratedFDeriv ℝ w.length f x (fun i => axis E (w.get i)) := by
  rw [iter_axis hf w.get, List.ofFn_get]

theorem pd_comm (i j : ι) (hf : CAt 2 f x) :
    pd i (pd j f) x = pd j (pd i f) x := by
  have h (i j : ι) : pd i (pd j f) x =
      fderiv ℝ (fderiv ℝ f) x (axis E i) (axis E j) := by
    calc
      _ = _ := pds_eq_iter [i, j] hf
      _ = _ := iteratedFDeriv_two_apply ..
  rw [h, h]
  exact hf.isSymmSndFDerivAt (by simp) _ _

theorem pds_perm {u v : List ι} (h : u.Perm v) (hf : CAt u.length f x) :
    pds u f x = pds v f x := by
  induction h generalizing x with
  | nil => rfl
  | @cons i u v _ ih =>
    exact pd_congr i (hf.ev_nat.mono fun _ hg =>
      ih (hg.lower (Nat.cast_le.mpr (Nat.le_succ _))))
  | swap i j w =>
    exact pd_comm j i (hf.pds w (by exact_mod_cast (Nat.add_comm 2 w.length).le))
  | trans h _ ih ih' =>
    exact (ih hf).trans (ih' (h.length_eq ▸ hf))

theorem pds_clm (A : F →L[ℝ] G) (w : List ι) (hf : CAt w.length f x) :
    pds w (fun y => A (f y)) x = A (pds w f x) := by
  rw [pds_eq_iter w (hf.clm A), pds_eq_iter w hf]
  change iteratedFDeriv ℝ _ (A ∘ f) _ _ = _
  rw [A.iteratedFDeriv_comp_left hf le_rfl]
  rfl

theorem pds_add (w : List ι) (hf : CAt w.length f x) (hg : CAt w.length g x) :
    pds w (fun y => f y + g y) x = pds w f x + pds w g x := by
  change pds w (f + g) x = _
  rw [pds_eq_iter (f := f+g) w (hf.add hg), pds_eq_iter w hf, pds_eq_iter w hg,
    iteratedFDeriv_add_apply hf hg]
  rfl

theorem pds_apply [Fintype κ] {f : E → κ → F} (w : List ι) (hf : CAt w.length f x) (j : κ) :
    pds w (fun y => f y j) x = pds w f x j :=
  pds_clm (.proj j) w hf

theorem pds_neg (w : List ι) (f : E → F) (x : E) :
    pds w (fun y => -f y) x = -pds w f x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [pds_cons, funext ih, pd_neg]
    rfl

theorem pds_sub (w : List ι) (hf : CAt w.length f x) (hg : CAt w.length g x) :
    pds w (fun y => f y - g y) x = pds w f x - pds w g x := by
  simp_rw [sub_eq_add_neg]
  rw [pds_add w hf hg.neg, pds_neg]

theorem pds_const_of_ne_nil (w : List ι) (hw : w ≠ []) (c : F) :
    pds w (fun _ => c) x = 0 := by
  cases w with
  | nil => contradiction
  | cons i w =>
    rw [pds_eq_iter _ contDiffAt_const]
    simp [iteratedFDeriv_succ_const]

@[simp] theorem pds_zero (w : List ι) : pds w (fun _ => (0 : F)) x = 0 := by
  cases w
  · rfl
  · exact pds_const_of_ne_nil _ (by simp) _

theorem pds_sum {s : Finset κ} {f : κ → E → F} (w : List ι)
    (hf : ∀ j ∈ s, CAt w.length (f j) x) :
    pds w (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, pds w (f j) x := by
  rw [pds_eq_iter w (ContDiffAt.sum hf), iteratedFDeriv_fun_sum_apply hf, sum_apply]
  exact Finset.sum_congr rfl fun j hj => (pds_eq_iter w (hf j hj)).symm

theorem pds_prod {g : E → G} (w : List ι)
    (hf : CAt w.length f x) (hg : CAt w.length g x) :
    pds w (fun y => (f y, g y)) x = (pds w f x, pds w g x) :=
  Prod.ext (pds_clm (.fst _ _ _) w (hf.prodMk hg)).symm
    (pds_clm (.snd _ _ _) w (hf.prodMk hg)).symm

/-! ## Axis pullback -/

theorem pds_snoc (w : List ι) (i : ι) (f : E → F) :
    pds (w ++ [i]) f = pds w (pd i f) := pds_append ..

open Classical in
/-- Chain rule for substitutions whose derivatives map each axis
to a fixed multiple of a fixed axis or to zero. See also `Calc.Steps`. -/
theorem pds_partial_axes_smul [Axes F κ] (σ : ι → Option κ) (d : ι → ℝ)
    {A : E → F} {g : F → G} (hA : Differentiable ℝ A)
    (h : ∀ i y, pd i A y = d i • (σ i).elim 0 (axis F))
    (w : List ι) (hg : CAt w.length g (A x)) :
    pds w (fun y => g (A y)) x =
      if ∀ i ∈ w, σ i ≠ none then (w.map d).prod • pds (w.filterMap σ) g (A x) else 0 := by
  induction w using List.reverseRecOn generalizing g with
  | nil => simp
  | append_singleton w i ih =>
    rw [pds_snoc]
    have e : pd i (fun y => g (A y)) =ᶠ[𝓝 x]
        fun y => d i • fderiv ℝ g (A y) ((σ i).elim 0 (axis F)) := by
      filter_upwards [(hA x).continuousAt.eventually hg.ev_nat] with y hy
      rw [pd_chain _ (hy.diff (by simp)) (hA _), h, map_smul]
    rw [pds_congr w e]
    cases eq : σ i with
    | none => simp [eq]
    | some j =>
      let L := d i • ContinuousLinearMap.id ℝ G
      have hf := hg.pd (l := w.length) j (by simp)
      refine (ih (hf.clm L)).trans ?_
      rw [pds_clm L _ (hf.lower (Nat.cast_le.mpr (List.length_filterMap_le ..)))]
      simp [L, eq, pds_snoc, or_imp, forall_and, mul_smul]

open Classical in
/-- Chain rule for substitutions whose derivatives map each axis to
a fixed axis or to zero. -/
theorem pds_partial_axes [Axes F κ] (σ : ι → Option κ) {A : E → F} {g : F → G}
    (hA : Differentiable ℝ A)
    (h : ∀ i y, pd i A y = (σ i).elim 0 (axis F))
    (w : List ι) (hg : CAt w.length g (A x)) :
    pds w (fun y => g (A y)) x =
      if ∀ i ∈ w, σ i ≠ none then pds (w.filterMap σ) g (A x) else 0 := by
  simpa using pds_partial_axes_smul σ (fun _ => 1) hA (fun i y => by simp [h]) w hg

/-- Pullback preserving the axes (e.g. precomposing with addition). -/
theorem pds_axes {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes E ι]
    {G κ : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [Axes F κ]
    (σ : ι → κ) {A : E → F} {x : E} {g : F → G}
    (hA : Differentiable ℝ A)
    (h : ∀ y i, pd i A y = axis F (σ i))
    (w : List ι) (hg : CAt w.length g (A x)) :
    pds w (fun y => g (A y)) x = pds (w.map σ) g (A x) := by
  simpa using pds_partial_axes (some ∘ σ) hA (fun i y => h y i) w hg

section Prod

variable [Axes G κ]

theorem pds_left {g : E × G → F} {y : G} (w : List ι) (hg : CAt w.length g (x, y)) :
    pds w (fun z => g (z, y)) x = pds (w.map Sum.inl) g (x, y) := by
  refine pds_axes (A := fun z => (z, y)) _ (by fun_prop) (fun z i => ?_) w hg
  exact (pd_inl i (g := id) differentiableAt_id).symm.trans (pd_id _)

theorem pds_right {g : G × E → F} {y : G} (w : List ι) (hg : CAt w.length g (y, x)) :
    pds w (fun z => g (y, z)) x = pds (w.map Sum.inr) g (y, x) := by
  refine pds_axes (A := fun z => (y, z)) _ (by fun_prop) (fun z i => ?_) w hg
  exact (pd_inr i (g := id) differentiableAt_id).symm.trans (pd_id _)

end Prod

/-! ## Agreement -/

/-- Up-to-boundary agreement. -/
theorem pds_eq_boundary {s : Set E} (hx : x ∈ closure (interior s))
    (he : f =ᶠ[𝓝[s] x] g) (w : List ι)
    (hf : CAt w.length f x) (hg : CAt w.length g x) :
    pds w f x = pds w g x := by
  apply tendsto_nhds_unique_of_frequently_eq
    (hf.pds (l := 0) w (by simp)).continuousAt
    (hg.pds (l := 0) w (by simp)).continuousAt
  rw [eventuallyEq_nhdsWithin_iff] at he
  refine ((mem_closure_iff_frequently.mp hx).and_eventually he.eventually_nhds).mono ?_
  rintro y ⟨hy, hy'⟩
  apply pds_congr
  filter_upwards [mem_interior_iff_mem_nhds.mp hy, hy'] with z hz hz'
  exact hz' hz

theorem pd_eq_boundary {s : Set E} (hx : x ∈ closure (interior s))
    (he : f =ᶠ[𝓝[s] x] g) (i : ι)
    (hf : CAt 1 f x) (hg : CAt 1 g x) :
    pd i f x = pd i g x :=
  pds_eq_boundary hx he [i] hf hg

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
