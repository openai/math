module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Iterated coordinate derivatives

* Locality
* Comparison to `iteratedFDeriv`, including two-way norm bounds
* Schwarz's lemma and symmetry under any permutation
* Linearity results

For Within versions we regularly assume `x ∈ s` and `UniqueDiffOn ℝ s`.
Symmetry also assumes `x ∈ closure (interior s)`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Extensions

open _root_.Filter Topology _root_.Set
open scoped _root_.ContDiff

variable {ι κ F G : Type*} [DecidableEq ι]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {f g : (ι → ℝ) → F} {s t : Set (ι → ℝ)} {x : ι → ℝ} {l r : List ι}

/-! ### Locality -/

protected theorem Extensions.Filter.EventuallyEq.pds (h : f =ᶠ[𝓝 x] g) (l : List ι) :
    pds l f =ᶠ[𝓝 x] pds l g := by
  induction l with
  | nil => exact h
  | cons i _ ih => exact ih.pd i

theorem Extensions.Filter.EventuallyEq.pds_eq (h : f =ᶠ[𝓝 x] g) :
    pds l f x = pds l g x :=
  (h.pds l).eq_of_nhds

protected theorem Extensions.Set.EqOn.pds (h : EqOn f g s) (hs : IsOpen s) (l : List ι) :
    EqOn (pds l f) (pds l g) s :=
  fun _ hx => (h.eventuallyEq_of_mem (hs.mem_nhds hx)).pds_eq

protected theorem Extensions.Filter.EventuallyEq.pdsWithin (h : f =ᶠ[𝓝[s] x] g) (l : List ι) :
    pdsWithin s l f =ᶠ[𝓝[s] x] pdsWithin s l g := by
  induction l with
  | nil => exact h
  | cons i _ ih => exact ih.pdWithin i

theorem Extensions.Filter.EventuallyEq.pdsWithin_eq (h : f =ᶠ[𝓝[s] x] g) (hx : f x = g x) :
    pdsWithin s l f x = pdsWithin s l g x := by
  induction l with
  | nil => exact hx
  | cons i l ih => exact (h.pdsWithin l).pdWithin_eq ih

protected theorem Extensions.Set.EqOn.pdsWithin (h : EqOn f g s) (l : List ι) :
    EqOn (pdsWithin s l f) (pdsWithin s l g) s := by
  induction l with
  | nil => exact h
  | cons i _ ih => exact ih.pdWithin i

theorem pdsWithin_eventually_congr_set (h : s =ᶠ[𝓝 x] t) :
    pdsWithin s l f =ᶠ[𝓝 x] pdsWithin t l f := by
  induction l with
  | nil => exact EventuallyEq.refl _ _
  | cons i l ih =>
    rw [pdsWithin_cons, pdsWithin_cons]
    refine (pdWithin_eventually_congr_set h).trans ?_
    filter_upwards [ih.eventually_nhds] with y hy
    change pdsWithin s l f =ᶠ[𝓝 y] pdsWithin t l f at hy
    exact (hy.filter_mono nhdsWithin_le_nhds).pdWithin_eq hy.eq_of_nhds

theorem pdsWithin_congr_set (h : s =ᶠ[𝓝 x] t) :
    pdsWithin s l f x = pdsWithin t l f x :=
  (pdsWithin_eventually_congr_set h).eq_of_nhds

theorem pdsWithin_of_mem_nhds (hs : s ∈ 𝓝 x) :
    pdsWithin s l f x = pds l f x := by
  rw [pdsWithin_congr_set (eventuallyEqSet_univ.mpr hs), pdsWithin_univ]

theorem pdsWithin_of_isOpen (hs : IsOpen s) (hx : x ∈ s) :
    pdsWithin s l f x = pds l f x :=
  pdsWithin_of_mem_nhds (hs.mem_nhds hx)

variable [Fintype ι] {n : ℕ}

/-! ### Comparison with iterated derivatives -/

theorem pdsWithin_ofFn (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ n f s x) (i : Fin n → ι) :
    pdsWithin s (List.ofFn i) f x =
      iteratedFDerivWithin ℝ n f s x (fun k => Pi.single (i k) 1) := by
  induction n generalizing x with
  | zero => rw [List.ofFn_zero, pdsWithin_nil, iteratedFDerivWithin_zero_apply]
  | succ n ih =>
    have hn : (n : WithTop ℕ∞) < ↑(n + 1) := by exact_mod_cast Nat.lt_succ_self n
    have he : pdsWithin s (List.ofFn (fun j => i j.succ)) f =ᶠ[𝓝[s] x]
        fun y => iteratedFDerivWithin ℝ n f s y (fun k => Pi.single (i k.succ) 1) := by
      have h := (hf.of_le hn.le).eventually (by simp)
      rw [insert_eq_of_mem hx] at h
      filter_upwards [self_mem_nhdsWithin, h] with y hy hfy using ih hy hfy _
    have hd := hf.differentiableWithinAt_iteratedFDerivWithin hn (by rwa [insert_eq_of_mem hx])
    rw [List.ofFn_succ, pdsWithin_cons, (he.pdWithin _).eq_of_nhdsWithin hx,
      iteratedFDerivWithin_succ_apply_left, pdWithin,
      fderivWithin_continuousMultilinear_apply_const (hs x hx) hd]
    rfl

theorem pds_ofFn (hf : ContDiffAt ℝ n f x) (i : Fin n → ι) :
    pds (List.ofFn i) f x =
      iteratedFDeriv ℝ n f x (fun k => Pi.single (i k) 1) := by
  simpa only [pdsWithin_univ, iteratedFDerivWithin_univ] using
    pdsWithin_ofFn uniqueDiffOn_univ (mem_univ _) hf.contDiffWithinAt i

theorem pdsWithin_eq_iteratedFDerivWithin (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ l.length f s x) :
    pdsWithin s l f x =
      iteratedFDerivWithin ℝ l.length f s x (fun k => Pi.single (l.get k) 1) := by
  simpa only [List.ofFn_get] using pdsWithin_ofFn hs hx hf l.get

theorem pds_eq_iteratedFDeriv (hf : ContDiffAt ℝ l.length f x) :
    pds l f x = iteratedFDeriv ℝ l.length f x (fun k => Pi.single (l.get k) 1) := by
  simpa only [List.ofFn_get] using pds_ofFn hf l.get

theorem pdsWithin_eq_pds (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffAt ℝ l.length f x) :
    pdsWithin s l f x = pds l f x := by
  rw [pds_eq_iteratedFDeriv hf,
    pdsWithin_eq_iteratedFDerivWithin hs hx hf.contDiffWithinAt,
    iteratedFDerivWithin_eq_iteratedFDeriv hs hf hx]

theorem iteratedFDerivWithin_of_mem_nhdsWithin {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → F} {s t : Set E} {x : E}
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hx : x ∈ s) (hst : t ∈ 𝓝[s] x)
    (hf : ContDiffWithinAt ℝ n f t x) :
    iteratedFDerivWithin ℝ n f s x = iteratedFDerivWithin ℝ n f t x := by
  have h := eventually_nhdsWithin_iff.mp (hf.eventually (by simp))
  have h' := eventually_nhdsWithin_iff.mp (show ∀ᶠ y in 𝓝[s] x, y ∈ t from hst)
  obtain ⟨u, hu, ho, hxu⟩ := mem_nhds_iff.mp (h.and h')
  have hsub : s ∩ u ⊆ t ∩ u := fun _ hy => ⟨(hu hy.2).2 hy.1, hy.2⟩
  have hd : ContDiffOn ℝ n f (t ∩ u) := fun _ hy =>
    ((hu hy.2).1 (mem_insert_of_mem x hy.1)).mono inter_subset_left
  simpa only [iteratedFDerivWithin_inter (ho.mem_nhds hxu)] using
    iteratedFDerivWithin_subset hsub (hs.inter ho) (ht.inter ho) hd ⟨hx, hxu⟩

theorem pdsWithin_of_mem_nhdsWithin
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hx : x ∈ s) (hst : t ∈ 𝓝[s] x)
    (hf : ContDiffWithinAt ℝ l.length f t x) :
    pdsWithin s l f x = pdsWithin t l f x := by
  rw [pdsWithin_eq_iteratedFDerivWithin hs hx (hf.mono_of_mem_nhdsWithin hst),
    pdsWithin_eq_iteratedFDerivWithin ht (mem_of_mem_nhdsWithin hx hst) hf,
    iteratedFDerivWithin_of_mem_nhdsWithin hs ht hx hst hf]

/-! ### Multilinear norm comparisons -/

section Multilinear

variable [Fintype κ]
variable (L : ContinuousMultilinearMap ℝ (fun _ : κ => (ι → ℝ)) F)

theorem norm_cmm_single_one_le (i : κ → ι) :
    ‖L (fun k => Pi.single (i k) 1)‖ ≤ ‖L‖ := by
  simpa only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] using
    L.le_opNorm (fun k => Pi.single (i k) 1)

variable [DecidableEq κ]

theorem cmm_apply_eq_sum (v : κ → ι → ℝ) :
    L v = ∑ i : κ → ι, (∏ k, v k (i k)) • L (fun k => Pi.single (i k) 1) := by
  have he : v = fun k => ∑ j, v k j • Pi.single j (1 : ℝ) :=
    funext fun k => (sum_smul_single_one (v k)).symm
  conv_lhs => rw [he, L.map_sum (fun k j => v k j • (Pi.single j 1 : ι → ℝ))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact L.map_smul_univ (fun k => v k (i k)) (fun k => Pi.single (i k) 1)

theorem norm_cmm_le_sum :
    ‖L‖ ≤ ∑ i : κ → ι, ‖L (fun k => Pi.single (i k) 1)‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  rw [cmm_apply_eq_sum, mul_comm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, norm_prod]
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun k _ => ?_)) (norm_nonneg _)
  exact norm_le_pi_norm (v k) (i k)

omit [DecidableEq κ] in
theorem norm_cmm_le {M : ℝ} (h : ∀ i : κ → ι, ‖L (fun k => Pi.single (i k) 1)‖ ≤ M) :
    ‖L‖ ≤ (Fintype.card ι : ℝ) ^ Fintype.card κ * M := by
  classical
  refine (norm_cmm_le_sum L).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow]
    using (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)

end Multilinear

variable {M : ℝ}

theorem norm_pds_le (hf : ContDiffAt ℝ l.length f x) :
    ‖pds l f x‖ ≤ ‖iteratedFDeriv ℝ l.length f x‖ := by
  rw [pds_eq_iteratedFDeriv hf]
  exact norm_cmm_single_one_le _ _

theorem norm_pdsWithin_le (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ l.length f s x) :
    ‖pdsWithin s l f x‖ ≤ ‖iteratedFDerivWithin ℝ l.length f s x‖ := by
  rw [pdsWithin_eq_iteratedFDerivWithin hs hx hf]
  exact norm_cmm_single_one_le _ _

theorem iteratedFDeriv_apply_eq_sum_pds (hf : ContDiffAt ℝ n f x)
    (v : Fin n → ι → ℝ) :
    iteratedFDeriv ℝ n f x v =
      ∑ i : Fin n → ι, (∏ k, v k (i k)) • pds (List.ofFn i) f x := by
  simp only [pds_ofFn hf]
  exact cmm_apply_eq_sum _ _

theorem iteratedFDerivWithin_apply_eq_sum_pdsWithin (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ n f s x)
    (v : Fin n → ι → ℝ) :
    iteratedFDerivWithin ℝ n f s x v =
      ∑ i : Fin n → ι, (∏ k, v k (i k)) • pdsWithin s (List.ofFn i) f x := by
  simp only [pdsWithin_ofFn hs hx hf]
  exact cmm_apply_eq_sum _ _

theorem norm_iteratedFDeriv_le_sum_pds (hf : ContDiffAt ℝ n f x) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ ∑ i : Fin n → ι, ‖pds (List.ofFn i) f x‖ := by
  simp only [pds_ofFn hf]
  exact norm_cmm_le_sum _

theorem norm_iteratedFDerivWithin_le_sum_pdsWithin (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ n f s x) :
    ‖iteratedFDerivWithin ℝ n f s x‖ ≤ ∑ i : Fin n → ι, ‖pdsWithin s (List.ofFn i) f x‖ := by
  simp only [pdsWithin_ofFn hs hx hf]
  exact norm_cmm_le_sum _

theorem norm_iteratedFDeriv_le_of_pds (hf : ContDiffAt ℝ n f x)
    (h : ∀ l : List ι, l.length = n → ‖pds l f x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ (Fintype.card ι : ℝ) ^ n * M := by
  simpa only [Fintype.card_fin] using norm_cmm_le (iteratedFDeriv ℝ n f x)
    (fun i => by rw [← pds_ofFn hf]; exact h _ List.length_ofFn)

theorem norm_iteratedFDerivWithin_le_of_pdsWithin (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ n f s x)
    (h : ∀ l : List ι, l.length = n → ‖pdsWithin s l f x‖ ≤ M) :
    ‖iteratedFDerivWithin ℝ n f s x‖ ≤ (Fintype.card ι : ℝ) ^ n * M := by
  simpa only [Fintype.card_fin] using norm_cmm_le (iteratedFDerivWithin ℝ n f s x)
    (fun i => by rw [← pdsWithin_ofFn hs hx hf]; exact h _ List.length_ofFn)

/-! ### Symmetry -/

theorem pd_pd_eq (hf : ContDiffAt ℝ 2 f x) (i j : ι) :
    pd i (pd j f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) :=
  (pds_eq_iteratedFDeriv (l := [i, j]) hf).trans
    (iteratedFDeriv_two_apply f x (fun k => Pi.single ([i, j].get k) 1))

theorem pdWithin_pdWithin_eq (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ 2 f s x) (i j : ι) :
    pdWithin s i (pdWithin s j f) x =
      fderivWithin ℝ (fderivWithin ℝ f s) s x (Pi.single i 1) (Pi.single j 1) :=
  (pdsWithin_eq_iteratedFDerivWithin (l := [i, j]) hs hx hf).trans
    (iteratedFDerivWithin_two_apply f hs hx (fun k => Pi.single ([i, j].get k) 1))

theorem pd_comm (hf : ContDiffAt ℝ 2 f x) (i j : ι) :
    pd i (pd j f) x = pd j (pd i f) x := by
  rw [pd_pd_eq hf, pd_pd_eq hf]
  exact hf.isSymmSndFDerivAt (by simp) _ _

theorem pds_perm (hp : l.Perm r) (hf : ContDiffAt ℝ l.length f x) :
    pds l f x = pds r f x := by
  induction hp generalizing x with
  | nil => rfl
  | @cons i l r _ ih =>
    rw [pds_cons, pds_cons]
    apply Filter.EventuallyEq.pd_eq
    have hn : (l.length : WithTop ℕ∞) ≤ (i :: l).length := by
      exact_mod_cast Nat.le_succ _
    filter_upwards [(hf.of_le hn).eventually (by simp)] with y hy using ih hy
  | swap j i l =>
    exact pd_comm (hf.pds l (by rw [add_comm]; exact_mod_cast le_rfl)) i j
  | trans h _ ih ih' =>
    exact (ih hf).trans (ih' (by rwa [← h.length_eq]))

theorem pdsWithin_perm (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hx' : x ∈ closure (interior s))
    (hp : l.Perm r) (hf : ContDiffWithinAt ℝ l.length f s x) :
    pdsWithin s l f x = pdsWithin s r f x := by
  have : (𝓝[interior s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx'
  have hc (l' : List ι) (hl : l.length = l'.length) :
      ContinuousWithinAt (pdsWithin s l' f) (interior s) x :=
    (hf.pdsWithin hs hx l' (m := 0) (by rw [zero_add, hl])).continuousWithinAt.mono
      interior_subset
  refine tendsto_nhds_unique_of_eventuallyEq (hc l rfl) (hc r hp.length_eq) ?_
  have h := (hf.eventually (by simp)).filter_mono
    (nhdsWithin_mono x (interior_subset.trans (subset_insert _ _)))
  filter_upwards [self_mem_nhdsWithin, h] with y hy hfy
  have hy' : s ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hy
  rw [pdsWithin_of_mem_nhds hy', pdsWithin_of_mem_nhds hy']
  exact pds_perm hp (hfy.contDiffAt hy')

theorem pdWithin_comm (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hx' : x ∈ closure (interior s))
    (hf : ContDiffWithinAt ℝ 2 f s x) (i j : ι) :
    pdWithin s i (pdWithin s j f) x = pdWithin s j (pdWithin s i f) x :=
  pdsWithin_perm hs hx hx' (List.Perm.swap j i []) hf

theorem pds_comm (hf : ContDiffAt ℝ (l.length + r.length) f x) :
    pds l (pds r f) x = pds r (pds l f) x := by
  rw [← pds_append, ← pds_append]
  exact pds_perm List.perm_append_comm
    (by rwa [List.length_append, Nat.cast_add])

theorem pdsWithin_comm (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hx' : x ∈ closure (interior s))
    (hf : ContDiffWithinAt ℝ (l.length + r.length) f s x) :
    pdsWithin s l (pdsWithin s r f) x = pdsWithin s r (pdsWithin s l f) x := by
  rw [← pdsWithin_append, ← pdsWithin_append]
  exact pdsWithin_perm hs hx hx' List.perm_append_comm
    (by rwa [List.length_append, Nat.cast_add])

theorem pds_pd_comm (hf : ContDiffAt ℝ (l.length + 1) f x) (i : ι) :
    pds l (pd i f) x = pd i (pds l f) x :=
  pds_comm (r := [i]) hf

theorem pdsWithin_pdWithin_comm (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hx' : x ∈ closure (interior s))
    (hf : ContDiffWithinAt ℝ (l.length + 1) f s x) (i : ι) :
    pdsWithin s l (pdWithin s i f) x = pdWithin s i (pdsWithin s l f) x :=
  pdsWithin_comm (r := [i]) hs hx hx' hf

/-! ### Constants and linear maps -/

omit [Fintype ι] in
theorem pdsWithin_zero :
    pdsWithin s l (0 : (ι → ℝ) → F) x = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have h : pdsWithin s l (0 : (ι → ℝ) → F) = 0 := funext fun _ => ih
    rw [pdsWithin_cons, h, pdWithin_zero]

omit [Fintype ι] in
theorem pds_zero :
    pds l (0 : (ι → ℝ) → F) x = 0 := by
  rw [← pdsWithin_univ, pdsWithin_zero]

omit [Fintype ι] in
theorem pdsWithin_const (hl : l ≠ []) (c : F) :
    pdsWithin s l (fun _ => c) x = 0 := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l i _ =>
    have h : pdWithin s i (fun _ => c) = 0 := funext fun _ => pdWithin_const c
    rw [pdsWithin_append, pdsWithin_cons, pdsWithin_nil, h, pdsWithin_zero]

omit [Fintype ι] in
theorem pds_const (hl : l ≠ []) (c : F) :
    pds l (fun _ => c) x = 0 := by
  rw [← pdsWithin_univ, pdsWithin_const hl]

theorem pdsWithin_clm_comp (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (L : F →L[ℝ] G)
    (hf : ContDiffWithinAt ℝ l.length f s x) :
    pdsWithin s l (fun y => L (f y)) x = L (pdsWithin s l f x) := by
  have hg := L.contDiff.contDiffAt.comp_contDiffWithinAt x hf
  change pdsWithin s l (L ∘ f) x = _
  rw [pdsWithin_eq_iteratedFDerivWithin hs hx hg,
    pdsWithin_eq_iteratedFDerivWithin hs hx hf,
    L.iteratedFDerivWithin_comp_left hf hs hx le_rfl]
  rfl

theorem pds_clm_comp (L : F →L[ℝ] G) (hf : ContDiffAt ℝ l.length f x) :
    pds l (fun y => L (f y)) x = L (pds l f x) := by
  simpa only [pdsWithin_univ] using
    pdsWithin_clm_comp uniqueDiffOn_univ (mem_univ _) L hf.contDiffWithinAt

theorem pdsWithin_fst {f : (ι → ℝ) → F × G} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ l.length f s x) :
    pdsWithin s l (fun y => (f y).1) x = (pdsWithin s l f x).1 :=
  pdsWithin_clm_comp hs hx (ContinuousLinearMap.fst ℝ F G) hf

theorem pds_fst {f : (ι → ℝ) → F × G}
    (hf : ContDiffAt ℝ l.length f x) :
    pds l (fun y => (f y).1) x = (pds l f x).1 :=
  pds_clm_comp (ContinuousLinearMap.fst ℝ F G) hf

theorem pdsWithin_snd {f : (ι → ℝ) → F × G} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ l.length f s x) :
    pdsWithin s l (fun y => (f y).2) x = (pdsWithin s l f x).2 :=
  pdsWithin_clm_comp hs hx (ContinuousLinearMap.snd ℝ F G) hf

theorem pds_snd {f : (ι → ℝ) → F × G}
    (hf : ContDiffAt ℝ l.length f x) :
    pds l (fun y => (f y).2) x = (pds l f x).2 :=
  pds_clm_comp (ContinuousLinearMap.snd ℝ F G) hf

theorem pdsWithin_prodMk {g : (ι → ℝ) → G} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ l.length f s x)
    (hg : ContDiffWithinAt ℝ l.length g s x) :
    pdsWithin s l (fun y => (f y, g y)) x = (pdsWithin s l f x, pdsWithin s l g x) :=
  Prod.ext (pdsWithin_fst hs hx (hf.prodMk hg)).symm (pdsWithin_snd hs hx (hf.prodMk hg)).symm

theorem pds_prodMk {g : (ι → ℝ) → G} (hf : ContDiffAt ℝ l.length f x)
    (hg : ContDiffAt ℝ l.length g x) :
    pds l (fun y => (f y, g y)) x = (pds l f x, pds l g x) :=
  Prod.ext (pds_fst (hf.prodMk hg)).symm (pds_snd (hf.prodMk hg)).symm

section Pi

variable [Fintype κ] {H : κ → Type*}
  [∀ j, NormedAddCommGroup (H j)] [∀ j, NormedSpace ℝ (H j)]
  {φ : ∀ j, (ι → ℝ) → H j} {Φ : (ι → ℝ) → ∀ j, H j}

theorem pdsWithin_apply (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (h : ContDiffWithinAt ℝ l.length Φ s x) (j : κ) :
    pdsWithin s l (fun y => Φ y j) x = pdsWithin s l Φ x j :=
  pdsWithin_clm_comp hs hx (ContinuousLinearMap.proj j) h

theorem pds_apply (h : ContDiffAt ℝ l.length Φ x) (j : κ) :
    pds l (fun y => Φ y j) x = pds l Φ x j :=
  pds_clm_comp (ContinuousLinearMap.proj j) h

theorem pdsWithin_pi (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (h : ∀ j, ContDiffWithinAt ℝ l.length (φ j) s x) :
    pdsWithin s l (fun y j => φ j y) x = fun j => pdsWithin s l (φ j) x :=
  funext fun j => (pdsWithin_apply (Φ := fun y j => φ j y) hs hx
    (contDiffWithinAt_pi.mpr h) j).symm

theorem pds_pi (h : ∀ j, ContDiffAt ℝ l.length (φ j) x) :
    pds l (fun y j => φ j y) x = fun j => pds l (φ j) x :=
  funext fun j => (pds_apply (Φ := fun y j => φ j y)
    (contDiffAt_pi.mpr h) j).symm

end Pi

/-! ### Scalar multiplication -/

theorem pdsWithin_const_smul (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (c : ℝ) :
    pdsWithin s l (c • f) x = c • pdsWithin s l f x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have h : EqOn (pdsWithin s l (c • f)) (c • pdsWithin s l f) s := fun _ hy => ih hy
    exact (h.pdWithin i hx).trans (pdWithin_const_smul (hs x hx) c)

theorem pds_const_smul (c : ℝ) :
    pds l (c • f) x = c • pds l f x := by
  rw [← pdsWithin_univ, pdsWithin_const_smul uniqueDiffOn_univ (mem_univ x),
    pdsWithin_univ]

theorem pdsWithin_fun_const_smul (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (c : ℝ) :
    pdsWithin s l (fun y => c • f y) x = c • pdsWithin s l f x :=
  pdsWithin_const_smul hs hx c

theorem pds_fun_const_smul (c : ℝ) :
    pds l (fun y => c • f y) x = c • pds l f x :=
  pds_const_smul c

theorem pdsWithin_const_mul {f : (ι → ℝ) → ℝ} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (c : ℝ) :
    pdsWithin s l (fun y => c * f y) x = c * pdsWithin s l f x :=
  pdsWithin_fun_const_smul hs hx c

theorem pds_const_mul {f : (ι → ℝ) → ℝ} (c : ℝ) :
    pds l (fun y => c * f y) x = c * pds l f x :=
  pds_fun_const_smul c

theorem pdsWithin_smul_const {f : (ι → ℝ) → ℝ} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ l.length f s x) (c : F) :
    pdsWithin s l (fun y => f y • c) x = pdsWithin s l f x • c :=
  pdsWithin_clm_comp hs hx ((ContinuousLinearMap.lsmul ℝ ℝ).flip c) hf

theorem pds_smul_const {f : (ι → ℝ) → ℝ}
    (hf : ContDiffAt ℝ l.length f x) (c : F) :
    pds l (fun y => f y • c) x = pds l f x • c :=
  pds_clm_comp ((ContinuousLinearMap.lsmul ℝ ℝ).flip c) hf

/-! ### Sums -/

theorem pdsWithin_add (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ l.length f s x)
    (hg : ContDiffWithinAt ℝ l.length g s x) :
    pdsWithin s l (f + g) x = pdsWithin s l f x + pdsWithin s l g x := by
  rw [pdsWithin_eq_iteratedFDerivWithin hs hx (f := f + g) (hf.add hg),
    pdsWithin_eq_iteratedFDerivWithin hs hx hf,
    pdsWithin_eq_iteratedFDerivWithin hs hx hg,
    iteratedFDerivWithin_add_apply hf hg hs hx]
  rfl

theorem pds_add (hf : ContDiffAt ℝ l.length f x)
    (hg : ContDiffAt ℝ l.length g x) :
    pds l (f + g) x = pds l f x + pds l g x := by
  rw [pds_eq_iteratedFDeriv (f := f + g) (hf.add hg),
    pds_eq_iteratedFDeriv hf,
    pds_eq_iteratedFDeriv hg,
    iteratedFDeriv_add_apply hf hg]
  rfl

theorem pdsWithin_fun_add (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ l.length f s x)
    (hg : ContDiffWithinAt ℝ l.length g s x) :
    pdsWithin s l (fun y => f y + g y) x = pdsWithin s l f x + pdsWithin s l g x :=
  pdsWithin_add hs hx hf hg

theorem pds_fun_add (hf : ContDiffAt ℝ l.length f x)
    (hg : ContDiffAt ℝ l.length g x) :
    pds l (fun y => f y + g y) x = pds l f x + pds l g x :=
  pds_add hf hg

theorem pdsWithin_neg (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    pdsWithin s l (-f) x = -pdsWithin s l f x := by
  simpa only [neg_one_smul] using
    pdsWithin_const_smul (f := f) (x := x) (l := l) hs hx (-1)

theorem pds_neg :
    pds l (-f) x = -pds l f x := by
  simpa only [neg_one_smul] using
    pds_const_smul (f := f) (x := x) (l := l) (-1)

theorem pdsWithin_fun_neg (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    pdsWithin s l (fun y => -f y) x = -pdsWithin s l f x :=
  pdsWithin_neg hs hx

theorem pds_fun_neg :
    pds l (fun y => -f y) x = -pds l f x :=
  pds_neg

theorem pdsWithin_sub (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ l.length f s x)
    (hg : ContDiffWithinAt ℝ l.length g s x) :
    pdsWithin s l (f - g) x = pdsWithin s l f x - pdsWithin s l g x := by
  rw [sub_eq_add_neg, pdsWithin_add hs hx hf (g := -g) hg.neg, pdsWithin_neg hs hx, sub_eq_add_neg]

theorem pds_sub (hf : ContDiffAt ℝ l.length f x)
    (hg : ContDiffAt ℝ l.length g x) :
    pds l (f - g) x = pds l f x - pds l g x := by
  rw [sub_eq_add_neg, pds_add hf (g := -g) hg.neg, pds_neg, sub_eq_add_neg]

theorem pdsWithin_fun_sub (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ l.length f s x)
    (hg : ContDiffWithinAt ℝ l.length g s x) :
    pdsWithin s l (fun y => f y - g y) x = pdsWithin s l f x - pdsWithin s l g x :=
  pdsWithin_sub hs hx hf hg

theorem pds_fun_sub (hf : ContDiffAt ℝ l.length f x)
    (hg : ContDiffAt ℝ l.length g x) :
    pds l (fun y => f y - g y) x = pds l f x - pds l g x :=
  pds_sub hf hg

variable {u : Finset κ} {φ : κ → (ι → ℝ) → F}

theorem pdsWithin_fun_sum (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (h : ∀ j ∈ u, ContDiffWithinAt ℝ l.length (φ j) s x) :
    pdsWithin s l (fun y => ∑ j ∈ u, φ j y) x = ∑ j ∈ u, pdsWithin s l (φ j) x := by
  rw [pdsWithin_eq_iteratedFDerivWithin hs hx (ContDiffWithinAt.sum h),
    iteratedFDerivWithin_fun_sum_apply hs hx h,
    sum_apply]
  exact Finset.sum_congr rfl fun j hj => (pdsWithin_eq_iteratedFDerivWithin hs hx (h j hj)).symm

theorem pds_fun_sum (h : ∀ j ∈ u, ContDiffAt ℝ l.length (φ j) x) :
    pds l (fun y => ∑ j ∈ u, φ j y) x = ∑ j ∈ u, pds l (φ j) x := by
  rw [pds_eq_iteratedFDeriv (ContDiffAt.sum h),
    iteratedFDeriv_fun_sum_apply h,
    sum_apply]
  exact Finset.sum_congr rfl fun j hj => (pds_eq_iteratedFDeriv (h j hj)).symm

theorem pdsWithin_sum (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (h : ∀ j ∈ u, ContDiffWithinAt ℝ l.length (φ j) s x) :
    pdsWithin s l (∑ j ∈ u, φ j) x = ∑ j ∈ u, pdsWithin s l (φ j) x := by
  rw [← pdsWithin_fun_sum hs hx h, Finset.sum_fn]

theorem pds_sum (h : ∀ j ∈ u, ContDiffAt ℝ l.length (φ j) x) :
    pds l (∑ j ∈ u, φ j) x = ∑ j ∈ u, pds l (φ j) x := by
  rw [← pds_fun_sum h, Finset.sum_fn]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
