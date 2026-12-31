module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKEval -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJetBound -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntWeak

-- internal

/-!
# Parametric smoothness of the extension

A jointly smooth family is sent to a jointly smooth family with parameter
derivatives commuting with extension. To any finite order k:

* curry as a smooth family in `CKSpace n` for sufficiently large n;
* package extended evaluations as continuous linear maps on that space,
  depending Cᵏ on **all of** `X d` (operator-norm regularity from
  the extension-and-embedding Sobolev bound through order k+1).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set
open scoped ContDiff

variable {d : ℕ} {E P ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {s : Set (X d)} {L : ℝ} {p : P} {f : P → X d → E}

omit [FiniteDimensional ℝ E] in
lemma contDiff_op_field [CompleteSpace E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {T : X d → F →L[ℝ] E} {A : ℝ} (hA : 0 ≤ A)
    (hc : ∀ x u, CAt (n+1) (fun y => T y u) x)
    (hb : ∀ w : List (Fin d), w.length ≤ n+1 →
      ∀ x u, ‖pds w (fun y => T y u) x‖ ≤ A * ‖u‖) :
    ContDiff ℝ n T := /-impl-/ by
  have h := cOn_op_field isOpen_univ hA (fun u x _ => hc x u) fun w hw x _ => hb w hw x
  exact contDiff_iff_contDiffAt.mpr fun x => h x (mem_univ x)

-- begin internal

open Filter MeasureTheory
open scoped Topology

private lemma ext_eval (hs : HGeom s L) {n k : ℕ} (hk : d + 2*(k+1) < 2*n) :
    ∃ T : X d → CKSpace n s E →L[ℝ] E, ContDiff ℝ k T ∧
      ∀ x ⦃u : CKSpace n s E⦄ ⦃g⦄, EqOn u.val g (closure (interior s)) → T x u = hExt s L g x := by
  have hvol : volume (interior s) ≠ ⊤ :=
    (hs.isBounded.subset interior_subset).measure_lt_top.ne
  have m (u : CKSpace n s E) :=
    hNorm_jet u.cOn hvol u.ckBd.bound (norm_nonneg _)
  let R := hExtCost E d n L *
    (Real.sqrt (hWords d n).card * Real.sqrt (volume.real (interior s)))
  have hC := hExtCost_nonneg E d n L
  have hR : 0 ≤ R := by unfold R; positivity
  let S (x : X d) : CKSpace n s E →ₗ[ℝ] E :=
    { toFun := fun u => hExt s L u.val x
      map_add' := fun u v => by
        rw [CKSpace.val_add, (m u).1.extend_add (m v).1 hs (by omega)]
        rfl
      map_smul' := fun a u => by
        rw [CKSpace.val_smul, (m u).1.extend_smul hs (by omega)]
        rfl }
  have bd (w : List (Fin d)) (hw : w.length ≤ k+1) (x) (u : CKSpace n s E) :
      ‖pds w (hExt s L u.val) x‖ ≤ R * ‖u‖ := by
    unfold R
    rw [mul_assoc]
    exact (((m u).1.embed hs hk).bound w hw x).trans
      (mul_le_mul_of_nonneg_left (m u).2 hC)
  let T x := (S x).mkContinuous R (bd [] (by simp) x)
  refine ⟨T, contDiff_op_field hR (fun x u => ?_) bd, fun x u _ he => ?_⟩
  · change CAt (k+1) (hExt s L u.val) x
    simpa [CAt] using (((m u).1.embed hs hk).reg.contDiffAt (x := x))
  · exact congrFun (hExt_congr hs (he.eventuallyEq_of_mem
      (ae_volIn_interior.mono fun _ hx => subset_closure hx))) x

private lemma ck_curry (hs : HGeom s L)
    (hf : ∀ y ∈ closure s, CAt ⊤ (Function.uncurry f) (p, y)) (n : ℕ) :
    ∃ U : P → CKSpace n s E, CAt ⊤ U p ∧
      ∀ᶠ q in 𝓝 p, EqOn (U q).val (f q) (closure (interior s)) :=
  CKSpace.exists_curry (hs.isBounded.subset interior_subset).isCompact_closure
    fun _ hx => (hf _ (closure_mono interior_subset hx)).lower le_top

-- end internal

lemma cAt_hExt (hs : HGeom s L)
    (hf : ∀ y ∈ closure s, CAt ⊤ (Function.uncurry f) (p, y)) (x : X d) :
    CAt ⊤ (fun z : P × X d => hExt s L (f z.1) z.2) (p, x) := /-impl-/ by
  refine contDiffAt_infty.mpr fun k => ?_
  obtain ⟨T, hT, val⟩ := ext_eval (E := E) hs (n := d+k+2) (k := k) (by omega)
  obtain ⟨U, hU, e⟩ := ck_curry hs hf (d+k+2)
  have c : ContDiffAt ℝ k U p := hU.lower le_top
  refine ((hT.comp contDiff_snd).contDiffAt.clm_apply (c.comp (p, x)
    contDiff_fst.contDiffAt)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually e] with z hz
  exact (val _ hz).symm

variable [Axes P ι]

lemma pds_hExt (hs : HGeom s L)
    (hf : ∀ y ∈ closure s, CAt ⊤ (Function.uncurry f) (p, y))
    (w : List ι) (x : X d) :
    pds w (fun q => hExt s L (f q) x) p =
      hExt s L (fun y => pds w (fun q => f q y) p) x := /-impl-/ by
  obtain ⟨T, _, val⟩ := ext_eval (E := E) hs (n := d+2) (k := 0) (by omega)
  obtain ⟨U, hU, e⟩ := ck_curry hs hf (d+2)
  have eq : (fun q => T x (U q)) =ᶠ[𝓝 p] fun q => hExt s L (f q) x :=
    e.mono fun _ h => val x h
  rw [← pds_congr w eq, pds_clm _ _ (hU.lower le_top)]
  exact val _ fun y hy =>
    (pds_clm (CKSpace.eval [] y) w (hU.lower le_top)).symm.trans
      (pds_congr w (e.mono fun _ h => h hy))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
