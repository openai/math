module

public import OAI.NumberTheory.Langlands.Arch.Subrep.ArchIndAPI
import OAI.NumberTheory.Langlands.Arch.Subrep.Matrix
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Lower bound for radial coefficients
-/

noncomputable section

/-!
## Eventual generation by lower roots

Filter a seed by word length. Unitary-direction generators are absorbed
by compact stability. Then successively eliminate diagonal generators using
the filtered polynomial relations.
-/

namespace OAI.NumberTheory.Langlands.Arch.Subrep

open scoped InnerProductSpace
open Matrix

variable {K : Type} [RCLike K] [LocalFld K] [IsArch K] {n : ℕ}
  (π : HilbRep (MGL n K))

variable {π}

namespace Fil

variable (F : Fil π) (s : Finset (Fin n))

def Generates : Prop :=
  ∃ N : ℕ, ∀ m ≥ N, ∀ U : Submodule ℂ π.Smooth, F.w m ≤ U →
    rootPart π (F.w m) ≤ U →
    (∀ i ∈ s, ∀ v ∈ F.w m, D π (H i) v ∈ U) →
    F.w (m+1) ≤ U

lemma remove (ha : Algebraic π) (i : Fin n) (hg : F.Generates (insert i s)) :
    F.Generates s := by
  obtain ⟨N,hN⟩ := hg
  have aux (m : ℕ) (hm : N ≤ m) (l : List ℂ) (U : Submodule ℂ π.Smooth)
      (hu : F.w (m+l.length) ≤ U) (hr : rootPart π (F.w (m+l.length)) ≤ U)
      (hs : ∀ j ∈ s, ∀ v ∈ F.w (m+l.length), D π (H j) v ∈ U)
      (hp : ∀ v ∈ F.w (m+1), poly π i l v ∈ U) :
      F.w (m+l.length+1) ≤ U := by
    induction l generalizing U with
    | nil => exact fun _ hv ↦ hp _ hv
    | cons z l ih =>
      simp only [List.length_cons, ← add_assoc] at hu hr hs ⊢
      refine hN _ (by omega) U hu hr fun j hj ↦ ?_
      rcases Finset.mem_insert.mp hj with hj|hj
      · subst j
        let V := U.comap (poly π i [z])
        have hv : F.w (m+l.length+1) ≤ V := by
          refine ih V ?_ ?_ ?_ hp
          · exact fun v hv ↦ U.sub_mem (hu (F.step _ (H i) v hv))
              (U.smul_mem z (hu (F.mono (Nat.le_succ _) hv)))
          · exact fun v hv ↦ U.sub_mem (hr (F.root_H _ i hv))
              (U.smul_mem z (hr (rootPart_mono (F.mono (Nat.le_succ _)) hv)))
          · intro j hj v hv
            change D π (H i) (D π (H j) v) - z • D π (H j) v ∈ U
            rw [D_comm π (H_comm i j)]
            exact U.sub_mem (hs j hj _ (F.step _ _ v hv))
              (U.smul_mem z (hu (F.step _ _ v hv)))
        intro v h
        rw [← sub_add_cancel (D π (H i) v) (z • v)]
        exact U.add_mem (hv h) (U.smul_mem _ (hu h))
      · exact hs _ hj
  obtain ⟨l, -, hl⟩ := ha i
  refine ⟨N+l.length, fun k hk ↦ ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show l.length ≤ k by omega)
  intro U hu hr hs
  refine aux m (by omega) l U hu hr hs (fun v hv ↦ hr ?_)
  convert! hl F (m+1) v hv using 3
  omega

lemma remove_all (ha : Algebraic π) (hg : F.Generates s) : F.Generates ∅ := by
  induction s using Finset.induction with
  | empty => exact hg
  | insert i s _ ih => exact ih (F.remove s ha i hg)

end Fil

variable (W : Submodule ℂ π.Smooth)

def more : Submodule ℂ π.Smooth :=
  W ⊔ ⨆ X, W.map (D π X).toLinearMap

lemma more_le (U : Submodule ℂ π.Smooth) (h : W ≤ U)
    (hs : ∀ X, ∀ v ∈ W, D π X v ∈ U) : more W ≤ U := by
  refine sup_le h (iSup_le fun X ↦ ?_)
  rintro _ ⟨v,hv,rfl⟩
  exact hs X v hv

lemma le_more : W ≤ more W := le_sup_left

lemma mem_more (X) (v) (hv : v ∈ W) : D π X v ∈ more W :=
  Submodule.mem_sup_right (Submodule.mem_iSup_of_mem X ⟨v,hv,rfl⟩)

lemma fg_more (h : W.FG) : (more W).FG := by
  let b := Module.finBasis ℝ (Mat n K)
  let U := W ⊔ ⨆ i, W.map (D π (b i)).toLinearMap
  have hu : U.FG := h.sup (Submodule.fg_iSup _ fun _ ↦ h.map _)
  refine hu.of_le (more_le W U le_sup_left (fun X v hv ↦ ?_))
  rw [← b.sum_repr X, map_sum, _root_.sum_apply]
  refine U.sum_mem (fun i _ ↦ ?_)
  rw [map_smul, _root_.smul_apply]
  exact U.smul_of_tower_mem _
    (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i ⟨v,hv,rfl⟩))

lemma stable_more (hs : Stable π W) : Stable π (more W) := by
  intro k hk
  suffices more W ≤ (more W).comap (π.sρ k).toLinearMap from fun v hv ↦ this hv
  refine more_le _ _ (fun _ hv ↦ le_more W (hs k hk _ hv)) (fun X v hv ↦ ?_)
  change π.sρ k (D π X v) ∈ more W
  rw [sρ_D]
  exact mem_more _ _ _ (hs k hk v hv)

def words : ℕ → Submodule ℂ π.Smooth
  | 0 => W
  | m+1 => more (words m)

def wordFil : Fil π where
  w := words W
  mono := monotone_nat_of_le_succ fun _ ↦ le_more _
  step _ := mem_more _

lemma fg_words (hw : W.FG) (m) : (words W m).FG := by
  induction m with
  | zero => exact hw
  | succ _ ih => exact fg_more _ ih

lemma stable_words (hs : Stable π W) (m) : Stable π (words W m) := by
  induction m with
  | zero => exact hs
  | succ _ ih => exact stable_more _ ih

lemma generates_all (hw : W.FG) (hs : Stable π W) : (wordFil W).Generates Finset.univ := by
  refine ⟨0, fun m _ U hu hr hh ↦ more_le _ _ hu (fun X v hv ↦ ?_)⟩
  let T : Mat n K →ₗ[ℝ] π.Smooth :=
    { toFun := fun Y ↦ D π Y v
      map_add' := by simp
      map_smul' := by simp }
  exact iwasawa ((U.restrictScalars ℝ).comap T)
    (fun i ↦ hh i (Finset.mem_univ _) v hv)
    (fun _ _ h x ↦ hr (root_mem h x hv))
    (fun _ h ↦ hu (D_skew (fg_words W hw m) (stable_words W hs m) h hv)) X

public theorem tail (ha : Algebraic π) (hseed : Seed π) : Tail π := by
  obtain ⟨W, hw, hne, hs⟩ := hseed
  let F := wordFil W
  obtain ⟨m, hm⟩ := F.remove_all _ ha (generates_all W hw hs)
  refine ⟨F.w m, fg_words W hw m, ?_, stable_words W hs m, fun v hv ↦ ?_⟩
  · exact ne_bot_of_le_ne_bot hne (F.mono m.zero_le)
  · exact hm m le_rfl _ le_sup_left le_sup_right (by simp) (F.step m h v hv)

end OAI.NumberTheory.Langlands.Arch.Subrep

/-!
## Non-flatness

A finite family of radial matrix coefficients f is chosen using `Tail`.
Integration by parts using compact directions bounds the radial derivative
by C‖f‖ away from zero. Non-flatness follows by Grönwall.
-/

namespace OAI.NumberTheory.Langlands.Arch.Subrep

open scoped InnerProductSpace
open Matrix Filter Topology Asymptotics

variable {K : Type} [RCLike K] [LocalFld K] [IsArch K] {n : ℕ}
  (π : HilbRep (MGL n K))

lemma vanishes {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f f' : ℝ → E) (hd : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ s : ℝ, 0 < s → f' =O[𝓟 (Set.Ici s)] f)
    (hr : ∀ b, f =O[atTop] fun t ↦ Real.exp (b*t)) : f 0 = 0 := by
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := (hd 0).continuousAt.continuousWithinAt
  refine tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin]
  intro s hs
  obtain ⟨B,hB⟩ := (hb s hs).bound
  have hBd := eventually_principal.mp hB
  obtain ⟨C,hC⟩ := (hr (-B-1)).bound
  have ht : Tendsto (fun t ↦ C * Real.exp (B * -s) * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (C * Real.exp (B * -s))
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop s, hC] with t hst hCt
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hCt
  have hd' (x) : HasDerivAt (fun x ↦ f (-x)) (-f' (-x)) x := by
    simpa using! (hd (-x)).scomp x (hasDerivAt_id' x).neg
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (K := B) (ε := 0) (a := -t) (b := -s)
    (fun x _ ↦ (hd' x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd' x).hasDerivWithinAt) (δ := C * Real.exp ((-B-1)*t)) (by simpa using hCt)

    (fun x hx ↦ by
      rw [norm_neg, add_zero]
      exact hBd _ (show s ≤ -x from le_neg.mpr hx.2.le))
    (-s) ⟨neg_le_neg hst, le_rfl⟩
  rw [neg_neg, gronwallBound_ε0] at h
  refine h.trans_eq ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  ring_nf

lemma absorb {A A' B B' : ℂ} {q q' r : ℝ}
    (hq : 0 ≤ q) (hq' : 0 ≤ q') (hinv : q'*q = 1) (hqr : q ≤ r) (hr : r < 1)
    (h : A = -q*B) (h' : A' = -q'*B') :
    ‖A‖ * (1-r) ≤ ‖A-A'‖ + ‖B-B'‖ := by
  have ha : ‖A‖ = q * ‖B‖ := by simp [h, abs_of_nonneg hq]
  have hb : ‖B'‖ = q * ‖A'‖ := by
    rw [h', norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hq',
      ← mul_assoc, mul_comm q q', hinv, one_mul]
  have hu : ‖A'‖ ≤ ‖A‖ + ‖A-A'‖ := by
    simpa [norm_sub_rev, add_comm] using norm_add_le A (A'-A)
  have hv : ‖B‖ ≤ ‖B-B'‖ + ‖B'‖ := by simpa using norm_add_le (B-B') B'
  have hu' : ‖B'‖ ≤ r*‖A‖ + ‖A-A'‖ := by
    rw [hb]
    apply (mul_le_mul_of_nonneg_left hu hq).trans
    rw [mul_add]
    exact add_le_add (by gcongr) (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
  have hv' : ‖A‖ ≤ ‖B‖ := ha.le.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
  linarith

variable {π} {E : Type} [SeminormedAddCommGroup E]

def ok (w : π.Smooth) (l : Filter ℝ) (f : ℝ → E) : Submodule ℂ π.Smooth where
  carrier := {v | (fun t ↦ c π w t v) =O[l] f}
  zero_mem' := by simp; exact isBigO_zero _ _
  add_mem' := by simp only [Set.mem_ofPred_eq, map_add]; exact fun hx hy ↦ hx.add hy
  smul_mem' := by
    simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul]
    exact fun z _ hv ↦ hv.const_mul_left z

lemma ok_more (hu : π.Unitary) {W : Submodule ℂ π.Smooth} (hw : W.FG)
    (hs : Stable π W) {e : ℝ} (he : 0 < e) (f : ℝ → E)
    (hb : ∀ w ∈ W, W ≤ ok w (𝓟 (Set.Ici e)) f)
    (w) (h : w ∈ W) : W ⊔ rootPart π W ≤ ok w (𝓟 (Set.Ici e)) f := by
  refine sup_le (hb w h) (rootPart_le (fun i j hji x v hv ↦ ?_))
  let X := single i j x
  let Y := single j i (star x)
  have hk : (X-Y)ᴴ = -(X-Y) := by simp [X, Y, conjTranspose_single]
  have hA : (fun t ↦ c π w t (D π (X-Y) v)) =O[𝓟 (Set.Ici e)] f :=
    hb w h (D_skew hw hs hk hv)
  have hB : (fun t ↦ c π (D π (X-Y) w) t v) =O[𝓟 (Set.Ici e)] f :=
    hb _ (D_skew hw hs hk h) hv
  simp only [map_sub, _root_.sub_apply, c_sub] at hA hB
  obtain ⟨a,ha⟩ := hA.bound
  obtain ⟨b,hb⟩ := hB.bound
  let r := Real.exp (-e)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  change (fun t ↦ c π w t (D π X v)) =O[𝓟 (Set.Ici e)] f
  refine isBigO_iff.mpr ⟨(a+b)/(1-r), ?_⟩
  filter_upwards [ha,hb,mem_principal_self _] with t hat hbt het
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hr), add_mul]
  refine le_trans ?_ (add_le_add hat hbt)
  exact absorb (wave_pos _ _ _).le (wave_pos _ _ _).le (wave_swap i j t)
    ((wave_le hji (he.le.trans het)).trans (Real.exp_le_exp.mpr (neg_le_neg het))) hr
    (c_root hu w t i j x v) (c_root hu w t j i (star x) v)

def panel (s : Finset π.Smooth) (t : ℝ) : s × s → ℂ :=
  fun p ↦ c π p.1 t p.2

lemma panel_bound (s : Finset π.Smooth) (l : Filter ℝ)
    (w) (hw : w ∈ Submodule.span ℂ (s : Set π.Smooth)) :
    Submodule.span ℂ (s : Set π.Smooth) ≤ ok w l (panel s) := by
  refine Submodule.span_le.mpr (fun v hv ↦ ?_)
  change (fun t ↦ c π w t v) =O[l] panel s
  induction hw using Submodule.span_induction with
  | mem w hw => exact isBigO_pi.mp (isBigO_refl (panel s) l) (⟨w,hw⟩,⟨v,hv⟩)
  | zero =>
    simp [c_def]
    exact isBigO_zero _ _
  | add x y _ _ hx hy =>
    simpa only [c_def, map_add, inner_add_left] using hx.add hy
  | smul z x _ hx =>
    simpa only [c_def, map_smul, inner_smul_left] using hx.const_mul_left (starRingEnd ℂ z)

public theorem noFlat (hu : π.Unitary) (ht : Tail π) : NoFlat π := by
  intro hr
  obtain ⟨W, hw, hn, hs, hm⟩ := ht
  obtain ⟨s, he⟩ := hw
  have hi (x : s) : (x : π.Smooth) ∈ W := he ▸ Submodule.subset_span x.property
  let f' (t : ℝ) (p : s × s) := c π p.1 t (D π h p.2)
  have hz : panel s 0 = 0 := by
    refine vanishes (panel s) f' (fun t ↦ hasDerivAt_pi.mpr (fun p ↦ hasDeriv_c π p.1 p.2 t))
      ?_ (fun b ↦ isBigO_pi.mpr (fun p ↦ hr p.1 p.2 b))
    refine fun e he' ↦ isBigO_pi.mpr (fun p ↦ ?_)
    have hb := panel_bound s (𝓟 (Set.Ici e))
    rw [he] at hb
    exact ok_more hu ⟨s,he⟩ hs he' _ hb _ (hi p.1) (hm _ (hi p.2))
  apply hn
  rw [← he]
  refine le_antisymm (Submodule.span_le.mpr fun v hv ↦ ?_) bot_le
  have hzv := congrFun hz (⟨v,hv⟩,⟨v,hv⟩)
  change c π v 0 v = 0 at hzv
  rw [c_def, a_zero, map_one, one_apply_eq_self] at hzv
  exact HilbRep.Smooth.ext (inner_self_eq_zero.mp hzv)

end OAI.NumberTheory.Langlands.Arch.Subrep
