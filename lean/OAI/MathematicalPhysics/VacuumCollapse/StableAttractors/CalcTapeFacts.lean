module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHTape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher

/-!
# Taylor tapes

Convenience API for finite and homogeneous tapes, principal part chain rule,
and Taylor polynomials.

* `CAt.tape`, `CAt.htape_joint`, etc. for smoothness.
* `pds_lower_comp` writes a high derivative of `φ ∘ f` as
  `Dφ(f) applied to same-order derivative of f` plus function of lower tape,
  smooth if φ smooth. `pds_comp_sub` for differences with lower tapes equal.
  `tape_comp` for the whole tape of composition; `htape_pre` for affine precomposition.
* `HTape.htape_eval`, `Tape.tape_eval`: realize symmetric coefficients by their
  Taylor polynomial at 0. For general Axes domain use `Tape.evalAt` (around
  arbitrary point), `Tape.tape_evalAt`.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology

variable {ι κ E F G : Type} {m n : ℕ} {k l : ℕ∞}

/-! ## Extracting tapes -/

section calculus

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E → F} {x : E}

@[simp] theorem value_tape : (tape n f x).value = f x := rfl

@[simp] theorem part_tape (h : m ≤ n) : (tape n f x).part h = htape m f x := rfl

@[simp] theorem trunc_tape (h : m ≤ n) : (tape n f x).trunc h = tape m f x := rfl

theorem tape_symm (hf : CAt n f x) : (tape n f x).Symm :=
  fun _ _ h => pds_perm h (hf.lower (Nat.cast_le.mpr (TapeIdx.property _)))

theorem htape_symm (hf : CAt n f x) : (htape n f x).Symm :=
  fun _ _ h => pds_perm h (List.length_ofFn ▸ hf)

theorem tape_congr (h : f =ᶠ[𝓝 x] g) : tape n f x = tape n g x :=
  funext fun _ => pds_congr _ h

theorem htape_congr (h : f =ᶠ[𝓝 x] g) : htape n f x = htape n g x :=
  funext fun _ => pds_congr _ h

theorem tape_eq_iff {y : E} :
    tape n f x = tape n g y ↔ ∀ w : List ι, w.length ≤ n → pds w f x = pds w g y :=
  ⟨fun h w hw => congrFun h ⟨w, hw⟩, fun h => funext fun _ => h _ (TapeIdx.property _)⟩

theorem htape_eq_iff {y : E} :
    htape n f x = htape n g y ↔ ∀ w : List ι, w.length = n → pds w f x = pds w g y := by
  refine ⟨?_, fun h => funext fun _ => h _ List.length_ofFn⟩
  rintro h w rfl
  have := congrFun h w.get
  rwa [htape, htape, List.ofFn_get] at this

theorem tape_add (hf : CAt n f x) (hg : CAt n g x) :
    tape n (fun y => f y + g y) x = tape n f x + tape n g x := by
  refine funext fun w => ?_
  have hw := Nat.cast_le (α := ℕ∞) |>.mpr w.property
  exact pds_add _ (hf.lower hw) (hg.lower hw)

theorem htape_add (hf : CAt n f x) (hg : CAt n g x) :
    htape n (fun y => f y + g y) x = htape n f x + htape n g x :=
  congrArg (fun t => Tape.part t le_rfl) (tape_add hf hg)

theorem tape_sub (hf : CAt n f x) (hg : CAt n g x) :
    tape n (fun y => f y - g y) x = tape n f x - tape n g x := by
  refine funext fun w => ?_
  have hw := Nat.cast_le (α := ℕ∞) |>.mpr w.property
  exact pds_sub _ (hf.lower hw) (hg.lower hw)

theorem htape_sub (hf : CAt n f x) (hg : CAt n g x) :
    htape n (fun y => f y - g y) x = htape n f x - htape n g x :=
  congrArg (fun t => Tape.part t le_rfl) (tape_sub hf hg)

theorem tape_zero : tape n (fun _ => (0 : F)) x = 0 :=
  funext fun _ => pds_zero _

theorem htape_zero : htape n (fun _ => (0 : F)) x = 0 :=
  funext fun _ => pds_zero _

theorem tape_clm (A : F →L[ℝ] G) (hf : CAt n f x) :
    tape n (fun y => A (f y)) x = fun w => A (tape n f x w) :=
  funext fun _ => pds_clm A _ (hf.lower (Nat.cast_le.mpr (TapeIdx.property _)))

theorem htape_clm (A : F →L[ℝ] G) (hf : CAt n f x) :
    htape n (fun y => A (f y)) x = fun a => A (htape n f x a) :=
  funext fun _ => pds_clm A _ (List.length_ofFn ▸ hf)

@[simp] theorem htape_zero_apply (a : Fin 0 → ι) : htape 0 f x a = f x := rfl

theorem htape_const (c : F) (hn : n ≠ 0) : htape n (fun _ => c) x = 0 :=
  funext fun _ => pds_const_of_ne_nil _ (by simpa [List.ofFn_eq_nil_iff] using hn) _

theorem slice_tape (hf : CAt (↑(n+1)) f x) (i : ι) :
    (tape (n+1) f x).slice i = tape n (pd i f) x := by
  funext w
  change pds (i :: w.val) f x = _
  rw [pds_perm (List.perm_append_singleton _ _).symm, pds_append]
  · rfl
  · exact hf.lower (Nat.cast_le.mpr (Nat.succ_le_succ w.property))

theorem slice_htape (hf : CAt (↑(n+1)) f x) (i : ι) :
    (htape (n+1) f x).slice i = htape n (pd i f) x := by
  funext a
  rw [HTape.slice, htape, List.ofFn_cons]
  exact congrFun (slice_tape hf i) ⟨_, List.length_ofFn.le⟩

variable [Fintype ι]

theorem CAt.tape (hf : CAt k f x) (n : ℕ) (hk : l + n ≤ k) :
    CAt l (tape n f) x :=
  CAt.pi_iff.mpr fun w => hf.pds _ ((add_le_add le_rfl (Nat.cast_le.mpr w.property)).trans hk)

theorem CAt.htape (hf : CAt k f x) (n : ℕ) (hk : l + n ≤ k) :
    CAt l (htape n f) x :=
  CAt.pi_iff.mpr fun _ => hf.pds _ (List.length_ofFn ▸ hk)

theorem pd_tape (hf : CAt (↑(n+1)) f x) (i : ι) :
    pd i (tape n f) x = (tape (n+1) f x).slice i :=
  funext fun w => (pd_apply i (hf.tape n (l := 1) (by simp [add_comm])).diff1 w).symm

variable {h : G → E → F} {p : G}

omit [Fintype ι] in
/-- Joint regularity of a partial in the second variable. -/
theorem CAt.pds_joint (hh : CAt k (Function.uncurry h) (p, x))
    (w : List ι) (hk : l + w.length ≤ k) :
    CAt l (fun z : G × E => StableAttractors.pds w (h z.1) z.2) (p, x) := by
  induction w generalizing l with
  | nil => exact hh.lower (by simpa using hk)
  | cons i w ih =>
    have ih' := ih (l := l+1) (by
      rwa [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ 1, ← add_assoc] at hk)
    let H (z : G × E) (y : E) := StableAttractors.pds w (h z.1) y
    have hH : CAt (l+1) (Function.uncurry H) ((p, x), x) :=
      ih'.comp ((p, x), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact (hH.fderiv (g := Prod.snd) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

theorem CAt.tape_joint (hh : CAt k (Function.uncurry h) (p, x))
    (n : ℕ) (hk : l + n ≤ k) :
    CAt l (fun z : G × E => StableAttractors.tape n (h z.1) z.2) (p, x) :=
  CAt.pi_iff.mpr fun w =>
    hh.pds_joint _ ((add_le_add le_rfl (Nat.cast_le.mpr w.property)).trans hk)

theorem CAt.htape_joint (hh : CAt k (Function.uncurry h) (p, x))
    (n : ℕ) (hk : l + n ≤ k) :
    CAt l (fun z : G × E => StableAttractors.htape n (h z.1) z.2) (p, x) :=
  CAt.pi_iff.mpr fun _ => hh.pds_joint _ (List.length_ofFn ▸ hk)

end calculus

/-! ## Postcomposition

Recursive chain rule: for a nonempty word `w`, split
`∂_w (φ ∘ f) = Dφ(f) ∂_w f + lower`. On differentiating once more,
only differentiating the `∂_w f` stays in the principal part.
The two other terms (from `Dφ(f)` and `lower`) use only the tape
of `f` through order `w.length` (`pd_tape`).
-/

section Post

variable [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Tape

theorem cAt_apply (w : TapeIdx ι n) (t : Tape ι F n) :
    CAt k (fun s => s w) t :=
  (CAt.pi_iff (f := id)).mp contDiffAt_id w

theorem cAt_value (t : Tape ι F n) : CAt k value t := cAt_apply _ _

theorem cAt_slice (t : Tape ι F (n+1)) (i : ι) :
    CAt k (fun s => slice s i) t :=
  CAt.pi_iff.mpr fun _ => cAt_apply _ _

theorem cAt_trunc (t : Tape ι F n) (h : m ≤ n) :
    CAt k (fun s => trunc s h) t :=
  CAt.pi_iff.mpr fun _ => cAt_apply _ _

theorem cAt_part (t : Tape ι F n) (h : m ≤ n) :
    CAt k (fun s => part s h) t :=
  CAt.pi_iff.mpr fun _ => cAt_apply _ _

/-- Lower terms in chain rule. -/
def lowerComp (φ : F → G) :
    {n : ℕ} → (w : List ι) → w.length = n+1 → Tape ι F n → G
  | 0, _, _ => fun _ => 0
  | n+1, i :: w, hw => fun t =>
    let e := Nat.succ.inj hw
    fderiv ℝ (fderiv ℝ φ) t.value (t.slice i).value (t ⟨w, e.le⟩) +
      fderiv ℝ (lowerComp φ w e) (t.trunc (Nat.le_succ n)) (t.slice i)

variable {φ : F → G}

theorem cAt_lowerComp (w : List ι) (hw : w.length = n+1) {t : Tape ι F n}
    (hφ : CAt (l + ↑(n+1)) φ t.value) : CAt l (lowerComp φ w hw) t := by
  induction n generalizing l w with
  | zero =>
    unfold lowerComp
    exact contDiffAt_const
  | succ n ih =>
    cases w with
    | nil => simp at hw
    | cons i w =>
      have ih' := ih (l := l + 1) w (Nat.succ.inj hw) (t := t.trunc (Nat.le_succ n))
        (by rwa [add_assoc, add_comm 1, ← Nat.cast_succ])
      have hφ' := hφ.fderiv_c (l := l + 1) (by
        rw [add_assoc]
        exact add_le_add le_rfl (by exact_mod_cast Nat.add_le_add_right (Nat.zero_le n) 2))
      rw [lowerComp]
      exact ((((hφ'.fderiv_c le_rfl).chain (cAt_value _)).clm_apply
        (cAt_apply _ _)).clm_apply (cAt_apply _ _)).add
        (((ih'.fderiv_c le_rfl).chain (cAt_trunc _ _)).clm_apply (cAt_slice _ _))

/-- Tape of postcomposition. -/
def post (φ : F → G) (t : Tape ι F n) : Tape ι G n
  | ⟨[], _⟩ => φ t.value
  | ⟨i :: w, h⟩ => fderiv ℝ φ t.value (t ⟨i :: w, h⟩) +
      lowerComp φ (i :: w) rfl (t.trunc ((Nat.le_succ _).trans h))

theorem cAt_post {t : Tape ι F n} (hφ : CAt (l + n) φ t.value) :
    CAt l (post φ) t := by
  apply CAt.pi_iff.mpr
  rintro ⟨_ | ⟨i, w⟩, hw⟩
  · exact (hφ.lower le_self_add).chain (cAt_value _)
  · change w.length + 1 ≤ n at hw
    have hs := (Nat.le_succ _).trans hw
    have h := cAt_lowerComp (φ := φ) (l := l) (i :: w) rfl (t := t.trunc hs)
      (hφ.lower (add_le_add le_rfl (Nat.cast_le.mpr hw)))
    have hd := hφ.fderiv_c (l := l) (add_le_add le_rfl (by
      exact_mod_cast (Nat.succ_pos _).trans_le hw))
    exact ((hd.chain (cAt_value _)).clm_apply (cAt_apply _ _)).add
      (h.chain (cAt_trunc _ _))

end Tape

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {f : E → F} {x : E} {φ : F → G}

/-- Splitting off the principal part. -/
theorem pds_lower_comp (w : List ι) (hw : w.length = n+1)
    (hφ : CAt (↑(n+1)) φ (f x)) (hf : CAt (↑(n+1)) f x) :
    pds w (fun y => φ (f y)) x =
      fderiv ℝ φ (f x) (pds w f x) + Tape.lowerComp φ w hw (tape n f x) := by
  induction n generalizing x w with
  | zero =>
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hw
    rw [Tape.lowerComp, add_zero]
    exact pd_chain i hφ.diff1 hf.diff1
  | succ n ih =>
    cases w with
    | nil => simp at hw
    | cons i w =>
      have ew : w.length = n+1 := Nat.succ.inj hw
      have hle := Nat.cast_le (α := ℕ∞) |>.mpr (Nat.le_succ (n+1))
      -- Differentiate the identity (available on a neighborhood).
      have dD := (hφ.fderiv_c (l := 1) (by exact_mod_cast Nat.succ_le_succ (Nat.succ_pos _))).diff1
      have df := hf.diff (by exact_mod_cast Nat.succ_pos _)
      have dw := (hf.pds (l := 1) w (by rw [ew, add_comm, Nat.cast_succ (n+1)])).diff1
      have dt := ((hf.lower hle).tape (l := 1) n (by simp [add_comm])).diff1
      have dL := (Tape.cAt_lowerComp (φ := φ) (l := 1) w ew (t := tape n f x)
        (by rw [add_comm, ← Nat.cast_succ]; exact hφ)).diff1
      have he : pds w (fun y => φ (f y)) =ᶠ[𝓝 x] fun y =>
          fderiv ℝ φ (f y) (pds w f y) + Tape.lowerComp φ w ew (tape n f y) := by
        filter_upwards [hf.ev_nat, hf.continuousAt.eventually hφ.ev_nat] with y hy hy'
        exact ih w ew (hy'.lower hle) (hy.lower hle)
      have hA : DifferentiableAt ℝ (fun y => fderiv ℝ φ (f y)) x := dD.comp x df
      have hB : DifferentiableAt ℝ (fun y => Tape.lowerComp φ w ew (tape n f y)) x :=
        dL.comp x dt
      rw [Tape.lowerComp, pds_cons, pd_congr i he, pd_add i (hA.clm_apply dw) hB,
          pd_eval i hA dw, pd_chain i dL dt, pd_chain i dD df,
          pd_tape (hf.lower hle), add_assoc]
      exact add_left_comm _ _ _

theorem tape_comp (hφ : CAt n φ (f x)) (hf : CAt n f x) :
    tape n (fun y => φ (f y)) x = Tape.post φ (tape n f x) := by
  funext w
  rcases w with ⟨_ | ⟨i, w⟩, hw⟩
  · rfl
  · exact pds_lower_comp _ rfl (hφ.lower (Nat.cast_le.mpr hw)) (hf.lower (Nat.cast_le.mpr hw))

theorem pds_comp_sub (w : List ι) (hw : w.length = n+1)
    {g : E → F} {y : E}
    (hφ : CAt (↑(n+1)) φ (f x)) (hf : CAt (↑(n+1)) f x) (hg : CAt (↑(n+1)) g y)
    (he : tape n f x = tape n g y) :
    pds w (fun z => φ (f z)) x - pds w (fun z => φ (g z)) y =
      fderiv ℝ φ (f x) (pds w f x - pds w g y) := by
  have h₀ : f x = g y := congrArg Tape.value he
  rw [pds_lower_comp w hw hφ hf, pds_lower_comp w hw (h₀ ▸ hφ) hg, he, h₀, map_sub,
    add_sub_add_right_eq_sub]

end Post

/-! ## Realization

To evaluate a symmetric tape at `x`, evaluate each homogeneous piece
there (`HTape.eval`) and sum (`Tape.eval`). Differentiating a piece just
slices the coefficient tensor (`HTape.pd_eval`). We read that tensor
back as a derivative, lower derivatives vanish at the origin, and higher
derivatives vanish everywhere, hence `Tape.tape_eval`.

Along the way we give facts on pure tensors and the precomposition action.
-/

namespace Tape

theorem ext_part {s t : Tape ι F n} (h : ∀ m (h : m ≤ n), s.part h = t.part h) : s = t := by
  funext w
  have h' := congrFun (h _ w.property) w.val.get
  simpa only [part, List.ofFn_get] using h'

theorem Symm.part {t : Tape ι F n} (h : t.Symm) (hm : m ≤ n) : (t.part hm).Symm :=
  fun _ _ e => h e

end Tape

namespace HTape

theorem ext_slice {s t : HTape ι F (n+1)} (h : ∀ i, s.slice i = t.slice i) : s = t := by
  funext a
  rw [← Fin.cons_self_tail a]
  exact congrFun (h _) _

theorem Symm.slice {t : HTape ι F (n+1)} (h : t.Symm) (i : ι) : (t.slice i).Symm := by
  intro a b e
  apply h
  rw [List.ofFn_cons, List.ofFn_cons]
  exact e.cons i

theorem slice_comm {t : HTape ι F (n+2)} (h : t.Symm) (i j : ι) :
    (t.slice i).slice j = (t.slice j).slice i := by
  funext a
  apply h
  simp only [List.ofFn_cons]
  exact List.Perm.swap _ _ _

theorem sum_word_succ [Fintype ι] [AddCommMonoid F] (f : (Fin (n+1) → ι) → F) :
    ∑ a, f a = ∑ i, ∑ a, f (Fin.cons i a) := by
  rw [←(Fin.consEquiv (n := n) (fun _ => ι)).sum_comp f, Fintype.sum_prod_type]
  rfl

section algebra

variable [AddCommGroup F] [Module ℝ F]

theorem pure_symm (n : ℕ) (ξ : ι → ℝ) (v : F) : (pure n ξ v).Symm := by
  intro a b h
  have e := (h.map ξ).prod_eq
  simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply] at e
  rw [pure, pure, e]

variable [Fintype ι]

theorem pre_pure (n : ℕ) (ξ : ι → ℝ) (v : F) (A : ι → κ → ℝ) :
    (pure n ξ v).pre A = pure n (fun j => ∑ i, A i j * ξ i) v := by
  funext b
  simp only [pre, pure, smul_smul, ← Finset.prod_mul_distrib, ← Finset.sum_smul]
  rw [Fintype.prod_sum]

theorem eval_pure (n : ℕ) (ξ : ι → ℝ) (v : F) (x : ι → ℝ) :
    (pure n ξ v).eval x =
      (n.factorial : ℝ)⁻¹ • (∑ i, x i * ξ i)^n • v := by
  have h := Fintype.prod_sum (fun _ : Fin n => fun i => x i * ξ i)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  simp only [eval, pure, smul_smul, ← Finset.prod_mul_distrib, ← Finset.sum_smul, ← h]

theorem eval_zero_degree (t : HTape ι F 0) (x : ι → ℝ) (a : Fin 0 → ι) :
    t.eval x = t a := by
  rw [eval, Fintype.sum_unique, Subsingleton.elim default a]
  simp

theorem eval_scale (t : HTape ι F n) (r : ℝ) (x : ι → ℝ) :
    t.eval (r • x) = r^n • t.eval x := by
  rw [eval, eval, smul_comm (r^n), Finset.smul_sum (r := r^n)]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, smul_smul]

theorem eval_at_zero (t : HTape ι F n) (hn : n ≠ 0) : t.eval 0 = 0 := by
  simpa [hn] using t.eval_scale 0 0

theorem eval_succ (t : HTape ι F (n+1)) (x : ι → ℝ) :
    t.eval x = ((n : ℝ) + 1)⁻¹ • ∑ i, x i • (t.slice i).eval x := by
  rw [eval, sum_word_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_smul, Nat.cast_succ,
    Finset.smul_sum (r := (n.factorial : ℝ)⁻¹)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval, smul_comm (x i), Finset.smul_sum (r := x i)]
  simp only [slice, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_smul]

theorem slice_pre (t : HTape ι F (n+1)) (A : ι → κ → ℝ) (j : κ) :
    (t.pre A).slice j = ∑ i, A i j • (t.slice i).pre A := by
  funext a
  rw [slice, pre, sum_word_succ, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, pre, Finset.smul_sum]
  simp only [slice, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_smul]

end algebra

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

theorem cAt_eval_joint (z : HTape ι F n × (ι → ℝ)) :
    CAt k (Function.uncurry eval) z := by
  unfold CAt Function.uncurry eval
  fun_prop

theorem cAt_eval (t : HTape ι F n) (x : ι → ℝ) : CAt k t.eval x :=
  (cAt_eval_joint (t, x)).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem cAt_pre_joint [Fintype κ] (z : HTape ι F n × (ι → κ → ℝ)) :
    CAt k (Function.uncurry pre) z := by
  refine CAt.pi_iff.mpr fun _ => ?_
  unfold CAt Function.uncurry pre
  fun_prop

variable [DecidableEq ι]

private theorem pd_eval_step (t : HTape ι F (n+1)) (x : ι → ℝ) (j : ι) :
    pd j t.eval x =
    ((n : ℝ) + 1)⁻¹ • ((t.slice j).eval x + ∑ i, x i • pd j (t.slice i).eval x) := by
  have hd (i : ι) : DifferentiableAt ℝ (fun x => x i) x :=
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).differentiableAt
  have hd' (i : ι) := ((t.slice i).cAt_eval x).diff1
  rw [funext (eval_succ t), pd_smul j (differentiableAt_const _)
    (DifferentiableAt.fun_sum (fun i _ => (hd i).fun_smul (hd' i))), pd_const, zero_smul, zero_add,
    pd_sum j (fun i _ => (hd i).fun_smul (hd' i))]
  simp_rw [pd_smul j (hd _) (hd' _), Finset.sum_add_distrib]
  have h (i : ι) : pd j (fun x => x i) x = if i = j then 1 else 0 :=
    (pd_apply j (show DifferentiableAt ℝ (fun x => x) x from differentiableAt_id) i).trans
      (by rw [pd_id, axis_apply])
  simp [h]

theorem pd_eval {t : HTape ι F (n+1)} (ht : t.Symm) (x : ι → ℝ) (i : ι) :
    pd i t.eval x = (t.slice i).eval x := by
  induction n with
  | zero =>
    have h (j : ι) : pd i (t.slice j).eval x = 0 := by
      rw [show (t.slice j).eval = _ from funext fun _ => eval_zero_degree _ _ Fin.elim0,
          pd_const]
    simp [pd_eval_step, h]
  | succ n ih =>
    have h (j : ι) : pd i (t.slice j).eval x = ((t.slice i).slice j).eval x := by
      rw [ih (ht.slice j), slice_comm ht j i]
    have e : (n.succ : ℝ) • (t.slice i).eval x =
        ∑ j, x j • ((t.slice i).slice j).eval x := by
      rw [Nat.cast_succ, eval_succ, smul_inv_smul₀ (by positivity)]
    rw [pd_eval_step]
    simp_rw [h]
    have hne : (n.succ : ℝ) + 1 ≠ 0 := by positivity
    rw [← e, inv_smul_eq_iff₀ hne, add_smul, one_smul, add_comm]

/-- Recovery of a homogeneous coefficient, even away from the origin. -/
theorem htape_eval {t : HTape ι F n} (ht : t.Symm) (x : ι → ℝ) :
    htape n t.eval x = t := by
  induction n with
  | zero => exact funext fun _ => eval_zero_degree _ _ _
  | succ n ih =>
    refine ext_slice fun i => ?_
    rw [slice_htape (t.cAt_eval _), funext (fun x => pd_eval ht x i)]
    exact ih (ht.slice i)

omit [DecidableEq ι] in
theorem eval_injective {s t : HTape ι F n} (hs : s.Symm) (ht : t.Symm)
    (h : ∀ x, s.eval x = t.eval x) : s = t := by
  classical
  exact (htape_eval hs 0).symm.trans ((funext h) ▸ htape_eval ht 0)

theorem htape_eval_lower {t : HTape ι F n} (ht : t.Symm) (h : m < n) :
    htape m t.eval 0 = 0 := by
  induction m generalizing n with
  | zero => exact funext fun _ => eval_at_zero t h.ne'
  | succ m ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ n =>
      refine ext_slice fun i => ?_
      rw [slice_htape (t.cAt_eval _), funext (fun x => pd_eval ht x i)]
      exact ih (ht.slice i) (Nat.lt_of_succ_lt_succ h)

theorem htape_eval_higher {t : HTape ι F n} (ht : t.Symm) (h : n < m) (x : ι → ℝ) :
    htape m t.eval x = 0 := by
  induction n generalizing m with
  | zero =>
    rw [show t.eval = _ from funext fun _ => eval_zero_degree _ _ Fin.elim0]
    exact htape_const _ h.ne'
  | succ n ih =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ m =>
      refine ext_slice fun i => ?_
      rw [slice_htape (t.cAt_eval _), funext (fun x => pd_eval ht x i)]
      exact ih (ht.slice i) (Nat.lt_of_succ_lt_succ h)

theorem pds_eval_higher {t : HTape ι F n} (ht : t.Symm) {w : List ι} (h : n < w.length) (x : ι → ℝ) :
    pds w t.eval x = 0 := by
  have := congrFun (htape_eval_higher ht h x) w.get
  rwa [htape, List.ofFn_get] at this

end HTape

theorem Tape.eval_zero [Fintype ι] [AddCommGroup F] [Module ℝ F]
    (t : Tape ι F n) : t.eval 0 = t.value := by
  unfold Tape.eval
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero
    (fun i _ => HTape.eval_at_zero _ (Nat.succ_ne_zero i.val)), add_zero]
  exact HTape.eval_zero_degree (t.part (Nat.zero_le _)) 0 Fin.elim0

section full

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem htape_sum {s : Finset κ} {f : κ → E → F} {x : E}
    (hf : ∀ j ∈ s, CAt n (f j) x) :
    htape n (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, htape n (f j) x := by
  funext a
  rw [htape, Finset.sum_apply]
  exact pds_sum _ (List.length_ofFn ▸ hf)

namespace Tape

variable [Fintype ι]

theorem cAt_eval_joint (z : Tape ι F n × (ι → ℝ)) :
    CAt k (Function.uncurry eval) z := by
  unfold Function.uncurry eval
  refine ContDiffAt.sum fun i _ => ?_
  let h := Nat.le_of_lt_succ i.isLt
  let p (z : Tape ι F n × (ι → ℝ)) : HTape ι F i.val × (ι → ℝ) := (z.1.part h, z.2)
  have hp : CAt k p z :=
    ((cAt_part z.1 h).comp z contDiffAt_fst).prodMk contDiffAt_snd
  exact (HTape.cAt_eval_joint (p z)).comp z hp

theorem cAt_eval (t : Tape ι F n) (x : ι → ℝ) : CAt k t.eval x :=
  (cAt_eval_joint (t, x)).comp x (contDiffAt_const.prodMk contDiffAt_id)

variable [DecidableEq ι]

theorem pds_eval_higher {t : Tape ι F n} (ht : t.Symm) {w : List ι} (h : n < w.length) (x : ι → ℝ) :
    pds w t.eval x = 0 := by
  unfold eval
  rw [pds_sum _ (fun _ _ => HTape.cAt_eval _ _)]
  exact Finset.sum_eq_zero fun i _ =>
    HTape.pds_eval_higher (ht.part _) (lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) h) _

/-- Every symmetric tape is realized by its Taylor polynomial. -/
theorem tape_eval {t : Tape ι F n} (ht : t.Symm) : tape n t.eval 0 = t := by
  refine ext_part fun m hm => ?_
  rw [part_tape]
  unfold eval
  rw [htape_sum (fun _ _ => HTape.cAt_eval _ _),
    Finset.sum_eq_single_of_mem (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (n+1)) (Finset.mem_univ _)]
  · exact HTape.htape_eval (ht.part _) _
  · intro i _ hi
    rcases lt_or_gt_of_ne (show i.val ≠ m from fun e => hi (Fin.ext e)) with h | h
    · exact HTape.htape_eval_higher (ht.part _) h _
    · exact HTape.htape_eval_lower (ht.part _) h

end Tape

/-! ## Affine precomposition; realization in other coordinates -/

theorem htape_const_smul (a : ℝ) {f : E → F} {x : E} (hf : CAt n f x) :
    htape n (fun y => a • f y) x = a • htape n f x :=
  htape_clm (a • ContinuousLinearMap.id ℝ F) hf

/-- Precomposition by an affine map acts degree-wise. -/
theorem htape_pre [Axes F κ] [Fintype κ]
    {p : E → F} {f : F → G} {x : E}
    (A : κ → ι → ℝ)
    (hA : ∀ᶠ z in 𝓝 x, ∀ i j, Axes.coord j (pd i p z) = A j i)
    (hp : CAt n p x) (hf : CAt n f (p x)) :
    htape n (fun z => f (p z)) x = (htape n f (p x)).pre A := by
  induction n generalizing f with
  | zero =>
    funext a
    simp [HTape.pre]
  | succ n ih =>
    have hp' := hp.lower (Nat.cast_le.mpr (Nat.le_succ _))
    have hf' (j : κ) : CAt n (pd j f) (p x) := hf.pd j (by simp)
    refine HTape.ext_slice fun i => ?_
    have he : pd i (fun z => f (p z)) =ᶠ[𝓝 x] fun z => ∑ j, A j i • pd j f (p z) := by
      filter_upwards [hA, hp.ev_nat, hp.continuousAt.eventually hf.ev_nat] with z haz hpz hfz
      simpa only [haz] using pd_comp i (hfz.diff (by simp)) (hpz.diff (by simp))
    rw [slice_htape (hf.chain hp), HTape.slice_pre, htape_congr he,
      htape_sum (fun j _ => contDiffAt_const.fun_smul ((hf' j).chain hp'))]
    exact Finset.sum_congr rfl fun j _ => by
      rw [htape_const_smul _ ((hf' j).chain hp'), ih hp' (hf' j), slice_htape hf]

theorem htape_pre_coord [Axes F ι] {p : E → F} {f : F → G} {x : E}
    (hp' : ∀ᶠ z in 𝓝 x, ∀ i, pd i p z = axis F i)
    (hp : CAt n p x) (hf : CAt n f (p x)) :
    htape n (fun z => f (p z)) x = htape n f (p x) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    refine HTape.ext_slice fun i => ?_
    have he : pd i (fun z => f (p z)) =ᶠ[𝓝 x] fun z => pd i f (p z) := by
      filter_upwards [hp', hp.ev_nat, hp.continuousAt.eventually hf.ev_nat] with z e hpz hfz
      rw [pd_chain i (hfz.diff (by simp)) (hpz.diff (by simp)), e]
      rfl
    rw [slice_htape (hf.chain hp), slice_htape hf, htape_congr he]
    exact ih (hp.lower (Nat.cast_le.mpr (Nat.le_succ _))) (hf.pd i (by simp))

theorem tape_pre_coord [Axes F ι] {p : E → F} {f : F → G} {x : E}
    (hp' : ∀ᶠ z in 𝓝 x, ∀ i, pd i p z = axis F i)
    (hp : CAt n p x) (hf : CAt n f (p x)) :
    tape n (fun z => f (p z)) x = tape n f (p x) :=
  Tape.ext_part fun _ hm =>
    htape_pre_coord hp' (hp.lower (Nat.cast_le.mpr hm)) (hf.lower (Nat.cast_le.mpr hm))

namespace Tape

variable [Fintype ι]

/-- Taylor polynomial at basepoint `x` in an arbitrary finite-dimensional
coordinate space. Thus `(tape n f x).evalAt x` realizes the same jet and has
all higher derivatives zero, when `f` is `C^n` at `x`. -/
@[expose] def evalAt (t : Tape ι F n) (x y : E) : F :=
  t.eval (Axes.repr E (y-x))

theorem cAt_evalAt (t : Tape ι F n) (x y : E) : CAt k (t.evalAt x) y :=
  (t.cAt_eval _).comp y ((Axes.repr E).contDiff.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const))

theorem evalAt_self (t : Tape ι F n) (x : E) : t.evalAt x x = t.value := by
  rw [evalAt, sub_self, map_zero, eval_zero]

theorem cAt_evalAt_family {b : G → Tape ι F n} {x : G → E} {p : G}
    (hb : CAt k b p) (hx : CAt k x p) (y : E) :
    CAt k (Function.uncurry (fun q => (b q).evalAt (x q))) (p, y) := by
  let u (z : G × E) := (b z.1, Axes.repr E (z.2 - x z.1))
  have hu : CAt k u (p, y) :=
    (hb.comp _ contDiffAt_fst).prodMk
      ((Axes.repr E).contDiff.contDiffAt.comp _ (contDiffAt_snd.sub (hx.comp _ contDiffAt_fst)))
  exact ((cAt_eval_joint _).comp _ hu :)

theorem tape_evalAt_eq [DecidableEq ι] (m : ℕ) (t : Tape ι F n) (x y : E) :
    tape m (t.evalAt x) y = tape m t.eval (Axes.repr E (y-x)) := by
  have hp : CAt m (fun z => Axes.repr E (z-x)) y :=
    (Axes.repr E).contDiff.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const)
  refine tape_pre_coord (Eventually.of_forall fun z i => ?_) hp (t.cAt_eval _)
  refine (pd_of i ((Axes.repr E).hasFDerivAt.comp z ((hasFDerivAt_id _).sub_const x))).trans ?_
  funext j
  rw [axis_apply]
  exact Axes.coord_axis j i

theorem tape_evalAt {t : Tape ι F n} (ht : t.Symm) (x : E) :
    tape n (t.evalAt x) x = t := by
  classical
  rw [tape_evalAt_eq, sub_self, map_zero, tape_eval ht]

theorem pds_evalAt_higher {t : Tape ι F n} (ht : t.Symm) {w : List ι} (h : n < w.length)
    (x y : E) : pds w (t.evalAt x) y = 0 := by
  classical
  exact (congrFun (tape_evalAt_eq _ t x y) ⟨w, le_rfl⟩).trans (pds_eval_higher ht h _)

end Tape

end full

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
