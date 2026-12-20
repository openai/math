module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Theta
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Canon
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cube
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cover
public import Mathlib.LinearAlgebra.Trace

/-!
# Trace basis by torsion translations

We lift each n-torsion translation to a fiberwise isometry on
`n • theta`, by taking an n-th root scalar correcting the
normalization discrepancy. To get conditioning of the family
of translates of a section we'll use the rank-one endomorphism
expansion in this trace basis.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Peak

open AG AG.Space CategoryTheory Module


variable {n : ℕ}

private theorem gauge_translate
    {X : Space KB} [X.Group] [X.ProperConnected] [X.ValProper]
    {M P : Line X} {T : pt KB ⟶ X} (hn : 0 < n) (hT : n • T = 0)
    (hP : P.Canonical) (h : (P.pull (n • 𝟙 X) - n • M).Ready 0) :
    ∃ c : KB, ∀ {r} (v : Abs r) x,
      v.abs c * (M.pull (translate T)).gauge v x = M.gauge v (translate T x) := by
  let K := P.pull (n • 𝟙 X) - n • M
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq
    (K.canon 0 (translate T (0 : X (LR.self KB))) : KB) hn
  refine ⟨c, fun {r} v x => ?_⟩
  have h' := Line.size_unit (K.comap_mem (translate T) h.canon_mem)
    ((K.canon_isUnit 0).map _) v x
  unfold K at *
  rw [Line.size, Line.pull_sub, Line.pull_nsmul_translate _ hT, Line.pull_nsmul,
    Line.gauge_sub, ← mul_div_assoc, div_eq_iff (Line.gauge_pos ..).ne'] at h'
  apply (pow_left_inj₀ (mul_nonneg (v.abs.nonneg _) (Line.gauge_nonneg ..))
    (Line.gauge_nonneg ..) hn.ne').mp
  rw [mul_pow, ← map_pow, hc, ← Line.gauge_nsmul, ← Line.gauge_nsmul, ← h.rigid.gauge]

  simp only [Hom.comap_apply] at h'
  rw [← h', hP.gauge_pull (Hom.Additive.id.nsmul n),
    hP.gauge_pull (Hom.Additive.id.nsmul n), ← Space.comp_apply, Line.translate_nsmul hT]

variable {E : Curve} {r : RP}

abbrev V (E : Curve) (n : ℕ) := ↥(n • E.theta KB).sects

abbrev Tor (E : Curve) (n : ℕ) := {a : E.Point KB // n • a = 0}

/-- Evaluation in scalar frames. -/
def ev (a : E.Point KB) : V E n →ₗ[KB] KB where
  toFun s := s.val (R := .self KB) a.toProj
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def valNorm (v : Abs r) (s : V E n) (a : E.Point KB) : ℝ :=
  (n • E.theta KB).size v s.val a.toProj

lemma valNorm_def (v : Abs r) (s : V E n) (a : E.Point KB) :
    valNorm v s a = v.abs (ev a s) * (n • E.theta KB).gauge v a.toProj := rfl

lemma valNorm_pos (v : Abs r) (s : V E n) (a : E.Point KB) :
    0 < valNorm v s a ↔ ev a s ≠ 0 :=
  Line.size_pos_iff ..

def Shift (v : Abs r) (T : E.Point KB) (u : End KB (V E n)) : Prop :=
  ∀ s a, valNorm v (u s) a = valNorm v s (a + T)


theorem shift_exists [CubeLaw] (hn : 0 < n) (v : Abs r) (T : Tor E n) :
    ∃ u : End KB (V E n), Shift v T.val u := by
  let θ := E.theta KB
  let L := n • θ
  let t := E.points KB T.val
  let f := translate t
  have ht : n • t = 0 := by rw [← map_nsmul, T.property, map_zero]
  obtain ⟨c,hc⟩ := gauge_translate (M := L) hn ht E.theta_canonical (by
    rw [Line.ready_sub]
    simp only [L, θ, Line.pull_nsmul, ← Line.pull_comp, Curve.theta_pt, smul_zero,
      Line.pic_pull, E.pic_theta_nsmul, map_nsmul, sq, mul_smul, id_pic, and_self])
  have he : (L - L.pull f).Ready 0 := by
    refine Line.ready_sub.mpr ⟨?_,?_⟩
    · simp only [← Line.pull_comp, L, θ, Line.pull_nsmul, Curve.theta_pt]
    · have h : L.HasDiv n 0 := .nsmul_theta n
      exact Line.HasDiv.pic_eq (by simpa [T.property] using h.pull_translate T.val) h
  let u : End KB (V E n) := (L.cpull f L 0).restrict
    (p := L.sects.restrictScalars KB) (q := L.sects.restrictScalars KB)
    (fun _ hs => he.cpull_mem hs)
  refine ⟨c • u, fun s a => ?_⟩
  have e : (a + T.val).toProj = f (R := .self KB) a.toProj := by
    simp [f, t, translate_apply, Curve.points_apply]

  change L.size v (c • L.cpull f L 0 s.val) a.toProj = L.size v s.val _
  rw [Line.size_smul, Line.cpull_def, he.size_canon_mul, Line.size, Line.size,
    mul_left_comm, e, Hom.comap_apply, hc]


section Stable
variable {v : Abs r} {T : E.Point KB} {u : End KB (V E n)}

lemma Shift.ev_zero_iff (h : Shift v T u) (s : V E n) (a : E.Point KB) :
    ev a (u s) = 0 ↔ ev (a + T) s = 0 := by
  rw [← not_ne_iff, ← valNorm_pos v, h, valNorm_pos, not_ne_iff]

variable [UnaryStable]

private lemma stable (hn : 0 < n) (hT : n • T = 0) :
    ∃ (S : Finset (E.Point KB)) (b : Basis S KB (V E n)),
      S.card = n ∧
      (∀ i : S, i.val + T ∈ S) ∧
      ∀ s (i : S), b.repr s i = ev i.val s := by
  obtain ⟨S,hS,stable,h⟩ := (Line.HasDiv.nsmul_theta n).stable_eval (by exact_mod_cast hn)
    (AddSubgroup.zmultiples T) (by
      rw [Nat.card_zmultiples]
      exact_mod_cast addOrderOf_dvd_of_nsmul_eq_zero hT)
  let e := LinearEquiv.ofBijective (LinearMap.pi (fun i : S => ev (n := n) i.val)) h
  refine ⟨S, .ofEquivFun e, by exact_mod_cast hS,
    fun i => stable _ i.property _ (AddSubgroup.mem_zmultiples T), fun s i => ?_⟩
  rw [Basis.ofEquivFun_repr_apply]
  rfl


lemma dimension (E : Curve) (hn : 0 < n) :
    Module.Finite KB (V E n) ∧ finrank KB (V E n) = n := by
  obtain ⟨_,b,h,-⟩ := stable (E := E) hn (smul_zero _)
  exact ⟨.of_basis b, by rw [finrank_eq_card_basis b, Fintype.card_coe, h]⟩

lemma Shift.bijective (h : Shift v T u) (hn : 0 < n) : Function.Bijective u := by
  obtain ⟨S,b,-,-,eb⟩ := stable (E := E) hn (smul_zero _)
  have := Module.Finite.of_basis b
  suffices hu : Function.Injective u from ⟨hu, LinearMap.surjective_of_injective hu⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro s hs
  apply b.repr.injective
  ext i
  rw [eb, map_zero, Finsupp.zero_apply, ← sub_add_cancel i.val T, ← h.ev_zero_iff, hs, map_zero]

lemma Shift.trace (h : Shift v T u) (hn : 0 < n) (hT : n • T = 0) (hne : T ≠ 0) :
    LinearMap.trace KB _ u = 0 := by
  classical
  obtain ⟨S,b,-,hS,eb⟩ := stable hn hT
  rw [LinearMap.trace_eq_matrix_trace KB b, Matrix.trace]
  apply Finset.sum_eq_zero
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, eb, h.ev_zero_iff]
  let j : S := ⟨_, hS i⟩
  have hij : i ≠ j := fun hij => hne (by simpa [j] using congrArg Subtype.val hij.symm)
  rw [← eb _ j, b.repr_self, Finsupp.single_eq_of_ne hij.symm]

end Stable


private theorem expansion {M : Type*} [AddCommGroup M] [Module KB M] [Module.Finite KB M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (d : KB) (hd : d ≠ 0)
    (e : Fintype.card ι = finrank KB M ^ 2)
    (U W : ι → End KB M)
    (h : ∀ i j, LinearMap.trace KB M (W i * U j) = if i = j then d else 0)
    (f : M →ₗ[KB] KB) (x y : M) (hf : f x = 1) :
    ∑ i, (f (W i y) / d) • U i x = y := by
  let t : End KB M →ₗ[KB] (ι → KB) :=
    LinearMap.pi (fun i => (LinearMap.trace KB M).comp (LinearMap.mulLeft KB (W i)))
  have ht (a : ι → KB) : t (∑ i, (a i / d) • U i) = a := by
    ext j
    rw [map_sum, Finset.sum_apply]
    simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
    change ∑ i, (a i / d) * LinearMap.trace KB M (W j * U i) = _
    simp [h, hd]
  have hi : Function.Injective t :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_pi, e, sq]; exact finrank_linearMap KB KB M M)).mpr
        (fun a => ⟨_, ht a⟩)

  have tt (i) : t (f.smulRight y) i = f (W i y) := by
    have g : W i * f.smulRight y = f.smulRight (W i y) :=
      LinearMap.ext fun _ => map_smul (W i) _ _
    change LinearMap.trace KB M (W i * f.smulRight y) = _
    rw [g, LinearMap.trace_smulRight]
  have H := hi (ht (t (f.smulRight y)))
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, tt, LinearMap.smulRight_apply,
    hf, one_smul] using LinearMap.congr_fun H x

variable [CubeLaw] [UnaryStable] [UnaryCover]

omit [CubeLaw] [UnaryStable] in
lemma card_tor (E : Curve) (hn : 0 < n) : Nat.card (Tor E n) = n^2 :=
  E.card_nsmul_fiber KB (by exact_mod_cast hn.ne') 0

theorem translates {v : Abs none} (hn : 0 < n) {σ : V E n} {a : E.Point KB}
    (ha : 1/2 ≤ valNorm v σ a) [Fintype (Tor E n)] :
    ∃ (w : Tor E n → V E n),
      (∀ T P, valNorm v (w T) P = valNorm v σ (P + T.val)) ∧
      ∀ s B, (∀ P, valNorm v s P ≤ B) →
        ∃ c : Tor E n → KB, ∑ T, c T • w T = s ∧ ∀ T, v.abs (c T) ≤ 2 * B := by
  classical
  choose U hU using shift_exists (E := E) hn v

  obtain ⟨_,hd⟩ := dimension E hn
  let e T := LinearEquiv.ofBijective (U T) ((hU T).bijective hn)
  let W T := (e T).symm.toLinearMap
  have hW (T) : Shift v (-T.val) (W T) := by
    intro s b
    have he : U T (W T s) = s := (e T).apply_symm_apply _
    simpa only [he, neg_add_cancel_right] using (hU T (W T s) (b + -T.val)).symm
  have htr (i j) : LinearMap.trace KB _ (W i * U j) = if i = j then (n : KB) else 0 := by
    split
    next h =>
      subst j
      have h : W i * U i = 1 := LinearMap.ext ((e i).symm_apply_apply)
      rw [h, LinearMap.trace_one, hd]
    next h =>
      have ht : Shift v (-i.val + j.val) (W i * U j) := by
        intro s b
        rw [End.mul_apply, hW, hU, add_assoc]
      exact ht.trace hn (by simp [i.property, j.property])
        (fun he => h (Subtype.ext (neg_add_eq_zero.mp he)))
  let f : V E n →ₗ[KB] KB := (ev a σ)⁻¹ • ev a
  have hp : 0 < valNorm v σ a := lt_of_lt_of_le (by norm_num) ha
  have hnz := (valNorm_pos ..).mp hp
  refine ⟨fun T => U T σ, fun T => hU T σ, fun s B hs => ⟨_,
    expansion n (by exact_mod_cast hn.ne')
      (by rw [← Nat.card_eq_fintype_card, card_tor E hn, hd])
      U W htr f σ s (inv_mul_cancel₀ hnz), fun T => ?_⟩⟩

  rw [map_div₀, v.nat_none]
  refine (div_le_self (v.abs.nonneg _) (by exact_mod_cast hn)).trans ?_
  suffices hv : v.abs (f (W T s)) * (1/2) ≤ B by linarith only [hv]
  refine (mul_le_mul_of_nonneg_left ha (v.abs.nonneg _)).trans ?_
  rw [valNorm_def, ← mul_assoc, ← map_mul,
    show f (W T s) * ev a σ = ev a (W T s) from by
      rw [mul_comm]
      exact mul_inv_cancel_left₀ hnz _,
    ← valNorm_def, hW]
  exact hs _

end OAI.NumberTheory.BSD.RADCOM.Peak
