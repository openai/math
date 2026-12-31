module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Definition
public import OAI.Analysis.Calculus.JetBounds.HolderComposition
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Basic calculus of QC bounds

* Derivatives indexed by strings; values bounded sectionwise by
  spatial Hölder jets.
* Linear operations, derivatives, products.
* Gluing; least prices.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace PressureFeedback.ChamberPackets
open scoped FastNormed FastVector FastPacket

variable {X B E F G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {ι : Type*}

/-! ## Differentiating strings -/

section Strings

variable (g : ι → X) (l : List ι)

@[simp] theorem gdirs_nil (f : X → E) : gdirs g [] f = f := rfl

theorem gdirs_cons (i) (f : X → E) :
    gdirs g (i :: l) f = gdir (g i) (gdirs g l f) := rfl

theorem gdirs_append (l') (f : X → E) :
    gdirs g (l ++ l') f = gdirs g l (gdirs g l' f) :=
  List.foldr_append

variable {f : X → E}

theorem smooth_gdir (v) (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gdir v f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem smooth_gdirs (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gdirs g l f) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact smooth_gdir _ ih

theorem gdirs_iter (x : X) (h : ContDiff ℝ ∞ f) :
    gdirs g l f x = iteratedFDeriv ℝ l.length f x (g ∘ l.get) := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    have hn : (l.length : ℕ∞ω) < ∞ :=
      (Nat.cast_lt.mpr (Nat.lt_succ_self _)).trans_le (nat_le_infty _)
    rw [gdirs_cons, funext ih]
    exact ((h.differentiable_iteratedFDeriv hn x).iteratedFDeriv_succ_apply_left'
      (m := g ∘ (i :: l).get)).symm

theorem gdirs_congr {x : X} {m : X → E} (h : f =ᶠ[𝓝 x] m) :
    gdirs g l f =ᶠ[𝓝 x] gdirs g l m := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    exact DFunLike.congr_fun hy (g i)

private theorem gdir_comm (v w) (h : ContDiff ℝ ∞ f) :
    gdir v (gdir w f) = gdir w (gdir v f) := by
  funext x
  have df := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  unfold gdir
  rw [fderiv_clm_apply df (differentiableAt_const w),
    fderiv_clm_apply df (differentiableAt_const v)]
  simpa using h.contDiffAt.isSymmSndFDerivAt (x := x) (by simp) v w

theorem gdirs_map (L : E →L[ℝ] F) (h : ContDiff ℝ ∞ f) :
    gdirs g l (fun x => L (f x)) = fun x => L (gdirs g l f x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    rw [gdirs_cons, ih, gdir, fderiv_fun_comp x L.differentiableAt
      ((smooth_gdirs g l h).differentiable (by simp) x), L.fderiv]
    rfl

theorem gdirs_gdir (v) (h : ContDiff ℝ ∞ f) :
    gdirs g l (gdir v f) = gdir v (gdirs g l f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [gdirs_cons, ih, gdir_comm _ _ (smooth_gdirs g l h)]
    rfl

@[simp] theorem gdirs_zero :
    gdirs g l (fun _ => (0 : E)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [gdirs_cons, ih]
    ext x
    simp [gdir]

theorem gdirs_const (hl : l ≠ []) (c : E) :
    gdirs g l (fun _ => c) = fun _ => 0 := by
  cases l with
  | nil => contradiction
  | cons i l =>
    rw [gdirs_cons, ← gdirs_gdir _ _ _ contDiff_const]
    rw [show gdir (g i) (fun _ => c) = fun _ => 0 by ext x; simp [gdir]]
    exact gdirs_zero ..

theorem gdirs_add {m : X → E} (hf : ContDiff ℝ ∞ f) (hm : ContDiff ℝ ∞ m) :
    gdirs g l (fun x => f x + m x) = fun x => gdirs g l f x + gdirs g l m x := by
  funext x
  rw [gdirs_iter _ _ _ (hf.add hm), gdirs_iter _ _ _ hf, gdirs_iter _ _ _ hm,
    fun_iteratedFDeriv_add_apply (hf.of_le (nat_le_infty _)).contDiffAt
      (hm.of_le (nat_le_infty _)).contDiffAt]
  rfl

theorem gdirs_sum {κ : Type*} (s : Finset κ) {f : κ → X → E}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    gdirs g l (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, gdirs g l (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs i (hi : i ∈ s) := hf i (Finset.mem_insert_of_mem hi)
    rw [gdirs_add _ _ (hf a (Finset.mem_insert_self ..)) (ContDiff.sum hs), ih hs]

theorem gdir_bilin (L : E →L[ℝ] F →L[ℝ] G) (v)
    {m : X → F} (hf : ContDiff ℝ ∞ f) (hm : ContDiff ℝ ∞ m) :
    gdir v (fun x => L (f x) (m x)) =
      fun x => L (gdir v f x) (m x) + L (f x) (gdir v m x) := by
  funext x
  have hf' := hf.differentiable (by simp) x
  rw [gdir, fderiv_clm_apply (c := fun x => L (f x)) (L.differentiableAt.comp x hf')
    (hm.differentiable (by simp) x), fderiv_fun_comp x L.differentiableAt hf', L.fderiv,
    add_comm]
  rfl

theorem smooth_bilin (L : E →L[ℝ] F →L[ℝ] G)
    {m : X → F} (hf : ContDiff ℝ ∞ f) (hm : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (fun x => L (f x) (m x)) :=
  (L.contDiff.comp hf).clm_apply hm

end Strings

/-! ## Spatial derivatives -/

/-- Spatial derivative, i.e., derivative at fixed parameter. -/
def jac (f : X × B → E) (z : X × B) : X →L[ℝ] E :=
  fderiv ℝ (slice f z.2) z.1

theorem smooth_slice {f : X × B → E} (hf : ContDiff ℝ ∞ f) (b : B) :
    ContDiff ℝ ∞ (slice f b) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

theorem smooth_jac {f : X × B → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (jac f) :=
  ContDiff.fderiv (f := fun z => slice f z.2)
    (hf.comp (contDiff_snd.prodMk contDiff_fst.snd)) contDiff_fst (by simp)

variable {p : CostBounds} {k n : ℕ} {A C : ℝ}
variable {s : Set X} {d : Set B} {g : ι → X × B} {f : X × B → E}

/-- Spatial differential as a restriction. -/
theorem jac_spatial (hf : ContDiff ℝ ∞ f) (v) :
    jac f v = (fderiv ℝ f v).comp (ContinuousLinearMap.inl ℝ X B) :=
  ((hf.differentiable (by simp) (v.1, v.2)).hasFDerivAt.comp v.1
    (hasFDerivAt_prodMk_left v.1 v.2)).fderiv

/-- Spatial directional derivative. -/
def diflat (u : X) (f : X × B → E) : X × B → E :=
  fun v => jac f v u

theorem diflat_gdir (sf : ContDiff ℝ ∞ f) (u) :
    diflat u f = gdir (u, 0) f :=
  funext fun v => DFunLike.congr_fun (jac_spatial sf v) u

omit [NormedAddCommGroup B] [NormedSpace ℝ B] in
theorem diflat_slice (f : X × B → E) (u b) :
    slice (diflat u f) b = gdir u (slice f b) := rfl

theorem gdirs_jac (g : ι → X × B) (l) (hf : ContDiff ℝ ∞ f) :
    gdirs g l (jac f) = jac (gdirs g l f) := by
  ext z x
  have h : gdirs g l (diflat x f) = diflat x (gdirs g l f) := by
    rw [diflat_gdir hf, diflat_gdir (smooth_gdirs _ _ hf), gdirs_gdir _ _ _ hf]
  exact congrFun ((gdirs_map g l (ContinuousLinearMap.apply ℝ E x)
    (smooth_jac hf)).symm.trans h) z

/-! ## Linear operations -/

namespace QC

theorem subset (h : QC p k n g f s d A) {s' : Set X} {d' : Set B}
    (hs : s' ⊆ s) (hd : d' ⊆ d) :
    QC p k n g f s' d' A :=
  ⟨h.nonneg, h.smooth, fun l hl b hb => (h.bound l hl b (hd hb)).subset hs⟩

theorem weaken (h : QC p k n g f s d A) (ha : A ≤ C) : QC p k n g f s d C :=
  ⟨h.nonneg.trans ha, h.smooth, fun l hl b hb => (h.bound l hl b hb).weaken (by gcongr)⟩

/-- Lower spatial order. -/
theorem order (h : QC p k n g f s d A) {k' : ℕ} (hk : k' ≤ k) :
    QC p k' n g f s d A :=
  ⟨h.nonneg, h.smooth, fun l hl b hb => (h.bound l hl b hb).order hk⟩

/-- Lower generator depth. -/
theorem depth (h : QC p k n g f s d A) {m : ℕ} (hm : m ≤ n) :
    QC p k m g f s d A :=
  ⟨h.nonneg, h.smooth, fun l hl => h.bound l (hl.trans hm)⟩

/-- Locality. Compare on neighborhoods so all derivatives agree. -/
theorem congr (h : QC p k n g f s d A) {m : X × B → E}
    (hm : ContDiff ℝ ∞ m) (hfm : ∀ x ∈ s, ∀ b ∈ d, m =ᶠ[𝓝 (x, b)] f) :
    QC p k n g m s d A :=
  ⟨h.nonneg, hm, fun l hl b hb => (h.bound l hl b hb).congr fun x hx =>
    (gdirs_congr _ _ (hfm x hx b hb)).comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds)⟩

/-- Reads at fixed parameter keep an ordinary spatial bound. -/
theorem eOn (h : QC p k n g f s d A) {b} (hb : b ∈ d) :
    EOn p k (slice f b) s A := by
  simpa using h.bound [] (Nat.zero_le _) b hb

theorem const (x : E) : QC p k n g (fun _ => x) s d ‖x‖ := by
  refine ⟨by positivity, contDiff_const, fun l hl b hb => ?_⟩
  by_cases h : l = []
  · subst l
    rw [gdirs_nil, List.length_nil, Nat.factorial_zero, Nat.cast_one, one_mul]
    exact HolderJetOn.const _
  · rw [gdirs_const _ _ h]
    exact HolderJetOn.zero.weaken (by positivity)

theorem zero : QC p k n g (fun _ => (0 : E)) s d 0 := (const 0).weaken (by simp)

theorem add (hf : QC p k n g f s d A) {m : X × B → E} (hm : QC p k n g m s d C) :
    QC p k n g (fun z => f z + m z) s d (A + C) := by
  refine ⟨add_nonneg hf.nonneg hm.nonneg, hf.smooth.add hm.smooth, fun l hl b hb => ?_⟩
  rw [gdirs_add _ _ hf.smooth hm.smooth, mul_add]
  exact (hf.bound l hl b hb).add (hm.bound l hl b hb)

theorem sum {κ : Type*} {t : Finset κ} {f : κ → X × B → E} {A : κ → ℝ}
    (h : ∀ i ∈ t, QC p k n g (f i) s d (A i)) :
    QC p k n g (fun z => ∑ i ∈ t, f i z) s d (∑ i ∈ t, A i) := by
  have sm i hi := (h i hi).smooth
  refine ⟨Finset.sum_nonneg fun i hi => (h i hi).nonneg, .sum sm, fun l hl b hb => ?_⟩
  rw [gdirs_sum g l t sm, Finset.mul_sum]
  exact HolderJetOn.sum fun i hi => (h i hi).bound l hl b hb

theorem map (L : E →L[ℝ] F) (hf : QC p k n g f s d A) :
    QC p k n g (fun z => L (f z)) s d (‖L‖ * A) := by
  refine ⟨mul_nonneg (norm_nonneg _) hf.nonneg, L.contDiff.comp hf.smooth, fun l hl b hb => ?_⟩
  rw [gdirs_map _ _ L hf.smooth, mul_left_comm]
  exact (hf.bound l hl b hb).map L

theorem const_smul (r : ℝ) (hf : QC p k n g f s d A) :
    QC p k n g (fun z => r • f z) s d (|r| * A) := by
  refine (hf.map (r • ContinuousLinearMap.id ℝ E)).weaken ?_
  exact mul_le_mul_of_nonneg_right ((norm_smul_le r (ContinuousLinearMap.id ℝ E)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_id_le ..))) hf.nonneg

theorem neg (hf : QC p k n g f s d A) : QC p k n g (fun z => -f z) s d A := by
  simpa using hf.const_smul (-1)

theorem sub (hf : QC p k n g f s d A) {m : X × B → E} (hm : QC p k n g m s d C) :
    QC p k n g (fun z => f z - m z) s d (A + C) := by
  simpa [sub_eq_add_neg] using hf.add hm.neg

/-- Ordinary spatial derivative: lose one spatial order, pay inverse
length `V` times the order. -/
theorem deriv_spatial (hf : QC p (k + 1) n g f s d A) (hV : 0 < p.V) :
    QC p k n g (jac f) s d ((k + 1 : ℝ) * p.V * A) := by
  have := hf.nonneg
  refine ⟨by positivity, smooth_jac hf.smooth, fun l hl b hb => ?_⟩
  rw [gdirs_jac _ _ hf.smooth]
  exact ((hf.bound l hl b hb).fderiv (by positivity)).weaken
    (by rw [div_inv_eq_mul, mul_left_comm])

/-! ## Construction -/

/-- Build QC inductively by peeling one generator; used for
compositions via the chain rule. -/
theorem of_gdir (ha : 0 ≤ A) (sf : ContDiff ℝ ∞ f)
    (base : ∀ b ∈ d, EOn p k (slice f b) s A)
    (step : ∀ m < n, ∀ j, QC p k m g (gdir (g j) f) s d A) :
    QC p k n g f s d A := by
  refine ⟨ha, sf, fun l hl b hb => ?_⟩
  cases l with
  | nil => simpa using base b hb
  | cons j l =>
    rw [gdirs_cons, ← gdirs_gdir _ _ _ sf, List.length_cons]
    exact ((step l.length hl j).bound l le_rfl b hb).weaken (by gcongr; omega)

/-- Free QC when reading a spatial projection `L` that kills
the generators (e.g., height). -/
theorem of_spatial (L : X →L[ℝ] F) (hL : ∀ i, L (g i).1 = 0)
    {f : F → E} (hf : ContDiff ℝ ∞ f) (ha : EOn p k (f ∘ L) s A)
    (hs : s.Nonempty := by simp) :
    QC p k n g (fun z => f (L z.1)) s d A := by
  let T := L.comp (ContinuousLinearMap.fst ℝ X B)
  have h := ha.nonneg hs
  change QC _ _ _ _ (f ∘ T) _ _ _
  apply of_gdir h (hf.comp T.contDiff) (fun _ _ => ha)
  intro m _ i
  have eq : gdir (g i) (f ∘ T) = fun _ => 0 := by
    funext z
    rw [gdir, fderiv_comp z ((hf.differentiable (by simp)) _) T.differentiableAt,
      T.fderiv, ContinuousLinearMap.comp_apply, show T (g i) = 0 from hL i, map_zero]
  rw [eq]
  exact QC.zero.weaken h

end QC

/-! ## Product

One derivative on a factorial bound shifts the numerator, so use
ascending-factorial bounds. Prove Leibniz estimates by peeling one
derivative (commutation legitimate by qualitative smoothness).
-/

/-- Auxiliary estimate, at a single parameter. Replaces `j!`
by the ascending factorial `(a)ⱼ`. Think of `A / (1 - x)^a`:
the bounds are its derivatives at zero. -/
def Raised (p : CostBounds) (k n a : ℕ) (g : ι → X × B) (f : X × B → E)
    (s : Set X) (b : B) (A : ℝ) : Prop :=
  ∀ l : List ι, l.length ≤ n →
    EOn p k (slice (gdirs g l f) b) s (a.ascFactorial l.length * A)

section

variable {a a' : ℕ} {b : B} {m : X × B → F}

theorem QC.raised (h : QC p k n g f s d A) (hb : b ∈ d) :
    Raised p k n 1 g f s b A :=
  fun l hl => by simpa only [Nat.one_ascFactorial] using h.bound l hl b hb

theorem Raised.depth (h : Raised p k n a g f s b A) {i} (hi : i ≤ n) :
    Raised p k i a g f s b A :=
  fun l hl => h l (hl.trans hi)

/-- Differentiation: pole `a` becomes `a + 1`, cost `A` becomes `a * A`. -/
theorem Raised.deriv (h : Raised p k (n + 1) a g f s b A) (i : ι) :
    Raised p k n (a + 1) g (gdir (g i) f) s b (a * A) := by
  intro l hl
  have h' := h (l ++ [i]) (by simpa)
  rw [gdirs_append, List.length_append, List.length_singleton, Nat.ascFactorial_succ,
    ← Nat.succ_ascFactorial, Nat.cast_mul, mul_comm (a : ℝ), mul_assoc] at h'
  exact h'

/-- Bilinear product: add the pole orders. Overhead exactly the
one from multiplying the underlying spatial Hölder bounds. -/
theorem Raised.bilin (L : E →L[ℝ] F →L[ℝ] G)
    (sf : ContDiff ℝ ∞ f) (sm : ContDiff ℝ ∞ m)
    (hf : Raised p k n a g f s b A) (hm : Raised p k n a' g m s b C) :
    Raised p k n (a + a') g (fun z => L (f z) (m z)) s b (2 * (‖L‖ * (A * C))) := by
  intro l hl
  induction l generalizing n f m A C a a' with
  | nil =>
    simpa only [List.length_nil, Nat.ascFactorial_zero, Nat.cast_one, one_mul] using!
      (hf [] hl).bilin L (hm [] hl)
  | cons i l ih =>
    -- Commute generator i all the way in; pay either a (first slot)
    -- or a' (second slot), adding to exactly the needed a + a'.
    cases n with
    | zero => simp at hl
    | succ n =>
      have df := smooth_gdir (g i) sf
      have dm := smooth_gdir (g i) sm
      rw [gdirs_cons, ← gdirs_gdir _ _ _ (smooth_bilin L sf sm), gdir_bilin L _ sf sm,
        gdirs_add _ _ (smooth_bilin L df sm) (smooth_bilin L sf dm)]
      have hl' : l.length ≤ n := Nat.le_of_succ_le_succ hl
      apply ((ih df sm (hf.deriv i) (hm.depth (Nat.le_succ n)) hl').add
        (ih sf dm (hf.depth (Nat.le_succ n)) (hm.deriv i) hl')).weaken
      rw [List.length_cons, Nat.ascFactorial_succ, ← Nat.succ_ascFactorial, Nat.cast_mul,
        Nat.cast_add, show a + 1 + a' = a + a' + 1 by omega, ← add_assoc]
      exact le_of_eq (by ring)

/-- Under truncation, pole 2 can return to pole 1 for just a factor `n+1`. -/
private theorem of_raised_two (ha : 0 ≤ A) (hf : ContDiff ℝ ∞ f)
    (h : ∀ b ∈ d, Raised p k n (1 + 1) g f s b A) :
    QC p k n g f s d ((n + 1 : ℝ) * A) := by
  refine ⟨by positivity, hf, fun l hl b hb => (h b hb l hl).weaken ?_⟩
  rw [show (1 + 1 : ℕ).ascFactorial l.length = l.length.factorial * (l.length + 1) by
      simpa [Nat.one_ascFactorial, mul_comm, add_comm] using Nat.succ_ascFactorial 1 l.length,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
  gcongr

/-- Generator derivative: lose one depth, no loss in spatial order. -/
theorem QC.deriv (hf : QC p k (n + 1) g f s d A) (i : ι) :
    QC p k n g (gdir (g i) f) s d ((n + 1 : ℝ) * A) :=
  of_raised_two hf.nonneg (smooth_gdir _ hf.smooth)
    (fun _ hb => by simpa using (hf.raised hb).deriv i)

/-- Bilinear product without loss of depth or generator radius:
factor `n+1` in addition to spatial product costs. -/
theorem QC.bilin (L : E →L[ℝ] F →L[ℝ] G)
    (hf : QC p k n g f s d A) (hm : QC p k n g m s d C) :
    QC p k n g (fun z => L (f z) (m z)) s d ((n + 1 : ℝ) * (2 * (‖L‖ * (A * C)))) := by
  have ha := hf.nonneg
  have hc := hm.nonneg
  refine of_raised_two (by positivity) (smooth_bilin L hf.smooth hm.smooth) ?_
  exact fun b hb => (hf.raised hb).bilin L hf.smooth hm.smooth (hm.raised hb)

theorem QC.bilin_one (L : E →L[ℝ] F →L[ℝ] G) (hL : ‖L‖ ≤ 1)
    (hf : QC p k n g f s d A) (hm : QC p k n g m s d C) :
    QC p k n g (fun z => L (f z) (m z)) s d ((n + 1 : ℝ) * (2 * (A * C))) := by
  apply (hf.bilin L hm).weaken
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact mul_le_of_le_one_left (mul_nonneg hf.nonneg hm.nonneg) hL

end

section
open ContinuousLinearMap

theorem QC.smul {r : X × B → ℝ} (hr : QC p k n g r s d A) (hf : QC p k n g f s d C) :
    QC p k n g (fun z => r z • f z) s d ((n + 1 : ℝ) * (2 * (A * C))) :=
  hr.bilin_one (lsmul ℝ ℝ) opNorm_lsmul_le hf

theorem QC.clm_apply {u : X × B → E →L[ℝ] F} (hu : QC p k n g u s d A)
    (hf : QC p k n g f s d C) :
    QC p k n g (fun z => u z (f z)) s d ((n + 1 : ℝ) * (2 * (A * C))) :=
  hu.bilin_one (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) (norm_id_le ..) hf

end

/-! ## Translations and localization -/

theorem gdirs_shift (g : ι → X) (l) (a : X) (f : X → E) :
    gdirs g l (fun z => f (a + z)) = fun z => gdirs g l f (a + z) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    ext z
    rw [gdirs_cons, ih, gdir, fderiv_comp_add_left]
    rfl

theorem QC.shift {s' : Set X} {d' : Set B} (h : QC p k n g f s d A)
    (a : X × B) (hs : MapsTo (fun x => a.1 + x) s' s)
    (hd : MapsTo (fun b => a.2 + b) d' d) :
    QC p k n g (fun z => f (a + z)) s' d' A := by
  refine ⟨h.nonneg, h.smooth.comp (contDiff_const.add contDiff_id), fun l hl b hb => ?_⟩
  rw [gdirs_shift]
  exact (h.bound l hl _ (hd hb)).shift hs

/-- Localize to balls on the spatial Hölder scale. -/
theorem QC.glue (hV : 0 < p.V) (hs : ContDiff ℝ ∞ f) (ha : 0 ≤ A)
    (h : ∀ x ∈ s, QC p k n g f (s ∩ Metric.ball x p.V⁻¹) d A) :
    QC p k n g f s d (2 * A) := by
  refine ⟨by positivity, hs, fun l hl b hb => ?_⟩
  rw [mul_left_comm]
  exact HolderJetOn.glue (by norm_num) (by positivity)
    (fun x hx => (h x hx).bound l hl b hb)

/-! ## Least-price tests -/

theorem QC.priceTest : AbsorptionTest (QC p k n g f s d) where
  mono := QC.weaken
  of_gt h := {
    nonneg := (AbsorptionTest.bound 0).of_gt fun _ hr => (h _ hr).nonneg
    smooth := (h _ (lt_add_one _)).smooth
    bound l hl b hb := (HolderJetOn.priceTest.scale (by positivity)).of_gt
      fun _ hr => (h _ hr).bound l hl b hb
  }

variable {f : World → E} {w : Weight} {t : ℝ}

theorem Priced.priceTest (hw : Subrate w) : AbsorptionTest (Priced p k (w t) f) := by
  refine .all fun z => .all fun m => .all fun _ => ?_
  simp_rw [div_eq_mul_inv]
  exact HolderJetOn.priceTest.scaleRight
    (inv_nonneg.mpr (zero_le_one.trans (hw.one_le t z m)))

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
