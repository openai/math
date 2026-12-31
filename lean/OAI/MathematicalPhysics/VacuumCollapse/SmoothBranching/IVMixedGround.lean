module

public import OAI.MathematicalPhysics.VacuumCollapse.IVMixedTrial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareTube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeDetection

/-!
# Mixed derivatives in Banach gauges

Basic API for `Gauge.CdAt` and `mixG`. Such an input family can pass through
a `Gauge.SmoothNear` germ, yielding a regular family in the target gauge.
The jets themselves are raw elements; e.g. one can access them via
evaluation maps when working in function spaces.

No topology on the raw type is required. Proofs operate via the gauge space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

public section

section
namespace Gauge
open Filter Stabilization
open scoped Topology FastInstances

variable {α P Q E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
  {p : Gauge E} {q : Gauge F}
  {n d : ℕ} {f g : P → E} {x : P}
  {v : α → P} {s : Finset α}

/-! ## Space interface -/

lemma Strong.completeSpace (hp : p.Strong) : CompleteSpace hp.valid.Space :=
  hp.valid.completeSpace hp.complete

lemma ofNorm_strong [CompleteSpace P] : (ofNorm (E := P)).Strong :=
  ⟨ofNorm_valid, fun _ h => norm_le_zero_iff.mp h, complete_ofNorm_banach⟩

lemma Strong.prod (hp : p.Strong) (hq : q.Strong) : (p.prod q).Strong :=
  ⟨hp.valid.prod hq.valid, fun _ h => Prod.ext (hp.sep h.1) (hq.sep h.2),
   hp.valid.complete_prod hq.valid hp.complete hq.complete⟩

lemma Valid.val_up (hp : p.Valid) {y : E} (hy : p.mem y) : (hp.up y).val = y := by
  erw [up, dite_eq_left hy]
  rfl

lemma Valid.up_val (hp : p.Valid) (y : hp.Space) : hp.up y.val = y :=
  Valid.Space.ext (hp.val_up y.mem)

lemma Strong.mixG_eq (hp : p.Strong) :
    letI := hp.normed
    p.mixG v f x s = (mixD v (hp.valid.up ∘ f) x s).val := by
  rw [mixG, dite_eq_left hp]

lemma Strong.mixG_mem (hp : p.Strong) : p.mem (p.mixG v f x s) := by
  rw [hp.mixG_eq]
  exact Valid.Space.mem _

lemma Strong.up_mixG (hp : p.Strong) :
    letI := hp.normed
    hp.valid.up (p.mixG v f x s) = mixD v (hp.valid.up ∘ f) x s := by
  rw [hp.mixG_eq, hp.valid.up_val]

lemma mixG_congr (e : f =ᶠ[𝓝 x] g) :
    p.mixG v f x s = p.mixG v g x s := by
  by_cases hp : p.Strong
  · let := hp.normed
    rw [hp.mixG_eq, hp.mixG_eq, mixD_congr (e.fun_comp _)]
  · simp [mixG, hp]

lemma Strong.of_lift (hp : p.Strong) {u : P → hp.valid.Space}
    (h : letI := hp.normed; ContDiffAt ℝ n u x)
    (e : ∀ᶠ t in 𝓝 x, (u t).val = f t) : p.CdAt n f x := by
  let := hp.normed
  refine ⟨hp, e.mono fun t ht => ht ▸ (u t).mem, h.congr_of_eventuallyEq ?_⟩
  exact e.mono fun t ht => show hp.valid.up (f t) = _ from ht ▸ hp.valid.up_val _

lemma Strong.mixG_lift (hp : p.Strong) {u : P → hp.valid.Space}
    (e : ∀ᶠ t in 𝓝 x, (u t).val = f t) :
    letI := hp.normed
    p.mixG v f x s = (mixD v u x s).val := by
  let := hp.normed
  rw [hp.mixG_eq, mixD_congr (show hp.valid.up ∘ f =ᶠ[𝓝 x] u from
    e.mono fun t ht => show hp.valid.up (f t) = _ from ht ▸ hp.valid.up_val _)]

namespace CdAt

variable (hf : p.CdAt n f x)
include hf

lemma mem : p.mem (f x) := hf.around.self_of_nhds

lemma lifts : ∀ᶠ t in 𝓝 x, (hf.strong.valid.up (f t)).val = f t :=
  hf.around.mono fun _ => hf.strong.valid.val_up

lemma mixG_empty : p.mixG v f x ∅ = f x := by
  let := hf.strong.normed
  rw [hf.strong.mixG_eq, mixD_empty]
  exact hf.lifts.self_of_nhds

lemma tendsto : p.Tendsto f (𝓝 x) (f x) := by
  let := hf.strong.normed
  have h := (hf.strong.valid.tendsto_iff.mp hf.cd.continuousAt).around
  have h' := h.congr' hf.lifts
  rw [Function.comp_apply, hf.lifts.self_of_nhds] at h'
  exact tendsto_around_iff.mp h'

lemma of_le (hn : d ≤ n) : p.CdAt d f x := by
  let := hf.strong.normed
  exact ⟨hf.strong, hf.around, hf.cd.of_le (by exact_mod_cast hn)⟩

lemma congr (e : f =ᶠ[𝓝 x] g) : p.CdAt n g x :=
  hf.strong.of_lift hf.cd ((hf.lifts.and e).mono fun _ h => h.1.trans h.2)

lemma eventually : ∀ᶠ t in 𝓝 x, p.CdAt n f t := by
  let := hf.strong.normed
  filter_upwards [eventually_eventually_nhds.mpr hf.around, hf.cd.eventually (by simp)]
    with t ht ht'
  exact ⟨hf.strong, ht, ht'⟩

omit hf

lemma pre {i : Q → P} {y : Q} (hf : p.CdAt n f (i y)) (hi : ContDiffAt ℝ n i y) :
    p.CdAt n (fun t => f (i t)) y := by
  let := hf.strong.normed
  exact ⟨hf.strong, hi.continuousAt.eventually hf.around, hf.cd.comp _ hi⟩

lemma mixG_pre (L : Q →L[ℝ] P) {y : Q} {u : α → Q} (hf : p.CdAt n f (L y)) (hs : s.card ≤ n) :
    p.mixG u (fun t => f (L t)) y s = p.mixG (fun i => L (u i)) f (L y) s := by
  let := hf.strong.normed
  rw [hf.strong.mixG_eq, hf.strong.mixG_eq]
  exact congrArg _ (mixD_pre L (hf.of_le hs).cd u)

end CdAt

/-! ## Composition -/

lemma SmoothNear.cdAt (hf : ofNorm.SmoothNear p d f x) (hp : p.Strong) (hn : n < d) :
    p.CdAt n f x := by
  let := hp.normed
  let := hp.completeSpace
  have ha : ∀ᶠ t in ofNorm.around x, p.mem (f t) := hf.eventually.mono fun _ h => h.apply_mem
  refine ⟨hp, by rwa [around_ofNorm] at ha,
    ((hp.valid.smoothNear_tgt_iff ?_).mp hf).contDiffAt hn⟩
  exact ha.mono fun _ => hp.valid.val_up

variable {g' : E → F}

lemma SmoothNear.cd_up {y : E} (hg : p.SmoothNear q d g' y)
    (hp : p.Strong) (hq : q.Strong) (hn : n < d) :
    letI := hp.normed
    letI := hq.normed
    ContDiffAt ℝ n (fun u : hp.valid.Space => hq.valid.up (g' u.val)) (hp.valid.up y) := by
  let := hp.normed
  let := hq.normed
  have h : p.SmoothNear q d g' (hp.valid.up y).val := by rwa [hp.valid.val_up hg.mem]
  exact ((hp.valid.smoothNear_src_iff.mp h).cdAt hq hn).cd

lemma CdAt.through (hf : p.CdAt n f x) (hq : q.Strong)
    (hg : p.SmoothNear q d g' (f x)) (hn : n < d) :
    q.CdAt n (fun t => g' (f t)) x := by
  let := hf.strong.normed
  let := hq.normed
  refine ⟨hq, (hf.tendsto.around.eventually hg.eventually).mono fun _ h => h.apply_mem, ?_⟩
  have h := (hg.cd_up hf.strong hq hn).comp (g := fun u => hq.valid.up (g' u.val)) x hf.cd
  exact h.congr_of_eventuallyEq
    (hf.lifts.mono fun _ ht => congrArg (hq.valid.up <| g' ·) ht.symm)

/-! ## Bounded linear maps -/

private lemma toNormed (hp : p.Valid) (L : E →ₗ[ℝ] Q) (hm : (p.op ofNorm).mem L) :
    ∃ L' : hp.Space →L[ℝ] Q, ∀ y, L' y = L y.val := by
  obtain ⟨C, _, h⟩ := hm
  exact ⟨(L.comp hp.valₗ).mkContinuous C (fun y => h y.ball), fun _ => rfl⟩

lemma CdAt.contDiffAt_map (hf : p.CdAt n f x)
    (L : E →ₗ[ℝ] Q) (hm : (p.op ofNorm).mem L) :
    ContDiffAt ℝ n (fun t => L (f t)) x := by
  let := hf.strong.normed
  obtain ⟨L', hL⟩ := toNormed hf.strong.valid L hm
  exact (L'.contDiff.comp_contDiffAt x hf.cd).congr_of_eventuallyEq
    (hf.lifts.mono fun t ht => (congrArg L ht.symm).trans (hL _).symm)

lemma CdAt.mixD_map (hf : p.CdAt n f x)
    (L : E →ₗ[ℝ] Q) (hm : (p.op ofNorm).mem L) (hs : s.card ≤ n) :
    mixD v (fun t => L (f t)) x s = L (p.mixG v f x s) := by
  let := hf.strong.normed
  obtain ⟨L', hL⟩ := toNormed hf.strong.valid L hm
  rw [hf.strong.mixG_eq, ← hL, ← mixD_clm L' (hf.of_le hs).cd]
  exact mixD_congr (hf.lifts.mono fun _ ht => (congrArg L ht.symm).trans (hL _).symm)

/-- Restrict a bounded linear map to the gauge spaces. -/
lemma Valid.exists_lift_clmOn (hp : p.Valid) (hq : q.Valid)
    (L : E → F)
    (ha : ∀ ⦃x y⦄, p.mem x → p.mem y → L (x + y) = L x + L y)
    (hc : ∀ (c : ℝ) ⦃x⦄, p.mem x → L (c • x) = c • L x)
    (hm : (p.op q).mem L) :
    ∃ L' : hp.Space →L[ℝ] hq.Space, ∀ y, (L' y).val = L y.val := by
  obtain ⟨C, _, h⟩ := hm
  let M : hp.Space →ₗ[ℝ] hq.Space :=
    { toFun := fun y => ⟨L y.val, _, h y.ball⟩
      map_add' := fun y z => Valid.Space.ext (ha y.mem z.mem)
      map_smul' := fun c y => Valid.Space.ext (hc c y.mem) }
  exact ⟨M.mkContinuous C (fun y => Valid.Space.ball_iff.mp (h y.ball)), fun _ => rfl⟩

lemma CdAt.mapOn (hf : p.CdAt n f x) (hq : q.Strong)
    (L : E → F)
    (ha : ∀ ⦃x y⦄, p.mem x → p.mem y → L (x + y) = L x + L y)
    (hc : ∀ (c : ℝ) ⦃x⦄, p.mem x → L (c • x) = c • L x)
    (hm : (p.op q).mem L) :
    q.CdAt n (fun t => L (f t)) x := by
  let := hf.strong.normed
  let := hq.normed
  obtain ⟨L', hL⟩ := hf.strong.valid.exists_lift_clmOn hq.valid L ha hc hm
  exact hq.of_lift (L'.contDiff.comp_contDiffAt x hf.cd)
    (hf.lifts.mono fun _ ht => (hL _).trans (congrArg L ht))

lemma CdAt.mixG_mapOn (hf : p.CdAt n f x) (hq : q.Strong)
    (L : E → F)
    (ha : ∀ ⦃x y⦄, p.mem x → p.mem y → L (x + y) = L x + L y)
    (hc : ∀ (c : ℝ) ⦃x⦄, p.mem x → L (c • x) = c • L x)
    (hm : (p.op q).mem L) (hs : s.card ≤ n) :
    q.mixG v (fun t => L (f t)) x s = L (p.mixG v f x s) := by
  let := hf.strong.normed
  let := hq.normed
  obtain ⟨L', hL⟩ := hf.strong.valid.exists_lift_clmOn hq.valid L ha hc hm
  rw [hf.strong.mixG_eq, ← hL, ← mixD_clm L' (hf.of_le hs).cd]
  exact hq.mixG_lift (hf.lifts.mono fun _ ht => (hL _).trans (congrArg L ht))

/-- Restrict a bounded linear map to the gauge spaces. -/
lemma Valid.exists_lift_clm (hp : p.Valid) (hq : q.Valid)
    (L : E →ₗ[ℝ] F) (hm : (p.op q).mem L) :
    ∃ L' : hp.Space →L[ℝ] hq.Space, ∀ y, (L' y).val = L y.val :=
  hp.exists_lift_clmOn hq L (fun _ _ _ _ => L.map_add ..) (fun _ _ _ => L.map_smul ..) hm

lemma CdAt.map (hf : p.CdAt n f x) (hq : q.Strong)
    (L : E →ₗ[ℝ] F) (hm : (p.op q).mem L) :
    q.CdAt n (fun t => L (f t)) x :=
  hf.through hq (.linear hf.strong.valid hq.valid hf.mem L hm) (Nat.lt_succ_self n)

lemma CdAt.mixG_map (hf : p.CdAt n f x) (hq : q.Strong)
    (L : E →ₗ[ℝ] F) (hm : (p.op q).mem L) (hs : s.card ≤ n) :
    q.mixG v (fun t => L (f t)) x s = L (p.mixG v f x s) :=
  hf.mixG_mapOn hq L (fun _ _ _ _ => L.map_add ..) (fun _ _ _ => L.map_smul ..) hm hs

lemma CdAt.change {p' : Gauge E} (hf : p.CdAt n f x) (hp' : p'.Strong) (hm : (p.op p').mem id) :
    p'.CdAt n f x :=
  hf.map hp' .id hm

lemma CdAt.mixG_change {p' : Gauge E} (hf : p.CdAt n f x) (hp' : p'.Strong)
    (hm : (p.op p').mem id) (hs : s.card ≤ n) :
    p'.mixG v f x s = p.mixG v f x s :=
  hf.mixG_map hp' .id hm hs

omit [NormedSpace ℝ Q] in
private lemma op_id : ((ofNorm (E := Q)).op ofNorm).mem id :=
  ⟨1, zero_le_one, fun _ r h => (one_mul r).symm ▸ h⟩

lemma CdAt.contDiffAt {g : P → Q} (hg : ofNorm.CdAt n g x) : ContDiffAt ℝ n g x :=
  hg.contDiffAt_map .id op_id

lemma CdAt.mixG_ofNorm {g : P → Q} (hg : ofNorm.CdAt n g x) (hs : s.card ≤ n) :
    ofNorm.mixG v g x s = mixD v g x s := (hg.mixD_map .id op_id hs).symm

lemma cdAt_ofNorm [CompleteSpace Q] {g : P → Q} (hg : ContDiffAt ℝ n g x) :
    ofNorm.CdAt n g x := by
  have h : (ofNorm (E := Q)).Strong := ofNorm_strong
  let := h.normed
  let L : Q →ₗ[ℝ] h.valid.Space :=
    { toFun := fun x => ⟨x, ‖x‖, le_rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let M := L.mkContinuous 1 (fun _ => Valid.Space.ball_iff.mp (by rw [one_mul]; exact le_rfl))
  exact h.of_lift (M.contDiff.comp_contDiffAt x hg) (.of_forall fun _ => rfl)

/-! ## Elementary operations -/

lemma Strong.cdAt_const (hp : p.Strong) {c : E} (hc : p.mem c) : p.CdAt n (fun _ => c) x := by
  let := hp.normed
  exact ⟨hp, .of_forall (fun _ => hc), contDiffAt_const⟩

lemma mixG_const [Fintype α] (c : E) (hs : s.Nonempty) : p.mixG v (fun _ => c) x s = 0 := by
  by_cases hp : p.Strong
  · let := hp.normed
    rw [hp.mixG_eq]
    exact (congrArg Valid.Space.val (mixD_const_of_nonempty hs (hp.valid.up c))).trans rfl
  · simp [mixG, hp]

lemma Strong.cdAt_zero (hp : p.Strong) : p.CdAt n (fun _ => 0) x :=
  hp.cdAt_const hp.valid.zero_mem

namespace CdAt

lemma add (hf : p.CdAt n f x) (hg : p.CdAt n g x) :
    p.CdAt n (fun t => f t + g t) x := by
  let := hf.strong.normed
  exact hf.strong.of_lift (hf.cd.add hg.cd)
    ((hf.lifts.and hg.lifts).mono fun _ h => congrArg₂ (· + ·) h.1 h.2)

lemma mixG_add (hf : p.CdAt n f x) (hg : p.CdAt n g x) (hs : s.card ≤ n) :
    p.mixG v (fun t => f t + g t) x s = p.mixG v f x s + p.mixG v g x s := by
  let := hf.strong.normed
  rw [hf.strong.mixG_eq (f := f), hf.strong.mixG_eq (f := g), ← Valid.Space.val_add,
    ← mixD_add (hf.of_le hs).cd (hg.of_le hs).cd]
  exact hf.strong.mixG_lift ((hf.lifts.and hg.lifts).mono
    fun _ h => congrArg₂ (· + ·) h.1 h.2)

lemma smul {c : P → ℝ} (hf : p.CdAt n f x) (hc : ContDiffAt ℝ n c x) :
    p.CdAt n (fun t => c t • f t) x := by
  let := hf.strong.normed
  exact hf.strong.of_lift (hc.smul hf.cd)
    (hf.lifts.mono fun t h => congrArg (c t • ·) h)

lemma neg (hf : p.CdAt n f x) : p.CdAt n (fun t => -f t) x := by
  simpa using hf.smul (c := fun _ => -1) contDiffAt_const

lemma sub (hf : p.CdAt n f x) (hg : p.CdAt n g x) :
    p.CdAt n (fun t => f t - g t) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mixG_const_smul (hf : p.CdAt n f x) (c : ℝ) (hs : s.card ≤ n) :
    p.mixG v (fun t => c • f t) x s = c • p.mixG v f x s := by
  let M : E →ₗ[ℝ] E := c • LinearMap.id
  have e (z : E) : M z = c • z := rfl
  simp only [← e]
  exact hf.mixG_map hf.strong M ⟨|c|, abs_nonneg _, fun _ _ h => hf.strong.valid.smul c h⟩ hs

lemma mixG_neg (hf : p.CdAt n f x) (hs : s.card ≤ n) :
    p.mixG v (fun t => -f t) x s = -p.mixG v f x s := by
  simpa using hf.mixG_const_smul (v := v) (-1) hs

lemma mixG_sub (hf : p.CdAt n f x) (hg : p.CdAt n g x) (hs : s.card ≤ n) :
    p.mixG v (fun t => f t - g t) x s = p.mixG v f x s - p.mixG v g x s := by
  simp only [sub_eq_add_neg, hf.mixG_add hg.neg hs, hg.mixG_neg hs]

end CdAt

lemma mixG_zero : p.mixG v (fun _ => 0) x s = 0 := by
  by_cases hp : p.Strong
  · simpa using hp.cdAt_zero.mixG_const_smul (v := v) (x := x) (s := s) 0 le_rfl
  · simp [mixG, hp]

variable {ι : Type*} {a : Finset ι} {k : ι → P → E}

lemma Strong.cdAt_sum (hp : p.Strong) (h : ∀ i ∈ a, p.CdAt n (k i) x) :
    p.CdAt n (fun t => ∑ i ∈ a, k i t) x := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa using hp.cdAt_zero
  | @insert i a hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simpa [hi] using h.1.add (ih h.2)

lemma Strong.mixG_sum (hp : p.Strong) (h : ∀ i ∈ a, p.CdAt n (k i) x) (hs : s.card ≤ n) :
    p.mixG v (fun t => ∑ i ∈ a, k i t) x s = ∑ i ∈ a, p.mixG v (k i) x s := by
  classical
  induction a using Finset.induction_on with
  | empty => simp [mixG_zero]
  | @insert i a hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi, h.1.mixG_add (hp.cdAt_sum h.2) hs, ih h.2]

/-! ## Products -/

variable {k' : P → F}

lemma CdAt.prodMk (hf : p.CdAt n f x) (hk : q.CdAt n k' x) :
    (p.prod q).CdAt n (fun t => (f t, k' t)) x := by
  have hp := hf.strong
  have hq := hk.strong
  have hr := hp.prod hq
  have h₁ := hf.map hr (LinearMap.inl ..) ⟨1, zero_le_one, fun _ r h =>
    (one_mul r).symm ▸ ⟨h, hq.valid.zero_of_nonneg (hp.valid.nonneg h)⟩⟩
  have h₂ := hk.map hr (LinearMap.inr ..) ⟨1, zero_le_one, fun _ r h =>
    (one_mul r).symm ▸ ⟨hp.valid.zero_of_nonneg (hq.valid.nonneg h), h⟩⟩
  exact (h₁.add h₂).congr (.of_forall fun _ => Prod.ext (add_zero _) (zero_add _))

lemma CdAt.mixG_prodMk (hf : p.CdAt n f x) (hk : q.CdAt n k' x) (hs : s.card ≤ n) :
    (p.prod q).mixG v (fun t => (f t, k' t)) x s = (p.mixG v f x s, q.mixG v k' x s) := by
  have h := hf.prodMk hk
  apply Prod.ext
  · simpa using (h.mixG_map (v := v) hf.strong (LinearMap.fst ..)
      ⟨1, zero_le_one, fun _ r h => (one_mul r).symm ▸ h.1⟩ hs).symm
  · simpa using (h.mixG_map (v := v) hk.strong (LinearMap.snd ..)
      ⟨1, zero_le_one, fun _ r h => (one_mul r).symm ▸ h.2⟩ hs).symm

end Gauge
end

/-!
## Through smooth gauge germs

Squarefree chain rule in Banach gauges, and polynomial Lipschitz
bounds for the coefficient maps.
-/

section
namespace Gauge
open Filter Stabilization
open scoped Topology FastInstances

variable {α P Q E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
  {p : Gauge E} {q : Gauge F}
  {n d : ℕ} {f g : P → E} {x : P}
  {v : α → P} {s : Finset α}

private def upCoef (hp : p.Strong) (hq : q.Strong) (Φ : E → F) (z : E) (k : ℕ) :
    hp.valid.Space [×k]→L[ℝ] hq.valid.Space :=
  letI := hp.normed
  letI := hq.normed
  coefD (fun u => hq.valid.up (Φ u.val)) (hp.valid.up z) k

open scoped Classical in
/-- `coefD` in gauges via lifting. For arguments in the source gauge only. -/
def coefG (p : Gauge E) (q : Gauge F) (Φ : E → F) (z : E) (k : ℕ) (u : Fin k → E) : F :=
  if h : p.Strong ∧ q.Strong then
    (upCoef h.1 h.2 Φ z k (fun i => h.1.valid.up (u i))).val
  else 0

open scoped Classical in
/-- Constant for polynomial Lipschitz estimates of the coefficient map on gauge balls. -/
def coefCost (p : Gauge E) (q : Gauge F) (Φ : E → F) (z : E) (k : ℕ) : ℝ :=
  if h : p.Strong ∧ q.Strong then ‖upCoef h.1 h.2 Φ z k‖ * k else 0

variable {Φ : E → F} {k : ℕ} {z : E}

private lemma coefG_eq (hp : p.Strong) (hq : q.Strong) (u : Fin k → E) :
    p.coefG q Φ z k u = (upCoef hp hq Φ z k (fun i => hp.valid.up (u i))).val := by
  rw [coefG, dite_eq_left (And.intro hp hq)]

lemma Strong.coefG_zero (hp : p.Strong) (hq : q.Strong) (hk : 1 ≤ k) :
    p.coefG q Φ z k (fun _ => 0) = 0 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have e : (fun _ : Fin k => hp.valid.up 0) = 0 := funext fun _ => hp.valid.up_val 0
  rw [coefG_eq hp hq, e, ContinuousMultilinearMap.map_zero]
  rfl

open Finset

private lemma norm_le_sum (hp : p.Strong) (u : Fin k → hp.valid.Space) {a : Fin k → E}
    (e : ∀ i, (u i).val = a i) : ‖u‖ ≤ ∑ i, p.norm (a i) := by
  have hn i (_ : i ∈ univ) : 0 ≤ p.norm (a i) := hp.valid.norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (sum_nonneg hn)).mpr fun i => ?_
  rw [Valid.Space.norm_eq, e]
  exact single_le_sum hn (mem_univ i)

lemma Strong.coefG_lip (hp : p.Strong) (hq : q.Strong) (Φ : E → F) (z : E)
    {a b : Fin k → E} (ha : ∀ i, p.mem (a i)) (hb : ∀ i, p.mem (b i)) :
    q (p.coefG q Φ z k a - p.coefG q Φ z k b)
      (p.coefCost q Φ z k * (∑ i, p.norm (a i) + ∑ i, p.norm (b i)) ^ (k-1) *
        ∑ i, p.norm (a i - b i)) := by
  let u := hp.valid.up ∘ a
  let v := hp.valid.up ∘ b
  have eu i : (u i).val = a i := hp.valid.val_up (ha i)
  have ev i : (v i).val = b i := hp.valid.val_up (hb i)
  have hu := norm_le_sum hp u eu
  have hv := norm_le_sum hp v ev
  have hs := max_le
    (le_add_of_le_of_nonneg hu ((norm_nonneg v).trans hv))
    (le_add_of_nonneg_of_le ((norm_nonneg u).trans hu) hv)
  have hd := norm_le_sum hp (u - v) (a := fun i => a i - b i)
    (fun i => congrArg₂ (· - ·) (eu i) (ev i))
  rw [coefG_eq hp hq, coefG_eq hp hq, ← Valid.Space.val_sub, Valid.Space.ball_iff,
    coefCost, dite_eq_left (And.intro hp hq)]
  have h := (upCoef hp hq Φ z k).norm_image_sub_le u v
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  have hc := mul_nonneg (norm_nonneg (upCoef hp hq Φ z k)) (Nat.cast_nonneg (α := ℝ) k)
  have hs0 := (norm_nonneg u).trans (le_max_left ‖u‖ ‖v‖)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs _) hc) hd (norm_nonneg _)
    (mul_nonneg hc (pow_nonneg (hs0.trans hs) _))

variable [Fintype α]

lemma CdAt.mixG_through (hf : p.CdAt n f x) (hq : q.Strong)
    (hΦ : p.SmoothNear q d Φ (f x)) (hn : n < d) (hs : s.card ≤ n) (hs' : s.Nonempty) :
    q.mixG v (fun t => Φ (f t)) x s =
      ∑ k ∈ Icc 1 s.card, ∑ b ∈ Cc.parts s k,
        p.coefG q Φ (f x) k (fun i => p.mixG v f x (b i)) := by
  have hp := hf.strong
  let := hp.normed
  let := hq.normed
  let u := hp.valid.up ∘ f
  let Ψ (y : hp.valid.Space) := hq.valid.up (Φ y.val)
  have hΨ : ContDiffAt ℝ s.card Ψ (u x) := hΦ.cd_up hp hq (hs.trans_lt hn)
  rw [hq.mixG_eq, Function.comp_def, mixD_congr (f' := fun t => Ψ (u t)) (hf.lifts.mono fun _ h =>
    congrArg (fun y => hq.valid.up (Φ y)) h.symm)]
  change hq.valid.valₗ (mixD v _ x s) = _
  rw [mixD_comp (f := u) (hf.of_le hs).cd hΨ hs']
  simp only [map_sum, coefG_eq hp hq, hp.up_mixG]
  rfl

/-- The output squarefree jet depends only on the input squarefree jet,
even across different parameter spaces. -/
lemma CdAt.mixG_through_congr (hf : p.CdAt n f x)
    {w : α → Q} {g : Q → E} {y : Q} (hg : p.CdAt n g y) (hq : q.Strong)
    (hΦ : p.SmoothNear q d Φ (f x)) (hn : n < d) (hs : s.card ≤ n)
    (e : ∀ t ⊆ s, p.mixG v f x t = p.mixG w g y t) :
    q.mixG v (fun t => Φ (f t)) x s = q.mixG w (fun t => Φ (g t)) y s := by
  have e0 := e _ (empty_subset _)
  rw [hf.mixG_empty, hg.mixG_empty] at e0
  have hΦ' : p.SmoothNear q d Φ (g y) := e0 ▸ hΦ
  rcases s.eq_empty_or_nonempty with rfl | h
  · rw [(hf.through hq hΦ hn).mixG_empty, (hg.through hq hΦ' hn).mixG_empty, e0]
  rw [hf.mixG_through hq hΦ hn hs h, hg.mixG_through hq hΦ' hn hs h, e0]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ hb =>
    congrArg _ (funext fun i => e _ ((Cc.mem_parts.mp hb).subset i))

/-- Identify a difference of first-order contributions by testing on a line. -/
lemma SmoothNear.coefG_sub (h : p.SmoothNear q d Φ z)
    (hp : p.Strong) (hq : q.Strong) (hd : 1 < d)
    {a b : E} (ha : p.mem a) (hb : p.mem b) {v : F}
    (e : ∀ t : ℝ, Φ (z + t • (a - b)) = t • v) :
    p.coefG q Φ z 1 (fun _ => a) - p.coefG q Φ z 1 (fun _ => b) = v := by
  let := hp.normed
  let := hq.normed
  rw [coefG_eq hp hq, coefG_eq hp hq, upCoef, coefD_one, coefD_one,
    ← Valid.Space.val_sub, ← map_sub]
  let x := hp.valid.up z
  let y := hp.valid.up a - hp.valid.up b
  have hx : x.val = z := hp.valid.val_up h.mem
  have hy : y.val = a - b := congrArg₂ (· - ·) (hp.valid.val_up ha) (hp.valid.val_up hb)
  have hu := h
  rw [← hx] at hu
  have c := (hp.valid.smoothNear_src_iff.mp hu).cdAt hq hd
  have t := hq.valid.tendsto_iff.mp
    ((c.cd.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt y).tendsto_slope_zero
  refine Eq.symm (sub_eq_zero.mp (hq.sep ?_))
  have e0 : Φ z = 0 := by simpa using e 0
  have ht : Filter.Tendsto (fun r : ℝ => x + r • y) (𝓝[≠] 0) (𝓝 x) := by
    have hc : Continuous (fun r : ℝ => x + r • y) := by fun_prop
    exact Filter.Tendsto.mono_left (by simpa using hc.tendsto 0) nhdsWithin_le_nhds
  refine hq.valid.closed fun ε hε => ?_
  obtain ⟨r, hq, he, hr⟩ := ((t ε hε).and ((ht.eventually c.lifts).and self_mem_nhdsWithin)).exists
  beta_reduce at hq
  rw [Valid.Space.val_smul, Valid.Space.val_sub, Function.comp_apply,
    Function.comp_apply, he, c.lifts.self_of_nhds, Valid.Space.val_add,
    Valid.Space.val_smul, hx, hy, e, e0, sub_zero, inv_smul_smul₀ hr] at hq
  exact hq

end Gauge
end

/-!
## Ground field jets

Both `Iso` on the full domain and `Cyclic` are Banach gauges.
Their mixed derivatives agree with pointwise mixed derivatives.
-/

open Set Filter Stabilization
open scoped Topology FastInstances

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : ℝ} {k j : ℕ}

namespace Ground

lemma Iso_strong [CompleteSpace E] : (Iso (E := E) k univ).Strong where
  valid := Iso_valid
  sep := fun _ h => funext fun t => funext fun z =>
    norm_le_zero_iff.mp (Iso_eval h (mem_univ t) z)
  complete := by
    let q : Gauge (V 4 → E) := Gauge.ofNorm.cube k {z | z 0 ∈ (univ : Set ℝ)}
    have hq : q.Complete := Gauge.ofNorm_valid.cube_complete Gauge.ofNorm_strong.complete
    intro u hu hc
    obtain ⟨v, hv, h⟩ := hq (fun n => (u n).uncurry) hu hc
    obtain ⟨w, rfl⟩ : ∃ w : Ground E, w.uncurry = v := ⟨curry v, uncurry_curry v⟩
    exact ⟨w, hv, h⟩

lemma cyclic_strong [CompleteSpace E] : (Cyclic (E := E) P k).Strong where
  valid := cyclic_valid
  sep := fun _ h => Iso_strong.sep h.2
  complete := by
    intro u hu hc
    obtain ⟨w, hw, h⟩ := (Iso_strong (k := k)).complete u
      (fun n => (cyclic_mem.mp (hu n)).2.2)
      (fun ε hε => (hc ε hε).imp fun _ hh i hi j hj => (hh i hi j hj).2)
    have ht t z : Tendsto (fun i => u i t z) atTop (𝓝 (w t z)) := by
      rw [← Gauge.around_ofNorm, Gauge.tendsto_around_iff]
      exact fun ε hε => (h ε hε).mono fun _ hi => Iso_eval hi (mem_univ t) z
    have inherit_eq {t z t' z'} (e : ∀ i, u i t z = u i t' z') : w t z = w t' z' :=
      tendsto_nhds_unique ((ht t z).congr' (.of_forall e)) (ht t' z')
    have hm : (Cyclic P k).mem w :=
      cyclic_mem.mpr
        ⟨fun _ ht _ _ => inherit_eq fun i => (cyclic_mem.mp (hu i)).1 _ ht _ _,
          fun t => funext fun z => inherit_eq fun i => congrFun ((cyclic_mem.mp (hu i)).2.1 t) z,
          hw⟩
    refine ⟨w, hm, fun ε hε => (h ε hε).mono fun i hi => ?_⟩
    obtain ⟨_, h'⟩ := cyclic_valid.sub_mem (hu i) hm
    exact ⟨h'.1, hi⟩

omit [NormedSpace ℝ E] in
lemma cyclic_op_Iso (hj : j ≤ k) :
    ((Cyclic (E := E) P k).op (Iso j univ)).mem id :=
  ⟨1, zero_le_one, fun _ r h => (one_mul r).symm ▸ Iso_of_le h.2 hj⟩

private def atPoint (t : ℝ) (z : V 3) : Ground E →ₗ[ℝ] E :=
  { toFun := fun u => u t z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private lemma eval_Iso (t : ℝ) (z : V 3) :
    ((Iso (E := E) k univ).op Gauge.ofNorm).mem (atPoint t z) :=
  ⟨1, zero_le_one, fun _ r h => (one_mul r).symm ▸ Iso_eval h (mem_univ t) z⟩

private lemma eval_cyclic (t : ℝ) (z : V 3) :
    ((Cyclic (E := E) P k).op Gauge.ofNorm).mem (atPoint t z) :=
  ⟨1, zero_le_one, fun _ r h => (one_mul r).symm ▸ Iso_eval h.2 (mem_univ t) z⟩

end Ground

open Ground
namespace Gauge.CdAt

variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {v : α → X} {s : Finset α} {f : X → Ground E} {x : X} {n : ℕ}

lemma Iso_contDiffAt (hf : (Iso k univ).CdAt n f x) (t : ℝ) (z : V 3) :
    ContDiffAt ℝ n (fun a => f a t z) x :=
  hf.contDiffAt_map _ (eval_Iso t z)

lemma cyclic_contDiffAt (hf : (Cyclic P k).CdAt n f x) (t : ℝ) (z : V 3) :
    ContDiffAt ℝ n (fun a => f a t z) x :=
  hf.contDiffAt_map _ (eval_cyclic t z)

lemma Iso_mixG (hf : (Iso k univ).CdAt n f x) (hs : s.card ≤ n) :
    (Iso k univ).mixG v f x s = mixMap₂ v f x s := by
  funext t z
  exact (hf.mixD_map (v := v) _ (eval_Iso t z) hs).symm

lemma cyclic_mixG (hf : (Cyclic P k).CdAt n f x) (hs : s.card ≤ n) :
    (Cyclic P k).mixG v f x s = mixMap₂ v f x s := by
  funext t z
  exact (hf.mixD_map (v := v) _ (eval_cyclic t z) hs).symm

variable [CompleteSpace E]

lemma Iso_weaken (hf : (Iso k univ).CdAt n f x) (hj : j ≤ k) :
    (Iso j univ).CdAt n f x :=
  hf.change Iso_strong ⟨1, zero_le_one, fun _ r h => (one_mul r).symm ▸ Iso_of_le h hj⟩

lemma cyclic_weaken (hf : (Cyclic P k).CdAt n f x) (hj : j ≤ k) :
    (Cyclic P j).CdAt n f x :=
  hf.change cyclic_strong ⟨1, zero_le_one, fun _ r h => (one_mul r).symm ▸ cyclic_of_le h hj⟩

lemma cyclic_Iso (hf : (Cyclic P k).CdAt n f x) (hj : j ≤ k) :
    (Iso j univ).CdAt n f x :=
  hf.change Iso_strong (cyclic_op_Iso hj)

end Gauge.CdAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
