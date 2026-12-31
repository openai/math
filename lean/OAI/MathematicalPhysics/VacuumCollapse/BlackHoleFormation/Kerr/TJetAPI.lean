module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastCLM
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Families of compared jets

This is accounting for finite-order estimates, including Lipschitz
comparisons. As usual in these estimates one works at a single test jet at a
time. There can be several labels (typically a reference and two objects
close to it, all three to be compared); centers as well as functions can
depend on the label. The cost for comparisons can depend on both labels;
we typically work with infinitesimal costs.
We introduce `TVal`, `FJet` (single order), and `TJet` (multiple orders);
also `Ribbon`, which additionally tracks some full derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Filter Set
open scoped Topology ContDiff
open SmoothBranching.Ultra SmoothBranching.Ultra.Budget
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM

variable {ι E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Size `O(w)` and pairwise differences `O(d i j * w)`. -/
structure TVal (d : Hy (ι → ι → ℝ)) (w : Hy ℝ) (a : Hy (ι → E)) : Prop where
  val : ∀ i, ‖a i‖ ≲ w
  diff : ∀ i j, ‖a i - a j‖ ≲ d i j * w

/-- Bounds on jets and their pairwise differences at given centers. -/
structure FJet (d : Hy (ι → ι → ℝ)) (k : ℕ) (w : Hy ℝ)
    (f : Hy (ι → E → F)) (z : Hy (ι → E)) : Prop where
  each : ∀ i, JetAt base k w (f i) (z i)
  diff : ∀ i j, JetAt base k (d i j * w) (fun v => f i (z i + v) - f j (z j + v)) 0

/-- Resources for a comparison. The orders of jets always include
order zero. Often one can work with all (standard) orders. -/
structure Rate (ι : Type) where
  orders : Set ℕ
  zero : 0 ∈ orders
  d : Hy (ι → ι → ℝ)
  tiny : ∀ i j, d i j ≺ 1

def Rate.Full (ρ : Rate ι) : Prop := ∀ k, k ∈ ρ.orders

/-- The second rate may be used where comparison costs of the first
rate are afforded. No comparison of orders here: used when the first
rate allows all orders. -/
def Rate.Allows (ρ σ : Rate ι) : Prop := ∀ i j, ρ.d i j ≲ σ.d i j

/-- As `FJet`, for orders in a set. Also requires smooth jets. -/
structure TJet (ρ : Rate ι) (w : Hy ℝ) (f : Hy (ι → E → F)) (z : Hy (ι → E)) : Prop where
  cd : ∀ i, Ev (ContDiffAt ℝ ∞ (f i) (z i))
  finite : ∀ ⦃k⦄, k ∈ ρ.orders → FJet ρ.d k w f z

/-!
## Compared jets: elementary operations
-/

section

variable {d : Hy (ι → ι → ℝ)} {j k : ℕ} {a b : Hy ℝ}
  {f g : Hy (ι → E → F)} {z z' : Hy (ι → E)}

namespace TVal
omit [NormedSpace ℝ F]

variable {v : Hy (ι → F)}

theorem mono (h : TVal d a v) (hab : a ≲ b) : TVal d b v :=
  ⟨fun i => (h.val i).trans hab, fun i j => (h.diff i j).trans (.mul .rfl hab)⟩

theorem diff_one (h : TVal d 1 v) (i j : ι) : ‖v i - v j‖ ≲ d i j := by
  simpa only [mul_one] using h.diff i j

theorem same {c : Hy F} (hc : ‖c‖ ≲ a) : TVal d a (fun _ => c) :=
  ⟨fun _ => hc, fun _ _ => by simp only [sub_self, norm_zero]; exact .zero⟩

theorem const (c : F) : TVal d 1 (fun _ => c) := same (.const _)

theorem zero : TVal d a (fun _ => (0 : F)) := same (by simp only [norm_zero]; exact .zero)

end TVal

namespace FJet

theorem mono (h : FJet d k a f z) (hab : a ≲ b) : FJet d k b f z :=
  have hab := bound_base.mpr hab
  ⟨fun i => (h.each i).mono hab, fun i j => (h.diff i j).mono (.mul .rfl hab)⟩

theorem of_le (h : FJet d k a f z) (hj : j ≤ k) : FJet d j a f z :=
  ⟨fun i => (h.each i).of_le (.of_forall hj), fun i l => (h.diff i l).of_le (.of_forall hj)⟩

theorem weaken {D : Hy (ι → ι → ℝ)} (h : FJet d k a f z)
    (hr : ∀ i j, d i j ≲ D i j) : FJet D k a f z :=
  ⟨h.each, fun i j => (h.diff _ _).mono (.mul (bound_base.mpr (hr i j)) .rfl)⟩

theorem congr (h : FJet d k a f z) (he : ∀ i, Ev (g i =ᶠ[𝓝 (z i)] f i)) :
    FJet d k a g z := by
  have hc (p : E) : Tendsto (fun v => p + v) (𝓝 0) (𝓝 p) := by
    simpa only [add_zero] using tendsto_const_nhds (x := p) |>.add
      (show Tendsto (fun v : E => v) (𝓝 0) (𝓝 0) from tendsto_id)
  refine ⟨fun i => (h.each i).congr (he i), fun i j => (h.diff i j).congr ?_⟩
  filter_upwards [he i, he j] with _ hi hj
  exact (hi.comp_tendsto (hc _)).sub (hj.comp_tendsto (hc _))

theorem congr_point (h : FJet d k a f z) (he : ∀ i, Ev (z i = z' i)) :
    FJet d k a f z' := by
  refine ⟨fun i => (h.each i).congr_point (he i), fun i j => (h.diff i j).congr ?_⟩
  filter_upwards [he i, he j] with _ hi hj
  rw [hi, hj]

theorem cd (h : FJet d k a f z) (i : ι) : Ev (ContDiffAt ℝ k (f i) (z i)) :=
  (h.each i).cd

theorem val (h : FJet d k a f z) : TVal d a (fun i => f i (z i)) :=
  ⟨fun i => bound_base.mp (h.each i).val, fun i j => by
    simpa only [add_zero, bound_base] using (h.diff i j).val⟩

theorem sub_jet {y : Hy E} (h : FJet d k a f (fun _ => y)) (i j : ι) :
    JetAt base k (d i j * a) (fun u => f i u - f j u) y :=
  .of_at_origin (h.diff i j)

theorem mk_same {y : Hy E} (hf : ∀ i, JetAt base k a (f i) y)
    (hd : ∀ i j, JetAt base k (d i j * a) (fun u => f i u - f j u) y) :
    FJet d k a f (fun _ => y) :=
  ⟨hf, fun i j => (hd i j).at_origin⟩

theorem of_pair (h : ∀ i j, PairAt base k (d i j) (f i) (f j) (z i) (z j)) :
    FJet d k 1 f z :=
  ⟨fun i => (h i i).left, fun i j => by simpa only [mul_one] using (h i j).diff⟩

theorem of_zero (hc : ∀ i, Ev (ContDiffAt ℝ 0 (f i) (z i)))
    (hv : TVal d a (fun i => f i (z i))) : FJet d 0 a f z := by
  have hj (i : ι) := JetAt.of_order_zero (hc i) (bound_base.mpr (hv.val i))
  exact ⟨hj, fun i j => .of_order_zero
    (by simpa using ((hj i).at_origin.sub (hj j).at_origin).cd)
    (by simpa only [add_zero, bound_base] using hv.diff i j)⟩

theorem const {c : Hy (ι → F)} (hc : TVal d a c) :
    FJet d k a (fun i _ => c i) z :=
  ⟨fun i => .const (bound_base.mpr (hc.val i)), fun i j => .const (bound_base.mpr (hc.diff i j))⟩

protected theorem id (hz : TVal d 1 z) : FJet d k 1 (fun _ => id) z :=
  of_pair fun i j => .id (bound_base.mpr (hz.val i)) (bound_base.mpr (hz.val j))
    (bound_base.mpr (hz.diff_one i j))

theorem map (L : F →L[ℝ] G) (hf : FJet d k a f z) :
    FJet d k a (fun i y => L (f i y)) z :=
  ⟨fun i => (hf.each i).map L,
    fun i j => by simpa only [map_sub] using (hf.diff i j).map L⟩

theorem add (hf : FJet d k a f z) (hg : FJet d k a g z) :
    FJet d k a (fun i y => f i y + g i y) z :=
  ⟨fun i => (hf.each i).add (hg.each i), fun i j =>
    ((hf.diff i j).add (hg.diff i j)).congr
      (.of_forall (Eventually.of_forall fun _ => add_sub_add_comm ..))⟩

theorem bilinear (L : F →L[ℝ] G →L[ℝ] H) {g : Hy (ι → E → G)}
    (hf : FJet d k a f z) (hg : FJet d k b g z) :
    FJet d k (a*b) (fun i y => L (f i y) (g i y)) z := by
  refine ⟨fun i => (hf.each i).bilinear L (hg.each i) (.const _), fun i j => ?_⟩
  have h₁ := (hf.diff i j).bilinear L (hg.each i).at_origin (.const _)
  have h₂ := (hf.each j).at_origin.bilinear L (hg.diff i j) (.const _)
  simp only [mul_assoc] at h₁
  have hb : a * (d i j * b) ≲[base] d i j * (a * b) :=
    .of_ev_eq (.of_forall (mul_left_comm ..))
  simpa only [map_sub, sub_apply, sub_add_sub_cancel] using h₁.add (h₂.mono hb)

theorem clm_comp {f : Hy (ι → E → G →L[ℝ] H)} {g : Hy (ι → E → F →L[ℝ] G)}
    (hf : FJet d k a f z) (hg : FJet d k b g z) :
    FJet d k (a*b) (fun i y => (f i y).comp (g i y)) z :=
  hf.bilinear (ContinuousLinearMap.compL ℝ F G H) hg

theorem of_mul_one (hf : FJet d k (a*1) f z) : FJet d k a f z := by
  simpa only [mul_one] using hf

end FJet

namespace TVal

theorem lift {c : Hy (ι → F)} (hc : TVal d a c) :
    FJet d 0 a (fun i (_ : ℝ) => c i) (fun _ => 0) :=
  .const hc

variable {f g : Hy (ι → F)}

theorem map (L : F →L[ℝ] G) (hf : TVal d a f) :
    TVal d a (fun i => L (f i)) :=
  (hf.lift.map L).val

theorem add (hf : TVal d a f) (hg : TVal d a g) :
    TVal d a (fun i => f i + g i) :=
  (hf.lift.add hg.lift).val

theorem sum {σ : Type} {s : Finset σ} {f : Hy (σ → ι → F)}
    (hf : ∀ l ∈ s, TVal d a (f l)) :
    TVal d a (fun i => ∑ l ∈ s, f l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert l s hl ih =>
    simp only [Finset.sum_insert hl]
    exact (hf l (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

section Pi
variable {σ : Type} [Fintype σ] {W : σ → Type}
  [∀ l, NormedAddCommGroup (W l)] [∀ l, NormedSpace ℝ (W l)]
  {f : Hy (ι → ∀ l, W l)}

theorem apply (hf : TVal d a f) (l : σ) :
    TVal d a (fun i => f i l) :=
  hf.map (.proj l)

theorem pi (hf : ∀ l, TVal d a (fun i => f i l)) :
    TVal d a f := by
  classical
  have h := sum (s := Finset.univ) (f := fun l i => Pi.single l (f i l))
    (fun l _ => (hf l).map (.single ℝ W l))
  simpa only [Finset.univ_sum_single] using h

end Pi

end TVal

end

/-!
## Compared jets: derivatives and composition
-/

section

variable {d : Hy (ι → ι → ℝ)} {j k : ℕ} {a : Hy ℝ}
  {f : Hy (ι → E → F)} {z : Hy (ι → E)}

namespace FJet
open SmoothBranching

lemma diff_has_deriv {f' : Hy (ι → E → E →L[ℝ] F)}
    (hd : ∀ i, Ev (∀ᶠ y in 𝓝 (z i), HasFDerivAt (f i) (f' i y) y)) (i j : ι) :
    Ev (∀ᶠ v in 𝓝 0, HasFDerivAt (fun w => f i (z i+w) - f j (z j+w))
      (f' i (z i+v) - f' j (z j+v)) v) := by
  have aux (l : ι) : Ev (∀ᶠ v in 𝓝 0, HasFDerivAt (fun w => f l (z l+w))
      (f' l (z l+v)) v) := by
    filter_upwards [hd l] with _ hl
    have ht : Tendsto (fun v => z l+v) (𝓝 0) (𝓝 (z l)) := by
      simpa only [ContinuousAt, add_zero] using show ContinuousAt (fun v => z l+v) 0 from
        continuousAt_const.add continuousAt_id
    filter_upwards [ht.eventually hl] with v hv
    exact HasFDerivAt.comp v hv ((hasFDerivAt_id v).const_add (z l))
  filter_upwards [aux i, aux j] with _ hi hj
  exact (hi.and hj).mono fun _ h => h.1.sub h.2

theorem of_hasFDerivAt {f' : Hy (ι → E → E →L[ℝ] F)}
    (hv : TVal d a (fun i => f i (z i))) (hf' : FJet d k a f' z)
    (hd : ∀ i, Ev (∀ᶠ y in 𝓝 (z i), HasFDerivAt (f i) (f' i y) y)) :
    FJet d (k+1) a f z :=
  ⟨fun i => .of_hasFDerivAt (hf'.each i) (bound_base.mpr (hv.val i)) (hd i), fun i j =>
    .of_hasFDerivAt (hf'.diff i j) (by simpa only [add_zero, bound_base] using hv.diff i j)
      (diff_has_deriv hd i j)⟩

theorem has_deriv (h : FJet d (k+1) a f z) (i : ι) :
    Ev (∀ᶠ y in 𝓝 (z i), HasFDerivAt (f i) (fderiv ℝ (f i) y) y) :=
  (h.cd i).mono fun hc => (hc.eventually (by simp)).mono fun _ hy =>
    (hy.differentiableAt (by simp)).hasFDerivAt

protected theorem fderiv (h : FJet d (k+1) a f z) :
    FJet d k a (fun i => fderiv ℝ (f i)) z :=
  ⟨fun i => (h.each i).fderiv, fun i j => (h.diff i j).fderiv.congr
    ((diff_has_deriv h.has_deriv i j).mono fun h => h.mono fun _ hv => hv.fderiv.symm)⟩

private theorem iter_eq (hf : ∀ i, Ev (ContDiffAt ℝ k (f i) (z i))) (hj : j ≤ k) (i l : ι) :
    Ev (iteratedFDeriv ℝ j (fun v => f i (z i+v) - f l (z l+v)) 0 =
        iteratedFDeriv ℝ j (f i) (z i) - iteratedFDeriv ℝ j (f l) (z l)) := by
  have hh (i : ι) : Ev (ContDiffAt ℝ j (fun v => f i (z i+v)) 0) := by
    filter_upwards [hf i] with _ hi
    exact ContDiffAt.comp 0 (by simpa using hi.of_le (show (j:ℕ∞ω) ≤ k by exact_mod_cast hj))
      (contDiffAt_const.add contDiffAt_id)
  filter_upwards [hh i, hh l] with _ hi hl
  exact (iteratedFDeriv_sub_apply hi hl).trans (by
    rw [iteratedFDeriv_comp_add_left, iteratedFDeriv_comp_add_left, add_zero, add_zero])

theorem iter (h : FJet d k a f z) (hj : j ≤ k) :
    TVal d a (fun i => iteratedFDeriv ℝ j (f i) (z i)) :=
  ⟨fun i => bound_base.mp ((h.each i).iter (.of_forall hj)), fun i l => bound_base.mp <|
    .trans (.of_ev_eq ((iter_eq h.cd hj i l).mono fun he => congrArg norm he.symm))
      ((h.diff i l).iter (.of_forall hj))⟩

private theorem of_iter_aux {y : Hy E} {q : Hy (E → F)}
    (hc : Ev (ContDiffAt ℝ k q y))
    (h : ∀ j ≤ k, ‖iteratedFDeriv ℝ j q y‖ ≲[base] a) : JetAt base k a q y := by
  refine ⟨hc, ?_⟩
  induction k with
  | zero =>
    simpa only [jnorm_zero, norm_iteratedFDeriv_zero] using h 0 le_rfl
  | succ k ih =>
    simp only [jnorm_succ]
    exact (ih (hc.mono fun hc => hc.of_le (by simp)) (fun j hj => h j (Nat.le_succ_of_le hj))).max
      (h _ le_rfl)

theorem of_iter (hc : ∀ i, Ev (ContDiffAt ℝ k (f i) (z i)))
    (h : ∀ j ≤ k, TVal d a (fun i => iteratedFDeriv ℝ j (f i) (z i))) :
    FJet d k a f z := by
  have hj (i : ι) := of_iter_aux (hc i) (fun j h' => bound_base.mpr ((h j h').val i))
  exact ⟨hj, fun i l => of_iter_aux ((hj i).at_origin.sub (hj l).at_origin).cd fun j h' =>
    .trans (.of_ev_eq ((iter_eq hc h' i l).mono (congrArg norm))) (bound_base.mpr ((h j h').diff i l))⟩

variable {q : Hy (ι → F → G)}

theorem comp (hq : FJet d k a q (fun i => f i (z i))) (hf : FJet d k 1 f z) :
    FJet d k a (fun i y => q i (f i y)) z := by
  induction k generalizing G with
  | zero =>
    refine of_zero (fun i => ?_) hq.val
    filter_upwards [hq.cd i, hf.cd i] with _ h1 h2
    simpa [Function.comp_def] using h1.comp (z i) h2
  | succ k ih =>
    refine of_hasFDerivAt hq.val
      ((ih hq.fderiv (hf.of_le (Nat.le_succ _))).clm_comp hf.fderiv).of_mul_one ?_
    intro i
    filter_upwards [hf.cd i, hq.has_deriv i, hf.has_deriv i] with _ hc h1 h2
    exact ((hc.continuousAt.eventually h1).and h2).mono fun y hy => hy.1.comp y hy.2

theorem of_near {q : E → F} {p : E} (hq : ContDiffAt ℝ (k+1) q p)
    (hz : TVal d 1 z) (hp : ∀ i, Near (𝓝 p) (z i)) :
    FJet d k 1 (fun _ => q) z :=
  of_pair fun i j => .of_near hq (hp i) (hp j) (bound_base.mpr (hz.diff_one i j))

end FJet

end

/-!
## Comparing smooth jets

API similar to `FJet`. Here estimates can track many orders at once
(typically all standard ones), the jets are smooth, and comparison
costs are infinitesimal. The last property is convenient when working
near standard points.
-/

section

variable {ρ : Rate ι} {a b : Hy ℝ}
  {f g : Hy (ι → E → F)} {z z' : Hy (ι → E)}

omit [NormedSpace ℝ F] in
lemma near_bound {x : Hy F} {a : F} (h : Near (𝓝 a) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C, _, h⟩ := h.bounded
  exact bound_one_iff.mpr ⟨C, h.mono fun [_] h => (abs_norm _).trans_le h.le⟩

omit [NormedSpace ℝ F] in
lemma exists_near_bound [ProperSpace F] {x : Hy F} (h : ‖x‖ ≲ 1) : ∃ a, Near (𝓝 a) x := by
  obtain ⟨C, h⟩ := bound_one_iff.mp h
  exact exists_near_of_norm_le (h.mono fun [_] h => (abs_norm _).symm.trans_le h)

lemma oftenDiff {f : E → F} {x : E} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
  ((h.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)).mono
    fun _ hz => hz.differentiableAt one_ne_zero

lemma smoothDer {f : E → F} {x : E} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  h.fderiv_right (by simp)

namespace Rate

theorem Allows.rfl : ρ.Allows ρ := fun _ _ => .rfl

omit [NormedSpace ℝ E] in
theorem near (ρ : Rate ι) {p : E} (h : TVal ρ.d 1 z) {i : ι} (hp : Near (𝓝 p) (z i))
    (j : ι) : Near (𝓝 p) (z j) := by
  apply hp.trans_dist
  rw [near_zero_iff]
  simp only [dist_eq_norm_sub]
  exact (h.diff_one i j).trans_strict (ρ.tiny i j)

omit [NormedSpace ℝ E] in
theorem exists_near (ρ : Rate ι) [ProperSpace E] (h : TVal ρ.d 1 z) :
    ∃ p, ∀ i, Near (𝓝 p) (z i) := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact ⟨0, isEmptyElim⟩
  · obtain ⟨p, hp⟩ := exists_near_bound (h.val i)
    exact ⟨p, ρ.near h hp⟩

end Rate

namespace TJet

theorem val (h : TJet ρ a f z) : TVal ρ.d a (fun i => f i (z i)) :=
  (h.finite ρ.zero).val

theorem near {p : F} (h : TJet ρ 1 f z) {i : ι} (hp : Near (𝓝 p) (f i (z i)))
    (j : ι) : Near (𝓝 p) (f j (z j)) :=
  ρ.near h.val hp j

theorem exists_near [ProperSpace F] (h : TJet ρ 1 f z) :
    ∃ p, ∀ i, Near (𝓝 p) (f i (z i)) :=
  ρ.exists_near h.val

theorem mono (h : TJet ρ a f z) (hab : a ≲ b) : TJet ρ b f z :=
  ⟨h.cd, fun _ hk => (h.finite hk).mono hab⟩

theorem congr (h : TJet ρ a f z) (he : ∀ i, Ev (g i =ᶠ[𝓝 (z i)] f i)) :
    TJet ρ a g z :=
  ⟨fun i => ((h.cd i).and (he i)).mono fun h => h.1.congr_of_eventuallyEq h.2,
    fun _ hk => (h.finite hk).congr he⟩

theorem congr' (h : TJet ρ a f z) (he : ∀ [UIdx] i y, g i y = f i y) : TJet ρ a g z :=
  h.congr fun i => .of_forall (Eventually.of_forall (he i))

theorem congr_point (h : TJet ρ a f z) (he : ∀ i, Ev (z i = z' i)) :
    TJet ρ a f z' :=
  ⟨fun i => ((h.cd i).and (he i)).mono fun h => h.2 ▸ h.1,
    fun _ hk => (h.finite hk).congr_point he⟩

theorem const {c : Hy (ι → F)} (hc : TVal ρ.d a c) :
    TJet ρ a (fun i _ => c i) z :=
  ⟨fun _ => .of_forall contDiffAt_const, fun _ _ => .const hc⟩

theorem fixed (c : F) : TJet ρ 1 (fun _ _ => c) z := const (.const c)

theorem zero : TJet ρ a (fun _ _ => (0 : F)) z := const .zero

protected theorem id (hz : TVal ρ.d 1 z) : TJet ρ 1 (fun _ => id) z :=
  ⟨fun _ => .of_forall contDiffAt_id, fun _ _ => .id hz⟩

theorem add (hf : TJet ρ a f z) (hg : TJet ρ a g z) :
    TJet ρ a (fun i y => f i y + g i y) z :=
  ⟨fun i => ((hf.cd i).and (hg.cd i)).mono fun h => h.1.add h.2,
    fun _ hk => (hf.finite hk).add (hg.finite hk)⟩

theorem map (L : F →L[ℝ] G) (hf : TJet ρ a f z) :
    TJet ρ a (fun i y => L (f i y)) z :=
  ⟨fun i => (hf.cd i).mono fun h => L.contDiff.comp_contDiffAt _ h,
    fun _ hk => (hf.finite hk).map L⟩

theorem bilinear (L : F →L[ℝ] G →L[ℝ] H) {g : Hy (ι → E → G)}
    (hf : TJet ρ a f z) (hg : TJet ρ b g z) :
    TJet ρ (a*b) (fun i y => L (f i y) (g i y)) z :=
  ⟨fun i => ((hf.cd i).and (hg.cd i)).mono fun h =>
      (L.contDiff.comp_contDiffAt _ h.1).clm_apply h.2,
    fun _ hk => (hf.finite hk).bilinear L (hg.finite hk)⟩

theorem neg (hf : TJet ρ a f z) :
    TJet ρ a (fun i y => -f i y) z :=
  hf.map (-(ContinuousLinearMap.id ℝ F))

theorem sub (hf : TJet ρ a f z) (hg : TJet ρ a g z) :
    TJet ρ a (fun i y => f i y - g i y) z := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {κ : Type} {s : Finset κ} {f : Hy (κ → ι → E → F)}
    (hf : ∀ l ∈ s, TJet ρ a (f l) z) :
    TJet ρ a (fun i y => ∑ l ∈ s, f l i y) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert l s hl ih =>
    simp only [Finset.sum_insert hl]
    exact (hf l (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem prodMk {g : Hy (ι → E → G)}
    (hf : TJet ρ a f z) (hg : TJet ρ a g z) :
    TJet ρ a (fun i y => (f i y, g i y)) z := by
  have h := (hf.map (.inl ℝ F G)).add (hg.map (.inr ℝ F G))
  simpa only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add] using h

theorem fst {f : Hy (ι → E → F × G)} (hf : TJet ρ a f z) :
    TJet ρ a (fun i y => (f i y).1) z :=
  hf.map (.fst ..)

theorem snd {f : Hy (ι → E → F × G)} (hf : TJet ρ a f z) :
    TJet ρ a (fun i y => (f i y).2) z :=
  hf.map (.snd ..)

section Pi
variable {κ : Type} [Fintype κ] {W : κ → Type}
  [∀ l, NormedAddCommGroup (W l)] [∀ l, NormedSpace ℝ (W l)]
  {f : Hy (ι → E → ∀ l, W l)}

theorem apply (hf : TJet ρ a f z) (l : κ) :
    TJet ρ a (fun i y => f i y l) z :=
  hf.map (.proj l)

end Pi

theorem smul {f : Hy (ι → E → ℝ)}
    (hf : TJet ρ a f z) (hg : TJet ρ b g z) :
    TJet ρ (a*b) (fun i y => f i y • g i y) z :=
  hf.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hg

theorem mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (ι → E → R)}
    (hf : TJet ρ a f z) (hg : TJet ρ b g z) :
    TJet ρ (a*b) (fun i y => f i y * g i y) z :=
  hf.bilinear (.mul ℝ R) hg

theorem clm_apply {f : Hy (ι → E → F →L[ℝ] G)}
    (hf : TJet ρ a f z) (hg : TJet ρ b g z) :
    TJet ρ (a*b) (fun i y => f i y (g i y)) z :=
  hf.bilinear (.id ..) hg

theorem of_mul_one (hf : TJet ρ (a*1) f z) : TJet ρ a f z := by
  simpa only [mul_one] using hf

theorem of_one_mul (hf : TJet ρ (1*a) f z) : TJet ρ a f z := by
  simpa only [one_mul] using hf

protected theorem fderiv (h : TJet ρ a f z) (hr : ρ.Full) :
    TJet ρ a (fun i => fderiv ℝ (f i)) z :=
  ⟨fun i => (h.cd i).mono smoothDer, fun _ _ => (h.finite (hr _)).fderiv⟩

variable {q : Hy (ι → F → G)}

theorem comp (hq : TJet ρ a q (fun i => f i (z i))) (hf : TJet ρ 1 f z) :
    TJet ρ a (fun i y => q i (f i y)) z :=
  ⟨fun i => ((hq.cd i).and (hf.cd i)).mono fun h => h.1.comp _ h.2,
    fun _ hk => (hq.finite hk).comp (hf.finite hk)⟩

theorem comp_left (hf : TJet ρ 1 f z) (hq : TJet ρ a q (fun i => f i (z i))) :
    TJet ρ a (fun i y => q i (f i y)) z :=
  hq.comp hf

theorem of_near {q : E → F} {p : E} (hz : TVal ρ.d 1 z) (hp : ∀ i, Near (𝓝 p) (z i))
    (hq : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ q y) :
    TJet ρ 1 (fun _ => q) z :=
  ⟨fun i => (hp i).ev hq, fun _ _ =>
    .of_near (hq.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)) hz hp⟩

theorem map_near' {q : F → G} {p : F} (hf : TJet ρ 1 f z)
    (hp : ∀ i, Near (𝓝 p) (f i (z i))) (hq : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ q y) :
    TJet ρ 1 (fun i y => q (f i y)) z :=
  hf.comp_left (of_near hf.val hp hq)

theorem map_near {q : F → G} {p : F} (hf : TJet ρ 1 f z)
    {i : ι} (hp : Near (𝓝 p) (f i (z i))) (hq : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ q y) :
    TJet ρ 1 (fun i y => q (f i y)) z :=
  hf.map_near' (hf.near hp) hq

theorem smooth [ProperSpace F] {q : F → G} (hf : TJet ρ 1 f z) (hq : ContDiff ℝ ∞ q) :
    TJet ρ 1 (fun i y => q (f i y)) z := by
  obtain ⟨_, hp⟩ := hf.exists_near
  exact hf.map_near' hp (Eventually.of_forall fun _ => hq.contDiffAt)

end TJet

end

end

/-!
## Tracking extra derivatives

A ribbon combines bounds on jets along a test path with bounds
on additional ordinary derivatives; see `Ribbon`. It can also
track pairwise comparison estimates. We give linear and nonlinear
operations. Typically the positive order ribbons are the algebra,
and zeroth order ribbons a module.

-/

open Filter Set
open scoped Topology ContDiff
open SmoothBranching.Ultra SmoothBranching.Ultra.Budget
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM

variable {ι E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Specifies tests obtained by pulling back to a family of jets
on some space `E`. For fields on `X`. -/
structure JetScene (ι E X : Type) [NormedAddCommGroup E] [NormedAddCommGroup X] where
  rate : Rate ι
  w : Hy ℝ
  large : 1 ≲ w
  path : Hy (ι → E → X)
  cont : ∀ i, Ev (ContinuousAt (path i) 0)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def JetScene.center (s : JetScene ι E X) : Hy (ι → X) := fun i => s.path i 0

/-- Weight at the base of a ribbon of order `m`. -/
def Ribbon.weight (s : JetScene ι E X) (m : ℕ) : Hy ℝ :=
  match m with
  | 0 => s.w
  | _+1 => 1

/-- `TJet` test in a `JetScene`, asking also for `m` ordinary derivatives.
Allows loss `s.w` at order `m`; bounded below that order.
Asks also for smoothness at each center. -/
inductive Ribbon (s : JetScene ι E X) :
    (m : ℕ) → {F : Type} → [NormedAddCommGroup F] → [NormedSpace ℝ F] →
    Hy (ι → X → F) → Prop
  | mk {m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (ι → X → F)}
      (hc : ∀ i, Ev (ContDiffAt ℝ ∞ (f i) (s.center i)))
      (hj : TJet s.rate (Ribbon.weight s m) (fun i y => f i (s.path i y)) (fun _ => 0))
      (hd : ∀ n, m = n+1 → Ribbon s n (fun i => fderiv ℝ (f i))) :
      Ribbon s m @f

variable {s : JetScene ι E X} {m n : ℕ} {f g : Hy (ι → X → F)}

omit [NormedSpace ℝ E] [NormedSpace ℝ X] in
theorem JetScene.tends (s : JetScene ι E X) (i : ι) :
    Ev (Tendsto (s.path i) (𝓝 0) (𝓝 (s.center i))) :=
  s.cont i

namespace Ribbon

theorem of_zero (hc : ∀ i, Ev (ContDiffAt ℝ ∞ (f i) (s.center i)))
    (hj : TJet s.rate s.w (fun i y => f i (s.path i y)) (fun _ => 0)) :
    Ribbon s 0 f := .mk hc hj (by rintro _ ⟨⟩)

theorem succ (hc : ∀ i, Ev (ContDiffAt ℝ ∞ (f i) (s.center i)))
    (hj : TJet s.rate 1 (fun i y => f i (s.path i y)) (fun _ => 0))
    (hd : Ribbon s m (fun i => fderiv ℝ (f i))) :
    Ribbon s (m+1) f := .mk hc hj (by rintro _ ⟨⟩; exact hd)

theorem cd (h : Ribbon s m f) : ∀ i, Ev (ContDiffAt ℝ ∞ (f i) (s.center i)) := by
  cases h; assumption

theorem test (h : Ribbon s m f) :
    TJet s.rate (weight s m) (fun i y => f i (s.path i y)) (fun _ => 0) := by
  cases h; assumption

theorem jet (h : Ribbon s (m+1) f) :
    TJet s.rate 1 (fun i y => f i (s.path i y)) (fun _ => 0) := by
  exact h.test

theorem top (h : Ribbon s m f) :
    TJet s.rate s.w (fun i y => f i (s.path i y)) (fun _ => 0) := by
  cases m with
  | zero => exact h.test
  | succ m => exact h.jet.mono s.large

protected theorem fderiv (h : Ribbon s (m+1) f) :
    Ribbon s m (fun i => fderiv ℝ (f i)) := by
  cases h with | mk _ _ hd => exact hd _ rfl

theorem val (h : Ribbon s (m+1) f) :
    TVal s.rate.d 1 (fun i => f i (s.center i)) :=
  h.jet.val

theorem of_le (h : Ribbon s m f) (hn : n ≤ m) : Ribbon s n f := by
  induction n generalizing m F with
  | zero => exact .of_zero h.cd h.top
  | succ n ih =>
    cases m with
    | zero => cases hn
    | succ m => exact .succ h.cd h.jet (ih h.fderiv (Nat.le_of_succ_le_succ hn))

theorem down (h : Ribbon s (m+1) f) : Ribbon s m f :=
  h.of_le (Nat.le_succ _)

omit [NormedSpace ℝ E] [NormedSpace ℝ X] in
theorem weight_large : 1 ≲ weight s m := by
  cases m with
  | zero => exact s.large
  | succ m => exact .rfl

theorem congr (h : Ribbon s m f)
    (he : ∀ i, Ev (g i =ᶠ[𝓝 (s.center i)] f i)) : Ribbon s m g := by
  induction m using Nat.strong_induction_on generalizing F with
  | _ m ih =>
    refine .mk (fun i => ((h.cd i).and (he i)).mono fun h => h.1.congr_of_eventuallyEq h.2)
      (h.test.congr fun i => ((he i).and (s.tends i)).mono fun h => h.1.comp_tendsto h.2) ?_
    rintro n rfl
    exact ih n (Nat.lt_succ_self _) h.fderiv fun i => (he i).mono fun he => he.fderiv

theorem congr' (h : Ribbon s m f) (he : ∀ [UIdx] i y, g i y = f i y) : Ribbon s m g :=
  h.congr fun i => .of_forall (Eventually.of_forall (he i))

theorem map (L : F →L[ℝ] G) (h : Ribbon s m f) :
    Ribbon s m (fun i y => L (f i y)) := by
  induction m using Nat.strong_induction_on generalizing F G with
  | _ m ih =>
    refine .mk (fun i => (h.cd i).mono fun hc => L.contDiff.comp_contDiffAt _ hc)
      (h.test.map L) ?_
    rintro n rfl
    refine (ih n (Nat.lt_succ_self _) (ContinuousLinearMap.compL ℝ X F G L) h.fderiv).congr ?_
    intro i
    exact (h.cd i).mono fun hc => (oftenDiff hc).mono fun y hy =>
      (L.hasFDerivAt.comp y hy.hasFDerivAt).fderiv

theorem const_weight {c : Hy (ι → F)} (hc : TVal s.rate.d (weight s m) c) :
    Ribbon s m (fun i _ => c i) := by
  induction m using Nat.strong_induction_on generalizing F with
  | _ m ih =>
    refine .mk (fun _ => .of_forall contDiffAt_const) (.const hc) ?_
    rintro n rfl
    exact (ih n (Nat.lt_succ_self _) .zero).congr' fun i y => congrFun (fderiv_fun_const _) _

theorem const {c : Hy (ι → F)} (hc : TVal s.rate.d 1 c) :
    Ribbon s m (fun i _ => c i) :=
  const_weight (hc.mono weight_large)

theorem fixed (c : F) : Ribbon s m (fun _ _ => c) :=
  const (.const c)

theorem zero : Ribbon s m (fun _ _ => (0 : F)) :=
  fixed 0

theorem add (hf : Ribbon s m f) (hg : Ribbon s m g) :
    Ribbon s m (fun i y => f i y + g i y) := by
  induction m using Nat.strong_induction_on generalizing F with
  | _ m ih =>
    refine .mk (fun i => ((hf.cd i).and (hg.cd i)).mono fun h => h.1.add h.2)
      (hf.test.add hg.test) ?_
    rintro n rfl
    refine (ih n (Nat.lt_succ_self _) hf.fderiv hg.fderiv).congr ?_
    intro i
    exact ((hf.cd i).and (hg.cd i)).mono fun hc =>
      ((oftenDiff hc.1).and (oftenDiff hc.2)).mono fun _ h => fderiv_fun_add h.1 h.2

theorem neg (hf : Ribbon s m f) :
    Ribbon s m (fun i y => -f i y) :=
  hf.map (-(ContinuousLinearMap.id ℝ F))

theorem sub (hf : Ribbon s m f) (hg : Ribbon s m g) :
    Ribbon s m (fun i y => f i y - g i y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {σ : Type} {t : Finset σ} {f : Hy (σ → ι → X → F)}
    (hf : ∀ l ∈ t, Ribbon s m (f l)) :
    Ribbon s m (fun i y => ∑ l ∈ t, f l i y) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert l t hl ih =>
    simp only [Finset.sum_insert hl]
    exact (hf l (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem prodMk {g : Hy (ι → X → G)}
    (hf : Ribbon s m f) (hg : Ribbon s m g) :
    Ribbon s m (fun i y => (f i y, g i y)) := by
  have h := (hf.map (.inl ℝ F G)).add (hg.map (.inr ℝ F G))
  simpa only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add] using h

section Pi
variable {σ : Type} [Fintype σ] {W : σ → Type}
  [∀ l, NormedAddCommGroup (W l)] [∀ l, NormedSpace ℝ (W l)]
  {f : Hy (ι → X → ∀ l, W l)}

theorem apply (hf : Ribbon s m f) (l : σ) :
    Ribbon s m (fun i y => f i y l) :=
  hf.map (.proj l)

theorem pi (hf : ∀ l, Ribbon s m (fun i y => f i y l)) :
    Ribbon s m f := by
  classical
  have h := sum (t := Finset.univ) (f := fun l i y => Pi.single l (f i y l))
    (fun l _ => (hf l).map (.single ℝ W l))
  simpa only [Finset.univ_sum_single] using h

end Pi

/-- The left factor should have bounded basic test (automatic
at positive order). -/
theorem bilinear_bounded (L : F →L[ℝ] G →L[ℝ] H) {g : Hy (ι → X → G)}
    (hf : Ribbon s m f) (hg : Ribbon s m g)
    (hb : TJet s.rate 1 (fun i y => f i (s.path i y)) (fun _ => 0)) :
    Ribbon s m (fun i y => L (f i y) (g i y)) := by
  induction m using Nat.strong_induction_on generalizing F G H with
  | _ m ih =>
    refine .mk (fun i => ((hf.cd i).and (hg.cd i)).mono fun h =>
      (L.contDiff.comp_contDiffAt _ h.1).clm_apply h.2)
      (hb.bilinear L hg.test).of_one_mul ?_
    rintro n rfl
    have h₁ := ih n (Nat.lt_succ_self _) ((ContinuousLinearMap.compL ℝ X G H).comp L)
      hf.down hg.fderiv hf.jet
    have h₂ := ih n (Nat.lt_succ_self _) ((ContinuousLinearMap.compL ℝ X F H).comp L.flip)
      hg.down hf.fderiv hg.jet
    refine (h₁.add h₂).congr ?_
    intro i
    filter_upwards [hf.cd i, hg.cd i] with _ h1 h2
    filter_upwards [oftenDiff h1, oftenDiff h2] with y h1 h2
    exact ((L.hasFDerivAt.comp y h1.hasFDerivAt).clm_apply h2.hasFDerivAt).fderiv

theorem bilinear (L : F →L[ℝ] G →L[ℝ] H) {g : Hy (ι → X → G)}
    (hf : Ribbon s (m+1) f) (hg : Ribbon s (m+1) g) :
    Ribbon s (m+1) (fun i y => L (f i y) (g i y)) :=
  hf.bilinear_bounded L hg hf.jet

theorem bilinear_left (L : F →L[ℝ] G →L[ℝ] H) {g : Hy (ι → X → G)}
    (hf : Ribbon s (m+1) f) (hg : Ribbon s m g) :
    Ribbon s m (fun i y => L (f i y) (g i y)) :=
  hf.down.bilinear_bounded L hg hf.jet

theorem bilinear_right (L : F →L[ℝ] G →L[ℝ] H) {g : Hy (ι → X → G)}
    (hf : Ribbon s m f) (hg : Ribbon s (m+1) g) :
    Ribbon s m (fun i y => L (f i y) (g i y)) :=
  hg.bilinear_left L.flip hf

theorem smul {f : Hy (ι → X → ℝ)}
    (hf : Ribbon s (m+1) f) (hg : Ribbon s (m+1) g) :
    Ribbon s (m+1) (fun i y => f i y • g i y) :=
  hf.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hg

theorem mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (ι → X → R)}
    (hf : Ribbon s (m+1) f) (hg : Ribbon s (m+1) g) :
    Ribbon s (m+1) (fun i y => f i y * g i y) :=
  hf.bilinear (.mul ℝ R) hg

/-! ## Composition -/

/-- JetScene pushed forward to the image points. -/
def push (hf : Ribbon s m f) : JetScene ι E F where
  rate := s.rate
  w := s.w
  large := s.large
  path i y := f i (s.path i y)
  cont i := by
    filter_upwards [hf.cd i, s.cont i] with _ hc hd
    exact ContinuousAt.comp (f := s.path i) hc.continuousAt hd

/-- Bounded test for a first derivative. -/
def Regular (s : JetScene ι E X) (f : Hy (ι → X → F)) : Prop :=
  TJet s.rate 1 (fun i y => fderiv ℝ (f i) (s.path i y)) (fun _ => 0)

theorem regular (hf : Ribbon s (m+2) f) : Regular s f :=
  hf.fderiv.jet

variable {q : Hy (ι → F → G)}

/-- For positive order, at least one factor needs a bounded
first derivative test. Only relevant at order one. -/
theorem post_of (hf : Ribbon s m f) (hq : Ribbon hf.push m q)
    (hr : 0 < m → Regular s f ∨ Regular hf.push q) :
    Ribbon s m (fun i y => q i (f i y)) := by
  induction m using Nat.strong_induction_on generalizing G with
  | _ m ih =>
    refine .mk (fun i => ((hq.cd i).and (hf.cd i)).mono fun h =>
      ContDiffAt.comp (f := f i) _ h.1 h.2) ?_ ?_
    · cases m <;> exact hq.test
    rintro n rfl
    have hq' := ih n (Nat.lt_succ_self _) hf.down hq.fderiv (by
      intro hn
      left
      cases n with
      | zero => cases hn
      | succ n => exact hf.regular)
    have h : Ribbon s n (fun i y => (fderiv ℝ (q i) (f i y)).comp (fderiv ℝ (f i) y)) := by
      rcases hr (Nat.succ_pos n) with hr|hr
      · exact hf.fderiv.bilinear_bounded (ContinuousLinearMap.compL ℝ X F G).flip hq' hr
      · exact hq'.bilinear_bounded (ContinuousLinearMap.compL ℝ X F G) hf.fderiv hr
    refine h.congr ?_
    intro i
    filter_upwards [hf.cd i, hq.cd i] with _ h1 h2
    filter_upwards [oftenDiff h1, h1.continuousAt.eventually (oftenDiff h2)] with y h1 h2
    exact fderiv_comp y h2 h1

theorem post_inner (hf : Ribbon s (m+1) f) (hq : Ribbon hf.push m q) :
    Ribbon s m (fun i y => q i (f i y)) := by
  refine hf.down.post_of hq fun hm => .inl ?_
  cases m with
  | zero => cases hm
  | succ m => exact hf.regular

theorem post_outer (hf : Ribbon s m f) (hq : Ribbon hf.push (m+1) q) :
    Ribbon s m (fun i y => q i (f i y)) := by
  refine hf.post_of hq.down fun hm => .inr ?_
  cases m with
  | zero => cases hm
  | succ m => exact hq.regular

theorem post (hf : Ribbon s (m+2) f) (hq : Ribbon hf.push (m+2) q) :
    Ribbon s (m+2) (fun i y => q i (f i y)) :=
  hf.post_of hq fun _ => .inl hf.regular

protected theorem id (hs : TJet s.rate 1 s.path (fun _ => 0)) :
    Ribbon s m (fun _ => id) := by
  refine .mk (fun _ => .of_forall contDiffAt_id) (hs.mono weight_large) ?_
  rintro n rfl
  exact (fixed (ContinuousLinearMap.id ℝ X)).congr' fun _ _ => fderiv_id

theorem of_near {v : X → F} {p : X} (hs : TJet s.rate 1 s.path (fun _ => 0))
    (hp : ∀ i, Near (𝓝 p) (s.center i)) (hv : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ v y) :
    Ribbon s m (fun _ => v) := by
  induction m using Nat.strong_induction_on generalizing F with
  | _ m ih =>
    exact .mk (fun i => (hp i).ev hv)
      ((hs.map_near' hp hv).mono weight_large)
      (by rintro n rfl; exact ih n (Nat.lt_succ_self _) (hv.mono fun _ => smoothDer))

variable {v : F → G}

theorem map_near' {p : F} (hf : Ribbon s (m+1) f)
    (hp : ∀ i, Near (𝓝 p) (f i (s.center i))) (hv : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ v y) :
    Ribbon s (m+1) (fun i y => v (f i y)) :=
  hf.post_outer (of_near hf.jet hp hv)

theorem map_near {p : F} (hf : Ribbon s (m+1) f)
    {i : ι} (hp : Near (𝓝 p) (f i (s.center i))) (hv : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ v y) :
    Ribbon s (m+1) (fun i y => v (f i y)) :=
  hf.map_near' (s.rate.near hf.val hp) hv

theorem smooth [ProperSpace F] (hf : Ribbon s (m+1) f) (hv : ContDiff ℝ ∞ v) :
    Ribbon s (m+1) (fun i y => v (f i y)) := by
  obtain ⟨p, hp⟩ := s.rate.exists_near hf.val
  exact hf.map_near' hp (Eventually.of_forall fun _ => hv.contDiffAt)

end Ribbon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
