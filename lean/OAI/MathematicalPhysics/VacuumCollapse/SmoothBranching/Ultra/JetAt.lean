module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow

/-!
# Pointwise jets with a loss budget

`JetAt b k A f x` means `f` is C^k at `x` and `jnorm k f x ≲[b] A`.
`AllJetAt b A f x` requires this at every **standard** order.
We give calculus lemmas also for a nonstandard order `k`;
composition assumes `b.PowClosed k`.

One can formulate regularity hypotheses at many points as
`∀ y : Hy E, ... → JetAt ... y`, and often stay pointwise for operations.
For the translation to uniform estimates on internal sets see `jetAt_uniform`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

open Filter Topology
open scoped FastInstances FastInstances.Normed

variable {E F G H : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

structure JetAt (b : Budget) (k : Hy ℕ) (A : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop where
  cd : Ev (ContDiffAt ℝ k f x)
  bound : jnorm k f x ≲[b] A

def AllJetAt (b : Budget) (A : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop :=
  ∀ k : ℕ, JetAt b k A f x

variable {b : Budget} {j k : Hy ℕ} {A B : Hy ℝ} {f g : Hy (E → F)} {x : Hy E}

theorem jetAt_uniform {α : Type*} [Nonempty α] (b : Budget) (p : Hy (α → Prop))
    (k : Hy (α → ℕ)) (A : Hy (α → ℝ)) (f : Hy (α → E → F)) (x : Hy (α → E))
    (h : ∀ y : Hy α, Ev (p y) → JetAt b (k y) (A y) (f y) (x y)) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (0 < C) ∧ Ev (∀ y, p y →
      ContDiffAt ℝ (k y) (f y) (x y) ∧ jnorm (k y) (f y) (x y) ≤ C * |A y|) := by
  obtain ⟨C, hb, hp, hC⟩ := b.uniform p (fun y => jnorm (k y) (f y) (x y)) A
    fun y hy => (h y hy).bound
  refine ⟨C, b.bound_one.mpr hb, hp, ev_forall.mpr fun y => ev_imp.mpr fun hy =>
    (h y hy).cd.and ?_⟩
  filter_upwards [hC, hy] with i hi hy
  exact (le_abs_self _).trans (hi y hy)

namespace JetAt
open SmoothBranching.Extensions

theorem mono (h : JetAt b k A f x) (hA : A ≲[b] B) : JetAt b k B f x :=
  ⟨h.cd, h.bound.trans hA⟩

theorem mono_budget {c : Budget} (h : JetAt b k A f x) (hb : b ≤ c) : JetAt c k A f x :=
  ⟨h.cd, h.bound.mono hb⟩

theorem of_bound (hB : B ≲[b] A)
    (h : Ev (ContDiffAt ℝ k f x ∧ jnorm k f x ≤ B)) : JetAt b k A f x :=
  ⟨h.left, (.trans (.of_le (.of_forall (jnorm_nonneg ..)) h.right) hB)⟩

theorem of_le (h : JetAt b k A f x) (hj : Ev (j ≤ k)) : JetAt b j A f x := by
  apply of_bound h.bound
  filter_upwards [h.cd, hj] with i hi hj
  exact ⟨hi.of_le (by exact_mod_cast hj), jnorm_mono hj⟩

theorem val (h : JetAt b k A f x) : ‖f x‖ ≲[b] A :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_jnorm ..))) h.bound

theorem iter (h : JetAt b k A f x) (hj : Ev (j ≤ k)) :
    ‖iteratedFDeriv ℝ j f x‖ ≲[b] A :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (hj.mono iteratedFDeriv_le_jnorm)) h.bound

theorem congr (h : JetAt b k A f x) (he : Ev (g =ᶠ[𝓝 x] f)) : JetAt b k A g x := by
  apply of_bound h.bound
  filter_upwards [h.cd, he] with i hi he
  exact ⟨hi.congr_of_eventuallyEq he, (jnorm_congr he).le⟩

theorem congr_point {y : Hy E} (h : JetAt b k A f x) (he : Ev (x = y)) :
    JetAt b k A f y := by
  apply of_bound h.bound
  filter_upwards [h.cd, he] with i hi he
  rw [← he]
  exact ⟨hi, le_rfl⟩

theorem of_iter (h : Ev (ContDiffAt ℝ k f x))
    (hh : ∀ i : Hy ℕ, Ev (i ≤ k) → ‖iteratedFDeriv ℝ i f x‖ ≲[b] A) :
    JetAt b k A f x := by
  obtain ⟨C, hb, hp, hC⟩ := b.uniform (· ≤ k) (fun i => ‖iteratedFDeriv ℝ i f x‖)
    (fun _ => A) hh
  refine ⟨h, C, hb, hp, ?_⟩
  filter_upwards [hC] with i hi
  rw [abs_of_nonneg (jnorm_nonneg ..)]
  exact jnorm_le_iff.mpr fun j hj => (le_abs_self _).trans (hi _ hj)

theorem of_order_zero (h : Ev (ContDiffAt ℝ 0 f x)) (hv : ‖f x‖ ≲[b] A) :
    JetAt b 0 A f x := by
  refine ⟨by simpa only [Nat.cast_zero] using h, ?_⟩
  simpa only [jnorm_zero] using hv

theorem of_hasFDerivAt {g : Hy (E → E →L[ℝ] F)} (hg : JetAt b k A g x)
    (hv : ‖f x‖ ≲[b] A) (hd : Ev (∀ᶠ y in 𝓝 x, HasFDerivAt f (g y) y)) :
    JetAt b (k + 1) A f x := by
  apply of_bound (hv.max hg.bound)
  filter_upwards [hd, hg.cd] with i hd hg
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨g, hd.exists_mem, hg⟩
  · rw [jnorm_succ', jnorm_congr (hd.mono fun _ h => h.fderiv)]

protected theorem fderiv (h : JetAt b (k + 1) A f x) : JetAt b k A (fderiv ℝ f) x := by
  apply of_bound h.bound
  filter_upwards [h.cd] with i hi
  exact ⟨hi.fderiv_right (Nat.cast_succ k).ge, jnorm_fderiv_le⟩

/-! ## Elementary operations -/

theorem const {c : Hy F} (hc : ‖c‖ ≲[b] A) : JetAt b k A (fun _ => c) x :=
  of_bound hc (.of_forall ⟨contDiffAt_const, (jnorm_const ..).le⟩)

theorem zero : JetAt b k A (fun _ => (0 : F)) x := by
  refine const ?_
  simp only [norm_zero]
  exact .zero

theorem add (hf : JetAt b k A f x) (hg : JetAt b k A g x) :
    JetAt b k A (fun y => f y + g y) x := by
  apply of_bound (hf.bound.add hg.bound)
  filter_upwards [hf.cd, hg.cd] with i hf hg
  exact ⟨hf.add hg, jnorm_add hf hg⟩

theorem neg (hf : JetAt b k A f x) : JetAt b k A (fun y => -f y) x := by
  apply of_bound hf.bound
  filter_upwards [hf.cd] with i hf
  exact ⟨hf.neg, jnorm_neg.le⟩

theorem sub (hf : JetAt b k A f x) (hg : JetAt b k A g x) :
    JetAt b k A (fun y => f y - g y) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → E → F)}
    (h : ∀ i ∈ s, JetAt b k A (f i) x) : JetAt b k A (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem comp_add_left (a : Hy E) (hf : JetAt b k A f (a + x)) :
    JetAt b k A (fun y => f (a + y)) x := by
  apply of_bound hf.bound
  filter_upwards [hf.cd] with i hf
  exact ⟨hf.comp x (contDiffAt_const.add contDiffAt_id), (jnorm_comp_add_left ..).le⟩

theorem prodMk {g : Hy (E → G)} (hf : JetAt b k A f x) (hg : JetAt b k A g x) :
    JetAt b k A (fun y => (f y, g y)) x := by
  apply of_bound (hf.bound.max hg.bound)
  filter_upwards [hf.cd, hg.cd] with i hf hg
  exact ⟨hf.prodMk hg, (jnorm_prodMk hf hg).le⟩

theorem clm_comp {L : Hy (F →L[ℝ] G)} (hf : JetAt b k A f x) (hL : ‖L‖ ≲[b] B) :
    JetAt b k (B * A) (fun y => L (f y)) x := by
  apply of_bound (hL.mul hf.bound)
  filter_upwards [hf.cd] with i hf
  exact ⟨L.contDiff.comp_contDiffAt x hf, jnorm_clm_comp L hf⟩

open ContinuousLinearMap

theorem map (L : F →L[ℝ] G) (hf : JetAt b k A f x) :
    JetAt b k A (fun y => L (f y)) x := by
  simpa only [one_mul] using hf.clm_comp (L := L) (.const _)

theorem fst {f : Hy (E → F × G)} (hf : JetAt b k A f x) :
    JetAt b k A (fun y => (f y).1) x := hf.map (.fst ℝ F G)

theorem snd {f : Hy (E → F × G)} (hf : JetAt b k A f x) :
    JetAt b k A (fun y => (f y).2) x := hf.map (.snd ℝ F G)

theorem clm_apply_const {f : Hy (E → F →L[ℝ] G)} {c : Hy F}
    (hf : JetAt b k A f x) (hc : ‖c‖ ≲[b] B) :
    JetAt b k (B * A) (fun y => f y c) x := by
  apply of_bound (hc.mul hf.bound)
  filter_upwards [hf.cd] with i hf
  exact ⟨hf.clm_apply contDiffAt_const, jnorm_clm_apply_const hf c⟩

section Pi
variable {ι : Type*} [Fintype ι] {W : ι → Type*}
variable [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
variable {p : Hy (E → ∀ i, W i)}

theorem apply (hp : JetAt b k A p x) (i : ι) : JetAt b k A (fun y => p y i) x :=
  hp.map (.proj (φ := W) i)

theorem pi (hp : ∀ i, JetAt b k A (fun y => p y i) x) : JetAt b k A p x := by
  classical
  have h : JetAt b k A (fun y => ∑ i, Pi.single i (p y i)) x :=
    sum (f := fun i y => Pi.single i (p y i)) fun i _ => (hp i).map (.single ℝ W i)
  simpa only [Finset.univ_sum_single] using h

end Pi

theorem of_clm {L : Hy (E →L[ℝ] F)} (hL : ‖L‖ ≲[b] A) (hv : ‖L x‖ ≲[b] A) :
    JetAt b k A (fun y => L y) x := by
  refine (of_hasFDerivAt (k := k) (const hL) hv ?_).of_le (.of_forall (Nat.le_succ _))
  exact .of_forall (Eventually.of_forall fun _ => L.hasFDerivAt)

protected theorem id (hx : ‖x‖ ≲[b] 1) : JetAt b k 1 (fun y => y) x :=
  of_clm (L := ContinuousLinearMap.id ℝ E) (.const _) hx

theorem const_smul {c : Hy ℝ} (hf : JetAt b k A f x) (hc : c ≲[b] B) :
    JetAt b k (B * A) (fun y => c • f y) x := by
  apply of_bound (hc.abs.mul hf.bound)
  filter_upwards [hf.cd] with i hf
  exact ⟨contDiffAt_const.smul hf, (jnorm_const_smul c hf).le⟩

theorem comp_left {g : Hy (F → G)} (hf : JetAt b k 1 f x) (hg : JetAt b k A g (f x))
    (hk : b.PowClosed k) : JetAt b k A (fun y => g (f y)) x := by
  apply of_bound ((hk.factorial.mul_left hg.bound).mul_right (hk (.max .rfl hf.bound)))
  filter_upwards [hf.cd, hg.cd] with i hf hg
  exact ⟨hg.comp x hf, jnorm_comp hg hf⟩

/-- Like `comp_left`, but we don't need an order-0 bound on `f`. -/
theorem comp_centered {g : Hy (F → G)} (hg : JetAt b k A g (f x))
    (hf : JetAt b k 1 (fun y => f y - f x) x) (hk : b.PowClosed k) :
    JetAt b k A (fun y => g (f y)) x := by
  have h : JetAt b k A (fun z => g (f x + z)) (f x - f x) :=
    comp_add_left _ (hg.congr_point (.of_forall (by intro; rw [sub_self, add_zero])))
  simpa only [add_sub_cancel] using hf.comp_left h hk

theorem clm_apply {f : Hy (E → F →L[ℝ] G)} (hf : JetAt b k A f x) (hg : JetAt b k B g x)
    (hk : b.PowClosed k) : JetAt b k (A * B) (fun y => f y (g y)) x := by
  apply of_bound ((hk.two_pow.mul_left hf.bound).mul hg.bound)
  filter_upwards [hf.cd, hg.cd] with i hf hg
  exact ⟨hf.clm_apply hg, jnorm_clm_apply hf hg⟩

theorem bilinear (L : F →L[ℝ] G →L[ℝ] H) {g : Hy (E → G)}
    (hf : JetAt b k A f x) (hg : JetAt b k B g x)
    (hk : b.PowClosed k) : JetAt b k (A * B) (fun y => L (f y) (g y)) x :=
  (hf.map L).clm_apply hg hk

theorem smul {f : Hy (E → ℝ)} (hf : JetAt b k A f x) (hg : JetAt b k B g x)
    (hk : b.PowClosed k) : JetAt b k (A * B) (fun y => f y • g y) x :=
  hf.bilinear (lsmul ℝ ℝ) hg hk

theorem mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (E → R)}
    (hf : JetAt b k A f x) (hg : JetAt b k B g x)
    (hk : b.PowClosed k) : JetAt b k (A * B) (fun y => f y * g y) x :=
  hf.bilinear (.mul ℝ R) hg hk

section Partials
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {f : Hy ((ι → ℝ) → F)} {x : Hy (ι → ℝ)}

protected theorem pds (l : Hy (List ι)) (h : JetAt b (k + List.length l) A f x) :
    JetAt b k A (pds l f) x := by
  apply of_bound h.bound
  filter_upwards [h.cd] with i hi
  rw [Nat.cast_add] at hi
  exact ⟨hi.pds l le_rfl, jnorm_pds hi⟩

protected theorem pd (i : Hy ι) (h : JetAt b (k + 1) A f x) : JetAt b k A (pd i f) x :=
  h.pds [i]

theorem of_pds (h : Ev (ContDiffAt ℝ k f x))
    (hp : ∀ l : Hy (List ι), Ev (List.length l ≤ k) → ‖pds l f x‖ ≲[b] A)
    (hk : b.PowClosed k) : JetAt b k A f x := by
  obtain ⟨C, hb, _, hC⟩ := b.uniform (fun l => List.length l ≤ k)
    (fun l => ‖pds l f x‖) (fun _ => A) hp
  apply of_bound ((hk (.const (max 1 (Fintype.card ι)))).mul_left
    ((b.bound_one.mpr hb).mul_left (.abs (.refl A))))
  filter_upwards [h, hC] with i hi hC
  exact ⟨hi, jnorm_le_of_pds hi fun l hl => (le_abs_self _).trans (hC l hl)⟩

end Partials

/-! ## Standard functions -/

theorem of_near {f : E → F} {k : ℕ} {y : E} (hf : ContDiffAt ℝ k f y)
    (hx : Near (𝓝 y) x) : JetAt b k 1 f x := by
  apply of_bound (.const (jnorm k f y + 1))
  refine hx.ev (p := fun z => _ ∧ jnorm k f z ≤ _) ?_
  exact (hf.eventually (by simp)).and
    (hf.continuousAt_jnorm.eventually (ge_mem_nhds (lt_add_one _)))

theorem of_compact {f : E → F} {k : ℕ} {s : Set E} (hs : IsCompact s)
    (hf : ∀ y ∈ s, ContDiffAt ℝ k f y) (hx : Ev (x ∈ s)) : JetAt b k 1 f x := by
  obtain ⟨y, hy, h⟩ := hs.ultrafilter_le_nhds (ultra.map @x)
    (le_principal_iff.mpr hx)
  exact of_near (hf y hy) h

end JetAt

namespace AllJetAt

open scoped ContDiff

theorem val (h : AllJetAt b A f x) : ‖f x‖ ≲[b] A := (h 0).val

theorem mono (h : AllJetAt b A f x) (hA : A ≲[b] B) : AllJetAt b B f x :=
  fun k => JetAt.mono (h k) hA

theorem mono_budget {c : Budget} (h : AllJetAt b A f x) (hb : b ≤ c) : AllJetAt c A f x :=
  fun k => JetAt.mono_budget (h k) hb

theorem congr (h : AllJetAt b A f x) (he : Ev (g =ᶠ[𝓝 x] f)) : AllJetAt b A g x :=
  fun k => JetAt.congr (h k) he

theorem congr_point {y : Hy E} (h : AllJetAt b A f x) (he : Ev (x = y)) :
    AllJetAt b A f y :=
  fun k => JetAt.congr_point (h k) he

protected theorem fderiv (h : AllJetAt b A f x) : AllJetAt b A (fderiv ℝ f) x :=
  fun k => JetAt.fderiv (h (k + 1))

theorem const {c : Hy F} (hc : ‖c‖ ≲[b] A) : AllJetAt b A (fun _ => c) x :=
  fun _ => JetAt.const hc

theorem zero : AllJetAt b A (fun _ => (0 : F)) x :=
  fun _ => JetAt.zero

theorem add (hf : AllJetAt b A f x) (hg : AllJetAt b A g x) :
    AllJetAt b A (fun y => f y + g y) x :=
  fun k => JetAt.add (hf k) (hg k)

theorem neg (hf : AllJetAt b A f x) : AllJetAt b A (fun y => -f y) x :=
  fun k => JetAt.neg (hf k)

theorem sub (hf : AllJetAt b A f x) (hg : AllJetAt b A g x) :
    AllJetAt b A (fun y => f y - g y) x :=
  fun k => JetAt.sub (hf k) (hg k)

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → E → F)}
    (h : ∀ i ∈ s, AllJetAt b A (f i) x) : AllJetAt b A (fun y => ∑ i ∈ s, f i y) x :=
  fun k => JetAt.sum (f := f) fun i hi => h i hi k

theorem prodMk {g : Hy (E → G)} (hf : AllJetAt b A f x) (hg : AllJetAt b A g x) :
    AllJetAt b A (fun y => (f y, g y)) x :=
  fun k => JetAt.prodMk (hf k) (hg k)

theorem comp_add_left (a : Hy E) (hf : AllJetAt b A f (a + x)) :
    AllJetAt b A (fun y => f (a + y)) x :=
  fun k => JetAt.comp_add_left a (hf k)

theorem clm_comp {L : Hy (F →L[ℝ] G)} (hf : AllJetAt b A f x) (hL : ‖L‖ ≲[b] B) :
    AllJetAt b (B * A) (fun y => L (f y)) x :=
  fun k => JetAt.clm_comp (hf k) hL

theorem map (L : F →L[ℝ] G) (hf : AllJetAt b A f x) :
    AllJetAt b A (fun y => L (f y)) x :=
  fun k => JetAt.map L (hf k)

theorem fst {f : Hy (E → F × G)} (hf : AllJetAt b A f x) :
    AllJetAt b A (fun y => (f y).1) x :=
  fun k => JetAt.fst (hf k)

theorem snd {f : Hy (E → F × G)} (hf : AllJetAt b A f x) :
    AllJetAt b A (fun y => (f y).2) x :=
  fun k => JetAt.snd (hf k)

theorem clm_apply_const {f : Hy (E → F →L[ℝ] G)} {c : Hy F}
    (hf : AllJetAt b A f x) (hc : ‖c‖ ≲[b] B) :
    AllJetAt b (B * A) (fun y => f y c) x :=
  fun k => JetAt.clm_apply_const (hf k) hc

theorem of_clm {L : Hy (E →L[ℝ] F)} (hL : ‖L‖ ≲[b] A) (hv : ‖L x‖ ≲[b] A) :
    AllJetAt b A (fun y => L y) x :=
  fun _ => JetAt.of_clm hL hv

protected theorem id (hx : ‖x‖ ≲[b] 1) : AllJetAt b 1 (fun y => y) x :=
  fun _ => JetAt.id hx

theorem const_smul {c : Hy ℝ} (hf : AllJetAt b A f x) (hc : c ≲[b] B) :
    AllJetAt b (B * A) (fun y => c • f y) x :=
  fun k => JetAt.const_smul (hf k) hc

theorem comp_left {g : Hy (F → G)} (hf : AllJetAt b 1 f x) (hg : AllJetAt b A g (f x)) :
    AllJetAt b A (fun y => g (f y)) x :=
  fun k => JetAt.comp_left (hf k) (hg k) (.const _)

theorem comp_centered {g : Hy (F → G)} (hg : AllJetAt b A g (f x))
    (hf : AllJetAt b 1 (fun y => f y - f x) x) :
    AllJetAt b A (fun y => g (f y)) x :=
  fun k => JetAt.comp_centered (f := f) (hg k) (hf k) (.const _)

theorem clm_apply {f : Hy (E → F →L[ℝ] G)} (hf : AllJetAt b A f x) (hg : AllJetAt b B g x) :
    AllJetAt b (A * B) (fun y => f y (g y)) x :=
  fun k => JetAt.clm_apply (hf k) (hg k) (.const _)

theorem bilinear (L : F →L[ℝ] G →L[ℝ] H) {g : Hy (E → G)}
    (hf : AllJetAt b A f x) (hg : AllJetAt b B g x) :
    AllJetAt b (A * B) (fun y => L (f y) (g y)) x :=
  fun k => JetAt.bilinear L (hf k) (hg k) (.const _)

theorem smul {f : Hy (E → ℝ)} (hf : AllJetAt b A f x) (hg : AllJetAt b B g x) :
    AllJetAt b (A * B) (fun y => f y • g y) x :=
  fun k => JetAt.smul (hf k) (hg k) (.const _)

theorem mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (E → R)}
    (hf : AllJetAt b A f x) (hg : AllJetAt b B g x) :
    AllJetAt b (A * B) (fun y => f y * g y) x :=
  fun k => JetAt.mul (hf k) (hg k) (.const _)

section Pi
variable {ι : Type*} [Fintype ι] {W : ι → Type*}
variable [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
variable {p : Hy (E → ∀ i, W i)}

theorem apply (hp : AllJetAt b A p x) (i : ι) : AllJetAt b A (fun y => p y i) x :=
  fun k => JetAt.apply (hp k) i

theorem pi (hp : ∀ i, AllJetAt b A (fun y => p y i) x) : AllJetAt b A p x :=
  fun k => JetAt.pi fun i => hp i k

end Pi

section Partials
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {f : Hy ((ι → ℝ) → F)} {x : Hy (ι → ℝ)}

protected theorem pds (l : List ι) (h : AllJetAt b A f x) :
    AllJetAt b A (pds l f) x :=
  fun k => JetAt.pds l (h (k + l.length))

protected theorem pd (i : Hy ι) (h : AllJetAt b A f x) : AllJetAt b A (pd i f) x :=
  fun k => JetAt.pd i (h (k + 1))

end Partials

theorem of_near {f : E → F} {y : E} (hf : ContDiffAt ℝ ∞ f y)
    (hx : Near (𝓝 y) x) : AllJetAt b 1 f x :=
  fun _ => JetAt.of_near (hf.of_le (WithTop.coe_le_coe.mpr le_top)) hx

theorem of_compact {f : E → F} {s : Set E} (hs : IsCompact s)
    (hf : ∀ y ∈ s, ContDiffAt ℝ ∞ f y) (hx : Ev (x ∈ s)) : AllJetAt b 1 f x :=
  fun _ => JetAt.of_compact hs (fun y hy => (hf y hy).of_le (WithTop.coe_le_coe.mpr le_top)) hx

end AllJetAt

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
