module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Square-free probe jets: smooth calculus

See `Scale` for the basic algebra/growth pairs *modest* vs *tiny* and
*Regular* vs *Match*. Here we work also through germ jets.

* `JRegular s m f x` means regularity (polynomial bound) at the
  point `x` for normalized differences on axes `s` through germ
  jets of order `m`. `JZero` asks for tiny coefficients. We package
  both in `JBound` for convenience of algebra.
* `Regular.apply`, `Match.apply_right`: composition with cubes of
  functions controlled in this sense in a tiny halo (`LocalJ`). The
  proof peels off an axis, using mean value along it (also through mixed
  differences on the other axes). We include the `delta` chain rule
  modulo tiny.
* `JBound.comp`: same through germ jets.
* For ordinary smooth maps near an ordinary point, see
  `Regular.smooth`, `Match.smooth`, `Regular.delta_std`.
* `close_apply_top`: if two cubes of inputs agree to tiny precision
  in all coefficients below top, their difference on top output
  coefficient follows the plain linearization (to tiny precision).
* `Regular.hessian`: mixed coefficient at a critical point is given
  by the Hessian to tiny precision.

Remember to type binders with `Hy` or `HC`. `vertex` often has to
be unfolded for `simpa`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false
@[expose] public section

open Filter Topology Finset
open Ultra
open scoped FastInstances FastInstances.Normed

noncomputable section

open SmoothBranching.Extensions
open scoped Ultra.Grow
variable {p q : Prop}

/-- To treat size and smallness together: modest, and tiny if `p`. -/
def AtMost (p : Prop) (c : Hy ℝ) : Prop :=
  c ≲[poly] 1 ∧ (p → c ≺[poly] 1)

namespace AtMost
variable {a b : Hy ℝ}

lemma mono (h : AtMost p b) (le : a ≲[poly] b) : AtMost p a :=
  ⟨le.trans h.1, fun hp h' => h.2 hp (h'.trans le)⟩

lemma of_le (h : AtMost p b) (pos : Ev (0 ≤ a)) (le : Ev (a ≤ b)) : AtMost p a :=
  h.mono (.of_le pos le)

lemma zero : AtMost p 0 := by
  constructor
  · ugrow []
  · intro; ugrow []

lemma sup (ha : AtMost p a) (hb : AtMost p b) : AtMost p (max a b) := by
  rcases poly.total a b with h|h
  · exact hb.mono (h.max .rfl)
  · exact ha.mono (.max .rfl h)

lemma mul (ha : AtMost p a) (hb : AtMost q b) : AtMost (p ∨ q) (a*b) := by
  constructor
  · ugrow [ha.1, hb.1]
  rintro (h|h)
  · ugrow [ha.2 h, hb.1]
  · ugrow [ha.1, hb.2 h]

lemma weaken (h : AtMost p a) (qp : q → p) : AtMost q a :=
  ⟨h.1, fun hq => h.2 (qp hq)⟩

end AtMost

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {m n : ℕ}

/-- Modest jets; tiny if p. -/
structure JAt (p : Prop) (m : ℕ) (f : Hy (E → F)) (x : Hy E) : Prop where
  cd : Ev (ContDiffAt ℝ m f x)
  bound : AtMost p (jnorm m f x)

abbrev JSmall (m : ℕ) (f : Hy (E → F)) (x : Hy E) := JAt True m f x

namespace JAt

variable {f g : Hy (E → F)} {x : Hy E}

lemma jet (h : JAt p m f x) : JetAt poly m 1 f x := ⟨h.cd, h.bound.1⟩
lemma self (h : JAt p m f x) : JetAt poly m (jnorm m f x) f x := ⟨h.cd,.rfl⟩
lemma of_jet (h : JetAt poly m 1 f x) : JAt False m f x := ⟨h.cd, h.bound, False.elim⟩

lemma small (h : JSmall m f x) : jnorm m f x ≺[poly] 1 := h.bound.2 trivial
lemma of_small (hc : Ev (ContDiffAt ℝ m f x)) (h : jnorm m f x ≺[poly] 1) :
    JSmall m f x := ⟨hc, h.bound, fun _ => h⟩

lemma of_bound {a : Hy ℝ} (ha : AtMost p a) (hf : JetAt poly m a f x) :
    JAt p m f x :=
  ⟨hf.cd, ha.mono hf.bound⟩

lemma weaken (h : JAt p m f x) (qp : q → p) : JAt q m f x :=
  ⟨h.cd, h.bound.weaken qp⟩

lemma zero : JAt (F := F) p m 0 x :=
  of_bound .zero .zero

lemma value (h : JAt p m f x) : AtMost p ‖f x‖ :=
  h.bound.mono h.self.val

lemma of_le (h : JAt p m f x) (le : n ≤ m) : JAt p n f x :=
  of_bound h.bound (h.self.of_le (.of_forall le))

lemma congr (h : JAt p m f x) (he : Ev (g =ᶠ[𝓝 x] f)) : JAt p m g x :=
  of_bound h.bound (h.self.congr he)

lemma iter (h : JAt p m f x) (le : n ≤ m) :
    AtMost p ‖iteratedFDeriv ℝ n f x‖ :=
  h.bound.mono (h.self.iter (.of_forall le))

lemma deriv (h : JAt p (m+1) f x) : JAt p m (fderiv ℝ f) x :=
  of_bound h.bound h.self.fderiv

lemma add (hf : JAt p m f x) (hg : JAt p m g x) : JAt p m (f+g) x := by
  rcases poly.total (jnorm m f x) (jnorm m g x) with h|h
  · exact of_bound hg.bound ((hf.self.mono h).add hg.self)
  · exact of_bound hf.bound (hf.self.add (hg.self.mono h))

lemma neg (h : JAt p m f x) : JAt p m (-f) x :=
  of_bound h.bound h.self.neg

lemma sub (hf : JAt p m f x) (hg : JAt p m g x) : JAt p m (f-g) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma app {f : Hy (E → F →L[ℝ] G)} (hf : JAt p m f x) (hg : JAt q m g x) :
    JAt (p ∨ q) m (fun y => f y (g y)) x :=
  of_bound (hf.bound.mul hg.bound) (hf.self.clm_apply hg.self (.const _))

lemma map (h : JAt p m f x) (L : F →L[ℝ] G) : JAt p m (L ∘ f) x :=
  of_bound h.bound (by simpa only [one_mul, Function.comp_def] using h.self.clm_comp (L := L) (.const _))

lemma const_smul {c : Hy ℝ} (hc : AtMost q c) (hf : JAt p m f x) :
    JAt (q ∨ p) m (c • f) x :=
  of_bound (hc.mul hf.bound) (hf.self.const_smul .rfl)

end JAt

section Single
variable [UIdx] {s : Finset ℕ} {x : E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma coef_apply (s : Finset ℕ) (f : Cu (E → F)) (x : E) :
    coef s f x = coef s (f x) :=
  (coef_map s (LinearMap.proj x : (E → F) →ₗ[ℝ] F) f).symm

omit [UIdx] in
lemma eventually_cube {ι : Type} {l : Filter ι} {p : Cu (ι → Prop)}
    (h : OnCube s (∀ᶠ i in l, p i)) : ∀ᶠ i in l, OnCube s (p i) := by
  simp only [onCube_iff, ← mem_powerset]
  exact (eventually_all_finset _).mpr (fun _ ht => h.vertex (mem_powerset.mp ht))

omit [NormedSpace ℝ E] in
lemma coef_congr_germ {f g : Cu (E → F)} (h : OnCube s (f =ᶠ[𝓝 x] g)) :
    coef s f =ᶠ[𝓝 x] coef s g := by
  filter_upwards [eventually_cube h] with y hy
  rw [coef_apply, coef_apply, coef_congr hy]

private def weight (s t : Finset ℕ) : ℝ :=
  (step ^ s.card)⁻¹ * (((-1 : ℤ) ^ (s \ t).card : ℤ) : ℝ)

private lemma coef_sum {G : Type} [AddCommGroup G] [Module ℝ G] (s : Finset ℕ) (g : Cu G) :
    coef s g = ∑ t ∈ s.powerset, weight s t • vertex t g := by
  simp only [coef_eq, cdif, smul_sum, weight, mul_smul, Int.cast_smul_eq_zsmul]

variable {f : Cu (E → F)}

lemma coef_cd (h : OnCube s (ContDiffAt ℝ m f x)) :
    ContDiffAt ℝ m (coef s f) x := by
  rw [coef_sum]
  simp only [sum_fn]
  exact ContDiffAt.sum (fun t ht => (h.vertex (mem_powerset.mp ht)).const_smul (weight s t))

lemma iterated_coef (h : OnCube s (ContDiffAt ℝ m f x)) :
    iteratedFDeriv ℝ m (coef s f) x = coef s (iteratedFDeriv ℝ m f x) := by
  rw [coef_sum, coef_sum, iteratedFDeriv_sum_apply]
  · exact sum_congr rfl (fun _ ht => iteratedFDeriv_const_smul_apply (h.vertex (mem_powerset.mp ht)))
  · exact fun t ht => (h.vertex (mem_powerset.mp ht)).const_smul (weight s t)

lemma deriv_coef {z : ℝ} {f : Cu (ℝ → F)} {d : Cu F}
    (h : OnCube s (HasDerivAt f d z)) :
    HasDerivAt (coef s f) (coef s d) z := by
  rw [coef_sum, coef_sum]
  exact HasDerivAt.sum (fun t ht => (h.vertex (mem_powerset.mp ht)).const_smul (weight s t))

lemma fderiv_coef (h : OnCube s (DifferentiableAt ℝ f x)) :
    fderiv ℝ (coef s f) x = coef s (fderiv ℝ f x) := by
  rw [coef_sum, coef_sum]
  refine HasFDerivAt.fderiv (HasFDerivAt.sum ?_)
  exact fun t ht => (h.vertex (mem_powerset.mp ht)).hasFDerivAt.const_smul (weight s t)

lemma fderiv_coef_germ (h : OnCube s (ContDiffAt ℝ 1 f x)) :
    fderiv ℝ (coef s f) =ᶠ[𝓝 x] coef s (fderiv ℝ f) := by
  have : OnCube s (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) :=
    fun _ ht => ((h ht).eventually (by decide)).mono fun _ h => h.differentiableAt one_ne_zero
  filter_upwards [eventually_cube this] with y hy
  rw [coef_apply, fderiv_coef hy]

end Single

/-- Coefficient jets modest, tiny if p. -/
structure JBound (p : Prop) (s : Finset ℕ) (m : ℕ) (f : HC (E → F)) (x : Hy E) : Prop where
  cd : Ev (OnCube s (ContDiffAt ℝ m f x))
  cost : ∀ t ⊆ s, JAt p m (coef t f) x

abbrev JRegular (s : Finset ℕ) (m : ℕ) (f : HC (E → F)) (x : Hy E) :=
  JBound False s m f x
abbrev JZero (s : Finset ℕ) (m : ℕ) (f : HC (E → F)) (x : Hy E) :=
  JBound True s m f x

variable {s t : Finset ℕ} {i : ℕ}

namespace JBound
variable {f g : HC (E → F)} {x : Hy E}

lemma coeff (h : JBound p s m f x) (t : Finset ℕ) (ht : t ⊆ s) :
    JetAt poly m 1 (coef t f) x := (h.cost _ ht).jet

lemma tiny (h : JZero s m f x) (t : Finset ℕ) (ht : t ⊆ s) :
    JSmall m (coef t f) x := h.cost _ ht

lemma weaken (h : JBound p s m f x) (qp : q → p) : JBound q s m f x :=
  ⟨h.cd, fun _ ht => (h.cost _ ht).weaken qp⟩

lemma regular (h : JBound p s m f x) : JRegular s m f x := h.weaken False.elim

lemma subset (h : JBound p s m f x) (ht : t ⊆ s) : JBound p t m f x :=
  ⟨h.cd.mono fun h => h.subset ht, fun _ hu => h.cost _ (hu.trans ht)⟩

lemma of_le (h : JBound p s m f x) (le : n ≤ m) : JBound p s n f x :=
  ⟨h.cd.mono (fun h _ ht => (h ht).of_le (Nat.cast_le.mpr le)), fun _ ht => (h.cost _ ht).of_le le⟩

lemma congr (h : JBound p s m f x) (he : Ev (OnCube s (g =ᶠ[𝓝 x] f))) :
    JBound p s m g x where
  cd := (h.cd.and he).mono (fun h _ ht => (h.1 ht).congr_of_eventuallyEq (h.2 ht))
  cost _ ht := (h.cost _ ht).congr (he.mono fun h => coef_congr_germ (h.subset ht))

lemma add (hf : JBound p s m f x) (hg : JBound p s m g x) :
    JBound p s m (f+g) x where
  cd := (hf.cd.and hg.cd).mono fun h _ ht => (h.1 ht).add (h.2 ht)
  cost _ ht := by simpa only [coef_add] using (hf.cost _ ht).add (hg.cost _ ht)

lemma sub (hf : JBound p s m f x) (hg : JBound p s m g x) :
    JBound p s m (f-g) x where
  cd := (hf.cd.and hg.cd).mono fun h _ ht => (h.1 ht).sub (h.2 ht)
  cost _ ht := by simpa only [coef_sub] using (hf.cost _ ht).sub (hg.cost _ ht)

lemma base (h : JBound p s m f x) : JAt p m (vertex ∅ f) x := by
  simpa only [coef_empty] using h.cost ∅ (empty_subset _)

lemma of_JAt {f : Hy (E → F)} (h : JAt p m f x) : JBound p s m f x where
  cd := h.cd.mono fun h _ _ => h
  cost t _ := by
    rcases t.eq_empty_or_nonempty with rfl|ht
    · simpa only [coef_empty, vertex] using h
    simp only [coef_const, ht]
    exact JAt.zero

lemma const_smul (h : JBound p s m f x) {c : Hy ℝ} (hc : AtMost q c) :
    JBound (q ∨ p) s m (c • f) x where
  cd := h.cd.mono fun h _ ht => (h ht).const_smul c
  cost _ ht := by simpa only [coef_smul] using (h.cost _ ht).const_smul hc

lemma diff (h : JBound p (insert i s) m f x) (hi : i ∉ s) :
    JBound p s m (delta i f) x where
  cd := by
    filter_upwards [h.cd] with _ h
    have h' : OnCube (insert i s) (ContDiffAt ℝ m (cshift {i} f) x) :=
      h.shift (singleton_subset_iff.mpr (mem_insert_self ..))
    intro _ ht
    have ht' := ht.trans (subset_insert i s)
    exact ((h' ht').sub (h ht')).const_smul step⁻¹
  cost t ht := by
    have ht' : i ∉ t := fun he => hi (ht he)
    exact (h.cost _ (insert_subset_insert i ht)).congr
      (.of_forall (Filter.EventuallyEq.of_eq (coef_insert ht' _).symm))

lemma shift (h : JBound p (insert i s) m f x) (hi : i ∉ s) :
    JBound p s m (cshift {i} f) x := by
  simp only [shift_delta]
  exact (h.subset (subset_insert ..)).add
    (((h.diff hi).const_smul (show AtMost False step from ⟨step_tiny.bound, False.elim⟩)).weaken Or.inr)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma delta_fun_app [UIdx] (i : ℕ) (f : Cu (E → F →L[ℝ] G))
    (g : Cu (E → F)) [CIdx] :
    delta i (fun y => f y (g y)) = (fun y => f y (delta i g y)) +
      (fun y => delta i f y (cshift {i} g y)) :=
  funext fun y => delta_app i (f y) (g y)

lemma app_or {f : HC (E → F →L[ℝ] G)} (hf : JBound p s m f x) (hg : JBound q s m g x) :
    JBound (p ∨ q) s m (fun y => f y (g y)) x where
  cd := (hf.cd.and hg.cd).mono fun h _ ht => (h.1 ht).clm_apply (h.2 ht)
  cost t ht := by
    induction t using Finset.induction_on generalizing s f g with
    | empty =>
      simp only [coef_empty]
      exact hf.base.app hg.base
    | @insert i t hi ih =>
      have f0 := hf.subset ht
      have g0 := hg.subset ht
      have h := (ih (f0.subset (subset_insert ..)) (g0.diff hi) (Subset.refl t)).add
        (ih (f0.diff hi) (g0.shift hi) (Subset.refl t))
      refine h.congr (.of_forall ?_)
      intro
      apply EventuallyEq.of_eq
      rw [coef_insert hi]
      simp only [delta_fun_app, coef_add]

lemma app {f : HC (E → F →L[ℝ] G)} (hf : JBound p s m f x) (hg : JRegular s m g x) :
    JBound p s m (fun y => f y (g y)) x :=
  (hf.app_or hg).weaken Or.inl

lemma app_right {f : HC (E → F →L[ℝ] G)} (hf : JRegular s m f x) (hg : JBound p s m g x) :
    JBound p s m (fun y => f y (g y)) x :=
  (hf.app_or hg).weaken Or.inr

lemma map (h : JBound p s m f x) (L : F →L[ℝ] G) : JBound p s m (fun y => L (f y)) x where
  cd := h.cd.mono fun h _ ht => L.contDiff.comp_contDiffAt x (h ht)
  cost t ht := ((h.cost _ ht).map L).congr (.of_forall (by
    intro; apply EventuallyEq.of_eq; funext y; rw [coef_apply, Function.comp_apply, coef_apply, coef_map]))

lemma pair {g : HC (E → G)} (hf : JBound p s m f x) (hg : JBound p s m g x) :
    JBound p s m (fun y => (f y, g y)) x :=
  ((hf.map (ContinuousLinearMap.inl ℝ F G)).add
    (hg.map (ContinuousLinearMap.inr ℝ F G))).congr
      (.of_forall (fun _ => EventuallyEq.of_eq (funext (by intro; simp))))

lemma value (h : JBound p s m f x) (ht : t ⊆ s) : AtMost p ‖coef t (f x)‖ := by
  simpa only [coef_apply] using (h.cost _ ht).value

lemma val (h : JBound p s m f x) : Regular s (f x) :=
  fun _ ht => (h.value ht).1

lemma val_zero (h : JZero s m f x) : Match s (f x) 0 := by
  intro t ht
  simpa only [coef_zero, close_zero] using (h.value ht).2 trivial

lemma iter (h : JBound p s m f x) (le : n ≤ m) (ht : t ⊆ s) :
    AtMost p ‖coef t (iteratedFDeriv ℝ n f x)‖ := by
  refine ((h.cost _ ht).iter le).of_le (.of_forall (norm_nonneg _)) ?_
  filter_upwards [(h.of_le le).cd] with _ hc
  rw [iterated_coef (hc.subset ht)]

lemma iter_regular (h : JBound p s m f x) (le : n ≤ m) :
    Regular s (iteratedFDeriv ℝ n f x) :=
  fun _ ht => (h.iter le ht).1

lemma iter_zero (h : JZero s m f x) (le : n ≤ m) :
    Match s (iteratedFDeriv ℝ n f x) 0 := by
  intro t ht
  simpa only [coef_zero, close_zero] using (h.iter le ht).2 trivial

lemma deriv (h : JBound p s (m+1) f x) : JBound p s m (fderiv ℝ f) x where
  cd := h.cd.mono fun h _ ht => (h ht).fderiv_right (by simp)
  cost t ht := (h.cost t ht).deriv.congr (by
    filter_upwards [h.cd] with _ hc
    exact (fderiv_coef_germ (s:=t) (f:=f) (fun _ hu => (hc (hu.trans ht)).of_le (by simp))).symm)

lemma of_zero (hc : Ev (OnCube s (ContDiffAt ℝ 0 f x)))
    (hv : ∀ t ⊆ s, AtMost p ‖coef t (f x)‖) :
    JBound p s 0 f x where
  cd := by simpa
  cost t ht := by
    constructor
    · refine hc.mono fun h => coef_cd ?_
      simpa using h.subset ht
    · simpa only [jnorm_zero, coef_apply] using hv t ht

lemma of_succ (hc : Ev (OnCube s (ContDiffAt ℝ (m+1 : ℕ) f x)))
    (hv : ∀ t ⊆ s, AtMost p ‖coef t (f x)‖)
    (hd : JBound p s m (fderiv ℝ f) x) :
    JBound p s (m+1) f x where
  cd := hc
  cost t ht := by
    refine ⟨hc.mono fun h => coef_cd (h.subset ht), ?_⟩
    have he : Ev (fderiv ℝ (coef t f) =ᶠ[𝓝 x] coef t (fderiv ℝ f)) :=
      hc.mono fun h => fderiv_coef_germ fun _ hu => (h (hu.trans ht)).of_le (by simp)
    simpa only [jnorm_succ', coef_apply] using (hv t ht).sup ((hd.cost t ht).congr he).bound

end JBound

/-! ## Mean value -/

def Sized (p : Prop) (s : Finset ℕ) (x : HC E) :=
  ∀ t ⊆ s, AtMost p ‖coef t x‖

namespace Sized
variable {x y : HC E}

lemma reg (h : Sized p s x) : Regular s x := fun t ht => (h t ht).1

lemma tiny (h : Sized p s x) (hp : p) : Match s x 0 := by
  intro t ht
  simpa only [coef_zero, close_zero] using (h t ht).2 hp

lemma intro (h : Regular s x) (g : p → Match s x 0) : Sized p s x := by
  refine fun t ht => ⟨h t ht, fun hp => ?_⟩
  simpa only [coef_zero, close_zero] using g hp t ht

lemma add (h : Sized p s x) (g : Sized p s y) : Sized p s (x+y) := by
  refine intro (h.reg.add g.reg) fun hp => ?_
  simpa only [add_zero] using (h.tiny hp).add (g.tiny hp)

lemma app {f : HC (E →L[ℝ] F)} (h : Sized p s f) (hx : Regular s x) :
    Sized p s (f x) := by
  refine intro (h.reg.app hx) fun hp => ?_
  simpa using (h.tiny hp).app (.refl x) (.const _) hx

lemma congr (h : Sized p s x) (he : Ev (OnCube s (x = y))) : Sized p s y :=
  intro (h.reg.congr he) (fun hp => (Match.of_ev he).symm.trans (h.tiny hp))

lemma insert (hi : i ∉ s) (h : Sized p s x) (hd : Sized p s (delta i x)) :
    Sized p (insert i s) x := by
  refine intro ((regular_insert hi).mpr ⟨h.reg, hd.reg⟩) fun hp => ?_
  exact (match_insert hi).mpr ⟨h.tiny hp, by simpa [delta, cshift] using hd.tiny hp⟩

private lemma mean_exists (f d : ℝ → E)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (d t) t) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ‖f 1-f 0‖ ≤ 2 * ‖d t‖ := by
  by_contra! h'
  have g := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (C := ‖f 1 - f 0‖ / 2) (fun t ht => (h t ht).hasDerivWithinAt)
    (fun t ht => by linarith [h' t ⟨ht.1, ht.2.le⟩])
  linarith [h' 0 (by simp), norm_nonneg (d 0)]

lemma mean_value {f d : HC (ℝ → E)}
    (h : ∀ u : Hy ℝ, Ev (u ∈ Set.Icc (0:ℝ) 1) →
      Ev (OnCube s (HasDerivAt f (d u) u)) ∧ Sized p s (d u)) :
    Sized p s (f 1 - f 0) := by
  intro t ht

  have hd : Ev (∀ u ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt (coef t f) (coef t (d u)) u) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu =>
      (h u hu).1.mono fun h => deriv_coef (h.subset ht)
  obtain ⟨u, hu⟩ := ev_exists.mp (hd.mono fun hd => mean_exists _ _ hd)
  refine ((h u hu.left).2 t ht).mono ?_
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans
    (Budget.Bound.mul_left (.const 2) .rfl)
  simp only [coef_apply] at hu
  simpa only [coef_sub] using hu.right

end Sized

lemma match_zero_sub {x y : HC E} : Match s (x-y) 0 ↔ Match s x y := by
  simp only [Match, Close, coef_sub, coef_zero, sub_zero]

lemma Match.sub_zero_match {x y : HC E} (h : Match s x y) : Match s (x-y) 0 :=
  match_zero_sub.mpr h

lemma Match.app_zero {f : HC (E →L[ℝ] F)} {x : HC E} (hf : Regular s f)
    (h : Match s x 0) : Match s (f x) 0 := by
  simpa only [map_zero] using (Match.refl _).app h hf (.const _)

lemma Sized.of_tiny {x : HC E} (h : Match s x 0) : Sized True s x :=
  .intro (h.regular (.const _)) (fun _ => h)

lemma Match.const_smul_zero {x : HC E} (h : Match s x 0) {c : Hy ℝ}
    (hc : Modest c) : Match s (c • x) 0 := by
  intro t ht
  have ha : ‖coef t x‖ ≺[poly] 1 := by simpa only [coef_zero, close_zero] using h t ht
  unfold Modest at hc
  simp only [coef_zero, coef_smul, close_zero, norm_smul]
  ugrow [ha, hc]

/-- Path of regular cubes in one tiny halo. -/
private lemma line
    {x v : HC E} {c u : Hy ℝ} (hx : Regular s x) (hv : Match s (c • v) 0)
    (hu : Ev (u ∈ Set.Icc (0:ℝ) 1)) :
    Regular s (x + u • (c • v)) ∧ Match s (x + u • (c • v)) x := by
  have hm : Modest u :=
    .of_bound .rfl (hu.mono fun h => by simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2)
  have e : Match s (x+u • (c • v)) x := by
    simpa only [add_zero] using (Match.refl x).add (hv.const_smul_zero hm)
  exact ⟨e.regular hx, e⟩

private lemma sec_est {f : HC (E → F)} {x v : HC E} {z : HC F} {c : Hy ℝ}
    (hc : Ev (c ≠ 0))
    (h : ∀ u : Hy ℝ, Ev (u ∈ Set.Icc (0:ℝ) 1) →
      Ev (OnCube s (DifferentiableAt ℝ f (x + u • (c • v)))) ∧
      Sized p s (fderiv ℝ f (x + u • (c • v)) v - z)) :
    Sized p s (c⁻¹ • (f (x + c • v)-f x) - z) := by
  let g : HC (ℝ → F) := fun u => c⁻¹ • (f (x + u • (c • v)) - f x) - u • z
  have : Sized p s (g 1 - g 0) := by
    refine Sized.mean_value (d := fun u => fderiv ℝ f (x + u • (c • v)) v - z) ?_
    intro u hu
    refine ⟨?_,(h u hu).2⟩
    filter_upwards [(h u hu).1, hc] with _ hf hc
    intro _ he
    have lin (w : E) : HasDerivAt (fun t : ℝ => x + t • w) w u := by
      simpa only [one_smul] using ((hasDerivAt_id' u).smul_const w).const_add x
    have d := (((hf he).hasFDerivAt.comp_hasDerivAt u (lin (c • v))).sub_const (f x)).const_smul (c⁻¹)
    rw [map_smul, inv_smul_smul₀ hc] at d
    refine d.sub ?_
    simpa only [one_smul] using (hasDerivAt_id' u).smul_const z
  simpa [g] using this

/-! ## Evaluation at cubes -/

def LocalJ (p : Prop) (s : Finset ℕ) (m : ℕ) (f : HC (E → F)) (o : Hy E) : Prop :=
  ∀ y : Hy E, Close y o → JBound p s m f y

namespace LocalJ

variable {o o' : Hy E} {x : HC E} {f : HC (E → F)}

lemma move (h : LocalJ p s m f o) (e : Close o' o) : LocalJ p s m f o' :=
  fun _ hy => h _ (hy.trans e)

lemma of_le (h : LocalJ p s m f o) (le : n ≤ m) : LocalJ p s n f o :=
  fun y hy => (h y hy).of_le le

lemma deriv (h : LocalJ p s (m+1) f o) : LocalJ p s m (fderiv ℝ f) o :=
  fun y hy => (h y hy).deriv

lemma cd (h : LocalJ p s m f (vertex ∅ x)) (hx : Regular s x) :
    Ev (OnCube s (ContDiffAt ℝ m f x)) :=
  ev_cube.mpr fun _ ht =>
    (h _ (hx.close_vertex ht)).cd.mono fun h => h.vertex ht

lemma differentiable (h : LocalJ p s (m+1) f (vertex ∅ x)) (hx : Regular s x) :
    Ev (OnCube s (DifferentiableAt ℝ f x)) :=
  (h.cd hx).mono fun h _ he => (h he).differentiableAt (by simp)

private lemma diff (h : LocalJ p (insert i s) m f o) (hi : i ∉ s) :
    LocalJ p s m (delta i f) o :=
  fun y hy => (h y hy).diff hi

lemma subset (h : LocalJ p s m f o) (ht : t ⊆ s) : LocalJ p t m f o :=
  fun y hy => (h y hy).subset ht

private lemma split [UIdx] (i : ℕ) (f : Cu (E → F)) (x : Cu E) [CIdx] :
    delta i (f x) =
       step⁻¹ • (f (x + step • delta i x) - f x) + delta i f (cshift {i} x) := by
  rw [← shift_delta]
  let a : F := f x
  let b : F := f (cshift {i} x)
  let c : F := cshift {i} (f x)
  change step⁻¹ • (c-a) = step⁻¹ • (b-a) + step⁻¹ • (c-b)
  rw [← smul_add]
  congr 1
  abel

lemma eval (h : LocalJ p s s.card f (vertex ∅ x)) (hx : Regular s x) :
    Sized p s (f x) := by
  induction s using Finset.induction_on generalizing x F with
  | empty =>
    intro t ht
    have := Finset.subset_empty.mp ht
    subst t
    simpa only [coef_empty, vertex] using (h _ .rfl).base.value
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at h
    have hx₀ := hx.subset (subset_insert ..)
    have v := hx.diff hi
    have h₀ := h.subset (subset_insert ..)
    refine Sized.insert hi (ih (h₀.of_le (Nat.le_succ _)) hx₀) ?_
    have sec : Sized p s (step⁻¹ • (f (x + step • delta i x) - f x) - 0) := by
      refine sec_est (.of_forall step_pos.ne') ?_
      intro u hu
      obtain ⟨hr, he⟩ := line hx₀ v.step_smul hu
      have hh := h₀.move he.base
      simp only [sub_zero]
      exact ⟨hh.differentiable hr, (ih hh.deriv hr).app v⟩
    simp only [sub_zero] at sec
    have h' := ((h.diff hi).of_le (Nat.le_succ _)).move (hx.match_shift hi).base
    exact (sec.add (ih h' (hx.shift hi))).congr (.of_forall (fun _ => (split i f x).symm))

end LocalJ

lemma Regular.apply {x : HC E} {f : HC (E → F)} (hx : Regular s x)
    (hf : LocalJ False s s.card f (vertex ∅ x)) : Regular s (f x) :=
  (hf.eval hx).reg

lemma Regular.apply_zero {x : HC E} {f : HC (E → F)} (hx : Regular s x)
    (hf : LocalJ True s s.card f (vertex ∅ x)) : Match s (f x) 0 :=
  (hf.eval hx).tiny trivial

lemma Match.apply_right {x y : HC E} {f : HC (E → F)} (e : Match s x y)
    (hy : Regular s y) (hf : LocalJ False s (s.card+1) f (vertex ∅ y)) :
    Match s (f x) (f y) := by
  have v := e.sub_zero_match
  have v' : Match s ((1:ℝ) • (x-y)) 0 := by simpa
  have hr : Sized True s ((1:ℝ)⁻¹ • (f (y+ (1:ℝ) • (x-y)) - f y) - 0) := by
    refine sec_est (.of_forall one_ne_zero) ?_
    intro u hu
    obtain ⟨hr, he⟩ := line hy v' hu
    have hh := hf.move he.base
    simp only [sub_zero]
    exact ⟨hh.differentiable hr, Sized.of_tiny (Match.app_zero (hr.apply hh.deriv) v)⟩
  apply match_zero_sub.mp
  simpa using hr.tiny trivial

lemma Regular.delta_apply {x : HC E} {f : HC (E → F)} (hi : i ∉ s)
    (hx : Regular (insert i s) x)
    (hf : LocalJ False (insert i s) (s.card+2) f (vertex ∅ x)) :
    Match s (delta i (f x)) (fderiv ℝ f x (delta i x) + delta i f x) := by
  have h := hx.subset (subset_insert ..)
  have h' := hf.subset (subset_insert ..)
  have v := hx.diff hi
  have hD := h.apply (h'.deriv.of_le (Nat.le_succ _))
  have sec : Sized True s (step⁻¹ • (f (x + step • delta i x) - f x) - fderiv ℝ f x (delta i x)) := by
    refine sec_est (.of_forall step_pos.ne') ?_
    intro u hu
    obtain ⟨hr, he⟩ := line h v.step_smul hu
    refine ⟨(h'.move he.base).differentiable hr, ?_⟩
    exact Sized.of_tiny (((he.apply_right h h'.deriv).app .rfl hD v).sub_zero_match)
  have e := match_zero_sub.mp (sec.tiny trivial)
  have e' := (hx.match_shift hi).apply_right h ((hf.diff hi).of_le (Nat.le_succ _))
  exact (Match.of_ev (.of_forall (fun _ => LocalJ.split i f x))).trans (e.add e')

namespace JBound

variable {f : HC (E → F)} {g : HC (F → G)} {x : Hy E}

/-- Outer cube modest (or tiny) on the halo and inner modest at
a point. -/
lemma comp (hf : JRegular s m f x)
    (hg : LocalJ p s (s.card + m) g (vertex ∅ (f x))) :
    JBound p s m (g ∘ f) x := by
  induction m generalizing G with
  | zero =>
    have hc := hg.of_le (Nat.zero_le _) |>.cd hf.val
    refine of_zero ?_ (hg.eval hf.val)
    filter_upwards [hc, hf.cd] with _ hc hd
    rw [Nat.cast_zero] at *
    exact fun _ ht => (hc ht).comp _ (hd ht)
  | succ m ih =>
    have hc := (hg.of_le (show m+1 ≤ _ by omega)).cd hf.val
    refine of_succ ((hc.and hf.cd).mono fun h _ ht => (h.1 ht).comp _ (h.2 ht))
      ((hg.of_le (by omega)).eval hf.val) ?_
    let L : (F →L[ℝ] G) →L[ℝ] (E →L[ℝ] F) →L[ℝ] E →L[ℝ] G :=
      ContinuousLinearMap.compL ℝ E F G
    have hD := ih (hf.of_le (Nat.le_succ _)) hg.deriv
    refine ((hD.map L).app hf.deriv).congr ?_
    filter_upwards [hc, hf.cd] with _ hc hd
    intro _ ht
    have nz : ((m+1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
    filter_upwards [(hd ht).eventually (by simp),
      (hd ht).continuousAt.eventually ((hc ht).eventually (by simp))]
      with y hy hz
    exact fderiv_comp _ (hz.differentiableAt nz) (hy.differentiableAt nz)

end JBound

namespace LocalJ

variable {x : Hy E} {f : HC (E → F)}

lemma close (h : LocalJ False s 1 f x) {y : Hy E} (e : Close y x) :
    Match s (f y) (f x) := by
  have v : Close (y-x) 0 := by simpa only [sub_self] using e.sub (.refl x)
  have hr : Sized True s ((1:ℝ)⁻¹ • (f (x + (1:ℝ) • (y-x)) - f x) - 0) := by
    refine sec_est (.of_forall one_ne_zero) ?_
    intro u hu
    have hm : Modest u :=
      .of_bound .rfl (hu.mono fun h => by simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2)
    simp only [one_smul, sub_zero]
    have hz : Close (x + u • (y-x)) x := by
      have he := (Match.of_close (s := s) v).const_smul_zero hm
      simpa only [add_zero, vertex] using (Close.refl x).add he.base
    have hD := h _ hz
    exact ⟨hD.cd.mono (fun h _ ht => (h ht).differentiableAt (by simp)),
      Sized.of_tiny (Match.app_zero hD.deriv.val (.of_close v))⟩
  apply match_zero_sub.mp
  simpa using hr.tiny trivial

lemma local_zero (h : LocalJ False s (m+1) f x) (hx : JZero s m f x) :
    LocalJ True s m f x := by
  intro y e
  induction m generalizing F with
  | zero =>
    refine JBound.of_zero ?_ (Sized.of_tiny ((h.close e).trans hx.val_zero))
    simpa using ((h y e).of_le (Nat.zero_le _)).cd
  | succ m ih =>
    have eq := (h.of_le (show 1 ≤ _ by omega)).close e
    exact JBound.of_succ ((h y e).of_le (Nat.le_succ _)).cd
      (Sized.of_tiny (eq.trans hx.val_zero)) (ih h.deriv hx.deriv)

lemma const {f : Hy (E → F)} (h : ∀ y, Close y x → JAt p m f y) :
    LocalJ p s m f x :=
  fun _ e => JBound.of_JAt (h _ e)

end LocalJ

omit [NormedSpace ℝ E] in
lemma Close.tendsto {x : Hy E} {a : E} (e : Close x a) : Tendsto (fun i => @x i) uf (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [(Budget.StrictBound.strict e).lt_mul he] with _ h
  simpa [dist_eq_norm] using h

lemma localJ_const {a : E} {f : E → F} (hf : ContDiffAt ℝ m f a) :
    LocalJ False s m (fun t => f t) a :=
  LocalJ.const <| by
    intro y e
    refine .of_jet ?_
    refine JetAt.of_bound (.const (jnorm m f a + 1)) ?_
    have ha : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ m f x ∧ jnorm m f x ≤ jnorm m f a + 1 :=
      (hf.eventually (by simp)).and
        (hf.continuousAt_jnorm.eventually (ge_mem_nhds (by linarith)))
    exact e.tendsto.eventually ha

lemma Regular.smooth {a : E} {f : E → F} {x : HC E}
    (h : Regular s x) (e : Close (vertex ∅ x) a) (hf : ContDiffAt ℝ s.card f a) :
    Regular s (f x) :=
  h.apply ((localJ_const hf).move e)

lemma Match.smooth {a : E} {f : E → F} {x y : HC E}
    (h : Match s x y) (hy : Regular s y) (e : Close (vertex ∅ y) a)
    (hf : ContDiffAt ℝ (s.card+1 : ℕ) f a) :
    Match s (f x) (f y) :=
  h.apply_right hy ((localJ_const hf).move e)

/-! ## Top extraction -/

lemma Match.coeff {x y : HC E} (e : Match s x y) :
    Close (coef s x) (coef s y) := e _ (Subset.refl s)

private lemma strict_insert {s t : Finset ℕ} (hi : i ∉ s) (ht : t ⊂ s) :
    insert i t ⊂ insert i s :=
  ⟨insert_subset_insert i ht.1, fun h =>
    ht.2 (fun _ hj => (mem_insert.mp (h (mem_insert_of_mem hj))).resolve_left
      (by rintro rfl; contradiction))⟩

lemma match_app_top {f : HC (E →L[ℝ] F)} {v : HC E} (hf : Regular s f) (hv : Regular s v)
    (h : ∀ t, t ⊂ s → Match t v 0) :
    Match s (f v) (vertex ∅ f v) := by
  induction s using Finset.induction_on generalizing v with
  | empty => exact match_empty.mpr .rfl
  | @insert i s hi ih =>
    have hz := h s (ssubset_insert hi)
    have hf₀ := hf.subset (subset_insert ..)
    refine (match_insert hi).mpr ⟨?_,?_⟩
    · exact (Match.app_zero hf₀ hz).trans
        (Match.app_zero (.of_modest hf.base) hz).symm
    refine (hf.delta_app hv hi).trans ?_
    have hp : ∀ t, t ⊂ s → Match t (delta i v) 0 := by
      intro t ht
      simpa only [delta, cshift, vertex, sub_self, smul_zero] using
        (h _ (strict_insert hi ht)).diff (fun he => hi (ht.1 he))
    have g := (ih hf₀ (hv.diff hi) hp).add (Match.app_zero (hf.diff hi) hz)
    simpa only [add_zero, delta, map_smul, map_sub, cshift, vertex] using g

lemma match_apply_top (hs : s.Nonempty) {x y : HC E} {f : HC (E → F)}
    (hf : LocalJ False s (s.card+1) f (vertex ∅ y))
    (hx : Regular s x) (hy : Regular s y) (he : ∀ t, t ⊂ s → Match t x y) :
    Match s (f x - f y) ((vertex ∅ (fderiv ℝ f y)) (x-y)) := by
  have hD := hy.apply hf.deriv
  have hv := hx.sub hy
  have e₀ := (he ∅ (empty_ssubset.mpr hs)).sub_zero_match.base
  have result : Sized True s ((1:ℝ)⁻¹ • (f (y + (1:ℝ) • (x-y)) - f y) -
      (vertex ∅ (fderiv ℝ f y)) (x-y)) := by
    refine sec_est (.of_forall one_ne_zero) ?_
    intro u hu
    simp only [one_smul]
    have hm : Modest u :=
      .of_bound .rfl (hu.mono fun h => by simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2)
    let z : HC E := y + u • (x-y)
    have hz : Regular s z := hy.add (.const_smul hm hv)
    have ez : Close (vertex ∅ z) (vertex ∅ y) := by
      have eh := ((Match.of_close (s := s) e₀).const_smul_zero hm).base
      simpa only [add_zero, z, vertex] using (Close.refl (vertex ∅ y)).add eh
    refine ⟨(hf.move ez).differentiable hz, ?_⟩
    have ed : Close (vertex ∅ (fderiv ℝ f z)) (vertex ∅ (fderiv ℝ f y)) :=
      ((hf.deriv.of_le hs.card_pos).close ez).base
    have md := match_app_top (hz.apply (hf.move ez).deriv) hv
      (fun t ht => (he t ht).sub_zero_match)
    exact Sized.of_tiny (md.trans
      ((Match.of_close ed).app .rfl (.of_modest hD.base) hv)).sub_zero_match
  simpa using match_zero_sub.mp (result.tiny trivial)

lemma close_apply_top (hs : s.Nonempty) {x y : HC E} {f : HC (E → F)}
    (hf : LocalJ False s (s.card+1) f (vertex ∅ y))
    (hx : Regular s x) (hy : Regular s y) (he : ∀ t, t ⊂ s → Match t x y) :
    Close (coef s (f x - f y)) ((vertex ∅ (fderiv ℝ f y)) (coef s (x-y))) :=
  (match_apply_top hs hf hx hy he).coeff.trans (Close.of_ev (.of_forall (coef_map ..)))

section Delta
variable {A : Type} [AddCommGroup A] [Module ℝ A] [UIdx]

lemma delta_sub (i : ℕ) (x y : Cu A) [CIdx] :
    delta i (x-y) = delta i x - delta i y := by
  rw [delta, delta, delta,← smul_sub]
  change _ • ((cshift {i} x - cshift {i} y) - _) = _
  congr 1
  abel

lemma coef_singleton (i : ℕ) (x : Cu A) :
    coef {i} x = vertex ∅ (delta i x) :=
  (coef_insert (notMem_empty i) x).trans (coef_empty _)

lemma coef_two {i j : ℕ} (h : i ≠ j) (x : Cu A) :
    coef {i, j} x = vertex ∅ (delta j (delta i x)) :=
  (coef_insert (by simpa) x).trans (coef_singleton ..)
end Delta

/-! ## Two-axis coefficient transfer -/

namespace JBound
variable {f : HC (E → F →L[ℝ] G)} {v : HC (E → F)} {x : Hy E}

/-- Through the remaining axes, mixed coefficient extraction through one axis.
If the bottom face is tiny, we may freeze the linear map on that face. -/
lemma delta_pass (hi : i ∉ s)
    (hf : JRegular (insert i s) m f x) (hv : JRegular (insert i s) m v x)
    (h : JZero s m v x) :
    JZero s m (delta i (fun y => f y (v y)) - fun y => f y (delta i v y)) x := by
  have h' : JZero s m (cshift {i} v) x := by
    simp only [shift_delta]
    refine h.add ?_
    have ht : AtMost True step := ⟨step_tiny.bound, fun _ => step_tiny⟩
    exact ((hv.diff hi).const_smul ht).weaken Or.inl
  simp only [delta_fun_app, add_sub_cancel_left]
  exact (hf.diff hi).app_right h'

lemma delta_two_pass {j : ℕ} (hi : i ∉ insert j s) (hj : j ∉ s)
    (hf : JRegular (insert i (insert j s)) m f x)
    (hv : JRegular (insert i (insert j s)) m v x)
    (h₁ : JZero (insert i s) m v x)
    (h₂ : JZero (insert j s) m v x) :
    JZero s m (delta j (delta i (fun y => f y (v y))) -
      fun y => f y (delta j (delta i v) y)) x := by
  have d₁ := (delta_pass hi hf hv h₂).diff hj
  have d₂ := delta_pass hj (hf.subset (subset_insert ..)) (hv.diff hi)
    (h₁.diff (fun he => hi (mem_insert_of_mem he)))
  simpa only [delta_sub, sub_add_sub_cancel] using d₁.add d₂

end JBound

lemma Regular.delta_std {x : HC E} {a : E} {f : E → F}
    (hi : i ∉ s) (hx : Regular (insert i s) x)
    (e : Close (vertex ∅ x) a) (hf : ContDiffAt ℝ (s.card+2 : ℕ) f a) :
    Match s (delta i (f x)) (fderiv ℝ f x (delta i x)) := by
  have d := hx.delta_apply hi ((localJ_const hf).move e)
  simpa [delta, cshift, vertex] using d

/-- At an exact critical base point. -/
lemma Regular.hessian {x : HC E} {a : E} {f : E → F} {j : ℕ}
    (hij : i ≠ j) (hx : Regular {i, j} x)
    (e : Ev (vertex ∅ x = a)) (hf : ContDiffAt ℝ 3 f a)
    (ha : fderiv ℝ f a = 0) :
    Close (coef {i, j} (f x))
      (fderiv ℝ (fderiv ℝ f) a (coef {j} x) (coef {i} x)) := by
  have hi : i ∉ ({j} : Finset ℕ) := by simpa
  have hj := notMem_empty j
  have ea := Close.of_ev e
  have h₀ := hx.subset (subset_insert ..)
  have m := (hx.delta_std hi ea (f:=f) (by simpa)).diff hj
  have hd : ContDiffAt ℝ 2 (fderiv ℝ f) a := hf.fderiv_right (by decide)
  have r := h₀.smooth ea (hd.of_le (by simp))
  have m := m.trans (Regular.delta_app r (hx.diff hi) hj)
  have md := h₀.delta_std hj ea hd
  have hclose := m.base.trans ((Close.refl _).add (Close.app_left md.base (hx.diff hi).base))
  refine (Close.of_ev (.of_forall (coef_two hij _))).trans (hclose.trans (.of_ev ?_))
  filter_upwards [e] with _ he
  rw [coef_singleton, coef_singleton]
  change (fderiv ℝ f (vertex ∅ x) _ +
    (fderiv ℝ (fderiv ℝ f) (vertex ∅ x) _ _) : F) = _
  rw [he, ha, zero_apply, zero_add]
  rfl

/-! ## Additional constructors -/

lemma JAt.comp {f : Hy (E → F)} {g : Hy (F → G)} {x : Hy E}
    (hg : JAt p m g (f x)) (hf : JetAt poly m 1 f x) :
    JAt p m (g ∘ f) x :=
  JAt.of_bound hg.bound (hf.comp_left hg.self (.const m))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma coef_precomp [UIdx] (g : Cu (F → G)) (f : E → F) (s : Finset ℕ) :
    coef s (g ∘ f) = (coef s g) ∘ f := by
  ext
  rw [coef_apply, Function.comp_apply, coef_apply]
  rfl

lemma JBound.precomp {g : HC (F → G)} {f : Hy (E → F)} {x : Hy E}
    (hg : JBound p s m g (f x)) (hf : JetAt poly m 1 f x) :
    JBound p s m (g ∘ f) x where
  cd := (hg.cd.and hf.cd).mono fun h _ ht => (h.1 ht).comp _ h.2
  cost t ht := ((hg.cost t ht).comp hf).congr
    (.of_forall (EventuallyEq.of_eq (coef_precomp ..)))

lemma Regular.const_jet {v : HC F} (hv : Regular s v) (m : ℕ) (x : Hy E) :
    JRegular s m (fun _ => v) x where
  cd := .of_forall (fun _ => contDiffAt_const)
  cost t ht := by
    refine JAt.of_jet ((JetAt.const (hv t ht)).congr ?_)
    exact .of_forall (.of_forall (fun _ => coef_apply ..))

lemma JBound.of_cd {f : E → F} {x : E} (h : ContDiffAt ℝ m f x) (s : Finset ℕ) :
    JRegular s m (fun y => f y) x :=
  localJ_const h _ .rfl

lemma JBound.smul_or {f : HC (E → ℝ)} {g : HC (E → F)} {x : Hy E}
    (hf : JBound p s m f x) (hg : JBound q s m g x) :
    JBound (p ∨ q) s m (fun y => f y • g y) x :=
  (hf.map (ContinuousLinearMap.lsmul ℝ ℝ)).app_or hg

lemma JAt.of_iter {f : Hy (E → F)} {x : Hy E} (hc : Ev (ContDiffAt ℝ m f x))
    (h : ∀ k ≤ m, AtMost p ‖iteratedFDeriv ℝ k f x‖) :
    JAt p m f x := by
  refine ⟨hc,?_⟩
  clear hc
  induction m with
  | zero => simpa only [jnorm_zero, norm_iteratedFDeriv_zero] using h 0 le_rfl
  | succ m ih =>
    simpa only [jnorm_succ] using
      (ih (fun k hk => h k (Nat.le_succ_of_le hk))).sup (h _ le_rfl)

lemma JBound.of_iter {f : HC (E → F)} {x : Hy E}
    (hc : Ev (OnCube s (ContDiffAt ℝ m f x)))
    (h : ∀ k ≤ m, Sized p s (iteratedFDeriv ℝ k f x)) :
    JBound p s m f x where
  cd := hc
  cost t ht := by
    refine JAt.of_iter (hc.mono fun h => coef_cd (h.subset ht)) ?_
    intro k hk
    refine (h k hk t ht).of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [hc] with _ hc
    rw [iterated_coef (fun _ h => (hc (h.trans ht)).of_le (Nat.cast_le.mpr hk))]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
