module
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Wt

/-!
# Stable stacks of bundles

Basic operations on forms; integrality of sums. See `Defs`.
Given a stable stack, we can detect integrality of a map by its components.
Compare also stable bundles using the same stack.
-/

set_option maxHeartbeats 80000
public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh)
variable {A B : W.C.Ob} {X Y : W.G.Ob} {f : W.G.Arr}
variable {ι κ : Type*}

/-! ## Forms -/

@[wt] theorem form_iff :
    W.Form A X ↔ W.Bundle A ∧ W.η.ob A = X :=
  ⟨fun h => ⟨h.bundle, h.eta⟩, fun h => ⟨h.1, h.2⟩⟩

theorem form_zero : W.Form 0 0 := ⟨W.bundle_zero, W.tor_zero.eta⟩

theorem form_one [W.Strict] : W.Form 1 1 :=
  ⟨W.bundle_one, W.η.ob_one⟩

namespace Form
variable {W}

theorem r (h : W.Form A X) : W.r A = X.rk :=
  congrArg Ob.rk h.eta

theorem isom_id (h : W.Form A X) : W.Isom A A X.id := by
  rw [← h.eta]; exact W.isom_id h.bundle

theorem integral_id (h : W.Form A X) : W.Integral A A X.id :=
  h.isom_id.toIntegral

theorem integral_zero (h : W.Form A X) (k : W.Form B Y) :
    W.Integral A B (X.zero Y) := by
  rw [← h.eta, ← k.eta]
  exact W.integral_zero h.bundle k.bundle

theorem below_iff (h : W.Form A X) :
    W.Below A B ↔ W.Integral A B X.id := by
  rw [← h.eta]; exact ⟨fun g => g.toIntegral, fun g => ⟨g⟩⟩

variable [W.Strict]

theorem plus (h : W.Form A X) (k : W.Form B Y) :
    W.Form (A ⊞ B) (X ⊞ Y) :=
  ⟨h.bundle.plus k.bundle, by rw [W.η.ob_plusT, h.eta, k.eta]⟩

theorem mul (h : W.Form A X) (k : W.Form B Y) :
    W.Form (A * B) (X * Y) :=
  ⟨h.bundle.mul k.bundle, by rwₒ [W.η.ob_mul, h.eta, k.eta]⟩

theorem transport_isom (h : W.Form A X)
    (s : f.src = X) (i : f.Iso) :
    W.Isom A (W.transport A f) f :=
  W.transport_isom h.bundle (s.trans h.eta.symm) i

theorem transport (h : W.Form A X)
    (hf : f :ₒ X ⟶ Y) (i : f.Iso) :
    W.Form (W.transport A f) Y :=
  let h' := h.transport_isom hf.src i
  ⟨h'.right, h'.on.tgt.symm.trans hf.tgt⟩

end Form

variable {W}

theorem Integral.on_form (hf : W.Integral A B f)
    (h : W.Form A X) (k : W.Form B Y) : f :ₒ X ⟶ Y :=
  ⟨hf.on.src.trans h.eta, hf.on.tgt.trans k.eta⟩

theorem Integral.form_left (hf : W.Integral A B f) (s : f.src = X) :
    W.Form A X := ⟨hf.left, hf.on.src.symm.trans s⟩

theorem Integral.form_right (hf : W.Integral A B f) (t : f.tgt = Y) :
    W.Form B Y := ⟨hf.right, hf.on.tgt.symm.trans t⟩

/-! ## Integrality of sums -/

section
variable (W)

private theorem sum_both {s : Finset ι} {g : ι → W.G.Arr}
    (h : W.Form A X) (k : W.Form B Y)
    (hg : ∀ i ∈ s, W.Integral A B (g i)) :
    W.Integral A B (X.sum Y s g) ∧
      W.lift A B (X.sum Y s g) = A.sum B s (fun i => W.lift A B (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Ob.sum_empty, Ob.sum_empty, ← h.eta, ← k.eta]
    exact ⟨W.integral_zero h.bundle k.bundle, W.lift_zero h.bundle k.bundle⟩
  | @insert i s hi ih =>
    obtain ⟨ha, he⟩ := ih fun j hj => hg _ (Finset.mem_insert_of_mem hj)
    have b := hg i (Finset.mem_insert_self ..)
    rwₒ [Ob.sum_insert hi (b.on_form h k), Ob.sum_insert hi,
      b.lift_add ha, he]
    exact ⟨b.add ha, rfl⟩

theorem integral_sum {s : Finset ι} {g : ι → W.G.Arr}
    (h : W.Form A X) (k : W.Form B Y)
    (hg : ∀ i ∈ s, W.Integral A B (g i)) :
    W.Integral A B (X.sum Y s g) :=
  (W.sum_both h k hg).1

theorem lift_sum {s : Finset ι} {g : ι → W.G.Arr}
    (h : W.Form A X) (k : W.Form B Y)
    (hg : ∀ i ∈ s, W.Integral A B (g i)) :
    W.lift A B (X.sum Y s g) = A.sum B s (fun i => W.lift A B (g i)) :=
  (W.sum_both h k hg).2

theorem integral_sumAll [Finite ι] {g : ι → W.G.Arr}
    (h : W.Form A X) (k : W.Form B Y)
    (hg : ∀ i, W.Integral A B (g i)) :
    W.Integral A B (X.sumAll Y g) :=
  W.integral_sum h k (fun i _ => hg i)

theorem lift_sumAll [Finite ι] {g : ι → W.G.Arr}
    (h : W.Form A X) (k : W.Form B Y)
    (hg : ∀ i, W.Integral A B (g i)) :
    W.lift A B (X.sumAll Y g) = A.sumAll B (fun i => W.lift A B (g i)) :=
  W.lift_sum h k (fun i _ => hg i)

end

namespace Stable
variable [Finite ι] [Finite κ]
variable {s t : W.G.Stack ι} {a b : ι → W.C.Ob}
variable {u : W.G.Stack κ} {c : κ → W.C.Ob}

/-! ## Detection and construction of integral maps -/

theorem integral_lift (h : W.Stable s a A) (k : W.Form B X)
    {g : ι → W.G.Arr} (hg : ∀ i, W.Integral B (a i) (g i)) :
    W.Integral B A (s.lift X g) :=
  W.integral_sumAll k h.toForm fun i => (h.inc i).comp (hg i)

theorem integral_desc (h : W.Stable s a A) (k : W.Form B X)
    {g : ι → W.G.Arr} (hg : ∀ i, W.Integral (a i) B (g i)) :
    W.Integral A B (s.desc X g) :=
  W.integral_sumAll h.toForm k fun i => (hg i).comp (h.pr i)

theorem integral_diag (h : W.Stable s a A) (k : W.Stable t b B)
    {g : ι → W.G.Arr} (hg : ∀ i, W.Integral (a i) (b i) (g i)) :
    W.Integral A B (s.diag t g) :=
  W.integral_sumAll h.toForm k.toForm fun i =>
    (k.inc i).comp ((hg i).comp (h.pr i))

theorem integral_mat (h : W.Stable s a A) (k : W.Stable u c B)
    {g : κ → ι → W.G.Arr} (hg : ∀ j i, W.Integral (a i) (c j) (g j i)) :
    W.Integral A B (s.mat u g) :=
  k.integral_lift h.toForm fun j => h.integral_desc (k.part j) (hg j)

theorem integral_proj (h : W.Stable s a A) (i : ι) :
    W.Integral A A (s.inc i ⊚ s.pr i) :=
  (h.inc i).comp (h.pr i)

theorem integral_iff_inc (h : W.Stable s a A) (k : W.Form B X)
    (hf : f :ₒ s.total ⟶ X) :
    W.Integral A B f ↔ ∀ i, W.Integral (a i) B (f ⊚ s.inc i) := by
  refine ⟨fun g i => g.comp (h.inc i), fun m => ?_⟩
  rw [← s.desc_comp_inc hf]
  exact h.integral_desc k m

theorem integral_iff_pr (h : W.Stable s a A) (k : W.Form B X)
    (hf : f :ₒ X ⟶ s.total) :
    W.Integral B A f ↔ ∀ i, W.Integral B (a i) (s.pr i ⊚ f) := by
  refine ⟨fun g i => (h.pr i).comp g, fun m => ?_⟩
  rw [← s.lift_pr_comp hf]
  exact h.integral_lift k m

theorem integral_iff (h : W.Stable s a A) (k : W.Stable u c B)
    (hf : f :ₒ s.total ⟶ u.total) :
    W.Integral A B f ↔ ∀ i j, W.Integral (a i) (c j) (u.pr j ⊚ f ⊚ s.inc i) := by
  rw [h.integral_iff_inc k.toForm hf]
  exact forall_congr' fun i => k.integral_iff_pr (h.part i) (by wt)

/-! ## Comparison -/

theorem isom_diag (h : W.Stable s a A) (k : W.Stable t b B)
    {g : ι → W.G.Arr} (hg : ∀ i, W.Isom (a i) (b i) (g i)) :
    W.Isom A B (s.diag t g) := by
  have h1 := h.integral_diag k (fun i => (hg i).toIntegral)
  have h2 := k.integral_diag h (fun i => (hg i).inv.toIntegral)
  refine h1.isom ?_ (h2.d_le ?_)
  · exact s.iso_diag t (fun i => (hg i).on_form (h.part i) (k.part i))
      (fun i => (hg i).iso)
  · exact t.iso_diag s (fun i => (hg i).inv.on_form (k.part i) (h.part i))
      (fun i => (hg i).iso.inv)

theorem isom_compare (h : W.Stable s a A) (k : W.Stable t a B) :
    W.Isom A B (s.compare t) :=
  h.isom_diag k (fun i => (h.part i).isom_id)

theorem compare (h : W.Stable s a A) (hp : s.part = t.part)
    (k : W.Isom A B (s.compare t)) :
    W.Stable t a B where
  toForm := k.form_right (by wt)
  part i := hp ▸ h.part i
  inc i := by rw [← s.compare_inc t hp]; exact k.toIntegral.comp (h.inc i)
  pr i := by
    have v := (h.pr i).comp k.inv.toIntegral
    rw [← s.pr_compare t hp i] at v
    rwₒ [Arr.comp_assoc, k.iso.comp_inv, Arr.comp_id] at v
    exact v

theorem compare_iff (h : W.Stable s a A) (hp : s.part = t.part) :
    W.Stable t a B ↔ W.Isom A B (s.compare t) :=
  ⟨h.isom_compare, h.compare hp⟩

theorem below_iff (h : W.Stable s a A) (k : W.Stable s b B) :
    W.Below A B ↔ ∀ i, W.Below (a i) (b i) := by
  rw [h.toForm.below_iff]
  constructor
  · intro h1 i
    rw [(h.part i).below_iff]
    have v := (k.pr i).comp (h1.comp (h.inc i))
    rwₒ [Arr.id_comp, s.pr_inc] at v
    exact v
  · intro e
    rw [← s.diag_id]
    exact h.integral_diag k fun i => (h.part i).below_iff.mp (e i)

theorem unique [W.Strict] (h : W.Stable s a A) (k : W.Stable s a B) :
    A = B :=
  (h.isom_compare h).tgt_unique (h.isom_compare k)

theorem parts_unique [W.Strict] (h : W.Stable s a A) (k : W.Stable s b A) :
    a = b := by
  have h1 := (h.below_iff k).mp h.bundle.below
  have h2 := (k.below_iff h).mp h.bundle.below
  exact funext fun i => (h1 i).antisymm (h2 i)

theorem stable_total (h : W.Stable s a A) :
    W.Stable s a (W.total s a) :=
  Classical.epsilon_spec ⟨A,h⟩

theorem total_eq [W.Strict] (h : W.Stable s a A) :
    W.total s a = A :=
  h.stable_total.unique h

theorem total_compare [W.Strict] (h : W.Stable s a A) (hp : s.part = t.part) :
    W.Stable t a (W.total t a) :=
  (h.compare hp (h.toForm.transport_isom (by wt) (s.iso_compare t hp))).stable_total

theorem reindex (h : W.Stable s a A) (e : κ ≃ ι) :
    W.Stable (s.reindex e) (fun i => a (e i)) A where
  toForm := h.toForm
  part i := h.part (e i)
  inc i := h.inc (e i)
  pr i := h.pr (e i)


/-! ## Actual stack -/

/-- Bundle decomposition from a stable generic decomposition. -/
@[expose] noncomputable def stack (h : W.Stable s a A) : W.C.Stack ι where
  part := a
  total := A
  inc i := W.lift (a i) A (s.inc i)
  pr i := W.lift A (a i) (s.pr i)
  inc_on i := W.lift_on ..
  pr_on i := W.lift_on ..
  pr_inc i := by
    rw [← (h.pr i).lift_comp (h.inc i), s.pr_inc, ← (h.part i).eta]
    exact W.lift_id (h.part i).bundle
  pr_inc_ne {i j} hij := by
    rw [← (h.pr i).lift_comp (h.inc j), s.pr_inc_ne hij, ← (h.part i).eta, ← (h.part j).eta]
    exact W.lift_zero (h.part j).bundle (h.part i).bundle
  sum_inc_pr := by
    have k := W.lift_sumAll h.toForm h.toForm h.integral_proj
    rw [s.sum_inc_pr] at k
    rw [Ob.sumAll_congr _ _ (fun i => ((h.inc i).lift_comp (h.pr i)).symm), ← k, ← h.eta]
    exact W.lift_id h.bundle

@[simp] theorem stack_part (h : W.Stable s a A) :
    h.stack.part = a := rfl

@[simp] theorem stack_total (h : W.Stable s a A) :
    h.stack.total = A := rfl

theorem eta_inc (h : W.Stable s a A) (i) :
    W.η.arr (h.stack.inc i) = s.inc i :=
  (h.inc i).eta_lift

theorem eta_pr (h : W.Stable s a A) (i) :
    W.η.arr (h.stack.pr i) = s.pr i :=
  (h.pr i).eta_lift

end Stable

variable (W)

theorem bundle_stack_iff [Finite ι] (s : W.C.Stack ι) :
    W.Bundle s.total ↔ ∀ i, W.Bundle (s.part i) := by
  constructor
  · exact fun h i => h.of_mono (s.inc_on i) (s.mono_inc i)
  · rw [W.bundle_iff]
    intro h U hU e
    rw [← le_bot_iff, ← s.box_bot, s.le_box_iff hU]
    intro i
    exact ((h i).map_eq_bot (by wt) (by wt) e).le

end OAI.NumberTheory.BSD.RADCOM.Coh
