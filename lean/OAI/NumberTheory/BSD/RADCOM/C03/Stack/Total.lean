module
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.MapTotal
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-!
# The total bundle

* `stable_stack`: actual bundle stacks induce stable generic stacks.
  `Stable.eta_stack`: all stable stacks arise this way.
* `stable_total`: any tuple of forms on the summands induces a stable
  form on the total of a stack (strictness).
* `Stable.reg_box_iff`, `Stable.sat_box`, `Stable.deg_box`: compatibility
  with rational cuts.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh)
variable {ι κ : Type*}
variable {A B : W.C.Ob} {X : W.G.Ob}

/-! ## Stable bundle on a stack -/

section
variable [Finite ι]

theorem stable_stack (r : W.C.Stack ι)
    (h : ∀ i, W.Bundle (r.part i)) :
    W.Stable (r.map W.η) r.part r.total :=
  let b := (W.bundle_stack_iff r).mpr h
  ⟨b.form, fun i => (h i).form,
    fun i => W.integral_eta (h i) b (r.inc_on i),
    fun i => W.integral_eta b (h i) (r.pr_on i)⟩

variable [W.Strict] {a : ι → W.C.Ob} {x : ι → W.G.Ob}

theorem stable_stack_canon (h : ∀ i, W.Form (a i) (x i)) :
    W.Stable (stack x) a (stack a).total := by
  have k := W.stable_stack (stack a) (fun i => (h i).bundle)
  rw [W.η.map_stack, funext (fun i => (h i).eta)] at k
  exact k

theorem form_stack (h : ∀ i, W.Form (a i) (x i)) :
    W.Form (stack a).total (stack x).total :=
  (W.stable_stack_canon h).toForm

theorem total_stack (h : ∀ i, W.Form (a i) (x i)) :
    W.total (stack x) a = (stack a).total :=
  (W.stable_stack_canon h).total_eq

theorem stable_total (s : W.G.Stack ι) (h : ∀ i, W.Form (a i) (s.part i)) :
    W.Stable s a (W.total s a) :=
  (W.stable_stack_canon h).total_compare rfl

theorem form_total (s : W.G.Stack ι) (h : ∀ i, W.Form (a i) (s.part i)) :
    W.Form (W.total s a) s.total :=
  (W.stable_total s h).toForm

theorem stable_iff {s : W.G.Stack ι} :
    W.Stable s a A ↔ (∀ i, W.Form (a i) (s.part i)) ∧ W.total s a = A := by
  constructor
  · exact fun h => ⟨h.part, h.total_eq⟩
  · rintro ⟨h, rfl⟩; exact W.stable_total s h

theorem total_reindex [Finite κ] {s : W.G.Stack ι}
    (h : ∀ i, W.Form (a i) (s.part i)) (e : κ ≃ ι) :
    W.total (s.reindex e) (fun i => a (e i)) = W.total s a :=
  ((W.stable_total s h).reindex e).total_eq

end

/-! ## The lifted stack -/

namespace Stable
variable {W} [Finite ι] [Finite κ]
variable {s t : W.G.Stack ι} {a b : ι → W.C.Ob} {u : W.G.Stack κ} {c : κ → W.C.Ob}

theorem eta_stack (h : W.Stable s a A) : h.stack.map W.η = s := by
  apply Stack.ext
  · exact funext (fun i => (h.part i).eta)
  · exact h.eta
  · exact funext h.eta_inc
  · exact funext h.eta_pr

theorem lift_diag (h : W.Stable s a A) (k : W.Stable t b B)
    {f : ι → W.G.Arr} (hf : ∀ i, W.Integral (a i) (b i) (f i)) :
    W.lift A B (s.diag t f) =
      h.stack.diag k.stack (fun i => W.lift (a i) (b i) (f i)) := by
  refine W.lift_eq h.bundle k.bundle (h.stack.diag_on k.stack _) ?_
  rw [W.η.arr_diagT, h.eta_stack, k.eta_stack, funext (fun i => (hf i).eta_lift)]
  exact fun _ => W.lift_on ..

theorem lift_lift (h : W.Stable s a A) (k : W.Form B X)
    {f : ι → W.G.Arr} (hf : ∀ i, W.Integral B (a i) (f i)) :
    W.lift B A (s.lift X f) =
      h.stack.lift B (fun i => W.lift B (a i) (f i)) := by
  refine W.lift_eq k.bundle h.bundle (h.stack.lift_on ..) ?_
  rw [W.η.arr_liftT, h.eta_stack, k.eta, funext (fun i => (hf i).eta_lift)]
  exact fun _ => W.lift_on ..

theorem lift_desc (h : W.Stable s a A) (k : W.Form B X)
    {f : ι → W.G.Arr} (hf : ∀ i, W.Integral (a i) B (f i)) :
    W.lift A B (s.desc X f) =
      h.stack.desc B (fun i => W.lift (a i) B (f i)) := by
  refine W.lift_eq h.bundle k.bundle (h.stack.desc_on ..) ?_
  rw [W.η.arr_descT, h.eta_stack, k.eta, funext (fun i => (hf i).eta_lift)]
  exact fun _ => W.lift_on ..

theorem lift_mat (h : W.Stable s a A) (k : W.Stable u c B)
    {f : κ → ι → W.G.Arr} (hf : ∀ j i, W.Integral (a i) (c j) (f j i)) :
    W.lift A B (s.mat u f) =
      h.stack.mat k.stack (fun j i => W.lift (a i) (c j) (f j i)) := by
  refine W.lift_eq h.bundle k.bundle (h.stack.mat_on ..) ?_
  rw [W.η.arr_matT, h.eta_stack, k.eta_stack,
    funext (fun j => funext (fun i => (hf j i).eta_lift))]
  exact fun _ _ => W.lift_on ..

theorem lift_compare (h : W.Stable s a A) (k : W.Stable t a B) :
    W.lift A B (s.compare t) = h.stack.compare k.stack := by
  refine W.lift_eq h.bundle k.bundle (h.stack.compare_on ..) ?_
  rw [W.η.arr_compareT h.stack k.stack rfl, h.eta_stack, k.eta_stack]

end Stable

/-! ## Saturation and rationality -/

theorem saturated_box [Finite ι] (r : W.C.Stack ι)
    {U : ι → W.C.Cut} (h : ∀ i, W.Saturated (r.part i) (U i)) :
    W.Saturated r.total (r.box U) := by
  refine W.saturated_of_le (r.box_le_full _) ?_
  intro V hV e
  rw [r.le_box_iff hV]
  intro i
  rw [(h i).le_iff (by wt), ← r.map_pr_box (fun j => (h j).le) i]
  rwₒ [W.η.cut_mapT, W.η.cut_mapT]
  exact Arr.map_mono _ e

namespace Stable
variable {W} [Finite ι]
variable {s : W.G.Stack ι} {a : ι → W.C.Ob}
variable {U : ι → W.G.Cut}

theorem eta_box (h : W.Stable s a A)
    {V : ι → W.C.Cut} (hv : ∀ i, V i ≤ (a i).full) :
    W.η.cut (h.stack.box V) = s.box (fun i => W.η.cut (V i)) := by
  rw [W.η.cut_stack_boxT h.stack hv, h.eta_stack]

theorem eta_box_sat (h : W.Stable s a A)
    (hu : ∀ i, W.Reg (a i) (U i)) :
    W.η.cut (h.stack.box (fun i => W.sat (a i) (U i))) = s.box U := by
  rw [h.eta_box (fun i => (hu i).sat_le), funext (fun i => (hu i).eta_sat)]

theorem sat_box (h : W.Stable s a A)
    (hu : ∀ i, W.Reg (a i) (U i)) :
    W.sat A (s.box U) = h.stack.box (fun i => W.sat (a i) (U i)) :=
  (W.saturated_box h.stack (fun i => (hu i).saturated)).sat_eq (h.eta_box_sat hu)

theorem reg_box (h : W.Stable s a A)
    (hu : ∀ i, W.Reg (a i) (U i)) :
    W.Reg A (s.box U) :=
  h.bundle.reg_of_eq (h.stack.box_le_full _) (h.eta_box_sat hu)

theorem reg_pr (h : W.Stable s a A)
    {Y : W.G.Cut} (hy : W.Reg A Y) (i) :
    W.Reg (a i) ((s.pr i).map Y) := by
  rw [← h.eta_pr]
  exact hy.map (h.part i).bundle (h.stack.pr_on i)

theorem reg_box_iff (h : W.Stable s a A)
    (hu : ∀ i, U i ≤ (s.part i).full) :
    W.Reg A (s.box U) ↔ ∀ i, W.Reg (a i) (U i) := by
  refine ⟨fun r i => ?_, h.reg_box⟩
  rw [← s.map_pr_box hu i]
  exact h.reg_pr r i

end Stable

/-! ## Degrees -/

variable [Fintype ι]

theorem r_stack (r : W.C.Stack ι) :
    W.r r.total = ∑ i, W.r (r.part i) :=
  (r.map W.η).rk_total

theorem d_stack (r : W.C.Stack ι) :
    W.d r.total = ∑ i, W.d (r.part i) :=
  r.charge_total W.charge

namespace Stable
variable {W} {s : W.G.Stack ι} {a : ι → W.C.Ob}

theorem r_eq (h : W.Stable s a A) : W.r A = ∑ i, W.r (a i) :=
  W.r_stack h.stack

theorem d_eq (h : W.Stable s a A) : W.d A = ∑ i, W.d (a i) :=
  W.d_stack h.stack

theorem deg_box (h : W.Stable s a A)
    {U : ι → W.G.Cut} (hu : ∀ i, W.Reg (a i) (U i)) :
    W.deg A (s.box U) = ∑ i, W.deg (a i) (U i) := by
  rw [deg, h.sat_box hu]
  exact h.stack.charge_box W.charge (fun i => (hu i).sat_le)

end Stable

end OAI.NumberTheory.BSD.RADCOM.Coh
