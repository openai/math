module
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationDiamond
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationTyping

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation

namespace World

variable {c d : Chart L}

/-- For comparable charts, a supply-reflecting context map. -/
structure Transition (c d : Chart L) where
  f : ∀ i, d.C i → c.C i
  map : ∀ i ω, f i (d.proj.map i ω) = c.proj.map i ω
  ext : c.ctx.Ext d.ctx f
  supplies {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (P : Raw L X) (x : ∀ i, c.C i → X i) :
    d.ctx.Supplies P (fun i t => x i (f i t)) ↔ c.ctx.Supplies P x

theorem transition [Costs] (h : c ≤ d) : Nonempty (Transition c d) := by
  change Relation.ReflTransGen Step c d at h
  induction h with
  | refl => exact ⟨fun _ => id, fun _ _ => rfl, Ctx.ext_refl _, fun _ _ => Iff.rfl⟩
  | @tail d e _ h ih =>
    obtain ⟨g⟩ := ih
    have : Nonempty (Transition d e) := by
      rcases h with h | f
      · exact ⟨_, h.map, h.ctx.ext, fun _ _ => h.ctx.supplies⟩
      · exact ⟨fun _ => Prod.fst, fun _ _ => rfl, Ctx.att_ext .., fun _ _ => f.supplies.att⟩
    obtain ⟨k⟩ := this
    refine ⟨fun i t => g.f i (k.f i t), fun i ω => ?_, g.ext.trans k.ext, ?_⟩
    · rw [k.map, g.map]
    · intro _ _ _ P x
      exact (k.supplies P (fun i t => x i (g.f i t))).trans (g.supplies P x)

theorem Transition.eval_lift (g : Transition c d) (x : ∀ i, c.C i → X i) :
    d.eval (c.lift x) = fun i t => x i (g.f i t) := by
  funext i t
  unfold Chart.eval Chart.lift
  rw [← g.map, Chart.map_sectionMap]

theorem Transition.ext_ctx (g : Transition c d) (W : World L) :
    (W.ctx c).Ext (W.ctx d) g.f :=
  g.ext.shift _

variable [Costs]

theorem lift_adm (hc : W.root ≤ c) (x : ∀ i, c.C i → X i) :
    W.Adm (c.lift x) := by
  refine (eventually_ge hc).mono fun d hd => ?_
  obtain ⟨g⟩ := transition hd
  unfold Chart.Recovers
  rw [g.eval_lift]
  exact .of_forall fun i ω => congrArg _ (g.map i ω)

variable {x : ∀ i, c.C i → X i}

theorem lift_typed (hc : W.root ≤ c) (h : (W.ctx c).Typed I x) :
    W.Typed I (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext_ctx _)

theorem lift_local (hc : W.root ≤ c) (h : (W.ctx c).Local A x) :
    W.Local A (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext_ctx _)

theorem lift_at (hc : W.root ≤ c) (h : (W.ctx c).At s x) :
    W.AtSeq s (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext_ctx _)

theorem lift_assigns (hc : W.root ≤ c) (h : (W.ctx c).Assigns A x) :
    W.Assigns A (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext_ctx _)

theorem lift_free {b : ∀ i, Body (L.lab i) (X i)}
    (hc : W.root ≤ c) (h : (W.ctx c).Free (fun i => (b i).comap (x i))) :
    W.Free b (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  simpa [Function.comp_def] using h.ext (g.ext_ctx W)

section
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] {P : Raw L X}

theorem ctx_supplies :
    (W.ctx c).Supplies P x ↔ c.ctx.Supplies (P.shift (-W.offset)) x := by
  rw [← Ctx.supplies_shift (s := -W.offset), ctx, Ctx.shift_shift, add_neg_cancel,
    Ctx.shift_zero]

theorem lift_supplies (hc : W.root ≤ c) :
    W.Supplies P (c.lift x) ↔ (W.ctx c).Supplies P x := by
  unfold Supplies
  rw [and_iff_right (lift_adm hc x)]
  refine Iff.trans ?_ (eventually_const (f := W.charts))
  apply eventually_congr
  refine (eventually_ge hc).mono fun d hd => ?_
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift, ctx_supplies, ctx_supplies, g.supplies]

end

omit [Costs] in
theorem ctx_ofCtx (Γ : Ctx L C) :
    (ofCtx Γ).ctx (ofCtx Γ).root = Γ :=
  Γ.shift_zero

variable {Γ : Ctx L C} {x : ∀ i, C i → X i}

theorem generic_typed (h : Γ.Typed I x) :
    (ofCtx Γ).Typed I (fun i ω => x i (generic Γ i ω)) :=
  lift_typed (W := ofCtx Γ) (x := x) le_rfl (by rw [ctx_ofCtx]; exact h)

theorem generic_local (h : Γ.Local A x) :
    (ofCtx Γ).Local A (fun i ω => x i (generic Γ i ω)) :=
  lift_local (W := ofCtx Γ) (x := x) le_rfl (by rw [ctx_ofCtx]; exact h)

theorem generic_at (h : Γ.At s x) :
    (ofCtx Γ).AtSeq s (fun i ω => x i (generic Γ i ω)) :=
  lift_at (W := ofCtx Γ) (x := x) le_rfl (by rw [ctx_ofCtx]; exact h)

theorem generic_assigns (h : Γ.Assigns A x) :
    (ofCtx Γ).Assigns A (fun i ω => x i (generic Γ i ω)) :=
  lift_assigns (W := ofCtx Γ) (x := x) le_rfl (by rw [ctx_ofCtx]; exact h)

theorem generic_supplies [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] {P : Raw L X} :
    (ofCtx Γ).Supplies P (fun i ω => x i (generic Γ i ω)) ↔ Γ.Supplies P x := by
  exact (lift_supplies (W := ofCtx Γ) (x := x) le_rfl).trans (by rw [ctx_ofCtx])

theorem supplies_iff_ctx
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
    {P : Raw L Y} {Q : Raw L Z}
    {f : ∀ i, X i → Y i} {g : ∀ i, X i → Z i} :
    (∀ (W : World L) (x : W.Val X), W.Assigns A x →
      W.Supplies P (fun i w => f i (x i w)) → W.Supplies Q (fun i w => g i (x i w))) ↔
    (∀ (C : ι → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
      (Γ : Ctx L C) (x : ∀ i, C i → X i), Γ.Assigns A x →
      Γ.Supplies P (fun i c => f i (x i c)) → Γ.Supplies Q (fun i c => g i (x i c))) := by
  constructor
  · intro h C _ _ Γ x hx hp
    exact generic_supplies.mp (h _ _ (generic_assigns hx)
      (generic_supplies (x := fun i c => f i (x i c)) |>.mpr hp))
  · intro h W x hx hp
    refine ⟨hx.1.map _, (hx.2.and hp.2).mono fun c hc => ?_⟩
    exact h _ _ _ hc.1 hc.2

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
