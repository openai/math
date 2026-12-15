module
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadLogic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

/-- Request a ticket. -/
abbrev Ctx.request (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :=
  Γ.att p.P (fun i z => p.f i (x i z))

abbrev Ctx.charge (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :=
  Γ.inc p.P (fun i z => p.f i (x i z))

abbrev Ctx.Fills (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :=
  Γ.Supplies p.P (fun i z => p.f i (x i z))

variable {p q : ProbeRequest L X}

theorem Ctx.request_ext (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    Γ.Ext (Γ.request p x) (fun _ => Prod.fst) :=
  att_ext ..

theorem Ctx.fills_request [Costs] (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    (Γ.request p x).Fills p (fun i z => x i z.1) :=
  supplies_att ..

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

/-- Evaluation. Canonical only on assignments. -/
def Ctx.eval (Γ : Ctx L D) (R : Read L A) (x : ∀ i, D i → X i) : Asymptotic u :=
  Γ.charge R.rep x

variable [Costs]

theorem Read.mk_le_iff :
    mk A p ≤ mk A q ↔
      ∀ (D : ι → Type) [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
        (Γ : Ctx L D) (x : ∀ i, D i → X i), Γ.Assigns A x →
        Γ.Fills q x → Γ.Fills p x := by
  unfold Ctx.Fills
  rw [le_iff, ← World.supplies_iff_ctx (f := q.f) (g := p.f)]
  simp only [World.sees_mk]
  exact ⟨fun h W x hx k => (h W x ⟨hx,k⟩).2,
    fun h W x k => ⟨k.1,h W x k.1 k.2⟩⟩

omit [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] in
theorem Ctx.charge_le_add (hx : Γ.Assigns A x)
    (h : ∀ (D : ι → Type) [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      (Γ : Ctx L D) (x : ∀ i, D i → X i), Γ.Assigns A x →
      Γ.Fills q x → Γ.charge p x ≤ d) :
    Γ.charge p x ≤ Γ.charge q x + d := by
  have k := h _ _ _ (hx.ext (Γ.request_ext q x)) (Γ.fills_request q x)
  refine le_trans ?_ (add_le_add le_rfl k)
  unfold charge request
  rw [inc_swap _ _ _ _ (fun i z => p.f i (x i z))]
  exact le_add_of_nonneg_right (inc_nonneg ..)

namespace Ctx

theorem charge_mono (hx : Γ.Assigns A x) (h : Read.mk A p ≤ Read.mk A q) :
    Γ.charge p x ≤ Γ.charge q x := by
  rw [← add_zero (Γ.charge q x)]
  exact charge_le_add hx fun _ _ _ _ _ hy k =>
    (Read.mk_le_iff.mp h _ _ _ hy k).inc.le

theorem eval_mk (hx : Γ.Assigns A x) (p : ProbeRequest L X) :
    Γ.eval (Read.mk A p) x = Γ.charge p x :=
  le_antisymm (charge_mono hx (Read.mk_rep _).le) (charge_mono hx (Read.mk_rep _).ge)

theorem eval_mono (hx : Γ.Assigns A x) (h : R ≤ S) :
    Γ.eval R x ≤ Γ.eval S x :=
  charge_mono hx (by simpa)

theorem eval_nonneg (Γ : Ctx L D) (R : Read L A) (x : ∀ i, D i → X i) :
    0 ≤ Γ.eval R x :=
  inc_nonneg ..

theorem eval_bot (hx : Γ.Assigns A x) :
    Γ.eval (⊥ : Read L A) x = 0 := by
  rw [← Read.mk_empty, eval_mk hx]
  exact (supplies_const _ _ (fun _ => ())).inc

/-- Evaluate the sup by requesting the first ticket. -/
theorem eval_mk_sup (hx : Γ.Assigns A x) (p : ProbeRequest L X) (S : Read L A) :
    Γ.eval (Read.mk A p ⊔ S) x =
      Γ.charge p x + (Γ.request p x).eval S (fun i z => x i z.1) := by
  cases S
  rw [← Read.mk_join, eval_mk hx, eval_mk (hx.ext (Γ.request_ext p x))]
  exact inc_prod ..

end Ctx

theorem Ctx.eval_sup (hx : Γ.Assigns A x) (R S : Read L A) :
    Γ.eval (R ⊔ S) x =
      Γ.eval R x + (Γ.request R.rep x).eval S (fun i z => x i z.1) := by
  simpa [eval] using eval_mk_sup hx R.rep S

theorem Read.le_of_eval (h : ∀ (D : ι → Type)
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    (Γ : Ctx L D) (x : ∀ i, D i → X i), Γ.Assigns A x →
    Γ.eval S x = 0 → Γ.eval R x ≤ 0) :
    R ≤ S := by
  rw [← mk_rep R, ← mk_rep S, mk_le_iff]
  intro D _ _ Γ x hx k D' _ _ Δ f e
  exact le_antisymm (h _ _ _ (hx.ext e) (k.ext e).inc) (Δ.eval_nonneg R _)

theorem Ctx.Iso.eval {f : ∀ i, H i ≃ D i} (h : Γ.Iso Δ f)
    (R : Read L A) (x : ∀ i, D i → X i) :
    Δ.eval R (fun i z => x i (f i z)) = Γ.eval R x :=
  h.inc R.rep.P (fun i z => R.rep.f i (x i z))

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
