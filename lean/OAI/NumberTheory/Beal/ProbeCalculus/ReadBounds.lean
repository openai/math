module
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadEvaluation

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

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

namespace Ctx

/-- The base context: the letter tapped at zero. -/
@[simps] def base (L : Series u) (A : ∀ i, Env (X i)) : Ctx L X where
  A := A
  b i := Body.tap (L.lab i) 0 id
  sep := Eventually.of_forall fun _ => Body.sep_tap _

variable [Costs]

theorem price_base (L : Series u) (A : ∀ i, Env (X i)) :
    (base L A).price = 0 := by
  simp [price, Costs.cost_tap_zero, Asymptotic.mk_const]

theorem assigns_base (L : Series u) (A : ∀ i, Env (X i)) :
    (base L A).Assigns A (fun _ => id) :=
  ⟨Eventually.of_forall fun _ => Env.local_id,
    at_body (Eventually.of_forall fun _ => by simp)⟩

end Ctx

namespace Read

def cost (R : Read L A) : Asymptotic u :=
  (Ctx.base L A).eval R (fun _ => id)

def UB (R S : Read L A) (d : Asymptotic u) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Γ : Ctx L D⦄ ⦃x : ∀ i, D i → X i⦄,
    Γ.Assigns A x → Γ.eval R x ≤ Γ.eval S x + d

variable [Costs]

def Bound (R S : Read L A) (d : Asymptotic u) : Prop :=
  ∀ T, (R ⊔ T).cost ≤ (S ⊔ T).cost + d

@[simp] theorem cost_bot : (⊥ : Read L A).cost = 0 :=
  Ctx.eval_bot (Ctx.assigns_base ..)

theorem cost_mono (h : R ≤ S) : R.cost ≤ S.cost :=
  Ctx.eval_mono (Ctx.assigns_base ..) h

theorem cost_nonneg (R : Read L A) : 0 ≤ R.cost :=
  Ctx.eval_nonneg ..

theorem le_iff_ub_zero : R ≤ S ↔ R.UB S 0 := by
  constructor
  · intro h D _ _ Γ x hx
    rw [add_zero]
    exact Ctx.eval_mono hx h
  · intro h
    apply le_of_eval
    intro D _ _ Γ x hx k
    simpa only [k, add_zero] using h hx

theorem UB.cost (h : R.UB S d) : R.cost ≤ S.cost + d :=
  h (Ctx.assigns_base ..)

theorem ub_zero (h : R ≤ S) : R.UB S 0 :=
  le_iff_ub_zero.mp h

theorem ub_refl (R : Read L A) : R.UB R 0 := ub_zero le_rfl

omit [Costs] in
theorem UB.trans (h : R.UB S d) (k : S.UB T e) : R.UB T (d+e) := by
  intro D _ _ Γ x hx
  rw [add_comm d, ← add_assoc]
  exact (h hx).trans (add_le_add (k hx) le_rfl)

theorem UB.mono (h : R.UB S d) (hr : R' ≤ R) (hs : S ≤ S') :
    R'.UB S' d := by
  simpa using (ub_zero hr).trans (h.trans (ub_zero hs))

omit [Costs] in
theorem UB.weaken (h : R.UB S d) (hd : d ≤ e) : R.UB S e :=
  fun _ _ _ _ _ hx => (h hx).trans (add_le_add le_rfl hd)

theorem UB.sup_left (h : R.UB S d) (T : Read L A) :
    (T ⊔ R).UB (T ⊔ S) d := by
  intro D _ _ Γ x hx
  rw [Ctx.eval_sup hx, Ctx.eval_sup hx, add_assoc]
  exact add_le_add le_rfl (h (hx.ext (Γ.request_ext T.rep x)))

theorem UB.sup_right (h : R.UB S d) (T : Read L A) :
    (R ⊔ T).UB (S ⊔ T) d := by
  rw [sup_comm R, sup_comm S]
  exact h.sup_left T

theorem UB.sup (h : R.UB S d) (k : R'.UB S' e) :
    (R ⊔ R').UB (S ⊔ S') (d+e) :=
  (h.sup_right _).trans (k.sup_left _)

omit [Costs] in
theorem ub_of_approx (h : ∀ ε : ℝ, 0 < ε → R.UB S (d + Asymptotic.const u ε)) :
    R.UB S d := by
  intro D _ _ Γ x hx
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  rw [add_assoc]
  exact h ε hε hx

theorem ub_finset_sup {κ : Type*} {d : Finset κ} {R S : κ → Read L A} {e : κ → Asymptotic u}
    (h : ∀ j ∈ d, (R j).UB (S j) (e j)) :
    (d.sup R).UB (d.sup S) (d.sum e) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using ub_refl (⊥ : Read L A)
  | @insert j d hj ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hj]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

theorem UB.bound (h : R.UB S d) : R.Bound S d :=
  fun T => (h.sup_right T).cost

theorem Bound.cost (h : R.Bound S d) : R.cost ≤ S.cost + d := by
  simpa using h ⊥

theorem bound_zero (h : R ≤ S) : R.Bound S 0 :=
  (ub_zero h).bound

theorem bound_refl (R : Read L A) : R.Bound R 0 := bound_zero le_rfl

theorem Bound.nonneg (h : R.Bound S d) : 0 ≤ d := by
  have k := (cost_mono (le_sup_right (a := R) (b := S))).trans (h S)
  simpa using k

theorem Bound.trans (h : R.Bound S d) (k : S.Bound T e) : R.Bound T (d+e) := by
  intro U
  rw [add_comm d, ← add_assoc]
  exact (h U).trans (add_le_add (k U) le_rfl)

theorem Bound.mono (h : R.Bound S d) (hr : R' ≤ R) (hs : S ≤ S') :
    R'.Bound S' d := by
  simpa using (bound_zero hr).trans (h.trans (bound_zero hs))

theorem Bound.weaken (h : R.Bound S d) (hd : d ≤ e) : R.Bound S e :=
  fun T => (h T).trans (add_le_add le_rfl hd)

theorem Bound.sup_right (h : R.Bound S d) (T : Read L A) :
    (R ⊔ T).Bound (S ⊔ T) d := by
  intro U
  rw [sup_assoc, sup_assoc]
  exact h _

theorem Bound.sup_left (h : R.Bound S d) (T : Read L A) :
    (T ⊔ R).Bound (T ⊔ S) d := by
  rw [sup_comm T R, sup_comm T S]
  exact h.sup_right T

theorem Bound.sup (h : R.Bound S d) (k : R'.Bound S' e) :
    (R ⊔ R').Bound (S ⊔ S') (d+e) :=
  (h.sup_right _).trans (k.sup_left _)

theorem bound_of_approx (h : ∀ ε : ℝ, 0 < ε → R.Bound S (d + Asymptotic.const u ε)) :
    R.Bound S d := by
  intro T
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  rw [add_assoc]
  exact h ε hε T

theorem bound_finset_sup {κ : Type*} {d : Finset κ} {R S : κ → Read L A} {e : κ → Asymptotic u}
    (h : ∀ j ∈ d, (R j).Bound (S j) (e j)) :
    (d.sup R).Bound (d.sup S) (d.sum e) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using bound_refl (⊥ : Read L A)
  | @insert j d hj ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hj]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

theorem UB.nonneg (h : R.UB S d) : 0 ≤ d :=
  h.bound.nonneg

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
