module
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadProduct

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

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {y : ∀ i, H i → Y i}
variable [Costs]

namespace Ctx

/-- Advice that has already been supplied does not change evaluation
even when combined with another demand. -/
theorem eval_sup_comap (hx : Γ.Assigns A x)
    (R : Read L A) {T : Read L B} {f : ∀ i, X i → Y i}
    (h : Γ.Fills T.rep (fun i z => f i (x i z))) :
    Γ.eval (R ⊔ T.comap f) x = Γ.eval R x := by
  rw [eval_sup hx, eval_comap (hx.ext (Γ.request_ext R.rep x))]
  exact add_eq_left.mpr (h.ext (Γ.request_ext R.rep x)).inc

variable {R : Read L (fun i => (A i).prod (B i))} {S : Read L A} {T : Read L B}

theorem eval_unlock (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (U : Read L B) (hs : S.left B ≤ R ⊔ U.right A) :
    Γ.eval S x ≤ (Γ.prod Δ).eval R (grid x y) := by
  -- Go high enough on the right that the advice is supplied.
  obtain ⟨t,ht,h⟩ := ((eventually_ge_atTop 0).and
    (Δ.supplies_shift_up U.rep.P (fun i z => U.rep.f i (y i z)))).exists
  let Δ' := Δ.shift (fun i => up (t i))
  have hy' : Δ'.Assigns B y :=
    ⟨hy.1, at_shift.mpr (hy.2.cool (Eventually.of_forall fun i _ => by simpa using ht i))⟩
  calc
    Γ.eval S x = (Γ.prod Δ').eval (S.left B) (grid x y) :=
      (eval_left hx hy' _).symm
    _ ≤ (Γ.prod Δ').eval (R ⊔ U.right A) (grid x y) :=
      eval_mono (hx.prod hy') hs
    _ = (Γ.prod Δ').eval R (grid x y) :=
      eval_sup_comap (hx.prod hy') _ (h.ext (Γ.prod_ext_right Δ'))
    _ ≤ _ := inc_prod_shift_le _ _ _ _ ht

theorem eval_decouple (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (ht : T.right A ≤ R) (U : Read L B) (hs : S.left B ≤ R ⊔ U.right A) :
    Γ.eval S x + Δ.eval T y ≤ (Γ.prod Δ).eval R (grid x y) := by
  -- Request T on the right before evaluating R, and unlock.
  rw [← sup_eq_right.mpr ht, eval_sup_right hx hy, add_comm]
  exact add_le_add le_rfl (eval_unlock hx (hy.ext (Δ.request_ext T.rep y)) U hs)

theorem eval_decouple' (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (hs : S.left B ≤ R) (U : Read L A) (ht : T.right A ≤ R ⊔ U.left B) :
    Γ.eval S x + Δ.eval T y ≤ (Γ.prod Δ).eval R (grid x y) := by
  let f i := Prod.swap (α := Y i) (β := X i)
  have hf : ∀ᶠ i in u, ((B i).prod (A i)).Local ((A i).prod (B i)) (f i) :=
    Eventually.of_forall fun _ _ _ _ h => ⟨h.2,h.1⟩
  rw [add_comm]
  have he : (Δ.prod Γ).eval (R.comap f : Read L (fun i => (B i).prod (A i))) (grid y x) =
      (Γ.prod Δ).eval R (grid x y) := by
    rw [eval_comap (hy.prod hx)]
    exact (Γ.iso_swap Δ).eval R (grid x y)
  rw [← he]
  refine eval_decouple hy hx ?_ U ?_
  · have h := Read.comap_mono hf hs
    rw [Read.left, Read.comap_comap (Eventually.of_forall fun _ => Env.local_fst) hf] at h
    exact h
  · have h := Read.comap_mono hf ht
    rw [Read.comap_sup hf, Read.left, Read.right,
      Read.comap_comap (Eventually.of_forall fun _ => Env.local_fst) hf,
      Read.comap_comap (Eventually.of_forall fun _ => Env.local_snd) hf] at h
    exact h

end Ctx

namespace Read
open Ctx

theorem cost_decouple {S : Read L A} {T : Read L B}
    {R : Read L (fun i => (A i).prod (B i))}
    (ht : T.right A ≤ R) (D : Read L B) (hs : S.left B ≤ R ⊔ D.right A) :
    S.cost + T.cost ≤ R.cost := by
  rw [cost_on_prod R]
  exact eval_decouple (assigns_base ..) (assigns_base ..) ht D hs

theorem cost_decouple' {S : Read L A} {T : Read L B}
    {R : Read L (fun i => (A i).prod (B i))}
    (hs : S.left B ≤ R) (D : Read L A) (ht : T.right A ≤ R ⊔ D.left B) :
    S.cost + T.cost ≤ R.cost := by
  rw [cost_on_prod R]
  exact eval_decouple' (assigns_base ..) (assigns_base ..) hs D ht

theorem ub_fresh {D : Read L A} {T : Read L B}
    {E : Read L (fun i => (A i).prod (B i))}
    (he : E.UB ⊥ e) (ht : T.right A ≤ E ⊔ D.left B)
    (h : (R.left B).UB (S.left B ⊔ E) d) :
    R.UB S (d + (e - T.cost)) := by
  have h' : (R.left B ⊔ E).UB (S.left B) (d+e) := by
    have h1 := h.sup_right E
    have h2 := he.sup_left (S.left B)
    rw [sup_assoc, sup_idem] at h1
    rw [sup_bot_eq] at h2
    exact h1.trans h2
  intro X _ _ Γ x hx
  rw [← add_sub_assoc, ← add_sub_assoc, le_sub_iff_add_le]
  have hy := assigns_base L B
  have k := h' (hx.prod hy)
  rw [eval_left hx hy] at k
  exact le_trans (eval_decouple' hx hy le_sup_left D
    (ht.trans (sup_le_sup le_sup_right le_rfl))) k

theorem bound_fresh {D : Read L A} {T : Read L B}
    {E : Read L (fun i => (A i).prod (B i))}
    (he : E.Bound ⊥ e) (ht : T.right A ≤ E ⊔ D.left B)
    (h : (R.left B).Bound (S.left B ⊔ E) d) :
    R.Bound S (d + (e - T.cost)) := by
  have h' : (R.left B ⊔ E).Bound (S.left B) (d+e) := by
    have h1 := h.sup_right E
    have h2 := he.sup_left (S.left B)
    rw [sup_assoc, sup_idem] at h1
    rw [sup_bot_eq] at h2
    exact h1.trans h2
  intro U
  rw [← add_sub_assoc, ← add_sub_assoc, le_sub_iff_add_le]
  have k := h' (U.left B)
  have left_sup (R U : Read L A) : (R ⊔ U).left B = R.left B ⊔ U.left B :=
    comap_sup (Eventually.of_forall fun _ => Env.local_fst) _ _
  rw [sup_right_comm, ← left_sup, ← left_sup, cost_left] at k
  exact le_trans (cost_decouple' le_sup_left D
    (ht.trans (sup_le_sup le_sup_right le_rfl))) k

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
