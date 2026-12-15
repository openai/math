module
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadComap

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

abbrev grid (x : ∀ i, D i → X i) (y : ∀ i, H i → Y i) (i) (z : D i × H i) :=
  (x i z.1, y i z.2)

theorem Ctx.Assigns.prod [Costs] {x : ∀ i, D i → X i} {y : ∀ i, H i → Y i}
    (hx : Γ.Assigns A x) (hy : Δ.Assigns B y) :
    (Γ.prod Δ).Assigns (fun i => (A i).prod (B i)) (grid x y) := by
  refine ⟨?_, (hx.2.ext (Γ.prod_ext_left Δ)).pair (hy.2.ext (Γ.prod_ext_right Δ))⟩
  filter_upwards [hx.1, hy.1] with i hx hy
  exact fun _ _ _ h => ⟨hx h.1, hy h.2⟩

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {y : ∀ i, H i → Y i}

namespace Read

abbrev left (B : ∀ i, Env (Y i)) (R : Read L A) :
    Read L (fun i => (A i).prod (B i)) :=
  R.comap fun _ => Prod.fst

abbrev right (A : ∀ i, Env (X i)) (S : Read L B) :
    Read L (fun i => (A i).prod (B i)) :=
  S.comap fun _ => Prod.snd

end Read

theorem Ctx.base_prod (L : Series u) (A : ∀ i, Env (X i)) (B : ∀ i, Env (Y i)) :
    base L (fun i => (A i).prod (B i)) = (base L A).prod (base L B) := by
  refine Ctx.ext rfl ?_
  funext i
  simp only [prod_b, base_b, Body.comap_tap, Function.id_comp, ← Body.tap_pair]
  rfl

variable [Costs]

namespace Ctx
open Read

theorem eval_left (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (S : Read L A) :
    (Γ.prod Δ).eval (S.left B) (grid x y) = Γ.eval S x := by
  rw [left, eval_comap (hx.prod hy)]
  exact inc_prod_left _ _ _ (fun i z => S.rep.f i (x i z))

theorem eval_right (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (T : Read L B) :
    (Γ.prod Δ).eval (T.right A) (grid x y) = Δ.eval T y := by
  rw [right, eval_comap (hx.prod hy)]
  exact inc_prod_right _ _ _ (fun i z => T.rep.f i (y i z))

/-- Telescope with a reading only on the right: can evaluate it in
isolation on the right, then the main reading on the product context
with this ticket requested on the right. -/
theorem eval_sup_right (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (T : Read L B) (R : Read L (fun i => (A i).prod (B i))) :
    (Γ.prod Δ).eval (T.right A ⊔ R) (grid x y) =
      Δ.eval T y + (Γ.prod (Δ.request T.rep y)).eval R (grid x (fun i z => y i z.1)) := by
  have t : T.right A = Read.mk _ (T.rep.comap (fun _ => Prod.snd)) := by
    rw [← comap_mk (Eventually.of_forall fun _ => Env.local_snd), mk_rep]
  rw [t, eval_mk_sup (hx.prod hy)]
  let r i z := T.rep.f i (y i z)
  exact congrArg₂ _ (inc_prod_right _ _ _ r)
    ((Γ.prod_att_right Δ _ r).eval R (grid x (fun i z => y i z.1)))

theorem eval_prod (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (S : Read L A) (T : Read L B) :
    (Γ.prod Δ).eval (S.left B ⊔ T.right A) (grid x y) =
      Γ.eval S x + Δ.eval T y := by
  rw [sup_comm, eval_sup_right hx hy, eval_left hx (hy.ext (Δ.request_ext T.rep y)),
    add_comm]

end Ctx

namespace Read
open Ctx

omit [Costs] in
theorem cost_on_prod (R : Read L (fun i => (A i).prod (B i))) :
    R.cost = ((base L A).prod (base L B)).eval R (grid (fun _ => id) (fun _ => id)) := by
  rw [cost, base_prod]; rfl

theorem cost_prod (R : Read L A) (S : Read L B) :
    (R.left B ⊔ S.right A).cost = R.cost + S.cost := by
  rw [cost_on_prod, eval_prod (assigns_base ..) (assigns_base ..)]; rfl

theorem cost_left (B : ∀ i, Env (Y i)) (R : Read L A) : (R.left B).cost = R.cost := by
  rw [cost_on_prod, eval_left (assigns_base ..) (assigns_base ..)]; rfl

theorem cost_right (A : ∀ i, Env (X i)) (S : Read L B) : (S.right A).cost = S.cost := by
  rw [cost_on_prod, eval_right (assigns_base ..) (assigns_base ..)]; rfl

end Read

section Pi

variable {κ : Type} [Fintype κ] {X : κ → ι → Type}
variable [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
variable {A : ∀ j i, Env (X j i)}

abbrev ProbeRequest.pi (p : ∀ j, ProbeRequest L (X j)) :
    ProbeRequest L (fun i => ∀ j, X j i) :=
  ⟨_, Raw.pi (fun j => (p j).P), fun i x j => (p j).f i (x j)⟩

omit [Costs] in
theorem Ctx.base_pi (L : Series u) (A : ∀ j i, Env (X j i)) :
    base L (fun i => Env.pi (fun j => A j i)) =
      pi (fun j => base L (A j)) := by
  refine Ctx.ext rfl ?_
  funext i
  simp only [pi_b, base_b, Body.comap_tap, Function.id_comp]
  exact tap_pi ..

open World

theorem Read.sup_pi (R : ∀ j, Read L (A j)) :
    (Finset.univ.sup (fun j => (R j).comap (fun _ x => x j)) :
      Read L (fun i => Env.pi (fun j => A j i))) =
      Read.mk _ (ProbeRequest.pi (fun j => (R j).rep)) := by
  refine ext fun W x hx => ?_
  simp only [sees_finset_sup, Finset.mem_univ, forall_true_left,
    sees_mk, hx, true_and, ProbeRequest.pi, supplies_pi]
  refine forall_congr' fun j => ?_
  rw [sees_comap, and_iff_right hx]
  conv_lhs => rw [← Read.mk_rep (R j)]
  rw [sees_mk, and_iff_right (assigns_pi.mp hx j)]
  exact Eventually.of_forall fun _ _ _ _ h => h j

end Pi

theorem Read.cost_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
    {A : ∀ j i, Env (X j i)}
    (R : ∀ j, Read L (A j)) :
    (Finset.univ.sup (fun j => (R j).comap (fun _ x => x j)) :
      Read L (fun i => Env.pi (fun j => A j i))).cost =
        ∑ j, (R j).cost := by
  rw [sup_pi, cost, Ctx.eval_mk (Ctx.assigns_base ..), Ctx.base_pi]
  exact Ctx.inc_pi (fun j => Ctx.base L (A j))
    (fun j => (R j).rep.P) (fun j => (R j).rep.f)

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
