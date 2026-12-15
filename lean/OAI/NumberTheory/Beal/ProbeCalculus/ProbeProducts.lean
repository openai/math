module
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeValuation

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Raw

theorem port_prod (I : Sector) (P : Raw L X) (Q : Raw L Y) :
    ((P.port I).prod (Q.port I)).Iso ((P.prod Q).port I)
      (fun _ => Equiv.prodProdProdComm ..) where
  env := .of_forall fun i _ _ _ => by
    constructor
    · rintro ⟨h,hp,hq⟩
      exact ⟨⟨fun k => (congrArg Prod.fst (h k) : _),hp⟩,
        fun k => (congrArg Prod.snd (h k) : _),hq⟩
    · rintro ⟨⟨hx,hp⟩,hy,hq⟩
      exact ⟨fun k => Prod.ext (hx k) (hy k), hp, hq⟩
  body := .of_forall fun i => by
    rw [port_b, Ctx.prod_b, port_b, port_b,
      Body.comap_add, Body.comap_comap, Body.comap_comap]
    rfl

theorem port_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (I : Sector) (P : ∀ j, Raw L (X j)) :
    (Ctx.pi (fun j => (P j).port I)).Iso ((pi P).port I)
      (fun _ => (Equiv.arrowProdEquivProdArrow ..).symm) where
  env := .of_forall fun i _ _ _ =>
    ⟨fun h j => ⟨fun k => congrFun (h.1 k) j, h.2 j⟩,
      fun h => ⟨fun k => funext fun j => (h j).1 k, fun j => (h j).2⟩⟩
  body := .of_forall fun i => by
    rw [port_b, Ctx.pi_b, Body.comap_sum]
    simp only [port_b, Body.comap_comap]
    rfl

end Raw

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

theorem len_prod (P : Probe L I X) (Q : Probe L I Y) :
    (P.prod Q).len = P.len + Q.len := by
  rw [prod, len_mk, len_def, len_def]
  unfold Raw.len
  rw [(Raw.port_prod ..).price, Ctx.price_prod, Raw.seed_price_prod]
  abel

theorem len_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (P : ∀ j, Probe L I (X j)) :
    (pi P).len = ∑ j, (P j).len := by
  have he := mk_pi (I := I) (fun j => (P j).rep)
  simp only [mk_rep] at he
  rw [← he, len_mk]
  simp_rw [len_def]
  unfold Raw.len
  rw [(Raw.port_pi ..).price, Ctx.price_pi, Raw.seed_price_pi, Finset.sum_sub_distrib]

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
