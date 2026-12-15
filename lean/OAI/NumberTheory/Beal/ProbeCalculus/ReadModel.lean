module
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadRealization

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

structure Rig (L : Series u) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (B : ∀ i, Env (Y i)) where
  b : ∀ i, Body (L.lab i) (X i × Y i)
  fee : Asymptotic u
  enc : ∀ᶠ i in u, (b i).Encodes Prod.snd

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
variable {R S : Read L A} {x : ∀ i, D i → X i}

@[simps]
def Ctx.run (Γ : Ctx L D) (r : Rig L X B) (x : ∀ i, D i → X i) :
    Ctx L (fun i => D i × Y i) where
  A i := (Γ.A i).prod (B i)
  b i := (Γ.b i).comap Prod.fst + (r.b i).comap (fun p => (x i p.1,p.2))
  sep := by
    filter_upwards [Γ.sep, r.enc] with i hs he
    exact ((hs.encodes_comap _).add_right _).pair
      ((he.comap (fun p : D i × Y i => (x i p.1,p.2))).add_left _)

theorem Ctx.run_ext (Γ : Ctx L D) (r : Rig L X B) (x : ∀ i, D i → X i) :
    Γ.Ext (Γ.run r x) (fun _ => Prod.fst) :=
  ⟨.of_forall fun _ => Env.local_fst, .of_forall fun _ => ⟨_,rfl⟩⟩

def Read.Models (R : Read L A) (r : Rig L X B) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Γ : Ctx L D⦄ ⦃x : ∀ i, D i → X i⦄, Γ.Assigns A x →
    Γ.eval R x = (Γ.run r x).price - Γ.price - r.fee

namespace Rig

@[simps]
def basic (b : ∀ i, Body (L.lab i) (X i)) :
    Rig L X (fun _ => Env.atom default Unit) where
  b i := (b i).comap Prod.fst
  fee := 0
  enc := .of_forall fun _ => ⟨⊥, by simp, fun _ _ _ => rfl⟩

@[simps]
def ticket (p : ProbeRequest L X) : Rig L X p.P.B where
  b i := (p.P.b i).comap (fun z => (p.f i z.1,z.2))
  fee := p.P.seed.price
  enc := p.P.sep.mono fun _ hs => (hs.encodes_comap _).mono (fun _ _ e => (Prod.mk.inj e).2)

@[simps]
def comap (r : Rig L X B) (f : ∀ i, Z i → X i) : Rig L Z B where
  b i := (r.b i).comap (fun p => (f i p.1,p.2))
  fee := r.fee
  enc := r.enc.mono fun i he => he.comap (fun p : Z i × Y i => (f i p.1,p.2))

@[simps]
def join (r : Rig L X B) (s : Rig L X C) : Rig L X (fun i => (B i).prod (C i)) where
  b i := (r.b i).comap (fun p => (p.1,p.2.1)) + (s.b i).comap (fun p => (p.1,p.2.2))
  fee := r.fee + s.fee
  enc := by
    filter_upwards [r.enc,s.enc] with i hr hs
    exact ((hr.comap (fun p : X i × Y i × Z i => (p.1,p.2.1))).add_right _).pair
      ((hs.comap (fun p : X i × Y i × Z i => (p.1,p.2.2))).add_left _)

end Rig

namespace Ctx

theorem run_ticket (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    Γ.run (.ticket p) x = Γ.request p x :=
  Ctx.ext (by funext; simp [request]) (by funext; simp [request, Function.comp_def])

theorem run_swap (Γ : Ctx L D) (r : Rig L X B) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    ((Γ.run r x).request p (fun i z => x i z.1)).Iso
      ((Γ.request p x).run r (fun i z => x i z.1)) (fun _ => swap3 ..) where
  env := .of_forall fun _ _ _ _ => and_right_comm
  body := .of_forall fun _ => by
    simp only [run_b, request, att_b, Body.comap_add, Body.comap_comap]
    exact add_right_comm ..

theorem run_join (Γ : Ctx L D) (r : Rig L X B) (s : Rig L X C) (x : ∀ i, D i → X i) :
    (Γ.run (r.join s) x).Iso ((Γ.run r x).run s (fun i z => x i z.1))
      (fun _ => Equiv.prodAssoc ..) where
  env := .of_forall fun _ _ _ _ => and_assoc
  body := .of_forall fun _ => by
    simp only [run_b, Rig.join_b, Body.comap_add, Body.comap_comap]
    exact add_assoc ..

theorem Free.run {b : ∀ i, Body (L.lab i) (D i)} (h : Γ.Free b)
    (r : Rig L X B) (x : ∀ i, D i → X i) :
    ((Γ.more b).run r x).price = (Γ.run r x).price := by
  have e : (Γ.more b).run r x = (Γ.run r x).more (fun i => (b i).comap Prod.fst) := by
    refine Ctx.ext (by funext; simp) ?_
    funext i
    simp only [run_b, more_b, Body.comap_add]
    exact add_right_comm ..
  rw [e]
  exact h (Γ.run_ext r x)

end Ctx

namespace Read
open Ctx

variable [Costs] {r : Rig L X B}

theorem models_basic {b : ∀ i, Body (L.lab i) (X i)} :
    R.Models (.basic b) ↔ R.Realizes b := by
  unfold Models Realizes
  refine forall_congr' fun D => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Γ => forall_congr' fun x => imp_congr_right fun hx => ?_
  have e : (Γ.more (fun i => (b i).comap (x i))).Iso (Γ.run (.basic b) x)
      (fun _ => Equiv.prodPUnit _) :=
    ⟨.of_forall fun _ _ _ _ => ⟨And.left, fun h => ⟨h, Env.rel_refl⟩⟩,
      .of_forall fun _ => by
        simp only [run_b, Rig.basic_b, more_b, Body.comap_add, Body.comap_comap]
        rfl⟩
  rw [e.price, Rig.basic_fee, sub_zero]

theorem models_ticket (p : ProbeRequest L X) : (mk A p).Models (.ticket p) := by
  intro D _ _ Γ x hx
  rw [eval_mk hx, run_ticket]
  rfl

theorem Models.comap (h : R.Models r) {f : ∀ i, Z i → X i}
    (hf : ∀ᶠ i in u, (C i).Local (A i) (f i)) :
    (R.comap f : Read L C).Models (r.comap f) := by
  intro D _ _ Γ x hx
  have e : Γ.run (r.comap f) x = Γ.run r (fun i z => f i (x i z)) :=
    Ctx.ext (by funext; simp) (by funext; simp [Function.comp_def])
  rw [eval_comap hx, h (hx.map hf), e, Rig.comap_fee]

/-- Telescope with a rig. -/
theorem Models.eval_sup (h : R.Models r) (hx : Γ.Assigns A x) (S : Read L A) :
    Γ.eval (R ⊔ S) x =
      Γ.eval R x + (Γ.run r x).eval S (fun i z => x i z.1) := by
  rw [sup_comm, Ctx.eval_sup hx, h hx, h (hx.ext (Γ.request_ext S.rep x))]
  rw [(Γ.run_swap r S.rep x).price]
  change ((Γ.request S.rep x).price - Γ.price - S.rep.P.seed.price) + _ =
    _ + (((Γ.run r x).request S.rep (fun i z => x i z.1)).price -
      (Γ.run r x).price - S.rep.P.seed.price)
  abel

theorem Models.sup {s : Rig L X C} (h : R.Models r) (k : S.Models s) :
    (R ⊔ S).Models (r.join s) := by
  intro D _ _ Γ x hx
  rw [h.eval_sup hx, h hx, k (hx.ext (Γ.run_ext r x)), (Γ.run_join r s x).price,
    Rig.join_fee]
  abel

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
