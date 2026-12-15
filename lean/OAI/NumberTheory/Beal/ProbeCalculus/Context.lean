module
public import OAI.NumberTheory.Beal.ProbeCalculus.RawProbes

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}

namespace Ctx

/-! ### Extension and isomorphism -/

theorem ext_refl (Γ : Ctx L C) : Γ.Ext Γ (fun _ => id) :=
  ⟨Eventually.of_forall fun _ => Env.local_id,
    Eventually.of_forall fun _ => ⟨0, by simp⟩⟩

theorem Ext.trans (h : Γ.Ext Δ f) {g : ∀ i, E i → D i} (k : Δ.Ext Θ g) :
    Γ.Ext Θ (fun i c => f i (g i c)) where
  local' := by
    filter_upwards [h.local', k.local'] with i hi ki using hi.comp ki
  more := by
    filter_upwards [h.more, k.more] with i hi ki
    obtain ⟨b,hb⟩ := hi
    obtain ⟨c,hc⟩ := ki
    exact ⟨b.comap (g i) + c, by rw [hc, hb, Body.comap_add, Body.comap_comap, add_assoc]; rfl⟩

theorem Ext.congr (h : Γ.Ext Δ f) {f' : ∀ i, D i → C i}
    (k : ∀ᶠ i in u, f i = f' i) : Γ.Ext Δ f' where
  local' := by
    filter_upwards [h.local', k] with i hi ki using ki ▸ hi
  more := by
    filter_upwards [h.more, k] with i hi ki using ki ▸ hi

theorem iso_refl (Γ : Ctx L C) : Γ.Iso Γ (fun i => Equiv.refl (C i)) :=
  ⟨Eventually.of_forall fun _ _ _ _ => Iff.rfl, Eventually.of_forall fun _ => by simp⟩

theorem Iso.trans (h : Γ.Iso Δ e) {d : ∀ i, E i ≃ D i} (k : Δ.Iso Θ d) :
    Γ.Iso Θ (fun i => (d i).trans (e i)) where
  env := by
    filter_upwards [k.env, h.env] with i ki hi using ki.trans hi
  body := by
    filter_upwards [k.body, h.body] with i ki hi
    rw [ki, hi, Body.comap_comap]; rfl

theorem Iso.symm (h : Γ.Iso Δ e) : Δ.Iso Γ (fun i => (e i).symm) where
  env := h.env.mono fun _ hi => hi.symm
  body := by
    filter_upwards [h.body] with i hi
    simp [hi]

theorem Iso.ext (h : Γ.Iso Δ e) : Γ.Ext Δ (fun i => e i) :=
  ⟨h.env.mono fun _ hi => hi.local,
    h.body.mono fun _ hi => ⟨0, by rw [add_zero]; exact hi⟩⟩

theorem prod_ext_left (Γ : Ctx L C) (Δ : Ctx L D) :
    Γ.Ext (Γ.prod Δ) (fun _ => Prod.fst) :=
  ⟨Eventually.of_forall fun _ => Env.local_fst, Eventually.of_forall fun _ => ⟨_, rfl⟩⟩

theorem prod_ext_right (Γ : Ctx L C) (Δ : Ctx L D) :
    Δ.Ext (Γ.prod Δ) (fun _ => Prod.snd) :=
  ⟨Eventually.of_forall fun _ => Env.local_snd,
    Eventually.of_forall fun _ => ⟨_, (add_comm _ _)⟩⟩

theorem iso_swap (Γ : Ctx L C) (Δ : Ctx L D) :
    (Γ.prod Δ).Iso (Δ.prod Γ) (fun _ => Equiv.prodComm ..) where
  env := Eventually.of_forall fun _ _ _ _ => and_comm
  body := Eventually.of_forall fun _ => by
    simp only [prod_b, Body.comap_add, Body.comap_comap]
    exact add_comm ..

theorem more_ext (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) :
    Γ.Ext (Γ.more b) (fun _ => id) :=
  ⟨Eventually.of_forall fun _ => Env.local_id,
    Eventually.of_forall fun i => ⟨b i, by simp⟩⟩

/-! ### Shifting -/

@[simp] theorem shift_zero (Γ : Ctx L C) : Γ.shift 0 = Γ :=
  Ctx.ext rfl (funext fun _ => by simp)

theorem shift_shift (Γ : Ctx L C) (s t : ι → Plane) :
    (Γ.shift s).shift t = Γ.shift (s+t) :=
  Ctx.ext rfl (funext fun _ => by simp)

theorem shift_prod (Γ : Ctx L C) (Δ : Ctx L D) (s : ι → Plane) :
    (Γ.prod Δ).shift s = (Γ.shift s).prod (Δ.shift s) :=
  Ctx.ext rfl (funext fun _ => by simp)

theorem Ext.shift (h : Γ.Ext Δ f) (s : ι → Plane) :
    (Γ.shift s).Ext (Δ.shift s) f where
  local' := h.local'
  more := by
    filter_upwards [h.more] with i hi
    obtain ⟨b,hb⟩ := hi
    exact ⟨b.shift (s i), by simp [hb]⟩

theorem Iso.shift (h : Γ.Iso Δ e) (s : ι → Plane) :
    (Γ.shift s).Iso (Δ.shift s) e where
  env := h.env
  body := h.body.mono fun _ hi => by simp [hi]

/-! ### Typing -/

theorem Typed.ext (h : Γ.Typed I x) (k : Γ.Ext Δ f) :
    Δ.Typed I (fun i d => x i (f i d)) := by
  filter_upwards [h, k.local'] with i hi ki using hi.comp ki

theorem Local.ext (h : Γ.Local A x) (k : Γ.Ext Δ f) :
    Δ.Local A (fun i d => x i (f i d)) := by
  filter_upwards [h, k.local'] with i hi ki using hi.comp ki

theorem Local.congr (h : Γ.Local A x) (k : ∀ᶠ i in u, x i = x' i) : Γ.Local A x' := by
  filter_upwards [h, k] with i hi ki using ki ▸ hi

theorem local_const (Γ : Ctx L C) (A : ∀ i, Env (X i)) (x : ∀ i, X i) :
    Γ.Local A (fun i _ => x i) :=
  Eventually.of_forall fun _ _ _ _ _ => Env.rel_refl

/-! ### Price -/

variable [Costs]

/-- Version for eventual bijections presented as maps. -/
theorem price_iso_of_eventually
    (h : ∀ᶠ i in u, ∃ e : D i ≃ C i, (Δ.A i).IsIso (Γ.A i) e ∧
      Δ.b i = (Γ.b i).comap e) :
    Δ.price = Γ.price := by
  apply Asymptotic.mk_congr
  filter_upwards [h, Γ.sep] with i hi hs
  obtain ⟨e,hA,hb⟩ := hi
  rw [hb]
  exact Costs.cost_iso hA hs

theorem Iso.price (h : Γ.Iso Δ e) : Δ.price = Γ.price := by
  apply price_iso_of_eventually
  filter_upwards [h.env, h.body] with i hi hb using ⟨_,hi,hb⟩

theorem price_prod (Γ : Ctx L C) (Δ : Ctx L D) :
    (Γ.prod Δ).price = Γ.price + Δ.price := by
  unfold price
  rw [← Asymptotic.mk_add]
  apply Asymptotic.mk_congr
  filter_upwards [Γ.sep, Δ.sep] with i hg hd using Costs.cost_prod _ _ hg hd

theorem price_shift (Γ : Ctx L C) (s : ι → Plane) :
    (Γ.shift s).price = Γ.price + Asymptotic.mk u (fun i => (Γ.A i).drift (s i)) := by
  unfold price
  rw [← Asymptotic.mk_add]
  exact Asymptotic.mk_congr (Γ.sep.mono fun _ h => Costs.cost_shift _ h _)

end Ctx

/-! ### Drift -/

section

variable [Costs]
  (K : PriceModel)
  {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

include K

theorem drift_prod (A : Env X) (B : Env Y) (a : Plane) :
    (A.prod B).drift a = A.drift a + B.drift a := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨S,rfl⟩ := B.rows_exists
  rw [← Rows.env_prod, Costs.drift K, Costs.drift K, Costs.drift K]
  exact Fintype.sum_sum_type (fun x : R.ι ⊕ S.ι => (Sum.elim R.tag S.tag x).dot a *
    Real.log (Nat.card (Sum.elim R.α S.α x)))

theorem drift_atom (I : Sector) (a : Plane) :
    (Env.atom I X).drift a = I.dot a * Real.log (Nat.card X) := by
  rw [← Rows.env_atom, Costs.drift K]
  simp [Rows.drift, Rows.atom]
  convert one_mul _ using 2
  exact_mod_cast Fintype.card_unique (α := Unit)

end
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
