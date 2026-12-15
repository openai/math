module
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadModel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ} {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}

abbrev ProbeRequest.pack (p : ∀ i, ProbeRequest (L i) (X i)) :
    ProbeRequest (Series.pack u L) (fun z => X z.1 z.2) :=
  ⟨_, Raw.pack u (fun i => (p i).P), fun z => (p z.1).f z.2⟩

variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]
variable [∀ i j, Finite (Y i j)] [∀ i j, Nonempty (Y i j)]

abbrev Rig.pack (r : ∀ i, Rig (L i) (X i) (B i)) :
    Rig (Series.pack u L) (fun z => X z.1 z.2) (fun z => B z.1 z.2) where
  b z := (r z.1).b z.2
  fee := Asymptotic.pack u v (fun i => (r i).fee)
  enc := (eventually_tensor ..).mpr (.of_forall fun i => (r i).enc)

namespace Ctx

variable {u}
variable {D : ι × κ → Type} [∀ z, Finite (D z)] [∀ z, Nonempty (D z)]
variable {Γ : Ctx (Series.pack u L) D} {Δ : ∀ i, Ctx (L i) (fun j => D (i,j))}
variable {x : ∀ z, D z → X z.1 z.2}

def Slices (Γ : Ctx (Series.pack u L) D) (Δ : ∀ i, Ctx (L i) (fun j => D (i,j))) : Prop :=
  ∀ᶠ i in u, ∀ j, Γ.A (i,j) = (Δ i).A j ∧ Γ.b (i,j) = (Δ i).b j

theorem slices_exists (Γ : Ctx (Series.pack u L) D) :
    ∃ Δ : ∀ i, Ctx (L i) (fun j => D (i,j)), Γ.Slices Δ := by
  classical
  let Δ i : Ctx (L i) (fun j => D (i,j)) :=
    if h : ∀ᶠ j in v, (Γ.b (i,j)).Sep then
      ⟨fun j => Γ.A (i,j), fun j => Γ.b (i,j), h⟩
    else base (L i) (fun j => Γ.A (i,j))
  refine ⟨Δ, ?_⟩
  filter_upwards [(eventually_tensor ..).mp Γ.sep] with i hi
  simp [Δ, hi]

theorem Slices.price (h : Γ.Slices Δ) :
    Γ.price = Asymptotic.pack u v (fun i => (Δ i).price) := by
  simp only [Ctx.price, Asymptotic.pack_mk]
  exact Asymptotic.mk_congr ((eventually_tensor ..).mpr (h.mono fun i hi =>
    .of_forall fun j => congrArg₂ _ (hi j).2 (hi j).1))

omit [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)] in
theorem Slices.request (h : Γ.Slices Δ) (p : ∀ i, ProbeRequest (L i) (X i))
    (x : ∀ z, D z → X z.1 z.2) :
    (Γ.request (ProbeRequest.pack u p) x).Slices
      (fun i => (Δ i).request (p i) (fun j => x (i,j))) := by
  filter_upwards [h] with i hi
  intro j
  simp only [Ctx.request, att_A, att_b, (hi j).1, (hi j).2]
  exact ⟨trivial,trivial⟩

omit [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)] in
theorem Slices.charge (h : Γ.Slices Δ) (p : ∀ i, ProbeRequest (L i) (X i))
    (x : ∀ z, D z → X z.1 z.2) :
    Γ.charge (ProbeRequest.pack u p) x =
      Asymptotic.pack u v (fun i => (Δ i).charge (p i) (fun j => x (i,j))) := by
  have hs : (ProbeRequest.pack u p).P.seed.Slices (fun i => (p i).P.seed) :=
    .of_forall fun _ _ => ⟨rfl,rfl⟩
  simp only [Ctx.charge, inc, Asymptotic.pack_sub]
  exact congrArg₂ _ (congrArg₂ _ (h.request p x).price h.price) hs.price

theorem Slices.run (h : Γ.Slices Δ) (r : ∀ i, Rig (L i) (X i) (B i))
    (x : ∀ z, D z → X z.1 z.2) :
    (Γ.run (Rig.pack u r) x).Slices (fun i => (Δ i).run (r i) (fun j => x (i,j))) := by
  filter_upwards [h] with i hi
  intro j
  simp only [run_A, run_b, (hi j).1, (hi j).2]
  exact ⟨trivial,trivial⟩

omit [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)] in
/-- Assignments split after a free addition. -/
theorem Assigns.slices_exists [Costs]
    (hx : Γ.Assigns (fun z => A z.1 z.2) x) :
    ∃ (b : ∀ z, Body ((Series.pack u L).lab z) (D z))
      (Δ : ∀ i, Ctx (L i) (fun j => D (i,j))),
      Γ.Free b ∧ (Γ.more b).Slices Δ ∧
      ∀ᶠ i in u, (Δ i).Assigns (A i) (fun j => x (i,j)) := by
  let b z := Body.tap ((Series.pack u L).lab z) 0 (x z)
  obtain ⟨Δ,h⟩ := Ctx.slices_exists (Γ.more b)
  refine ⟨b, Δ, hx.2, h, ?_⟩
  filter_upwards [h, (eventually_tensor ..).mp hx.1] with i hi hx
  refine ⟨hx.mono fun j hj => ?_, at_body (.of_forall fun j => ?_)⟩
  · rw [← (hi j).1]
    exact hj
  · rw [← (hi j).2, more_b]
    simp [b,add_assoc]

end Ctx

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
