module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixture
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HaveRect.RectAPI

/-!
# Binding a coefficient system
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

section

open RR

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

lemma Cadre.draws (D : Cadre K) {U V : Coef} (f : U →+ V) :
    Draws (D.rect U).W (D.rect V).W (D.map f) :=
  .of_lin fun b _ hx => D.goes f b hx

lemma SignedAPI.exists_binding {D : Cadre K} {P : Packets K}
    {c : Catalog (Profile K) (Pole K)} (H : SignedAPI P c)
    (vert : D.Vertical) (ok : ∀ U, (D.rect U).OK c) :
    ∃ L : D.Binding P, L.Natural ∧ L.fixed.Vertical ∧ ∀ U, (L.jacket U).OK c := by
  choose J h using fun U => H.exists_jacket _ (ok U)
  let L : D.Binding P := {
    M := fun U => .of _ (J U).S.A
    X := fun U => (J U).S.W
    ink := fun U => (J U).ink
    map := fun f => H.lift (h _) (h _) (D.draws f)
    map_id := fun U => H.lift_id _ _ fun _ _ _ => LinearMap.congr_fun (D.map_id U) _
    map_comp := fun g f => H.lift_comp _ _ _ _ _ _ fun _ _ _ =>
      LinearMap.congr_fun (D.map_comp g f) _
    map_add := fun f g => H.lift_add _ _ _ _ _ fun _ _ _ =>
      LinearMap.congr_fun (D.map_add f g) _
    goes := fun f _ hd _ hx => H.lift_mem _ _ _ hd hx
  }
  refine ⟨L, fun {_ _} f _ _ hx => (H.lift_ink (h _) (h _) (D.draws f) hx).symm, ?_, ?_⟩
  · intro U V W f g hf e hg d hd
    have ses := H.lift_ses (h U) (h V) (h W) rfl rfl rfl rfl (D.draws f) (D.draws g)
    obtain ⟨i,k,s⟩ := (DrawSES.iff (H.lift_draws _ _ _ _) (H.lift_draws _ _ _ _)).mp
      (ses (fun b => (DrawSES.iff (D.draws f b) (D.draws g b)).mpr (by
        have v := vert f g hf e hg b
        exact ⟨v.inj,v.ex,v.surj⟩)) ⟨d,hd⟩)
    exact ⟨i,k,s⟩
  · intro U
    change Jacket.OK (P := P) (X := D.rect U) ⟨{ (J U).S with t := (D.rect U).t }, (J U).ink⟩ c
    rw [← (h U).weight]
    exact h U

end

theorem haveFixtures [HaveRect] : HaveFixtures where
  get := by
    intro K _ _ _ _ _ _ _ _ D P R _ equip feasible fast comp
    obtain ⟨L, nat, vert, ok⟩ := (HaveRect.signed P R feasible).exists_binding
      equip.vertical equip.rect
    exact ⟨L, equip, nat,
      ⟨equip.rendered, vert, fun U => (ok U).signed, feasible, fast, comp⟩, ok⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
