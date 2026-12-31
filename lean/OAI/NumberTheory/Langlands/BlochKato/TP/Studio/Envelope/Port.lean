module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope.Prism
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope.Warp

/-!
# Constant lift on intervals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope

open Function Lens DC

variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]

variable (p q : Submodule R V)

theorem warp_range :
    DC.Sub.map ⊤ (Lens.map q.subtype) = warp q := by
  rw [← warp_top, ← warp_map, q.map_subtype_top]

def enter : T R q ⟶d (warp q).cx :=
  (Lens.map q.subtype).codRestrict _ (fun x ↦ (warp_range q).le ⟨x,trivial,rfl⟩)

theorem enter_surj : Surjective (enter q).f := by
  rintro ⟨y,hy⟩
  obtain ⟨x,-,e⟩ := (warp_range q).ge hy
  exact ⟨x,Subtype.ext e⟩

theorem project_surj : Surjective (Lens.map (project p q)).f :=
  Lens.map_surj (p.submoduleOf q).mkQ_surjective

theorem enter_zero (x) :
    ((warp p).cut (warp q)).f ((enter q).f x) = 0 ↔
      (Lens.map (project p q)).f x = 0 := by
  rw [DC.Sub.cut_zero]
  change x ∈ ((warp p).comap (Lens.map q.subtype)).space ↔
    x ∈ (DC.Sub.comap ⊥ (Lens.map (project p q))).space
  have : p.comap q.subtype = Submodule.comap (project p q) ⊥ :=
    Submodule.ext fun x ↦ (project_zero p q x).symm
  rw [← warp_comap, this, warp_comap, warp_bot]

theorem exists_port :
    ∃ f : T R (carrier p q) ⟶d (warp p).interval (warp q),
      ∀ x, f.f ((Lens.map (project p q)).f x) =
        ((warp p).cut (warp q)).f ((enter q).f x) :=
  DC.Hom.exists_descHom _ (project_surj p q) (((warp p).cut (warp q)).comp (enter q))
    fun x ↦ (enter_zero p q x).mpr

/-- Canonical comparison from the lens of an interval to the interval of lenses. -/
def port : T R (carrier p q) ⟶d (warp p).interval (warp q) :=
  (exists_port p q).choose

theorem port_apply (x) :
    (port p q).f ((Lens.map (project p q)).f x) =
      ((warp p).cut (warp q)).f ((enter q).f x) :=
  (exists_port p q).choose_spec x

theorem port_bijective : Bijective (port p q).f := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z
    obtain ⟨x,rfl⟩ := project_surj p q z
    rw [port_apply]
    exact (enter_zero p q x).mp
  · intro z
    obtain ⟨y,rfl⟩ := (warp p).cut_surj (warp q) z
    obtain ⟨x,rfl⟩ := enter_surj q y
    exact ⟨_,port_apply p q x⟩

theorem port_lift {D : Type} [AddCommMonoid D] {s : Score D}
    {A : D → Submodule R V} (h : s.Ramp A) :
    (s.lift (fun d ↦ onInterval p q (A d))).map (port p q) =
      ((s.lift A).inside (warp q)).map ((warp p).cut (warp q)) := by
  change (s.lift (fun d ↦ ((A d).comap q.subtype).map (project p q))).map _ = _
  rw [s.lift_map, s.lift_comap _ h]
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨(enter q).f x, hx, (port_apply p q x).symm⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,rfl⟩ := enter_surj q y
    exact ⟨_,⟨x,hy,rfl⟩,port_apply p q x⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope
