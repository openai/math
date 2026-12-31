module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Planar
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Roll

/-!
# Cell-wise seller to Replay

It suffices, for the existence of a resolving ore with cameras,
to have readable cells with a covering property.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac

variable {G : Sweep.Grid} {X Y : RatSlot} {f : ℝ}
    {P : Partner Y f} {h : Colors Y} {E : Edge G X Y 0} {F : Film E P h}

variable {masks : Set (E.S ⟶ E.S)} {tags : ℕ → Tags E.S} {n : ℕ → ℕ}
    {cells : X.Act → Prop} {rx : Carry X}

theorem of_readable (hΓ : TriCat.Exact (lens G X 0)) (hS : TriCat.Exact E.S)
    (hσ : ∀ σ, TriCat.Exact (h.act σ)) (loc : F.Local)
    (r : ∀ V, cells V → Readable F masks tags n V) (cover : CanCover E f cells rx) :
    ∃ O : Ore E, Resolves O f rx ∧ Cameras O F tags n := by
  let O : Ore E :=
    { masks
      raw := fun B => B.Finite ∧ ∀ V ∈ B, IsRaw cells V }
  have read {B} (h : O.raw B) : ∀ V ∈ B, Readable F masks tags n V := by
    intro V hV
    obtain ⟨J,j,p,h⟩ := h.2 V hV
    exact readable_pack p hΓ hS loc hσ fun i => r _ (h i)
  refine ⟨O, ⟨fun h _ m => ⟨(read h _ m).cooled, (read h _ m).heart⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro B h
    obtain ⟨c,hc⟩ := (h.1.image fun V => X.Q.mass ((lens G X 0).obj V)).bddAbove
    exact ⟨c, fun _ m => hc (Set.mem_image_of_mem _ m)⟩
  · intro B h d η hp
    obtain ⟨s,h₁,h₂,h⟩ := cover.data h d η hp
    exact ⟨s,s,⟨h₁,h₂⟩,⟨h₁,h₂⟩,h⟩
  · intro B h η hp
    have := h.1.fintype
    obtain ⟨s,sub,a⟩ := incoming_uniform (fun v : B => read h v v.prop) η hp
    exact ⟨s,sub, fun v m => a ⟨v,m⟩⟩
  · intro B h s sub η hp
    have := h.1.fintype
    choose c hc using fun v : B => (read h v v.prop).hears s sub 1 η hp
    obtain ⟨d,hd⟩ := (Set.finite_range c).bddAbove
    refine ⟨d,?_⟩
    filter_upwards [eventually_all.mpr hc] with t ht
    intro V m
    obtain ⟨W,card,rk,he⟩ := ht ⟨V,m⟩
    have bd := hd (Set.mem_range_self (f := c) ⟨V,m⟩)
    refine ⟨W.layout, W.layout_valid (by simpa using card), ?_, (read h _ m).cooled, fun σ => ?_⟩
    · exact (Length.apply_bipro ..).le.trans (rk.trans bd)
    · exact ((he σ).mono le_rfl bd).roll hp.le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
