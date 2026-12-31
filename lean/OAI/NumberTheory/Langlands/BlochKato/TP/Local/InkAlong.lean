module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Ink
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.MapPad

/-! # Restricting the pole type preserves the ink hypothesis -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial

variable {R : Type} [CommRing R]

private theorem along {U V : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V]
    (i : RealInk R U) (j : RealInk R V) (f : U →ₗ[ℝ] V)
    (hw : i.write = j.write)
    (ho : ∀ r u, j.ok r (f u) → i.ok r u)
    (hu : ∀ r w, f (i.up r w) = j.up r w)
    (hp : ∀ a, f (i.principal a) = j.principal a)
    (hs : ∀ x, f (i.shift x) = j.shift x)
    (h : j.Realized) : i.Realized := by
  have hP {a u} : j.Pin a (f u) → i.Pin a u := by
    rintro ⟨ha,b,e,hb⟩
    exact ⟨ho _ _ ha,b,e,ho _ _ (by rwa [map_neg])⟩
  have hT {a b} : j.Twin a b → i.Twin a b := by
    rintro ⟨c,hc,e⟩
    exact ⟨c,hP (by rwa [map_zero]),e⟩
  constructor
  · rw [hw]; exact h.write_at_zero
  · rw [hw]; exact h.write_zero
  · rw [hw]; exact fun r hr => hT (h.write_one r hr)
  · rw [hw]; exact fun a b ha hb r hr => hT (h.write_mul a b ha hb r hr)
  · rw [hw]; exact fun a ha r s hr hs => hT (h.write_both a ha r s hr hs)
  · intro a ha r hr
    apply ho
    rw [hw, map_smul, RealInk.bill, hu]
    exact h.limit a ha r hr
  · intro a b ha hb r hr d hd
    rw [hw]
    obtain ⟨x,hx,e⟩ := h.split a b ha hb r hr d hd
    refine ⟨x,fun n => ho _ _ ?_,e⟩
    rw [map_smul, RealInk.tail, hu]
    exact hx n
  · intro a ha hn r hr
    apply hP
    rw [hw,map_smul,hp]
    exact h.scalar a ha hn r hr
  · intro x r hr
    apply hP
    rw [hw,map_smul,hs]
    exact h.marker x r hr

variable {P Q : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
  [AddCommGroup Q] [Lattice Q] [Module ℝ Q]
  {p : Pin →ₗ[ℝ] P} {q : Pin →ₗ[ℝ] Q}
  {f : P →ₗ[ℝ] Q} {A : Chart P} {A' : Chart Q}
  {B : Budget R (Cost Q)} {E : Point} [Module E.R R]

theorem Billed.restrictPole (h : Billed B E q)
    (hf : A.Respects f A') (he : ∀ a, f (p a) = q a) :
    Billed (restrictPole B hf) E p := by
  intro i
  obtain ⟨w, hw⟩ := h i
  refine ⟨w, along _ _ (mapCost f) rfl (fun _ _ => id) ?_ ?_ ?_ hw⟩
  · intro r m
    change mapCost f (Bills.up p i r m) = Bills.up q i r m
    refine cost_ext (fun j => ?_) fun _ => rfl
    rw [mapCost_fst,Bills.up_fst,Bills.up_fst, Finsupp.single_apply,Finsupp.single_apply]
    split
    · rw [map_smul,he]
    · exact map_zero _
  · simp [Bills.ink,Bills.principal,he]
  · simp [Bills.ink,Bills.shift]

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
