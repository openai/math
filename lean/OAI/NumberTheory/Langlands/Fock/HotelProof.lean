module

public import OAI.NumberTheory.Langlands.Fock.Mural.TickLadder
public import OAI.NumberTheory.Langlands.Fock.Mural.SealMirror
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
import OAI.NumberTheory.Langlands.Probe.Repaint
import OAI.NumberTheory.Langlands.Fock.LobbyProof

/-! Proof of the hotel theorem from foundations and WardrobeLaw. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

open Probe LatticeModifications DG _root_.CategoryTheory

set_option backward.isDefEq.lazyProjDelta false

variable [PricingAPI]

namespace Mural

variable {Q : DG.Graph} {α : Type} [Fintype α] {d : α → ℕ}
    {C : DGCat.{0}} [Stable C] {I : Type} {B : VenueBook Q d C I} {P : Val C}

lemma tariff [ComparisonAPI] (h : B.Tuned P.1) (j : I) : Tariff d P (B.price j) := by
  obtain ⟨_,m,u⟩ := h
  obtain ⟨z,hz,k,hk,θ,e⟩ := u j
  rw [e, m.toView.eq (Probe.model d P) hz]
  exact ⟨z,hz,k,hk,θ,rfl⟩

variable [FrontAPI] {s : Seal B.base}
    {wire : Q.Obj → Q.Obj → Type} {u : Mural s wire}
    {E : Ac.{0}} [Abel E] {i : AF E C.triCat.ac} {r : Length E ℝ}

lemma glass (v : Venue r P.1 i) (cov : u.Covers)
    (a : s.Spec .full) (n : Narrow s) (t : ∀ j, Tariff d P (B.price j)) :
    ∃ k, u.Glass r P i k := by
  let k := mirror cov a n (fun j =>
    ⟨fun _ => (t j).complete.directComplete, fun _ => (t j).complete.inverseComplete⟩)
  refine ⟨k,?_,?_,?_⟩
  · intro j
    -- Display in Lit uses regrouping of F via af.trio
    exact ⟨⟨(a.complete j).direct trivial,(a.complete j).inverse trivial⟩,_, t j, a.display j⟩
  · intro N h x j
    have l := lens_product v.integral (t j).complete ((t j).product h) (v.desk.base x)
    exact (Shaft.display (a.display j)).trans (Shaft.of_scale (@l.high) (@l.low) l.mass)
  · intro A h x F e j
    have g : Shaft (s.price j) (s.price j) (A x) 0 :=
      Shaft.of_scale (fun z => (h j).high x z) (fun z => (h j).low x z) ((h j).mass x)
    exact g.iso (e.symm.app ·)

end Mural

/-- Constructing and pricing strand data via a mirror over probes,
then using the exterior grid. -/
theorem hotelLaw [ComparisonAPI] [FrontAPI] [SubLine.PatchAPI.{0}]
    [WardrobeLaw] [MoritaLaw] : HotelLaw where
  solve h := by
    obtain ⟨P,i,v,t,f⟩ := h.venue
    obtain ⟨_,g⟩ := Mural.glass (P := ⟨P,v.complete⟩) v h.covers h.spec h.narrow
      (Mural.tariff t)
    exact Mural.solved v g f

end OAI.NumberTheory.Langlands.Fock
