module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.CallAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HaveRect.RectAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Slide
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SignedSource

/-!
# Lift globe through signed jackets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio
open RR

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

namespace Cadre.Binding

variable {D : Cadre K} {P : Packets K}
  {L : D.Binding P} {c : Catalog (Profile K) (Pole K)}

private theorem portable (S : SignedAPI P c) (n : L.Natural)
    (J : ∀ U, (L.jacket U).OK c) : L.Portable where
  natural := n
  ink_add hx hy := ((J _).iso.draws _).add hx hy
  mono U := (J U).rect.toRect.mono
  mono' U := (J U).signed.mono
  bind {U V} f k fee := by
    have df : Draws (D.rect U).W ((D.rect V).slide k).W f := by
      refine Draws.of_lin fun d x hx => ?_
      change f x ∈ D.X V (k + d)
      rw [add_comm]
      exact fee hx
    have dst := (J V).slide k
    refine ⟨S.lift (J U) dst df, ⟨fee, ?_, fun hx => S.lift_ink (J U) dst df hx⟩, ?_⟩
    · intro d x hd hx
      rw [add_comm]
      exact S.lift_mem (J U) dst df hd hx
    · intro F H
      refine (S.lift_eq (J U) dst df ?_ fun _ _ hx => H.ink hx).symm
      intro d hd x hx
      change F x ∈ L.X V (Studio.rect k + d)
      rw [add_comm]
      exact H.right hd hx

end Cadre.Binding
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch

open Studio Local

theorem liftCalls [HaveRect] : CallAPI where
  call := by
    intro K _ _ _ _ _ _ _ _ R _ D P L G h primed g
    have pack := HaveRect.signed P R h.decorated.feasible
    obtain ⟨m⟩ := (Cadre.Binding.portable pack h.natural h.jacket).meridian g
    have sat U d (hd : P.Null d) : (P.bar D.b).sat (L.X U) d = L.X U d :=
      (h.decorated.signed U).sat (fun i => (L.fixed.pos i).le) hd
    let c : Carillon L.fixed.stage.spools (tack K) G := {
      act i U := ⟨m.ray i U, m.ray_carries i U (sat U) _ _⟩
      clear i U := fun a b hab => (primed.loom U).covered i
        (show Pole.pin K a ⊓ Pole.pin K b = 0 by rw [← Pole.pin_inf, hab, map_zero])
      natural i _ _ f s := m.ray_natural i s f
      comm ne := m.ray_comm _ _ ne }
    exact ⟨m, c, fun _ _ _ => rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch
