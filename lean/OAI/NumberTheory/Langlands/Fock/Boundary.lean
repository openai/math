module

public import OAI.NumberTheory.Langlands.Fock.Port
public import OAI.NumberTheory.Langlands.Fock.Wardrobe
import OAI.NumberTheory.Langlands.Fock.Wardrobe.Pack

/-!
# Exterior net to pairability
-/

public section

namespace OAI.NumberTheory.Langlands.Fock

open DG Probe Wardrobe

variable {C D : Floor → DGCat.{0}} [∀ s, Stable (C s)] [∀ s, Stable (D s)]
    {dial : ℕ → Dial} {m : Net dial C} {n : Net dial D} {P : Val (C ∅)} {Q : Val (D ∅)}

variable [BUP.Law] [BankAPI] [LobbyLaw] [RackLaw] [PortLaw]

omit [RackLaw] in
private lemma op {I : Type} (U : UFrame I) [U.CI] {a : Bin (ring C) (ring D)}
    (h : m.Tensor n n P Q Q (binary a)) (ps : P.1.Passive)
    {s t u} (e : Cut s t u) :
    ∃ f, (Port.wallet (m.port U P s)).Mult (Port.wallet (n.port U Q t))
      (Port.wallet (n.port U Q u)) (origin a) (a e) f := by
  have t : (a e).Tri :=
    ⟨fun X => PortLaw.tri (h.right e ((C s).triCat.unpack X)),
      fun Y => PortLaw.tri (h.left e ((D t).triCat.unpack Y))⟩
  exact Port.mult _ _ _ _ _ t (h.tensors U e) (m.valid U P s) ps

theorem wardrobeLaw : WardrobeLaw where
  pair := by
    intro Λ L C D _ _ dial m n P Q w h r
    let U := UFrame.omega
    exact pack (C := fun s => (C s).triCat) (D := fun s => (D s).triCat) h.good r
      (fun s => Port.wallet (m.port U P s))
      (fun s => Port.wallet (n.port U Q s))
      (fun s => Port.valid _ (m.valid U P s))
      (fun s => Port.valid _ (n.valid U Q s))
      (Port.start _ (m.valid ..) (m.begins ..))
      (Port.start _ (n.valid ..) (n.begins ..))
      (fun e => Port.shows _ _ _ (PortLaw.tri ((h.project _).enhances e))
        ((h.project _).projects U h.passive e))
      (fun l => op U (h.prod l) h.passive)
      (fun l => op U (h.act l) h.passive)

end OAI.NumberTheory.Langlands.Fock
