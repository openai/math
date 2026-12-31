module

public import OAI.NumberTheory.Langlands.Fock.Tariff
public import OAI.NumberTheory.Langlands.Fock.Desk
public import OAI.NumberTheory.Langlands.Fock.Entrance
import OAI.NumberTheory.Langlands.Fock.LobbyProof

/-! Lobby passage under display into tariffs. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

open DG Probe

set_option backward.isDefEq.lazyProjDelta false

namespace Strand

variable {A B : DGCat.{0}} [Stable A] [Stable B]
    {E : Ac.{0}} (i : AF E A.triCat.ac)
    {R : DG.Shape} {π : Enh B (R ⤇ A)}

/-- Canonical reel. -/
abbrev reel (s : Strand π) : Reel E B.triCat :=
  Reel.pull i s.act.biaf

def Priced (s : Strand π) (P : Price A.triCat) : Prop :=
  P.Product P P s.prod.tri

end Strand

variable {A B : DGCat.{0}} [Stable A] [Stable B]
    {E : Ac.{0}} [Abel E] {i : AF E A.triCat.ac} {r : Length E ℝ}

theorem Venue.passive {P : Price A.triCat} (h : Venue r P i) :
    P.Passive :=
  h.desk.ext (f := fun X => (P.Z X).im) (g := fun _ => 0)
    (fun _ _ _ t => by dsimp only; rw [P.add t, Complex.add_im])
    (fun _ _ _ _ => (add_zero _).symm)
    (fun x => by rw [h.charge, Complex.ofReal_im])

namespace Lit

variable [PricingAPI] [FrontAPI] {α : Type} [Fintype α] {d : α → ℕ}
    {π : Enh B (cat ℚ d A)} {P : Val A} {Q : Price B.triCat}

theorem roll (h : Lit d π P Q) (ip : P.1.IsIntegral)
    {s : Strand π} (k : s.Priced P.1) :
    Roll P.1 Q Q s.act.biaf :=
  @LobbyLaw.roll lobbyLaw _ _ _ _ _ _ _ ip h.complete
    (product_biaf _ (h.positive _ k))

theorem projects (h : Lit d π P Q) (v : Venue r P.1 i)
    {s : Strand π} (k : s.Priced P.1) :
    (s.reel i).Projects Q r :=
  v.desk.projects (h.roll v.integral k)

variable [WardrobeLaw] {Λ : Type} {f : Λ → Strand π} {L : Labels Λ}

theorem pairLobby (h : Lit d π P Q) (v : Venue r P.1 i)
    (p : Strand.Sturdy f L) (k : ∀ l, (f l).Priced P.1) :
    ∀ t : Roll P.1 Q Q (f L.pair).act.biaf,
      (lobby (fun l => (f l).act.biaf) L.pair t).Pairable := by
  obtain ⟨T,⟨_,hz,_,hk,θ,rfl⟩,w⟩ := h.display
  have g : Strand.Fitted (tuner d hz hk θ) P ⟨Q,h.complete⟩ f L :=
    ⟨p, v.passive, w, k, fun l => h.positive (f l) (k l)⟩
  exact g.pair

theorem pair (h : Lit d π P Q) (v : Venue r P.1 i)
    (p : Strand.Sturdy f L) (k : ∀ l, (f l).Priced P.1)
    {G : Λ → Reel E B.triCat}
    (e : ∀ l, Nonempty (BiAI (G l).strip ((f l).reel i).strip))
    (t : (G L.pair).Preserves Q) (x : ℝ) :
    (reelDuo r G L.pair Q t x).Pairable := by
  have w := h.scale (l := 1) one_pos (middle-x)
  exact v.desk.back (a := fun l => (f l).act.biaf)
    (fun l => w.roll v.integral (k l)) (w.pairLobby v p k _) e rfl

end Lit
end OAI.NumberTheory.Langlands.Fock
