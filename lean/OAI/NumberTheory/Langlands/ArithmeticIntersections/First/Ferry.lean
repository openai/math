module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Pilot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Sounding
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Fare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Listen
import OAI.NumberTheory.Langlands.RankLimit.Shoal

/-!
# Ferrying a pairing to arithmetic

Extract the fleet and the audition. Fare → existence of mates.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Arith Search Receiver

variable {I : Type} (d : Setup I)
    {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {J : I → Type} [∀ i, CompleteLattice (J i)] [∀ i, Ranked (J i)] [∀ i, CutOK (J i)]
    {R S : Arith} [Ambient R] [Full S]
    (A : d.Ω → Row R.B)
    (H : ∀ w : d.Ω, Score (J w.2) → Score (A w).bdl.Cut)
    (x : ∀ w : d.Ω, Tray d.g (d.n w.2) (J w.2))
    (l : ∀ i, RankHom L (J i)) (D : Degree L)

def manifest (w : d.Ω) (f : Score L) := H w ((l w.2).mapScore f)

attribute [local instance] Bridge.cohWide Bridge.cohMid

theorem ferry [ChargeTensorAPI] [d.W.CI] (p : Passage d.W (fun _ => R) S)
    (r : ℝ) (hr : 0 < r) (hl : ∀ᶠ i in d.U.f, 0 < (l i).scale)
    (hp : 0 < den L) (hd : D.Neutral)
    (h : SearchOutput d H (debt d A) x)
    (ha : ∀ᶠ w in d.W.f, (A w).bdl.Neutral)
    (hb : ∀ᶠ w in d.W.f, Beats (manifest d A H l w) D (A w).bdl.degree)
    (hc : ∀ f : Score L, f.Bounded → ∀ᶠ w in d.W.f, (manifest d A H l w f).L2)
    {t} (ht : Tailor t) :
    ∃ u, ∃ F : Fleet p u, ∃ e : Pilot D (manifest d A H l) F,
      (∀ i, Tagged (F.harvest i) t (r * den L)) ∧
      F.Y.Neutral ∧ e.accord.ratio = r ∧ e.accord.Blends D ∧
      ∀ f, Fare d H (debt d A) x l f → (∀ t, D (f.gt t) ≠ ⊥) → ∃ g, e.accord.rel f g := by
  have pos := mul_pos hr hp
  obtain ⟨u,hu,F,tagged,hF,hY⟩ := soundFleet d A H x p h ha _ pos ht
  let L' w (v : (A w).bdl.Cut) := RankIcc (bot_le : ⊥ ≤ v)
  let dest := RankLimit.deflect (L := L') F.sliced.berth hu
  have hden : den F.Window = r * den L := F.window_rank.trans hF
  obtain ⟨s,hs,hbl,hsig,hclear⟩ :=
    listen d H _ x l dest h hl r hr hden (hden.symm ▸ pos)
  let e : Pilot D (manifest d A H l) F := {
    pos := hF.symm ▸ pos
    r := s
    audition := {
      left := hd
      right := F.level hY
      beats := hb
      l2 := hc
      reaches := fun f hf =>
        RankLimit.Reaches.deflect_back (L := L')
          (fun w v => (manifest d A H l w f).slice (bot_le : ⊥ ≤ v)) (h := hu)
          (hsig f hf)
      degree := F.relaxes
    }
  }
  refine ⟨u,F,e,tagged,hY,?_, ScorePair.trimmed_blends (hbl _),
    fun f hf => e.saved.mate (hclear f hf)⟩
  rw [Pilot.accord, ScorePair.trimmed_ratio]
  exact hs

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
