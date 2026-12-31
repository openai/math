module

import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.Actor.SlicePlays
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridMapActor
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Mapping slices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

variable {C D : Ac.{0}} [Abel C] [Abel D] {P : Type} [SemilatticeSup P] [Nonempty P]
  (g : Grid C P) (F : AF C D) (h : F.Exact)

def mapSlice (S : g.Slice) : (g.map F h).Slice :=
  let p := S.exists_piece.choose
  (g.map F h).send (p := p) (F.sub (S.atWire p))

lemma mapSlice_send {p} (s : Sb (g.obj p)) :
    g.mapSlice F h (g.send s) = (g.map F h).send (p := p) (F.sub s) := by
  let M := fun r t => (g.map F h).send (p := r) (F.sub t)
  have step {r r'} (e : r ≤ r') (t) : M r t = M r' ((g.inc e).push t) := by
    dsimp only [M]; rw [h.sub_push]; exact ((g.map F h).send_push_inc e _).symm
  suffices ∀ q, g.send s ≤ g.piece q → M q ((g.send s).atWire q) = M p s from
    this _ (g.send s).exists_piece.choose_spec
  intro q k
  rw [step (show q ≤ p ⊔ q from le_sup_right), step (show p ≤ p ⊔ q from le_sup_left)]
  apply congrArg (M _)
  apply g.send_injective
  rw [send_push_inc, send_push_inc, Slice.send_atWire_of k]

lemma mapSlice_piece (p) :
    g.mapSlice F h (g.piece p) = (g.map F h).piece p := by
  rw [← send_top, mapSlice_send, F.sub_top]
  exact send_top ..

lemma mapSlice_bot : g.mapSlice F h ⊥ = ⊥ := by
  obtain ⟨p⟩ := ‹Nonempty P›
  rw [← g.send_bot p, mapSlice_send, F.sub_bot]
  exact send_bot ..

lemma mapSlice_inf (S T) :
    g.mapSlice F h (S ⊓ T) = g.mapSlice F h S ⊓ g.mapSlice F h T := by
  obtain ⟨p, s, t, rfl, rfl⟩ := S.exists_send_pair T
  rw [← send_inf, mapSlice_send, mapSlice_send, mapSlice_send, h.sub_inf]
  exact send_inf ..

lemma mapSlice_sup (S T) :
    g.mapSlice F h (S ⊔ T) = g.mapSlice F h S ⊔ g.mapSlice F h T := by
  obtain ⟨p, s, t, rfl, rfl⟩ := S.exists_send_pair T
  rw [← send_sup, mapSlice_send, mapSlice_send, mapSlice_send, h.sub_sup]
  exact send_sup ..

lemma mapSlice_mono : Monotone (g.mapSlice F h) := by
  intro S T k
  rw [← inf_eq_left, ← mapSlice_inf, inf_eq_left.mpr k]

lemma mapSlice_fin (J : Finset ℕ) (f : ℕ → g.Slice) :
    g.mapSlice F h (J.sup f) = J.sup (fun i => g.mapSlice F h (f i)) := by
  induction J using Finset.induction_on with
  | empty => simp [mapSlice_bot]
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, mapSlice_sup, ih]

lemma mapSlice_image (x S) :
    g.mapSlice F h (Actor.image x S) = (g.mapActor F h x).image (g.mapSlice F h S) := by
  obtain ⟨p, s, rfl⟩ := S.exists_send
  obtain ⟨q, k⟩ := x.exists_sends p
  rw [k.image_send, mapSlice_send, mapSlice_send, h.sub_push]
  exact ((k.plays.mapActor F h).image _).symm

lemma mapSlice_rank [Measured C] [Measured D]
    (r : ℝ) (hr : ∀ X, len D (F X) = r * len C X) (S) :
    (g.mapSlice F h S).rank = r * S.rank := by
  obtain ⟨p, s, rfl⟩ := S.exists_send
  erw [mapSlice_send, rank_send, rank_send]
  exact ((len D).rk_monic (h.map_monic s.incl_monic)).trans (hr _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
