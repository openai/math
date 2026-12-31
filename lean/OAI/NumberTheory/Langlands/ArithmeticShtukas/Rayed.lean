module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Shuttle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Day
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Day through a shuttle -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open Confluence
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

namespace Confluence.Shuttle

open CategoryTheory.Langlands

variable {D : Cloud} {S : D.N} (w : Shuttle D S)

theorem atX_left (Z X : D.N) :
    (w.atX (Z ⊗ₒ X)).hom =
      D.W.wire.map (tAssoc Z X S).hom ≫ₐ D.R.active.wl Z (w.atX X).hom := by
  change D.R.active.wl _ w.u.hom ≫ₐ D.W.wire.map (tRUnit _).hom =
    _ ≫ₐ D.R.active.wl _ (D.R.active.wl _ w.u.hom ≫ₐ D.W.wire.map (tRUnit _).hom)
  rw [← tAssoc_tRUnit, AF.map_seq, Active.wl_seq, Active.wl_passive,
    ← Mor.seq_assoc, Active.wl_assoc, Mor.seq_assoc]

variable {X Y : D.N}

theorem atX_square (g : D.W.Mat (X ⊗ₒ S) (Y ⊗ₒ S)) :
    (w.atX X).hom ≫ₐ w.carry g = g ≫ₐ (w.atX Y).hom := by
  rw [carry, ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq]


theorem carry_left (Z : D.N) (g : D.W.Mat (X ⊗ₒ S) (Y ⊗ₒ S)) :
    w.carry (D.W.wire.map (tAssoc Z X S).hom ≫ₐ D.R.active.wl Z g ≫ₐ
      D.W.wire.map (tAssoc Z Y S).inv) = D.R.active.wl Z (w.carry g) := by
  apply (w.atX (Z ⊗ₒ X)).hom_isIso.cancel_left.mp
  rw [atX_square, atX_left, atX_left]
  simp only [Mor.seq_assoc, ← raₐ% AF.map_seq, IsoA.inv_hom, AF.map_aid,
    Mor.aid_seq, ← Active.wl_seq, atX_square]

theorem carry_right (f : D.W.Mat X Y) (h : D.R.active.Commute f w.u.hom) :
    w.carry (D.R.active.wr f S) = f := by
  apply (w.atX X).hom_isIso.cancel_left.mp
  rw [atX_square]
  change _ ≫ₐ D.R.active.wl Y w.u.hom ≫ₐ D.W.wire.map (tRUnit _).hom =
    (D.R.active.wl X w.u.hom ≫ₐ _) ≫ₐ f
  rw [← Mor.seq_assoc, h, Mor.seq_assoc, Active.wr_unit, Mor.seq_assoc]
  rfl

end Confluence.Shuttle

namespace Diagonal.Stage.Day

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
    {s : Stage σ S} {t d : ℝ} (j : s.Day t)
    (w : Shuttle s.D j.big)
    {X Y Z : K}

def Rayed (f g : s.Ray X Y) : Prop :=
  ∃ a b, j.Sun X Y f a b ∧ w.carry a = g


variable {j w} {f g : s.Ray X Y}

theorem Rayed.seq (h : j.Laws d) (hf : j.Rayed w f g)
    {f' g' : s.Ray Y Z} (hf' : j.Rayed w f' g') :
    j.Rayed w (f ≫ₐ f') (g ≫ₐ g') := by
  obtain ⟨a,b,ha,rfl⟩ := hf
  obtain ⟨a',b',ha',rfl⟩ := hf'
  exact ⟨_,_,h.seq ha ha',w.carry_seq ..⟩

theorem Rayed.add (h : j.Laws d) (hf : j.Rayed w f g)
    {f' g' : s.Ray X Y} (hf' : j.Rayed w f' g') :
    j.Rayed w (f+f') (g+g') := by
  obtain ⟨a,b,ha,rfl⟩ := hf
  obtain ⟨a',b',ha',rfl⟩ := hf'
  refine ⟨_,_,h.add ha ha',?_⟩
  simp only [Shuttle.carry, Mor.add_seq, Mor.seq_add]

theorem Rayed.left (h : j.Laws d) (hf : j.Rayed w f g) (Z) :
    j.Rayed (X := Z ⊗ₒ X) (Y := Z ⊗ₒ Y) w
      (s.D.R.active.wl (s.root Z) f) (s.D.R.active.wl (s.root Z) g) := by
  obtain ⟨a,b,ha,rfl⟩ := hf
  exact ⟨_,_,h.left Z ha,w.carry_left (s.root Z) a⟩

theorem Horizontal.rayed {C : Ac.{0}} {H : AF K C} {b : s.Floor H}
    (h : j.Horizontal b)
    (f : Mor (H X) (H Y))
    (hf : s.D.R.active.Commute (b.fixed f) w.u.hom) :
    j.Rayed w (b.fixed f) (b.fixed f) :=
  ⟨_,_,h.fixed f,w.carry_right _ hf⟩

theorem Rayed.rank (h : j.Laws d) (hf : j.Rayed w f g) :
    (len s.D.C).rk (s.D.W.coeff f t) = (len s.D.C).rk (s.D.W.coeff g t) := by
  obtain ⟨a,b,ha,rfl⟩ := hf
  have u := h.tied_len (h.tied_push ha (h.tied_top X))
  rw [Mor.push_top,Mor.push_top] at u
  change _ = (len s.D.C).rk ((s.D.W.win t).map (w.carry a))
  rw [Shuttle.carry, AF.map_seq, AF.map_seq, Length.rk_epic_seq, Length.rk_seq_monic]
  · exact u
  · exact ((s.D.W.win t).iso (w.atX (s.root Y))).hom_monic
  · exact ((s.D.W.win t).iso (w.atX (s.root X))).inv_epic

end Diagonal.Stage.Day
end OAI.NumberTheory.Langlands.ArithmeticShtukas
