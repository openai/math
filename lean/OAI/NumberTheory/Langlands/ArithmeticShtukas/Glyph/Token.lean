module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Kiosk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Fiat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Coins

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph

open _root_.CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot LatticeModifications Sweep Replay DG
open Laureate Galley Supply

/-! Stock tokens in the color slot. -/

open scoped Ac

section Raw

variable {A : Ac.{0}} [Tensor A] {R : Store} (V : Stock A R) [V.Sound] [Db.Law]


/-- Comparability by retraction in phase zero. -/
theorem total_token {X Y} (x : (Db.price V.C).Icc 0 0 X) (y : (Db.price V.C).Icc 0 0 Y) :
    Nonempty (Retract X Y) ∨ Nonempty (Retract Y X) := by
  obtain ⟨u,_,i⟩ := wire_hit V x
  obtain ⟨w,_,j⟩ := wire_hit V y
  have key (a b) (h : V.rank a ≤ V.rank b) :
      Nonempty (Retract (V.wearing a) (V.wearing b)) := by
    obtain ⟨c,hc⟩ := Stock.Sound.avail (W := V) _ (sub_nonneg.mpr h)
    have eq : len V.C (bip (V.F a) (V.F c)) = len V.C (V.F b) := by
      rw [Length.bip, V.len_eq, V.len_eq, V.len_eq, hc, add_sub_cancel]
    obtain ⟨e⟩ := Stock.Sound.rich eq
    let s : Retract (V.F a) (bip (V.F a) (V.F c)) := ⟨bip.inl,bip.fst,bip.inl_fst ..⟩
    exact ⟨(s.trans ⟨e.hom,e.inv,e.hom_inv⟩).map (Db.up _)⟩
  rcases le_total (V.rank u) (V.rank w) with h|h
  · exact .inl ((key _ _ h).map fun r =>
      (Retract.ofIso i.iso).trans (r.trans (.ofIso j.iso.symm)))
  · exact .inr ((key _ _ h).map fun r =>
      (Retract.ofIso j.iso).trans (r.trans (.ofIso i.iso.symm)))

end Raw


variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {ι J : Type}
  {U : UFrame ι} {V : UFrame J} [Serre.Available.{0}]
  {x : Brine K S U} {y : Brine K S V}
  {z : Galley.Bow x} {w : Galley.Bow y} {F : Face} {L : Galley.Layout S}
  {r : Derby z w F L}

variable {g : SSP.Gate x.W y.W} {base : J → ι} {core : S.Region} {Λ : Type}
  {p : SSP.Prize Λ g base core}

variable [Db.Law] {Q : Type} [Fintype Q] {d : Unit ⊕ Q → ℕ}
  (c : Crown p r d) (f : Hall.Leg r.pier (turret p d).toPier)

theorem authorized {X} (h : (gold p).Icc 0 0 X) :
    ∃ Z, Nonempty ((Vat.plain p).ob Z ≅ X) := by
  let := p.sound
  obtain ⟨Y,t,f⟩ := wire_hit p.Z h
  exact ⟨_, ⟨(f.iso ≪≫ ((Vat.addMark p).fits Y).iso).symm⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph
