module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.VoyagePlan
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Fuel
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Choosing fuel at a ready daylit harbor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Filter LatticeModifications
open scoped Ac

private theorem splits {K : Ac.{0}} [Tensor K] {S : Store.{0}}
    (w : Stock K S) [w.Sound] : Confluence.Splits w.C := by
  intro V W h
  obtain ⟨X,hX⟩ := Stock.Sound.avail (W := w) _ (sub_nonneg.mpr h)
  have he : len _ (bip V (w.F X)) = len _ W := by
    rw [Length.bip,w.len_eq,hX,add_sub_cancel]
  obtain ⟨e⟩ := Stock.Sound.rich he
  exact ⟨bip.inl ≫ₐ e.hom, e.inv ≫ₐ bip.fst, by simp⟩

namespace Harbor

variable {B : Backdrop} {P Q : WireSys B.N}
    {Ω : Store.{0}} {D : ChartBook Ω} {M : PackOn D B.N.op}
    {σ : SpoolData B.N.op}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {g : Foundry B S}
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
    [Reamp.{0}] [QLinear B.N.op]
    (d : Harbor M P.op Q.op σ) (z : g.Shop) (r : Regatta)

open Caravel

theorem fuel (hr : d.Register z) (hd : d.sky.Daylight)
    {q : Budget} (hq : q.Valid) (hn : Quorum d.s.D.S r.n) :
    ∃ j : (d.plan z r).Battery, Fuel q j d.sky.exp d.H.stored d.sky.floor := by
  have hm (x : r.M) :=
    hd (q.depth (r.width x)) _
      (mul_pos hq.res.1 (r.width x).property)
      (mul_lt_of_lt_one_left (r.width x).property hq.res.2.1)
  choose j h using hm
  have := d.north_sound
  exact ⟨j, hr.lots.here, hn, hr.ready.sky.floor, splits d.H, fun m => (h m).1,
    fun m => (h m).2.1, fun m => (h m).2.2⟩

end Harbor
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
