module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Press.Bell
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Jaw.JawRule
import OAI.NumberTheory.Langlands.RankBand

/-!
Adapter: guard from washing all the signals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open scoped Ac
open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Cuisine Jewel Filter

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]
  {I : Type} {U : UFrame I} {M : Type}

namespace Press
open Cache

structure Hammer (b : Bell s I) (M : Type) where
  σ : Tide.Strait b.t
  layout : Cache.Config (b.x.years W₁)
  recipe (w : Win) : Recipe b.U ((b.x.years w).lamp b.m) M
  Ω : M
  yy : b.q.Fee

namespace Hammer

variable {b : Bell s I} (h : Hammer b M)

abbrev cfg (w : Win) : Cache.Config (b.x.years w) :=
  ⟨h.layout.A,
    fun i =>
      let x := b.x.years w i
      ⟨x.rolesSeed,x.rolesTest,x.regionSeed,x.regionTest⟩,
    h.layout.gap, h.layout.gapX⟩

abbrev jaw : Jaw K b.town (fun _ => s.D) b.U M where
  x := b.x
  t := b.t
  m := b.m
  cfg := h.cfg W₁
  recipe := h.recipe
  Ω := h.Ω
  σ := h.σ
  center := b.z
  ζ := b.ζ
  yy := h.yy

def Cabinet (b : Bell s I) :=
  ∃ k, ∀ w (u : Pilot (b.q.captain w)), u.v.width = b.ζ →
    (b.q.pier w).price.Ioc (-(1/8)) (1/8) (u.seat (tUnit _)) ∧
    (b.q.pier w).price.mass (u.seat (tUnit _)) ≤ k


lemma cabinet (c : h.jaw.Clearance) : Cabinet b := by
  obtain ⟨k,hk⟩ := c.bounded
  refine ⟨k,?_⟩
  intro w u f
  rw [b.price_sat]
  let a := b.sat w u
  refine ⟨?_,hk w a.1 a.2 f⟩
  have g := c.slim w _ a.2 f
  exact ⟨g.1 (by norm_num), (Cuts.Icc.widen g le_rfl (by norm_num : (1:ℝ)/16 ≤ 1/8)).2⟩

variable [GeneralizedBooleanAlgebra M] (e : h.jaw.Tape)

abbrev signal {w} (p : e.Pull w) : b.q.Signal w e.d.box :=
  ⟨b.pilot ⟨_,e.grownY⟩ w, p.reel.target, p.reel.bolt⟩

lemma polish (P : K)
    (wash : ∀ (e : h.jaw.Tape) (p : ∀ w, e.Pull w),
      Washed (fun w => (h.signal e (p w)).mark h.yy P) ∧
      Washed (fun w => (h.signal e (p w)).mark (-h.yy) P)) :
    h.jaw.Polish (b.q.purse P) where
  pos e p := (wash e p).1
  neg e p := (wash e p).2

end Hammer

end Press
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
