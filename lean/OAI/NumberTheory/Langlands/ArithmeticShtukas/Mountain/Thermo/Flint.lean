module

public import OAI.NumberTheory.Langlands.LatticeModifications.LineWalletHarp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Burn
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Drum

/-!
# Powering from positive Y wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
namespace Thermo

open LatticeModifications Supply PIT Emission Stereo Cache Sweep Probe
open Fanfare DG Filter Topology _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {U : UFrame I}
    [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
    {t : Twin} {o : Thermo t} {x : Years K S} {m : S.Records}
    {h : Perch x U t.fx t.fy m} {g : Grant Z x U m} {τ : Task Z}
    {p : x.Buttons} {s : ℕ → ℕ} [MintLaw]

def Incandescent (o : Thermo t) (h : Perch x U t.fx t.fy m)
    (g : Grant Z x U m) (τ : Task Z) : Prop :=
  ∀ l, o.Satellite h τ l → ∀ y, o.High τ y →
    ∀ q, (o.kite h g τ l).y.Tuned q y →
      ∃ r, 0 < r ∧ Tendsto (annualSize (o.trolley h g τ l) q) U.f (𝓝 r)

variable [DrumLaw] [Years.SummerLaw]

lemma pocket (v : o.Permit p s h g τ) (inc : o.Incandescent h g τ)
    (b : o.Swinging h g τ) {y op} (e : op ∈ (o.gift h g τ).T y) :
    ∃ r, Pocket (heights (o.dialX h)) (cashBow τ.mask op) r := by
  obtain ⟨hy,l,L,q,Q,rfl⟩ := (o.mem_T_iff h g τ).mp e
  obtain ⟨r,rp,rt⟩ := inc l L y hy q Q
  obtain ⟨⟨vou⟩,real⟩ := b l L
  obtain ⟨tight,beats⟩ := DrumLaw.beats v.validAt vou real (v.ready.hot v.pos L hy Q)
  have sun : h.ex.Sweet U t.fx m := v.validAt.gx.choose_spec.sweet
  let a := (sun.prompt .direct).c.via (Fanfare.drum _ tight)
  obtain ⟨lim,⟨i⟩⟩ := beats _ _ (sun.lights .direct)
  have wt : 0 < Bench.Thread.wt a := lt_of_lt_of_eq rp (tendsto_nhds_unique rt lim)
  refine ⟨_, (sun.revel .direct).pocket a wt ?_ _⟩
  exact fun X => ⟨(underlyingIso i).app X⟩

theorem blaze_of_incandescent
    [RoofLaw] [PricingAPI] [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw] [KiteAPI]
    (spin : ∀ {X : Dial} {d} {z : Sonar d X}, z.TruePrice → X.Spins d)
    (v : o.Permit p s h g τ) (inc : o.Incandescent h g τ)
    {r} (ok : Meter.OK r) (rel : o.Released h g τ r) (b : o.Swinging h g τ)
    (sh : o.Showing h g τ) :
    o.Blazing h g τ r where
  x := spin ((v.kite 0).x.truePrice _ (v.kite 0).x.rod.some)
  y := spin ((v.kite 0).y.truePrice _ (v.kite 0).y.rod.some)
  rate := v.rate
  pos := v.pos
  motor e := by
    obtain ⟨_,w⟩ := pocket v inc b e
    exact ⟨_, ok, by exact_mod_cast v.pos.le, v.rate, w, sh.steady v rel e⟩
  nonempty_T := v.nonempty_T
  nonempty_S := v.nonempty_S
  motion := rel.motion

end Thermo
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
