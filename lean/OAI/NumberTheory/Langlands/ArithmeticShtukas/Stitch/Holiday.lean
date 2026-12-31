module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Trial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Crowd
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Dash
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Vacation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Office
import OAI.NumberTheory.Langlands.Mask.Basic
import OAI.NumberTheory.Langlands.Cuts.SplitCutsIdem

/-!
# Pay for the cabin, take a holiday

Using `NoEncore`, rule out near-weight cube ubiquity;
via permutation crowd laws deduce vote blurring.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open _root_.CategoryTheory Limits
open LatticeModifications Replay Bill

private lemma cells {M : Type} [GeneralizedBooleanAlgebra M]
    {C : TriCat.{0}} {v : C} (P : Cuts C)
    {Ω : M} {f : M → (v ⟶ v)} (s : Switch Ω f) (p : Finpartition Ω) :
    ∃ a : Replay.Pack v p.parts, ∀ j, a.proj j ≫ a.incl j = f j.val := by
  have add : Mask.Add (fun x => f (Ω ⊓ x)) := by
    refine ⟨by rw [inf_bot_eq, s.bot], fun x y h => ?_⟩
    rw [inf_sup_left]
    exact s.sum inf_le_left inf_le_left (h.mono inf_le_right inf_le_right)
  have sq (j : p.parts) : f j.val ≫ f j.val = f j.val := by
    have g := p.le j.property
    rw [s.mult g g, inf_idem]
  choose y i b fg gf using fun j => P.idempotent (sq j)
  refine ⟨⟨y, i, b, gf, ?_, ?_⟩, fg⟩
  · intro j k ne
    have orth : f j.val ≫ f k.val = 0 := by
      have h : Disjoint j.val k.val := p.disjoint j.property k.property (fun e => ne (Subtype.ext e))
      rw [s.mult (p.le j.property) (p.le k.property), h.eq_bot, s.bot]
    calc
      _ = i j ≫ (f j.val ≫ f k.val) ≫ b k := by
        rw [← fg, ← fg]
        simp only [Category.assoc, gf, Category.comp_id]
        rw [← Category.assoc, gf, Category.id_comp]
      _ = 0 := by rw [orth, zero_comp, comp_zero]
  · rw [← s.whole, ← congrArg f (inf_idem Ω), ← add.sum_parts p,
      ← Finset.sum_attach _ (fun x => f (Ω ⊓ x))]
    refine Finset.sum_congr (by simp) fun j _ => ?_
    rw [fg, inf_of_le_right (p.le j.property)]

lemma compartment [Probe.PricingAPI] : Compartment := by
  intro W _ _ G _ _ _ μ X Y L i j K b p n U V l t d
  choose pack lab using fun a m v =>
    cells (Y.H.P UpperHalfPlane.I).toCuts ((d.pilot a).matched.switch v) (d.chapters m)
  exact ⟨⟨pack, lab⟩⟩

open Sweep Detect Filter UpperHalfPlane

public theorem holiday [Probe.PricingAPI] [Probe.FundingAPI] [DashAPI]
    (crowdLaw : Orbit.CrowdLaw) (get : Orbit.CrowdCube) (ob : NoEncore) :
    Trial := by
  intro G W _ _ _ _ _ _ _ _ _ _ L t μ _ l K X Y i j op g tex x y last finale a b w book
  let s : Plays W L := {
    x := Bool.rec X Y
    poster := Bool.rec i j
    good := Bool.rec x y
    last := Bool.rec none (some last)
    final := by rintro _ rfl; exact ⟨last, rfl, finale⟩ }
  have bar : ¬ CubesNear s.screen w := by
    refine s.barred office compartment ?_ t l K op g tex (Bool.rec a b) w book
    exact fun _ _ _ _ _ _ p h r e => ob h r e p.1 p.2
  have blur : Orbit.Blurs s.screen.m (fun σ => s.screen.pin σ w) := by
    by_contra h
    obtain ⟨U, hu, wide⟩ := crowdLaw _ _ h
    exact bar ⟨U, hu, fun V h _ _ _ iso r => get _ iso (wide V h) r 1⟩
  have side (a : Bool) :
      Orbit.Blurs ((s.C a).P I).mass (fun σ => (s.poster a).chalk σ w) := by
    intro ε hp
    filter_upwards [blur ε hp] with n hn
    intro i j v
    simpa only [s.pin, s.economy.mass] using hn i j ⟨a, v⟩
  exact ⟨side false, side true⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
