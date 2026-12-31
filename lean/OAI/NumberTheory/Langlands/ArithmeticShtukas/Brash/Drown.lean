module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Summer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash.Gap
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-! Seed detection by annual eye readings after packet attachment. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash

open scoped Ac
open LatticeModifications PIT Bench Filter
open _root_.CategoryTheory Emission Years Supply

attribute [local instance] SummerLaw.db SummerLaw.bup SummerLaw.canvas SummerLaw.cast

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I}
  {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}
  [SummerLaw] [Serre.Available.{0}]
  (w : x.Sweet U F m)
  (c : Seal.Mode)

local notation "B" => x.tome U F m
local notation "ρ" => Folio.gen B F.cone c

variable {a b : (x.tome U F m).seeds.Obj} (f : (x.tome U F m).seeds.edge a b) (p : (x.tome U F m).Token)

abbrev hue (i : I) :=
  (x i).lamp.eye.map (((B).stroke f p).fire i ())

lemma tint (ha hb) :
    Mor.ofCat ((B).roll.stroke f p) ≫ₐ (w.total w.bound b p hb).hom =
      (w.total w.bound a p ha).hom ≫ₐ
        w.liner.read ha hb ((B).stroke f p) :=
  w.turn w.bound ha hb ((B).stroke f p)

include w

private lemma scan : ∃ s : Scan ρ (B).roll, s.Detects (B).studio.test.high := by
  obtain ⟨_, r⟩ := w.production
  exact r.valid.scan c

lemma same (g : (B).seeds.edge a b)
    (h : ∀ p, ∀ᶠ i in U.f, hue f p i = hue g p i) :
    (ρ).map f = (ρ).map g := by
  obtain ⟨_, s⟩ := scan w c
  apply s.eq
  filter_upwards [s.live a, s.live b] with p ha hb
  refine ⟨_, s.stroke f ha hb, ?_⟩
  have eq : (B).roll.stroke f p = (B).roll.stroke g p := by
    apply (w.total w.bound b p hb).hom_isIso.cancel_right.mp
    rw [tint w f p ha hb, tint w g p ha hb]
    exact congrArg (_ ≫ₐ ·) (w.setting.plan.map_congr_ae _ _ (h p))
  rw [eq]
  exact s.stroke g ha hb

open scoped Topology

lemma fade (ha : (B).roll.live a p) (hb : (B).roll.live b p) :
    Tendsto (fun i => gap (hue f p i)) U.f
      (𝓝 (gap (Mor.ofCat ((B).roll.stroke f p)))) := by
  rw [gap_eq _ _ (tint w f p ha hb)]
  exact gap_arr w.setting (x := w.liner.wire a p ha) (y := w.liner.wire b p hb)
    (fun i => ((B).stroke f p).fire i ())

lemma faded (ha : (B).roll.live a p) (hb : (B).roll.live b p)
    (h : IsIso ((ρ).map f)) :
    gap (Mor.ofCat ((B).roll.stroke f p)) = 0 := by
  refine (gap_eq _ _ ((w.ready c).edge f p ha hb)).symm.trans (gap_iso ?_)
  refine AF.map_isIso _ ?_
  exact ⟨inv ((ρ).map f),IsIso.hom_inv_id _,IsIso.inv_hom_id _⟩

lemma fleck {z : (B).seeds.Obj} (g : (B).seeds.edge z z)
    (h : ∀ p, ∀ᶠ i in U.f, gap (hue g p i) ≤ gap (hue f p i))
    (k : IsIso ((ρ).map f)) :
    IsIso ((ρ).map g) := by
  obtain ⟨_, s⟩ := scan w c
  apply s.iso
  filter_upwards [s.live a, s.live b, s.live z] with p ha hb hz
  have u := le_of_tendsto_of_tendsto (fade w g p hz hz) (fade w f p ha hb) (h p)
  rw [faded w c f p ha hb k] at u
  exact ⟨_, s.stroke g hz hz, ⟨iso u⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash
