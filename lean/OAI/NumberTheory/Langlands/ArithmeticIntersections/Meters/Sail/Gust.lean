module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Sail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.HasTag.RecordJoin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Connection

/-!
# Postcomposition charged in the top plane
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Directed
open scoped Ac

namespace Sail

open Analysis.Langlands

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {N : Type}
variable (p : Scene C (RayStar N) good)
variable {U V W : C} {X Y Z : Type} [Finite X] [Finite Y] [Finite Z]

def top (X : Type) [Finite X] : Probe p.data X := (p.record (0,0) id).val

lemma instant (u : good U) (v : good V) (m : X → Y → Mor U V)
    (c : ℝ) (hc : ∀ x y, p.size 0 0 (m x y) ≤ ↑c) :
    (wave p 0 m (top p _) (top p _)).price ≤ ↑c := by
  have e : (top p X).pull Prod.fst * (top p Y).pull Prod.snd = (p.record (0,0) id).val := by
    rw [top, top, ← State.val_pull, ← State.val_pull, Scene.pull_record, Scene.pull_record,
      ← State.val_sup, ← Scene.record_prod]
    rfl
  rw [wave, neg_zero, mul_assoc, e, Scene.val_record, Scene.score,
    p.price_arrow_tag_id (Scene.runs_leaf u v le_rfl _) (.single ..),
    p.law.instant _ _ (.leaf u) (.leaf v) .leaf .leaf, ← wExtend_coe]
  exact wExtend_mono (ciSup_le' fun xy => by simpa using hc xy.1 xy.2)

variable {H : ℝ}

private lemma gather_fst {A : Type} [AddCommMonoid A] (f : X × Y → A) (x : X) :
    gather Prod.fst f x = ∑ᶠ y, f (x,y) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [gather_finsum]
  simp [finsum_eq_sum_of_fintype, Fintype.sum_prod_type_right]

lemma gust (u : good U) (v : good V) (w : good W) (h : 0 ≤ H)
    (m : X → Y → Mor U V) (n : Y → Z → Mor V W)
    (k : X → Z → Mor U W) (hk : ∀ x z, k x z = ∑ᶠ y, m x y ≫ₐ n y z)
    (c : ℝ) (hc : ∀ y z, p.size 0 0 (n y z) ≤ ↑c)
    (b : Probe p.data X) :
    (wave p H k b (top p Z)).price ≤ (wave p H m b (top p Y)).price + ↑c := by
  let l (a : (X × Z) × Y) := (a.1.1,a.2)
  let r (a : (X × Z) × Y) := (a.2,a.1.2)
  have cart : Cartesian l r Prod.snd Prod.fst := by
    refine ⟨fun _ => rfl, ?_⟩
    rintro ⟨x,y⟩ ⟨y',z⟩ (rfl : y = y')
    exact ⟨((x,z),y), ⟨rfl,rfl⟩, by rintro ⟨⟨_,_⟩,_⟩ ⟨h₁,h₂⟩; cases h₁; cases h₂; rfl⟩
  have tg : p.HasTag (0,0) (top p Y) id := .of_state le_rfl
  have gl : p.HasTag (0,0) (wave p H m b (top p Y)) Prod.snd :=
    (tg.pull Prod.snd).mul_left _
  have gr : p.HasTag (0,0) (wave p 0 n (top p Y) (top p Z)) Prod.fst :=
    ((tg.pull Prod.fst).mul_left _).mul_right _
  refine le_trans ?_ ((gl.price_join_le gr cart).trans (by gcongr; exact instant _ v w n _ hc))

  let d (a : (X × Z) × Y) := m a.1.1 a.2 ≫ₐ n a.2 a.1.2
  have e : (fun xz : X × Z => k xz.1 xz.2) = gather Prod.fst d := by
    funext ⟨x,z⟩
    exact (hk x z).trans (gather_fst d (x,z)).symm
  have h0 : -H ≤ 0 := by linarith
  rw [wave, e, ← p.push_arrow (Scene.runs_leaf u w h0 d), ← Probe.projection, ← Probe.projection, Probe.price_push]
  apply Probe.price_mono
  rw [wave, wave, neg_zero]
  simp only [Probe.pull_mul, ← Probe.pull_comp,
    p.pull_arrow (Scene.runs_leaf u v h0 _), p.pull_arrow (Scene.runs_leaf v w le_rfl _)]
  have et : 1 ≤ (top p Y).pull (fun a : (X × Z) × Y => a.2) := by
    rw [top, ← State.val_pull]
    exact State.one_le _
  have ea := p.arrow_seq (Scene.runs_leaf u v h0 (fun a : (X × Z) × Y => m a.1.1 a.2))
    (Scene.runs_leaf v w le_rfl (fun a => n a.2 a.1.2))
  refine (mul_le_mul_left (mul_le_mul_left ea _) _).trans ?_
  refine (le_mul_of_one_le_right' et).trans ((le_mul_of_one_le_right' et).trans ?_)
  apply le_of_eq
  simp only [Function.comp_def,l,r]
  ac_rfl

end Sail
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
