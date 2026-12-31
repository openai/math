module

import OAI.NumberTheory.Langlands.AG.SheafBasic
public import OAI.NumberTheory.Langlands.AG.Glass
public import OAI.NumberTheory.Langlands.AG.GD.Action

/-!
# Lifting actions via image preservation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

variable {Z W : Space k} (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

namespace Glass
open GD
variable {p} {G : GD X} {f : Y ⟶ X} {j : Z ⟶ Y} {H : Weather p Y}

def Temper (H : Weather p Y) (P : G.Action f) : Prop :=
  ∀ {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
    (a : G.arr (CommAlgCat.of k K)) (y : Y (CommAlgCat.of k K)) e,
      H.fine y → H.fine (P.act a y e)

variable (P : G.Action f) (h : Glass H j) (ht : Temper H P)
  [Zariski X] [PerfectLocal p X] [Zariski G.arr] [PerfectLocal p G.arr]
  [Zariski Z] [PerfectLocal p Z]
include h ht

lemma hoist : ∃ Q : G.Action (j ≫ f), Q.Equivariant P (refl G) j := by
  let D := pb G.src (j ≫ f)
  let fst := pb.fst G.src (j ≫ f)
  let snd := pb.snd G.src (j ≫ f)
  let up : D ⟶ Y := pb.lift fst (snd ≫ j) (by
    rw [Category.assoc]; exact pb.condition ..) ≫ P.action
  obtain ⟨t,e⟩ := h.lift up (fun x => ht _ _ _ (h.fair _))
  have te {C} (a : G.arr C) (z : Z C) e₀ :
      j.app (t.app ⟨(a,z),e₀⟩) = P.act a (j.app z) e₀ :=
    congrArg (fun s => s.app ⟨(a,z),e₀⟩) e
  have tgt : t ≫ j ≫ f = fst ≫ G.tgt := by
    rw [← Category.assoc,e]
    exact hom_ext fun _ _ => P.app_act ..
  have tgt' {C} (a : G.arr C) (z : Z C) e₀ :
      (j ≫ f).app (t.app ⟨(a,z),e₀⟩) = G.tgt.app a :=
    congrArg (fun s => s.app ⟨(a,z),e₀⟩) tgt
  refine ⟨{
    act := fun a z e₀ => t.app ⟨(a,z),e₀⟩
    app_act := tgt'
    act_map := fun φ a z e₀ => t.naturality φ ⟨(a,z),e₀⟩
    act_id := ?_
    act_comp := ?_ },fun _ => rfl,te⟩
  · let i : Z ⟶ D := pb.lift ((j ≫ f) ≫ G.id) (𝟙 _) (by ext; simp)
    have l : i ≫ t = 𝟙 Z := h.ext (by
      rw [Category.assoc,e]
      exact hom_ext fun _ _ => P.act_id ..)
    intro C x z g
    obtain rfl : x = (j ≫ f).app z := (G.src_id x).symm.trans g
    exact congrArg (fun s => s.app z) l
  · let DD := pb (fst ≫ G.tgt) G.src
    let a := pb.fst (fst ≫ G.tgt) G.src
    let b := pb.snd (fst ≫ G.tgt) G.src
    let fire : DD ⟶ D := pb.lift b (a ≫ t) (by
      rw [Category.assoc,tgt]; exact (pb.condition ..).symm)
    let c : DD ⟶ G.arr := ⟨fun x => G.comp _ _ x.2,fun _ _ => (G.map_comp ..).symm⟩
    let shot : DD ⟶ D := pb.lift c (a ≫ snd) (hom_ext fun _ x =>
      (G.src_comp ..).trans (a.app x).2)
    have l : shot ≫ t = fire ≫ t := by
      apply h.ext
      rw [Category.assoc,Category.assoc,e]
      exact hom_ext fun _ x => (P.act_comp _ _ _ x.2 (a.app x).2).trans
        (P.act_congr rfl (te _ _ _).symm)
    intro C a' b' z g r
    exact congrArg (fun s => s.app ⟨(⟨(a',z),r⟩,b'),g⟩) l

end OAI.NumberTheory.Langlands.AG.Glass
