module

public import OAI.NumberTheory.Langlands.AG.Pennon.Stream
public import OAI.NumberTheory.Langlands.AG.Glass.Reflect

/-!
# An equivariant weather space
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

variable {Z W : Space k} (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

open Pennon GD

variable {p} {G : GD X} (M : EQC G)

structure Rig (H : Weather p (Pennon M.val)) (j : Y ⟶ Pennon M.val) where
  glass : Glass H j
  plan : G.Action (j ≫ π M.val)
  equiv : plan.Equivariant (action M) (refl G) j

namespace Rig

variable {M} {H : Weather p (Pennon M.val)} {j : Y ⟶ Pennon M.val}

def of_temper [Zariski X] [PerfectLocal p X] [Zariski G.arr] [PerfectLocal p G.arr]
    [Zariski Y] [PerfectLocal p Y] (h : Glass H j) (ht : Glass.Temper H (action M)) :
    Rig M H j :=
  ⟨h,_,(Glass.hoist _ h ht).choose_spec⟩

variable (r : Rig M H j)

abbrev gd := r.plan.gd
abbrev port := r.plan.map
abbrev map := r.equiv.map
abbrev cloth : ELine r.gd := (eflag M).pull r.map

lemma hoist [Zariski Z] [PerfectLocal p Z] {K : GD Z}
    [Zariski K.arr] [PerfectLocal p K.arr] {v : Z ⟶ Pennon M.val}
    (m : K.Map (action M).gd v) (fair : H.Fair v) :
    ∃ (u : Z ⟶ Y) (n : K.Map r.gd u), u ≫ j = v ∧ n.arr ≫ r.map.arr = m.arr := by
  obtain ⟨u,rfl⟩ := r.glass.lift v fair
  let f := m.trans (action M).map
  let g : K.arr ⟶ r.gd.arr := pb.lift f.arr (K.src ≫ u) (hom_ext fun _ a => f.src a)
  have e (A) (a : K.arr A) : r.map.arr.app (g.app a) = m.arr.app a :=
    Subtype.ext (Prod.ext rfl (m.src a).symm)
  have t : g ≫ r.gd.tgt = K.tgt ≫ u :=
    r.glass.ext (hom_ext fun _ a => (r.map.tgt (g.app a)).symm.trans
      ((congrArg _ (e _ a)).trans (m.tgt a)))
  exact ⟨u,{
    arr := g
    src := fun _ => rfl
    tgt := fun a => congrArg (fun h => h.app a) t
    comp := fun a b h => Subtype.ext (Prod.ext (f.comp a b h) (congrArg u.app (K.src_comp ..)))
  },rfl,hom_ext e⟩

end OAI.NumberTheory.Langlands.AG.Rig
