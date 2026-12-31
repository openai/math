module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Link
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet

/-!
# Links along the stationary spine
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

namespace Boat

variable {q : Boat} {X Y Z : q.N}

lemma LinkIso.trans {f : IsoA X Y} {f' : IsoA Y Z} {g g' h h'}
    (l : q.LinkIso f g h) (l' : q.LinkIso f' g' h') :
    q.LinkIso (f.trans f') (fun i => (g i).trans (g' i)) (h.trans h') :=
  ⟨l.hom.seq l'.hom, l'.inv.seq l.inv⟩

end Boat

namespace Uniform

variable (q : Uniform)

lemma link_map {X Y : q.K.op} (f : Mor X Y) :
    q.Link (q.spineD.map f) (fun _ => q.spineA.map f) (q.spine.map f) :=
  q.link (q.reed.map f)

lemma link_iso {X Y : q.K.op} (f : IsoA X Y) :
    q.LinkIso (q.spineD.iso f) (fun _ => q.spineA.iso f) (q.spine.iso f) :=
  q.linkIso (q.reed.iso f)

set_option backward.isDefEq.respectTransparency.types false in
private lemma strand {X Y : q.N₀} (f : IsoA X Y)
    (g : ∀ i, IsoA (q.peek i X) (q.peek i Y))
    (h : (fun i => (q.peek i).iso f) = g) :
    q.LinkIso ((IsoA.refl _).trans (q.inD.iso f))
      (fun i => (IsoA.refl _).trans (q.a.armorInner.incl.iso (g i)))
      ((IsoA.refl _).trans (q.inE.iso f)) := by
  subst g
  simp only [IsoA.refl_trans]
  exact q.linkIso f

lemma link_spine_unit :
    q.LinkIso q.spineD.unit (fun _ => q.spineA.unit) q.spine.unit :=
  q.strand q.reed.unit (fun _ => q.home.op.unit)
    (funext fun _ => IsoA.refl_trans q.home.op.unit)

lemma link_spine_mul (X Y : q.K.op) :
    q.LinkIso (q.spineD.mul X Y) (fun _ => q.spineA.mul X Y) (q.spine.mul X Y) :=
  q.strand (q.reed.mul X Y) (fun _ => q.home.op.mul X Y)
    (funext fun _ => IsoA.refl_trans (q.home.op.mul X Y))

lemma link_unit :
    q.LinkIso q.baseD.unit (fun _ => q.baseA.unit) q.R.unit :=
  q.link_spine_unit.trans (q.link_iso q.ambient.unit)

lemma link_mul {g h k} (e : g + h = k) :
    q.Link (q.baseD.mul e) (fun _ => q.baseA.mul e) (q.R.mul e) :=
  (q.link_spine_mul _ _).hom.seq (q.link_map (q.ambient.mul e))

lemma link_eta (X : q.N) :
    q.LinkIso (q.baseD.eta X) (fun i => q.baseA.eta (q.each X i)) (q.R.eta X) where
  hom := (q.link_runit X).inv.seq (q.link_unit.hom.wl X)
  inv := (q.link_unit.inv.wl X).seq (q.link_runit X).hom

lemma link_join (X : q.N) {g h k} (e : g + h = k) :
    q.Link (q.baseD.join X e) (fun i => q.baseA.join (q.each X i) e) (q.R.join X e) :=
  (q.link_assoc X _ _).hom.seq ((q.link_mul ((add_comm _ _).trans e)).wl X)

end Uniform

namespace Fleet

variable (q : Fleet) (w : Height)

@[instance_reducible]
def ink : q.CD.Ink q.D.B.A where
  toMedium := q.medium w
  unit := (q.link_unit.hom.seesD w).ok
  unit_inv := (q.link_unit.inv.seesD w).ok
  mul e := ((q.link_mul e).seesD w).ok

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
