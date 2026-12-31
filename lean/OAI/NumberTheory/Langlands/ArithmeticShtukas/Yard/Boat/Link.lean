module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Views

/-!
# Raw links

Passive arrows in the three hull positions coming from a common
spool arrow.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

namespace Boat

variable (q : Boat) {X Y Z V : q.N}

abbrev bare (X : q.N) : q.N₀ := X
abbrev endpt (X : q.N) : q.NE := X
abbrev Cable (X Y : q.N) := ∀ i, Mor (q.each X i) (q.each Y i)

def Link (f : Mor X Y) (g : q.Cable X Y) (h : Mor (q.endpt X) (q.endpt Y)) : Prop :=
  ∃ u : Mor (q.bare X) (q.bare Y),
    f = q.inD.map u ∧ (∀ i, g i = (q.inA i).map u) ∧ h = q.inE.map u

lemma link {X Y : q.N₀} (f : Mor X Y) :
    q.Link (q.inD.map f) (fun i => (q.inA i).map f) (q.inE.map f) :=
  ⟨_,rfl,fun _ => rfl,rfl⟩

lemma link_id (X) :
    q.Link (aid X) (fun _ => aid _) (aid _) :=
  ⟨_,(q.inD.map_aid X).symm, fun i => ((q.inA i).map_aid X).symm,(q.inE.map_aid X).symm⟩

namespace Link
variable {q} {f : Mor X Y} {g : q.Cable X Y} {h : Mor (q.endpt X) (q.endpt Y)}

lemma seesD (w : Height) (l : q.Link f g h) :
    q.SeesD w (q.D.B.F.map f) ((q.E.eye w).eval.map h) := by
  obtain ⟨u,rfl,-,rfl⟩ := l
  exact ⟨q.ok_raw w u,q.sp_raw w u⟩

lemma seesA (w : Height) (l : q.Link f g h) :
    q.SeesA w (fun i => q.A.B.F.map (g i)) ((q.E.eye w).eval.map h) := by
  obtain ⟨u,-,e,rfl⟩ := l
  rw [funext e]
  exact ⟨(q.ferry w).raw _ _ u⟩

lemma seq {f' : Mor Y Z} {g' h'} (l : q.Link f g h) (l' : q.Link f' g' h') :
    q.Link (f ≫ₐ f') (fun i => g i ≫ₐ g' i) (h ≫ₐ h') := by
  obtain ⟨u,rfl,e,rfl⟩ := l
  obtain ⟨v,rfl,e',rfl⟩ := l'
  rw [funext e, funext e']
  exact ⟨_,(q.inD.map_seq u v).symm, fun i => ((q.inA i).map_seq u v).symm,
    (q.inE.map_seq u v).symm⟩

lemma tensor {f' : Mor Z V} {g' h'} (l : q.Link f g h) (l' : q.Link f' g' h') :
    q.Link (f ⊗ₐ f') (fun i => g i ⊗ₐ g' i) (h ⊗ₐ h') := by
  obtain ⟨u,rfl,e,rfl⟩ := l
  obtain ⟨v,rfl,e',rfl⟩ := l'
  rw [funext e, funext e']
  exact ⟨u ⊗ₐ v, q.d.R.stored.arrMul_map u v, fun i =>
    q.a.R.stored.arrMul_map ((q.peek i).map u) ((q.peek i).map v),
    q.e.R.stored.arrMul_map u v⟩

lemma wl (l : q.Link f g h) (Z : q.N) :
    q.Link (Z ◁ₐ f) (fun i => q.each Z i ◁ₐ g i) (q.endpt Z ◁ₐ h) :=
  (q.link_id Z).tensor l

lemma wr (l : q.Link f g h) (Z : q.N) :
    q.Link (f ▷ₐ Z) (fun i => g i ▷ₐ q.each Z i) (h ▷ₐ q.endpt Z) :=
  l.tensor (q.link_id Z)

end Link

structure LinkIso (f : IsoA X Y) (g : ∀ i, IsoA (q.each X i) (q.each Y i))
    (h : IsoA (q.endpt X) (q.endpt Y)) : Prop where
  hom : q.Link f.hom (fun i => (g i).hom) h.hom
  inv : q.Link f.inv (fun i => (g i).inv) h.inv

lemma linkIso {X Y : q.N₀} (f : IsoA X Y) :
    q.LinkIso (q.inD.iso f) (fun i => (q.inA i).iso f) (q.inE.iso f) :=
  ⟨q.link f.hom,q.link f.inv⟩

lemma link_assoc (X Y Z : q.N) :
    q.LinkIso (tAssoc X Y Z)
      (fun i => tAssoc (q.each X i) (q.each Y i) (q.each Z i))
      (tAssoc (q.endpt X) (q.endpt Y) (q.endpt Z)) :=
  q.linkIso (tAssoc (q.bare X) (q.bare Y) (q.bare Z))

lemma link_braid (X Y : q.N) :
    q.LinkIso (tBraid X Y)
      (fun i => tBraid (q.each X i) (q.each Y i))
      (tBraid (q.endpt X) (q.endpt Y)) :=
  q.linkIso (tBraid (q.bare X) (q.bare Y))

lemma link_runit (X : q.N) :
    q.LinkIso (tRUnit X)
      (fun i => tRUnit (q.each X i))
      (tRUnit (q.endpt X)) :=
  q.linkIso (tRUnit (q.bare X))

lemma link_lunit (X : q.N) :
    q.LinkIso (tLUnit X)
      (fun i => tLUnit (q.each X i))
      (tLUnit (q.endpt X)) :=
  q.linkIso (tLUnit (q.bare X))

end Boat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
