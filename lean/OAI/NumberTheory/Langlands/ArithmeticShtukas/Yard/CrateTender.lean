module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Glaze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Pearl

/-!
# Posting a mover from an ambient spark
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

open Supply Cart.Enamel
variable {A : Tokens}

section

variable {B : Bench} {R : Graded B.N PIT.Grade} (j : Coat R)
variable {U : B.N} (v : Spigot U)
variable (b : Mor U (R.v (deg A))) (c : Mor U (j.B.v (deg A)))

omit [Wires.ExtensionKit]

abbrev remittance : Car j.B B.A (deg A) v.carrier v.carrier :=
  Car.mk (B.F.map v.val ≫ₐ B.F.map ((tBraid ..).hom ≫ₐ v.carrier ◁ₐ c))

lemma post_rep (e : c ≫ₐ j.π.app _ = b ≫ₐ j.i.app _) :
    j.Rep (moverCar (v.post b)) (remittance j v c) := by
  apply Car.ext
  rw [Car.arr_push, Car.arr_push]
  change B.F.map ((v.val ≫ₐ b ▷ₐ v.carrier) ≫ₐ (tBraid ..).hom) ≫ₐ
      B.F.map (v.carrier ◁ₐ _) =
    (B.F.map v.val ≫ₐ B.F.map _) ≫ₐ B.F.map (v.carrier ◁ₐ _)
  rw [Mor.seq_assoc v.val, tBraid_nat]
  simp only [← B.F.map_seq, Mor.seq_assoc, ← wl_seq, e]

lemma post_legal (I : j.Ink B.A) (e : c ≫ₐ j.π.app _ = b ≫ₐ j.i.app _)
    (p : I.ok (B.F.map v.val)) (o : I.ok (B.F.map c)) :
    I.Legal (moverCar (v.post b)) := by
  refine ⟨_,post_rep j v b c e, I.seq p ?_⟩
  rw [AF.map_seq, ← B.A.wl_passive]
  exact I.seq (I.braid ..) (I.wl o _)

end

namespace Fleet

variable (q : Fleet) (w : Height)

/-- Matched ambient sparks: after identifying their carrier wires, there's a
common specialization of the spark arrow at width w. Includes legality. -/
def Sparks (U : q.N) (v : Spigot U) (i : ∀ j, Spigot (q.each U j)) : Prop :=
  ∃ f : ∀ j, Mor (q.each v.carrier j) (q.each U j ⊗ₒ q.each v.carrier j),
    i = (fun j => ⟨_, f j⟩) ∧
    ∃ u, q.SeesD w (q.D.B.F.map v.val) u ∧
      q.SeesA w (fun j => q.A.B.F.map (f j)) u

variable {X : q.K.op} (coin : Mor X (q.ambient.v (deg A)))
variable (b : Mor (q.spineD X) (q.gearD.v (deg A)))
variable (r : ∀ j, Mor (q.spineA X) ((q.gearA j).v (deg A)))

lemma sparks_map (v : Spigot X) :
    q.Sparks w (q.spineD X) (v.map q.spineD.toSTFun) (fun _ => v.map q.spineA.toSTFun) :=
  let l := (q.link_map v.val).seq (q.link_spine_mul _ _).inv
  ⟨_,rfl,_,l.seesD w,l.seesA w⟩

lemma post_mate
    (eD : q.spineD.map coin ≫ₐ q.CD.π.app _ = b ≫ₐ q.CD.i.app _)
    (eA : ∀ j, q.spineA.map coin ≫ₐ (q.CA j).π.app _ = r j ≫ₐ (q.CA j).i.app _)
    {v : Spigot (q.spineD X)} {i} (h : q.Sparks w (q.spineD X) v i) :
    (q.enamel w).MoverMate (v.post b) (fun j => (i j).post (r j)) := by
  obtain ⟨f,rfl,u,p,s⟩ := h
  refine ⟨rfl, ?_⟩
  let l := (q.link_braid _ _).hom.seq ((q.link_map coin).wl v.carrier)
  exact show q.Echo w _ _ from
    ⟨.mk _,_, ⟨_,post_rep _ _ _ _ eD, p.seq (l.seesD w)⟩,
      ⟨_,fun j => post_rep _ _ _ _ (eA j), s.seq (l.seesA w)⟩, (q.veil w).refl _⟩

end Fleet

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
