module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Letters

/-!
# Matched jackets through recore: courier
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open LatticeModifications Coat Dust
open scoped Ac

namespace ArithmeticShtukas.Yard

variable {C D : Ac} {X Y Z : C} {i : Mor X Y} {p : Mor Y X}

lemma viaSection (h : i ≫ₐ p = aid _) {a b : Mor X Z} (e : p ≫ₐ a = p ≫ₐ b) : a = b := by
  rw [← Mor.aid_seq a, ← h, Mor.seq_assoc, e, ← Mor.seq_assoc, h, Mor.aid_seq]

lemma viaRetraction (h : i ≫ₐ p = aid _) {a b : Mor Z X} (e : a ≫ₐ i = b ≫ₐ i) : a = b := by
  rw [← Mor.seq_aid a, ← h, ← Mor.seq_assoc, e, Mor.seq_assoc, h, Mor.seq_aid]

lemma mapSection (F : AF C D) (h : i ≫ₐ p = aid _) : F.map i ≫ₐ F.map p = aid _ := by
  rw [← F.map_seq, h, F.map_aid]

end ArithmeticShtukas.Yard

namespace LatticeModifications.Coat

variable {N : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R : Graded N G} (c : Coat R)

abbrev blazon (g) : Slice (c.B.v g) := ⟨_, c.π.app g, c.σ g⟩

abbrev signet (g) : Slice (c.B.v g) :=
  ⟨_, c.π.app g ≫ₐ c.ρ g, c.i.app g ≫ₐ c.σ g⟩

lemma blazon_split (g) : (c.blazon g).Split := c.σπ g

lemma signet_split (g) : (c.signet g).Split := by
  simp only [Slice.Split, signet, Mor.seq_assoc]
  rw [← Mor.seq_assoc (c.σ _), σπ, Mor.aid_seq, iρ]

end LatticeModifications.Coat

namespace LatticeModifications.Dust.Slice

variable {N M : Ac} (F : AF N M) {X : N}
variable (s : Slice X) (r : Slice (F X))
variable (a : s.Split) (b : r.Split) (h : F.map s.proj = r.proj)

include a h in
private lemma left_square :
    (F.map s.up ≫ₐ r.down) ≫ₐ r.up = F.map s.up := by
  rw [Mor.seq_assoc, ← show F.map (s.down ≫ₐ s.up) = r.down ≫ₐ r.up from h,
    ← AF.map_seq, ← Mor.seq_assoc, a, Mor.aid_seq]

include b h in
private lemma right_square :
    F.map s.down ≫ₐ F.map s.up ≫ₐ r.down = r.down := by
  rw [← Mor.seq_assoc, ← AF.map_seq, show F.map (s.down ≫ₐ s.up) = r.down ≫ₐ r.up from h,
    Mor.seq_assoc, b, Mor.seq_aid]

def relay (a : s.Split) (b : r.Split) (h : F.map s.proj = r.proj) :
    IsoA (F s.v) r.v where
  hom := F.map s.up ≫ₐ r.down
  inv := r.up ≫ₐ F.map s.down
  hom_inv := by rw [← Mor.seq_assoc, left_square F s r a h, ← AF.map_seq, a, AF.map_aid]
  inv_hom := by rw [Mor.seq_assoc, right_square F s r b h]; exact b

lemma relay_up :
    (relay F s r a b h).hom ≫ₐ r.up = F.map s.up := left_square F s r a h

lemma relay_down :
    F.map s.down ≫ₐ (relay F s r a b h).hom = r.down := right_square F s r b h

end LatticeModifications.Dust.Slice

namespace ArithmeticShtukas.Yard

variable [Wires.ExtensionKit.{0,0}]

structure Courier extends Folio where
  pigment_proj (g) : toFolio.F.map (toFolio.left.blazon g).proj =
    (toFolio.right.blazon g).proj
  gear_proj (g) : toFolio.F.map (toFolio.left.signet g).proj =
    (toFolio.right.signet g).proj

namespace Courier

variable (q : Courier) (g : PIT.Grade)

def pigment : IsoA (q.img (q.left.A.v g)) (q.right.A.v g) :=
  Slice.relay q.F.toAF _ _ (q.left.blazon_split g) (q.right.blazon_split g) (q.pigment_proj g)

def gear : IsoA (q.img (q.R.v g)) (q.R'.v g) :=
  Slice.relay q.F.toAF _ _ (q.left.signet_split g) (q.right.signet_split g) (q.gear_proj g)

lemma F_π :
    q.F.map (q.left.π.app g) ≫ₐ (q.pigment g).hom = q.right.π.app g :=
  Slice.relay_down q.F.toAF _ _ (q.left.blazon_split g)
    (q.right.blazon_split g) (q.pigment_proj g)

lemma F_σ :
    (q.pigment g).hom ≫ₐ q.right.σ g = q.F.map (q.left.σ g) :=
  Slice.relay_up ..

lemma F_down :
    q.F.map (q.left.π.app g ≫ₐ q.left.ρ g) ≫ₐ (q.gear g).hom =
      q.right.π.app g ≫ₐ q.right.ρ g :=
  Slice.relay_down q.F.toAF _ _ (q.left.signet_split g)
    (q.right.signet_split g) (q.gear_proj g)

lemma F_up :
    (q.gear g).hom ≫ₐ q.right.i.app g ≫ₐ q.right.σ g =
      q.F.map (q.left.i.app g ≫ₐ q.left.σ g) :=
  Slice.relay_up ..

lemma F_i :
    q.F.map (q.left.i.app g) ≫ₐ (q.pigment g).hom =
      (q.gear g).hom ≫ₐ q.right.i.app g := by
  apply viaRetraction (q.right.σπ g)
  erw [Mor.seq_assoc, F_σ, ← AF.map_seq, Mor.seq_assoc, F_up]

lemma F_ρ :
    q.F.map (q.left.ρ g) ≫ₐ (q.gear g).hom =
      (q.pigment g).hom ≫ₐ q.right.ρ g := by
  apply viaSection (mapSection q.F.toAF (q.left.σπ g))
  erw [← Mor.seq_assoc, ← AF.map_seq, F_down, ← Mor.seq_assoc _ (q.pigment g).hom, F_π]
  rfl

end Courier
end ArithmeticShtukas.Yard
end OAI.NumberTheory.Langlands
