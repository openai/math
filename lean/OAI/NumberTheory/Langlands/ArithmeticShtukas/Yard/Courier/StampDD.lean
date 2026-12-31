module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Courier.CrateTransfer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Pearl

/-!
# Courier: posting movers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Courier

variable (q : Courier) (w : Height)

open Supply Cart.Enamel
variable {A : Tokens} {X : q.K.op}
variable (coin : Mor X (q.ambient.v (deg A)))
variable (b : Mor (q.spine X) (q.R.v (deg A)))
variable (r : Mor (q.spine' X) (q.R'.v (deg A)))

lemma F_post
    (e : q.spine.map coin ≫ₐ q.left.π.app _ = b ≫ₐ q.left.i.app _)
    (e' : q.spine'.map coin ≫ₐ q.right.π.app _ = r ≫ₐ q.right.i.app _) :
    q.F.map b ≫ₐ (q.gear _).hom = r := by
  apply viaRetraction (q.right.iρ _)
  erw [Mor.seq_assoc, ← F_i, ← Mor.seq_assoc, ← AF.map_seq, ← e, AF.map_seq,
    Mor.seq_assoc]
  exact (congrArg₂ _ (q.F_spine coin) (q.F_π _)).trans e'

abbrev spark {U : q.N} (v : Spigot U) : Spigot (q.img U) :=
  ⟨_, q.F.map v.val⟩


omit [Wires.ExtensionKit] in
private lemma swap {N : Ac} [Tensor N] {U V Y Z : N}
    (f : Mor Y (U ⊗ₒ Y)) (b : Mor U V) (k : Mor V Z) :
    ((f ≫ₐ b ▷ₐ Y) ≫ₐ (tBraid ..).hom) ≫ₐ Y ◁ₐ k =
      (f ≫ₐ (b ≫ₐ k) ▷ₐ Y) ≫ₐ (tBraid ..).hom := by
  rw [wr_seq, ← Mor.seq_assoc _ _ (k ▷ₐ _), Mor.seq_assoc _ (k ▷ₐ _), tBraid_nat]
  exact Mor.seq_assoc ..

private lemma fly {U V : q.N} (v : Spigot U) (b : Mor U V)
    {Z : q.N'} (k : Mor (q.img V) Z) {r : Mor (q.img U) Z} (e : q.F.map b ≫ₐ k = r) :
    q.send (q.through.map ((v.val ≫ₐ b ▷ₐ v.carrier) ≫ₐ (tBraid ..).hom)) ≫ₐ
      q.through'.map (q.img v.carrier ◁ₐ k) =
    q.through'.map ((q.F.map v.val ≫ₐ r ▷ₐ q.img v.carrier) ≫ₐ (tBraid ..).hom) := by
  subst r
  erw [Passage.send_map, ← AF.map_seq]
  refine congrArg _ ?_
  have h := swap (show Mor _ (q.img U ⊗ₒ q.img v.carrier) from q.F.map v.val) (q.F.map b) k
  refine Eq.trans ?_ h
  exact congrArg (fun z => z ≫ₐ _) <| (q.F.map_seq ..).trans
    (congrArg₂ _ ((q.F.map_seq ..).trans (congrArg _ (q.F_wr ..))) (q.F_braid ..))

lemma post_mate (v : Spigot (q.spine X))
    (e : q.F.map b ≫ₐ (q.gear _).hom = r) :
    q.enamel.MoverMate (v.post b) (fun _ => (q.spark v).post r) := by
  refine ⟨rfl, ?_⟩
  change q.car (moverCar (v.post b)) = moverCar ((q.spark v).post r)
  apply Car.ext
  exact q.fly v b (q.gear _).hom e

lemma F_spine_mul_inv (X Y) :
    q.F.map (q.spine.mul X Y).inv = (q.spine'.mul X Y).inv :=
  congrArg IsoA.inv (show q.F.iso (q.spine.mul X Y) = q.spine'.mul X Y from
    IsoA.ext (q.F_spine_mul X Y))

lemma spark_map (v : Spigot X) :
    q.spark (v.map q.spine.toSTFun) = v.map q.spine'.toSTFun :=
  congrArg (Spigot.mk _) ((q.F.map_seq _ _).trans
    (congrArg₂ _ (q.F_spine v.val) (q.F_spine_mul_inv ..)))

lemma map_post_mate (v : Spigot X)
    (e : q.F.map b ≫ₐ (q.gear _).hom = r) :
    q.enamel.MoverMate ((v.map q.spine.toSTFun).post b)
      (fun _ => (v.map q.spine'.toSTFun).post r) := by
  erw [← q.spark_map v]
  exact q.post_mate b r _ e

end Courier
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
