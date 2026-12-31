module

public import OAI.NumberTheory.Langlands.DG.Data

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace MCData
open Diag Shape

variable {K : Shape} {D : DGCat} {f g h : K.Obj → D.Obj}
 {x : MCData K D f} {y : MCData K D g} {z : MCData K D h}

abbrev hom (x : MCData K D f) (y : MCData K D g) := (K ⤇ D).hom x.out y.out

def raw : hom x y ≃ₗ[ℚ] K.Co D f g := co

theorem deg_raw {n} {p : hom x y} : Deg n (raw p) ↔ Deg n p := Iff.rfl

theorem raw_id (x : MCData K D f) :
    raw ((K ⤇ D).id x.out) = K.unitCo D f := rfl

theorem raw_comp (q : hom y z) (p : hom x y) :
    raw ((K ⤇ D).comp q p) = conv (raw q) (raw p) := rfl

theorem raw_d {n} {p : hom x y} (hp : Deg n p) :
    raw ((hom x y).d p) =
      (K.Co D f g).d (raw p) + conv y.tau (raw p) - sign n • conv (raw p) x.tau :=
  co_d hp

theorem eval_raw (p : hom x y) {i j} (a : K.edge i j) : eval p a = val (raw p) a := rfl

end MCData
end OAI.NumberTheory.Langlands.DG
