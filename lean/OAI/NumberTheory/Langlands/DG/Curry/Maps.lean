module

public import OAI.NumberTheory.Langlands.DG.MCData.MCCo
public import OAI.NumberTheory.Langlands.DG.Curry.Object

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Curry

open Shape Shape.Box Diag MCData

variable {K L : Shape} {D : DGCat} {f g h : K.Obj → Diag L D}


abbrev ihom (x : InD f) (y : InD g) := (K ⤇ L ⤇ D).hom x.out y.out
abbrev ohom (X : OutD f) (Y : OutD g) := (K.tensor L ⤇ D).hom X.out Y.out

variable {x : InD f} {y : InD g} {z : InD h}
  {X : OutD f} {Y : OutD g} {Z : OutD h}

def ml (hx : Matches x X) (hy : Matches y Y) :
    ihom x y ≃ₗ[ℚ] ohom X Y :=
  let _ := hx; let _ := hy
  (raw (x := x) (y := y)).trans ((flat (f := f) (g := g)).trans
    (raw (x := X) (y := Y)).symm)

variable (hx : Matches x X) (hy : Matches y Y) (hz : Matches z Z)

theorem raw_ml (p : ihom x y) : raw (ml hx hy p) = flat (f := f) (g := g) (raw p) := by
  unfold ml
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

theorem deg_ml (p : ihom x y) {n} : Deg n (ml hx hy p) ↔ Deg n p := by
  rw [← deg_raw,raw_ml,deg_flat,deg_raw]

theorem d_ml (p : ihom x y) :
    (ohom X Y).d (ml hx hy p) = ml hx hy ((ihom x y).d p) := by
  induction p using Gr.induction with
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | pure n p hp =>
    apply raw.injective
    rw [raw_d ((deg_ml hx hy p).mpr hp),raw_ml,raw_ml,raw_d hp]
    change ((One f g).d _ + conv Y.tau _ - sign n • conv _ X.tau) = _
    unfold Matches at hx hy
    rw [hy,hx, flat_twist _ _ (deg_raw.mpr hp)]

theorem id_ml :
    ml hx hx ((K ⤇ L ⤇ D).id x.out) = (K.tensor L ⤇ D).id X.out := by
  apply raw.injective
  rw [raw_ml,raw_id,raw_id,flat_unit]

theorem comp_ml (q : ihom y z) (p : ihom x y) :
    ml hx hz ((K ⤇ L ⤇ D).comp q p) = (K.tensor L ⤇ D).comp (ml hy hz q) (ml hx hy p) := by
  apply raw.injective
  rw [raw_ml,raw_comp,raw_comp,raw_ml,raw_ml,flat_conv]

theorem eval_ml (p : ihom x y) {i k j l} (a : K.edge i k) (b : L.edge j l) :
    eval (ml hx hy p) (pair K L a b) = eval (eval p a) b := by
  rw [eval_raw,eval_raw p,raw_ml,flat_pair]

include hx hy in
def outward : Chain (ihom x y) (ohom X Y) where
  val := (ml hx hy).toLinearMap
  deg := fun h => (deg_ml hx hy _).mpr h
  d := d_ml hx hy

include hx hy in
def inward : Chain (ohom X Y) (ihom x y) where
  val := (ml hx hy).symm.toLinearMap
  deg := by
    intro n p hp
    change Deg n ((ml hx hy).symm p)
    rw [← deg_ml hx hy,LinearEquiv.apply_symm_apply]
    exact hp
  d := by
    intro p
    apply (ml hx hy).injective
    change ml hx hy ((ihom x y).d ((ml hx hy).symm p)) =
      ml hx hy ((ml hx hy).symm _)
    rw [← d_ml, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]


theorem id_out :
    outward hx hx ((K ⤇ L ⤇ D).id x.out) = (K.tensor L ⤇ D).id X.out :=
  id_ml hx

theorem comp_out (q : ihom y z) (p : ihom x y) :
    outward hx hz ((K ⤇ L ⤇ D).comp q p) =
    (K.tensor L ⤇ D).comp (outward hy hz q) (outward hx hy p) :=
  comp_ml hx hy hz q p

theorem ml_in (p : ohom X Y) : ml hx hy (inward hx hy p) = p :=
  (ml hx hy).apply_symm_apply p

theorem id_in :
    inward hx hx ((K.tensor L ⤇ D).id X.out) = (K ⤇ L ⤇ D).id x.out := by
  apply (ml hx hx).injective
  rw [ml_in,id_ml]

theorem comp_in (q : ohom Y Z) (p : ohom X Y) :
    inward hx hz ((K.tensor L ⤇ D).comp q p) =
    (K ⤇ L ⤇ D).comp (inward hy hz q) (inward hx hy p) := by
  apply (ml hx hz).injective
  rw [ml_in,comp_ml hx hy hz,ml_in,ml_in]

theorem eval_out (p : ihom x y) {i k j l} (a : K.edge i k) (b : L.edge j l) :
    eval (outward hx hy p) (pair K L a b) = eval (eval p a) b :=
  eval_ml hx hy p a b

theorem eval_in (p : ohom X Y) {i k j l} (a : K.edge i k) (b : L.edge j l) :
    eval (eval (inward hx hy p) a) b = eval p (pair K L a b) := by
  rw [← eval_ml hx hy,ml_in]


include hx in
theorem on_ker {i k j l} (a : K.edge i k) (ha : K.eps a = 0) (b : L.edge j l) :
    X.out.on (pair K L a b) = eval (x.out.on a) b := by
  change val X.tau (pair K L a b) = eval (val x.tau a) b
  unfold Matches at hx
  rw [hx,total_ker _ _ ha]

include hx in
theorem on_pt (i) {j l} (b : L.edge j l) :
    X.out.on (pair K L (K.point i) b) = (f i).on b := by
  change val X.tau _ = _
  unfold Matches at hx
  rw [hx,total_pt]

end Curry
end OAI.NumberTheory.Langlands.DG
