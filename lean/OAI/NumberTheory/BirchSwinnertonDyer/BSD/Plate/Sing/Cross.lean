module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Chain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGPair

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-! Cross product on chains. -/

open scoped unitInterval
namespace Shape

variable {X Y Z : Type} {n : ℕ}
variable {S : Shape X} {T : Shape Y} {U : Shape Z}
variable {f : X → Y}
variable {W : Type} {V : Shape W} {g : Z → W} {m : ℕ}

namespace CrossBuild

def half (c : S.Cube n) : T.ch →+ (S.prod T).ch :=
  chainLift fun _ b => (c.cross b).gen

theorem half_gen (c : S.Cube n) (b : T.Cube m) :
    half c b.gen = (c.cross b).gen :=
  chainLift_gen _ _ fun h => Cube.gen_zero _ (h.cubProd_right _)

def op : S.ch →+ T.ch →+ (S.prod T).ch :=
  chainLift fun _ => half

theorem op_gen (c : S.Cube n) (b : T.Cube m) :
    op c.gen b.gen = (c.cross b).gen := by
  rw [op, chainLift_gen, half_gen]
  intro h
  ext y
  induction y using chain_ind <;> simp [half_gen, *]
  exact Cube.gen_zero _ (h.cubProd_left _)

theorem op_deg {i j} {x : S.ch} {y : T.ch} (hx : S.ch.Deg i x) (hy : T.ch.Deg j y) :
    (S.prod T).ch.Deg (i+j) (op x y) := by
  induction x,hx using chain_ind_deg with
  | zero => simp
  | neg => simp [*]
  | add _ _ _ _ a b => simpa using a.add b
  | gen n c e =>
    induction y,hy using chain_ind_deg with
    | zero => simp
    | neg => simp [*]
    | add _ _ _ _ a b => simpa using a.add b
    | gen m b e' =>
      rw [op_gen]
      exact (c.cross b).deg_gen.cast (by omega)

theorem op_map (hf : S.Map T f) (hg : U.Map V g) (x : S.ch) (y : U.ch) :
    op (mapCh hf x) (mapCh hg y) = mapCh (hf.prodMap hg) (op x y) := by
  induction x using chain_ind with
  | gen =>
    rw [mapCh_gen]
    induction y using chain_ind <;> simp [op_gen, *]
    rfl
  | _ => simp [*]

theorem op_P (x : S.path.ch) (y : T.ch) :
    op (P x) y = P (mapCh .pathLeft (op x y)) := by
  induction x using chain_ind with
  | gen =>
    rw [P_gen]
    induction y using chain_ind <;> simp [op_gen, P_gen, Cube.prism_cross, *]
  | _ => simp [*]

theorem op_point (c : S.Cube 0) (y : T.ch) :
    op c.gen y = mapCh c.pairRight y := by
  induction y using chain_ind <;> simp [op_gen, Cube.zero_cross, *]

theorem d_op (x : S.ch) (y : T.ch) :
    (S.prod T).ch.d (op x y) = op (S.ch.d x) y + op (S.ch.odd x) (T.ch.d y) := by
  induction X,S,x using prism_ind with
  | gen => simp [op_point]
  | prism X S z ih =>
    have eval (t : I) :
        op (mapCh (.eval t) z) y =
          mapCh (.eval t) (mapCh .pathLeft (op z y)) := by
      rw [mapCh_mapCh]
      simpa using! op_map (.eval t) .id z y
    simp [op_P, d_P, ih, eval]
    abel
  | _ => simp [*] <;> abel

end CrossBuild

def crossCh : DG.Pair S.ch T.ch (S.prod T).ch :=
  ⟨CrossBuild.op, fun _ _ _ _ => CrossBuild.op_deg, CrossBuild.d_op⟩

theorem crossCh_gen (c : S.Cube n) (b : T.Cube m) :
    crossCh c.gen b.gen = (c.cross b).gen :=
  CrossBuild.op_gen c b

theorem crossCh_map (hf : S.Map T f) (hg : U.Map V g) (x : S.ch) (y : U.ch) :
    crossCh (mapCh hf x) (mapCh hg y) = mapCh (hf.prodMap hg) (crossCh x y) :=
  CrossBuild.op_map hf hg x y

theorem crossCh_map_left (hf : S.Map T f) (x : S.ch) (y : U.ch) :
    crossCh (mapCh hf x) y = mapCh (hf.prodMap .id) (crossCh x y) := by
  simpa using crossCh_map hf .id x y

theorem crossCh_map_right (hg : U.Map V g) (x : S.ch) (y : U.ch) :
    crossCh x (mapCh hg y) = mapCh (Map.id.prodMap hg) (crossCh x y) := by
  simpa using crossCh_map .id hg x y

theorem crossCh_P (x : S.path.ch) (y : T.ch) :
    crossCh (P x) y = P (mapCh .pathLeft (crossCh x y)) :=
  CrossBuild.op_P x y

theorem point_crossCh (c : S.Cube 0) (y : T.ch) :
    crossCh c.gen y = mapCh c.pairRight y :=
  CrossBuild.op_point c y

theorem crossCh_point (x : S.ch) (b : T.Cube 0) :
    crossCh x b.gen = mapCh b.pairLeft x := by
  induction X,S,x using prism_ind with
  | gen _ _ c =>
    rw [point_crossCh, mapCh_gen, mapCh_gen]
    congr 1
    apply Cube.ext
    intro x
    obtain rfl : x = 0 := Subsingleton.elim ..
    rfl
  | prism _ _ _ ih =>
    rw [crossCh_P, ih, mapCh_mapCh, mapCh_P]
  | _ => simp [*]

theorem Map.assoc :
    ((S.prod T).prod U).Map (S.prod (T.prod U)) (Equiv.prodAssoc _ _ _) :=
  (Map.fst.comp .fst).prodMk ((Map.snd.comp .fst).prodMk .snd)

theorem crossCh_assoc (x : S.ch) (y : T.ch) (z : U.ch) :
    crossCh x (crossCh y z) = mapCh .assoc (crossCh (crossCh x y) z) := by
  induction X,S,x using prism_ind with
  | gen =>
    rw [point_crossCh, point_crossCh, crossCh_map_left, mapCh_mapCh]
  | prism _ _ _ ih =>
    rw [crossCh_P, ih, crossCh_P, crossCh_P, crossCh_map_left, mapCh_P]
    simp only [mapCh_mapCh]
  | _ => simp [*]

end Shape

open Shape

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {n : ℕ} {f : X → Y}
variable {m : ℕ} {W : Type} [TopologicalSpace W] {g : Z → W}

/-- Chain cross product. -/
def cross : DG.Pair (Ch X) (Ch Y) (Ch (X × Y)) :=
  crossCh.post (mapCh .prodToSpace)

theorem cross_apply (x : Ch X) (y : Ch Y) :
    cross x y = mapCh .prodToSpace (crossCh x y) := rfl

theorem cross_cube {c : Box n → X} {b : Box m → Y} (hc : Continuous c) (hb : Continuous b) :
    cross (cube hc) (cube hb) = cube (continuous_cubProd hc hb) := by
  rw [cross_apply, cube, cube, crossCh_gen, mapCh_gen]
  rfl

theorem cross_push (hf : Continuous f) (hg : Continuous g) (x : Ch X) (y : Ch Z) :
    cross (push hf x) (push hg y) = push (hf.prodMap hg) (cross x y) := by
  simp only [push, cross_apply, crossCh_map, mapCh_mapCh]

theorem point_cross (x : X) (y : Ch Y) :
    cross (point x) y = push ((continuous_const (y := x)).prodMk continuous_id) y := by
  rw [cross_apply, point, cube, point_crossCh, mapCh_mapCh]
  rfl

theorem cross_point (x : Ch X) (y : Y) :
    cross x (point y) = push (continuous_id.prodMk (continuous_const (y := y))) x := by
  rw [cross_apply, point, cube, crossCh_point, mapCh_mapCh]
  rfl

theorem cross_assoc (x : Ch X) (y : Ch Y) (z : Ch Z) :
    cross x (cross y z) =
      push (Homeomorph.prodAssoc X Y Z).continuous (cross (cross x y) z) := by
  simp only [cross_apply, push, crossCh_map_left, crossCh_map_right,
    crossCh_assoc, mapCh_mapCh]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
