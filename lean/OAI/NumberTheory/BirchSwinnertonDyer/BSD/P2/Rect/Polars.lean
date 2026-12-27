module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Passive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Turn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Taut

/-!
# Dual external product

Defined by transposing the inverse product and unit over exact boxplus
and base. Since `τ` takes exact targets to exact targets, checking the
coherence for exact products is purely formal. Naturality for increases
is postponed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc
attribute [local instance 2000] Preorder.smallCategory

variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J ι : Type} [Finite I] [Finite J] {b : Budget ι} {d : Stage}
variable {e : Stage}
open Stage

variable {D E : Point A}

variable {S : Type*} [Ring S] {K : Plot S} {N : Support A S}
variable {W : Scalar (d.page A r) L M}

namespace Mirror
variable (m : Mirror d e W K N)
local notation "G" => e.page A r
variable {F : Point A} {s t z : Set A}

abbrev recv (g : (G).On s D) : (d.page A r).On s (τ r D) :=
  τ_on m.hr m.p g
abbrev receive (g : (G).Good D) : (d.page A r).Good (τ r D) :=
  τ_good m.hr m.p g

include m in
theorem target (h : Disjoint (D.live r) (E.live r)) (k : D.boxplus r E = F) :
    (τ r D).boxplus r (τ r E) = τ r F := by subst F; exact (τ_sum m.hr h).symm

theorem source (i : (G).Good D) (j : (G).Good E) (h : Disjoint (D.live r) (E.live r)) :
    m.core.source i j h =
    m.pair.raw.obj (Opposite.op (W.source (m.receive i) (m.receive j) (τ_disj m.hr h))) :=
  congrArg Proj.raw (kron_bar m.pair (.union h)
    (m.core_here ((G).on_self i)) (m.core_here ((G).on_self j)))

end Mirror

variable (W)

theorem iso_rawMul (i : (d.page A r).Good D) (j : (d.page A r).Good E)
    (h : Disjoint (D.live r) (E.live r)) {F} (k : (d.page A r).Good F) (v : D.boxplus r E = F) :
    IsIso (W.rawMul i j h k v.le) := by subst F; infer_instance

theorem iso_rawUnit (i : (d.page A r).Good D) (v : Twist.base r = D) :
    IsIso (W.rawUnit i v.le) := by subst D; infer_instance

variable {W}

namespace Mirror
variable (m : Mirror d e W K N)
local notation "G" => e.page A r
variable {F : Point A} {s t z : Set A}

abbrev recvfit {Ω D} (g : (G).Fits b Ω D) := τ_fits m.hr m.p g

def proto (i : (G).Good D) (j : (G).Good E) (h : Disjoint (D.live r) (E.live r)) :=
  W.rawMul (m.receive i) (m.receive j) (τ_disj m.hr h)
    (m.receive ((G).good_boxplus i j h)) (m.target h rfl).le

instance (i : (G).Good D) (j : (G).Good E) (h : Disjoint (D.live r) (E.live r)) :
    IsIso (m.proto i j h) := iso_rawMul W _ _ _ _ (m.target h rfl)

def protoUnit :=
  W.rawUnit (m.receive (G).base) (τ_base m.hr).ge

instance : IsIso m.protoUnit := iso_rawUnit W _ (τ_base m.hr).symm

def spark : Spark m.core where
  mul i j h := eqToHom (m.source i j h) ≫ m.pair.raw.map (inv (m.proto i j h)).op
  unit := eqToHom (m.pair.anti.raw_standard 1).symm ≫ m.pair.raw.map (inv m.protoUnit).op
  lift {ι b s t z} x _ _ i j := by
    let g := W.mul x (m.recvfit i) (m.recvfit j) (m.recvfit (i.fork j x))
      (fun l => (m.target ((i.on l).disjoint (j.on l) (x l)) rfl).le)
    have : IsIso g := W.isIso_mul _ _ _ _ _
      (fun l => m.target ((i.on l).disjoint (j.on l) (x l)) rfl)
    refine ⟨(m.pair.tensorIso (fun l => M.cross (x l)) (fun l => N.cross (x l))
      (W.obj (m.recvfit i)) (W.obj (m.recvfit j))).hom ≫
      (m.pair.vp b z).map (inv g).op,?_,?_⟩
    · intro l
      rw [VP.Hom.raw_comp,LogPair.raw_vp_map]
      exact congrArg (fun a => _ ≫ m.pair.raw.map (Quiver.Hom.op a)) ((VP.eval l).map_inv g)
    · infer_instance
  lift_unit b s := by
    let g := W.unit (m.recvfit ((G).base_fits b s)) (fun _ => (τ_base m.hr).ge)
    have : IsIso g := W.isIso_unit _ _ (fun _ => (τ_base m.hr).symm)
    refine ⟨(m.pair.freeIso s _ (Budget.Fits.const b 1)).hom ≫
      (m.pair.vp b s).map (inv g).op,?_,?_⟩
    · intro l
      rw [VP.Hom.raw_comp,LogPair.raw_vp_map]
      exact congrArg (fun a => _ ≫ m.pair.raw.map (Quiver.Hom.op a)) ((VP.eval l).map_inv g)
    · infer_instance

abbrev ops := m.spark.ops

theorem tracks (x : Forked s t z)
    (i : (G).On s D) (j : (G).On t E) (k : (G).On z F)
    (h : D.boxplus r E = F) :
    Tracks m.pair (m.ops.hereMul x i j k h.le)
      (W.hereMul x (m.recv i) (m.recv j) (m.recv k) (m.target (i.disjoint j x) h).le) := by
  have a {P} (p : (d.page A r).On z P) (w : (τ r D).boxplus r (τ r E) = P) :
      IsIso (W.hereMul x (m.recv i) (m.recv j) p w.le) := by subst P; infer_instance
  subst F
  let g := W.hereMul x (m.recv i) (m.recv j) (m.recv k) (m.target (i.disjoint j x) rfl).le
  have : IsIso g := a _ (m.target (i.disjoint j x) rfl)
  refine ⟨this,Faces.of_raw ?_⟩
  let f := m.proto i.good j.good (i.disjoint j x)
  have : IsIso f := inferInstanceAs (IsIso (m.proto ..))
  change Same ((eqToHom (m.source i.good j.good (i.disjoint j x)) ≫ m.pair.raw.map (inv f).op)
    ≫ m.core.rawMap k.good k.good le_rfl) (m.pair.raw.map (inv g).raw.op)
  have h : (inv g).raw = inv f := (RawOver.forget _).map_inv g
  rw [h, ScalarCore.rawMap_id]
  rw [Category.assoc]
  exact Same.cast (m.source ..) rfl

include m in
theorem targetUnit (h : Twist.base r = D) : Twist.base r = τ r D := by
  subst D; exact (τ_base m.hr).symm

theorem tracks_unit (i : (G).On s D) (h : Twist.base r = D) :
    Tracks m.pair (m.ops.hereUnit i h.le)
      (W.hereUnit (m.recv i) (m.targetUnit h).le) := by
  have a {P} (p : (d.page A r).On s P) (w : Twist.base r = P) :
      IsIso (W.hereUnit p w.le) := by subst P; infer_instance
  subst D
  let g := W.hereUnit (m.recv i) (τ_base m.hr).ge
  have : IsIso g := a _ (τ_base m.hr).symm
  refine ⟨this,Faces.of_raw ?_⟩
  change Same ((eqToHom (m.pair.anti.raw_standard 1).symm ≫ m.pair.raw.map (inv m.protoUnit).op)
    ≫ m.core.rawMap i.good i.good le_rfl) (m.pair.raw.map (inv g).raw.op)
  have h : (inv g).raw = inv m.protoUnit := (RawOver.forget _).map_inv g
  rw [h, ScalarCore.rawMap_id,Category.assoc]
  exact Same.cast (m.pair.anti.raw_standard 1).symm rfl

def Moves : Prop :=
  ∀ {s t z} (x : Forked s t z) {D D' E}
    (i : (G).On s D) (i' : (G).On s D') (j : (G).On t E) (h : D ≤ D'),
    (N.kron x).map (m.ops.hereMap i i' h) (𝟙 _) ≫ m.ops.hereMul x i' j (i'.boxplus j x) le_rfl =
    m.ops.hereMul x i j (i.boxplus j x) le_rfl ≫ m.ops.hereMap _ _ (Twist.boxplus_le_boxplus r h le_rfl)

theorem taut (h : m.Moves) : Taut m.ops where
  toExtendsProduct := m.spark.extendsProduct
  leftMove := h
  braid x _ _ i j :=
    let b := Tracks.braid m.pair x (W.here (m.recv i)) (W.here (m.recv j))
    (b.comp (m.tracks x.symm j i (i.boxplus j x) (Twist.boxplus_comm ..))).eq
      (m.tracks x i j (i.boxplus j x) rfl) (W.laws.comm ..)
  pent x y x' y' _ _ _ i j k :=
    let a := W.here (m.recv i)
    let b := W.here (m.recv j)
    let c := W.here (m.recv k)
    let p := i.boxplus j x
    let q := j.boxplus k x'
    let t := p.boxplus k y
    let l := ((m.tracks x i j p rfl).kron y (Tracks.id m.pair c)).comp (m.tracks y p k t rfl)
    let e := ((Tracks.id m.pair a).kron y' (m.tracks x' j k q rfl)).comp
      (m.tracks y' i q t (Twist.boxplus_assoc ..).symm)
    l.eq ((Tracks.assoc m.pair x y x' y' a b c).comp e) (W.laws.assoc ..)
  lunit {s _ _} x _ j := by
    let i := (G).on_base s
    let k := j.enlarge x.right
    let y := W.here (m.recv j)
    let l := ((m.tracks_unit i rfl).kron x (Tracks.id m.pair y)).comp
      (m.tracks x i j k (Twist.base_boxplus ..))
    apply l.eq (Tracks.lunit m.pair x y)
    exact (W.laws.left x (m.recv i) (m.recv j) (m.recv k) _ _ le_rfl).trans
      ((congrArg (_ ≫ ·) (W.hereMap_id _)).trans (Category.comp_id _))
  runit {_ t _} x _ i := by
    let j := (G).on_base t
    let k := i.enlarge x.left
    let y := W.here (m.recv i)
    let l := ((Tracks.id m.pair y).kron x (m.tracks_unit j rfl)).comp
      (m.tracks x i j k (Twist.boxplus_base ..))
    apply l.eq (Tracks.runit m.pair x y)
    exact (W.laws.right x (m.recv i) (m.recv j) (m.recv k) _ _ le_rfl).trans
      ((congrArg (_ ≫ ·) (W.hereMap_id _)).trans (Category.comp_id _))

end Mirror
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
