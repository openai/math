module
public import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Service
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Freeze
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Growth
import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Triple
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Arrows

namespace OAI.NumberTheory.BSD.RADCOM.C05.Generation

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length]

private structure Stock (W : World T C) : Prop where
  ready {s} : W.Has s → Ready W.k s (W.grid s)
  base : W.base.IsTwo W.k W.pool true

section

variable [T.BasicLaws] [C.Coker] [C.Ranked] [WallFreezeTheory] [HMat.RegionTheory]

private theorem grids {k : Kinds} {pool : Set ℕ} {P : Padded T C} (h : P.IsTwo k pool true)
    (s : Finset ℕ) :
    ∃ X : Grid T C, X.wall ∅ = P.wall s ∧ X.mark ∅ = P.mark s ∧
      (↑s ⊆ pool → Ready k s X) := by
  by_cases a : ↑s ⊆ pool
  · have n : Node.Good k s ∅ ⟨P.wall s, P.mark s⟩ := by
      refine ⟨empty, h.laws a, h.markLaws a, h.linear a, h.cover a, h.markCover a, ?_⟩
      intro A v
      rw [Face.cost_empty]
      exact (h.rk a v).trans (by rw [HMat.capacity_zero_cost, HMat.relDelta_diagId])
    obtain ⟨X, l, m, g⟩ := grow n
    exact ⟨X, l, m, fun _ => g⟩
  exact ⟨⟨fun _ => P.wall s, fun _ => P.mark s, fun _ _ A => (P.X s A).id⟩,
    rfl, rfl, fun b => (a b).elim⟩

private theorem stock {k : Kinds} {pool : Set ℕ} {P : Padded T C} (h : P.IsTwo k pool true) :
    ∃ Y : PadGrid T C, Y.base = P ∧ Stock ⟨Y, k, pool⟩ := by
  choose X l m g using grids h
  let Y : PadGrid T C := ⟨X, fun s t _ _ => P.mul s t⟩
  have e : Y.base = P :=
    Padded.ext (funext l) rfl (funext m)
  have b : Y.base.IsTwo k pool true := e.symm ▸ h
  exact ⟨Y, e, fun a => g _ a, b⟩

end

variable {W : World T C} {s t : Finset ℕ}

namespace Stock

variable (w : Stock W)
include w

private theorem first (x : W.Has s) (y : W.Has t) (d : Disjoint s t)
    {B} (b : W.Valid t B) :
    ((W.grid s).tensorRight (W.X t ∅ B)).Iso (floorD W.k s)
      ((W.grid (s ∪ t)).freeze ∅ B) (fun F A => W.mul s t F ∅ A B) := by
  have ty {A} (a : W.Valid s A) :
      W.mul s t ∅ ∅ A B :ₒ W.X s ∅ A * W.X t ∅ B ⟶ W.X (s ∪ t) ∅ (B + A) := by
    rw [add_comm]
    exact w.base.action.on x y d a b
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ _ rfl a
    rw [Grid.freeze_X, Finset.union_empty]
    exact ty a
  · intro _ h
    cases h with
    | wall e a p =>
      cases e
      rw [Grid.arrow_wall, Grid.arrow_wall, Grid.freeze_d, Finset.union_empty, add_comm B]
      exact w.base.action.d_left x y d a b p
    | mark e a v u =>
      cases e
      rw [Grid.arrow_mark, Grid.arrow_mark, Grid.freeze_mark, Finset.union_empty, add_comm B]
      exact w.base.compat x y d a b v u
    | res e f _ a =>
      cases e; cases f
      have ba := ((Parts.of_union d).symm.plug empty b).valid a
      rw [Grid.arrow_res, Grid.arrow_res, Grid.freeze_res, Finset.union_empty,
        Grid.tensorRight_res, (w.ready x).res_self empty a,
        (w.ready (x.union y)).res_self empty ba, ← Ob.id_mul]
      exact (Arr.comp_id (ty a).src).trans (Arr.id_comp (ty a).tgt).symm
  · rintro _ _ rfl a
    exact w.base.action.iso x y d a b

private theorem floor (x : W.Has s) (y : W.Has t) (d : Disjoint s t) :
    Both (floorD W.k s) (floorD W.k t)
      (W.grid s) (W.grid t) (W.grid (s ∪ t)) (W.mul s t) := by
  constructor
  · rintro _ _ rfl b
    exact w.first x y d b
  · rintro _ _ rfl a
    rw [Finset.union_comm]
    refine ((Grid.Iso.swapLeft ((w.ready y).typed.restrict floor_le) _).trans
      (w.first y x d.symm a)).congr floor_closed ?_
    rintro _ _ rfl b
    exact w.base.coherent.comm x y d a b

end Stock

private structure Forest (W : World T C) : Prop extends Stock W where
  both {s t : Finset ℕ} : W.Has s → W.Has t → Disjoint s t →
    Both (gd W.k s) (gd W.k t)
      (W.grid s) (W.grid t) (W.grid (s ∪ t)) (W.mul s t)

variable [C.Rectangle] [C.Reg]
   [C.Biexact] [C.Compatible KB] [T.BasicLaws] [WallFreezeTheory]

private theorem Stock.extend (w : Stock W) :
    ∃ Y : PadGrid T C, Y.base = W.base ∧ Forest ⟨Y, W.k, W.pool⟩ := by
  have ex (s t) : ∃ m : Binary C,
      m ∅ ∅ = W.mul s t ∅ ∅ ∧
      (W.Has s → W.Has t → Disjoint s t →
        Both (gd W.k s) (gd W.k t) (W.grid s) (W.grid t) (W.grid (s ∪ t)) m) := by
    by_cases g : W.Has s ∧ W.Has t ∧ Disjoint s t
    · obtain ⟨x, y, d⟩ := g
      obtain ⟨m, b, e⟩ := (w.floor x y d).extend (.of_union d)
        (w.ready x).toClean (w.ready y).toClean (w.ready (x.union y)).toClean
      exact ⟨m, e, fun _ _ _ => b⟩
    exact ⟨W.mul s t, rfl, fun x y d => (g ⟨x,y,d⟩).elim⟩
  choose m e b using ex
  let Y : PadGrid T C := ⟨W.grid, m⟩
  have e' : Y.base = W.base :=
    Padded.ext rfl (funext fun s => funext (e s)) rfl
  have base : Y.base.IsTwo W.k W.pool true := e'.symm ▸ w.base
  exact ⟨Y, e', ⟨w.ready, base⟩, b _ _⟩

private theorem Forest.good (w : Forest W)
    (hinf : ∀ c, {i ∈ W.pool | W.k i = c}.Infinite) :
    W.Good := by
  have unit : (W.grid ∅).X ∅ 0 = 1 := w.base.coherent.unit
  refine ⟨hinf, fun x => (w.ready x).toRegular, fun x => (w.ready x).cuts,
    fun x => (w.ready x.axes).rk x.face x.valid,
    ⟨fun x y d => (w.both x.axes y d).second x.face x.valid,
     fun x y d => (w.both x y.axes d).first y.face y.valid, ?_, ?_⟩, unit, ?_⟩
  · intro s F A x
    have m := ((w.both x.axes World.has_empty (Finset.disjoint_empty_right _)).first
      empty Kinds.Valid.zero).toHom
    rw [unit, Grid.tensorRight_one, Finset.union_empty, Grid.freeze_empty, Grid.shift_zero] at m
    have k := (w.ready x.axes).toClean
    exact k.faithful k m (.id k.typed) (fun _ a => w.base.action.mul_unit x.axes a)
      x.face x.valid
  · intro s t u F G H A B D x y z d e g
    have xy := x.axes.union y.axes
    have yz := y.axes.union z.axes
    have left := w.both xy z.axes (Finset.disjoint_union_left.mpr ⟨e,g⟩)
    rw [Finset.union_assoc] at left
    have pL : Parts (s ∪ t) u (s ∪ (t ∪ u)) := by
      rw [← Finset.union_assoc]
      exact .of_union (Finset.disjoint_union_left.mpr ⟨e,g⟩)
    have dR := Finset.disjoint_union_right.mpr ⟨d,e⟩
    exact triple (w.ready x.axes).toClean (w.ready y.axes).toClean (w.ready z.axes).toClean
      (w.ready xy).toClean (w.ready yz).toClean (w.ready (x.axes.union yz)).toClean
      (.of_union d) (.of_union g) pL (.of_union dR)
      (w.both x.axes y.axes d) (w.both y.axes z.axes g) left (w.both x.axes yz dR)
      (fun _ _ _ => w.base.action.assoc x.axes y.axes z.axes d e g)
      x.face x.valid y.face y.valid z.face z.valid
  · intro s t F G A B x y d
    have r := (w.both y.axes x.axes d.symm).swapped (w.ready y.axes).typed (w.ready x.axes).typed
    rw [Finset.union_comm] at r
    exact r.unique (w.both x.axes y.axes d) (.of_union d)
      (w.ready x.axes).toClean (w.ready y.axes).toClean (w.ready (x.axes.union y.axes)).toClean
      (fun _ _ => w.base.coherent.comm x.axes y.axes d)
      x.face x.valid y.face y.valid

end OAI.NumberTheory.BSD.RADCOM.C05.Generation

namespace OAI.NumberTheory.BSD.RADCOM.C05.Generation

public theorem worldGeneration [HMat.RegionTheory] [WallFreezeTheory] :
    WorldGeneration where
  generate h hinf := by
    obtain ⟨_, eq, s⟩ := stock h
    obtain ⟨Y, e, w⟩ := s.extend
    exact ⟨Y, e.trans eq, w.good hinf⟩

end OAI.NumberTheory.BSD.RADCOM.C05.Generation
