module
public import OAI.NumberTheory.BSD.C04.RF.Scalars
public import OAI.NumberTheory.BSD.C04.Wall.Lift
public import OAI.NumberTheory.BSD.C04.Packet.Fixed
public import OAI.NumberTheory.BSD.C04.Diagonal.Bound
public import OAI.NumberTheory.BSD.C07.Persistence.Map
public import OAI.NumberTheory.BSD.Cat.Pairing
public import OAI.NumberTheory.BSD.C14.Dual.Link
import OAI.NumberTheory.BSD.Central.Arith.MapSector
import OAI.NumberTheory.BSD.C03.Strong.Sat
import OAI.NumberTheory.BSD.C07.Persistence.Red
import OAI.NumberTheory.BSD.Cat.PairCut

/-!
# Fixed-width packet laws pass through weak links

Here we need to assume packet cuts are good in the target;
the other, purely geometric assertions transfer. Key points:
exactness and length scaling on generic cuts, exactness on reductions,
and sector selectors going to sector selectors for linked branches.
-/

@[expose] public noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD

variable {pr : Set Nat.Primes}
  {A A' : AC} [A.Tensor] [A'.Tensor] {V : PlaceEnv A pr} {V' : PlaceEnv A' pr}
  {M : V.Map V'} {c : ℝ} {r : Relabel V} {r' : Relabel V'}

def Relabel.Compat (M : V.Map V') (r : Relabel V) (r' : Relabel V') : Prop :=
  ∀ ⦃p i x' g h⦄, r' p i x' g h → ∃ x,
    (V.place p).Branch x ∧ (V'.place p).Branch x' ∧
      M.F.BarePlaceLink x x' ∧ r p i x g h


theorem LocalPanel.transfer {G : Type*} {B : A.Bundle} {B' : A'.Bundle} {a : ℝ}
    {y : G → ℝ → B.DCut} {y' : G → ℝ → B'.DCut}
    (h : LocalPanel V B a y)
    (hc : M.F.G.Scales c) (l : M.WeakLink B B')
    (hy : ∀ g d, l.fiber.relDCut (y g d) (y' g d))
    (good : ∀ g d, B'.DGood (y' g d)) :
    LocalPanel V' B' a y' where
  pos := h.pos
  mono g _ _ e := (hy g _).le (hy g _) (h.mono g e)
  good := good
  law s d := by
    rw [(AddFun.Link.relDCut.finset_sup (s := s) fun g _ => hy g (d g)).len_of_scales hc,
        h.law, ← mul_assoc]
    exact congrArg₂ _ (l.fiber.vol_of_scales hc).symm rfl
  spread p _ ht s d e :=
    (AddFun.Link.relDCut.finset_sup (s := s)
      fun g _ => (l.rel_spec p _ (hy g (d g)).of_dual).to_dual).congr_eq
      (l.red _ _).rel_dtop (h.spread p ht s d e)

variable {R : RDiag A pr} {R' : RDiag A' pr}

theorem PacketLawOne.transfer {a : ℝ}
    {y : ∀ B w, Dyad → ℝ → (R.slot B w).DCut}
    {y' : ∀ B w, Dyad → ℝ → (R'.slot B w).DCut}
    (h : PacketLawOne V r R a y)
    (hc : M.F.G.Scales c) (hr : r.Compat M r') (l : M.RLink R R')
    (hy : ∀ B w g d, (l.slot B w).fiber.relDCut (y B w g d) (y' B w g d))
    (good : ∀ B w g d, (R'.slot B w).DGood (y' B w g d)) :
    PacketLawOne V' r' R' a y' where
  law B w := (h.law B w).transfer hc (l.slot B w) (hy B w) (good B w)
  res hBC w g d :=
    (l.res hBC w).map_le (hy ..).of_dual (hy ..).of_dual (h.res hBC w g d)
  rad B p _ _ e g d :=
    (l.srad B p e).map_le (hy ..).of_dual (hy ..).of_dual (h.rad B p e g d)
  cross p _ t ht B C he w _ _ _ hh d := by
    obtain ⟨x,b,b',hx,hr⟩ := hr hh
    have s := (M.place p).bare.sel hx b b' ((V.place p).isLocal_red _ _) ((l.slot C w).red p t)
    exact (s.comp (l.cross p he.spec w)).map_le
      ((l.slot B w).rel_spec p t (hy ..).of_dual)
      ((l.slot C w).rel_spec p t (hy ..).of_dual) (h.cross p ht he w hr d)

theorem PacketLaw.transfer {ι : Type*} {a : ι → ℝ}
    {y : PacketData ι R} {y' : PacketData ι R'}
    (h : PacketLaw V r ι R a y)
    (hc : M.F.G.Scales c) (hr : r.Compat M r') (l : M.RLink R R')
    (hy : ∀ B w i g d, (l.slot B w).fiber.relDCut (y B w i g d) (y' B w i g d))
    (good : ∀ B w i g d, (R'.slot B w).DGood (y' B w i g d)) :
    PacketLaw V' r' ι R' a y' where
  one i := (h.one i).transfer hc hr l (fun B w => hy B w i) (fun B w => good B w i)
  pair B w i j ne g g' d d' := by
    have e : (R'.slot B w).rank = c * (R.slot B w).rank :=
      (l.slot B w).fiber.vol_of_scales hc
    rw [((hy B w i g d).inf (hy B w j g' d')).len_of_scales hc,
        e, mul_assoc c, mul_assoc c]
    exact mul_le_mul_of_nonneg_left (h.pair B w ne g g' d d') hc.nonneg

/-! ### Reflection -/

def Relabel.CoCompat (M : V.Map V') (r : Relabel V) (r' : Relabel V') : Prop :=
  ∀ ⦃p i x g h⦄, r p i x g h → ∃ x',
    (V.place p).Branch x ∧ (V'.place p).Branch x' ∧
      M.F.BarePlaceLink x x' ∧ r' p i x' g h

variable [M.F.G.Vol] [M.F.C.Faithful]

theorem LocalPanel.reflect {G : Type*} {B : A.Bundle} {B' : A'.Bundle} {a : ℝ}
    {y : G → ℝ → B.DCut} {y' : G → ℝ → B'.DCut}
    (h : LocalPanel V' B' a y')
    (l : M.WeakLink B B')
    (hy : ∀ g d, l.fiber.relDCut (y g d) (y' g d))
    (good : ∀ g d, B.DGood (y g d)) :
    LocalPanel V B a y where
  pos := h.pos
  mono g _ _ e := ((hy g _).le_iff (hy g _)).mp (h.mono g e)
  good := good
  law s d := by
    rw [← (AddFun.Link.relDCut.finset_sup (s := s) fun g _ => hy g (d g)).len, h.law]
    exact congrArg₂ _ l.fiber.vol rfl
  spread p _ ht s d e :=
    ((AddFun.Link.relDCut.finset_sup (s := s)
      fun g _ => (l.rel_spec p _ (hy g (d g)).of_dual).to_dual).eq_iff
      (l.red _ _).rel_dtop).mp (h.spread p ht s d e)

theorem PacketLawOne.reflect {a : ℝ}
    {y : ∀ B w, Dyad → ℝ → (R.slot B w).DCut}
    {y' : ∀ B w, Dyad → ℝ → (R'.slot B w).DCut}
    (h : PacketLawOne V' r' R' a y')
    (hr : r.CoCompat M r') (l : M.RLink R R')
    (hy : ∀ B w g d, (l.slot B w).fiber.relDCut (y B w g d) (y' B w g d))
    (good : ∀ B w g d, (R.slot B w).DGood (y B w g d)) :
    PacketLawOne V r R a y where
  law B w := (h.law B w).reflect (l.slot B w) (hy B w) (good B w)
  res hBC w g d :=
    ((l.res hBC w).map_le_iff (hy ..).of_dual (hy ..).of_dual).mp (h.res hBC w g d)
  rad B p _ _ e g d :=
    ((l.srad B p e).map_le_iff (hy ..).of_dual (hy ..).of_dual).mp (h.rad B p e g d)
  cross p _ t ht B C he w _ _ _ hh d := by
    obtain ⟨x',b,b',hx,hr⟩ := hr hh
    have s := (M.place p).bare.sel hx b b' ((V.place p).isLocal_red _ _) ((l.slot C w).red p t)
    exact ((s.comp (l.cross p he.spec w)).map_le_iff
      ((l.slot B w).rel_spec p t (hy ..).of_dual)
      ((l.slot C w).rel_spec p t (hy ..).of_dual)).mp (h.cross p ht he w hr d)

theorem PacketLaw.reflect {ι : Type*} {a : ι → ℝ}
    {y : PacketData ι R} {y' : PacketData ι R'}
    (h : PacketLaw V' r' ι R' a y')
    (hr : r.CoCompat M r') (l : M.RLink R R')
    (hy : ∀ B w i g d, (l.slot B w).fiber.relDCut (y B w i g d) (y' B w i g d))
    (good : ∀ B w i g d, (R.slot B w).DGood (y B w i g d)) :
    PacketLaw V r ι R a y where
  one i := (h.one i).reflect hr l (fun B w => hy B w i) (fun B w => good B w i)
  pair B w i j ne g g' d d' := by
    have e : (R'.slot B w).rank = (R.slot B w).rank := (l.slot B w).fiber.vol
    rw [← ((hy B w i g d).inf (hy B w j g' d')).len, ← e]
    exact h.pair B w ne g g' d d'

end OAI.NumberTheory.BSD

theorem OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Pairing.rel_dtens
    {C D : Stage} [C.Tensor] [D.Tensor] {M V H : AddFun C D} [M.RExact]
    {X Y : C.Obj} {x y : D.Obj}
    (P : M.Pairing V H) {l : V.Link X x} {m : H.Link Y y} {U u W w}
    (hu : l.relDCut U u) (hw : m.relDCut W w) :
    (P.link l m).relDCut (U ⊗ᵈ W) (u ⊗ᵈ w) :=
  P.rel_cross hu.of_dual hw.of_dual

namespace OAI.NumberTheory.BSD.Diagonal

variable {G : Type*} {B : Box} {a C : ℝ}
  {A A' : Stage} [A.Tensor] [A'.Tensor] [A.TensorVol] [A'.TensorVol]
  {X Y : A.Obj} {x y : A'.Obj}
  {age : ℝ → X.DCut} {v : G → ℝ → X.DCut} {z : G → ℝ → Y.DCut}
  {age' : ℝ → x.DCut} {v' : G → ℝ → x.DCut} {z' : G → ℝ → y.DCut}

/-- Transfer the diagonal bound along a pairing of exact functors.
The mixed functor is the one that must scale volumes. -/
theorem Bound.transfer (h : Bound B a C age v z)
    {M V H : AddFun A A'} [M.Exact] [V.RExact]
    {c : ℝ} (hc : M.Scales c) (P : M.Pairing V H)
    (l : V.Link X x) (m : H.Link Y y)
    (ha : ∀ u, l.relDCut (age u) (age' u))
    (hv : ∀ g d, l.relDCut (v g d) (v' g d))
    (hz : ∀ g d, m.relDCut (z g d) (z' g d)) :
    Bound B a C age' v' z' := by
  intro t u hu ι s q hq
  have tile (r : Tile G) : (P.link l m).relDCut (r.cut age v z) (r.cut age' v' z') :=
    P.rel_dtens ((ha _).inf (hv _ _)) (hz _ _)
  rw [(AddFun.Link.relDCut.finset_sup (s := s) fun i _ => tile (q i)).gap_of_scales
        (P.rel_dtens (ha u) m.rel_dtop) hc,
      ← TensorVol.vol_tens, (P.link l m).vol_of_scales hc, TensorVol.vol_tens, mul_assoc c]
  exact mul_le_mul_of_nonneg_left (h t hu s q hq) hc.nonneg

theorem Bound.reflect (h : Bound B a C age' v' z')
    {M V H : AddFun A A'} [M.Exact] [M.Vol] [V.RExact] (P : M.Pairing V H)
    (l : V.Link X x) (m : H.Link Y y)
    (ha : ∀ u, l.relDCut (age u) (age' u))
    (hv : ∀ g d, l.relDCut (v g d) (v' g d))
    (hz : ∀ g d, m.relDCut (z g d) (z' g d)) :
    Bound B a C age v z := by
  intro t u hu ι s q hq
  have tile (r : Tile G) : (P.link l m).relDCut (r.cut age v z) (r.cut age' v' z') :=
    P.rel_dtens ((ha _).inf (hv _ _)) (hz _ _)
  rw [← (AddFun.Link.relDCut.finset_sup (s := s) fun i _ => tile (q i)).gap
        (P.rel_dtens (ha u) m.rel_dtop),
      ← TensorVol.vol_tens, ← (P.link l m).vol, TensorVol.vol_tens]
  exact h t hu s q hq

end OAI.NumberTheory.BSD.Diagonal

/-! ### Test actions on a generic slot -/

namespace OAI.NumberTheory.BSD.PlaceEnv.Map

variable {pr : Set Nat.Primes}
  {A A' : AC} [A.Tensor] [A'.Tensor] {V : PlaceEnv A pr} {V' : PlaceEnv A' pr}
  [A.RFExact] [A'.RFExact]
  (M : V.Map V') {c : ℝ} {I : Type*}
  (X : I → (rfStage V).Obj) (x : I → (rfStage V').Obj)
  (l : ∀ i, M.RLink (X i).rf (x i).rf)

def gradeLink : GradeLink
    (M.F.G.comp (rfG V (.slot default 0)))
    (rfG V' (.slot default 0))
    X x where
  link i := ⟨((l i).slot _ _).fiber.iso⟩

theorem rel_grade {i j} {f : X i ⟶ₒ X j} {f' : x i ⟶ₒ x j}
    (h : (l i).Rel (l j) f.rf f'.rf) :
    (M.gradeLink X x l).Rel f f' :=
  h default 0

theorem vol_rf (hc : M.F.G.Scales c) (X : (rfStage V).Obj) (x : (rfStage V').Obj)
    (l : M.RLink X.rf x.rf) : x.vol = c * X.vol := by
  let B : Box := default
  apply mul_right_cancel₀ B.m_pos.ne'
  rw [mul_assoc]
  exact ((x.rf_rank (.slot B 0)).symm.trans ((l.slot B 0).fiber.vol_of_scales hc)).trans
    (congrArg _ (X.rf_rank (.slot B 0)))

end OAI.NumberTheory.BSD.PlaceEnv.Map

namespace OAI.NumberTheory.BSD.GradeLink

variable {C D E : Stage} {F : AddFun C E} {G : AddFun D E}
  {I : Type*} {X : I → C.Obj} {x : I → D.Obj}
  (l : GradeLink F G X x)

/-- Read a comparison backwards. -/
def symm : GradeLink G F x X where
  link i := ⟨(l.link i).iso.symm⟩

variable {l}

theorem Rel.symm {i j : I} {f : X i ⟶ₒ X j} {f' : x i ⟶ₒ x j}
    (h : l.Rel f f') : l.symm.Rel f' f := by
  refine ((l.symm.link i).relHom_iff_apply _).mpr fun a => ?_
  apply (l.link j).iso.injective
  change (l.link j).iso ((l.link j).iso.symm _) =
    (l.link j).iso (F.map f ((l.link i).iso.symm a))
  rw [h.rel.apply]
  simp

variable [AddCommGroup I] {ι κ : Type} [Finite κ]
  {w : WallPos ι ℚ →+ I} {M : MarkAlg} {inc : Herm κ ℚ →+ I}

theorem Walls.symm {W : WallAct w X} {W' : WallAct w x}
    (h : l.Walls W W') : l.symm.Walls W' W :=
  fun p i j => (h p i j).symm

theorem Marks.symm {μ : MarkerAct M inc X} {μ' : MarkerAct M inc x}
    (h : l.Marks μ μ') : l.symm.Marks μ' μ :=
  fun a i j => (h a i j).symm

end OAI.NumberTheory.BSD.GradeLink
