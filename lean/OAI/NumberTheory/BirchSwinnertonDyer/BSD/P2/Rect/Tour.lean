module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Rebound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Cycle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.OppositeRank

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc
attribute [local instance 2000] Preorder.smallCategory

variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J ι : Type} [Finite I] [Finite J] {b : Budget ι} {d : Stage}

open SharedCat
variable {e : Stage} {S : Type*} [Ring S] {K : Plot S} {N : Support A S}

section

open SharedCat
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

variable {W : Scalar (d.page A r) L M}
  {C' : Type*} [Category* C'] [Abelian C'] [Length C'] [Length.Complete C']

theorem Mirror.bright (m : Mirror d e W K N)
    {T : Raw R ⥤ C} [T.Additive] {U : Raw S ⥤ C'}
    (B : Bright d W.toScalarCore T)
    (F : Cᵒᵖ ⥤ C') [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (l : F.LenPres) (w : m.pair.raw ⋙ U = T.op ⋙ F) :
    Bright e m.core U where
  superb k s := by
    have a := ((m.H.bay k (le_refl (m.p.reflect s))).toArch.post T)
    rw [testWin,m.core_win]
    change Superb _ _ (secsNet
      (dualNet (center r) ((m.H.arc k).obj (m.p.reflect s))) ⋙ (m.pair.raw ⋙ U))
    rw [w,← show -(m.p.reflect s).val = s.val from neg_neg _,SeamTuple.offset_neg]
    exact (Superb.dual (by rw [a.secs.src]; exact B.superb k (m.p.reflect s))
      a.left (mass_center m.hr)).post F l
  through k s t h := by
    rw [testWin,m.core_win]
    change Through (Functor.whiskerRight (secsNat
      (dualNat (center r) ((m.H.arc k).go (m.p.anti h)))) (m.pair.raw ⋙ U)) _
    rw [w,← show (m.p.reflect s).val - (m.p.reflect t).val = t.val - s.val from neg_sub_neg ..]
    exact ((m.H.bay k (m.p.anti h)).toArch.post T).dual_through_post
      (B.through k (m.p.anti h)) (mass_center m.hr) F

end

variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
  [∀ d, Length (C d)]

theorem sound_op [∀ d, Length.Complete (C d)] {F : SensorSystem R C} {rk : Rank R}
    (h : F.Sound L M rk) : F.op.Sound L.op M.op rk.op where
  len_eq d X := h.len_eq d X.unop
  unit d := by
    change len ((F.eval d).obj ((Anti.op R).symm.raw.obj (Opposite.op (standard Rᵐᵒᵖ 1)))) = 1
    rw [Anti.raw_standard,h.unit]
  measures := h.measures.op
  complete := Complete.op h.complete
  closed s := (h.closed s).op

variable [∀ d, Length.Complete (C d)] {F : SensorSystem R C} {rk : Rank R}

theorem Mirror.bright_op {W : Scalar (d.page A r) L M}
    (m : Mirror d e W L.op M.op)
    (h : m.pair = LogPair.op L M) {i}
    (B : Bright d W.toScalarCore (F.eval i)) :
    Bright e m.core (F.op.eval i) :=
  m.bright B (𝟭 _) (fun _ => rfl) (by rw [h]; rfl)

theorem Mirror.bright_return {W : Scalar (d.page A r) L.op M.op}
    (m : Mirror d e W L M)
    (h : m.pair = (LogPair.op L M).symm) {i}
    (B : Bright d W.toScalarCore (F.op.eval i)) :
    Bright e m.core (F.eval i) := by
  let : (opOpEquivalence (C i)).functor.Additive := ⟨rfl⟩
  exact m.bright B (opOpEquivalence _).functor (fun _ => rfl) (by rw [h]; rfl)


open Stage

inductive Stage.Grow : Stage → Stage → Prop
| rect : Grow rect neg
| pos : Grow pos full

theorem Stage.Grow.le (g : d.Grow e) : d.page A r ≤ e.page A r := by
  cases g
  · exact rect_le_neg
  · exact pos_le_null

/-- Invariant maintained around the tour: splitting and test properties. -/
structure Lit (d : Stage) (X : ScalarCore (d.page A r) L M) (F : SensorSystem R C) : Prop where
  clear : Clear d X
  bright (i : D) : Bright d X (F.eval i)

/-- Shift problem (see Cargo). -/
def CanGrow (r : Pole) (g : d.Grow e) (L : Plot R) (M : Support A R) (F : SensorSystem R C) : Prop :=
  ∀ (X : Scalar (d.page A r) L M), Lit d X.toScalarCore F →
    ∃ Y : Scalar (e.page A r) L M, Lit e Y.toScalarCore F ∧ Nonempty ((Y.restrict g.le).Eqv X)

theorem tour (W : Scalar (RectLayout A Seam r) L M)
    (h : RectLaw W.toScalarCore) (hr : 0 < mass r)
    (f : F.Sound L M rk) (s : ∀ i, SpareInputs W (F.eval i))
    (g' : CanGrow r .pos L M F) (g : CanGrow r .rect L.op M.op F.op) :
    ∃ V : Scalar (NullLayout A Seam r) L M,
    Nonempty ((V.restrict rect_le_null).Eqv W) ∧
    NullLaw V ∧ ∀ i, NullOutputs W V (F.eval i) := by
  let m := firstLeg (X := W) hr.le h.clear
  obtain ⟨Z,z,⟨v⟩⟩ := g m.scalar ⟨m.clear,fun i =>
    m.bright_op rfl (SpareInputs.bright W h hr (f.unit i) (s i))⟩
  let p : ArcTrip W Z := ⟨hr.le,h.clear,z.clear,v⟩
  obtain ⟨V,y,⟨u⟩⟩ := g' p.final ⟨p.last.clear,fun i =>
    p.last.bright_return rfl (z.bright i)⟩
  let e := (u.restrict rect_le_pos).trans p.eqv.symm
  exact ⟨V,⟨e⟩,y.clear.nullLaw,fun i => Bright.nullOutputs W h hr V e (y.bright i)⟩

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
