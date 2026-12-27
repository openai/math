module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Aperture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Exchange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Criterion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.WindowBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorSystem.Sound

/-!
Initial tests on a rectangle scalar system. Spare rectangles
via an extra axis; normalization; excellence by exchange.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type} [Finite I]

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


variable [Length C] [Length.Complete C]
variable {V : Net (I → Pole) C} {r : Pole}

lemma rest_ref (hr : 0 < mass r) (S : Set I) :
    0 < rest 0 (fun _ => r) S :=
  rest_pos _ (fun _ _ => by simpa [wd])

lemma factor_ref (hr : 0 < mass r) {J : Type} (e : J ↪ I) :
    factor I (mass r) * rest 0 (fun _ => r) (Set.range e) = factor J (mass r) :=
  factor_rest hr e (by simp)

theorem SliceInputs.loaded (s : SliceInputs r V) (hr : 0 < mass r)
    (v : BoxLaw 0 V) (unit : len (V.obj (fun _ => r)) = 1) :
    Loaded 0 (factor I (mass r)) V := by
  refine ⟨⟨v,v.volume_ref hr (by simp) unit⟩,?_⟩
  intro i j h
  refine PairK.unslice (e := duoAxes h) (i := false) (j := true) ?_ v (rest_ref hr _).ne'
  rw [factor_ref hr]
  exact s _

theorem Spare.superb (s : Spare r V) (hr : 0 < mass r)
    (v : BoxLaw 0 V) (unit : len (V.obj (fun _ => r)) = 1) :
    Superb 0 (factor I (mass r)) V := by
  obtain ⟨G,W,l,c,g,b,t,⟨f⟩⟩ := s
  let e : I ↪ Option I := .some
  let A : Option I → Pole := fun _ => r
  have eq : ranks V = ranks (slice W e A) := (ranks_exact V g).trans (ranks_iso f)
  have one : len (W.obj A) = 1 := by
    rw [← puts_rfl e A]
    change len ((slice W e A).obj _) = 1
    rw [← ranks_top,← eq,ranks_top]
    exact unit
  have hz : none ∉ Set.range e := by rintro ⟨i,h⟩; cases h
  have u := (SliceInputs.loaded t hr b one).superb (rest_ref hr _) hz
  rw [factor_ref hr] at u
  exact u.of_ranks eq.symm v

open Log

variable {A R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {J : Type} [Finite J] {d : Stage}

theorem rawWin_slice (W : ScalarCore (d.layout A Seam r) L M)
    (k : I ↪ A) (e : J ↪ I) {s : d.Rows J Seam} {t : d.Rows I Seam}
    (g : s.val.extend e = t.val) :
    slice ((rawWin d W k).obj t) e (fun _ => r) = (rawWin d W (e.trans k)).obj s := by
  apply comp_net_eq W.rawDiagram
  · intro X; apply Subtype.ext
    change winKey r k t.val (puts e (fun _ => r) X) = _
    rw [← g,winKey_trans]
  · intro X Y h
    exact winKey_mono k le_rfl (puts_mono _ _ h)

section
omit [Abelian C] [Length C] [Length.Complete C]

lemma rectTest_slice
    [Abelian C] [Length C] [Length.Complete C] {r : Pole}
    {A R : Type*} [Ring R] {L : Plot R} {M : Support A R} {J : Type} [Finite J]
    (T : Raw R ⥤ C) [T.Additive] (W : Scalar (RectLayout A Seam r) L M)
    (k : I ↪ A) (e : J ↪ I) :
    slice (rectTest W T k) e (fun _ => r) = rectTest W T (e.trans k) :=
  congrArg (· ⋙ T) (rawWin_slice (d := .rect) W.toScalarCore k e
    (s := ⟨0,rfl⟩) (t := ⟨0,rfl⟩) (SeamTuple.extend_zero e))

lemma test_unit
    [Abelian C] [Length C] [Length.Complete C] {r : Pole}
    {A R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    (T : Raw R ⥤ C) [T.Additive]
    {d : Stage} (U : Scalar (d.layout A Seam r) L M)
    {D : Twist A Pole Seam} (g : (d.layout A Seam r).Good D)
    (e : D = Twist.base r) :
    len (T.obj (U.raw g)) = len (T.obj (standard R 1)) := by
  subst D
  exact (len_iso (T.mapIso (asIso (U.rawUnit g le_rfl)))).symm

lemma RectLaw.test
    [Abelian C] [Length C] [Length.Complete C] {r : Pole}
    {A R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {T : Raw R ⥤ C} [T.Additive] {W : Scalar (RectLayout A Seam r) L M}
    (h : RectLaw W.toScalarCore) (k : I ↪ A) :
    BoxLaw 0 (rectTest W T k) :=
  (h.raw k).post T

end

variable {T : Raw R ⥤ C} [T.Additive] {W : Scalar (RectLayout A Seam r) L M}

lemma SpareInputs.superb (h : RectLaw W.toScalarCore)
    (hr : 0 < mass r) (u : len (T.obj (standard R 1)) = 1)
    (s : SpareInputs W T) (k : I ↪ A) :
    Superb 0 (factor I (mass r)) (rectTest W T k) := by
  apply (s k).superb hr (RectLaw.test h k)
  exact (test_unit T (d := .rect) W _ (winKey_base r k)).trans u

theorem spareInputs_of_pair [Infinite A] (h : RectLaw W.toScalarCore)
    (p : PairInputs W T) : SpareInputs W T := by
  intro I _ k
  obtain ⟨x,hx⟩ := (Set.finite_range k).exists_notMem
  let k' := k.optionElim x hx
  refine ⟨𝟭 _,rectTest W T k',inferInstance,inferInstance,(fun _ => rfl),
    RectLaw.test h _,?_,?_⟩
  · intro e; rw [rectTest_slice]
    exact p _
  · rw [rectTest_slice]
    exact ⟨Iso.refl (rectTest W T k)⟩

lemma Propagates.rectTest (h : RectLaw W.toScalarCore) (hr : 0 < mass r)
    {k : I ↪ A} {i j : I} (ij : i ≠ j) {p q g θ} {hg : 0 ≤ g}
    (v : Propagates 0 (rectTest W T ((duoAxes ij).trans k)) false true p q hg θ) :
    Propagates 0 (rectTest W T k) i j p q hg θ := by
  apply unslice (e := duoAxes ij) (i := false) (j := true)
    _ (RectLaw.test h _) (rest_ref hr _).ne'
  rw [rectTest_slice]; exact v

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
