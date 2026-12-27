module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Refined
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rigid.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Panel.Single
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Panel.Transmit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Panel.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Output

/-!
# Two-axis motion rigidity
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2
open Common.Hodge _root_.MeasureTheory MeasureTheory Filter
open scoped Topology NNReal Cut

open P4 Log Rigid Rigid.ScreenSlot

variable {p : Nat.Primes}

/-! ## Testing sharpness by lines -/

section Lines
variable {I T C D : Type*} [AddCommGroup T] [Preorder T]
  [IsOrderedAddMonoid T] [Category* C] [Abelian C]
  {C' : Type*} [Category* C'] [Abelian C'] {Y : Sh I T C'}
  {X : Sh I T C} {pins ps qs : List (Cut T)} {r}
  (u : QSlot.Live X pins ps) (v : QSlot.Live Y pins qs)
  {x y} (h : Corners r ps qs x y)
  {J : Slope} (A : WindowActions p (TowerEnd X pins)) (A' : WindowActions p (TowerEnd Y pins))

private lemma sharp_iff_lines [Category* D] [Abelian D]
    {F : C ⥤ D} [F.Additive] [PreservesFiniteColimits F]
    {F' : C' ⥤ D} [F'.Additive]
    (f : Across (Across.charts I F) (Across.charts I F') X Y r) :
    SharpChart u v f closure J A A' h ↔ ∀ ⦃a b c d⦄, Rule p closure J a b c d →
      Line f u v h (code A a) (code A' b) (code A c) (code A' d) := by
  simp only [SharpChart, Sharp, code_map]
  rfl

private lemma obj_lines [Category* D] [Preadditive D]
    {F : C ⥤ Obj D} [F.Additive] [PreservesFiniteColimits F]
    {F' : C' ⥤ Obj D} [F'.Additive]
    (f : Across (Across.charts I F) (Across.charts I F') X Y r)
    (eval : ∀ t, SharpChart u v (stretch f (Obj.eval t)) closure J A A' h) :
    SharpChart u v f closure J A A' h := by
  rw [sharp_iff_lines]
  intro a b c d rule
  ext i t : 5
  have := (sharp_iff_lines ..).mp (eval t) rule
  rw [Line, stretch_edge, stretch_edge] at this
  exact NatTrans.congr_app this i

end Lines

namespace Panel
attribute [local irreducible] QSlot

variable {σ : Bench p} (P P' : Panel σ) {J : Slope} {r} (f : P.Move P' r)

private abbrev flash (a : Code p) : P.Rod :=
  code (P.clock .fst) a

variable {x y : σ.Tw}

section Square
variable {m m' : ℝ≥0} (h : Sq σ r m m' x y)

private lemma edge_eq (a b) :
    edge f (P.live_sq _) (P'.live_sq _) h (P.flash a) (P'.flash b) =
      P.showAt x (code (P.signal m .fst) a) ≫ P.spot P' f h ≫
        P'.showAt y (code (P'.signal m' .fst) b) := by
  simp only [signal, code_map]
  rfl

private lemma show_one : P.showAt (m := m) x 1 = 𝟙 _ :=
  (Across.charts σ.I P.F).map_id _

private lemma square_line (rf : Refinable J f) {a b c d} (rule : Rule p closure J a b c d) :
    Line f (P.live_sq _) (P'.live_sq _) h (P.flash a) (P'.flash b)
      (P.flash c) (P'.flash d) := by
  rw [Line, edge_eq, edge_eq]
  cases rule with
  | place s =>
    simp only [code, mul_one, show_one, Category.id_comp, Category.comp_id]
    exact P.spot_place P' f h rf.shape .fst s
  | block bu bv mu mv cert rel =>
    simp only [code, mul_one]
    apply P.spot_band P' f h (P.squeeze P') (P.sharpBlocks P') rf mu mv
    intro θ hθ a ha b hb k hk
    exact rel _ (cert k ⟨θ,hθ,a,ha,b,hb,hk⟩)

end Square

private lemma chart [PreservesColimitsOfShape (Cut ℝ) P.F] (rf : Refinable J f)
    {d e} (h : Corners r (single σ d) (single σ e) x y) :
    SharpChart (P.live_single _) (P'.live_single _) f closure J (P.clock .fst) (P'.clock .fst) h := by
  rw [sharp_iff_lines]
  intro a b c d rule
  exact P.through P' f rf.shape _ _ _ _ (fun t => square_line P P' f t rf rule) h

end Panel

variable {R R' : Realization} [R.World] [R'.World] {z z' : ℝ}
  {I : Type} [Finite I] [LinearOrder I] [Nontrivial I]
  {M : Refinement R z p p} {n : ℕ} {B : AxBlock (Refinement.Axis z) I}
  {M' : Refinement R' z' p p} {B' : AxBlock (Refinement.Axis z') I}
  {J : Slope} {r : MatchRel p I} {i : I} {d e : ℝ≥0} {a b}
  (h : Corners r [window p i d] [window p i e] a b)

public theorem chart_proof
    {F : Obj (RawOver (M.palettePlus n B.s)) ⥤ AddCommGrpCat}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {F' : Obj (RawOver (M'.palettePlus n B'.s)) ⥤ AddCommGrpCat}
    [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
    [PreservesColimitsOfShape (Cut ℝ) F]
    (f : Motion M M' n B B' F F' r) (refine : Refinable J f) :
    SharpChart (window_live _ p i d) (window_live _ p i e) f closure J
      (M.windowActs n B i) (M'.windowActs n B' i) h := by
  obtain ⟨j,hj⟩ := exists_ne i
  let σ : Bench p := { n, I, x := i, y := j, ne := hj.symm }
  let P : Panel σ := { R, z, M, B, F }
  let P' : Panel σ := { R := R', z := z', M := M', B := B', F := F' }
  have : PreservesColimitsOfShape (Cut ℝ) P.F :=
    inferInstanceAs (PreservesColimitsOfShape (Cut ℝ) F)
  exact P.chart P' f refine h

public theorem obj_proof
    {D : Type*} [Category* D] [Preadditive D]
    {F : Obj (RawOver (M.palettePlus n B.s)) ⥤ Obj D}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {F' : Obj (RawOver (M'.palettePlus n B'.s)) ⥤ Obj D}
    [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
    [PreservesColimitsOfShape (Cut ℝ) F]
    (f : Motion M M' n B B' F F' r) (refine : Refinable J f) :
    SharpChart (window_live _ p i d) (window_live _ p i e) f closure J
      (M.windowActs n B i) (M'.windowActs n B' i) h :=
  obj_lines _ _ h _ _ f fun t =>
    chart_proof h (stretch f (Obj.eval t)) (refine.map _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two
