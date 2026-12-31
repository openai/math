module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Exhibit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Align
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Square

/-! Moving sensors, given common pencil readings on sparse generators. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Probe _root_.Filter

open scoped Ac

private theorem cancel_pair {C D : Type} [Category* C] [Category* D]
    (F : C ⥤ D) {X X' : C} (i : X ≅ X') {Z : D} (j : F.obj X ≅ Z) :
    (F.mapIso i).hom ≫ (F.mapIso i.symm ≪≫ j).hom = j.hom :=
  (F.mapIso i).hom_inv_id_assoc _

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
  {L : Lab ι} {s : Lab.Stencil σ ι}
  {H : Heart} {G : Graph} {R : Roll G (Line ℚ d) H.C} {v : G.Obj}
  {ok : Line ℚ d → Prop} {k : ∀ t, Sb (R.obj v t)}
  {A : Scene L} {c : Seal.Mode} {f : G.Map A.seed}
  {Z} {u : ((A.gen c).pre f).obj v ⟶ Z}
  {D : DGCat.{0}} [Stable D] {p : (ι → ℂ) → Price D.triCat}
  {r a b h : ℝ}

theorem Exhibits.follow [CanvasLaw]
    (e : Exhibits (H := H) L s (A.sec c).P.price r ((A.gen c).pre f) R v u ok k)
    (ready : A.Ready) (res : (A.gen c).Resolves f) (covers : s.Covers L)
    (high : R.High) (hi : ∀ᶠ t in probeHigh d, ok t)
    {F : (A.sec c).C ⟶ D}
    (showF : ∀ ⦃z⦄, z ∈ L.tube → F.Shows ((A.sec c).P.price z) (p z) h)
    {Y : Mint H} (m : Y.Good a)
    {j : Light D Y.metal d} (sh : Light.Shines j L s p b)
    (y : Light.Frame j (R.post Y.up) (((A.gen c).pre f).post F.h))
    {X' Z' : D.Obj} {u' : X' ⟶ Z'}
    {peg : F.h.obj (((A.gen c).pre f).obj v) ≅ X'}
    (tgt : ∀ᶠ t in probeHigh d, ∀ l, Reads Y ((j.trace t).map u') (k t)
      ((j.trace t).mapIso peg.symm ≪≫ y.iso v t l)) :
    Align (F.h.map u) u' peg := by
  obtain ⟨i,shi,x,src⟩ := e m
  have pos : (Y.metal.portrait d).Positive (R.post Y.up) :=
    ⟨high,fun _ => (Y.lift _).2⟩
  obtain ⟨sq⟩ := ready.sparseSquare m.metal res (Iso.refl _) pos x y covers shi (sh.comp showF)
  refine matchLight sh m.metal covers ?_
  filter_upwards [high v,hi,tgt] with t l good read
  have line : Reads Y ((j.trace t).map (F.h.map u)) (k t) (y.iso v t l) := by
    refine Align.tr (Align.nat u (sq.line t)) (src t l good) ?_
    refine Eq.trans ?_ (sq.line_sq v t l).symm
    exact ((congrArg (· ≫ (y.iso v t l).hom) ((j.trace t).map_id _)).trans
      (Category.id_comp _)).symm
  refine ⟨line.pours m, Align.cmp line (read l) ?_⟩
  exact cancel_pair (j.trace t) peg _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
