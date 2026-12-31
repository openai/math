module

public import OAI.AlgebraicGeometry.Langlands.Betti.L.Lantern
public import OAI.AlgebraicGeometry.Langlands.Betti.Z.Data
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geometry
public import OAI.NumberTheory.Langlands.AG.Cartier
public import OAI.NumberTheory.Langlands.AG.QIdeal.Span
import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.StampOps
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.AG.Reduced
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Ground

/-!
# Stamp chart geometry

On any point chart get generators for the stamp line from generators
of the point ideal. The stamp is regular because its good locus is dense.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.L

open NumberTheory.Langlands

open EtaleTheory _root_.CategoryTheory AG Space
variable {X Y : Over (spec ℂ)}
open HTheory

variable {d : ℕ}

structure Stem (t : Lantern Y) (v : t.Shade) (q : Y ⟶ X) (o : An X) : Prop where
  off : ∃ (U : Over (spec ℂ)) (j : U ⟶ Y), OpenImm j.left ∧ OpenImm (j ≫ q).left ∧
    Set.range (An.map j) = {y | An.map q y ≠ o} ∧
    Set.range (An.map (j ≫ q)) = {x | x ≠ o} ∧
    ∃ e : (t.lower j).Eye, ∀ x, (t.lower j).image (t.narrow j v) e.s x = 1

structure Bud (t : Lantern Y) (v : t.Shade) (q : Y ⟶ X) (s : Set (An X))
    (z : An X → Fin d → ℂ) : Prop where
  core : ∃ (U : Over (spec ℂ)) (j : U ⟶ Y), OpenImm j.left ∧
    Set.range (An.map j) = (An.map q) ⁻¹' s ∧
    ∃ b : (t.lower j).Bulb d, ∀ i x,
      (t.lower j).image (t.narrow j v) (b.s i) x = z (An.map (j ≫ q) x) i

lemma reach {Z W : Over (spec ℂ)} {j : W ⟶ Y} {k : W ⟶ Z} {q : Y ⟶ X} {f : Z ⟶ X}
    (sq : IsPullback j.left k.left q.left f.left) :
    Set.range (An.map j) = An.map q ⁻¹' Set.range (An.map f) := by
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨An.map k w, An.ext (sq.w_app _).symm⟩
  · rintro ⟨z, h⟩
    obtain ⟨a, ha, -⟩ := sq.exists_app y.val z.val (congrArg An.val h.symm)
    exact ⟨⟨a, by rw [← Over.w j, comp_app, ha, y.over]⟩, An.ext ha⟩

def lamp (Y : Over (spec ℂ)) (a : QIdeal.Stamp Y.left) : Lantern Y := ⟨a.L⟩

namespace Seed
open QIdeal

variable {a : Stamp Y.left}

lemma sprout (ha : a.Regular) (u : Fin d → (QC.unit Y.left).Sec)
    (he : span u = a.ideal) :
    ∃ b : (lamp Y a).Bulb d, ∀ i (x : An Y),
      (lamp Y a).image a.e (b.s i) x = (u i).eval x.val := by
  obtain ⟨g, hg⟩ := ha.factor (QC.freeLift u) he.le
  have h := ha.detect g (hg.symm ▸ he)
  refine ⟨⟨fun i => QC.Sec.map g (QC.freeGen _ i), ?_⟩, ?_⟩
  · intro x
    by_contra! w
    have v : g.appL x.val = 0 := (QC.freeBasis _ _).ext w
    let : IsLocalRing complexTest := inferInstanceAs (IsLocalRing ℂ)
    obtain ⟨e⟩ := QC.Line.Frame.nonempty a.L x.val
    obtain ⟨m, hm⟩ := h x.val e.vec
    have e0 : e.vec = 0 := hm.symm.trans (DFunLike.congr_fun v m)
    exact (one_ne_zero (α := ℂ)) (e.coeff_vec.symm.trans (by rw [e0]; exact e.coeff_zero))
  · intro i x
    exact (congrArg (fun f => f.app x.val ((QC.freeGen _ i).eval x.val)) hg).trans
      (QC.freeLift_app ..)

lemma naked (ha : a.ideal = ⊤) :
    ∃ e : (lamp Y a).Eye, ∀ x, (lamp Y a).image a.e e.s x = 1 := by
  let h : (Stamp.one Y.left).Regular := Stamp.regular_one
  have w := ha.trans Stamp.ideal_one.symm
  let s := QC.Sec.ofHom (h.iso w).inv
  have hs {A} (x : Y.left A) : a.e.app x (s.eval x) = (1:A) :=
    congrArg (fun f => f.app x (1:A)) (h.iso_inv w)
  exact ⟨⟨s, fun x => QC.Line.IsFrame.of_pair (a.e.appL x) (hs x)⟩, fun _ => hs _⟩

variable (G : Geometry ℂ) {x : basePt ℂ ⟶ X} {q : Y ⟶ X} {I : QIdeal X.left}
variable (P : Z.PointChart d x q I a)
include P

lemma apart : ∃ (U : Over (spec ℂ)) (j : U ⟶ Y) (f : U ⟶ X),
    OpenImm j.left ∧ OpenImm f.left ∧ IsPullback j.left (𝟙 _) q.left f.left ∧ j ≫ q = f ∧
      Set.range (ptMap f.left) = I.good ∧ Set.range (ptMap j.left) = a.ideal.good := by
  let U := Over.mk ((X.left.onSet I.good).ι ≫ X.hom)
  let f : U ⟶ X := Over.homMk _ rfl
  have e : Set.range (ptMap f.left) = I.good := range_ptMap_onSet _
  have hf : OpenImm f.left := openImm_onSet I.isOpen_good
  obtain ⟨j, h⟩ := P.iso.over_square _ e.subset
  have w := h.w.trans (Category.id_comp _)
  refine ⟨U, Over.homMk j (by rw [← Over.w q, ← Category.assoc, w, Over.w]), f,
    hf.base h.flip, hf, h, Over.OverMorphism.ext w, e, ?_⟩
  change Set.range (ptMap j) = _
  rw [P.ideal, good_pull, h.range_ptMap, e]

include G

lemma ideal_eq : I = ptIdeal x := P.defines.unique (G.point_defines P.cspX.toSP x)

lemma dense : Dense a.ideal.good := by
  have := (G.integral P.cspU P.dimU).irreducible
  obtain ⟨U, j, f, -, -, -, -, ef, ej⟩ := apart P
  have hf : (Set.range (ptMap f.left)).Nonempty := by
    rw [ef, ideal_eq G P]
    exact G.point_good P.cspX P.pos P.dimX x
  obtain ⟨_, b, _⟩ := hf
  exact a.ideal.isOpen_good.dense (ej ▸ ⟨_, b, rfl⟩)

lemma good (z : An X) :
    z.pt ∈ I.good ↔ z ≠ (An.pointEquiv X).symm x := by
  let y := An.pointEquiv X z
  have hz : z.pt ∈ (ptIdeal y).vanishing := by
    rw [← (G.point_defines P.cspX.toSP y).pt_range]
    exact ⟨point (𝟙 complexTest) An.origin, by
      change point ((ofPoint z.val).app _) _ = _
      rw [ofPoint_id]
      rfl⟩
  rw [ideal_eq G P]
  constructor
  · intro h e
    have w : y = x := (congrArg (An.pointEquiv X) e).trans ((An.pointEquiv X).apply_symm_apply x)
    exact h (w ▸ hz)
  · intro ne
    have ny : y ≠ x := fun w => ne (by rw [← w]; exact ((An.pointEquiv X).symm_apply_apply z).symm)
    exact Set.disjoint_left.mp (G.point_disjoint P.cspX.toSP ny) hz

theorem stem : Stem (lamp Y a) a.e q ((An.pointEquiv X).symm x) := by
  obtain ⟨U, j, f, hj, hf, sq, w, ef, ej⟩ := apart P
  have rf : Set.range (An.map f) = {z | z ≠ (An.pointEquiv X).symm x} := by
    rw [An.range_map_open hf, ef]
    exact Set.ext (good G P)
  obtain ⟨e, he⟩ := naked (Y := U) (a := a.pull j.left) ((pull_eq_top _).mpr ej.subset)
  refine ⟨U, j, hj, w.symm ▸ hf, ?_, w.symm ▸ rf, e, he⟩
  rw [reach (k := 𝟙 U) (f := f) (q := q) sq, rf]
  rfl

variable [CartierAPI]

lemma regular {U : Over (spec ℂ)} {j : U ⟶ Y} (hj : OpenImm j.left) :
    (a.pull j.left).Regular := by
  have : IsScheme Y.left := P.cspU.proper.finiteType.locallyFiniteType.representable.here
  have := hj.scheme
  apply Stamp.regular_of_dense _ (hj.reduced (G.integral P.cspU P.dimU).reduced)
  rw [Stamp.ideal_pull, good_pull]
  exact (dense G P).preimage hj.pt.isOpenMap

theorem bud {W : Over (spec ℂ)} (f : W ⟶ X) (hf : OpenImm f.left)
    (u : Fin d → (QC.unit W.left).Sec) (gen : span u = I.pull f.left)
    (z : An X → Fin d → ℂ) (uz : ∀ i p, (u i).eval p.val = z (An.map f p) i) :
    Bud (lamp Y a) a.e q (Set.range (An.map f)) z := by
  have ee : pb.fst q.left f.left ≫ Y.hom = pb.snd q.left f.left ≫ W.hom := by
    rw [← Over.w q, ← Category.assoc, pb.condition, Category.assoc, Over.w]
  obtain ⟨U, j, k, sq⟩ : ∃ (U : Over (spec ℂ)) (j : U ⟶ Y) (k : U ⟶ W),
      IsPullback j.left k.left q.left f.left :=
    ⟨Over.mk (_ ≫ W.hom), Over.homMk _ ee, Over.homMk _ rfl, pb.isPullback ..⟩
  have hj := hf.base sq.flip
  have he : (span u).pull k.left = (a.pull j.left).ideal := by
    rw [gen, Stamp.ideal_pull, P.ideal, ← QIdeal.pull_comp, ← QIdeal.pull_comp, sq.w]
  obtain ⟨b, hb⟩ := sprout (regular G P hj) (fun i => (u i).pull k.left) he
  refine ⟨U, j, hj, reach sq, b, fun i p => (hb i p).trans ?_⟩
  rw [show j ≫ q = k ≫ f from Over.OverMorphism.ext sq.w]
  exact uz i (An.map k p)

end Seed
end OAI.AlgebraicGeometry.Langlands.Betti.L
