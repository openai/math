module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WidenGrowth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarCore.FrameFamily
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Widen.Triangle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descent

/-!
# Widening
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

universe u
open Twist Port Filter
open scoped List
attribute [local instance] Abelian.hasFiniteBiproducts

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

variable {w : Port S I ι}

namespace Sprout
variable {s : Sprout S}

variable (s) in
abbrev spot (k : I ↪ A) (j : J) : WideTwist P Seam (0 : I → ℝ) ⥤ C j :=
  s.X.wide (AxBlock.of k) ⋙ (RawOver.forget _ ⋙ S.F.eval j)

lemma onNull {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I : Type} [Finite I] {S : Seed L M hr C}
    (s : Sprout S) (k : I ↪ A) (j : J) : OnNull (s.spot k j) := by
  refine ⟨mass r,fun {D} d n => ?_⟩
  have g : D.Green := ⟨n,n.wide_iff.mp d⟩
  refine (len_iso ?_).trans (S.data.volume k j g)
  let z := asIso (s.e.rawApp (g.on k hr).good)
  exact (S.F.eval j).mapIso z

namespace Alive

lemma compact {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C}
    {s : Sprout S} (h : s.Alive) (w : Port S I ι) :
    IsProjectiveFrame 0 0 CompactRule (s.full w) :=
  (h w).weaken_rules (fun _ _ _ => Or.inl)

variable (h : s.Alive)
include h

lemma spot_frame (k : I ↪ A) (j : J) :
    IsProjectiveFrame 0 0 CompactRule (s.spot k j) := by
  let w := single S k
  have p := s.X.projFrame_of_family w.b w.block
    (GeoMap.preservesCompactRule _ (PreservesSite.const P _)) (h.compact w) ()
  exact p.map (RawOver.forget _ ⋙ S.F.eval j)

lemma point (k : I ↪ A) (j : J) :
    ∃ X, IsFrame 0 0 FrameRule X ∧ Calculates (s.spot k j ⋙ FMAb (C j)) X :=
  let f := h.spot_frame k j
  let ⟨X,t,u⟩ := f.realize (FMAb (C j))
  ⟨X,Finish.upgrade t (robust _ f (s.onNull k j) u (Classical.arbitrary _)),u⟩

lemma test (w : Port S I ι) (x) (j) :
    ∃ X, IsFrame 0 0 FrameRule X ∧ Calculates (s.full w ⋙ w.scan x j) X := by
  obtain ⟨X,t,u⟩ := h.point (w.k x) j
  let f := GeoMap.eval P Seam w.u x
  have p := t.precomp_zero f (GeoMap.preservesApart_eval ..)
    (f.preservesFrameRule (PreservesSite.eval ..))
  exact ⟨_,p,p.calculates.of_iso
    (Functor.isoWhiskerLeft (f.wides f.scale_zero) u.iso.some)⟩

lemma family (w : Port S I ι) :
    IsProjectiveFrame 0 0 w.bonus.Rule (s.full w) := by
  obtain ⟨X,t,u⟩ := (h w).exists_calculates
  have z : IsFrame 0 0 CompactRule X := t.weaken_rules (fun _ _ _ => Or.inl)
  refine u.isProjectiveFrame { z with
    pair := fun l => l.elim z.frame_rule_pair (fun b => t.pair (.inr b))
    guard := ?_ }
  intro a b g l
  rcases l with l | l
  · refine u.test_guard (z.frame_rule_pair l).ge
      (fun p : ι × J => w.scan p.1 p.2)
      (fun _ _ _ q => w.scan_zero (fun x j => q (x,j))) (fun p => ?_)
    obtain ⟨_,f,y⟩ := h.test w p.1 p.2
    exact ⟨_,y,f.guard l⟩
  · exact t.guard (.inr l)

lemma good : s.X.GoodFrame :=
  s.X.goodFrame_of_family (fun u => PreservesSite.const P u) (fun b k =>
    (h.family (basic S b k)).weaken_rules (fun _ _ _ => Or.inl))

omit h in
lemma bonus_const {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C}
    (w : Port S I ι) :
    (GeoMap.const P Seam w.u).PreservesRules (I:=I) S.B.Rule w.bonus.Rule := by
  have e := PreservesSite.const P w.u
  intro a b g l
  rcases l with l|l
  · exact Or.inl (l.map _ e)
  apply Or.inr
  cases l with
  | covers i x y =>
    simp only [GeoMap.cut_eq,GeoMap.cut_unary,GeoMap.cut_seam]
    exact .covers i (e.edge x) (fun _ => y)
  | side i x y =>
    simp only [GeoMap.cut_eq,GeoMap.cut_unary,GeoMap.cut_seam]
    exact .side i (e.edge x) (fun _ => y)

lemma bonus (k : AxBlock A I) :
    IsProjectiveFrame 0 0 S.B.Rule (s.X.wide k) :=
  let w := single S k.k
  s.X.projFrame_of_family w.b (fun _ => k) (bonus_const w)
    (s.X.family_enlarge _ _ (h.family w)) ()

end Alive
end Sprout

variable (S) in
theorem Seed.widen :
    ∃ X : Scalar (WideLayout A Seam hr) L M,
      Nonempty ((X.restrict (wideNull_le_wide hr)).Eqv S.W) ∧
      X.GoodFrame ∧
      ∀ {I : Type} [Finite I] (k : AxBlock A I), IsProjectiveFrame 0 0 S.B.Rule (X.wide k) :=
  let ⟨s,h⟩ := S.sprout
  ⟨s.X,⟨s.e⟩,h.good,fun k => h.bonus k⟩

end Widen
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
