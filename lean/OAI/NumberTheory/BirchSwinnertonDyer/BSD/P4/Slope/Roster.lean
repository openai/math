module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Parade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint.Paint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TunnelUnit

/-!
# Putting the marks back

A roster is a path on inks. Its marked track is the path of
marked complexes. In positive degree the cohomology is a quotient
of that for the V-panorama. In degree zero it embeds in the sum of
bases.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped BSD.P4.Rect.BottomWeight

namespace BSD.P4.Slope
open SharedCat Rect P3.Stars

variable {n : ℕ} {K : Ridge n} {p : Cfg} {C : Type*} [Category* C] [Abelian C]
variable {r : Rate p}
open Canvas Category

structure Roster (n : ℕ) (p : Cfg) (M : Type) (C : Type*) [Category* C] [Abelian C] where
  axes : Zig n → Set ℝ
  le {i j} (a : i ⟶ j) : axes j ⊆ axes i
  paint i : Paint p M (axes i) C
  move {i j} (a : i ⟶ j) : (paint i).ink ⟶ (paint j).ink
  clear i : Clear (axes (.left i)) (move (.back i))

namespace Roster

variable {M : Type} (R : Roster n p M C)

abbrev paper : Track n C :=
  ⟨fun i => (R.paint i).ink.paper, fun a => (R.move a).app .base⟩

structure Drill (K : Ridge n) (r : Rate p) : Prop where
  sub i : (K.list i : Set ℝ) ⊆ R.axes i
  ready i : Ready (R.paint i).ink r (R.axes i)

@[instance_reducible]
def parade (e : R.Drill K r) : Parade K C r where
  raw := ⟨fun i => (R.paint i).ink.pigment .main, fun a => (R.move a).pigment .main⟩
  strong i := ((e.ready i).stable .main).toStrong
  stable i := ((e.ready i).stable .main).mono (e.sub i)
  iso i j h := R.clear i (.hue .main j) ((Finset.coe_subset.mpr h).trans (e.sub _))

open FaceBig

private abbrev tint {i j} (a : i ⟶ j) : (R.paint i).V ⟶ (R.paint j).V :=
  ((R.paint i).valid .main).vhom ((R.paint j).valid .main) ((R.move a).pigment .main)

private def plain : Track n (VC (PIP C)) :=
  ⟨fun i => co (R.axes i) (R.paint i).V, fun a =>
    FaceBig.res _ (R.le a) ≫ (FaceBig.functor _).map (R.tint a)⟩

private lemma res_sq [HasProducts.{0} C]
    {s t u v : Set ℝ} (a : t ⊆ s) (b : v ⊆ u) (x : u ⊆ s) (y : v ⊆ t)
    {X Y : Finset ℝ ⥤ C} (f : X ⟶ Y) :
    (res X a ≫ (FaceBig.functor _).map f) ≫ res Y y =
    res X x ≫ res X b ≫ (FaceBig.functor _).map f := by
  rw [assoc, res_naturality, ← assoc, res_trans, ← assoc, res_trans]

variable {m : ℤ} {d : ℕ}

private lemma plain_van (w : K.Long m) (e : R.Drill K r)
    (h : Snow d m (R.parade e).V) :
    Van d (H R.plain m) := by
  let f : R.plain ⟶ (R.parade e).V.route :=
    ⟨fun i => res _ (e.sub i),
      fun a => res_sq (R.le a) (Finset.coe_subset.mpr (K.le a)) (e.sub _) (e.sub _) (R.tint a)⟩
  exact (h m le_rfl).pull (onH f m) (fun i =>
    (quasiIsoAt_iff_isIso_homologyMap ..).mp ((R.paint i).res_quasi _ _
      (large_finset _ (by have := w i; omega))))

variable [Finite M]

@[instance_reducible]
def marked : Track n (VC (PIP C)) :=
  ⟨fun i => (R.paint i).chain, fun a => (R.paint _).map _ (R.move a) (R.le a)⟩

private abbrev label (i) := (R.paint i).sketch.marked (R.axes i)

private lemma incl_square {i j} (a : i ⟶ j) :
    (R.label i).incl ≫ R.marked.map a = R.plain.map a ≫ (R.label j).incl :=
  (((R.paint i).traceOver (R.paint j) (Tunnel.id C) (R.move a)).chain_incl (R.le a)).trans
    (congrArg (· ≫ (R.label j).incl) (FaceBig.over_id (R.le a) (R.tint a)))

open _root_.HomologicalComplex HomologicalComplex

omit [Finite M] in
private lemma incl_epi (X : Marked C) (hm : 0 < m) :
    Epi (homologyMap X.incl m) := by
  rcases (show m = 1 ∨ 1 < m by omega) with rfl|h
  · infer_instance
  · have := X.incl_quasi m h
    infer_instance

private lemma marked_pos (hm : 0 < m)
    (b : Back (H R.marked m)) (v : Van d (H R.plain m)) :
    Van d (H R.marked m) :=
  let f : R.plain ⟶ R.marked :=
    ⟨fun i => (R.label i).incl, fun a => (R.incl_square a).symm⟩
  v.of_epi b (onH f m) (fun i => incl_epi (R.label i) hm)

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable (C M) in
private def copies : C ⥤ C where
  obj X := ⨁ (fun _ : M => X)
  map f := biproduct.map (fun _ => f)
  map_id X := biproduct.hom_ext' _ _ (fun i => by simp)
  map_comp f g := biproduct.hom_ext' _ _ (fun i => by simp)

private instance : (copies C M).PreservesZeroMorphisms where
  map_zero _ _ := biproduct.hom_ext' _ _ (fun i => by simp [copies])

private lemma slot_nat {i j} (a : i ⟶ j) (l : M) :
    (R.paint i).sketch.slot l ≫ Marked.base (X := R.label i) (Y := R.label j) (R.marked.map a) =
      PIP.const.map (R.paper.map a) ≫ (R.paint j).sketch.slot l := by
  refine (((R.paint i).traceOver (R.paint j) (Tunnel.id C) (R.move a)).chain_slot (R.le a) l).trans ?_
  congr 1
  dsimp only [Paint.traceOver]
  erw [Tunnel.id_basePIP, SqIso.id_app, Iso.refl_hom, id_comp]

private lemma sheet_eq {i j} (a : i ⟶ j) :
    Marked.base (X := R.label i) (Y := R.label j) (R.marked.map a) =
      (copies (PIP C) M).map (PIP.const.map (R.paper.map a)) :=
  biproduct.hom_ext' _ _ (fun l => (R.slot_nat a l).trans
    (biproduct.ι_map (fun _ : M => PIP.const.map (R.paper.map a)) l).symm)

private lemma marked_zero (b : Back (H R.marked 0)) (v : Van d R.paper) :
    Van d (H R.marked 0) := by
  let f : H R.marked 0 ⟶ (R.paper.post PIP.const).post (copies _ M) :=
    ⟨fun i => (R.label i).reveal, fun {i j} a =>
      (Marked.reveal_nat (X := R.label i) (Y := R.label j) (R.marked.map a)).trans
        (congrArg ((R.label i).reveal ≫ ·) (R.sheet_eq a))⟩
  exact ((v.post PIP.const).post (copies _ M)).of_mono b f
    (fun i => inferInstanceAs (Mono (R.label i).reveal))

theorem roster (hm : 0 ≤ m) (w : K.Long m) (e : R.Drill K r)
    (v : Van d R.paper) (s : Snow d m (R.parade e).V) :
    Van d (H R.marked m) := by
  have b : Back (H R.marked m) := by
    intro i
    have g : Large (R.axes (.left i)) m :=
      ⟨_, e.sub (.left i), by have := w (.left i); omega⟩
    exact (quasiIsoAt_iff_isIso_homologyMap ..).mp
      ((R.paint _).quasi_map _ _ (R.clear i) (R.le (.back i)) m g)
  rcases hm.eq_or_lt with h | h
  · subst m
    exact R.marked_zero b v
  exact R.marked_pos h b (R.plain_van w e s)

end Roster
end BSD.P4.Slope

end OAI.NumberTheory.BirchSwinnertonDyer
