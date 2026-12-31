module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Tavern
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Chart.Lines
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Currency.Circulation

/-!
# Ink route
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.instCategoryObj
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

open SSP DG.Brand Vat
open scoped Ac

variable {X Y Z : x.Spool} {X' Y' Z' : y.Spool}

variable {b : U.Branch V} {H : Galley.Flight z w b g}
variable {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D} (W : Wake H A B η)

open Probe Filter
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable {a : Aperture z F d} {a' : Aperture w F d}
variable (R : Antenna H a a') (m : S.Move)


def way (i : DyeIndex) (v : z.Y F L) (c : Cover g X X') :=
  vertex ((a.lamp A m).ob (A.cell v X)) ((turret p d).bond i) *
    vertex (A.cell v X) (R.tag W m) *
    push (a'.lamp B m) (surf W v c)


private lemma pierce (i : DyeIndex) {X Y : x.C.Obj} {w : Brand x.C.Obj}
    (h : w.Fits X Y) :
    push (bell p i) (push (plain p) w) * vertex Y ((guild p).bond i) =
      vertex X ((guild p).bond i) * push g.pour w := by
  let f := (guildFits p i).adjust rfl (((guild p).η).eta_comp)
  rw [← push_comp]
  exact naturality f h

variable [WakeLaw] [S.Pulls] [U.CI] [V.CI] {W R m}

omit [Serre.Available] [WakeLaw] [S.Pulls] [Db.Law] in
private theorem vh {K : DG.Shape} {C : DGCat.{0}} (i : K.Obj) {x y : Diag K C} (e : x ≅ y) :
    (vertexIso i e).hom = atV e.hom i := rfl

private lemma handoff (l : a.Inked A m) (l' : a'.Inked B m) (r : R.Ready W m)
    (v) (c : Cover g X X') {t e} (s : a.Sees v t) (he : R.Certified W v t e) :
    push g.pour (trail (a.ink A m v X t)) *
      (vertex (corner d t.level) (vertex (A.cell v X) (R.tag W m)) *
        vertex (corner d t.level) (push (a'.lamp B m) (surf W v c))) =
      sig (c.zip e).step * trail (a'.ink B m (W.echo v) X' t) := by
  have := W.iso v c
  have ha := l.iso v X t s
  have hb := l'.iso _ X' t ((R.sees W v t).mp s)
  rw [← r.fits.sig_iso, trail_eq, trail_eq, surf, trail_eq,
    push, ← sig_map, ← sig_vertex, ← sig_vertex,
    push, ← sig_map, ← sig_vertex,
    ← sig_trans, ← sig_trans, ← sig_trans]
  refine congrArg sig (Iso.ext ?_)
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
  rw [vh,vh,vh,CategoryTheory.Functor.mapIso_hom]
  erw [asIso_hom, asIso_hom, asIso_hom]
  exact r.ink v c s he

omit [WakeLaw] [S.Pulls] [U.CI] [V.CI] [Fintype σ] in
private lemma door (i) (D : (turret p d).A.Obj) (t) :
    vertex t (vertex D ((turret p d).bond i)) =
      vertex (D.ob t) ((guild p).bond i) := by
  change vertex t (vertex D (high _ ((guild p).bond i))) = _
  rw [vertex_high, vertex_pre]

lemma doorway (l : a.Inked A m) (l' : a'.Inked B m) (r : R.Ready W m)
    (i) (v) (c : Cover g X X') {t e} (s : a.Sees v t) (he : R.Certified W v t e) :
    push (bell p i) (well p a A m v X t) *
      vertex (corner d t.level) (way p W R m i v c) =
      byway p i (c.zip e) * trail (a'.ink B m (W.echo v) X' t) := by
  rw [well,way,map_mul,map_mul,map_mul,door]
  rw [mul_assoc,mul_assoc,← mul_assoc (push (bell p i) (push _ _)),
    pierce p i (trail_fits _ (l.iso v X t s)),
    mul_assoc _ (push g.pour _), handoff l l' r v c s he]
  simp only [byway,mul_assoc]
  rfl

lemma way_fits (r : R.Ready W m) (i) (v) (c : Cover g X X') :
    Fits (way p W R m i v c)
      (((turret p d).u i).ob ((turret p d).j.ob ((a.lamp A m).ob (A.cell v X))))
      ((a'.lamp B m).ob (B.cell (W.echo v) X')) := by
  have h := Chart.fits p d i
  rw [Currency.tur_d, DGCat.Obj.eta_comp] at h
  exact ((h.vertex _).trans (r.fits.vertex (A.cell v X))).trans ((surf_fits W v c).push _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
