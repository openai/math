module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Normalize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Glass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TwistShow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Voyage
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Law.Size

@[expose] public section

noncomputable section

open OAI.CategoryTheory.Langlands

/-!
# Fitting generic direct sums of shifted flags
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith Filter
open scoped Ac _root_.Topology NNReal

open Clips

variable {R : Arith} [Compatible R] {W : Set R.Place} {N : Type} {r : ℝ}
  {q : Price (R.boundCat W) (RayStar N)} {p : Price (library W) (RayStar N)}

/-- add flag -/
abbrev clad (W : Set R.Place) (x : R.Bundle) (F : Badge x) : library W := ⟨x,F⟩

section
variable {I : Type} [Finite I] {x : I → R.B}
  (P : BiproData x) (F : ∀ i, Badge (x i))

variable (W) in
def rail (U : Badge P.obj) :
    BiproData (fun i => clad W (x i) (F i)) where
  obj := clad W P.obj U
  incl i := (R.bound W).incl.map (P.incl i)
  proj i := (R.bound W).incl.map (P.proj i)
  diag := ((R.bound W).incl.mapBipro P).diag
  off := ((R.bound W).incl.mapBipro P).off
  ext_out {Y} := @BiproData.ext_out _ _ _ ((R.bound W).incl.mapBipro P) Y.1

def varnish (r : ℝ) (s : I → ℝ) : Badge P.obj :=
  glass P fun i => (F i).addConst (s i / r)

theorem varnish_zero (r : ℝ) : varnish P F r 0 = glass P F := by simp [varnish]

variable [SingAPI R.G]

theorem rail_fits [SlideHN R] (hp : Librarian r q p) (hr : 0 < r)
    {v} (hv : Suitable W v) (hx : ∀ i, Good (clad W (x i) (F i))) (s : I → ℝ) :
    Fits p Good (rail W P F (varnish P F r s)) s := by
  have ho : Good (clad W P.obj (varnish P F r s)) :=
    ⟨(glass_slopes P).mpr (fun i => (hx i).1),
      modelable_glass P _ fun i => (hx i).2.addConst hv _⟩
  refine ⟨hx,ho,fun i => ?_,fun i => ?_⟩
  · apply le_trans (hp.size_le hr.le (hx i) ho (t := -(s i / r)) ?_)
    · apply le_of_eq; congr 1; field_simp
    rw [accent_one, accent_one]
    change (R.gen.map (P.incl i)).ScoreCost (F i) (varnish P F r s) _
    have e : (R.gen.map (P.incl i)).ScoreCost ((F i).addConst (s i/r)) (varnish P F r s) 0 :=
      glass_incl P (fun j => (F j).addConst (s j/r)) i
    rw [← Score.addConst_zero (varnish ..), Mor.scoreCost_addConst_iff] at e
    simpa using e
  · apply le_trans (hp.size_le hr.le ho (hx i) (t := s i / r) ?_)
    · apply le_of_eq; congr 1; field_simp
    rw [accent_one, accent_one]
    change (R.gen.map (P.proj i)).ScoreCost (varnish P F r s) (F i) _
    have e : (R.gen.map (P.proj i)).ScoreCost (varnish P F r s) ((F i).addConst (s i/r)) 0 :=
      glass_proj P (fun j => (F j).addConst (s j/r)) i
    rw [← Score.addConst_zero (varnish ..), Mor.scoreCost_addConst_iff] at e
    simpa using e

omit [SingAPI R.G] in
private theorem follow {C : Ac.{0}} {y : I → C} (P Q : BiproData y) (i) :
    P.incl i ≫ₐ (carry P Q).hom = Q.incl i := by
  change P.incl i ≫ₐ P.iso.hom ≫ₐ Q.iso.inv = _
  rw [← Mor.seq_assoc, P.incl_iso_hom, Q.incl_iso_inv]

omit [SingAPI R.G] in
/-- Underlying bounded iso is identity if only the total flag changes. -/
theorem carry_rail (U V : Badge P.obj) :
    (album W).strip (carry (rail W P F U) (rail W P F V)).hom =
      @aid (R.boundCat W) P.obj := by
  refine ((R.bound W).incl.mapBipro P).ext_out fun i => ?_
  erw [Mor.seq_aid]
  exact follow (rail W P F U) (rail W P F V) i

end

/-! `switch` in `Clips.boosted_eq` preserves the underlying bounded morphism. -/

variable {A B : Bank} {x : A.Cells R.B} {y : B.Cells R.B}
  (P : Piles A x) (Q : Piles B y)
  (F : ∀ i j, Badge (x i j)) (G : ∀ i j, Badge (y i j))
  (U U' : ∀ i, Badge (P.wire i)) (V V' : ∀ i, Badge (Q.wire i))

variable (W) in
abbrev truss : Piles A (fun i j => clad W (x i j) (F i j)) :=
  fun i => rail W (P i) (F i) (U i)

local notation "X" => truss W P F U
local notation "X'" => truss W P F U'
local notation "Y" => truss W Q G V
local notation "Y'" => truss W Q G V'
local notation "forget" => Skin.unmask (album W)

private theorem across (t) :
    forget (Piles.ports X t) (Piles.ports X' t) (Piles.iso X X').hom =
      aid ((A.ports («X» := R.boundCat W) P.wire t).obj) := by
  let j : ∀ i, Mor ((X i).obj) ((X' i).obj) := fun i => (carry (X i) (X' i)).hom
  change forget (Piles.ports X t) (Piles.ports X' t) (A.shape.map j) = _
  apply Eq.trans ((album W).unmask_map A.shape j)
  let w : A.pos → R.boundCat W := P.wire
  exact (congrArg (A.shape.map («X» := w) («Y» := w))
    (show (fun i => (album W).strip (j i)) = (fun i => aid (w i)) from
      funext fun i => carry_rail (P i) (F i) (U i) (U' i))).trans (A.shape.map_aid w)

theorem switch_truss {L : Type} (f : L → Mor (Piles.obj X) (Piles.obj Y))
    (i : L) (t u) :
    forget (Piles.ports X' t) (Piles.ports Y' u) (switch X Y X' Y' f i) =
      forget (Piles.ports X t) (Piles.ports Y u) (f i) := by
  erw [switch,
    (album W).unmask_seq (Piles.ports X' t) (Piles.ports X t) (Piles.ports Y' u),
    (album W).unmask_seq (Piles.ports X t) (Piles.ports Y u) (Piles.ports Y' u),
    across Q G V V', Mor.seq_aid]
  change forget (Piles.ports X' t) (Piles.ports X t) (Piles.iso X' X).hom ≫ₐ _ = _
  erw [across P F U' U, Mor.aid_seq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

/-!
# Local direct sums and scalars
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith Filter
open scoped Ac _root_.Topology NNReal

open Clips

variable {I : Type}

def skewer {C : Ac.{0}} {x y : I → C} (f : ∀ i, IsoA (x i) (y i))
    (Q : BiproData y) : BiproData x where
  obj := Q.obj
  incl i := (f i).hom ≫ₐ Q.incl i
  proj i := Q.proj i ≫ₐ (f i).inv
  diag i := by rw [Mor.seq_assoc, ← Mor.seq_assoc (Q.incl i), Q.diag]; simp
  off {i j} h := by rw [Mor.seq_assoc, ← Mor.seq_assoc (Q.incl i), Q.off h]; simp
  ext_out h := Q.ext_out fun i => by
    simpa [Mor.seq_assoc] using congrArg ((f i).inv ≫ₐ ·) (h i)

variable {R : Arith} {W : Set R.Place} [SlopeTensor R] [∀ v : W, v.val.Central]
  {N : Type} {q : System W N} {r : ℝ}
  (v : W)

/-- Local lattice biproduct in terms of the summand maps and bounds.
The s here is in lattice units (not scaled by r). -/
structure Lit {x : I → v.val.L} (Q : BiproData x) (s : I → ℝ) : Prop where
  bounded : Bundle.BoundedSlopes Q.obj
  incl : ∀ i, v.val.HasBound (Q.incl i) (-s i)
  proj : ∀ i, v.val.HasBound (Q.proj i) (s i)

theorem Lit.fits {x : I → v.val.L} {Q : BiproData x} {s : I → ℝ}
    (h : Lit v Q (fun i => s i / r)) (hq : q.Law r)
    (hx : ∀ i, Bundle.BoundedSlopes (x i)) (w) :
    Fits (q.loc v w) Bundle.BoundedSlopes Q s := by
  refine ⟨hx,h.bounded,fun i => ?_,fun i => ?_⟩
  · simpa [mul_div_cancel₀ _ hq.pos.ne'] using hq.size_le v w (hx i) h.bounded (h.incl i) 1 1
  · simpa [mul_div_cancel₀ _ hq.pos.ne'] using hq.size_le v w h.bounded (hx i) (h.proj i) 1 1

variable [Finite I] {x : I → R.B}

omit [SlopeTensor R] in
theorem lit_plain (P : BiproData x) (h : Bundle.BoundedSlopes P.obj) :
    Lit v (v.val.atL.mapBipro P) 0 := by
  refine ⟨h,fun i => ?_,fun i => v.val.hasBound_atL _⟩
  rw [Pi.zero_apply, neg_zero]
  exact v.val.hasBound_atL _

abbrev lamps (x : I → R.B) (s : I → ℝ) : I → R.B :=
  fun i => Bundle.twist (x i) (v.val.twist (s i))

def chandelier {s : I → ℝ} (P : BiproData (lamps v x s)) :
    BiproData (fun i => v.val.atL (x i)) :=
  skewer (fun i => v.val.showingTwist (x i) (Twist.split_path (s i)))
    (v.val.atL.mapBipro P)

omit [SlopeTensor R] in
theorem lit_chandelier [Compatible R] [SlideHN R] (hx : ∀ i, Bundle.BoundedSlopes (x i))
    {s : I → ℝ} (P : BiproData (lamps v x s)) :
    Lit v (chandelier v P) s := by
  refine ⟨(glass_slopes P).mpr (fun i => twist_bounds (hx i) _), fun i => ?_,fun i => ?_⟩
  · simpa only [add_zero] using!
      (v.val.hasBound_showingTwist_hom (x i) (Twist.split_path (s i))).seq
        (v.val.hasBound_atL (P.incl i))
  · simpa only [zero_add] using!
      (v.val.hasBound_atL (P.proj i)).seq
        (v.val.hasBound_showingTwist_inv (x i) (Twist.split_path (s i)))

def glint (t : ℝ) (u : v.val.L) : IsoA u u :=
  v.val.formalBd.imageIso ((tauIso t (v.val.bounded u)).symm)

omit [SlopeTensor R] in
theorem glint_bounds (t) (u) :
    v.val.HasBound (glint v t u).hom t ∧ v.val.HasBound (glint v t u).inv (-t) := by
  constructor
  · refine ⟨aid _, ?_⟩
    rw [AF.map_aid]
    exact (IsoA.inv_hom (tauIso t (v.val.bounded u))).symm
  · refine ⟨aid _, ?_⟩
    rw [AF.map_aid, tauIso_neg]
    exact (IsoA.hom_inv (tauIso t (v.val.bounded u))).symm

def ray (r t : ℝ) : IsoA (tUnit v.val.L) (tUnit v.val.L) :=
  glint v (t/r) _

private theorem both {a b : WithBot ℝ} {t : ℝ}
    (h : 0 ≤ a+b) (ha : a ≤ ↑t) (hb : b ≤ ↑(-t)) :
    a = ↑t ∧ b = ↑(-t) := by
  lift a to ℝ using by rintro rfl; simp at h
  lift b to ℝ using by rintro rfl; simp at h
  norm_cast at *
  constructor <;> linarith

theorem ray_prices (hq : q.Law r) (w) (t : ℝ) :
    (q.loc v w).scalar (ray v r t).hom = ↑t ∧
    (q.loc v w).scalar (ray v r t).inv = ↑(-t) := by
  have p := (hq.loc v w).toLaw
  have k := p.good_unit
  rw [← p.size_scalar 1 1, ← p.size_scalar 1 1]
  obtain ⟨a,b⟩ := glint_bounds v (t/r) (tUnit v.val.L)
  apply both
  · exact le_trans (by rw [IsoA.hom_inv, p.size_scalar, p.unit]) (p.size_seq k k k 1 1 1 _ _)
  · simpa [ray,mul_div_cancel₀ _ hq.pos.ne'] using hq.size_le v w k k a 1 1
  · simpa [ray,mul_div_cancel₀ _ hq.pos.ne'] using hq.size_le v w k k b 1 1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

/-!
# Interpretation of shifted costs in the comparison theorems
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith Clips
open scoped Ac NNReal
open Tensor (Format)

variable {R : Arith} {W : Set R.Place} {A B : Bank} {N L : Type}

private theorem label {C : Ac.{0}} [Tensor C] (S : Skin C)
    {x : A.pos → S.cat} {y : B.pos → S.cat} (t u)
    (a : Mask A x) (b : Mask B y) (f : L → _) (j) :
    S.unmask (A.ports x t) (B.ports y u)
      (stamp a b (fun i => (S.unmask (A.ports x t) (B.ports y u)).symm (f i)) j) =
      stamp (A := A) (B := B) (fun i k => S.strip (a i k)) (fun i k => S.strip (b i k)) f j := by
  rw [stamp, S.unmask_seq _ (A.ports x t), S.unmask_seq _ (B.ports y u),
    S.unmask_map, S.unmask_map, Equiv.apply_symm_apply]
  rfl

namespace Stair

variable (X : Stair W A) (Y : Stair W B) [Compatible R]

theorem blocks (i j) : Bundle.BoundedSlopes (X.block i j) :=
  (glass_slopes _).mp (X.bounded i) j

variable (c : ℝ≥0)

abbrev tones (i j) := hue (X.block i j) c

/-- HN palette across a Stair; the total object's HN flag (scaled)
is automatically the direct sum of these summand flags. -/
abbrev choir :=
  truss W X.sum (X.tones c) (fun i => hue (X.sum.wire i) c)

abbrev rack (r : ℝ) (s : A.Weights) :=
  truss W X.sum (X.tones c) (fun i => varnish (X.sum i) (X.tones c i) r (s i))

theorem rack_zero (r : ℝ) : X.rack c r 0 = X.choir c := by
  unfold rack choir
  refine congrArg _ (funext fun i => ?_)
  rw [Pi.zero_apply, varnish_zero]
  exact (hue_glass ..).symm

private theorem same (t) :
    SameHues ((X.choir c).ports t) (((X.choir c).ports t).paint c).color := by
  intro i
  rw [Ports.paint_color]
  exact accent_one (((X.choir c).ports t).wire i)

abbrev openCase (t : A.pos → ℝ) (u : B.pos → ℝ) :
    Mor (X.choir c).obj (Y.choir c).obj ≃ Mor X.obj Y.obj :=
  (album W).unmask ((X.choir c).ports t) ((Y.choir c).ports u)

private theorem strip_stamp (t u) (f : L → Mor X.obj Y.obj) (j) :
    X.openCase Y c t u
      (stamp (X.choir c).base (Y.choir c).base (fun i => (X.openCase Y c t u).symm (f i)) j) =
        X.printG Y f j := by
  exact label (album W) t u (X.choir c).base (Y.choir c).base f j

variable (hn : ∀ (x : R.Bundle), x.BoundedSlopes → Modelable W (hue x c))
  (d : Ticket A B N L) {f : L → Mor X.obj Y.obj}

include hn in
theorem choir_allowed (hs : d.format.LocalSum d.score)
    (hf : ∀ i, Runs (X.g.ports d.src) (Y.g.ports d.tgt) (f i)) :
    Allowed Good ((X.choir c).ports d.src) ((Y.choir c).ports d.tgt) d.format d.score
      (fun i => (X.openCase Y c d.src d.tgt).symm (f i)) where
  source i := ⟨X.bounded i,hn _ (X.bounded i)⟩
  target i := ⟨Y.bounded i,hn _ (Y.bounded i)⟩
  scores := hs
  runs i := by
    erw [openCase, (album W).runs_iff, Equiv.apply_symm_apply]
    exact hf i

variable [SlopeTensor R] [∀ v : W, v.val.Central]
  {q : System W N} {p : Price (library W) (RayStar N)} {r : ℝ}

include hn in
theorem day_eq [Finite L] (hp : Librarian r q.gen p)
    (hs : d.format.LocalSum d.score)
    (hf : ∀ i, Runs (X.g.ports d.src) (Y.g.ports d.tgt) (f i)) :
    X.day Y q f c d =
      boosted p (X.choir c).base (Y.choir c).base d.src d.tgt d.inp d.out
        d.format d.score (fun i => (X.openCase Y c d.src d.tgt).symm (f i)) := by
  symm
  exact (hp.agree (X.same c _) (Y.same c _)
    (charge_ok d _ _ (X.choir_allowed Y c hn d hs hf))).trans
      (congrArg (q.gen.val ((X.g.ports d.src).paint c) ((Y.g.ports d.tgt).paint c) _ _)
        (funext (X.strip_stamp Y c d.src d.tgt f)))

include hn in
theorem rack_fit [SingAPI R.G] [SlideHN R] (hp : Librarian r q.gen p)
    (hr : 0 < r) {v} (hv : Suitable W v) (s) :
    (X.rack c r s).Fitting p Good s :=
  fun i => rail_fits _ _ hp hr hv (fun j => ⟨X.blocks i j,hn _ (X.blocks i j)⟩) _

theorem l_fit (hq : q.Law r) (v : W) (w) :
    (X.l v).Fitting (q.loc v w) Bundle.BoundedSlopes 0 := by
  intro i
  exact Lit.fits v (by simpa using! lit_plain v (X.sum i) (X.bounded i)) hq (X.blocks i) w

end Stair

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
