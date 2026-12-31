module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FirstTape
public import OAI.NumberTheory.Langlands.PlaceTower
public import OAI.NumberTheory.Langlands.Place.Weight
public import OAI.NumberTheory.Langlands.AR.Stationary
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Interface to the ordinary first tapes

This file separates consumers of the first tapes from the geometric
implementation (emitter windows of an arithmetic Gaussian lift). There is
an `AR` per tower level with common rows (the tape plan) and common generic
data; hence the repetition of `AR` fields below.

The AR for a fixed level has axes indexed by *all* finite places of that
level. Slots are available even on fields not in the tower; their digit
identification is used at levels containing the field.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace OrdFrame

variable {o : OrdFrame}

def Axes.r (m : Axes o) (F : GField) : ℝ :=
  m.ρ * Module.finrank ℚ F

lemma Axes.r_nonneg (m : Axes o) (F : GField) : 0 ≤ m.r F :=
  mul_nonneg m.nonneg (by positivity)

lemma Axes.r_pos (m : Axes o) (h : 0 < m.ρ) (F : GField) : 0 < m.r F :=
  mul_pos h (Nat.cast_pos.mpr Module.finrank_pos)

def width (o : OrdFrame) (w : ℝ) : Width o :=
  o.ppow ⟨2, Nat.prime_two⟩ w

lemma width_w {w : ℝ} (h : 0 ≤ w) : (o.width w).w = w :=
  ppow_w _ h

end OrdFrame

namespace First

open OrdFrame Mixed

structure Engine (o : OrdFrame) (T : PlaceTower) where
  G : Ac.{0}
  L : ∀ l, FinPlace (T.K l) → Ac.{0}
  [abelG : Abel G]
  [measuredG : Measured G]
  [completeG : LengthComplete G]
  [abelL (l : ℕ) (v : FinPlace (T.K l)) : Abel (L l v)]
  [measuredL (l : ℕ) (v : FinPlace (T.K l)) : Measured (L l v)]
  [completeL (l : ℕ) (v : FinPlace (T.K l)) : LengthComplete (L l v)]
  gen : AF o.plan.rows G
  win : ∀ l v, AF o.plan.rows (Win (L l v))
  win_law : ∀ l v X, Win.Law (win l v X) (len G (gen X))
  sp : ∀ l v {X}, Sb (gen X) → ∀ a b, Sb (win l v X a b)
  sp_strict : ∀ l v {X} (U : Sb (gen X)), Win.Strict (win l v X) (sp l v U) ((len G).sb U)
  sp_natural : ∀ l v {X Y} (f : Mor X Y) {U : Sb (gen X)} {V : Sb (gen Y)},
    (gen.map f).push U ≤ V → ∀ a b, (((win l v).map f).seg a b).push (sp l v U a b) ≤ sp l v V a b
  d : ∀ X, Sb (gen X) → EReal
  d_bdd : ∀ X, ∃ r : ℝ, ∀ U, d X U ≤ r
  d_usc : ∀ X U (r : ℝ), d X U < r → ∃ ε > 0, ∀ V, (len G).sbDist U V < ε → d X V < r
  d_bot : ∀ X, d X ⊥ = 0
  d_top_ne_bot : ∀ X, d X ⊤ ≠ ⊥
  d_bip : ∀ X Y (U : Sb (gen X)) V,
    d (bip X Y) ((gen.bipIso X Y).inv.push (U.prod V)) = d X U + d Y V
  d_iso : ∀ {X Y} (e : IsoA X Y) U, d Y ((gen.map e.hom).push U) = d X U
  angle : ∀ l X U V (s : Finset (FinPlace (T.K l))) (a b : (FinPlace (T.K l)) → ℝ),
    d X U + d X V + ((∑ v ∈ s, v.toPlace.weight *
      ((len (L l v)).sb (sp l v U (a v) (b v) ⊓ sp l v V (a v) (b v)) -
        (len (L l v)).sb (sp l v (U ⊓ V) (a v) (b v)))) : ℝ)
    ≤ d X (U ⊔ V) + d X (U ⊓ V)


variable {o : OrdFrame} {T : PlaceTower}

namespace Engine
attribute [instance] abelG measuredG completeG abelL measuredL completeL

@[instance_reducible] def ar (E : Engine o T) (l : ℕ) :
    AR (fun v : FinPlace (T.K l) => v.toPlace.weight) where
  n_pos v := v.toPlace.weight_pos
  C := o.plan.rows
  G := E.G
  L := E.L l
  gen := E.gen
  win := E.win l
  win_law := E.win_law l
  sp := E.sp l
  sp_strict := E.sp_strict l
  sp_natural := E.sp_natural l
  d := E.d
  d_bdd := E.d_bdd
  d_usc := E.d_usc
  d_bot := E.d_bot
  d_top_ne_bot := E.d_top_ne_bot
  d_bip := E.d_bip
  d_iso := E.d_iso
  angle := E.angle l

variable (E : Engine o T)

/-- Cost (negative degree). -/
def h {X : o.plan.rows} (U : Sb (E.gen X)) : EReal := -E.d X U

/-- Images of the tape wires. -/
abbrev Slab (F : GField) (m : o.Axes) (W : o.Width) :=
  Sb (E.gen (tape F m W))

/-- Index cut at a nonnegative multi-index. -/
def index (F : GField) (m : o.Axes) (W : o.Width) (i : Ix) : E.Slab F m W :=
  (E.gen.map (rad F m W (o.width (W.w - i.degree)) i)).ker

end Engine

/-- A first machine: engines equipped with slot data. -/
structure Machine (o : OrdFrame) (T : PlaceTower) extends Engine o T where
  shift (n) : (toEngine.ar n).Stationary
  flat (n) : (toEngine.ar n).Flat
  mass (F m W) : rk (⊤ : toEngine.Slab F m W) = m.r F * W.w
  C : GField → ℝ
  slot (F : GField) (m : o.Axes) (W : o.Width) : Profile F.G → toEngine.Slab F m W

abbrev Machine.reed (M : Machine o T) (F : GField) (m : o.Axes) (W : o.Width) :
    Reed F (M.Slab F m W) :=
  ⟨M.slot F m W, M.index F m W⟩

end First
end OAI.NumberTheory.Langlands.ArithmeticIntersections
