module

public import OAI.NumberTheory.Langlands.Fock.Pair
public import OAI.NumberTheory.Langlands.Fock.Wallpaper

/-!
# Graded module interface

`Trunk`: graded passive semigroup and marked active module,
including compatibility of display. No claimed unit.
`Rack`: also Abelian, numerical data for a raw duo.
Intermediate layer between the boundary-heart step and convolution.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

section
variable (P : Grade → Ac.{0}) (M : Grade → ℕ → Ac.{0})

/-- Action with display at marks in the grade. -/
structure Trunk where
  prod : GrMul P
  sym : GrSym prod
  see : ∀ {v b}, .inr b ∈ v → AF (M v b) (P v)
  act : ∀ {u v w}, PCut u v w → ∀ {b}, .inr b ∈ v → BiAF (P u) (M v b) (M w b)
  over {u v w} (p : PCut u v w) {b} (h : .inr b ∈ v) (X Y) :
    IsoA (see (p.right h) (act p h X Y)) (prod p X (see h Y))

variable {P M}

structure Trunk.Valid (T : Trunk P M) : Prop where
  coherent : T.sym.Coherent
  natural {u v w} (p : PCut u v w) {b} (h : .inr b ∈ v)
    {X X' Y Y'} (f : Mor X X') (g : Mor Y Y') :
    (T.see (p.right h)).map ((T.act p h).map f g) ≫ₐ (T.over p h X' Y').hom =
      (T.over p h X Y).hom ≫ₐ (T.prod p).map f ((T.see h).map g)
  assoc {u v w uv vw uvw} (p : PCut u v uv) (q : PCut uv w uvw)
    (r : PCut v w vw) (s : PCut u vw uvw)
    {b} (h : .inr b ∈ w) (X Y Z) :
      ∃ e : IsoA (T.act q h (T.prod p X Y) Z)
          (T.act s (r.right h) X (T.act r h Y Z)),
        (T.see (q.right h)).map e.hom ≫ₐ
            (T.over s (r.right h) _ _).hom ≫ₐ
              (T.prod s).map (aid X) (T.over r h Y Z).hom =
          (T.over q h _ _).hom ≫ₐ (T.sym.assoc p q r s X Y (T.see h Z)).hom

end

variable {E D : Ac.{0}} [Abel E] [Abel D] {σ : Type}
variable (P : Grade → Ac.{0}) (M : Grade → ℕ → Ac.{0})
  [∀ u, Abel (P u)] [∀ u b, Abel (M u b)]

/-- A graded precursor to pairability. -/
structure Rack (U : Duo E D σ) extends Trunk P M where
  rp (u) : Length (P u) ℝ
  rm (u b) : Length (M u b) ℝ
  belt (u b) : Belt (M u b)
  read (u b) : (σ → ℝ) →ₗ[ℝ] (M u b → ℝ)
  left (i) : AF E (P (Lane.left i))
  right (j) : AF D (M (Lane.right j) j)
  pair (i j) : AF D (M (Lane.both (i,j)) j)
  iso (i j) :
    BiAI ((act (Lane.pcut i j) (Lane.right_mem j)).pre (left i) (right j)) (U.op.post (pair i j))

variable {P M} {U : Duo E D σ}

structure Rack.Valid (R : Rack P M U) : Prop extends R.toTrunk.Valid where
  /-- Good readings can only have nonnegative cost. -/
  nonneg {f k} : U.Good f k → 0 ≤ k
  linP (u) : QLinear (P u)
  linM (u b) : QLinear (M u b)
  belt_ok (u b) : (R.belt u b).Valid (R.rm u b)
  tame (u b) : (R.belt u b).Tame
  exact_prod {u v w} (p : PCut u v w) : (R.prod p).Exact
  exact_act {u v w} (p : PCut u v w) {b} (h : .inr b ∈ v) : (R.act p h).Exact
  exact_see {u : Grade} {b} (h : .inr b ∈ u) : (R.see h).Exact
  rp_prod {u v w} (p : PCut u v w) (X Y) :
    R.rp w (R.prod p X Y) = R.rp u X * R.rp v Y
  rp_see {u : Grade} {b} (h : .inr b ∈ u) (X) :
    R.rp u (R.see h X) = R.rm u b X
  scales {u v w} (p : PCut u v w) {b} (h : .inr b ∈ v) (X) :
    (R.belt v b).Scales (R.belt w b) ((R.act p h).left X) (R.rp u X)
  left_exact (i) : (R.left i).Exact
  right_exact (j) : (R.right j).Exact
  pair_exact (i j) : (R.pair i j).Exact
  left_rank (i X) : R.rp _ (R.left i X) = U.rankE X
  right_rank (j X) : R.rm _ _ (R.right j X) = U.rankT X
  pair_rank (i j X) : R.rm _ _ (R.pair i j X) = U.rankT X
  right_scales (j) : U.belt.Scales (R.belt _ _) (R.right j) 1
  pair_scales (i j) : U.belt.Scales (R.belt _ _) (R.pair i j) 1
  read_right (j) {f k} : U.Good f k → ∀ X, R.read _ _ f (R.right j X) = f (U.mark X)
  read_pair (i j) {f k} : U.Good f k → ∀ X, R.read _ _ f (R.pair i j X) = f (U.mark X)
  read_adds (u b) {f k} : U.Good f k → Adds (R.read u b f)
  read_bound (u b) {f k} : U.Good f k → ∀ X, |R.read u b f X| ≤ k * (R.belt u b).mass X
  read_act {u v w} (p : PCut u v w) {b} (h : .inr b ∈ v)
    {f k} : U.Good f k → ∀ X Y,
      R.read w b f (R.act p h X Y) = R.rp u X * R.read v b f Y

/-- Internal seam for convolution. -/
class RackLaw : Prop where
  pairable {E D : Ac.{0}} [Abel E] [Abel D] {σ : Type}
    {P : Grade → Ac.{0}} {M : Grade → ℕ → Ac.{0}}
    [∀ u, Abel (P u)] [∀ u b, Abel (M u b)]
    {U : Duo E D σ} {R : Rack P M U} :
    R.Valid → U.Pairable

end OAI.NumberTheory.Langlands.Fock
