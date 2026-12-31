module

public import OAI.NumberTheory.Langlands.Fock.Pair
public import OAI.NumberTheory.Langlands.Fock.Ink

/-!
Seam for a finite stage of convolution. Keep track of **grade profiles**
of rank etc. These will ensure the correct multiplicities when passing
to the final category of sequences.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fock

open CategoryTheory.Langlands

open scoped Ac

variable {C M : Ac.{0}}

structure Tally {A : Type} [AddCommMonoid A] (f : C → A) : Prop where
  zero : f 0 = 0
  add (X Y) : f (bip X Y) = f X + f Y
  iso {X Y} (e : IsoA X Y) : f X = f Y

variable [Abel C] [Abel M]

def Counts {A : Type} [AddCommMonoid A] (d : C → A) : Prop :=
  ∀ ⦃X Y Z : C⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄,
    ShortExactA f g → d Y = d X + d Z

structure Span (f : C → Ink) : Prop where
  nonneg (X) : 0 ≤ f X
  adds : Counts f

variable (M)

structure Bill where
  rank : M → Ink
  deg : M → Ink
  mass : M → Ink
  hi : ℝ → M → Prop
  lo : ℝ → M → Prop

variable {M}

structure Bill.Valid (B : Bill M) : Prop where
  span : Span B.rank
  adds : Counts B.deg
  tally : Tally B.mass
  rank_le (X) : B.rank X ≤ B.mass X
  deg_le (X) : |B.deg X| ≤ B.mass X
  hi_mono {s t X} : B.hi t X → s ≤ t → B.hi s X
  lo_mono {s t X} : B.lo s X → s ≤ t → B.lo t X
  hi_epi {t X Y} {f : Mor X Y} : f.Epic → B.hi t X → B.hi t Y
  lo_monoMap {t X Y} {f : Mor X Y} : f.Monic → B.lo t Y → B.lo t X
  hi_deg {t X} : B.hi t X → t • B.rank X ≤ B.deg X
  lo_deg {t X} : B.lo t X → B.deg X ≤ t • B.rank X
  hi_mass {X} : B.hi 0 X → B.mass X ≤ B.rank X + B.deg X
  lo_mass {X} : B.lo 0 X → B.mass X ≤ B.rank X - B.deg X
  hi_zero (t) : B.hi t 0
  lo_zero (t) : B.lo t 0
  hi_bip {t X Y} : B.hi t X → B.hi t Y → B.hi t (bip X Y)
  lo_bip {t X Y} : B.lo t X → B.lo t Y → B.lo t (bip X Y)
  cut (t) (X) : ∃ (H L : M) (f : Mor H X) (g : Mor X L),
    ShortExactA f g ∧ B.hi t H ∧ B.lo t L ∧ B.mass X = B.mass H + B.mass L
  ker {X Y} (f : Mor X Y) : B.mass f.ker.obj ≤ B.mass X + B.mass Y
  coker {X Y} (f : Mor X Y) : B.mass f.range.quot ≤ B.mass X + B.mass Y

variable {E D : Ac.{0}} [Abel E] [Abel D] {σ : Type}
variable [Tensor C]

variable (C M) (σ)

structure Projection where
  w : Backstage C M
  r : C → Ink
  b : Bill M
  read : (σ → ℝ) →ₗ[ℝ] (M → Ink)

variable {C M σ} (U : Duo E D σ)

structure Projection.Valid (p : Projection C M σ) : Prop where
  good : p.w.Good
  span : Span p.r
  bill : p.b.Valid
  unit : p.r (tUnit C) = spike ∅ 1
  prod (X Y) : p.r (X ⊗ₒ Y) = conv (p.r X) (p.r Y)
  see (Y) : p.r (p.w.see Y) = p.b.rank Y
  deg (X Y) : p.b.deg (p.w.act X Y) = conv (p.r X) (p.b.deg Y)
  mass (X Y) : p.b.mass (p.w.act X Y) ≤ conv (p.r X) (p.b.mass Y)
  hi (X) {t Y} : p.b.hi t Y → p.b.hi t (p.w.act X Y)
  lo (X) {t Y} : p.b.lo t Y → p.b.lo t (p.w.act X Y)
  adds {f k} : U.Good f k → Counts (p.read f)
  bound {f k} : U.Good f k → ∀ Y, |p.read f Y| ≤ k • p.b.mass Y
  act {f k} : U.Good f k → ∀ X Y, p.read f (p.w.act X Y) = conv (p.r X) (p.read f Y)

structure Projection.Beam (p : Projection C M σ) {I : Type} (e : I ↪ Grade)
    (F : AF D M) : Prop where
  exact : F.Exact
  rank (X) : p.b.rank (F X) = flash e (U.rankT X)
  deg (X) : p.b.deg (F X) = flash e (U.belt.deg X)
  mass (X) : p.b.mass (F X) ≤ flash e (U.belt.mass X)
  hi {t X} : U.belt.hi t X → p.b.hi t (F X)
  lo {t X} : U.belt.lo t X → p.b.lo t (F X)
  read {f k} : U.Good f k → ∀ X, p.read f (F X) = flash e (f (U.mark X))

variable (C M)

structure Screen (n : ℕ) where
  p : Projection C M σ
  valid : p.Valid U
  left : AF E C
  right : AF D M
  pair : AF D M
  iso : BiAI (p.w.act.pre left right) (U.op.post pair)
  left_exact : left.Exact
  rank (X) : p.r (left X) = flash (rayL n) (U.rankE X)
  right_prop : p.Beam U (rayR n) right
  pair_prop : p.Beam U (rayB n) pair

def Duo.Screenable : Prop :=
  ∀ n, ∃ (C M : Ac.{0}) (_ : Abel C) (_ : Abel M)
    (_ : Tensor C) (_ : TensorExact C) (_ : QLinear C) (_ : QLinear M),
    Nonempty (Screen C M U n)

end OAI.NumberTheory.Langlands.Fock
