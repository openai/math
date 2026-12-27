module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Rows.Narrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Spell

/-!
# Laurent recipe

We use the **same star domain** (global admissibility) for the
global meromorphic and each local Laurent complex.

* Complex terms are sections by faces as in Rows, with value at
  a star read inside the Spell value with coefficients. The same
  formula for restriction across all star pairs includes a label
  sector projector (reflexive case).
* Restriction: scalar restriction, then at the target a label
  action. Read that label on tags: transfer back (inverse action
  by pointer at source root tag), then forward (action by pointer
  at target root tag). Zero off-sector.
  The same format covers coefficient change and localization.
* Evaluation: on a finite input of cochains, the tap and then a
  label action. Read that label on tags: evaluate and transfer forward.
  This suffices: wire before outside-Pro preserves colimits,
  every cochain generates a finite group, and outside-Pro is
  fully faithful (the formula is used after projection to a star).
* Label functions are specified pointwise, required to be
  well-defined labels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Laurent.Impact


variable {P : Plaza} {S : Finset Nat.Primes} {W : World S}
    {T : Ab ⥤ P.Δ} {I : Finset ℝ} {B : Wire P}

abbrev Star (W : World S) (I : Finset ℝ) := Windmill (Mode.glob (W := W)) I

abbrev atMode (m : Mode W) (a : Star W I) : Windmill m I :=
  ⟨a.val, by cases m; exact a.prop; trivial⟩

abbrev outer (D : Spell P W I T) (m : Mode W) (E : FiniteAb)
    (a : Star W I) : P.PIP :=
  P.out.obj (D.V m (atMode m a) E)

/-- The transfer format; `l` a label at the target. -/
def hop (D : Spell P W I T) {m n : Mode W} (e : m ≤ n)
    {a b : Star W I} (h : a ≤ b)
    (E F : FiniteAb) (l : Paint → (E.obj ⟶ F.obj)) :
    outer D m E a ⟶ outer D n F b :=
  P.out.map (D.move e h E ≫ D.act n _ E F l)

variable {G H : Type}

/-- A label given on tags, extended by zero off the sector. -/
structure Says (m : Mode W)
    (tags : Finset ℝ → Paint → (ℝ → H) → Prop) (a : Star W I)
    {E F : Ab} (l : Paint → (E ⟶ F)) : Prop where
  label : m.Label a.val.face l
  off (x) : (¬ ∃ g, tags a.val.face x g) → l x = 0

variable [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {i : G →ₜ* H} {C : Cochains i}

/-- A sections complex and evaluation given by the recipe. -/
structure Reading (D : Spell P W I T) (weft : Warp B T)
    (J : Finset ℝ)
    (m : Mode W) (tags : Finset ℝ → Paint → (ℝ → H) → Prop)
    (point : H → G) (X : Target B C) where
  rows (M : Coeff G) :
    Rows J (fun a : Star W I => a.val.face) (outer D m M.ab) (X.obj M)

  narrow (M) : (rows M).Narrow

  restrict (M : Coeff G) (a b) (h : a ≤ b) :
    ∃ l, Says m tags b l ∧
      (∀ x g, tags b.val.face x g →
        l x = M.act (point (g a.val.root))⁻¹ ≫ M.act (point (g b.val.root))) ∧
      (rows M).res h = hop D le_rfl h M.ab M.ab l

  coeff {M N : Coeff G} (f : M.Map N) (a) :
    ∃ l, Says m tags a l ∧
      (∀ x g, tags a.val.face x g → l x = f.f) ∧
      ∀ k s h,
        (X.map f).f k ≫ (rows N).peek k s a h =
          (rows M).peek k s a h ≫ hop D le_rfl le_rfl M.ab N.ab l

  eval (M : Coeff G) (k : ℕ) (s : Faces J) (hs : s.val.card = k+1)
      (a : Star W I) (h : s.val ⊆ a.val.face)
      (E : FiniteAb) (f : E.obj ⟶ (C.obj M).X k) :
    ∃ l : Paint → (E.obj ⟶ M.B), Says m tags a l ∧
      (∀ x g, tags a.val.face x g →
        ∀ y, l x y =
          M.act (point (g a.val.root))
            (C.read M k (f y) (g ∘ vertex s hs))) ∧
      B.W.map f ≫ (X.eval M).f k ≫ (rows M).peek k s a h =
        P.out.map (weft.turn.app E.obj ≫ D.tap m _ E ≫ D.act m _ E M.ab l)

variable {K : Type} [Field K] [NumberField K]

abbrev arena (N : Nation W K) : Lobby where
  S := S
  V := N.V
  Q := N.Q
  H := N.H
  D w := N.D w
  q := N.proj
  sub := N.loc

/-- Local pointers: right equivariant retractions. -/
structure Pointers (N : Nation W K) where
  point (w : N.V) : N.H → N.D w
  continuous (w) : Continuous (point w)
  one (w) : point w 1 = 1
  shift (w) (g h) : point w (g * N.loc w h) = point w g * h

variable {N : Nation W K} {A : Source (arena N)}

/-- Laurent model specification. `X` here is precisely the data to
which the comparison claims can apply. -/
structure Recipe (D : Spell P W I T) (weft : Warp B T)
    (J : Finset ℝ) (p : Pointers N) (X : Expansion B A) where
  mer : Reading D weft J .glob N.Global id X.mer
  laur (w) : Reading D weft J (.laur (N.down w)) (N.Local w) (p.point w) (X.laur w)
  expand (M : Coeff N.Q) (w) (a) :
    ∃ l, Says (.laur (N.down w)) (N.Local w) a l ∧
      (∀ x g, N.Local w a.val.face x g →
        l x = M.act (N.proj (g a.val.root))⁻¹ ≫
              (M.res ((arena N).loc w)).act (p.point w (g a.val.root))) ∧
      ∀ k s h,
        (X.expand M w).f k ≫
            ((laur w).rows (M.res ((arena N).loc w))).peek k s a h =
          (mer.rows M).peek k s a h ≫ hop D (Mode.toLaur _) le_rfl M.ab M.ab l

end BSDSpec.Laurent.Impact

end OAI.NumberTheory.BirchSwinnertonDyer
