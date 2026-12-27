module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Overflow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Sectors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Canonical

/-!
# Comparing integral models

Fix plaza, alphabet, chamber, dock, sky, menu, one guarded puncture set
and scene. Suppose we have two inventories each calibrated to chronicles
there. We describe a kind of agreement: interleaving with exact bridges;
and accord even after analytic time twists.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open CategoryTheory Laurent

variable {P : Plaza} {L : Alphabet P} {C : Chamber L} (D : Dock C.Z)
    (K : Sky L) {M : Menu} {S : Finset Nat.Primes} (s : Scene M S)

/-- Inventory with its calibration. -/
structure Shield where
  guarded : Guard S
  Ω : Grain C.R
  reference : Ω.Interprets K.reference
  i : Inventory M S C D s.W.V
  c (I : Finset ℝ) (h : ↑I ⊆ K.axes) : Chronicle (K.look I h).rig s.W
  e (I : Finset ℝ) (h : ↑I ⊆ K.axes) : Thermo.Entry (K.look I h) s (c I h) i
  rules : i.Rules Ω
  overflow : i.Overflow
  merlin (I h) : (c I h).Rules
  calibrated (I h) : Thermo.Fits _ s _ i (e I h)
  agree (I h J g) : Thermo.Agree K s (e I h) (e J g)

namespace Shield

variable {D K s} (A B : Shield D K s)

/-- Literal integral matrices reducing to the canonical comparison on
Laurent tapes (`Canonical`), also inducing the comparison on the
quotient (the Y tape, by `quotient` in the calibration).

Both tests here are at all S-primary reductions. Even at one such
prime the matrices are detected by reduction (using `Grain` for
each entry). -/
@[ext]
structure Bridge (X : M.Entries S) (a : Test) (r t : ℝ) where
  l (v) : Roll (A.i.L X a r v) (B.i.L X a t v)
  y : Roll (A.i.Y X a r) (B.i.Y X a t)
  sync (I h) (f : Chronicle.Maps (A.c I h) (B.c I h)) (hf : Chronicle.Compares f)
    (ha v p n) (hp : p ∈ S) :
      (A.e I h).enter X a ha r v p n ≫ (l v).map p n =
        f _ _ _ _ ≫ (B.e I h).enter X a ha t v p n
  projects (v p n) (hp : p ∈ S) :
    (A.i.π X a r v).map p n ≫ y.map p n =
      (l v).map p n ≫ (B.i.π X a t v).map p n

/-- Cost bound for entries; Laurent depth preserved. -/
structure Quiet {A B : Shield D K s} {X : M.Entries S} {a : Test} {r t : ℝ}
    (n : ℕ) (f : Bridge A B X a r t) : Prop where
  lower (v i j) :
    (B.i.L X a t v).d j < (A.i.L X a r v).d i → ((f.l v).entry j i).arch = 0
  l (v i j) :
    Overflow.Cost n (|r| + |t|) ((A.i.L X a r v).d i) ((B.i.L X a t v).d j)
      ((f.l v).entry j i)
  y (i j) :
    Overflow.Cost n (|r| + |t|) ((A.i.Y X a r).d i) ((B.i.Y X a t).d j) (f.y.entry j i)

/-- Can bridge from A to B when raising log-cutoff by at least ρ
(depending on them and the entry only). -/
def Crosses : Prop :=
  ∀ X, ∃ ρ : ℝ, 0 < ρ ∧ ∀ a r t, r + ρ ≤ t → Nonempty (Bridge A B X a r t)

/-- Our condition for interleaving (impose in both directions).

Besides uniqueness, compatibility of all these bridges is implicit:
to check a literal matrix identity one can reduce at any prime in S;
e.g., a round trip with increased cutoff composes to the cutoff rise.
And for fixed entry and test we get one cost exponent for all entries
of all bridge matrices across cutoffs. -/
structure Exact : Prop where
  crosses : Crosses A B
  unique (X a r t) : Subsingleton (Bridge A B X a r t)
  tame (X a) : ∃ n, ∀ r t (f : Bridge A B X a r t), Quiet n f

/-- Kinetic agreement: with `Intertwining`, kinetics on these two
inventories are naturally isomorphic by the bridges realized in the dock
(when we have `Crosses`).

Indeed at any entry and test this condition and `Crosses` prescribe
the iso by: any bridge from log-cutoff 0 to log-cutoff t ≥ 0, followed
by division by the cutoff rise on B. By `Crosses` such a bridge exists
for t sufficiently large. -/
def Accord : Prop :=
  Kinetic.Intertwining D →
    ∀ F G (hu : A.i.Reflects F) (hv : B.i.Reflects G),
      (∀ X, Kinetic D (F.obj X)) → (∀ X, Kinetic D (G.obj X)) →
      ∃ e : F ≅ G, ∀ X a t (h : 0 ≤ t) (f : Bridge A B X a 0 t),
        (e.hom.app X).app a ≫ eqToHom (hv.frame X a) ≫ (B.i.yrise X a h).arch =
          eqToHom (hu.frame X a) ≫ f.y.arch

end Shield
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
