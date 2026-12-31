module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Closed

/-!
# Transverse compatibility: quantitative conclusions

We use a zone about any point. See `Zone`: diameter small by a power
in tangential directions, and much thinner in U. It is adapted for:

* localized circuit and error estimates;
* uniqueness to high accuracy from data on the U slice through the point.

The estimates below concern homogeneous twin equations (zero external
physical source). Each loss is bounded by a multiple of `m+c`, where
`m` is the frequency size exponent (longitudinal) and `c` bounds costs
of the medium.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial

set_option autoImplicit false

noncomputable section

open Torus

@[expose] public section

variable {k : Shape} (S : Strip) (c : ℝ) (M : ℋ Medium) (P : Plan k) (loss : ℝ)

/-- Local estimates for encoder, decoder, feed. The same estimates
hold for global supremum norms, by using every center. -/
@[mk_iff]
structure Prices : Prop where
  enc {x : ℋ (X 4)} {a} {h : ℋ (Physical2 k Signal)} :
    (∀ i, S.Band (h i)) → (∀ i, Local S c x a (h i)) →
    ∀ b i, Local S c x (a + loss) (P.enc2 M.ops h b i)

  dec {A : ℋ (Wave.LinearEq k.Idx)} (ha : Link S c A)
    {x : ℋ (X 4)} {a} {q : ℋ (Ax2 k Signal)} :
    (∀ b i, S.Band (q b i)) → (∀ b i, Local S c x a (q b i)) →
    ∀ i, Local S c x (a + loss) (P.dec2 M.ops (M.ops.couple A) 0 q i)

  feed {A : ℋ (Wave.LinearEq k.Idx)} (ha : Link S c A)
    {x : ℋ (X 4)} {a} {q : ℋ (Ax2 k Signal)} {b} :
    (∀ d, d < b → ∀ i, S.Band (q d i)) →
    (∀ d, d < b → ∀ i, Local S c x a (q d i)) →
    ∀ i, Local S c x (a + loss) (P.feed2 M.ops (M.ops.couple A) 0 q b i)

/-- In regions of physical accuracy we have the following relations
between physical fields and axial fields. -/
@[mk_iff]
structure Compat : Prop where
  /-- Decoding gives a solution, to the indicated accuracy. -/
  solve {A : ℋ (Wave.LinearEq k.Idx)} (ha : Link S c A)
    {x : ℋ (X 4)} {a e} (hx : Accurate S c M x e)
    {q : ℋ (Ax2 k Signal)} :
    (∀ b i, S.Band (q b i)) →
    (∀ b i, Local S c x a (q b i)) →
    (∀ b i, Local S c x (a + e) (P.resid2 M.ops (M.ops.couple A) 0 q b i)) →
    ∀ i, Local S c x (a + e + loss)
      (P.phys2 M.ops (M.ops.couple A) (P.dec2 M.ops (M.ops.couple A) 0 q) i)

  /-- A decoded solution agrees in the zone with another physical
  solution, if the axial fields agree on the section. -/
  glue {A : ℋ (Wave.LinearEq k.Idx)} (ha : Link S c A)
    {x : ℋ (X 4)} {a e} (hx : Accurate S c M x e)
    {q : ℋ (Ax2 k Signal)} {h : ℋ (Physical2 k Signal)} :
    (∀ b i, S.Band (q b i)) →
    (∀ i, S.Band (h i)) →
    (∀ i, Local S c x a (h i)) →
    (∀ b i, Local S c x (a + e) (P.resid2 M.ops (M.ops.couple A) 0 q b i)) →
    (∀ i, Local S c x (a + e) (P.phys2 M.ops (M.ops.couple A) h i)) →
    (∀ y : ℋ (X 4), Zone S c x y → Ev (y 0 = x 0) →
      ∀ b i, S.K.Bd (a + e) (q b i y - P.enc2 M.ops h b i y)) →
    ∀ i, Local S c x (a + e + loss)
      (P.dec2 M.ops (M.ops.couple A) 0 q i - h i)

end

/-- A valid penalty. -/
public def Works (r : ℝ) : Prop :=
  ∀ S c M, Medium.Ok S c M → ∀ k : Shape,
    Prices S c M (design k) (r * (S.m + c)) ∧
    Compat S c M (design k) (r * (S.m + c))

/-- Universal constant, used as multiplier of the price. -/
public def penalty : ℝ :=
  max 1 (Classical.epsilon fun r => Works (max 1 r))

public theorem one_le_penalty : 1 ≤ penalty :=
  le_max_left _ _

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial
