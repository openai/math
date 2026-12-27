module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.P8Symphony
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ArtinTwists


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Margins

open CategoryTheory Abelian IntermediateField

def real44 : IntermediateField ℚ ℂ :=
  let ξ := Complex.exp (2 * Real.pi * Complex.I / 44)
  ℚ⟮ξ + ξ⁻¹⟯

abbrev L := ℚ⟮(Real.sqrt 11 : ℂ)⟯

variable {H : IntermediateField ℚ ℂ} [NumberField H]
  {κ : Gal(H/ℚ) ≃* Multiplicative Five} {F : Points ℚ} {M : Model F}
  {f : FieldData H}

local notation "o" => algebraMap ℚ Ω
local notation "q" => algebraMap ℚ ℚ

def atSlot {K : IntermediateField ℚ ℂ}
    (D : Points ℚ) (u : K →ₐ[ℚ] Ω) : (D.resB K).geom →+ D.geom :=
  D.resBCoord o _ u.comp_algebraMap

def embed (D : Points ℚ) {R : Type} [CommRing R] (i : ℚ →+* R) :
    D.rational →+ D.pt i := D.map i rfl

abbrev r (D : Points ℚ) := D.resB L

def IsKernel {D E G : Points ℚ} (i : D ⟶ E) (g : E ⟶ G) : Prop :=
  ∀ (R : Type) [CommRing R] (s : ℚ →+* R),
    Function.Injective (i.app s) ∧ Function.Exact (i.app s) (g.app s)

section
variable [NumberField L]

/-- Exhibits the quadratic twist (via kernel of trace). -/
structure Column (D E : Points ℚ) where
  k : D ⟶ r E
  t : r E ⟶ E
  trace : E.IsTrace t
  kernel : IsKernel k t

/-- From D to E using one of the two embeddings (on geometric points). -/
def Column.send {D E : Points ℚ} (b : Column D E) (l : L →ₐ[ℚ] Ω) : D.geom →+ E.geom :=
  (atSlot E l).comp (b.k.app o)

/-- Compatible square-column pair. -/
structure Across {D E D' E' : Points ℚ} (b : Column D E) (b' : Column D' E')
    (a : D ⟶ D') (d : E ⟶ E') (e : r E ⟶ r E') : Prop where
  top : a ≫ b'.k = b.k ≫ e
  bottom : e ≫ b'.t = b.t ≫ d
  slots (l x) : atSlot E' l (e.app o x) = d.app o (atSlot E l x)

variable {F' : Points ℚ}

local notation "X" => F.resB H
local notation "X'" => F'.resB H

/--
```
 A   →    X    →   F
 ↓        ↓        ↓
r B  →  r X'   →  r F'
 ↓        ↓        ↓
 B   →    X'   →   F'
```
Here B is the kernel at `b'`. The middle `V = r X'` is our tenfold.
-/
structure Diagram (b : Hub F κ) (b' : Hub F' κ) where
  left : Column b.A b'.A
  center : Column X X'
  right : Column F F'
  i : r b'.A ⟶ r X'
  t : r X' ⟶ r F'
  kernel : IsKernel i t
  across_i : Across left center b.i b'.i i
  across_t : Across center right b.tr b'.tr t
  entries (l u x) : atSlot F' u (center.send l x) = right.send l (atSlot F u x)

variable {b : Hub F κ} {b' : Hub F' κ}
  {N : Kernel f F b.A}

local notation "V" => r X'
local notation "B" => b'.A

def Diagram.corner (D : Diagram b b') : b.A ⟶ V := b.i ≫ D.center.k

/-- With first label p (row sums are p, −p in twist coordinates)
and second label z (column sums). -/
def Fiber (D : Diagram b b') (p : F.rational) (z : (B).rational)
    {R : Type} [CommRing R] (s : ℚ →+* R) (x : (V).pt s) : Prop :=
  D.t.app s x = D.right.k.app s (embed F s p) ∧
  D.center.t.app s x = b'.i.app s (embed B s z)

structure Equations (D : Diagram b b') (y : F.rational) (T : Coding M N) where
  l : L →ₐ[ℚ] Ω
  root : ∃ z : L, (z : ℂ) = Real.sqrt 11 ∧ l z = T.u
  /-- Cyclotomic point. On F: x scaled by −4, y by 8√11. -/
  cyclo : ∃ (s : ℂ) (y₀ : H),
    let ξ := Complex.exp (2 * Real.pi * Complex.I / 11)
    let β : ℂ := f.b
    s^2 = -11 ∧
    (y₀ : ℂ) = (ξ-ξ⁻¹) / (2*s) * (β+1)^2 * (β^2+β-1) ∧
    Coord M (T.S 0) (4 * T.i f.b * (T.i f.b + 2)) (8 * T.u * T.i y₀)

  /-- Corresponding point on F', with matching conjugates. -/
  S : F'.pts H
  sends (j) :
    D.right.send l (T.S j) = forward F' (T.i.comp (f.rot j).toAlgHom) S

  /-- Column sums. -/
  R : (Five → ℤ) →+ (B).rational
  formula (a) :
    atSlot F' T.i (b'.i.app o (embed B o (R a))) =
      ∑ j, a j • D.right.send l (T.S j - T.S (j+1))

  corner (W : Type) [CommRing W] (s : ℚ →+* W) :
    Function.Injective (D.corner.app s) ∧
    ∀ x, Fiber D 0 0 s x ↔ ∃ a, D.corner.app s a = x

  origin (c : Code) : ∃ x : (V).geom, Fiber D (c.1 • y) (R c.2) o x ∧
    ∀ g, D.corner.app o (T.z c g) = (V).act g x - x
  solve (c : Code) (K : Type) [Field K] [CharZero K] :
    Split b.A (T.z c) K ↔ ∃ x, Fiber D (c.1 • y) (R c.2) (algebraMap ℚ K) x

/-- Both traces, including both local-global assertions. -/
structure Scene (D : Diagram b b') (y : F.rational) (T : Coding M N) : Prop where
  av : F'.IsAV
  avB : (B).IsAV
  ppav : (V).IsAV ∧ (V).dim = 10 ∧
    ∃ P : BiLine V V, P.IsDuality ∧ P.IsPolarization (-𝟙 _)

  localTrace (C : Completions ℚ) (w) :
    let k := algebraMap ℚ (C.atPlace w).F
    Function.Surjective (b.tr.app k) ∧ Function.Surjective (D.left.t.app k)
  quintic (n : ℤ) : (∃ x, b.tr.app q x = n • y) ↔ 5 ∣ n
  stable : Function.Bijective (embed B (algebraMap ℚ L))
  quadratic (z) : (∃ x, D.left.t.app q x = z) ↔ ∃ w, z = w+w

  compositum : H ⊔ L = real44
  equations : Nonempty (Equations D y T)

end

/-! ## Results -/

/-- Equations and the eighty explicit classes. -/
def Prior : Prop :=
  ∃ (_ : NumberField L)
    (H : IntermediateField ℚ ℂ) (_ : NumberField H) (_ : IsGalois ℚ H)
    (κ : Gal(H/ℚ) ≃* Multiplicative Five) (f : FieldData H)
    (F F' : Points ℚ) (M : Model F) (b : Hub F κ) (b' : Hub F' κ)
    (N : Kernel f F b.A) (T : Coding M N)
    (D : Diagram b b') (y : F.rational),
    F.IsAV ∧ b.A.IsAV ∧ Coord M y 13 33 ∧
    Theta.Linked b y T ∧ Optimal T ∧ Scene D y T

open P8

/-- Multiplicity one, thus four simple zeros (use with Artin twists). -/
def Simple (f : FieldData H) (E : Points ℚ) : Prop :=
  (E.over H).rank = E.rank + 4 ∧
  ∃ τ : Five → Representation ℂ Gal(H/ℚ) ℂ,
    (∀ j a z, τ j (f.rot a) z = Fourier.ζ ^ (-j * a).val * z) ∧
    ∀ j, j ≠ 0 →
      multiplicity E 1 (τ j) = 1 ∧
      (P8.Artin → ∃ D, IsArtin E 1 (τ j) D ∧ ∃ c, D.HasLeading 1 c)

/-- Degree obstruction throughout the rational isogeny class. -/
def Obstructs (A : Points ℚ) : Prop :=
  ∀ (C D : Points ℚ), C.IsAV → D.IsAV → A.Isogenous C →
  ∀ P : BiLine C D, P.IsDuality →
  ∀ g, P.IsPolarization g → 25 ∣ Nat.card (g.app o).ker

/-- Integrated result. Extends both `Prior` and `Symphony`. -/
def Statement : Prop :=
  ∃ (_ : NumberField L) (c : Case), Performance c ∧
  ∃ (θ : Theta.Exhibit c.M c.hub c.y c.P c.χ)
    (F' : Points ℚ) (b' : Hub F' c.χ.κ)
    (D : Diagram c.hub b'),
    Law.NonCM c.F ∧ Obstructs c.hub.A ∧
    Scene D c.y θ.coding ∧
    b'.A.rank = 4 ∧ Simple θ.dataField c.hub.A ∧ Simple θ.dataField F'

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Margins
