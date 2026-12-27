module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Cassels

/-!
# Specification: cyclic trace kernel
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open CategoryTheory
open scoped Classical

local notation "Ω" => AlgebraicClosure ℚ
local notation "ι" => algebraMap ℚ Ω
local notation "QZ" => AddCircle (1 : ℚ)

variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] {n : ℕ}

/-- The canonical trace-kernel diagram (for a cyclic extension K/ℚ
and abelian variety E). The projection label is an embedding into Ω.
The generator corresponds to 1 in ZMod n; the shift moves the entry
at each embedding to the next one. -/
structure Hub (E : Points ℚ) (κ : Gal(K/ℚ) ≃* Multiplicative (ZMod n)) where
  tr : E.resB K ⟶ E
  trace : E.IsTrace tr

  proj : (K →ₐ[ℚ] Ω) → (E.resB K).HomOver E Ω
  proj_coord (i) : (proj i).onBase = E.resBCoord _ _ i.comp_algebraMap
  incl : (K →ₐ[ℚ] Ω) → E.HomOver (E.resB K) Ω
  incl_proj (i j) : incl i ≫ proj j = if i = j then 𝟙 _ else 0

  s : E.resB K ⟶ E.resB K
  shift (i) : s.bc ι ≫ proj i = proj (i.comp (κ.symm (Multiplicative.ofAdd (-1))).toAlgHom)
  d : E.resB K ⟶ Points.ker tr
  diff : d ≫ Points.kerι tr = s - 𝟙 _
  sa : Points.ker tr ⟶ Points.ker tr
  act : sa ≫ Points.kerι tr = Points.kerι tr ≫ s

namespace Hub

variable {E : Points ℚ} {κ : Gal(K/ℚ) ≃* Multiplicative (ZMod n)} (H : Hub E κ)

abbrev A := Points.ker H.tr

abbrev i : H.A ⟶ E.resB K := Points.kerι H.tr

/-- Also the relative kernel, for an intermediate field M. -/
structure Apex {M : Type} [Field M] [Algebra ℚ M] (e : M →ₐ[ℚ] K) where
  tr : E.resB K ⟶ E.resB M
  trace (x : (E.resB K).geom) (j : M →ₐ[ℚ] Ω) :
    E.resBCoord _ _ j.comp_algebraMap (tr.app ι x) =
      ∑ i : K →ₐ[ℚ] Ω with i.comp e = j, (H.proj i).onBase x
  sa : Points.ker tr ⟶ Points.ker tr
  act : sa ≫ Points.kerι tr = Points.kerι tr ≫ H.s

abbrev Apex.A {H : Hub E κ} {M : Type} [Field M] [Algebra ℚ M] {e : M →ₐ[ℚ] K}
    (T : H.Apex e) := Points.ker T.tr

/-- Cocycle for a trace fiber via a chosen geometric point b of it. -/
def IsLift (y : E.pts ℚ) (α : Galois ℚ → H.A.geom) (b : (E.resB K).geom) : Prop :=
  H.tr.app ι b = E.map ι rfl y ∧
  ∀ σ, H.i.app ι (α σ) = (E.resB K).act σ b - b

def IsTau (y : E.pts ℚ) (α : Galois ℚ → H.A.geom) : Prop :=
  ∃ b, H.IsLift y α b

/-- The trace fiber gives a class in Sha and it is x. -/
def IsTauClass {C : Completions ℚ} (y : E.pts ℚ) (x : Sel H.A C ⊤) : Prop :=
  ∃ α hα, H.IsTau y α ∧ Sel.shaCl α hα = x

/-- Product biextension. -/
def InducedX (P : BiLine E E) (Q : BiLine (E.resB K) (E.resB K)) : Prop :=
  ∀ i, (Q.bc ι).IsAdjoint (P.bc ι) (H.proj i) (H.incl i)

/-- Kernel biextension induced via the cyclic difference. -/
def InducedA (P : BiLine E E) (R : BiLine H.A H.A) : Prop :=
  ∃ Q, H.InducedX P Q ∧ R.IsAdjoint Q H.i H.d

def IsContact (C : Completions ℚ) (P : BiLine E E) (y z : E.pts ℚ) (v : QZ) : Prop :=
  ∃ R, H.InducedA P R ∧ ∃ c, R.IsPairing C c ∧
    ∃ x x', H.IsTauClass y x ∧ H.IsTauClass z x' ∧ c x x' = v

variable [NeZero n]

def slot (κ : Gal(K/ℚ) ≃* Multiplicative (ZMod n)) (o : K →ₐ[ℚ] Ω) (k : ZMod n) :
    K →ₐ[ℚ] Ω :=
  o.comp (κ.symm (Multiplicative.ofAdd k)).toAlgHom

def value (k : ZMod n) : QZ := ↑((k.val : ℚ) / n)

/-- Evaluation of a bridge F as a cyclic symbol over any field L.

For each point x of the trace fiber we measure relative to b, so
the coordinate is t with x = b + i(t). The character measures the
shift on slots, labeled starting at o. Frames for the symbol entry
are taken over (projection of x, z), Galois equivariantly; the
horizontal sum is compared with the rational frame h. -/
def Formula (P : BiLine E E) (y z : E.pts ℚ) (h : P.E (algebraMap ℚ ℚ))
    (R : BiLine H.A H.A) (α β : Galois ℚ → H.A.geom)
    (b : (E.resB K).geom) (F : R.Cochain) : Prop :=
  ∃ o : K →ₐ[ℚ] Ω, ∀ {L : Type} [Field L] [Algebra ℚ L]
    (j : Ω →ₐ[ℚ] AlgebraicClosure L)
    (x : (E.resB K).pts L), H.tr.app _ x = E.map (algebraMap ℚ L) rfl y →
    let g := algebraMap ℚ L
    let e := algebraMap L (AlgebraicClosure L)
    let X := E.resB K
    let x' := X.map e rfl x
    let S := P.bc g
    let Z := E.map (e.comp g) rfl z
    ∃ (t : (H.A.bc g).geom) (r : Galois L → Galois ℚ)
        (w : Galois L → ZMod n) (c : Galois L → Galois L → ℤ),
      x' = X.map j.toRingHom (g := e.comp g) j.comp_algebraMap b + H.i.app (e.comp g) t ∧
      (∀ σ k a, r σ (slot κ o k a) = slot κ o (k + w σ) a) ∧
      (∀ σ τ, (c σ τ : ℚ) = Quotient.out (value (w σ)) + Quotient.out (value (w τ)) -
        Quotient.out (value (w (σ * τ)))) ∧
      let fits (s : ZMod n → S.geom) :=
        (∀ k, S.pt (s k) = (((H.proj (slot κ o k)).mapOver j).onBase x', Z)) ∧
        (∀ σ k, S.act σ (s k) = s (k + w σ))
      (∃ s, fits s) ∧
      ∀ s, fits s → ∃ a : Lˣ,
        (S.h e).sum Z s = Units.map e.toMonoidHom a • P.map (e.comp g) rfl h ∧
        R.Gauge α β F g j.toRingHom j.comp_algebraMap r t a c

/-- Contact value v via the cyclic formula, with specified charges. -/
def Window (C : Completions ℚ) (P : BiLine E E) (y z : E.pts ℚ) (h : P.E (algebraMap ℚ ℚ))
    (cost : PlaceIndex ℚ → QZ) (v : QZ) : Prop :=
  P.pt h = (y,z) ∧
  ∃ R, H.InducedA P R ∧ ∃ c, R.IsPairing C c ∧
    ∃ α β b F hα hβ,
      H.IsLift y α b ∧ H.IsTau z β ∧
      c (Sel.shaCl α hα) (Sel.shaCl β hβ) = v ∧
      R.IsClosed α β F ∧ H.Formula P y z h R α β b F ∧
      ∀ p, R.Charge α β F C p (cost p)

/-- Well-definedness and cyclic formula. -/
structure Ok : Prop where
  av : H.A.IsAV
  tau {C : Completions ℚ} (y) {x x' : Sel H.A C ⊤} :
    H.IsTauClass y x → H.IsTauClass y x' → x = x'
  induced (P) : ∃ R, H.InducedA P R
  unique {P R R'} : H.InducedA P R → H.InducedA P R' → R.IsAdjoint R' (𝟙 _) (𝟙 _)
  dual {P R} : H.InducedA P R → P.IsDuality → R.IsDuality
  contact {C C' P y z v v'} :
    H.IsContact C P y z v → H.IsContact C' P y z v' → v = v'
  cyclic {C P y z v} :
    H.IsContact C P y z v →
    ∀ h, P.pt h = (y,z) → ∃ cost, H.Window C P y z h cost v

end Hub

def HubOk : Prop :=
  ∀ (E : Points ℚ), E.IsAV →
    ∀ (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
      (n : ℕ) [NeZero n] (κ : Gal(K/ℚ) ≃* Multiplicative (ZMod n)),
      Nonempty (Hub E κ) ∧ Subsingleton (Hub E κ) ∧ ∀ H : Hub E κ, H.Ok

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
