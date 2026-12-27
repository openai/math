module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero

/-!
# Variant `galAt`

Allows specifying source and target embeddings; equalities as hypotheses.
Defeq original `gal` when equalities are reflexivity; BC via `galAt_bc`;
`galAt_via` formula with `ptTransport`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory Filter

variable {R S k K : Type} [CommRing R] [CommRing S]
variable [Field k] [Field K] [IsAlgClosed k] [IsAlgClosed K]

namespace Dia

variable (D : Dia (QP R)) {E L : Dia (QP R)}

/-- Galois comparison at specified endpoints. -/
def galAt (A : Type) [CommRing A] [GalTag A] (r : R →+* k) (σ τ : k →+* ℂ)
    {a b : R →+* ℂ} (ha : σ.comp r = a) (hb : τ.comp r = b) :
    ((D.pt a).B A).Hom ((D.pt b).B A) :=
  ha ▸ hb ▸ D.gal A r σ τ

variable (r : R →+* k) (σ τ υ : k →+* ℂ) {a b c : R →+* ℂ}
variable (ha : σ.comp r = a) (hb : τ.comp r = b) (hc : υ.comp r = c)

variable (A : Type) [CommRing A] [GalTag A]

lemma galAt_rfl : D.galAt A r σ τ rfl rfl = D.gal A r σ τ := rfl

lemma galAt_linear : (D.galAt A r σ τ ha hb).Linear A := by
  subst a b; exact D.gal_linear r σ τ A

lemma galAt_smul (i : A) (x) :
    D.galAt A r σ τ ha hb (i • x) = i • D.galAt A r σ τ ha hb x :=
  D.galAt_linear r σ τ ha hb A i x

lemma galAt_self (x) : D.galAt A r σ σ ha ha x = x := by
  subst a; exact D.gal_self r σ A x

lemma galAt_galAt (x) :
    D.galAt A r τ υ hb hc (D.galAt A r σ τ ha hb x) = D.galAt A r σ υ ha hc x := by
  subst a b c; exact D.gal_gal r σ τ υ A x

lemma galAt_inverse (x) :
    D.galAt A r τ σ hb ha (D.galAt A r σ τ ha hb x) = x := by
  rw [galAt_galAt, galAt_self]

lemma galAt_bijective : Function.Bijective (D.galAt A r σ τ ha hb) := by
  subst a b; exact D.gal_bijective r σ τ A

lemma galAt_extend (i : k →+* K) (σ τ : K →+* ℂ)
    (ha : σ.comp (i.comp r) = a) (hb : τ.comp (i.comp r) = b) :
    D.galAt A (i.comp r) σ τ ha hb = D.galAt A r (σ.comp i) (τ.comp i) ha hb := by
  subst a b; exact D.gal_extend r i σ τ A

lemma galAt_bc (j : R →+* S) (r : S →+* k)
    {a b : S →+* ℂ} (ha : σ.comp r = a) (hb : τ.comp r = b) :
    (D.bc j).galAt A r σ τ ha hb =
    D.galAt A (r.comp j) σ τ (congrArg (·.comp j) ha) (congrArg (·.comp j) hb) := by
  subst a b; exact D.gal_bc σ τ A j r

lemma galAt_congr {r' : R →+* k} {σ' τ' : k →+* ℂ}
    {ha' : σ'.comp r' = a} {hb' : τ'.comp r' = b}
    (hr : r = r') (hσ : σ = σ') (hτ : τ = τ') :
    D.galAt A r σ τ ha hb = D.galAt A r' σ' τ' ha' hb' := by
  subst r σ τ; rfl

lemma galAt_via (x) :
    D.galAt A r σ τ ha hb x =
    (D.ptTransport hb.symm).hom.B A
      (D.gal A r σ τ ((D.ptTransport ha).hom.B A x)) := by
  subst a b
  simp only [ptTransport_rfl, Iso.hom_refl, Hom.B, Hom.ev_id]
  rfl

lemma galAt_eq_gact (r : R →+* Qbar) {g : GalAbs ℚ} (h : g ∈ fixer r) :
    D.galAt A r qbarComplex.toRingHom (arch g.toAlgHom.toRingHom) (a := arch r) rfl
      (congrArg arch ((mem_fixer r g).mp h)) = D.gact r A g := by
  ext x
  rw [gact_of_mem_fixer _ _ _ h, galAt_via, ptTransport_rfl, Iso.hom_refl]
  simp only [Hom.B, Hom.ev_id]
  rfl

variable {D}

lemma galAt_naturality {n : ℤ} (f : D.Hom E n) (x) :
    D.galAt A r σ τ ha hb ((f.pt a).B A x) =
    (f.pt b).B A (E.galAt A r σ τ ha hb x) := by
  subst a b; exact gal_naturality r σ τ f A x

lemma galAt_ptPair (p : Theory.PairRule D E L) (x y) :
    L.galAt A r σ τ ha hb (p.ptPair a A x y) =
    p.ptPair b A (D.galAt A r σ τ ha hb x) (E.galAt A r σ τ ha hb y) := by
  subst a b; exact p.gal_ptPair r σ τ A x y

variable (D) {A}

lemma extB_galAt {B : Type} [CommRing B] [GalTag B] (i : A →+* B) (x) :
    (D.pt b).extB i (D.galAt A r σ τ ha hb x) =
    D.galAt B r σ τ ha hb ((D.pt a).extB i x) := by
  subst a b; exact D.extB_gal r σ τ i x

lemma coeff_galAt {A B : Type} [CommRing A] [CommRing B] [Finite A] [Finite B]
    (i : A →+ B) (x) :
    (D.pt b).coeff i (D.galAt A r σ τ ha hb x) =
    D.galAt B r σ τ ha hb ((D.pt a).coeff i x) := by
  subst a b; exact D.coeff_gal r σ τ i x

private lemma slide
    (h : ∀ (c : D.Close (τ.comp r) (σ.comp r)) x, D.gal A r σ τ x = c.atId.B A x) :
    ∀ (c : D.Close b a) x, D.galAt A r σ τ ha hb x = c.atId.B A x := by
  subst a b; exact h

lemma eventually_galAt_self {I : Type*} {f : Filter I}
    (A : Type) [CommRing A] [Finite A]
    (g : I → k →+* ℂ) (hg : ∀ x, ∀ᶠ i in f, g i x = σ x) :
    ∀ᶠ i in f, ∀ (e : (g i).comp r = a) x, D.galAt A r σ (g i) ha e x = x := by
  filter_upwards [D.eventually_gal_close r σ A g hg] with i h
  intro e x
  rw [D.slide r σ (g i) ha e h (.refl D a), Close.atId, Close.ptHom_refl]
  change (D.pt a).id.B A x = x
  rw [Hom.B, Hom.ev_id]
  rfl

end Dia

namespace QP
open Sing

variable (X : QP R) {Y : QP R}

abbrev galAt (A : Type) [CommRing A] [GalTag A] (r : R →+* k) (σ τ : k →+* ℂ)
    {a b : R →+* ℂ} (ha : σ.comp r = a) (hb : τ.comp r = b) :
    (X.B a A).Hom (X.B b A) :=
  (Dia.of X).galAt A r σ τ ha hb

variable (r : R →+* k) (σ τ υ : k →+* ℂ) {a b c : R →+* ℂ}
variable (ha : σ.comp r = a) (hb : τ.comp r = b) (hc : υ.comp r = c)

variable (A : Type) [CommRing A] [GalTag A]

lemma galAt_rfl : X.galAt A r σ τ rfl rfl = X.gal A r σ τ := rfl

lemma galAt_linear : (X.galAt A r σ τ ha hb).Linear A := by
  subst a b; exact X.gal_linear r σ τ A

lemma galAt_smul (i : A) (x) :
    X.galAt A r σ τ ha hb (i • x) = i • X.galAt A r σ τ ha hb x :=
  X.galAt_linear r σ τ ha hb A i x

lemma galAt_self (x) : X.galAt A r σ σ ha ha x = x := by
  subst a; exact X.gal_self r σ A x

lemma galAt_galAt (x) :
    X.galAt A r τ υ hb hc (X.galAt A r σ τ ha hb x) = X.galAt A r σ υ ha hc x := by
  subst a b c; exact X.gal_gal r σ τ υ A x

lemma galAt_inverse (x) :
    X.galAt A r τ σ hb ha (X.galAt A r σ τ ha hb x) = x := by
  rw [galAt_galAt, galAt_self]

lemma galAt_bijective : Function.Bijective (X.galAt A r σ τ ha hb) := by
  subst a b; exact X.gal_bijective r σ τ A

lemma galAt_extend (i : k →+* K) (σ τ : K →+* ℂ)
    (ha : σ.comp (i.comp r) = a) (hb : τ.comp (i.comp r) = b) :
    X.galAt A (i.comp r) σ τ ha hb = X.galAt A r (σ.comp i) (τ.comp i) ha hb := by
  subst a b; exact X.gal_extend r A i σ τ

lemma galAt_bc (j : R →+* S) (r : S →+* k)
    {a b : S →+* ℂ} (ha : σ.comp r = a) (hb : τ.comp r = b) :
    (X.bc j).galAt A r σ τ ha hb =
    X.galAt A (r.comp j) σ τ (congrArg (·.comp j) ha) (congrArg (·.comp j) hb) := by
  subst a b; exact X.gal_bc σ τ A j r

lemma galAt_eq_gact (r : R →+* Qbar) {g : GalAbs ℚ} (h : g ∈ fixer r) :
    X.galAt A r qbarComplex.toRingHom (arch g.toAlgHom.toRingHom) (a := arch r) rfl
      (congrArg arch ((mem_fixer r g).mp h)) = X.gact r A g :=
  Dia.galAt_eq_gact (.of X) A r h

lemma galAt_bCnst (i : A) :
    X.galAt A r σ τ ha hb (bCnst _ A i) = bCnst _ A i := by
  subst a b; exact X.gal_bCnst r σ τ A i

lemma galAt_bCup (x y) :
    X.galAt A r σ τ ha hb (bCup _ A x y) =
    bCup _ A (X.galAt A r σ τ ha hb x) (X.galAt A r σ τ ha hb y) := by
  subst a b; exact X.gal_bCup r σ τ A x y

lemma galAt_B {X : QP R} (f : X ⟶ Y) (x) :
    X.galAt A r σ τ ha hb (f.B a A x) = f.B b A (Y.galAt A r σ τ ha hb x) := by
  subst a b; exact gal_B r σ τ A f x

variable {A}

lemma bCoeff_galAt {B : Type} [CommRing B] [GalTag B] (i : A →+* B) (x) :
    bCoeff _ i.toAddMonoidHom (X.galAt A r σ τ ha hb x) =
    X.galAt B r σ τ ha hb (bCoeff _ i.toAddMonoidHom x) := by
  subst a b; exact X.bCoeff_gal r σ τ i x

lemma bCoeff_galAt_fin {A B : Type} [CommRing A] [CommRing B] [Finite A] [Finite B]
    (i : A →+ B) (x) :
    bCoeff _ i (X.galAt A r σ τ ha hb x) =
    X.galAt B r σ τ ha hb (bCoeff _ i x) := by
  subst a b; exact X.bCoeff_gal_fin r σ τ i x

open Common
open scoped Analytic

-- Also in Winding for gal; same argument.
lemma bAtPt_galAt (x : X.space.pt r) (z : X.B a A) :
    bAtPt (X.space.map τ hb x) (X.galAt A r σ τ ha hb z) = bAtPt (X.space.map σ ha x) z := by
  subst a b
  let T := trivial k
  let f : T ⟶ X.bc r := T.const x
  have h := gal_B (.id k) σ τ A f z
  have : Nonempty (T.pt (τ.comp (.id k))) := ⟨()⟩
  apply bCnst_injective (T.pt (τ.comp (.id k))) A
  rw [← bPull_const, ← gal_bCnst T (.id k) σ τ A, ← bPull_const]
  exact h.symm

end QP

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
