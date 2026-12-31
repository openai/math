module

public import OAI.NumberTheory.Langlands.AG.QuasiAffine
public import OAI.NumberTheory.Langlands.AG.QC.Generated

/-!
# API for ampleness

Assume `[AmpleAPI]` in users of this interface. The closure theorem
`ampleAPI` will discharge it.
-/

public section

open CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.AG

open Space QC

class AmpleAPI : Prop where
  of_iso {k : Type} [CommRing k] {X : Space k} {L M : Line X} :
    Ample L → (L.sheaf ≅ M.sheaf) → Ample M
  pow_iff {k : Type} [CommRing k] {X : Space k} {L : Line X} {n : ℤ} :
    0 < n → (Ample (L.pow n) ↔ Ample L)
  qcSepScheme {k : Type} [CommRing k] {X : Space k} {L : Line X} :
    Ample L → QcSepScheme X

  is_affine_ample {k : Type} [CommRing k] {X : Space k} :
    IsAffine X → ∀ L, Ample (X := X) L
  pull_affine {k : Type} [CommRing k] {X Y : Space k} {g : Y ⟶ X} {L : Line X} :
    Ample L → Affine g → Ample (L.pull g)

  basis {k : Type} [CommRing k] {X : Space k} {L : Line X} :
    Ample L → ∀ {p : X.Pt} {U : Set X.Pt}, IsOpen U → p ∈ U →
      ∃ (n : ℤ) (s : (L.pow n).sheaf.Sec), 0 < n ∧ p ∈ s.nonvanishing ∧
        s.nonvanishing ⊆ U ∧ IsAffine s.away.space

  eventually_generated {k : Type} [CommRing k] {X : Space k} {L : Line X} {F : QC X} :
    Ample L → F.IsFinite →
      ∀ᶠ n : ℤ in atTop, (F.twist L n).Generated
  eventually_line {k : Type} [CommRing k] {X : Space k} {L : Line X} :
    Ample L → ∀ M : Line X,
      ∀ᶠ n : ℤ in atTop, Ample (M.mul (L.pow n))

  mul_generated {k : Type} [CommRing k] {X : Space k} {L M : Line X} :
    Ample L → M.sheaf.Generated → Ample (L.mul M)
  mul {k : Type} [CommRing k] {X : Space k} {L M : Line X} :
    Ample L → Ample M → Ample (L.mul M)

  generated_finite {k : Type} [CommRing k] {X : Space k} {F : QC X} :
    ∀ [IsScheme X] [CompactSpace X.Pt],
      F.Generated → F.IsFinite → ∃ (d : ℕ) (s : Fin d → F.Sec), Generates s

  rel_of_iso {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L M : Line X} :
    RelAmple f L → (L.sheaf ≅ M.sheaf) → RelAmple f M
  rel_pow_iff {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X} {n : ℤ} :
    0 < n → (RelAmple f (L.pow n) ↔ RelAmple f L)
  rel_quasiCompact {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X} :
    RelAmple f L → QuasiCompact f
  rel_separated {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X} :
    RelAmple f L → Separated f
  rel_mul_generated {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L M : Line X} :
    RelAmple f L → M.sheaf.Generated → RelAmple f (L.mul M)
  rel_mul {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L M : Line X} :
    RelAmple f L → RelAmple f M → RelAmple f (L.mul M)

  rel_of_comp {k : Type} [CommRing k] {X Y Z : Space k} {f : X ⟶ Y} {h : Y ⟶ Z} {L : Line X} :
    RelAmple (f ≫ h) L → Separated h → RelAmple f L
  relAmple {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X} :
    Ample L → Separated (toPt Y) → RelAmple f L

  rel_of_local {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X} :
    RelZariski f →
      (∀ p : Y.Pt, ∃ (U : Space k) (j : U ⟶ Y),
        OpenImm j ∧ p ∈ Set.range (ptMap j) ∧ RelAmple (pb.snd f j) (L.pull (pb.fst f j))) →
      RelAmple f L

  rel_mul_pull {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X} :
    RelAmple f L → ∀ N : Line Y, RelAmple f (L.mul (N.pull f))
  rel_eventually_line {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X} :
    RelAmple f L → ∀ [IsScheme Y] [CompactSpace Y.Pt],
      ∀ M : Line X, ∀ᶠ n : ℤ in atTop, RelAmple f (M.mul (L.pow n))

  rel_eventually_ample {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X}
      {N : Line Y} :
    RelAmple f L → Ample N →
      ∀ᶠ n : ℤ in atTop, Ample (L.mul ((N.pull f).pow n))
  rel_eventually_comp {k : Type} [CommRing k] {X Y Z : Space k} {f : X ⟶ Y} {h : Y ⟶ Z}
      {L : Line X} {N : Line Y} :
    RelAmple f L → RelAmple h N →
      ∀ [IsScheme Z] [CompactSpace Z.Pt], ∀ᶠ n : ℤ in atTop,
        RelAmple (f ≫ h) (L.mul ((N.pull f).pow n))

  rel_pb_mul {k : Type} [CommRing k] {W X Y Z : Space k} {i : X ⟶ Z} {h : Y ⟶ Z}
      {L : Line X} {N : Line Y} :
    RelAmple i L → RelAmple h N →
      ∀ {a : W ⟶ X} {b : W ⟶ Y}, IsPullback a b i h →
        RelAmple (a ≫ i) ((L.pull a).mul (N.pull b))

  is_quasi_affine_ample {k : Type} [CommRing k] {X : Space k} :
    IsQuasiAffine X → ∀ L, Ample (X := X) L
  is_quasi_affine_generated {k : Type} [CommRing k] {X : Space k} :
    IsQuasiAffine X → ∀ F : QC X, F.Generated
  is_quasi_affine_openImm {k : Type} [CommRing k] {X : Space k} :
    IsQuasiAffine X → ∃ (A : CommAlgCat.{0} k) (j : X ⟶ Spec A), OpenImm j

  is_affine_isQuasiAffine {k : Type} [CommRing k] {X : Space k} :
    IsAffine X → IsQuasiAffine X
  affine_quasiAffine {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} :
    Affine f → QuasiAffine f
  immersion_quasiAffine {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} :
    Immersion f → QuasiCompact f → QuasiAffine f
  quasi_affine_comp {k : Type} [CommRing k] {X Y Z : Space k} {f : X ⟶ Y} {h : Y ⟶ Z} :
    QuasiAffine f → QuasiAffine h → QuasiAffine (f ≫ h)
  quasi_affine_relAmple {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} :
    QuasiAffine f → ∀ L, RelAmple f L
  rel_pull {k : Type} [CommRing k] {X Y Z : Space k} {f : X ⟶ Y} {h : Y ⟶ Z} {N : Line Y} :
    RelAmple h N → QuasiAffine f → RelAmple (f ≫ h) (N.pull f)
  pull {k : Type} [CommRing k] {X Y : Space k} {g : Y ⟶ X} {L : Line X} :
    Ample L → QuasiAffine g → Ample (L.pull g)
  pull_open {k : Type} [CommRing k] {X Y : Space k} {g : Y ⟶ X} {L : Line X} :
    Ample L → OpenImm g → CompactSpace Y.Pt → Ample (L.pull g)

  rel_affine_away {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X} :
    RelAmple f L → UniversallyClosed f →
      ∀ s : L.sheaf.Sec, Affine (s.away.ι ≫ f)
  rel_affine_of_finite {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X} :
    RelAmple f L → UniversallyClosed f → ∀ [IsScheme Y],
      (∀ p : Y.Pt, ∃ q, p ⤳ q ∧ (ptMap f ⁻¹' {q}).Finite) → Affine f

  avoid {k : Type} [CommRing k] {X : Space k} {L : Line X} :
    Ample L → ∀ {S U : Set X.Pt}, S.Finite → IsOpen U → S ⊆ U →
      ∃ (n : ℤ) (s : (L.pow n).sheaf.Sec), 0 < n ∧ S ⊆ s.nonvanishing ∧ s.nonvanishing ⊆ U

alias Ample.of_iso := AmpleAPI.of_iso
alias Ample.pow_iff := AmpleAPI.pow_iff
alias Ample.qcSepScheme := AmpleAPI.qcSepScheme
alias IsAffine.ample := AmpleAPI.is_affine_ample
alias Ample.pull_affine := AmpleAPI.pull_affine
alias Ample.basis := AmpleAPI.basis
alias Ample.eventually_generated := AmpleAPI.eventually_generated
alias Ample.eventually_line := AmpleAPI.eventually_line
alias Ample.mul_generated := AmpleAPI.mul_generated
alias Ample.mul := AmpleAPI.mul
alias QC.Generated.finite := AmpleAPI.generated_finite
alias RelAmple.of_iso := AmpleAPI.rel_of_iso
alias RelAmple.pow_iff := AmpleAPI.rel_pow_iff
alias RelAmple.quasiCompact := AmpleAPI.rel_quasiCompact
alias RelAmple.separated := AmpleAPI.rel_separated
alias RelAmple.mul_generated := AmpleAPI.rel_mul_generated
alias RelAmple.mul := AmpleAPI.rel_mul
alias RelAmple.of_comp := AmpleAPI.rel_of_comp
alias Ample.relAmple := AmpleAPI.relAmple
alias RelAmple.of_local := AmpleAPI.rel_of_local
alias RelAmple.mul_pull := AmpleAPI.rel_mul_pull
alias RelAmple.eventually_line := AmpleAPI.rel_eventually_line
alias RelAmple.eventually_ample := AmpleAPI.rel_eventually_ample
alias RelAmple.eventually_comp := AmpleAPI.rel_eventually_comp
alias RelAmple.pb_mul := AmpleAPI.rel_pb_mul
alias IsQuasiAffine.ample := AmpleAPI.is_quasi_affine_ample
alias IsQuasiAffine.generated := AmpleAPI.is_quasi_affine_generated
alias IsQuasiAffine.openImm := AmpleAPI.is_quasi_affine_openImm
alias IsAffine.isQuasiAffine := AmpleAPI.is_affine_isQuasiAffine
alias Affine.quasiAffine := AmpleAPI.affine_quasiAffine
alias Immersion.quasiAffine := AmpleAPI.immersion_quasiAffine
alias QuasiAffine.comp := AmpleAPI.quasi_affine_comp
alias QuasiAffine.relAmple := AmpleAPI.quasi_affine_relAmple
alias RelAmple.pull := AmpleAPI.rel_pull
alias Ample.pull := AmpleAPI.pull
alias Ample.pull_open := AmpleAPI.pull_open
alias RelAmple.affine_away := AmpleAPI.rel_affine_away
alias RelAmple.affine_of_finite := AmpleAPI.rel_affine_of_finite
alias Ample.avoid := AmpleAPI.avoid

variable [AmpleAPI] {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X} {n : ℤ}

lemma Ample.pow (h : Ample L) (hn : 0 < n) : Ample (L.pow n) :=
  (pow_iff hn).mpr h

lemma Ample.of_pow (h : Ample (L.pow n)) (hn : 0 < n) : Ample L :=
  (pow_iff hn).mp h

lemma RelAmple.pow (h : RelAmple f L) (hn : 0 < n) : RelAmple f (L.pow n) :=
  (pow_iff hn).mpr h

lemma RelAmple.of_pow (h : RelAmple f (L.pow n)) (hn : 0 < n) : RelAmple f L :=
  (pow_iff hn).mp h

lemma Ample.separated (h : Ample L) : Separated (toPt X) :=
  letI := h.qcSepScheme
  QcSepScheme.separated

lemma QuasiProjMap.separated (h : QuasiProjMap f) : Separated f :=
  h.exists_relAmple.elim fun _ h ↦ h.separated

lemma QuasiProjMap.qcSepScheme (h : QuasiProjMap f) (hy : IsAffine Y) : QcSepScheme X :=
  (h.exists_ample hy).elim fun _ h ↦ h.qcSepScheme

lemma QuasiAffine.quasiCompact (h : QuasiAffine f) : QuasiCompact f :=
  h.relAmple_one.quasiCompact

lemma QuasiAffine.separated (h : QuasiAffine f) : Separated f :=
  h.relAmple_one.separated

lemma QuasiProjMap.qp (h : QuasiProjMap (toPt X)) : QP X :=
  letI := h.qcSepScheme ⟨_, ⟨(ptIso k).symm⟩⟩
  { quasiProjMap := h }

lemma ProjMap.qp (h : ProjMap (toPt X)) : QP X :=
  h.quasiProjMap.qp

end OAI.NumberTheory.Langlands.AG
