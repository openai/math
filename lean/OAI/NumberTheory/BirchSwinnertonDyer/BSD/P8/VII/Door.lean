module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelSub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Forms
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.NOS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Congruence.Congruence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FormalBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerMod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation

/-!
# The common V=A[2] of all twists

Over K and over any field over K (e.g. a completion),
the label-fixed two-torsion in W canonically identifies
the two-torsion of the twist with that of A.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open CategoryTheory Function Common

def two : Nat.Primes := ⟨2, by decide⟩
abbrev d₂ : Slice := Slice.lev 2

variable {K : Type} [Field K] (A : AV K)

abbrev V := d₂.rep A.galPts
abbrev inc : V A ⟶ A.galPts := d₂.incl _
abbrev Vmap {A B : AV K} (f : A.Hom B) : V A ⟶ V B := d₂.repMap f.onGalPts

variable {L : Type} [NontriviallyNormedField L] [LocalFld L] (B : AV L)

section
variable (oddly : ((2 : ℕ) : LocalRes L) ≠ 0)
include oddly

lemma nos : B.Good ↔
    ∀ n : ℕ, ∀ x : B.galPts, (2 : ℕ)^n • x = 0 →
      ∀ σ ∈ localInertia L, B.galPts.ρ σ x = x := by
  constructor
  · intro good n x hx σ hσ
    obtain ⟨y, hy⟩ := B.surjective_proj two n ⟨x, hx⟩
    have e : B.ρT two σ = 1 := B.localUnram_ρT good two oddly hσ
    have eq : B.galPts.ρ σ (y n) = y n := congr($(e) y n)
    rwa [show y n = x from congrArg Subtype.val hy] at eq
  · intro h
    refine (B.good_iff two oddly).mpr fun σ hσ => ?_
    have e : B.ρT two σ = 1 := LinearMap.ext fun y => Tate.ext fun n =>
      h n (y n) (Tate.proj n y).property σ hσ
    refine LinearMap.ext fun z => ?_
    induction z using _root_.TensorProduct.inductionOn with
    | add => simp_all only [map_add]
    | tmul => rw [GS.ρV_tmul, e]; rfl

namespace Door

omit oddly in
lemma reduction : Surjective B.reducePts := by
  obtain ⟨π, hπ⟩ := LocalFld.exists_uniformizer L
  have h := (LocalFld.span_eq_maximalIdeal L).mpr hπ
  have := isAdicComplete_principal_localInt π
    (by intro e; rw [e, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm)
    ((LocalInt.mem_maximalIdeal_iff (x:=π)).mp (by rw [← h]; exact Ideal.mem_span_singleton_self _))
  intro y
  obtain ⟨x, hx⟩ := Neron.Congruence.residue_surjective B.localNeron.scheme π h y
  exact ⟨_, (B.reducePts_points x).trans hx⟩

end Door

omit oddly in
lemma quiet [CharZero K] (h : ∀ x : A.pts K, (2 : ℕ) • x = 0 → x = 0)
    (x : V A) (hx : ∀ σ, (V A).ρ σ x = x) : x = 0 := by
  let y : A.galPts.invariants := ⟨x.val, fun σ => congrArg Subtype.val (hx σ)⟩
  let e := A.galPointEquiv.symm
  have : e y = 0 := h _ (by rw [← map_nsmul, show (2 : ℕ) • y = 0 from Subtype.ext x.property, map_zero])
  exact Subtype.ext (congrArg (fun t : A.galPts.invariants => t.val)
    (e.injective (this.trans (map_zero e).symm)))

end

variable {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F] [CharZero K]
local notation "G" => Gal(F/K)
local notation "W" => Weil F A

namespace Form

variable {A} {χ : BSDSpec.P8.VII.Char Gal(F/K)} (T : Form A χ)

lemma sign {D : Type} [AddCommGroup D] (u : ℤˣ) {x : D} (hx : (2 : ℕ) • x = 0) :
    (u : ℤ) • x = x := by
  rcases Int.units_eq_one_or u with rfl|rfl
  · simp
  simp [neg_eq_iff_add_eq_zero, ← two_smul ℕ, hx]

variable {R : Type} [CommRing R] (i : K →+* R)

lemma label_fixed {x : T.B.pt i} (h : (2 : ℕ) • x = 0) (g : G) :
    (label A g).app i (T.β.app i x) = T.β.app i x := by
  rw [T.β_label_app]
  apply sign
  rw [← map_nsmul, h, map_zero]

variable [IsGalois K F]

lemma of_fixed {x : (W).pt i} (h : (2 : ℕ) • x = 0)
    (hx : ∀ g, (label A g).app i x = x) :
    ∃ y, T.β.app i y = x ∧ (2 : ℕ) • y = 0 := by
  obtain ⟨y, rfl⟩ := T.β_range i (fun g => (hx g).trans (sign _ h).symm)
  refine ⟨_, rfl, T.β_injective i ?_⟩
  rw [map_nsmul, h, map_zero]

variable {D : Type} [Field D] (k : K →+* D)

abbrev branch : V (T.B.bc k) ⟶ V ((W).bc k) :=
  Vmap (T.β.bc k)

local notation "i₂" => RingHom.comp (algebraMap D (AlgebraicClosure D)) k

lemma injective_branch : Injective (T.branch k) :=
  fun _ _ h => Subtype.ext (T.β_injective i₂ congr($(h).val))

private lemma common_hom {ψ : BSDSpec.P8.VII.Char Gal(F/K)} (U : Form A ψ) :
    ∃ e, e ≫ U.branch k = T.branch k := by
  choose f hf using fun (x : V (T.B.bc k)) =>
    show ∃ y, U.branch k y = T.branch k x from by
      obtain ⟨y,hy,hy'⟩ := U.of_fixed i₂ (T.branch k x).property (T.label_fixed i₂ x.property)
      exact ⟨⟨y,hy'⟩,Subtype.ext hy⟩
  have hi := U.injective_branch k
  refine ⟨⟨⟨⟨f, fun x y => hi ?_⟩, fun r x => hi ?_⟩, fun σ x => hi ?_,
    continuous_of_discreteTopology⟩, CRep.hom_ext hf⟩
  · rw [hf, map_add, map_add, hf, hf]
  · change U.branch k (f (r • x)) = U.branch k (r • f x)
    rw [hf, map_smul, map_smul, hf]
  · change U.branch k (f _) = U.branch k ((V (U.B.bc k)).ρ σ (f x))
    rw [hf, (T.branch k).comm, (U.branch k).comm, hf]

lemma common_V :
    ∃ e : V (T.B.bc k) ≅ V (A.bc k),
      e.hom ≫ (trivialForm A).branch k = T.branch k := by
  let U := trivialForm (F := F) A
  obtain ⟨f,hf⟩ := T.common_hom k U
  obtain ⟨g,hg⟩ := U.common_hom k T
  refine ⟨⟨f,g,?_,?_⟩, hf⟩
  · have : (f ≫ g) ≫ T.branch k = T.branch k := by rw [Category.assoc,hg,hf]
    exact CRep.hom_ext fun x => T.injective_branch k congr($this x)
  · have : (g ≫ f) ≫ U.branch k = U.branch k := by rw [Category.assoc,hf,hg]
    exact CRep.hom_ext fun x => U.injective_branch k congr($this x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Form
