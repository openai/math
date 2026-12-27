module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SymPol.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Parity
import OAI.NumberTheory.BirchSwinnertonDyer.Polarization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LinearPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite

/-!
# Filling the lattice: Cassels–Tate on each twist
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.VII

open _root_.CategoryTheory CategoryTheory Function Common

variable {K F : Type} [Field K] [Field F] [Algebra K F] {A : AV K}

namespace SymPol

variable (p : SymPol A)

lemma cross_eq :
    GS.prodPull (𝟙 A.toGS) p.φ A.poincare.line.cl = A.crossCls p.L.cl :=
  p.cross.symm

variable [NumberField K] [Places K]

private lemma alt (x : A.Sha) : A.poincare.ct x (p.φ.onSha x) = 0 :=
  A.poincare.ct_alternating p.φ p.L p.cross_eq x

private lemma double (h : Odd p.degree) : Double (ntors A.Sha 2) :=
  (A.poincare_isDuality.double two p.φ (p.injective_two h (algebraMap K (AlgebraicClosure K))) (.inr p.alt)).tors_pow 1

lemma square [IsIso p.φ] : IsSquare (Nat.card A.Sha) := by
  apply Double.card_square
  let b := p.φ.onSha.compHom'.comp A.poincare.ct
  refine Double.alternating b p.alt (fun y hy => ?_)
  obtain ⟨z, hz⟩ := A.poincare_isDuality.divisible (p.φ.onSha y) hy (Nat.card A.dual.Sha)
  exact (GS.shaCongr (asIso p.φ)).injective (hz.symm.trans
    ((KilledBy.card _ z).trans (map_zero p.φ.onSha).symm))

lemma sharp (h : Odd p.degree) (d : Dry A) (c : Nat.card (S₂ A) = 2) :
    Sharp A := by
  have := Nat.finite_of_card_ne_zero (show Nat.card (S₂ A) ≠ 0 by rw [c]; decide)
  refine ⟨d, NoP.of_lev ?_⟩
  have le : Nat.card (ntors A.Sha 2) ≤ 2 :=
    (Nat.card_le_card_of_surjective _ (A.surjective_selObsLev 2)).trans c.le
  have pos : 0 < Nat.card (ntors A.Sha 2) := Nat.card_pos
  obtain ⟨k, hk⟩ := (p.double h).card_square
  have eq : Nat.card (ntors A.Sha 2) = 1 := by
    have : k < 2 := by
      by_contra! he
      exact (by decide : ¬ 2*2 ≤ 2) ((Nat.mul_le_mul he he).trans (hk ▸ le))
    interval_cases k <;> omega
  exact (Nat.card_eq_one_iff_unique.mp eq).1

end SymPol

variable {χ : BSDSpec.P8.VII.Char Gal(F/K)} (T : Form A χ)

local notation "i₀" => algebraMap K F

def Form.Compatible (p : SymPol A) (q : SymPol T.B) : Prop :=
  (q.L.bc i₀).cl = T.φ.hom.space.pullCls (p.L.bc i₀).cl

section
variable [NumberField K] [NumberField F] [IsGalois K F]

lemma Form.compatible (p : SymPol A) : ∃ q : SymPol T.B, T.Compatible p q ∧ q.degree = p.degree ∧
    (IsIso p.φ → IsIso q.φ) := by
  obtain ⟨q, d, h, -, c⟩ := p.twist T.φ (fun g => by
    rw [T.gal]
    rcases Int.units_eq_one_or (χ g) with e|e
    · left; simp [e]
    · right; simp [e])
  exact ⟨q, c, d, h⟩

variable [Places K] [Places F]

lemma Ray.weave (r : Ray A F) (p : SymPol A) (h : Odd p.degree) : Woven A F where
  toRay := r
  formSharp T := by
    obtain ⟨q, -, d, -⟩ := T.compatible p
    exact q.sharp (d.symm ▸ h) (T.dry r.dryW) (r.form_card T)

end

namespace Translate

open GS GS.Var

lemma polar (L : LineBundle A.space) (a : L.IsAmpleClosed) (f : A.Hom A.dual)
    (e : prodPull (𝟙 A.toGS) f A.poincare.line.cl = A.crossCls L.cl) :
    AV.IsPolarization f := by
  constructor
  · rw [Biext.isAdjoint_iff]
    change prodPull (𝟙 A.toGS) f A.poincare.line.cl =
      swapCls _ _ (prodPull (𝟙 A.toGS) f A.poincare.line.cl)
    rw [e, swap_cross]
  · apply (AV.ample_symmetrization a).of_cl_eq
    change _ = pairCls (gen _) (gen _) (prodPull (𝟙 A.toGS) f A.poincare.line.cl)
    rw [e, (A.cubical L.cl).diagonal_cross]; rfl

private lemma adjust {B : AV K} (P : Biext A.toGS B.toGS) (f : A.Hom B) :
    prodPull (𝟙 A.toGS) (f ≫ P.linear) A.poincare.line.cl =
      prodPull (𝟙 A.toGS) f P.line.cl := by
  have h := Biext.isAdjoint_iff.mp P.linear_isAdjoint
  change prodPull (𝟙 A.toGS) f
    (prodPull (𝟙 A.toGS) P.linear A.poincare.line.cl) = _
  rw [show prodPull (𝟙 A.toGS) P.linear A.poincare.line.cl = P.line.cl from h]

open BSDSpec.Abelian BSDSpec.P8.VII

private lemma from_pair (B : AV K) (P : BiLine A.spec B.spec) (u : A.spec ⟶ B.spec)
    (m : Line A.spec) (hp : P.IsDuality) (s : m.Symmetric) (a : m.Ample) (e : P.Induced u m) :
    ∃ p : SymPol A, p.degree = Nat.card (u.app (algebraMap K (AlgebraicClosure K))).ker := by
  obtain ⟨P, rfl⟩ := Biext.spec_surjective (G := A.toGS) (H := B.toGS) P
  obtain ⟨u, rfl⟩ := spec_surjective u
  obtain ⟨L, h⟩ := m.exists_models
  have iso : IsIso P.linear := P.isDuality_iff.mp (P.spec_isDuality.mp hp)
  have eq := (adjust P u).trans ((h.induced P u).mp e)
  have am := h.ample.mp a
  refine ⟨⟨_, _, polar L am _ eq, am, h.symmetric.mp s, eq.symm⟩, ?_⟩
  let r := algebraMap K (AlgebraicClosure K)
  change Nat.card ((u ≫ P.linear).app r).ker = Nat.card (u.app r).ker
  rw [show ((u ≫ P.linear).app r).ker = (u.app r).ker from
    SetLike.ext fun x => map_eq_zero_iff (P.linear.app r) (GS.isoPt (asIso P.linear) r).injective]

private lemma obtain_pol (p : Theta A.spec) : ∃ q : SymPol A, q.degree = p.degree :=
  from_pair p.av.av p.P p.f p.line p.universal p.symmetric p.ample p.relation

end Translate
end BSD.P8.VII

open BSD BSD.Common BSD.P8.VII

namespace BSDSpec.P8.VII

open Abelian

theorem criterion : Criterion := by
  intro K F _ _ _ _ _ h X av p hp hd C hs hv
  have : IsGalois K F := h.1
  let := C.places
  let := (Completions.nonempty F).some.places
  let A := av.av
  obtain ⟨q, hq⟩ := Translate.obtain_pol (A := A) p
  have r : Ray A F := ray_spec (A := A) h.2 hd C hs hv q (hq.symm ▸ hp)
  exact (r.weave q (hq.symm ▸ hp)).regular

end BSDSpec.P8.VII

end OAI.NumberTheory.BirchSwinnertonDyer
