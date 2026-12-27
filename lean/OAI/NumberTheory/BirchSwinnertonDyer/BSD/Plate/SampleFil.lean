module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PathTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.PathFTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cabin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoDual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeHodge

/-!
# Absolute path realization tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath ExtQ Mesh
open scoped Common.Analytic TensorProduct

namespace Cord

namespace Duel

variable {X Y : Cord meshQ}
variable {f : X.space →ₗ[ℚ] Y.space →ₗ[ℚ] ℚ}
variable (h : X.Duel Y (fun _ => f))

/-- Dual pairing after base change. -/
def test (_h : X.Duel Y (fun _ => f)) (K : Type) [Field K] [CharZero K] :
    (K ⊗[ℚ] Y.space) →ₗ[K] (K ⊗[ℚ] X.space) →ₗ[K] K :=
  (covectors K X.space).toLinearMap ∘ₗ f.flip.baseChange K


lemma test_emb (K : Type) [Field K] [CharZero K] (x y) :
    h.test K (ExtQ.emb K y) (ExtQ.emb K x) = algebraMap ℚ K (f x y) := by
  simp [test, covectors_emb]

lemma test_fil (hx : X.Honest) (y) :
    y ∈ Y.hodge.F 0 ↔ ∀ x ∈ X.hodge.F 1, h.test ℂ y x = 0 := by
  rw [(hx.mh.dual.comap h.pair.flip.curry (h.right ()).1).eq]
  exact Submodule.mem_dualAnnihilator _

lemma gal_of_test (hx : X.Honest) (ℓ : Nat.Primes) (g : GalAbs ℚ) (y y')
    (ht : ∀ x, h.test _ y' (X.gal ℓ g x) = h.test _ y x) :
    y' = Y.gal ℓ g y := by
  have hy := hx.dual.of_injective h.pair.flip.curry (h.right ()).1
  apply (BC.injective_bc ℚ_[ℓ.val]).mpr (h.right ()).1
  erw [h.pair.flip.curry.flight (hy.flight ℓ g) (hx.flight_dual ℓ g)]
  apply (covectors _ X.space).injective
  refine LinearMap.ext (fun x => ?_)
  erw [covectors_transpose]
  exact (congrArg (h.test _ y') (hx.gal_inv ℓ g x)).symm.trans (ht _)

end Duel
end Cord

namespace QP

variable (X : QP ℚ) [X.AffCurve] (d : ℕ) (a b : X.space.pts ℚ)

abbrev cp := X.pathQ d (X.seat a) (X.seat b)

abbrev scalePath (K : Type) [Field K] [CharZero K] :
    K ⊗[ℚ] (X.cp d a b).space ≃ₗ[K] RatP X.space K d a b :=
  (isBaseChange ℚ d K (cx X.space a) (cx X.space b)).equiv

lemma scalePath_emb (K : Type) [Field K] [CharZero K] (p : RatP X.space ℚ d a b) :
    X.scalePath d a b K (ExtQ.emb K p) = TruncPath.extend K p :=
  ((isBaseChange ℚ d K _ _).equiv_tmul 1 p).trans (one_smul _ _)

/-- Test for the path space at coefficient field K. -/
structure PathTest (D : Dia (QP ℚ)) (K : Type) [Field K] [CharZero K]
    (s : (D.pt incQ).B K →ₗ[K] RatP X.space K d a b →ₗ[K] K) where
  f : D.cordQ.space →ₗ[ℚ] (X.cp d a b).space →ₗ[ℚ] ℚ
  duel : D.cordQ.Duel (X.cp d a b) (fun _ => f)
  extend (c) (p : RatP X.space ℚ d a b) :
    s ((D.pt incQ).extB (algebraMap ℚ K) c) (TruncPath.extend K p) =
      algebraMap ℚ K (f c p)

variable {X d a b} {D : Dia (QP ℚ)}

namespace PathTest

lemma test {K : Type} [Field K] [CharZero K] {s}
    (T : X.PathTest d a b D K s) (p c) :
    T.duel.test K p c = s ((D.pt incQ).inflate K c) (X.scalePath d a b K p) := by
  induction p using induction_emb with
  | emb p =>
    induction c using induction_emb with
    | emb c =>
      refine (T.duel.test_emb K c p).trans ?_
      erw [scalePath_emb, Dia.inflate_emb, T.extend]
    | add | smul => simp [*]
  | add | smul => simp [*]

lemma fil {s} (T : X.PathTest d a b D ℂ s) (p) :
    (∀ c ∈ (D.MH incQ).F 1, s c p = 0) ↔
      (X.scalePath d a b ℂ).symm p ∈ (X.cp d a b).hodge.F 0 := by
  rw [T.duel.test_fil D.cordQ_honest]
  have h x : x ∈ D.cordQ.hodge.F 1 ↔ (D.pt incQ).inflate ℂ x ∈ (D.MH incQ).F 1 := by
    rw [Dia.cordQ_hodge]
    exact D.mem_realize_F _ _ _
  simp_rw [T.test, LinearEquiv.apply_symm_apply, h]
  exact (D.inflate_bijective ℂ incQ).2.forall

lemma gal (ℓ : Nat.Primes) (g : GalAbs ℚ) {s}
    (T : X.PathTest d a b D ℚ_[ℓ.val] s) (p q)
    (h : ∀ c, s (D.gact (placeQ ()) ℚ_[ℓ.val] g c) q = s c p) :
    (X.scalePath d a b _).symm q =
      (X.cp d a b).gal ℓ g ((X.scalePath d a b _).symm p) := by
  refine T.duel.gal_of_test D.cordQ_honest ℓ g _ _ (fun x => ?_)
  rw [T.test,T.test,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
    D.inflate_cordQ_gal,h]

end PathTest

private lemma pathF_bc (Y : QP ℚ) (S : Bar.Reader (trivial ℚ) Y)
    (d : ℕ) (p) :
    p ∈ (Y.bc incQ).pathF d (S.a.tip incQ) (S.z.tip incQ) ↔
      ∀ c ∈ ((S.W d).MH incQ).F 1, S.trace incQ d ℂ c p = 0 := by
  have h : ((S.bc incQ).W d).MH (.id ℂ) = (S.W d).MH incQ :=
    (S.W d).MH_bc incQ (.id ℂ)
  rw [← h]
  exact Bar.Reader.mem_pathF ((S.bc incQ).ends _) p

variable (X d a b)

theorem impl_pathRat_fil (p) :
    p ∈ (X.bc incQ).pathF d (cx X.space a) (cx X.space b) ↔
      (X.scalePath d a b ℂ).symm p ∈ (X.cp d a b).hodge.F 0 := by
  let S := Bar.Reader.std (X.seat a) (X.seat b)
  let T : X.PathTest d a b (S.W d) ℂ (S.trace incQ d ℂ) :=
    ⟨_, S.duel placeQ d, fun c p => (S.ends incQ).pair_extend ℂ c p⟩
  exact (pathF_bc X S d p).trans (T.fil p)

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
