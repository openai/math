module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Wt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Test.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Ground
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalQP
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex.Panel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Incidence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BundleIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryRelative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Galois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr.FrCycl

/-!
# Propagating from the affine lower bound

Use Jouanolou, projective duality, removal of divisors in SNC pairs
(one at a time; the wall is the stratum divisor with its own SNC boundary).

`Spread.Test.weight` is the general result over Ground rings of finite type.
For the application to germs over Qbar, we spread and use naturality of gact.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Function
open BSD.Plate
open BSD.Common hiding Test
open scoped Analytic

namespace BSD.Weight.Hex

open Spread Sing

variable {A : Type} [CommRing A]
  {ℓ : ℕ} [Fact ℓ.Prime]

variable {X Y U : QP A}

section Geometry

variable (S : SNC A) (k : S.D.I)

private lemma facet :
    QP.ClosedCodim (S.stratumι {k}).inner 1 := by
  refine (S.stratum_cartesian _).codim ?_
  have h := (S.D.sub {k}).codim
  rwa [show Nat.card (S.D.sub {k}).I = 1 from
    (by simp : Nat.card ↥({k} : Set S.D.I) = 1)] at h

private lemma wall :
    QP.Complement (S.stratumι {k}).inner (S.toSub {k}ᶜ).inner where
  closed := (facet S k).closed
  opened := by
    let j := (S.toSub {k}ᶜ).inner
    let R := S.sub {k}ᶜ
    have : IsOpenImmersion (j.hom.scheme.left ≫ R.j.hom.scheme.left) := by
      rw [← Over.comp_left, ← Sch.scheme_comp]
      exact S.good.isOpen
    exact IsOpenImmersion.of_comp _ R.j.hom.scheme.left
  field {_} _ {e} x := by
    let j := (S.toSub {k}ᶜ).inner
    let R := S.sub {k}ᶜ
    let y := R.j.hom.app e x
    rw [(S.stratum_cartesian {k}).range]
    calc
      x ∈ Set.range (j.hom.app e)
          ↔ y ∈ Set.range (S.j.hom.app e) :=
        ⟨fun ⟨z,h⟩ => ⟨z,congrArg (R.j.hom.app e) h⟩,
         fun ⟨z,h⟩ => ⟨z,R.j.hom.app_injective_of_mono _ h⟩⟩
      _ ↔ S.D.Good y := S.good.range y
      _ ↔ (S.D.cut k).Good y := by
        refine ⟨fun h => h k,fun h i => ?_⟩
        by_cases hi : i = k
        · exact hi ▸ h
        · exact R.good.good x ⟨i,hi⟩
      _ ↔ ¬ (S.D.cut k).Zero y := (S.D.cut k).field y
      _ ↔ ¬ y ∈ Set.range ((S.D.stratumι {k}).hom.app e) := by
        refine not_congr (Iff.trans ?_ ((S.D.sub {k}).cutBy.range y).symm)
        change _ ↔ ∀ i : ({k} : Set S.D.I), (S.D.cut i).Zero y
        simp

private lemma closed [IsEmpty S.D.I] : S.U.Proj := by
  have h : S.D.Complement (𝟙 S.X) :=
    ⟨inferInstance,fun x => ⟨fun _ i => isEmptyElim i, fun _ => ⟨x,rfl⟩⟩⟩
  exact S.proj.of_proper (S.good.iso h).hom

private lemma small :
    Nat.card (S.sub {k}ᶜ).D.I < Nat.card S.D.I := by
  have : ({k}ᶜ : Set S.D.I) ⊂ Set.univ :=
    ⟨Set.subset_univ _,fun h => h (Set.mem_univ k) rfl⟩
  change Nat.card ↥({k}ᶜ : Set S.D.I) < _
  rw [Nat.card_coe_set_eq]
  simpa using Set.ncard_lt_ncard this

end Geometry

variable {t : Test A} {j : ℤ} {z : ℂ}

private lemma answer [Algebra ℚ_[ℓ] ℂ] (ne : ℓ ≠ t.f.p)
    (hz : Sound ℓ X t j z) (p : X.Proj) {d : ℕ} (h : X.Dim d) :
    Sound ℓ X t (2*d-j) (((t.f.q:ℂ)^d)⁻¹ / z) := by
  have e := (eventually_seat.mp (X.eventually_pd_gact p h t.gen ℚ_[ℓ])).2 t.f.g
    ((mem_fixer _ _).mpr t.gen_fix)
  simp only [gact_fixed X t.gen _ t.f.g t.gen_fix,
    Units.val_inv_eq_inv_val, t.f.cycl_q ne, inv_pow] at e
  have := X.pd_slice_perfect p h (arch t.gen) ℚ_[ℓ] (show j + (2*d-j) = 2*d by omega)
  rw [← show algebraMap ℚ_[ℓ] ℂ ((t.f.q:ℚ_[ℓ])^d)⁻¹ = ((t.f.q:ℂ)^d)⁻¹ by simp]
  have := b_finite X (arch t.gen) ℚ_[ℓ]
  exact hz.reply hz.ne (slicePair (X.pd p (arch t.gen) _) _ _)
    (LinearMap.IsPerfPair.bijective_left _).injective _
    (fun x y => e x y)

variable {i : Y ⟶ X} {u : U ⟶ X}

private lemma remove [Algebra ℚ_[ℓ] ℂ] (ne : ℓ ≠ t.f.p)
    (hz : Sound ℓ U t j z) (c : QP.Complement i u) (hi : QP.ClosedCodim i 1) :
    Sound ℓ X t j z ∨ Sound ℓ Y t (j - 1) ((t.f.q:ℂ)*z) := by
  have e := (eventually_seat.mp (hi.eventually_residue_gact c t.gen ℚ_[ℓ])).2 t.f.g
    ((mem_fixer _ _).mpr t.gen_fix)
  simp only [gact_fixed _ t.gen _ t.f.g t.gen_fix,
    Units.val_inv_eq_inv_val, t.f.cycl_q ne, pow_one] at e
  have := b_finite X (arch t.gen) ℚ_[ℓ]
  rw [← map_natCast (algebraMap ℚ_[ℓ] ℂ) t.f.q]
  refine hz.either (u.B_linear (arch t.gen) _ _) (hi.residue_linear c _ _ _) _
    (act_B _ _ (t.symm_over u)) ?_ (hi.gysin_les c _ _).right
  intro x
  exact ((congrArg ((t.f.q:ℚ_[ℓ]) • ·) (e x)).trans
    (smul_inv_smul₀ (by exact_mod_cast t.f.q_pos.ne') _)).symm

variable [Ground A] {ε : ℝ}

theorem lower (he : 0 < ε) : Lower ℓ X ε := by
  obtain ⟨_,Y,u,a,h⟩ := X.jouanolou
  exact (lower_affine a he).pull u (fun b => (h.bijective_affine b _).injective)

private lemma sharp_dim (he : 0 < ε) (p : X.Proj) {d : ℕ} (h : X.Dim d) :
    Sharp ℓ X ε := by
  filter_upwards [Test.eventually_ne_p ℓ, lower (ℓ := ℓ) (X := X) he] with t ne ht
  intro _ j z hz
  have nq : (t.f.q:ℂ) ≠ 0 := by exact_mod_cast t.f.q_pos.ne'
  have g := ht _ _ (answer ne hz p h)
  rw [wt_div _ (by simp [nq]) hz.ne, wt_inv, wt_self_pow t.f.one_lt_q] at g
  push_cast at g
  linarith only [g]

theorem sharp (he : 0 < ε) (p : X.Proj) : Sharp ℓ X ε :=
  goal_of_piece (fun n => sharp_dim he (X.piece_proj p n) (X.piece_dim n))

private lemma upper_remove (c : QP.Complement i u) (hi : QP.ClosedCodim i 1)
    (hx : Upper ℓ X ε) (hy : Upper ℓ Y ε) : Upper ℓ U ε := by
  filter_upwards [Test.eventually_ne_p ℓ, hx, hy] with t ne a b
  intro _ j z hz
  rcases remove ne hz c hi with h|h
  · exact a j z h
  · have g := b _ _ h
    rw [wt_mul _ (by exact_mod_cast t.f.q_pos.ne') hz.ne, wt_self t.f.one_lt_q] at g
    push_cast at g
    linarith only [g]

private lemma upper_snc (he : 0 < ε) (S : SNC A) : Upper ℓ S.U ε := by
  induction S using WellFounded.induction (measure (fun S : SNC A => Nat.card S.D.I)).wf with
  | h S ih =>
    cases isEmpty_or_nonempty S.D.I
    · exact sharp_upper (sharp he (closed S))
    · let k := Classical.ofNonempty (α := S.D.I)
      exact upper_remove (wall S k) (facet S k)
        (ih (S.sub {k}ᶜ) (small S k)) (ih (S.stratum {k}) (small S k))

theorem upper (he : 0 < ε) : Upper ℓ X ε := by
  obtain ⟨x,hx,Y,p,D,j,hj⟩ := X.exists_snc_away_basic
  have := Ground.away hx
  exact Goal.away hx (upper_snc he ⟨Y,p,D,_,j,hj⟩)

end BSD.Weight.Hex

namespace BSD.Weight

open Spread Hex

variable {A : Type} [CommRing A]
  {ℓ : ℕ} [Fact ℓ.Prime] {ε : ℝ}

/-- Uniform weight bounds for smooth quasi-projectives, after shrinking the base. -/
public theorem Spread.Test.weight [Ground A]
    (X : QP A) (ℓ : ℕ) [Fact ℓ.Prime] (he : 0 < ε) :
    ∀ᶠ t in Test.generic A, ∀ [Algebra ℚ_[ℓ] ℂ], ∀ (j : ℤ) z,
      Module.End.HasEigenvalue
        (((act_linear ℚ_[ℓ] _ (t.symm X)).slice j).baseChange ℂ) z →
      z ≠ 0 ∧ j - ε ≤ wt t.f.q z ∧ wt t.f.q z ≤ 2 * j + ε ∧
      (X.Proj → wt t.f.q z ≤ j + ε) := by
  filter_upwards [lower (ℓ := ℓ) (X := X) he, upper (ℓ := ℓ) (X := X) he,
    eventually_all.mpr (sharp (ℓ := ℓ) (X := X) he)] with t lo up sh
  exact fun j z h => ⟨Sound.ne h, lo j z h, up j z h, fun p => sh p j z h⟩

namespace Hex

private lemma descend {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (D : RingNet I K) (X : QP K) :
    ∃ i, ∃ Y : QP (D.obj i), (X.Proj → Y.Proj) ∧ Nonempty (Y.bc (D.ι i) ≅ X) := by
  by_cases p : X.Proj
  · obtain ⟨i,Y,h,e⟩ := (Plate.Spread.proj D X p).exists
    exact ⟨i,Y, fun _ => h, e⟩
  obtain ⟨Z,q,B,h⟩ := Plate.Spread.canFit_field X.toTrivial (QP.trivial_proj _)
  obtain ⟨i,W,C,_,s,m⟩ := (Plate.Spread.pair D q B.cut B.cross).exists
  let E : Boundary W := ⟨_,C,s⟩
  have h' : Plate.Spread.Fits X.toTrivial (E.bc (D.ι i)) := h.from_matches m _
  obtain ⟨j,_,hj,_⟩ := h'
  exact ⟨i,E.away, fun h => (p h).elim, ⟨(E.bc _).complement.iso hj⟩⟩

private lemma hear [Algebra ℚ_[ℓ] ℂ] (X : QP A) (t : Test A)
    {j : ℤ} {z : ℂ} (h : Note (X.gact_linear t.gen ℚ_[ℓ] t.f.g) j z) :
    Sound ℓ X t j z :=
  h.along (f := DG.id _) (fun _ _ => rfl)
    (fun x => congr($(gact_fixed X t.gen ℚ_[ℓ] t.f.g t.gen_fix) x).symm) (fun _ _ => id)

private def Range (X : QP A) (ℓ : ℕ) [Fact ℓ.Prime] (ε : ℝ)
    (b : A →+* K) (f : Fr) : Prop :=
  ∀ [Algebra ℚ_[ℓ] ℂ], ∀ j, ∀ z : ℂ,
    Note (X.gact_linear b ℚ_[ℓ] f.g) j z →
    z ≠ 0 ∧ j - ε ≤ wt f.q z ∧ wt f.q z ≤ 2 * j + ε ∧
    (X.Proj → wt f.q z ≤ j + ε)

private lemma specialized [Algebra.FiniteType ℤ A] (X : QP A)
    (i : A →+* K) (hi : Injective i) (he : 0 < ε) :
    ∀ᶠ f in Fr.filter, Range X ℓ ε i f := by
  have := Ground.of_inj i hi
  have h : ∀ᶠ t in Test.generic A, Range X ℓ ε t.gen t.f := by
    filter_upwards [Test.weight X ℓ he] with t ht
    exact fun j z hz => ht j z (hear X t hz)
  filter_upwards [Fr.eventually_generic i hi h] with f hf
  obtain ⟨r,h⟩ := hf
  rwa [r.test_gen] at h

variable {B : Type} [CommRing B] {b : A →+* K} {i : B →+* K}
  {X : QP A} {Y : QP B}

private lemma bridge (u : Y.bc i ≅ X.bc b) :
    ∀ᶠ g in nhds 1, ∀ [Algebra ℚ_[ℓ] ℂ], ∀ j, ∀ z : ℂ,
      Note (X.gact_linear b ℚ_[ℓ] g) j z → Note (Y.gact_linear i ℚ_[ℓ] g) j z := by
  filter_upwards [(eventually_seat.mp (X.eventually_gact_bc b (.id K))).1,
      (eventually_seat.mp (Y.eventually_gact_bc i (.id K))).1,
      (eventually_seat.mp (QP.eventually_gact_B (.id K) u.hom)).1] with g hx hy h
  intro _ j z hz
  specialize h ℚ_[ℓ]
  rw [hx, hy] at h
  exact hz.along (u.hom.B_linear _ _ _) h (fun _ _ e =>
    (u.hom.B_bijective _ _).injective (e.trans (map_zero _).symm))

public theorem weight_impl
    (X : QP A) (b : A →+* K)
    (ℓ : ℕ) [Fact ℓ.Prime] (he : 0 < ε) :
    ∀ᶠ f in Fr.filter, ∀ [Algebra ℚ_[ℓ] ℂ], ∀ (j : ℤ) z,
      Module.End.HasEigenvalue (((X.gact_linear b ℚ_[ℓ] f.g).slice j).baseChange ℂ) z →
      z ≠ 0 ∧ j - ε ≤ wt f.q z ∧ wt f.q z ≤ 2 * j + ε ∧
      ((X.bc b).Proj → wt f.q z ≤ j + ε) := by
  let D := RingNet.finStageNet ℤ K
  obtain ⟨i,Y,hY,⟨u⟩⟩ := descend D (X.bc b)
  have : Algebra.FiniteType ℤ (D.obj i) := i.subalg.fg_iff_finiteType.mp i.fg
  have hi : Injective (D.ι i) := Subtype.val_injective
  filter_upwards [Fr.tendsto_g.eventually (bridge (ℓ := ℓ) u),
    specialized (ℓ := ℓ) Y _ hi he] with f br h
  intro _ j z hz
  obtain ⟨nz,lo,up,sharp⟩ := h j z (br j z hz)
  exact ⟨nz,lo,up, fun p => sharp (hY p)⟩

end Hex
end BSD.Weight

end OAI.NumberTheory.BirchSwinnertonDyer
