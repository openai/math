module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.TopDuality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude

/-!
# Top-degree effacement

Use the depth condition: each orbit in the key summation has size
divisible by the annihilator. We use the order consequence of
top degree duality.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common
open BSDSpec.Laurent.Layers

open _root_.CategoryTheory CategoryTheory Function Common.CRep

namespace Provision
open Raw

section Orbit

variable {G D : Type} [Group G] [Group D] [TopologicalSpace G] [TopologicalSpace D]
    [Finite D] [DiscreteTopology D]
    {e : ℕ} (χ : G →ₜ* D) (B : Subgroup D)
    (M T : CRep ℤ G)

private lemma trace_zero
    (k : KilledBy e (M.table χ)) (h : e ∣ Nat.card B)
    (trivial : ∀ b ∈ B, ∃ g, χ g = b ∧ (∀ x, M.ρ g x = x) ∧ (∀ x, T.ρ g x = x))
    (f : M.table χ ⟶ T) :
    M.tableUnit χ ≫ f = 0 := by
  classical
  choose s hs ht hu using fun b : B => trivial b.val b.prop
  let : Fintype B := Fintype.ofFinite _
  refine CRep.hom_ext fun x => ?_
  let y : M.table χ := fun t => if t = (t : D ⧸ B).out then x else 0
  have eq : M.tableUnit χ x = ∑ b : B, (M.table χ).ρ (s b) y := by
    funext t
    rw [Finset.sum_apply]
    change x = ∑ b : B, M.ρ (s b) (y (t * χ (s b)))
    have coset (b : B) : ((t * b.val : D) : D ⧸ B) = t :=
      (QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact b.prop)).symm
    simp_rw [hs, ht, y, coset, ← eq_inv_mul_iff_mul_eq]
    let b₀ : B := ⟨_, QuotientGroup.eq.mp (Quotient.out_eq' (t : D ⧸ B)).symm⟩
    change x = ∑ b : B, if b.val = b₀.val then x else 0
    simp
  change f.hom (M.tableUnit χ x) = 0
  rw [eq, map_sum]
  simp_rw [f.comm, hu]
  rw [Finset.sum_const, ← map_nsmul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    k.of_dvd h, map_zero]

private lemma top_kill
    (F : CRep ℤ G ⥤ ModuleCat ℤ) [F.Additive] [Finite M] [DiscreteTopology M]
    (duality : ∀ (V : CRep ℤ G) [Finite V] [DiscreteTopology V], KilledBy e V →
      Finite (F.obj V) ∧ Nat.card (F.obj V) = Nat.card (V ⟶ T))
    (k : KilledBy e M) (h : e ∣ Nat.card B)
    (trivial : ∀ b ∈ B, ∃ g, χ g = b ∧ (∀ x, M.ρ g x = x) ∧ (∀ x, T.ρ g x = x))
    (surj : KilledBy e (M.table χ) → Surjective (F.map (M.tableπ χ))) :
    F.map (M.tableUnit χ) = 0 := by
  have k₁ : KilledBy e (M.table χ) := fun _ => funext fun _ => k _
  have ses := M.tableSES χ
  have k₂ := k₁.of_surjective (M.tableπ χ).hom ses.surjective
  have bij : Bijective (fun f : M.tableQ χ ⟶ T => M.tableπ χ ≫ f) :=
    ⟨fun _ _ e => CRep.hom_ext (by
       rintro x
       obtain ⟨y,rfl⟩ := ses.surjective x
       exact congrArg (fun f => f.hom y) e),
     fun f => ses.exists_post f (trace_zero χ B M T k₁ h trivial f)⟩
  obtain ⟨_,c₁⟩ := duality _ k₁
  obtain ⟨_,c₂⟩ := duality _ k₂
  have inj := ((Nat.bijective_iff_surjective_and_card (f := _)).mpr
    ⟨surj k₁, by rw [c₁,c₂]; exact (Nat.card_congr (Equiv.ofBijective _ bij)).symm⟩).1
  ext x
  apply inj
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.map_comp,
    ses.zero, F.map_zero, Limits.zero_comp]

end Orbit

private lemma rho_one {L : Type} [Field L] [CharZero L] {e : ℕ} [NeZero e]
    {g : GalAbs L} (hg : cycMod L e g = 1) (x : muRep L e) :
    (muRep L e).ρ g x = x := by
  rw [muRep.rho_eq_cycMod, hg, ← map_one (cycMod L e), ← muRep.rho_eq_cycMod,
    map_one]
  rfl

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    {two : HasTwo S} {r : Ref K} {e : ℕ}

open scoped BSD.LocalNorm

private lemma finite_kill {D : Type} [Group D] [Finite D] [TopologicalSpace D]
    [DiscreteTopology D] {v : SPlace K S}
    (hv : ¬ (tableau two r).arch v) (M : CRep ℤ (GalAbs v.val.Completion))
    [Finite M] [DiscreteTopology M]
    (χ : GalAbs v.val.Completion →ₜ* D)
    [NeZero e] (k : KilledBy e M)
    (B : Subgroup D) (h : e ∣ Nat.card B)
    (trivial : ∀ b ∈ B, ∃ g, χ g = b ∧ (∀ x, M.ρ g x = x) ∧
      (tableau two r).nu v e g = 1) :
    (M.tableUnit χ).H 2 = 0 := by
  rw [tableau_arch] at hv
  obtain ⟨_ | _,_⟩ := v
  · refine top_kill χ B M (muRep _ e) (HFunctor ℤ _ 2)
      (fun V _ _ l => ⟨V.finite_H_local _, TopDuality.card_local V l⟩)
      k h ?_ (fun _ => surjective_H_local_two _ (M.tableSES χ).surjective)
    intro b hb
    obtain ⟨g,h₁,h₂,h₃⟩ := trivial b hb
    rw [tableau_nu] at h₃
    exact ⟨g,h₁,h₂,rho_one h₃⟩
  · exact (hv ⟨_,rfl⟩).elim

lemma local_two {v : SPlace K S} (hv : ¬ (tableau two r).arch v)
    (M : FRep (GalAbs v.val.Completion)) {N}
    (test : (tableau two r).LocalTest 3 v (probe M) N) :
    (M.obj.tableUnit N.quotient).H 2 = 0 := by
  obtain ⟨e,H,he,⟨k,sm⟩,u,d⟩ := test.2 hv
  have : NeZero e := ⟨he⟩
  refine finite_kill hv M.obj N.quotient (e := e) k _ d ?_
  rintro b ⟨g,hg,rfl⟩
  exact ⟨g,rfl,sm g hg,u g hg⟩

lemma safe_local (M : FRep (GalS K S)) {N}
    (safe : (tableau two r).Safe (probe M) N)
    (v : SPlace K S) (hv : ¬ (tableau two r).arch v) :
    ((M.obj.tableUnit N.quotient).loc r v.val).H 2 = 0 := by
  obtain ⟨e,H,⟨he,⟨k,sm⟩,u,-⟩,d⟩ := safe
  have : NeZero e := ⟨SupportedOn.ne_zero he⟩
  refine finite_kill hv (M.obj.loc r v.val) (N.quotient.comp (GalS.loc S r v.val)) k
    _ (d v hv) ?_
  rintro b ⟨_,⟨h,g,rfl⟩,rfl⟩
  exact ⟨g,rfl,sm _ h,(tableau_loc two r he v g).symm.trans (u _ h)⟩

lemma test_three (M : FRep (GalS K S)) {N}
    (test : (tableau two r).GlobalTest 3 (probe M) N) :
    (M.obj.tableUnit N.quotient).Hc r 3 = 0 := by
  rw [Tableau.GlobalTest, _root_.ite_eq_right (by decide)] at test
  obtain ⟨e,H,he,⟨k,sm⟩,u,d⟩ := test
  have : NeZero e := ⟨SupportedOn.ne_zero he⟩
  refine top_kill N.quotient _ M.obj (muS K e he) (HcFunctor ℤ S r 3)
    (fun V _ _ l =>
      ⟨V.finite_Hc r (l.admissible he) _, TopDuality.card_global r he V l⟩)
    k d ?_ (fun l => surjective_Hc_three r (l.admissible he) _
      (M.obj.tableSES N.quotient).surjective)
  rintro b ⟨g,hg,rfl⟩
  refine ⟨g,rfl,sm g hg,?_⟩
  obtain ⟨g,rfl⟩ := GalRam.proj_surjective K S g
  have hg' : cycMod K e g = 1 :=
    (tableau_mu two r he g).symm.trans (u _ hg)
  exact rho_one hg'

lemma test_three_of_safe {M} {N} (safe : (tableau two r).Safe M N) :
    (tableau two r).GlobalTest 3 M N := by
  obtain ⟨w,hw⟩ := FPlace.below_surjective ℚ K (ratPlace ⟨2,Nat.prime_two⟩)
  let v : SPlace K S := .finite w (by rw [← w.p_below ℚ, hw]; exact two)
  have hv : ¬ (tableau two r).arch v := by rw [tableau_arch]; rintro ⟨u,h⟩; cases h
  obtain ⟨e,H,⟨he,k,u,-⟩,d⟩ := safe
  rw [Tableau.GlobalTest, _root_.ite_eq_right (by decide)]
  refine ⟨e,H,he,k,u,?_⟩
  exact dvd_trans (d v hv)
    (Subgroup.card_dvd_of_le (Subgroup.map_mono inf_le_left))

lemma safe_compact (M : FRep (GalS K S)) {N}
    (safe : (tableau two r).Safe (probe M) N) :
    (M.obj.tableUnit N.quotient).Hc r 3 = 0 :=
  test_three M (test_three_of_safe safe)

end Provision
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers
