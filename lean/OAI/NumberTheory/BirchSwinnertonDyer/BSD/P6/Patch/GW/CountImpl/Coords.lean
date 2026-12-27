module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.GW.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.GW
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MuS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.GW.Tie
public import Mathlib.Algebra.Module.CharacterModule
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# Finite Galois modules in coordinates

Plain cocycles and local restrictions; evaluation pairing.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
namespace GW

open Nat (Primes)
open Common Function

namespace CountImpl
open CRep

variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
  [TopologicalSpace R] [DiscreteTopology R]
  {S : Finset Primes} {ρ : RepMat Γ ι R}
  (p : Primes) [Algebra ℤ_[p] R] (hp : p ∈ S) (h : Ready S ρ)
  (M : Type) [AddCommGroup M] [Module R M]

@[expose] section

/-- Coefficient module for a ready representation. -/
abbrev raw : CRep ℤ Γ :=
  discrete {
    toFun := fun g => (actL M (ρ g)).restrictScalars ℤ
    map_one' := by apply LinearMap.ext; intro x; change act (ρ 1) x = x; rw [map_one, one_act]
    map_mul' := by intros; rw [map_mul]; exact LinearMap.ext (mul_act _ _)
  } fun x => by
    filter_upwards [(h.continuous.continuousAt (x := 1)).eventually
      (show ∀ᶠ x in nhds (ρ 1), x = ρ 1 by simp [nhds_discrete])] with g hg
    change act (ρ g) x = x
    rw [show ρ g = ρ 1 from hg, map_one, one_act]

lemma unram : (raw h M).UnramOutside ↑S := by
  intro v hv g hg
  exact LinearMap.ext fun x => by
    change act (ρ g) x = x
    rw [h.quiet v.p hv g hg, one_act]

abbrev vec : CRep ℤ (GalS ℚ S) := (raw h M).descend (unram h M)

def coords (z : (vec h M).Z1) (g : Γ) : ι → M :=
  z (GalS.proj ℚ S g)

end

lemma coords_injective : Injective (coords h M) := by
  intro x y e
  ext g : 1
  obtain ⟨g, rfl⟩ := GalRam.proj_surjective ℚ S g
  exact congrFun e g

lemma coords_plain (z) : Plain S ρ (coords h M z) := by
  let x := (vec h M).restZ1 (GalS.proj ℚ S) z
  refine ⟨x.mul, (IsLocallyConstant.iff_continuous x).mpr x.continuous, fun q hq g hg => ?_⟩
  rw [coords, show GalS.proj ℚ S g = 1 from GalRam.inertia_proj (ratPlace q) hq hg, z.one]

lemma coords_surjective {z} (hz : Plain S ρ z) : ∃ x, coords h M x = z := by
  let y : (raw h M).Z1 := Z1.mk z ((IsLocallyConstant.iff_continuous _).mp hz.2.1) hz.1
  have hk : (GalRam.proj ℚ S).ker ≤ y.ker := by
    rw [GalRam.proj_ker]
    exact GalRam.subgroup_le y.isClosed_ker (fun v hv _ hg => (y.mem_ker _).mpr
      ⟨unram h M v hv hg, hz.2.2 v.p hv _ hg⟩)
  obtain ⟨x, hx⟩ := ((vec h M).mem_range_restZ1 _ (GalRam.isQuotientMap_proj ℚ S) y).mpr
    (fun g hg => ((y.mem_ker _).mp (hk hg)).2)
  exact ⟨x, congrArg DFunLike.coe hx⟩

lemma witness_iff (z) (q : Primes) (x : ι → M) :
    Witness ρ (coords h M z) q x ↔
      (vec h M).restZ1 (GalS.loc S (Ref.canon ℚ) (.finite (ratPlace q))) z =
        ((vec h M).loc (Ref.canon ℚ) (.finite (ratPlace q))).coboundary x := by
  constructor
  · intro hw
    ext g : 1
    exact hw ((ratPlace q).loc g) ⟨_, rfl⟩
  · rintro e _ ⟨g, rfl⟩
    exact DFunLike.congr_fun e g

lemma mirror_iff (z) : coords h M z qbarConj = 0 ↔
    (vec h M).restZ1 (GalS.loc S (Ref.canon ℚ) (.infinite ratInf)) z = 0 := by
  let x := (vec h M).restZ1 (GalS.loc S (Ref.canon ℚ) (.infinite ratInf)) z
  rw [← IPlace.ratInf_conj]
  change x ratInf.localConj = 0 ↔ x = 0
  constructor
  · intro hh
    ext g : 1
    rcases ratInf.local_eq_or g with rfl|rfl
    · exact x.one
    · exact hh
  · intro hh; rw [hh]; rfl

lemma target_exists (hp : p ∈ S) (n : ℕ) :
    ∃ T : CRep ℤ (GalS ℚ S), DiscreteTopology T ∧ T.absGal.IsCycl (p.val ^ n) :=
  ⟨muS ℚ (p.val ^ n) ((SupportedOn.prime hp).pow n), inferInstance,
    ⟨NeZero.ne _, inferInstance, muRep.card ..⟩, muRep.rho_eq_cycMod⟩

lemma card_chars [Finite M] : Nat.card (CharacterModule M) = Nat.card M :=
  QModZ.card_dual M

lemma finite_chars [Finite M] : Finite (CharacterModule M) :=
  Nat.finite_of_card_ne_zero (by rw [card_chars]; exact Nat.card_pos.ne')

section

@[expose] def dot :
    (ι → CharacterModule M) →ₗ[ℤ] (ι → M) →ₗ[ℤ] QModZ :=
  AddMonoidHom.toIntLinearMap {
    toFun x := AddMonoidHom.toIntLinearMap {
      toFun y := ∑ i, x i (y i)
      map_zero' := by simp
      map_add' := by intros; simp [Finset.sum_add_distrib]
    }
    map_zero' := by refine LinearMap.ext fun _ => ?_; exact Finset.sum_eq_zero fun _ _ => rfl
    map_add' := by
      intro a b; refine LinearMap.ext fun y => ?_
      exact Finset.sum_add_distrib (f := fun i => a i (y i)) (g := fun i => b i (y i))
  }

lemma dot_nd : (dot M (ι := ι)).Nondegenerate := by
  constructor
  · intro x hx
    ext i z
    have hh : ∑ j, x j ((Pi.single i z : ι → M) j) = 0 := hx (Pi.single i z)
    rw [Fintype.sum_eq_single i, Pi.single_eq_same] at hh
    · exact hh
    · intro j hj; rw [Pi.single_eq_of_ne hj, map_zero]
  · intro y hy
    ext i
    refine CharacterModule.eq_zero_of_character_apply fun f => ?_
    have hh : ∑ j, (Pi.single i f : ι → _) j (y j) = 0 := hy (Pi.single i f)
    rw [Fintype.sum_eq_single i, Pi.single_eq_same] at hh
    · exact hh
    · intro j hj; rw [Pi.single_eq_of_ne hj]; rfl

omit [TopologicalSpace R] [DiscreteTopology R] [DecidableEq ι] in
lemma dot_act (D : Matrix ι ι R) (x : ι → CharacterModule M) (y : ι → M) :
    dot M (act D x) y = dot M x (act D.transpose y) := by
  change (∑ i, (∑ j, D i j • x j) (y i)) = ∑ j, x j (∑ i, D i j • y i)
  simp_rw [map_sum]
  rw [Finset.sum_comm (f := fun j i => x j (D i j • y i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact AddMonoidHom.finsetSum_apply ..

variable {n : ℕ} (hk : (p.val : R)^n = 0)
include hk

omit [TopologicalSpace R] [DiscreteTopology R] [Algebra ℤ_[p] R] in
lemma killed : KilledBy (p.val ^ n) M := fun x => by
  rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow, hk, zero_smul]

omit [TopologicalSpace R] [DiscreteTopology R] in
lemma cycR_eq (g : Γ) :
    cycR p R g = ((cycMod ℚ (p.val ^ n) g).val.val : R) := by
  have hh := (killed p R hk).padic (cyc ℚ p g).val (1 : R)
  rw [Algebra.smul_def, mul_one, cyc_toZModPow, nsmul_one] at hh
  exact hh

omit [TopologicalSpace R] [DiscreteTopology R] in
lemma dot_equivar (g : Γ) (x : ι → CharacterModule M) (y : ι → M) :
    dot M (act (ρ g) x) (act (twin p ρ g) y) =
      (cycMod ℚ (p.val ^ n) g).val.val • dot M x y := by
  rw [dot_act, twin, starM_apply, smul_act, act_smul, ← mul_act, ← Matrix.transpose_mul,
      ← map_mul, inv_mul_cancel, map_one, Matrix.transpose_one, one_act,
      cycR_eq p hk, Nat.cast_smul_eq_nsmul, map_nsmul]

variable [Finite R] {T : CRep ℤ (GalS ℚ S)}
  (c : T.absGal.IsCycl (p.val ^ n))

private def ofAdd {A B : Type} [AddCommGroup A] [AddCommGroup B] [m : Module ℤ A] [n : Module ℤ B]
    (f : A →+ B) : A →ₗ[ℤ] B := { f with
  map_smul' := fun z x => by
    have e := @map_intCast_smul _ _ _ _ _ _ _ f ℤ ℤ _ _ m n z x
    rw [Int.cast_id] at e
    exact e }

omit hk in
lemma mkPair {G : Type} [Group G] [TopologicalSpace G]
    {A B C : CRep ℤ G} [DiscreteTopology A] [DiscreteTopology B]
    (f : A → B → C)
    (left : ∀ x y z, f (x+y) z = f x z + f y z)
    (right : ∀ x y z, f x (y+z) = f x y + f x z)
    (comm : ∀ g x y, f (A.ρ g x) (B.ρ g y) = C.ρ g (f x y)) :
    ∃ P : Pair A B C, ∀ x y, P.map x y = f x y := by
  exact ⟨⟨@ofAdd _ _ _ _ _ (_)
    (AddMonoidHom.mk'
      (fun x => ofAdd (AddMonoidHom.mk' (f x) (right x)))
      (fun x y => LinearMap.ext (left x y))),
    comm, continuous_of_discreteTopology⟩, fun _ _ => rfl⟩

lemma pairing :
    ∃ P : Pair (vec h (CharacterModule M)) (vec (ready_twin p hp h) M) T,
      P.map.Nondegenerate ∧ ∀ x y, c.cyclic.embed (P.map x y) = dot M x y := by
  let m := p.val ^ n
  have mem x (y : ι → M) : dot M x y ∈ QModZ.torsion m := by
    rw [QModZ.mem_torsion, ← map_nsmul, killed p (ι → M) hk, map_zero]
  let f (x : ι → CharacterModule M) (y : ι → M) : T :=
    c.cyclic.equiv.symm ⟨_, mem x y⟩
  have eq x y : c.cyclic.embed (f x y) = dot M x y :=
    congrArg Subtype.val (c.cyclic.equiv.apply_symm_apply _)
  have inj := c.cyclic.injective_embed
  let A := vec h (CharacterModule M)
  let B := vec (ready_twin p hp h) M
  have comm (g : GalS ℚ S) (x : A) (y : B) :
      f (A.ρ g x) (B.ρ g y) = T.ρ g (f x y) := by
    obtain ⟨g, rfl⟩ := GalRam.proj_surjective ℚ S g
    change f (act (ρ g) x) (act (twin p ρ g) y) = T.absGal.ρ g (f x y)
    apply inj
    rw [eq, c.rho, map_nsmul, eq, dot_equivar p M hk]
  obtain ⟨P, e⟩ := mkPair (A := A) (B := B) f
    (fun _ _ _ => inj (by erw [map_add, eq, eq, eq, map_add]; rfl))
    (fun _ _ _ => inj (by erw [map_add, eq, eq, eq, map_add]))
    comm
  have hf (x : A) (y : B) : c.cyclic.embed (P.map x y) = dot M x y := by rw [e, eq]
  refine ⟨P, ⟨?_, ?_⟩, hf⟩
  · exact fun x hx => (dot_nd M).1 x (fun y =>
      (hf x y).symm.trans ((congrArg c.cyclic.embed (hx y)).trans c.cyclic.embed.map_zero))
  · exact fun y hy => (dot_nd M).2 y (fun x =>
      (hf x y).symm.trans ((congrArg c.cyclic.embed (hy x)).trans c.cyclic.embed.map_zero))

end

section

open CRep.GW

variable {A : Finset Primes} (s : A ⊆ S)

private abbrev incl (v : SPlace ℚ S) : Option ↥A → SPlace ℚ S :=
  fun x => x.elim v fun q => SPlace.finite (ratPlace q) (s q.2)

private lemma card_aux (v : SPlace ℚ S) (H : (Γ → ι → M) → Prop)
    (eq : ∀ z, H (coords h M z) ↔ rest (vec h M) (Ref.canon ℚ) v z = 0) :
    Nat.card {z : (Γ → ι → M) × (↥A → ι → M) //
      Plain S ρ z.1 ∧ H z.1 ∧ ∀ q : ↥A, Witness ρ z.1 q (z.2 q)} =
      Nat.card (tie (vec h M) (Ref.canon ℚ) (incl s v)) := by
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨(coords h M x.val.1, x.val.2),
    coords_plain h M _, (eq _).mpr x.2.1, fun q => (witness_iff h M _ _ _).mpr (x.2.2 q)⟩) ?_)
  constructor
  · intro x y e
    exact Subtype.ext (Prod.ext (coords_injective h M (congrArg (·.val.1) e))
      (congrArg (·.val.2) e))
  · rintro ⟨⟨z, x⟩, hz, hv, hx⟩
    obtain ⟨z, rfl⟩ := coords_surjective h M (z := z) hz
    exact ⟨⟨(z, x), (eq z).mp hv, fun q => (witness_iff h M z _ _).mp (hx q)⟩, rfl⟩

private abbrev arch : SPlace ℚ S := SPlace.infinite ratInf

private abbrev here (hp : p ∈ S) : SPlace ℚ S :=
  SPlace.finite (ratPlace p) hp

private lemma card_pr : Nat.card (Pr S ρ A M) =
    Nat.card (tie (vec h M) (Ref.canon ℚ) (incl s arch)) :=
  card_aux h M s arch (fun z => z qbarConj = 0) (mirror_iff h M)

omit [Algebra ℤ_[p] R] in
private lemma card_du : Nat.card (Du p S ρ A M) =
    Nat.card (tie (vec h M) (Ref.canon ℚ) (incl s (here p hp))) :=
  card_aux h M s (here p hp) (fun z => Witness ρ z p 0) (fun z => by erw [witness_iff, map_zero])

end

variable {B : Finset Primes}

private lemma split (hs : B ⊆ S) (hb : p ∉ B) :
    Bijective (Sum.elim
      (incl (show S \ insert p B ⊆ S from Finset.sdiff_subset) (here p hp))
      (incl hs arch)) := by
  rw [Nat.bijective_iff_surjective_and_card]
  constructor
  · intro v
    obtain ⟨_|⟨q, hq⟩, rfl⟩ := (SPlace.ratEquiv S).surjective v
    · exact ⟨.inr none, rfl⟩
    by_cases e : q = p
    · subst q
      exact ⟨.inl none, rfl⟩
    by_cases h : q ∈ B
    · exact ⟨.inr (some ⟨q, h⟩), rfl⟩
    · exact ⟨.inl (some ⟨q, Finset.mem_sdiff.mpr ⟨hq, by simp [e, h]⟩⟩), rfl⟩
  · rw [← Nat.card_congr (SPlace.ratEquiv S)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_option, Fintype.card_coe]
    have hh := Finset.card_sdiff_add_card_eq_card (Finset.insert_subset hp hs)
    rw [Finset.card_insert_of_notMem hb] at hh
    omega

variable [Finite R] [Finite M]
include hp h

lemma finite_plain : Finite { z : Γ → ι → M // Plain S ρ z } := by
  obtain ⟨n, hk⟩ := pow_zero (R := R) p
  have k : KilledBy (p.val ^ n) (vec h M) := killed p (ι → M) hk
  have : Finite (vec h M) := inferInstanceAs (Finite (ι → M))
  have := (vec h M).finite_H1_global (k.admissible ((SupportedOn.prime hp).pow n))
  have := (vec h M).finite_Z1
  refine Finite.of_surjective (fun x => ⟨coords h M x, coords_plain h M x⟩) ?_
  rintro ⟨z, hz⟩
  obtain ⟨x, rfl⟩ := coords_surjective h M hz
  exact ⟨x, rfl⟩

lemma count (hs : B ⊆ S) (hb : p ∉ B) :
    Nat.card (Pr S ρ B (CharacterModule M)) =
    Nat.card M ^ Nat.card ι * Nat.card (Du p S (twin p ρ) (S \ insert p B) M) := by
  rw [card_pr h _ hs, card_du p hp (ready_twin p hp h) _ Finset.sdiff_subset]
  obtain ⟨n, hk⟩ := pow_zero (R := R) p
  obtain ⟨T, _, c⟩ := target_exists p hp n
  have := finite_chars M
  obtain ⟨P, nd, -⟩ := pairing p hp h M hk c
  have : Finite (vec h (CharacterModule M)) := inferInstanceAs (Finite (ι → CharacterModule M))
  have : Finite (vec (ready_twin p hp h) M) := inferInstanceAs (Finite (ι → M))
  rw [CRep.GW.count_q P.flip (Ref.canon ℚ) p hp c ⟨nd.2, nd.1⟩
    _ _ (split p hp hs hb) (by rintro (_|_) <;> exact ⟨_, rfl⟩) rfl]
  change Nat.card (ι → CharacterModule M) * _ = _
  rw [Nat.card_fun, card_chars]

end CountImpl
end GW
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
