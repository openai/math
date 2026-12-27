module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KFloor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Specialization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Congruence.Congruence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FormalBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory Function

private theorem modn_bij {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (n : ℕ) (f : A →+ B) (hs : Surjective f)
    (h : ∀ x y, f x = n • y → ∃! z, n • z = x ∧ f z = y) :
    Bijective (Modn.map n f) ∧ Bijective (ntors.map n f) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [injective_iff_map_eq_zero, (Modn.mk_surjective n).forall]
    intro x
    rw [Modn.map_mk, Modn.mk_eq_zero, Modn.mk_eq_zero]
    rintro ⟨y,hy⟩
    obtain ⟨z,⟨hz,-⟩,-⟩ := h x y hy.symm
    exact ⟨z,hz⟩
  · intro a
    obtain ⟨y,rfl⟩ := Modn.mk_surjective n a
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨Modn.mk n x,rfl⟩
  · intro x y he
    apply Subtype.ext
    apply (h 0 (f x) (by rw [← map_nsmul, ntors.smul_val])).unique
    · exact ⟨x.2,rfl⟩
    exact ⟨y.2,congrArg Subtype.val he.symm⟩
  · intro y
    obtain ⟨x,⟨hx,hxy⟩,-⟩ := h 0 y (by rw [map_zero, ntors.smul_val])
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩

theorem Modn.map_bijective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (n : ℕ) (f : A →+ B) (h : Bijective f) :
    Bijective (Modn.map n f) ∧ Bijective (ntors.map n f) := by
  apply modn_bij n f h.2
  intro x y
  obtain ⟨z,rfl⟩ := h.2 y
  rw [← map_nsmul]
  exact fun hx => ⟨z,⟨(h.1 hx).symm,rfl⟩,fun w hw => h.1 hw.2⟩

theorem Modn.card {A : Type*} [AddCommGroup A] [Finite A] (n : ℕ) :
    Nat.card (Modn n A) = Nat.card (ntors A n) := by
  let f : A →+ A := nsmulAddMonoidHom n
  have h := f.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv,
      f.range.card_eq_card_quotient_mul_card_addSubgroup, mul_comm _ (Nat.card f.range)] at h
  unfold Modn
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h

section Basic

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

open IsLocalRing

/-- Smooth reduction induces isomorphisms modulo n and on n-torsion. -/
theorem GS.short_residue (G : GS (LocalInt F)) [G.IsSmooth]
    (n : ℕ) (hn : (n : LocalRes F) ≠ 0) :
    Bijective (Modn.map n (G.extend (LocalInt F) (LocalRes F))) ∧
    Bijective (ntors.map n (G.extend (LocalInt F) (LocalRes F))) := by
  obtain ⟨π,hπ⟩ := LocalFld.exists_uniformizer F
  have h := (LocalFld.span_eq_maximalIdeal F).mpr hπ
  have := isAdicComplete_principal_localInt π
    (by intro e; rw [e,map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm)
    ((LocalInt.mem_maximalIdeal_iff (x:=π)).mp (by rw [← h]; exact Ideal.mem_span_singleton_self _))
  have hu : IsUnit (n : LocalInt F) := (residue_ne_zero_iff_isUnit _).mp (by simpa)
  exact modn_bij n _ (Neron.Congruence.residue_surjective G π h)
    (Neron.Congruence.residue_nsmul_lift G π h hu)

namespace AV

variable (A : AV F) (n : ℕ)

theorem card_shortMW_local (hn : (n : LocalRes F) ≠ 0) :
    Nat.card (A.ShortMW n) = Nat.card (ntors (A.pts F) n) := by
  have h := Modn.map_bijective n _ A.localNeron_spec.bijective_points
  have g := A.localNeron.scheme.short_residue n hn
  unfold ShortMW
  rw [← Nat.card_congr (Equiv.ofBijective _ h.1), ← Nat.card_congr (Equiv.ofBijective _ h.2),
    Nat.card_congr (Equiv.ofBijective _ g.1), Nat.card_congr (Equiv.ofBijective _ g.2)]
  exact Modn.card (A := A.special.pts (LocalRes F)) n

variable (hg : A.Good) (hn : (n : LocalRes F) ≠ 0)
include hg hn

variable [NeZero n]

private theorem short_fixed (v : A.Short n) : v.val ∈ A.inertiaPts := by
  let j := ntors.map n A.inertiaPts.subtype
  have h : Bijective j := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun x y e => Subtype.ext (Subtype.ext (congrArg (fun v : A.Short n => v.val) e)),
      ?_⟩
    have := hg.isAV
    have : NeZero (n : LocalRes F) := ⟨hn⟩
    rw [Nat.card_congr (Equiv.ofBijective _ (A.bijective_ntors_specialize n hn))]
    exact (A.special.card_short n).trans ((congrArg (fun d => n ^ (2*d)) A.dim_special).trans (A.card_short n).symm)
  obtain ⟨w,rfl⟩ := h.2 v
  exact w.val.2

theorem agreeParts_localInertia (σ : GalAbs F) (hσ : σ ∈ localInertia F) :
    A.AgreeParts n σ 1 := by
  intro x z hz
  have := hg.isAV
  have : NeZero (n : LocalRes F) := ⟨hn⟩
  have := NeZero.of_faithfulSMul (LocalRes F) (AlgebraicClosure (LocalRes F)) n
  obtain ⟨y,hy⟩ := A.special.surjective_nsmul _ n (A.specialize (A.toInertiaPts x))
  obtain ⟨w,⟨hw,-⟩,-⟩ := A.specialize_lift n hn _ _ hy.symm
  have hw' : n • w.val = _ := congrArg Subtype.val hw
  let v : A.Short n := ⟨z-w, ntors.mem_iff.mpr (by rw [smul_sub, hw', hz]; exact sub_self _)⟩
  rw [one_smul]
  exact (show z ∈ A.inertiaPts from sub_add_cancel z w.val ▸ A.inertiaPts.add_mem (A.short_fixed n hg hn v) w.prop) σ hσ

private theorem part_descend (x : A.pts F) (z : A.pts (AlgebraicClosure F))
    (hz : n • z = A.extend F _ x) (hf : localFrob F • z = z) :
    ∃ y, A.extend F _ y = z := by
  refine A.gal_descend _ fun σ => ?_
  refine GalAbs.local_induction (P := fun σ => σ • z = z) σ (fun τ hτ => ?_) hf
    (fun _ _ h k => by rw [mul_smul,k,h]) ?_
  · rw [A.agreeParts_localInertia n hg hn τ hτ x z hz, one_smul]
  · let S := MulAction.stabilizer (GalAbs F) z
    exact S.isClosed_of_isOpen (S.isOpen_of_mem_nhds (A.gal_eventually_smul z))

private theorem tors_card :
    Nat.card (ntors (A.pts F) n) = Nat.card (A.invSpace n (A.ρₙ n (localFrob F))) := by
  let j (x : ntors (A.pts F) n) : A.invSpace n (A.ρₙ n (localFrob F)) :=
    ⟨ntors.map n (A.extend F _) x,
      LinearMap.mem_ker.mpr (sub_eq_zero.mpr (Subtype.ext (A.smul_extend _ x)))⟩
  refine Nat.card_congr (Equiv.ofBijective j ⟨?_,?_⟩)
  · intro x y h
    have := congrArg (fun t => t.val.val) h
    exact Subtype.ext (A.extend_injective _ _ this)
  · rintro ⟨v,hv⟩
    have hz : A.ρₙ n (localFrob F) v = v := sub_eq_zero.mp hv
    obtain ⟨x,hx⟩ := A.part_descend n hg hn 0 v (by rw [map_zero, ntors.smul_val])
      (congrArg Subtype.val hz)
    have ht : n • x = 0 := A.extend_injective F (AlgebraicClosure F)
      (by rw [map_nsmul,hx,map_zero,ntors.smul_val])
    exact ⟨⟨x,ht⟩,Subtype.ext (Subtype.ext hx)⟩

/-- The localization isomorphism from local points modulo n to Frobenius coinvariants. -/
theorem locMap_local_bijective : Bijective (A.locMap n _ (localFrob F) rfl) := by
  have : Finite (A.Coin n ((A.ρₙ n) (localFrob F))) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  rw [Nat.bijective_iff_injective_and_card, card_coin,
    A.card_shortMW_local n hn, A.tors_card n hg hn, and_iff_left rfl]
  rw [injective_iff_map_eq_zero, (Modn.mk_surjective n).forall]
  intro x hx
  obtain ⟨z,hz,hf⟩ := (A.mk_mem_relators n (localFrob F) x).mp (LinearMap.mem_ker.mpr hx)
  obtain ⟨y,hy⟩ := A.part_descend n hg hn x z hz hf
  exact (Modn.mk_eq_zero ..).mpr
    ⟨y,A.extend_injective F (AlgebraicClosure F) (by rw [map_nsmul,hy,hz])⟩

end AV

end Basic

namespace AV

variable {K : Type} [Field K] [NumberField K] [Places K]
variable (A : AV K) (n : ℕ) [NeZero n] (v : FPlace K)

/-- Transport to the local field on torsion. -/
@[expose] def shortLocal :
    A.Short n ≃ₗ[ZMod n] (A.locAV v).Short n :=
  LinearEquiv.ofBijective ((ntors.map n (A.mapPts v.prolong)).toZModLinearMap n)
    (A.bijective_ntors_map _ _ n)

private abbrev goLocal :
    A.pts (AlgebraicClosure K) →+ (A.locAV v).pts (AlgebraicClosure v.Completion) :=
  A.mapPts v.prolong

private theorem goLocal_smul (σ : GalAbs v.Completion) (x) :
    A.goLocal v (v.loc σ • x) = σ • A.goLocal v x := by
  change A.mapPts v.prolong _ = σ.restrictScalars K • A.mapPts v.prolong x
  rw [GS.smul_pts, GS.smul_pts, GS.mapPts_mapPts, GS.mapPts_mapPts]
  congr 2
  exact AlgHom.ext (GalAbs.restrict_apply v.prolong σ)

omit [NeZero n] in
private theorem goLocal_part {x : A.pts K} {z} (hz : n • z = A.extend K _ x) :
    n • A.goLocal v z =
      (A.locAV v).extend v.Completion _ (A.extend K v.Completion x) := by
  rw [← map_nsmul, hz]
  exact (A.mapPts_extend v.prolong x).trans (A.extend_extend x).symm

theorem shortLocal_ρₙ (σ : GalAbs v.Completion) (x : A.Short n) :
    A.shortLocal n v (A.ρₙ n (v.loc σ) x) =
      (A.locAV v).ρₙ n σ (A.shortLocal n v x) :=
  Subtype.ext (A.goLocal_smul v σ x)

/-- Transport to the local field on coinvariants. -/
def coinLocal (σ : GalAbs v.Completion) :
    A.Coin n (A.ρₙ n (v.loc σ)) ≃ₗ[ZMod n] (A.locAV v).Coin n ((A.locAV v).ρₙ n σ) :=
  Submodule.Quotient.equiv _ _ (A.shortLocal n v) <| by
    apply le_antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      refine ⟨A.shortLocal n v x, ?_⟩
      change _ = A.shortLocal n v (A.ρₙ n _ x - x)
      rw [map_sub, shortLocal_ρₙ]; rfl
    · rintro _ ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := (A.shortLocal n v).surjective x
      refine ⟨_,⟨x,rfl⟩,?_⟩
      change A.shortLocal n v (A.ρₙ n _ x - x) = _
      rw [map_sub, shortLocal_ρₙ]; rfl

theorem coinLocal_square (σ : GalAbs v.Completion) (a : A.ShortMW n) :
    A.coinLocal n v σ (A.locMap n _ _ rfl a) =
      (A.locAV v).locMap n _ σ rfl (Modn.map n (A.extend K v.Completion) a) := by
  obtain ⟨x,rfl⟩ := Modn.mk_surjective n a
  obtain ⟨z,hz⟩ := A.exists_part n x
  rw [A.locMap_mk n _ _ _ hz, Modn.map_mk]
  symm
  refine ((A.locAV v).locMap_mk n _ σ rfl (A.goLocal_part n v hz)).trans ?_
  refine congrArg ((A.locAV v).coinMk n ((A.locAV v).ρₙ n σ))
    (show _ = A.shortLocal n v (A.bump n (v.loc σ) hz) from Subtype.ext ?_)
  change _ = A.goLocal v (v.loc σ • z - z)
  rw [bump_eq, map_sub, goLocal_smul]

variable (hg : A.GoodAt v) (hn : (n : LocalRes v.Completion) ≠ 0)
include hg hn

theorem agreeParts_inertia {σ : GalAbs K} (hσ : σ ∈ v.inertia) :
    A.AgreeParts n σ 1 := by
  obtain ⟨σ,hσ,rfl⟩ := hσ
  intro x z hz
  rw [one_smul]
  have hi : Injective (A.goLocal v) := A.mapPts_injective _
  apply hi
  change A.goLocal v (v.loc σ • z) = _
  rw [goLocal_smul, (A.locAV v).agreeParts_localInertia n hg hn σ hσ _ _
    (A.goLocal_part n v hz), one_smul]

theorem exists_local_equiv :
    ∃ e : Modn n (A.pts v.Completion) ≃ₗ[ZMod n] A.Coin n (A.ρₙ n v.arithFrob),
      ∀ a, e (Modn.map n (A.extend K v.Completion) a) =
        A.locMap n _ v.arithFrob rfl a := by
  let t := A.coinLocal n v (localFrob v.Completion)
  refine ⟨(LinearEquiv.ofBijective _ ((A.locAV v).locMap_local_bijective n hg hn)).trans t.symm,
    fun a => t.symm_apply_eq.mpr (A.coinLocal_square n v _ a).symm⟩

end AV

theorem residue_ne_of_dvd (q : Nat.Primes) {n : ℕ} (h : n ∣ q.val - 1) :
    (n : LocalRes ℚ_[q]) ≠ 0 := by
  have : CharP (LocalRes ℚ_[q]) q.val := (ratPlace q).charP_localRes
  have hq := q.prop.two_le
  exact fun hn => by
    have := Nat.le_of_dvd (show 0 < q.val - 1 by omega)
      (((CharP.cast_eq_zero_iff _ q.val n).mp hn).trans h)
    omega

namespace AV

variable (A : AV ℚ) (n : ℕ) [NeZero n] (q : Nat.Primes)
variable (hg : A.GoodAt (ratPlace q)) (hn : (n : LocalRes ℚ_[q]) ≠ 0)
include hg hn

theorem relators_arithFrob :
    A.relators n (ratPlace q).arithFrob = LinearMap.ker (A.localizeShort n q) := by
  obtain ⟨e,he⟩ := A.exists_local_equiv n (ratPlace q) hg hn
  ext a
  rw [relators, LinearMap.mem_ker, LinearMap.mem_ker, ← he, EmbeddingLike.map_eq_zero_iff]
  rfl

theorem testOnto_arithFrob :
    A.TestOnto n (ratPlace q).arithFrob ↔ Surjective (A.localizeShort n q) := by
  obtain ⟨e,he⟩ := A.exists_local_equiv n (ratPlace q) hg hn
  unfold TestOnto Surjective
  rw [e.surjective.forall]
  apply forall_congr' fun y => exists_congr fun x => ?_
  rw [← he, e.injective.eq_iff]
  rfl

end AV

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
