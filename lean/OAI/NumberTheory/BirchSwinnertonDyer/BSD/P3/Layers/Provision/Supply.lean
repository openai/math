module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Provision.Cyclotomic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Provision.EffaceTop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilCores
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude

/-!
# Availability of levels for all the prescriptions
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers

open Common
open BSDSpec.Laurent.Layers

namespace Provision

open CRep Filter Topology BSDSpec.Laurent

section Clears

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma finite_Z1 (M : CRep ℤ G) [Finite M] [Finite (M.H 1)] :
    Finite M.Z1 := by
  have : Finite M.H1 := Finite.of_surjective _ M.h1Equiv.surjective
  choose s hs using fun x : M.H1 => H1.mk_surjective x
  refine Finite.of_surjective (fun p : M.H1 × M => s p.1 + M.coboundary p.2) ?_
  intro z
  obtain ⟨y,hy⟩ := (H1.mk_eq_mk_iff ..).mp (hs (H1.mk z)).symm
  exact ⟨(_,y), show s (H1.mk z) + M.coboundary y = z by rw [hy, add_sub_cancel]⟩
variable [CompactSpace G] [TotallyDisconnectedSpace G]

private lemma clears {e : ℕ} [NeZero e] (χ : G →ₜ* (ZMod e)ˣ)
    (fin : ∀ (M : CRep ℤ G) [Finite M] [DiscreteTopology M],
      KilledBy e M → Finite (M.H 1))
    (H : Level G) : ∃ N, Clears χ H N := by
  let i : H.toSubgroup →ₜ* G := ⟨H.toSubgroup.subtype,continuous_subtype_val⟩
  have hi : IsOpenEmbedding i := H.isOpen'.isOpenEmbedding_subtypeVal
  let M := CRep.of
    ((Algebra.lmul ℤ (ZMod e)).toMonoidHom.comp
      ((Units.coeHom _).comp (χ.comp i).toMonoidHom))
    ((Units.continuous_val.comp ((χ.comp i).continuous.comp continuous_fst)).mul continuous_snd)
  have := M.finite_coind i hi
  have := M.discrete_coind i hi
  have : Finite ((M.coind i hi).H 1) := fin _ fun x =>
    Subtype.ext (funext fun g => show e • (_ : ZMod e) = 0 by simp [nsmul_eq_mul])
  have : Finite (M.H 1) := Finite.of_surjective _
    (CategoryTheory.ConcreteCategory.bijective_of_isIso (M.shapiroH i hi 1).hom).2
  have := finite_Z1 M
  have small : {g | ∀ z : M.Z1, z g = 0} ∈ 𝓝 1 :=
    eventually_all.mpr fun z => (isOpen_discrete {0} |>.preimage z.continuous).mem_nhds z.one
  rw [hi.isInducing.nhds_eq_comap, map_one] at small
  obtain ⟨s,hs,sub⟩ := mem_comap.mp small
  obtain ⟨N,hN⟩ := (OpenNormalSubgroup.eventually_subset hs).exists
  exact ⟨H ⊓ N,inf_le_left,fun f hf h g hg => sub (hN hg.2) (.mk f hf h)⟩

private lemma eventually_split (M : Impact.Coeff G) :
    ∀ᶠ H in atBot, Split (Nat.card M.B) H M := by
  filter_upwards [OpenNormalSubgroup.eventually_subset
    ((M.lc {M.act 1}).mem_nhds (x := 1) rfl)] with H h
  refine ⟨fun _ => card_nsmul_eq_zero', fun g hg x => ?_⟩
  rw [show M.act g = _ from h hg, M.one]
  rfl

private lemma eventually_trivial {e : ℕ} (χ : G →ₜ* (ZMod e)ˣ) :
    ∀ᶠ (H : Level G) in atBot, ∀ g ∈ H, χ g = 1 := by
  filter_upwards [OpenNormalSubgroup.eventually_subset
    (((isOpen_discrete {1}).preimage χ.continuous).mem_nhds (x := 1) (map_one χ))] with H h
  exact fun g hg => h hg

end Clears

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (two : HasTwo S) (r : Ref K)

private lemma deep_mono {e H N N'} (h : (tableau two r).Deep e H N)
    (le : N' ≤ N) : (tableau two r).Deep e H N' := by
  intro v hv
  let q := QuotientGroup.map N'.toSubgroup N.toSubgroup (.id _) le
  apply dvd_trans _ (Subgroup.card_map_dvd _ q)
  rw [Subgroup.map_map]
  exact h v hv

lemma supply : (tableau two r).Supply := by
  let T := tableau two r
  have clearsGlob e H (he : Weight S e) : ∃ N, Clears (T.mu e) H N := by
    have : NeZero e := ⟨SupportedOn.ne_zero he⟩
    exact clears _ (fun M _ _ k => M.finite_H_global (k.admissible he) _) H
  have clearsLoc v e H (he : e ≠ 0) : ∃ N, Clears (T.nu v e) H N := by
    have : NeZero e := ⟨he⟩
    exact clears _ (fun M _ _ _ => finite_H_place _ M _) H
  have safe M (h : Supported S M) :
      ∃ l, Within (Nat.card M.B) l ∧ T.Safe M (T.lease l) := by
    obtain ⟨H,k,c,c4⟩ := ((eventually_split M).and ((eventually_trivial
      (T.mu (Nat.card M.B))).and (eventually_trivial (T.mu 4)))).exists
    obtain ⟨l,w,d⟩ := deep two r _ H h
    exact ⟨l,w,_,H,⟨h,k,c,c4⟩,d⟩
  refine {
    archFaithful := archFaithful two r
    cyclo := tableau_lease two r
    cyclic := cyclic two r
    anti := anti two r
    deep := deep two r
    clears := clearsGlob
    clearsLocal := clearsLoc
    depthLocal := depthLocal two r
    safe_mono := ?_
    exists_safe := safe
    exists_globalTest := ?_
    exists_localTest := ?_
  }
  · rintro M N N' ⟨e,H,p,d⟩ h
    exact ⟨e,H,p,deep_mono two r d h⟩
  · intro d M h
    obtain ⟨l,-,s⟩ := safe M h
    by_cases hd : d = 2
    swap
    · refine ⟨T.lease l,?_⟩
      rw [Tableau.GlobalTest, _root_.ite_eq_right hd]
      exact test_three_of_safe s
    obtain ⟨e,H,p,t⟩ := s
    let J := H ⊓ T.lease l
    obtain ⟨N,c⟩ := clearsGlob _ J (SupportedOn.pow p.1 (T.size J))
    refine ⟨N,?_⟩
    rw [Tableau.GlobalTest, _root_.ite_eq_left hd]
    exact ⟨e,H,J,p,deep_mono two r t inf_le_right,inf_le_left,c⟩
  · intro d v M
    by_cases hv : T.arch v
    · let χ := (T.mu 4).comp (GalS.loc S r v.val)
      obtain ⟨N,h⟩ := (eventually_trivial χ).exists
      exact ⟨N,fun _ => bot_unique fun g hg =>
        archFaithful two r v hv ((h g hg).trans (map_one χ).symm),
        fun h' => (h' hv).elim⟩
    let e := Nat.card M.B
    have he : e ≠ 0 := Nat.card_pos.ne'
    obtain ⟨H,k,c⟩ := ((eventually_split M).and (eventually_trivial (T.nu v e))).exists
    by_cases hd : d = 2
    · obtain ⟨N,t⟩ := clearsLoc v e H he
      exact ⟨N, fun h => (hv h).elim, fun _ => ⟨e,H,he,k,c,by rwa [_root_.ite_eq_left hd]⟩⟩
    · obtain ⟨N,t⟩ := depthLocal two r v e H hv he
      exact ⟨N, fun h => (hv h).elim, fun _ => ⟨e,H,he,k,c,by rwa [_root_.ite_eq_right hd]⟩⟩

end Provision
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers
