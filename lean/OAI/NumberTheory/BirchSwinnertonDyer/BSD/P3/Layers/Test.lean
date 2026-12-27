module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Provision.Table
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Provision.EffaceTop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Provision.Supply
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh.Roots
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Recovery
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Degree-two global test and assembly
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common
open BSDSpec.Laurent.Layers

namespace Provision

open CRep _root_.CategoryTheory CategoryTheory Topology NumberField

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}

section Split
variable (r : Ref K) {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (i : P →ₜ* GalS K S) {e : ℕ} (he : SupportedOn S e)
    (m : ℕ) (hm : Nat.card (ClassGroup (𝓞 K)) ≤ m)
    (rest : (muS K _ (he.pow m)).restH i 1 = 0)

include hm rest

private lemma kill_mu {n : ℕ} (hd : n ∣ e)
    (x) (hx : (muS K n (he.of_dvd hd)).locH r 2 x = 0) :
    (muS K n (he.of_dvd hd)).restH i 2 x = 0 := by
  have ses := muS.strictSES_power K ((he.of_dvd hd).mul (he.pow m))
  obtain ⟨z,rfl⟩ := ((ses.exact₁ 1).ex x).mp
    (PTHigh.Roots.kill_inclusion r _ _ he hd _ hm x hx)
  exact (ConcreteCategory.congr_hom (ses.restH_δ i 1).symm z).trans (by
    rw [ConcreteCategory.comp_apply, rest]; exact map_zero _)

private lemma kill_split
    (triv : ∀ g x, (muS K e he).ρ g x = x)
    (M : CRep ℤ (GalS K S)) [Finite M] [DiscreteTopology M]
    (k : KilledBy e M) (s : ∀ g x, M.ρ g x = x)
    (x) (hx : M.locH r 2 x = 0) : M.restH i 2 x = 0 := by
  obtain ⟨I,_,d,hd,⟨a⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' M
  let b := a.trans (DirectSum.addEquivProd _)
  have dvd j : d j ∣ e := by
    obtain ⟨y,hy⟩ := b.surjective fun _ => 1
    have h := congr_fun (map_nsmul b e y).symm j
    rw [hy,k,map_zero] at h
    change e • (1 : ZMod (d j)) = 0 at h
    rwa [nsmul_one,ZMod.natCast_eq_zero_iff] at h
  let V j := muS K _ (he.of_dvd (dvd j))
  have (j : I) : NeZero (d j) := ⟨(zero_lt_one.trans (hd j)).ne'⟩
  let c (j) : ZMod (d j) ≃+ V j :=
    addEquivOfAddCyclicCardEq ((Nat.card_zmod _).trans (muS.card K _ _).symm)
  let f : M ⟶ pi V := Hom.ofAdd (b.trans (AddEquiv.piCongrRight c)).toAddMonoidHom
    (fun g y => by
      rw [s]
      funext j
      have h (z) : (V j).ρ g z = z :=
        have inj : Function.Injective (muS.inclusion K e he (dvd j)) :=
          muRep.inclusion_injective K (dvd j)
        inj (((muS.inclusion K e he (dvd j)).comm g z).trans (triv ..))
      exact (h _).symm)
    continuous_of_discreteTopology
  have : IsIso (f.res i) := (f.res i).isIso_of_bijective_discrete
    (b.trans (AddEquiv.piCongrRight c)).bijective
  have : IsIso ((f.res i).H 2) := inferInstanceAs (IsIso ((HFunctor ℤ P 2).map (f.res i)))
  apply (ConcreteCategory.bijective_of_isIso ((f.res i).H 2)).1
  rw [map_zero]
  apply (pi.H_bijective (fun j => (V j).res i) 2).1
  funext j
  change (((pi.π V j).res i).H 2) _ = ((pi.π V j).res i).H 2 0
  let g := f ≫ pi.π V j
  rw [map_zero, ← ConcreteCategory.comp_apply, ← Hom.H_comp]
  change (g.res i).H 2 (M.restH i 2 x) = 0
  rw [← ConcreteCategory.comp_apply, restH_naturality, ConcreteCategory.comp_apply]
  refine kill_mu r i he m hm rest (dvd j) (g.H 2 x) ?_
  rw [← ConcreteCategory.comp_apply, locH_naturality, ConcreteCategory.comp_apply,
    hx,map_zero]

end Split

variable {two : HasTwo S} {r : Ref K}

private lemma kill_loc (M : Raw.FRep (GalS K S)) {J}
    (safe : (tableau two r).Safe (probe M) J)
    (u4 : ∀ g ∈ J, (tableau two r).mu 4 g = 1) :
    (M.obj.tableUnit J.quotient).localH r 2 = 0 := by
  ext x
  apply localH_ext
  intro v
  rw [← ConcreteCategory.comp_apply, localProj_naturality]
  suffices ((M.obj.tableUnit J.quotient).loc r v.val).H 2 = 0 by
    rw [this, Limits.comp_zero]; exact (map_zero _).symm
  by_cases hv : (tableau two r).arch v
  swap
  · exact safe_local M safe v hv
  let χ := J.quotient.comp (GalS.loc S r v.val)
  have inj : Function.Injective χ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    apply (supply two r).archFaithful v hv
    rw [map_one]
    exact u4 _ ((QuotientGroup.eq_one_iff _).mp hg)
  have : Subsingleton (((M.obj.table J.quotient).loc r v.val).H 2) :=
    (M.obj.loc r v.val).subsingleton_H_table χ inj (by decide)
  ext
  exact Subsingleton.elim _ _

section Restrict

variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

private lemma loc_res_zero (un : FieldUnram K L S) (M : Raw.FRep (GalS K S)) {J}
    (safe : (tableau two r).Safe (probe M) J)
    (u4 : ∀ g ∈ J, (tableau two r).mu 4 g = 1)
    (hr : (GalS.restrict S i).range = J.toSubgroup)
    (s : Ref L) (x) :
    (M.obj.res (GalS.restrict S i)).locH s 2
      (M.obj.restH (GalS.restrict S i) 2 x) = 0 := by
  have hi := GalRam.restrict_isOpenEmbedding i un
  obtain ⟨e,he⟩ := presentation M.obj J _ hi hr
  rw [← coindDiag_shapiroH M.obj _ hi, ConcreteCategory.comp_apply]
  apply (locH_shapiro_zero i un r s ..).mp
  rw [← he, Hom.H_comp, ← ConcreteCategory.comp_apply, Category.assoc,
    locH_naturality r e.hom, ← Category.assoc, locH_naturality,
    kill_loc M safe u4, Limits.comp_zero, Limits.zero_comp]
  rfl

private lemma rho {n : ℕ} (hn : SupportedOn S n)
    (g : GalS L S) (x : muS L n hn) :
    (muS L n hn).ρ g x =
      ((tableau two r).mu n (GalS.restrict S i g)).val.val • x := by
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨g,rfl⟩ := GalRam.proj_surjective L S g
  rw [GalRam.restrict_proj, tableau_mu two r hn, cycMod_galRestrict]
  exact muRep.rho_eq_cycMod g x

end Restrict

public lemma test_two (M : Raw.FRep (GalS K S)) {N}
    (test : (tableau two r).GlobalTest 2 (probe M) N) :
    (M.obj.tableUnit N.quotient).H 2 = 0 := by
  rw [Tableau.GlobalTest, _root_.ite_eq_left rfl] at test
  obtain ⟨e,H,J,p,d,j,c⟩ := test
  obtain ⟨L,_,_,_,_,i,un,hr,size⟩ := tableau_size two r J
  let m := (tableau two r).size J
  have hm : Nat.card (ClassGroup (𝓞 L)) ≤ m := by
    rw [Nat.card_eq_fintype_card]
    exact size.ge
  let φ := GalS.restrict S i
  let P := N.toSubgroup.comap φ.toMonoidHom
  let ψ : P →ₜ* GalS L S := ⟨P.subtype,continuous_subtype_val⟩
  have hφ := GalRam.restrict_isOpenEmbedding i un
  have hψ : IsOpenEmbedding ψ :=
    (N.isOpen'.preimage φ.continuous).isOpenEmbedding_subtypeVal
  refine table_zero M.obj N (φ.comp ψ) (hφ.comp hψ) ?_ ?_
  · ext g
    constructor
    · rintro ⟨g,rfl⟩; exact g.prop
    · intro hg
      obtain ⟨g,rfl⟩ := show g ∈ φ.range from hr.symm ▸ c.1 hg
      exact ⟨⟨g,hg⟩,rfl⟩
  rw [restH_comp]
  have safe : (tableau two r).Safe (probe M) J := ⟨e,H,p,d⟩
  obtain ⟨he,⟨k,s⟩,u,u4⟩ := p
  change SupportedOn S e at he
  have mem g : φ g ∈ H := j (show _ ∈ J.toSubgroup by rw [← hr]; exact ⟨g,rfl⟩)
  have rest : (muS L _ (he.pow m)).restH ψ 1 = 0 := by
    have : NeZero e := ⟨he.ne_zero⟩
    refine clears_one (he.pow m).ne_zero _ c φ hφ hr _ (muS.killedBy L _) ?_
      ψ (fun g => g.prop)
    intro t g x
    rw [rho (two := two) (r := r) i, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
  have triv g x : (muS L e he).ρ g x = x := by
    rw [rho (two := two) (r := r) i, u _ (mem g), ← u _ (mem 1),
      ← rho, map_one]
    rfl
  ext x
  exact kill_split (Ref.canon L) ψ he m hm rest triv (M.obj.res φ) k
    (fun g => s _ (mem g)) _ (loc_res_zero i un M safe
      (fun g h => u4 g (j h)) hr _ x)

end Provision

open Provision

public theorem tableau_claims_impl {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes} (two : HasTwo S) (r : Ref K) :
    Claims two r where
  supply := supply two r
  localTest := localTest
  test_two := test_two
  test_three := test_three
  safe_compact := safe_compact
  safe_local := safe_local

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers
