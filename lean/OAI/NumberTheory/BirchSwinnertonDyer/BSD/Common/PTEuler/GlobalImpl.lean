module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LocalEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.Defect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.GAb.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LocalOne
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ShapiroH
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.muS.Mu
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.PTHighExcision
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Present

/-!
Global Euler characteristic with compact supports.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler
open _root_.CategoryTheory CategoryTheory _root_.HomologicalComplex HomologicalComplex CRep Function

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Places K] [Places L] [Algebra K L]
    {S T : Finset Nat.Primes} (r : Ref K)

private def gd (M : CRep ℤ (GalS K S)) := e3 0 (M.compact r)

private lemma gd_eq (M : CRep ℤ (GalS K S)) :
    gd r M = lc (M.Hc r 1) - lc (M.Hc r 2) + lc (M.Hc r 3) := rfl

private lemma gd_addOn : AddOn S (gd r (S := S)) where
  congr e := e3_iso 0 ((compactFunctor ℤ S r).mapIso e)
  ses := by
    intro M N P _ _ _ hm hn hp f g e
    exact e3_ses (e.compact r) 0 (M.finite_Hc r hm) (N.finite_Hc r hn) (P.finite_Hc r hp)
      (P.subsingleton_Hc r hp 0 (by norm_num)) (M.subsingleton_Hc r hm 4 (by norm_num))

private lemma gd_zero_iff (M : CRep ℤ (GalS K S)) [DiscreteTopology M]
    (h : Admissible S M) :
    gd r M = 0 ↔ Nat.card (M.Hc r 1) * Nat.card (M.Hc r 3) = Nat.card (M.Hc r 2) := by
  have pos (j) : 0 < (Nat.card (M.Hc r j) : ℝ) :=
    have := M.finite_Hc r h j
    lc_posarg _
  rw [gd_eq,sub_add_eq_add_sub, sub_eq_zero,lc,lc,lc,
    ← Real.log_mul (pos _).ne' (pos _).ne',
    Real.log_injOn_pos.eq_iff (mul_pos (pos _) (pos _)) (pos _),← Nat.cast_mul,
    Nat.cast_inj]

private lemma gd_zero_of_enlarge (M : CRep ℤ (GalS K S)) [DiscreteTopology M]
    (h : Admissible S M) (hst : S ⊆ T) (he : gd r (M.enlargeS hst) = 0) : gd r M = 0 := by
  have e := M.card_Hc_enlarge h r hst
  have h' : Admissible T (M.enlargeS hst) := h.mono hst
  rw [(gd_zero_iff r _ h').mp he, mul_comm _ (Nat.card (M.Hc r 2))] at e
  have := (M.enlargeS hst).finite_Hc r h' 2
  exact (gd_zero_iff r M h).mpr (Nat.eq_of_mul_eq_mul_right Nat.card_pos e)

private lemma gd_coind (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (u : FieldUnram K L S) (N : CRep ℤ (GalS L S)) (s : Ref L) :
    gd r (N.coindRam i u) = gd s N := by
  have h (j) := lc_iso (N.compactShapiro i u r s j)
  rw [gd_eq,gd_eq,h,h,h]


private lemma gd_of_inj (M : CRep ℤ (GalS K S)) [DiscreteTopology M] [Finite M]
    {p : ℕ} (hp : SupportedOn S p) (k : KilledBy p M)
    (hi : Function.Injective (M.locH r 2)) :
    gd r M = (lc (M.H 1) - lc (M.H 0)) -
      (lc ((M.cartier (muS K p hp)).localH r 0) - lc ((M.cartier (muS K p hp)).H 0)) := by
  have h := k.admissible hp
  have l1 : lc (M.localH r 1) = lc (M.localH r 0) + lc ((M.cartier (muS K p hp)).localH r 0) := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have := M.finite_localH r 0
    have := (M.cartier (muS K p hp)).finite_localH r 0
    exact lc_add (M.card_localH_one r hp k)
  have c3 : lc (M.Hc r 3) = lc ((M.cartier (muS K p hp)).H 0) := by
    rw [lc,M.card_Hc_three r hp k,lc]
  have left := lr_left (M.fromCompact r 0) (M.subsingleton_Hc r h 0 (by norm_num))
  have right : lr (M.fromCompact r 2) = 0 := by
    apply lr_zero
    ext x
    apply hi
    exact ((M.loc_exact₂ r 2).ex _).mpr ⟨x,rfl⟩ |>.trans (map_zero _).symm
  have t (j) :
      lc (M.Hc r (j+1)) = lc (M.localH r j) - lc (M.H j) +
        lr (M.fromCompact r j) + lr (M.fromCompact r (j+1)) := by
    rw [lc_exact (M.loc_exact₁ r j) (M.finite_Hc r h _),
      lc_exact (M.loc_exact₂ r j) (M.finite_H_global h _),
      lc_exact (M.loc_exact₃ r j) (M.finite_localH r _)]
    ring
  have t0 := t 0; have t1 := t 1
  rw [show (0:ℤ)+1 = 1 from rfl] at t0
  rw [show (1:ℤ)+1 = 2 from rfl] at t1
  rw [gd_eq,c3,t0,t1,left,right,l1]
  ring

private lemma loc_map {M N : CRep ℤ (GalS K S)}
    (f : M ⟶ N) (hn : Function.Injective (N.locH r 2))
    (x y : M.H 2) (h : M.locH r 2 x = M.locH r 2 y) :
    f.H 2 x = f.H 2 y := by
  apply hn
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
    locH_naturality,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,h]

private lemma loc_retract {M N : CRep ℤ (GalS K S)}
    (t : Retract M N) (hn : Function.Injective (N.locH r 2)) :
    Function.Injective (M.locH r 2) := by
  intro x y h
  have e : t.i.H 2 ≫ t.r.H 2 = 𝟙 _ := by rw [← Hom.H_comp,t.retract,Hom.H_id]
  change (𝟙 (M.H 2)) x = (𝟙 (M.H 2)) y
  rw [← e,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply, loc_map r t.i hn x y h]

section
variable {p : ℕ} [Fact p.Prime]

private lemma vector_aux (K A : Type) [Field K] [AddCommGroup A] [Module K A] [Finite A] :
    ∃ (I : Type) (_ : Finite I), Nonempty (A ≃+ (I → K)) :=
  have : Module.Finite K A := .of_finite
  ⟨_,inferInstance,⟨(Module.finBasis K A).equivFun.toAddEquiv⟩⟩

private lemma vector_p (A Y : Type) [AddCommGroup A] [AddCommGroup Y] [Finite A]
    (k : KilledBy p A) (hy : CyclicOf p Y) :
    ∃ (I : Type) (_ : Finite I), Nonempty (A ≃+ (I → Y)) := by
  let : Module (ZMod p) A := AddCommGroup.zmodModule k
  obtain ⟨I,h,⟨b⟩⟩ := vector_aux (ZMod p) A
  let e : ZMod p ≃+ Y := GAb.cyclicOf_zmod.equiv.trans hy.equiv.symm
  exact ⟨I,h,⟨b.trans (AddEquiv.piCongrRight fun _ ↦ e)⟩⟩

private lemma loc_triv (M Y : CRep ℤ (GalS K S)) [DiscreteTopology M] [Finite M]
    [DiscreteTopology Y] (k : KilledBy p M) (hy : CyclicOf p Y)
    (tm : ∀ g, M.ρ g = 1) (ty : ∀ g, Y.ρ g = 1)
    (h : Function.Injective (Y.locH r 2)) :
    Function.Injective (M.locH r 2) := by
  obtain ⟨I,_,⟨u⟩⟩ := vector_p M Y k hy
  let f : M ⟶ pi (fun _ : I ↦ Y) :=
    Hom.ofAdd u.toAddMonoidHom (fun g x ↦ by
      rw [tm,Module.End.one_apply]
      exact funext fun i ↦ by rw [pi.rho_apply,ty,Module.End.one_apply])
      continuous_of_discreteTopology
  have := Hom.isIso_of_bijective_discrete f u.bijective
  refine loc_retract r (.ofIso (asIso f)) ?_
  intro x y hxy
  exact (pi.H_bijective (fun _ : I ↦ Y) 2).injective (funext fun i ↦ loc_map r (pi.π (fun _ : I ↦ Y) i) h x y hxy)

variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (u : FieldUnram K L S)
    (hp : SupportedOn S p) (hc : p.Coprime (Module.finrank K L))
    (M : CRep ℤ (GalS K S)) [Finite M] [DiscreteTopology M] (k : KilledBy p M)
    (tm : (GalS.restrict S i).range ≤ M.ρ.ker)
    (ty : (GalS.restrict S i).range ≤ (muS K p hp).ρ.ker)

include u hc k tm ty

private lemma loc_split (h : PrincipalOut L S) :
    Function.Injective (M.locH r 2) := by
  let φ := GalS.restrict S i
  have hφ := GalRam.restrict_isOpenEmbedding i u
  rw [← GalRam.index_range_restrict i u] at hc
  obtain ⟨t⟩ := M.retract_coind φ hφ k hc
  refine loc_retract r t ((M.res φ).locH_injective_coind i u r (Ref.canon L) 2 ?_)
  exact loc_triv _ (M.res φ) ((muS K p hp).res φ) k (muS.isCyclicOf hp K)
    (fun g ↦ tm ⟨g,rfl⟩) (fun g ↦ ty ⟨g,rfl⟩)
    (loc_retract _ (.ofIso (muS.restrictIso i hp)) (muS.injective_locH hp _ h))

private lemma gd_principal [IsGalois K L] (h : PrincipalOut L S) :
    gd (Ref.canon K) M = 0 := by
  have hi := loc_split (Ref.canon K) i u hp hc M k tm ty h
  rw [gd_of_inj _ _ hp k hi,low_global i u hp hc h M k tm ty,sub_self]

private lemma gd_split [IsGalois K L] : gd (Ref.canon K) M = 0 := by
  obtain ⟨T,hst,h⟩ := exists_principalOut L S
  refine gd_zero_of_enlarge _ M (k.admissible hp) hst ?_
  have extend (X : CRep ℤ (GalS K S)) (hx : (GalS.restrict S i).range ≤ X.ρ.ker) :
      (GalS.restrict T i).range ≤ (X.enlargeS hst).ρ.ker := by
    rintro _ ⟨a,rfl⟩
    change GalRam.transition K (show (S : Set _) ⊆ (T : Set _) from hst)
      (GalRam.restrict _ i a) ∈ X.ρ.ker
    rw [GalRam.transition_restrict]
    exact hx ⟨_,rfl⟩
  exact gd_principal i (u.mono hst) (hp.mono hst) hc _ k (extend _ tm)
    ((extend _ ty).trans (ker_iso (muS.enlargeIso K p hp hst))) h

end

private lemma gd_passes {p : ℕ} [Fact p.Prime] (hp : SupportedOn S p) :
    IsAdditive.Passes p (muS K p hp) (gd (Ref.canon K)) := by
  intro V hn ho hc hy M _ _ k hm
  obtain ⟨E,_,_,_,_,i,u,he,hg⟩ := GalRam.exists_extension V ho
  have := hg hn
  rw [← he] at hc hy hm
  rw [GalRam.index_range_restrict i u] at hc
  exact gd_split i u hp hc M k hm hy

private lemma gd_zero (M : CRep ℤ (GalS K S)) [DiscreteTopology M] (h : Admissible S M) :
    gd r M = 0 := by
  have ha := gd_addOn r (S := S)
  refine ha.zero ?_ M h
  intro p hp N _ _ k
  have hs := SupportedOn.prime hp
  refine (ha.isAdditive hs).zero (muS.card K p hs) ?_ N k
  intro U ho
  obtain ⟨E,_,_,_,_,i,u,hi,-⟩ := GalRam.exists_extension U ho
  refine ⟨GalS E S, inferInstance,inferInstance,inferInstance,
    GalS.restrict S i, GalRam.restrict_isOpenEmbedding i u,hi,?_⟩
  intro V hn ho hc hy X _ _ k hx
  exact (gd_coind r i u X _).trans (gd_passes hs V hn ho hc
    (hy.trans (ker_iso (muS.restrictIso i hs))) X k hx)


public theorem eulerCompact (M : CRep ℤ (GalS K S)) [DiscreteTopology M] (h : Admissible S M) :
    Nat.card (M.Hc r 1) * Nat.card (M.Hc r 3) = Nat.card (M.Hc r 2) :=
  (gd_zero_iff r M h).mp (gd_zero r M h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler
