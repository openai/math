module
import OAI.NumberTheory.Langlands.BZ.RankOne
import OAI.NumberTheory.Langlands.WhBasic
import OAI.NumberTheory.Langlands.SmRep.Twist

public import OAI.NumberTheory.Langlands.BZ.SphericalTheory
import OAI.NumberTheory.Langlands.BZ.CompactProducts
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.NumberTheory.Langlands.BZ.StringClosure
import OAI.NumberTheory.Langlands.BZ.LetterBasic
import OAI.NumberTheory.Langlands.BZ.Irr.WhGeneric
import OAI.NumberTheory.Langlands.BZ.SupportProof
import OAI.NumberTheory.Langlands.BZ.Cuts
import OAI.NumberTheory.Langlands.BZ.Fusion
import OAI.NumberTheory.Langlands.BZ.SegmentMap
import OAI.NumberTheory.Langlands.SmRep.AdmissibleLength
import OAI.NumberTheory.Langlands.SmRep.Length
import OAI.NumberTheory.Langlands.ParabolicLemmas
import OAI.NumberTheory.Langlands.MaxK

/-!
# Closure for SphericalTheory
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Topology.Langlands

open MGL Irr
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n a b : ℕ}

private lemma spherical_prod (h : a+b=n) (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)) :
    (prodAt h π τ).Spherical ↔ π.Spherical ∧ τ.Spherical := by
  simp only [SmRep.Spherical, ← Submodule.rank_eq_zero.not]
  rw [← (fixedProd h π τ).rank_eq, rank_tensorProduct']
  exact mul_ne_zero_iff

private lemma emptyS : (induce (K := K) []).Spherical :=
  (Submodule.ne_bot_iff _).mpr ⟨(1:ℂ), fun _ _ => rfl,show (1:ℂ) ≠ 0 from one_ne_zero⟩

private lemma spherical_ind (l : List (Irr K)) :
    (induce l).Spherical ↔ ∀ x ∈ l, x.Spherical := by
  induction l with
  | nil => simp [emptyS]
  | cons x l ih =>
    rw [induce_cons,spherical_prod,ih,List.forall_mem_cons]
    rfl

private lemma central_u {x : Irr K} (hx : x.Spherical) : x.central.Unramified := by
  intro y hy
  obtain ⟨v,f,n⟩ := (Submodule.ne_bot_iff _).mp hx
  have g : scalar (Fin x.rank) y ∈ maxK _ _ := by
    rw [mem_maxK_iff_det]
    constructor
    · intro i j
      simp [scalar,Matrix.scalar_apply, Matrix.diagonal_apply]
      split <;> simp [hy]
    · simp [scalar,hy]
  have e := f _ g
  rw [rho_scalar] at e
  exact Units.ext (smul_left_injective ℂ n (e.trans (one_smul ℂ v).symm))

private def vol (π : SmRep (MGL n K)) := Module.finrank ℂ (π.fixed (maxK n K))

private lemma dim_one {s : Letter K} (u : s.Unramified) : vol s.toIrr.rep = 1 := by
  let χ := s.toIrr.central
  rw [show s.toIrr = ofChar χ from (ofChar_central (x := s.toIrr) u.1).symm,
    vol,(rep_ofChar χ).finrank_fixed_eq]
  have t : (SmRep.char (detChar (n := 1) χ)).fixed (maxK 1 K) = ⊤ := by
    refine top_unique (fun v _ g h => ?_)
    rw [(hasCentral_char χ).rho_one,u.2 _ (norm_det_of_mem_maxK h)]
    exact one_smul ℂ v
  erw [t,finrank_top]
  exact Module.finrank_self ℂ

variable [StringTheory K]

private lemma adm {π : SmRep (MGL n K)} (l : π.FiniteLength) : π.Admissible :=
  l.admissible (fun _ => BasicTheory.admissible)

private lemma vol_s (x : Irr K) : x.Spherical ↔ 0 < vol x.rep := by
  have := x.admissible (maxK _ _) (isOpen_maxK ..)
  rw [vol, Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
  rfl

private lemma vol_packet (l : List (Irr K)) :
    ((packet l).map (fun x => vol x.rep)).sum = vol (induce l) := by
  have k : IsCO (maxK (totalRank l) K) := ⟨isCompact_maxK .., isOpen_maxK ..⟩
  rw [packet,constituents,Multiset.map_map]
  symm
  have f := finiteLength_induce l
  exact f.eq_sum_factors vol
    (fun π _ => by simp [vol]; exact Subsingleton.elim _ _)
    (fun e => e.finrank_fixed_eq _)
    (fun e hs => e.finrank_fixed_eq (adm (hs.finiteLength f)) k)

private lemma sphere_exists (l : List (Irr K)) (s : ∀ x ∈ l, x.Spherical) :
    ∃ x ∈ packet l, x.Spherical := by
  by_contra! n
  have v := (vol_packet l).symm.trans (Multiset.sum_eq_zero (fun _ m => by
    obtain ⟨x,k,rfl⟩ := Multiset.mem_map.mp m
    exact Nat.eq_zero_of_not_pos ((vol_s x).not.mp (n x k))))
  have := adm (finiteLength_induce l) _ (isOpen_maxK ..)
  exact (Nat.ne_of_gt (Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
    ((spherical_ind l).mpr s)))) v

omit [StringTheory K] in
private lemma vol_ind (l : List (Letter K)) (u : ∀ x ∈ l, x.Unramified) :
    vol (induce (l.map Letter.toIrr)) = 1 := by
  induction l with
  | nil =>
    have t : (induce (K := K) []).fixed (maxK (totalRank (K := K) []) K) = ⊤ :=
      top_unique fun _ _ _ _ => rfl
    erw [List.map_nil,vol,t,finrank_top]
    exact Module.finrank_self ℂ
  | cons a l ih =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp u
    erw [List.map_cons,induce_cons,vol,← (fixedProd rfl _ _).finrank_eq,
      Module.finrank_tensorProduct]
    exact (congrArg₂ (· * ·) (dim_one p) (ih q)).trans (one_mul _)

private lemma sphere_unique {x y : Irr K} (a : x.Spherical) (b : y.Spherical)
    (e : x.support = y.support) (u : ∀ t ∈ x.support, t.Unramified) : x = y := by
  obtain ⟨l,r⟩ := show ∃ l, Multiset.ofList l = x.support from Quot.exists_rep _
  have vx := (vol_s x).mp a
  have vy := (vol_s y).mp b
  have mx := mem_letters_iff.mpr r.symm
  have my := mem_letters_iff.mpr (e.symm.trans r.symm)
  rw [← r] at u
  have s := (vol_packet _).trans (vol_ind l u)
  by_contra n
  obtain ⟨m,h⟩ := Multiset.exists_cons_of_mem mx
  rw [h] at my s
  obtain ⟨_,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp my).resolve_left (Ne.symm n))
  simp only [Multiset.map_cons,Multiset.sum_cons] at s
  omega

private lemma unram {s : Letter K} : s.Unramified ↔ s.rank = 1 ∧ s.toIrr.Spherical :=
  ⟨fun u => ⟨u.1,(vol_s _).mpr (by rw [dim_one u]; decide)⟩, fun ⟨r,g⟩ => ⟨r,central_u g⟩⟩

omit [StringTheory K] [LocalFld K] [IsUltrametricDist K] in
private lemma up {x : Irr K} {π : SmRep (MGL n K)} (s : x.Spherical)
    (e : x.Embeds π) : π.Spherical := by
  obtain ⟨rfl,f,h⟩ := e
  exact SmRep.Spherical.of_injective s f h

variable (K) in
private lemma nugget : ∃ (x : Irr K) (a : Letter K),
    x.Spherical ∧ ¬x.Generic ∧ a.Unramified ∧ x.support = {a,a.shift 1} := by
  let x := triv K 2
  have s : x.Spherical := (rep_triv 2).spherical_iff.mpr
    ((Submodule.ne_bot_iff _).mpr ⟨(1:ℂ),fun _ _ => rfl,show (1:ℂ) ≠ 0 from one_ne_zero⟩)
  have n : ¬x.Generic := by
    rintro ⟨ψ,p,g⟩
    obtain ⟨L,m,l⟩ := (Submodule.ne_bot_iff _).mp ((wh_ne_bot_iff_of_iso (rep_triv 2)).mp g)
    obtain ⟨v,n⟩ : ∃ v, L v ≠ 0 := by
      by_contra! z
      exact l (LinearMap.ext z)
    apply p
    ext t
    have e := (mem_wh _ _ _).mp m _ (root_mem_unip (show (0:Fin 2) < 1 by decide) t) v
    erw [simpleSum_root, ite_eq_left rfl] at e
    exact mul_right_cancel₀ n (e.symm.trans (one_mul _).symm)
  obtain ⟨y,z,h,p,q⟩ := exists_lies_pair (x := x) (fun e => n (generic_of_cuspidal e))
  have e : y.rank + z.rank = 2 := rank_cuts h.cut_pair
  obtain ⟨a,rfl⟩ := y.exists_letter p (cuspidal_of_le_one _ (by omega))
  obtain ⟨b,rfl⟩ := z.exists_letter q (cuspidal_of_le_one _ (by omega))
  have sp := (spherical_ind _).mp (up s h.embeds)
  have ua := unram (s := a) |>.mpr ⟨show a.toIrr.rank = 1 by omega,sp _ (by simp)⟩
  have ub := unram (s := b) |>.mpr ⟨show b.toIrr.rank = 1 by omega,sp _ (by simp)⟩
  have sup := (mem_letters_iff (l := [a,b])).mp h.mem
  by_cases ha : a.shift 1 = b
  · exact ⟨x,a,s,n,ua,by rw [ha]; exact sup⟩
  by_cases hb : b.shift 1 = a
  · exact ⟨x,b,s,n,ub,by rw [hb,Multiset.pair_comm]; exact sup⟩
  have g := PacketTheory.card_one [a.toIrr,b.toIrr]
    (by simp [generic_of_cuspidal a.cuspidal,generic_of_cuspidal b.cuspidal])
  exact (n (g.mp (by rw [packet_pair]; exact Letter.cross_card_one ha hb) x h.mem)).elim

private lemma pair {y : Letter K} (u : y.Unramified) :
    ∃ z : Irr K, z.Spherical ∧ ¬z.Generic ∧ z.support = {y,y.shift 1} := by
  obtain ⟨x,a,s,n,ua,h⟩ := nugget K
  let χ := y.toIrr.central / a.toIrr.central
  have t : a.twist χ = y := by
    apply Letter.toIrr_injective
    rw [Letter.toIrr_twist]
    refine ext_rank_one ua.1 u.1 ?_
    rw [central_twist,show a.toIrr.rank = 1 from ua.1,pow_one]
    rw [mul_comm]; exact div_mul_cancel _ _
  refine ⟨x.twist χ,(x.rep_twist χ).spherical_iff.mpr ?_,
    (generic_twist_iff _).not.mpr n,?_⟩
  · unfold SmRep.Spherical SmRep.detTwist
    rw [SmRep.fixed_twist_eq]
    · exact s
    · intro g m; exact u.2.div ua.2 (det g) (norm_det_of_mem_maxK m)
  · simp [support_twist,h,Letter.twist_shift,t]

private lemma exclude {x : Irr K} (s : x.Spherical) (g : x.Generic)
    (u : ∀ y ∈ x.support, y.Unramified)
    (a : Letter K) : ¬ ({a,a.shift 1} : Multiset _) ≤ x.support := by
  rintro l
  obtain ⟨⟨m⟩,h⟩ := exists_add_of_le l
  change x.support = {a,a.shift 1}+Multiset.ofList m at h
  rw [h] at u
  obtain ⟨z,k,n,v⟩ := pair (u a (by simp))
  obtain ⟨w,b,sp⟩ := sphere_exists (z :: m.map Letter.toIrr)
    (List.forall_mem_cons.mpr ⟨k,by
      intro _ c
      obtain ⟨y,ym,rfl⟩ := List.mem_map.mp c
      exact (unram.mp (u y (Multiset.mem_add.mpr (.inr ym)))).2⟩)
  have e : x.support = w.support := by
    obtain ⟨v',p,c⟩ := mem_packet_cons.mp b
    rw [support_cross c,mem_letters_iff.mp p,v,h]
  obtain rfl := sphere_unique s sp e (by rwa [h])
  rw [mem_packet, occurs_induce_iff_of_generic g] at b
  exact n (b.1 z List.mem_cons_self)

variable [Classification K]

private lemma height {x : Irr K} (u : ∀ a ∈ x.support, a.Unramified)
    (sph : x.Spherical) : ∀ s ∈ x.blocks, s.ht = 0 := by
  obtain ⟨l,e,k⟩ := Seg.exists_ascending x.blocks
  have b := (spherical_ind _).mp
    (up sph ((x.embeds_induce_st_iff k).mpr e.symm))
  intro s sm
  have sp : s.st.Spherical := b _ (List.mem_map.mpr ⟨_,Multiset.mem_coe.mp (e.symm ▸ sm),rfl⟩)
  rw [← expand_blocks] at u
  have no := exclude sp s.generic_st (by
    rw [s.support_st]
    exact fun a m => u a (mem_expand.mpr ⟨s,sm,m⟩)) (s.letter 1)
  by_contra n
  apply no
  rw [show (s.letter 1).shift 1 = s.letter 0 from Letter.ext rfl (by simp; ring),
    s.support_st]
  have ne := s.letter_injective.ne (show 1 ≠ 0 by decide)
  exact (Multiset.le_iff_subset (by simp [ne])).mpr (by simp [s.letter_mem,show 1 ≤ s.ht by omega])

omit [StringTheory K] [Classification K] [LocalFld K] [IsUltrametricDist K] in
private lemma zero_expand (m : Multiset (Seg K)) (h : ∀ s ∈ m, s.ht = 0) :
    (expand m).map Letter.toSeg = m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons s m ih =>
    rw [expand_cons,Multiset.map_add,ih (fun t k => h t (Multiset.mem_cons_of_mem k))]
    obtain ⟨a,n⟩ := s
    obtain rfl : n = 0 := h ⟨a,n⟩ (by simp)
    change (Multiset.map _ (Multiset.ofList a.toSeg.letters)) + m = a.toSeg ::ₘ m
    simp

private lemma of_height {x : Irr K} (u : ∀ a ∈ x.support, a.Unramified)
    (h : ∀ s ∈ x.blocks, s.ht = 0) : x.Spherical := by
  obtain ⟨l,e,_⟩ := x.hasSupport
  obtain ⟨z,p,g⟩ := sphere_exists (l.map Letter.toIrr) (by
    intro _ m
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp m
    exact (unram.mp (u a (by rwa [← e, Multiset.mem_coe]))).2)
  have eq := (mem_letters_iff.mp p).trans e
  have ze := zero_expand _ (height (by rwa [eq]) g)
  rw [expand_blocks,eq,← x.expand_blocks,zero_expand _ h] at ze
  exact (Irr.blocks_injective ze).symm ▸ g

private lemma assemble (K : Type) [NontriviallyNormedField K] [StringTheory K]
    [Classification K] : SphericalTheory K where
  unramified_iff _ := unram
  spherical_prodAt := spherical_prod
  spherical_induce := spherical_ind
  fixed_prodAt h π τ := by
    refine ⟨(fixedProd h π τ).symm, fun v => ?_⟩
    obtain ⟨v,rfl⟩ := (fixedProd h π τ).surjective v
    rw [LinearEquiv.symm_apply_apply]
    exact prodEval_fixedProd _ _ _ _ (maxK _ _).one_mem
  spherical_iff_height x hu := ⟨height hu, of_height hu⟩

public theorem sphericalTheory : AllSphericalTheory := by
  intro K _
  let := classification K
  let := stringTheory K
  exact assemble K

end OAI.NumberTheory.Langlands.BZ
