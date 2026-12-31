module
import OAI.NumberTheory.Langlands.BZ.LetterBasic
import OAI.NumberTheory.Langlands.BZ.Fusion
import OAI.NumberTheory.Langlands.BZ.Cuts

public import OAI.NumberTheory.Langlands.BZ.GenericTheory
public import OAI.NumberTheory.Langlands.BZ.Shift
public import OAI.RepresentationTheory.Langlands.GK.API
import OAI.NumberTheory.Langlands.BZ.WhScale
import OAI.NumberTheory.Langlands.BZ.OccursBasic
import OAI.NumberTheory.Langlands.BZ.SegmentBasic
import OAI.NumberTheory.Langlands.SmRep.Length
import OAI.NumberTheory.Langlands.StdCharacterLocal

/-!
# Generic uniqueness on each cuspidal support
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open RepresentationTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n a b : ℕ} {ψ : AddCharacter K}
variable {π σ τ : SmRep (MGL n K)}

open scoped Classical

section

variable [WhTheory K]

lemma rank_wh_ses {i : π.Hom σ} {p : σ.Hom τ} (h : SmRep.SES i p) :
    Module.rank ℂ (wh ψ σ) = Module.rank ℂ (wh ψ π) + Module.rank ℂ (wh ψ τ) := by
  have ker : (whPull ψ i).ker = (whPull ψ p).range := by
    ext L
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hz
      obtain ⟨s,hs⟩ := p.toLinearMap.exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.mpr h.surjective)
      let M := L.val.comp s
      have he (v) : M (p v) = L.val v := by
        have hp : p (s (p v) - v) = 0 := by
          rw [map_sub]
          exact sub_eq_zero.mpr (DFunLike.congr_fun hs (p v))
        obtain ⟨x,hx⟩ := (h.exact _).mp hp
        change L.val (s _) = _
        rw [← sub_eq_zero, ← map_sub, ← hx, ← whPull_apply, hz]
        rfl
      refine ⟨⟨M,(mem_wh' M).mpr (fun u v => ?_)⟩, Subtype.ext (LinearMap.ext he)⟩
      obtain ⟨v,rfl⟩ := h.surjective v
      rw [← p.comm,he,he]
      exact (mem_wh' _).mp L.property ..
    · rintro ⟨M,rfl⟩
      ext v
      rw [whPull_apply, whPull_apply, (h.exact _).mpr ⟨v,rfl⟩, map_zero]
      rfl
  rw [← (whPull ψ i).rank_range_add_rank_ker, ker,
    LinearMap.range_eq_top.mpr (whPull_surjective ψ i h.injective), rank_top,
    ← (LinearEquiv.ofInjective _ (whPull_injective p h.surjective)).rank_eq]

variable [GK.Theory] [BasicTheory K]

lemma rank_wh (hne : ψ ≠ 1) (l : π.FiniteLength) :
    Module.rank ℂ (wh ψ π) = ((constituents π).filter Irr.Generic).card := by
  refine l.induction (P := fun π =>
    Module.rank ℂ (wh ψ π) = ((constituents π).filter Irr.Generic).card) ?_ ?_ ?_
  · intro π h
    simp [constituents, SmRep.factors_of_subsingleton h]
  · intro π h
    rw [constituents_irred h]
    rcases eq_or_ne (wh ψ π) ⊥ with hz | hz
    · rw [Submodule.rank_eq_zero.mpr hz, Multiset.filter_singleton]
      simp [Irr.generic_ofRep_iff h hne,hz]
    · obtain ⟨L,hL⟩ := wh_ne_bot_iff_exists.mp hz
      have g := (Irr.generic_ofRep_iff h hne).mpr hz
      simp only [Multiset.filter_singleton, ite_eq_left g, Multiset.card_singleton, Nat.cast_one]
      refine rank_eq_one_iff.mpr ⟨L,hL,fun M => ?_⟩
      obtain ⟨c,hc⟩ := GK.Theory.wh_unique h (BasicTheory.admissible h) hne
        L.property (fun e => hL (Subtype.ext e)) M.property
      exact ⟨c,Subtype.ext hc.symm⟩
  · intro π σ τ i p h l ih ih'
    rw [rank_wh_ses h, constituents_ses h l, Multiset.filter_add, Multiset.card_add,
      ih, ih', Nat.cast_add]

end

omit [IsUltrametricDist K] in
lemma Irr.generic_zero {x : Irr K} (h : x.rank = 0) : x.Generic := by
  have : Subsingleton (MGL x.rank K) := by
    rw [h]
    exact ⟨fun _ _ => Units.ext (Matrix.ext (fun i => Fin.elim0 i))⟩
  have := x.irred.nontrivial
  obtain ⟨L,hL⟩ := exists_ne (0 : Module.Dual ℂ x.rep)
  refine ⟨_,stdCharacter_ne_one K,(Submodule.ne_bot_iff _).mpr ⟨L,(mem_wh' _).mpr ?_, hL⟩⟩
  intro u v
  rw [Subsingleton.elim u 1, map_one, one_mul]
  exact congrArg L (x.rep.ρ_one v)

section

variable [LengthTheory K] [WhTheory K] [GK.Theory]

private lemma count_prod {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
    (h : π.FiniteLength) (k : τ.FiniteLength) :
    ((constituents (prod π τ)).filter Irr.Generic).card =
      ((constituents π).filter Irr.Generic).card * ((constituents τ).filter Irr.Generic).card := by
  have ne := stdCharacter_ne_one K
  have := Module.finite_of_rank_eq_nat (rank_wh ne h)
  have := Module.finite_of_rank_eq_nat (rank_wh ne k)
  obtain ⟨e⟩ := wh_prodAt rfl ne π τ
  have q := e.rank_eq
  rw [rank_tensorProduct', rank_wh ne (finiteLength_prod h k), rank_wh ne h, rank_wh ne k,
    ← Nat.cast_mul, Nat.cast_inj] at q
  exact q

lemma card_packet_generic (l : List (Irr K)) :
    ((packet l).filter Irr.Generic).card = if ∀ x ∈ l, x.Generic then 1 else 0 := by
  induction l with
  | nil => simp [packet_nil, Multiset.filter_singleton, Irr.generic_zero Irr.rank_one]
  | cons x l ih =>
    change ((constituents (prod x.rep (induce l))).filter _).card = _
    rw [count_prod x.irred.finiteLength (finiteLength_induce l), Irr.constituents_rep,
      show constituents (induce l) = packet l from rfl, ih, Multiset.filter_singleton]
    by_cases g : x.Generic <;> simp [g]

end

lemma Irr.cusp_generic [HopfTheory K] [Mirabolic.Theory] {x : Irr K}
    (h : Cuspidal x.rep) : x.Generic := by
  rcases x.rank.eq_zero_or_pos with hz | hp
  · exact generic_zero hz
  by_contra ng
  obtain ⟨_,_,_,p,q,_,c,_⟩ := x.shift_pair hp ng
  exact (not_cuspidal_iff.mpr ⟨_,_,c,p,q⟩) h

namespace GenericProof

variable [SupportTheory K] [WhTheory K] [HopfTheory K] [GK.Theory] [Mirabolic.Theory]

private lemma uniq (m : Multiset (Letter K)) : ∃! x : Irr K, x.Generic ∧ x.support = m := by
  obtain ⟨l⟩ := m
  have h := card_packet_generic (l.map Letter.toIrr)
  rw [ite_eq_left] at h
  · obtain ⟨x,e⟩ := Multiset.card_eq_one.mp h
    have iff (y : Irr K) : y = x ↔ y.Generic ∧ y.support = ↑l := by
      rw [← Multiset.mem_singleton, ← e, Multiset.mem_filter, mem_packet,
        Irr.occurs_induce_letters_iff, and_comm]
    exact ⟨x,(iff x).mp rfl, fun y => (iff y).mpr⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact Irr.cusp_generic y.cuspidal


private lemma ext {x y : Irr K} (hx : x.Generic) (hy : y.Generic)
    (e : x.support = y.support) : x = y :=
  (uniq y.support).unique ⟨hx,e⟩ ⟨hy,rfl⟩

private lemma spec (m : Multiset (Letter K)) :
    (Irr.ofSupport m).Generic ∧ (Irr.ofSupport m).support = m := by
  obtain ⟨x,g,e⟩ := (uniq m).exists
  subst m
  exact Irr.pick_spec _ (fun y => y.Generic ∧ y.support = x.support)
    ⟨x,x.sum_support_rank.symm,g,rfl⟩

private lemma st (s : Seg K) :
    s.st.Generic ∧ s.st.support = ↑s.letters := by
  refine Irr.pick_spec s.rank (fun y : Irr K => y.Generic ∧ y.support = ↑s.letters)
    ⟨Irr.ofSupport ↑s.letters, ?_, spec _⟩
  simp [s.sum_letters_rank]

private lemma occurs {x : Irr K} (hx : x.Generic) (l : List (Irr K)) :
    x.Occurs (induce l) ↔ (∀ y ∈ l, y.Generic) ∧ x.support = (l.map Irr.support).sum := by
  have h := card_packet_generic l
  constructor
  · intro o
    refine ⟨?_,o.support_induce⟩
    by_contra ng
    rw [ite_eq_right ng, Multiset.card_eq_zero] at h
    exact Multiset.notMem_zero _ (h ▸ Multiset.mem_filter.mpr ⟨mem_packet.mpr o,hx⟩)
  rintro ⟨g,e⟩
  rw [ite_eq_left g] at h
  obtain ⟨y,hy⟩ := Multiset.card_pos_iff_exists_mem.mp (h.symm ▸ Nat.zero_lt_one)
  obtain ⟨p,g⟩ := Multiset.mem_filter.mp hy
  have o := mem_packet.mp p
  rwa [ext hx g (e.trans o.support_induce.symm)]

end GenericProof

theorem genericTheory_of (K : Type) [NontriviallyNormedField K] [SupportTheory K] [WhTheory K]
    [HopfTheory K] [GK.Theory] [Mirabolic.Theory] : GenericTheory K where
  generic_ext := GenericProof.ext
  generic_of_cuspidal := Irr.cusp_generic
  generic_ofSupport m := (GenericProof.spec m).1
  support_ofSupport m := (GenericProof.spec m).2
  generic_st s := (GenericProof.st s).1
  support_st s := (GenericProof.st s).2
  occurs_induce_iff_of_generic := GenericProof.occurs
  occurs_prodAt_iff_of_generic := by
    intro _ _ _ _ _ h π τ i j x g
    rw [← mem_constituents (finiteLength_prodAt h i.finiteLength j.finiteLength),
      constituents_prodAt h i.finiteLength j.finiteLength, constituents_irred i,
      constituents_irred j, fusion_singleton, ← packet_pair, mem_packet, GenericProof.occurs g]
    simp [and_assoc]

end OAI.NumberTheory.Langlands.BZ
