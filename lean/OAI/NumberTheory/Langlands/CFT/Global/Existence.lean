module

public import OAI.NumberTheory.Langlands.CFT.ExistenceAPI
public import OAI.NumberTheory.Langlands.CFT.World
public import OAI.NumberTheory.Langlands.CFT.LocalAPI
import OAI.NumberTheory.Langlands.CFT.Global.Primary
import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness
import OAI.NumberTheory.Langlands.TraceNormProperties

/-! Open subgroups contain norm groups. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open _root_.Filter Function Topology

variable {K : Type} [Field K] [NumberField K]

open IdeleClass in
private theorem finite_quotient (U : Subgroup (IdeleClass K)) (ho : IsOpen (U : Set (IdeleClass K))) :
    Finite (IdeleClass K ⧸ U) := by
  have := QuotientGroup.discreteTopology ho
  let q := QuotientGroup.mk' U
  have cq : Continuous q := QuotientGroup.continuous_mk
  have c : Continuous (fun t => q (sectionTime K t)) := cq.comp (sectionTime K).continuous
  have : PreconnectedSpace (Multiplicative ℝ) := inferInstanceAs (PreconnectedSpace ℝ)
  have he t : q (sectionTime K t) = 1 := (TotallyDisconnectedSpace.eq_of_continuous _ c t 1).trans
    (by simp)
  have hs : Surjective (fun x : modOne K => q x) := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective U z
    refine ⟨⟨x / sectionTime K (time K x),?_⟩,?_⟩
    · rw [mem_modOne_iff_time, map_div, time_sectionTime, div_eq_one]
    · change q (_ / _) = q x
      rw [map_div, he, div_one]
  have := hs.compactSpace (cq.comp continuous_subtype_val)
  exact finite_of_compact_of_discrete

private theorem tail_le (U : Subgroup (IdeleClass K)) (ho : IsOpen (U : Set (IdeleClass K))) :
    ∀ᶠ s in atTop, Tail s ≤ U := by
  classical
  have key s : ∃ x ∈ tail s, IdeleClass.mk K x ∈ U → Tail s ≤ U := by
    by_cases h : Tail s ≤ U
    · exact ⟨1, one_mem _, fun _ => h⟩
    · obtain ⟨_,⟨x,hx,rfl⟩,hx'⟩ := SetLike.not_le_iff_exists.mp h
      exact ⟨x,hx,fun e => (hx' e).elim⟩
  choose x hx he using key
  have ht : Tendsto (fun s => Idele.equiv K (x s)) atTop (𝓝 (Idele.equiv K 1)) := by
    apply RestrictedProduct.tendsto
    · intro v
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_finset_mem_atTop v] with s hs
      exact ((hx s).2 _ hs).symm
    · exact Eventually.of_forall fun p => ((mem_tail'.mp (hx p.1)) p.2).1
  have ht' : Tendsto x atTop (𝓝 1) := (Idele.equiv K).toHomeomorph.isEmbedding.tendsto_nhds_iff.mpr ht
  have : ∀ᶠ s in atTop, IdeleClass.mk K (x s) ∈ U := ht'
    ((ho.preimage (show Continuous (IdeleClass.mk K) from
      (IdeleClass.mk K).continuous)).mem_nhds (by simp))
  exact this.mono he

variable [LocalFormation] (hpw : Local.PowerLaw) (recip : NormRec)

private def HasNorm (U : Subgroup (IdeleClass K)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : K →+* L), normGroup f ≤ U

omit [LocalFormation] in
private theorem has_comp {L : Type} [Field L] [NumberField L] (f : K →+* L)
    {U : Subgroup (IdeleClass K)}
    (h : HasNorm (U.comap (IdeleClass.norm f).toMonoidHom)) : HasNorm U := by
  obtain ⟨M,_,_,j,hj⟩ := h
  refine ⟨M,_,inferInstance,j.comp f,?_⟩
  rintro _ ⟨x,rfl⟩
  change IdeleClass.norm (j.comp f) x ∈ U
  rw [IdeleClass.norm_comp]
  exact hj ⟨x,rfl⟩

include hpw recip

private theorem primary (ℓ : Nat.Primes) (hr : Roots K ℓ) (U : Subgroup (IdeleClass K))
    (ho : IsOpen (U : Set (IdeleClass K))) (hp : ∀ x, x ^ ℓ.val ∈ U) : HasNorm U := by
  classical
  obtain ⟨s,hs,ht⟩ := ((eventually_ready ℓ).and (tail_le U ho)).exists
  obtain ⟨L,_,_,f,h⟩ := exact_stage recip hpw hr hs
  refine ⟨L,_,inferInstance,f,h.trans ?_⟩
  rintro x ⟨y,hy⟩
  obtain ⟨y,rfl⟩ := proj_surjective _ y
  have he : x / y ^ ℓ.val ∈ Tail s := by
    rw [← proj_one, map_div, map_pow, div_eq_one]; exact hy.symm
  simpa using mul_mem (ht he) (hp y)

private theorem primary_all (ℓ : Nat.Primes) (U : Subgroup (IdeleClass K))
    (ho : IsOpen (U : Set (IdeleClass K))) (hp : ∀ x, x ^ ℓ.val ∈ U) : HasNorm U := by
  obtain ⟨L,_,_,f,hr,_⟩ := cyclo K ℓ
  refine has_comp f (primary hpw recip ℓ hr _ (ho.preimage (IdeleClass.norm f).continuous) ?_)
  intro x
  change IdeleClass.norm f _ ∈ U
  rw [map_pow]; exact hp _

private theorem main (n : ℕ) (hn : 0 < n) (U : Subgroup (IdeleClass K))
    (ho : IsOpen (U : Set (IdeleClass K))) (hp : ∀ x, x ^ n ∈ U) : HasNorm U := by
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases h : n = 1
    · subst n
      exact ⟨K,_,inferInstance,.id _,fun x _ => by simpa using hp x⟩
    obtain ⟨p,hpr,m,rfl⟩ := Nat.exists_prime_and_dvd h
    have hm := Nat.pos_of_mul_pos_left hn
    obtain ⟨L,_,_,f,hf⟩ := ih m (by simpa using (Nat.mul_lt_mul_right hm).mpr hpr.one_lt)
      hm (U.comap (powMonoidHom p)) (ho.preimage (continuous_pow p)) (fun x => by
        change (x^m)^p ∈ U
        rw [← pow_mul, mul_comm]; exact hp x)
    refine has_comp f (primary_all hpw recip ⟨p,hpr⟩ _
      (ho.preimage (IdeleClass.norm f).continuous) ?_)
    intro x
    change IdeleClass.norm f _ ∈ U
    rw [map_pow]
    exact hf ⟨x,rfl⟩

public theorem existence : GlobalExistence where
  cofinal U ho := by
    have := finite_quotient U ho
    obtain ⟨_,_,_,f,hf⟩ := main hpw recip _ Nat.card_pos U ho (fun x =>
      (QuotientGroup.eq_one_iff _).mp (by rw [QuotientGroup.mk_pow, pow_card_eq_one']))
    obtain ⟨M,_,_,j,h⟩ := overextension f
    exact ⟨M,_,inferInstance,j.comp f,h,(normGroup_comp f j).trans hf⟩

end OAI.NumberTheory.Langlands.CFT.Global
