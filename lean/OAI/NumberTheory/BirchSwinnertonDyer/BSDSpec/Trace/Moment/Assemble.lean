module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Factors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Rosati
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Three
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Divisor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Counting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Tone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Simple

/-! # Proof of the moment law -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open BSD BSD.Common Abelian Filter
open scoped TensorProduct

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K

open Module

private lemma char_test {G : Type} [Group G] (V : Rho G)
    [Finite (G ⧸ V.ρ.ker)] (g : G) (h : V.char g = V.char 1) : V.ρ g = 1 := by
  have all (z : ℂ) (hz : z ∈ V.roots g) : z = 1 := by
    have le (x) (hx : x ∈ V.roots g) : x.re ≤ 1 :=
      (Complex.re_le_norm x).trans_eq (V.norm_root g hx)
    have re : z.re = 1 := by
      by_contra ne
      have lt := Multiset.sum_lt_sum (f := Complex.reCLM) (g := fun _ => 1) le
        ⟨z,hz,lt_of_le_of_ne (le z hz) ne⟩
      rw [← map_multiset_sum,V.sum_roots,h] at lt
      simp at lt
    rw [← sub_eq_zero,← Complex.normSq_eq_zero,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
      V.norm_root g hz]
    norm_num [re]
  let q : G ⧸ V.ρ.ker := g
  let H := Subgroup.zpowers q
  let W := Rho.of ((QuotientGroup.lift V.ρ.ker V.ρ le_rfl).comp H.subtype)
  let := Fintype.ofFinite H
  have t : W.ρ.invariants = ⊤ := by
    have he (x : H) : W.char x = W.dim := by
      obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp
        ((isOfFinOrder_of_finite q).mem_powers_iff_mem_zpowers.mpr x.2)
      have hm : W.ρ x = V.ρ (g^n) := by
        exact congrArg (QuotientGroup.lift V.ρ.ker V.ρ le_rfl)
          (hn.symm.trans ((QuotientGroup.mk' _).map_pow g n).symm)
      change LinearMap.trace ℂ _ (W.ρ x) = _
      rw [hm]
      change V.char _ = V.dim
      rw [← V.sum_roots_pow]
      rw [Multiset.map_congr rfl (g := fun _ => 1) (fun z hz => by simp [all z hz])]
      simp
    have e := W.expect_char
    simp only [he, Fintype.expect_const, Nat.cast_inj] at e
    exact Submodule.eq_top_of_finrank_eq e.symm
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ W.ρ.invariants := by rw [t]; trivial
  exact hx (⟨q,Subgroup.mem_zpowers _⟩ : H)

variable (A B : AV K)

lemma room_rank (L : Type) [Field L] [Algebra K L] :
    finrank ℂ (Room A.toGS B.toGS L ℂ) =
      (A.spec.over L).homDim (B.spec.over L) := by
  rw [show (A.spec.over L).homDim (B.spec.over L) = _
        from spec_homDim (A.bc (algebraMap K L)).toGS (B.bc (algebraMap K L)).toGS]
  exact finrank_baseChange

lemma gal_rel (g : Galois K) :
    A.spec.galC B.spec g =
      (overHome A.toGS B.toGS Ω).symm.conjRingEquiv (galRoom A.toGS B.toGS Ω ℂ g) := by
  refine LinearMap.ext fun x => (LinearEquiv.eq_symm_apply (overHome ..)).mpr
    (overHome_galC (A := A.toGS) (B := B.toGS) g x)

lemma gal_one :
    A.spec.galC B.spec 1 = 1 := by
  rw [gal_rel,map_one,map_one]

lemma gal_mul (g h : Galois K) :
    A.spec.galC B.spec (g*h) = A.spec.galC B.spec g * A.spec.galC B.spec h := by
  simp only [gal_rel,map_mul]

lemma gal_lc : IsLocallyConstant (A.spec.galC B.spec) := by
  rw [funext (gal_rel A B)]
  exact (lc_room A B).comp (overHome A.toGS B.toGS Ω).symm.conjRingEquiv

lemma ker_rel (g : Galois K) :
    A.spec.galC B.spec g = 1 ↔ onHom A.toGS B.toGS g = 1 := by
  rw [gal_rel,← galRoom_ker _ _ ℂ g,map_eq_one_iff _ (RingEquiv.injective _)]

lemma chi_rel (g : Galois K) :
    chi A.spec B.spec g = LinearMap.trace ℂ _ (galRoom A.toGS B.toGS Ω ℂ g) :=
  compare_trace (overHome ..) _ _ (overHome_galC g)

variable [NumberField K]

lemma ground :
    Fixed (galRoom A.toGS B.toGS Ω ℂ) (move (Algebra.ofId K Ω)) :=
  ⟨move_injective _, descent_ground_iff _ _⟩

omit [NumberField K] in
lemma chi_one :
    chi A.spec B.spec 1 = (A.spec.over Ω).homDim (B.spec.over Ω) := by
  rw [chi_rel,map_one,LinearMap.trace_one,room_rank]

lemma chi_mean : mean (chi A.spec B.spec) = A.spec.homDim B.spec := by
  rw [funext (chi_rel A B),(ground A B).rank (lc_room A B),room_rank]
  rfl

lemma chi_rank (L : IntermediateField K Ω) :
    letI := compactFix L
    mean (fun g : L.fixingSubgroup => chi A.spec B.spec g) =
      (A.spec.over L).homDim (B.spec.over L) := by
  let := compactFix L
  have h : Fixed ((galRoom A.toGS B.toGS Ω ℂ).comp L.fixingSubgroup.subtype)
      (move L.val) :=
    ⟨move_injective _, descent_val_iff _ _ _⟩
  rw [← room_rank]
  simp only [chi_rel]
  exact h.rank ((lc_room A B).comp_continuous continuous_subtype_val)

lemma chi_test (g : Galois K) :
    chi A.spec B.spec g = chi A.spec B.spec 1 ↔ A.spec.galC B.spec g = 1 := by
  constructor
  · intro h
    let j : Nat.Primes := ⟨2,Nat.prime_two⟩
    let := padicComplex j
    rw [← bulk_meter j,meter_twist] at h
    have := (silk_artin (net j A B)).finite_quotient
    have t := char_test (silk (net j A B)) g h
    obtain ⟨p⟩ := Polar.exists A
    refine LinearMap.ext fun x => (p.weave j B).injective ?_
    rw [p.weave_gal j,t]; rfl
  · intro h
    rw [chi,chi,h,gal_one]

lemma chi_field (F : IntermediateField K Ω) :
    Function.Surjective (fun f : A.spec.HomOver B.spec F => f.mapOver F.val) ↔
      ∀ g ∈ F.fixingSubgroup, chi A.spec B.spec g = chi A.spec B.spec 1 := by
  simp only [chi_test,ker_rel,←field_iff]
  have sur (L : Type) [Field L] [Algebra K L] :
      Function.Surjective (fun f : A.HomOver B.toGS L => f.specOver) :=
    GS.spec_surjective
  constructor
  · intro h f
    obtain ⟨y,e⟩ := h f.specOver
    obtain ⟨y,rfl⟩ := sur _ y
    exact ⟨y, GS.spec_injective ((GS.NatHom.spec_mapOver _ _).trans e)⟩
  · intro h f
    obtain ⟨f,rfl⟩ := sur _ f
    obtain ⟨y,rfl⟩ := h f
    exact ⟨_, (GS.NatHom.spec_mapOver _ _).symm⟩

variable {A}
namespace Polar

variable (p : Polar A)

omit [NumberField K] in
lemma action :
    let d := p.dagger Ω
    d^2 = 1 ∧ ∀ g, Commute d (A.spec.galC A.spec g) := by
  let e := (overHome A.toGS A.toGS Ω).symm.conjRingEquiv
  constructor
  · change (e (p.rose _ _))^2 = 1
    have h : p.rose Ω ℂ * p.rose Ω ℂ = 1 := LinearMap.ext p.involutive
    rw [sq,← map_mul,h,map_one]
  · intro g
    rw [gal_rel]
    exact (p.rose_gal g).map e

lemma mean_dagger :
    mean (schar A.spec (p.dagger Ω)) = LinearMap.trace ℂ _ (p.dagger K) := by
  have h : schar A.spec (p.dagger Ω) =
      (fun g => LinearMap.trace ℂ _
        (p.rose Ω ℂ * galRoom A.toGS A.toGS Ω ℂ g)) := by
    funext g
    exact compare_trace (overHome ..) _ _ fun x => by
      rw [End.mul_apply,p.overHome_dagger,overHome_galC,End.mul_apply]
  rw [h,(ground A A).trace (lc_room A A) _ _ (p.rose_move _)]
  exact (LinearMap.trace_conj' _ _).symm

lemma picard_two :
    LinearMap.trace ℂ _ (p.dagger K) = 2 * picard A - A.spec.homDim A.spec := by
  rw [dagger,LinearMap.trace_conj',picard_eq A ℂ p,room_rank]
  change _ = _ - ((A.spec.over K).homDim (A.spec.over K) : ℂ)
  ring

lemma trace_eq_tau :
    LinearMap.trace ℂ _ (p.dagger K) = (A.spec.tau : ℂ) := by
  have : ∃ δ d, A.spec.IsDagger δ ∧ A.spec.Descends δ d ∧
      LinearMap.trace ℂ _ d = (A.spec.tau : ℂ) := by
    apply @Classical.epsilon_spec ℤ
      (fun n => ∃ δ d, A.spec.IsDagger δ ∧ A.spec.Descends δ d ∧
        LinearMap.trace ℂ _ d = (n : ℂ))
    refine ⟨2*(picard A : ℤ)-A.spec.homDim A.spec,_,_,p.isDagger,p.descends,?_⟩
    push_cast
    exact p.picard_two
  obtain ⟨δ,d,h,k,u⟩ := this
  obtain ⟨p',rfl⟩ := isDagger_iff.mp h
  rw [← u,p'.descends_iff.mp k,p.picard_two]
  exact p'.picard_two.symm

lemma piece_mean (s : Mode) :
    mean (pieceChar A s p) = split s (A.spec.homDim A.spec) (-(A.spec.tau : ℂ)) := by
  have cc : Continuous (chi A.spec A.spec) :=
    ((gal_lc A A).comp (LinearMap.trace ℂ _)).continuous
  have cs : Continuous (schar A.spec (p.dagger Ω)) :=
    ((gal_lc A A).comp (fun x => LinearMap.trace ℂ _ (p.dagger Ω * x))).continuous
  unfold pieceChar split
  simp only [mul_neg,← sub_eq_add_neg]
  rw [mean_div,mean_sub cc (cs.const_mul _),mean_mul,p.mean_dagger,p.trace_eq_tau,
    chi_mean]

lemma alt_mean : mean (pieceChar A .alt p) = picard A := by
  rw [p.piece_mean,← p.trace_eq_tau,p.picard_two]
  simp [split,sign]

end Polar

variable (A) [Places K]

theorem picard_pole :
    ∃ Z, Pole.Detail FPlace.q (sqFactors A .alt) 1 (picard A) Z := by
  obtain ⟨p⟩ := Polar.exists A
  obtain ⟨n,Z,e,h⟩ := (piece_read A .alt p).1.triv
  rw [p.alt_mean] at e
  rw [Nat.cast_inj.mp e]
  exact ⟨Z,h⟩

theorem sq_poles :
    ∃ n n' Z Z',
      Pole.Detail FPlace.q (sqFactors A .sym) 1 n Z ∧
      Pole.Detail FPlace.q (sqFactors A .alt) 1 n' Z' ∧
      A.spec.tau = (n' : ℤ) - n := by
  obtain ⟨p⟩ := Polar.exists A
  obtain ⟨n,Z,e,h⟩ := (piece_read A .sym p).1.triv
  obtain ⟨n',Z',e',h'⟩ := (piece_read A .alt p).1.triv
  refine ⟨_,_,_,_,h,h',Int.cast_injective (α := ℂ) ?_⟩
  push_cast
  rw [← e',← e,p.piece_mean,p.piece_mean,← neg_sub, split_sub,neg_neg]

lemma all_rows {δ} (hδ : A.spec.IsDagger δ) (d : ℕ)
    (ha : A.spec.dim ≤ d) (hb : B.spec.dim ≤ d) (r : Row) :
    let χ := character r A.spec B.spec δ
    Tells d (fun v => term r A.spec B.spec v.toPrime) χ ∧
      mean χ = target r A.spec B.spec := by
  obtain ⟨p,rfl⟩ := isDagger_iff.mp hδ
  have h s := (piece_read A s p).2 d ha
  dsimp only
  cases r with
  | tensor => exact ⟨(bulk_read A B).2 d ha hb,chi_mean A B⟩
  | sym =>
    have e := And.intro (h .sym) (p.piece_mean .sym)
    unfold pieceT pieceChar at e
    simp [split,sign] at e
    exact e
  | alt =>
    have e := And.intro (h .alt) (p.piece_mean .alt)
    unfold pieceT pieceChar at e
    unfold character term target
    simpa [split,sign,combine,sub_eq_add_neg] using e
  | diff =>
    have he := (h .sym).sub (h .alt)
    have m := mean_sub (h .sym).cont (h .alt).cont
    rw [p.piece_mean,p.piece_mean,split_sub] at m
    simp only [pieceT,split_sub,pieceChar_diff] at he m
    exact ⟨he,m⟩

omit [NumberField K] [Places K] in
lemma hom_dist :
    A.spec.homDim B.spec = B.spec.homDim A.spec ∧
    0 ≤ distSq A.spec B.spec ∧
    (distSq A.spec B.spec = 0 ↔ A.spec.Isogenous B.spec) := by
  simp only [distSq,spec_homDim,Points.spec_isogenous_iff]
  rw [A.isogenous_iff_finrank_hom B]
  have h := A.finrank_hom_le B
  refine ⟨A.finrank_hom_comm _,?_⟩
  exact (show ∀ a b c : ℕ, 2*c ≤ a+b →
      0 ≤ (a : ℤ)+b-2*c ∧ ((a : ℤ)+b-2*c=0 ↔ 2*c=a+b) from by omega) _ _ _ h

theorem avLaw : Law (standard K) A.spec B.spec where
  counted := A.spec_isAV.counted
  inertia _ := FPlace.eventually_inertia_le
  proj_one := A.spec_isAV.proj_one
  free := home_free _ _
  free_geom := home_free (A.bc (algebraMap K Ω)).toGS (B.bc (algebraMap K Ω)).toGS
  action := ⟨gal_one A B, gal_mul A B⟩
  lc := gal_lc A B
  chi_one := chi_one A B
  chi_mean := chi_mean A B
  rank := chi_rank A B
  symmetric := (hom_dist A B).1
  nonneg := (hom_dist A B).2.1
  isogeny := (hom_dist A B).2.2
  trivial := chi_test A B
  field := chi_field A B
  quotient3 := quotient_three _ _
  three g ha hb := (ker_rel A B g).mpr (fixes_three _ _ _ ha hb)
  rosati := rosati
  dagger := dagger_exists A
  dagger_action δ h := by
    obtain ⟨p,rfl⟩ := isDagger_iff.mp h
    exact p.action
  descends _ := descends_unique
  trace δ d h k := by
    obtain ⟨p,rfl⟩ := isDagger_iff.mp h
    rw [p.descends_iff.mp k]
    exact p.trace_eq_tau
  schar_mean δ h := by
    obtain ⟨p,rfl⟩ := isDagger_iff.mp h
    exact p.mean_dagger.trans p.trace_eq_tau
  schar_eq δ δ' h h' := by
    obtain ⟨p,rfl⟩ := isDagger_iff.mp h
    obtain ⟨p',rfl⟩ := isDagger_iff.mp h'
    exact schar_indep p p'
  target_int r := by
    obtain ⟨δ,h⟩ := dagger_exists A
    have a := all_rows A B h _ (le_max_left ..) (le_max_right ..) r
    rw [← a.2]
    exact a.1.mean_int
  character_mean _ h r := (all_rows A B h _ (le_max_left ..) (le_max_right ..) r).2
  character_central _ h r := (all_rows A B h _ (le_max_left ..) (le_max_right ..) r).1.central
  character_int _ h r := (all_rows A B h _ (le_max_left ..) (le_max_right ..) r).1.int
  rate _ h r d _ ha hb := (all_rows A B h d ha hb r).1.rate

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
