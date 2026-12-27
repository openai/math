module
public import OAI.NumberTheory.BirchSwinnertonDyer.Stripe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.WeightExact

/-!
# The integral strict exact sequence, in the comparison to the unconditioned complex

In Selmer complex notation

```
0 → K¹ → D¹ → Q → K² → D² → P² → C³ ≃ K³ → ⋯
```

where Q = P¹/F, and we will have D³=0.
And on finite aggregates we calculate the weight of a basis
via projection to a distinguished component.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Strict
open Common ZWeight _root_.CategoryTheory CategoryTheory Function

variable {p : Nat.Primes} {ι : Type}
local notation "R" => ℤ_[p]
open _root_.HomologicalComplex HomologicalComplex

section Gate
variable [Finite ι]

namespace Foredeck
variable (s : Foredeck p ι)

abbrev Q := s.X.Ph 1 ⧸ s.F

def gate : s.X.Dh 1 →ₗ[R] s.Q := s.F.mkQ.comp (s.X.dp 1)

lemma exact_gate : Exact (s.kd 1) s.gate := fun _ =>
  (Submodule.Quotient.mk_eq_zero ..).trans (s.kd_image _).symm

abbrev ck : s.X.Ch 2 →ₗ[R] s.Kh 2 := (homologyMap s.strict.ck 2).hom

abbrev pc : s.X.Ph 1 →ₗ[R] s.X.Ch 2 := s.X.pc 1

abbrev pk : s.X.Ph 1 →ₗ[R] s.Kh 2 := s.ck.comp s.pc

lemma onto_ck : Surjective s.ck :=
  surj_of_exact (s.strict.ses.exact₂ 2).exₗ (Clip.above_one s.F 2 (by decide))

lemma exact_pc : Exact (s.X.dp 1) s.pc := s.X.exact_dp_pc 1

lemma kd_ck (x) : s.kd 2 (s.ck x) = s.X.cd 2 x := by
  have h := homologyMap_comp s.strict.ck s.strict.kd 2
  rw [Socket.ck_kd] at h
  exact ConcreteCategory.congr_hom h.symm x

lemma ck_zero (x) : s.ck x = 0 ↔ ∃ a : s.F, s.pc a.val = x := by
  have eq (y) : (s.strict.ses.δ' 1 2 rfl).hom y = -s.pc (Clip.isoOne s.F y).val := by
    rw [Socket.ses_δ', ← Clip.leg_apply]
    rfl
  refine ((s.strict.ses.exact₁' 1 2 rfl).exₗ x).trans ?_
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨-Clip.isoOne s.F y, by rw [eq, NegMemClass.coe_neg, map_neg]⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨y, e⟩ := (Clip.isoOne s.F).surjective (-a)
    exact ⟨y, by simp [eq, e]⟩

def qk : s.Q →ₗ[R] s.Kh 2 := s.F.liftQ s.pk fun x hx =>
  (s.ck_zero _).mpr ⟨⟨x, hx⟩, rfl⟩

lemma exact_qk : Exact s.gate s.qk := by
  intro q
  constructor
  · obtain ⟨x, rfl⟩ := s.F.mkQ_surjective q
    change s.ck (s.pc x) = 0 → _
    rw [ck_zero]
    rintro ⟨a, ha⟩
    obtain ⟨d, hd⟩ := (s.exact_pc (x - a.val)).mp (by rw [map_sub, ha, sub_self])
    refine ⟨d, ?_⟩
    change s.F.mkQ (s.X.dp 1 _) = _
    simp [hd]
  · rintro ⟨d, rfl⟩
    change s.ck (s.pc _) = 0
    rw [s.exact_pc.apply_apply_eq_zero, map_zero]

lemma exact_pk : Exact s.qk (s.kd 2) := by
  have h : Exact s.pc (s.X.cd 2) := s.X.exact_pc_cd 1
  intro k
  constructor
  · obtain ⟨c, rfl⟩ := s.onto_ck k
    rw [kd_ck, h c]
    rintro ⟨x, rfl⟩; exact ⟨s.F.mkQ x, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := s.F.mkQ_surjective q
    exact (s.kd_ck _).trans (h.apply_apply_eq_zero x)

lemma exact_kd : Exact (s.kd 2) (s.X.dp 2) := by
  intro d
  rw [s.X.exact_cd_dp 2 d]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, s.kd_ck c⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨c, rfl⟩ := s.onto_ck k
    exact ⟨_, (s.kd_ck c).symm⟩

lemma thin_strict [Finite (s.X.Ph 2)] [Finite (s.Kh 2)] : Finite (s.X.Dh 2) :=
  finite_middle s.exact_kd

variable [Finite ((s.X).Ph 2)] [Finite (s.Kh 2)]


abbrev Cok := s.Q ⧸ s.gate.range

lemma cok (h : Subsingleton (s.X.Dh 3)) :
    Finite s.Cok ∧
    (alog p (s.Kh 2) : ℤ) - alog p (s.X.Ch 3) =
      alog p s.Cok + (alog p (s.X.Dh 2) : ℤ) - alog p (s.X.Ph 2) := by
  have he : Exact s.gate s.qk.rangeRestrict := fun x => by
    rw [Subtype.ext_iff]
    exact s.exact_qk x
  let e : s.Cok ≃ s.qk.range :=
    (he.linearEquivOfSurjective s.qk.surjective_rangeRestrict).toEquiv
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  have := s.thin_strict
  rw [alog_congr p e, alog_middle s.exact_pk, alog_middle s.exact_kd,
    alog_middle (s.X.exact_dp_pc 2),
    alog_range_surj (surj_of_exact (s.X.exact_pc_cd 2) h),
    show (2 : ℤ)+1 = 3 from rfl]
  omega

end Foredeck
end Gate

/-! ### Weights on aggregates: rational contribution through one place -/

variable
  {M N : Type} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup N] [Module ℤ_[p] N]
  {E : Type} [AddCommGroup E] [Module ℚ_[p] E]

local notation "K" => ℚ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]

variable [Fintype ι] {Y : ι → Type}
  [∀ i, AddCommGroup (Y i)] [∀ i, Module ℤ_[p] (Y i)]
  {c : ι}

/-- A focus on one component. -/
abbrev focus (e : M ≃ₗ[R] ∀ i, Y i) (t : Y c ≃ₗ[R] N) (f : N →ₛₗ[toK] E) :
    M →ₛₗ[toK] E :=
  f.comp (t.toLinearMap.comp ((LinearMap.proj c).comp e.toLinearMap))

structure Around (p : Nat.Primes) (Y : ι → Type) (c : ι) (d : ι → ℤ) : Prop where
  away : ∀ i, i ≠ c → Finite (Y i) ∧ (alog p (Y i):ℤ) = d i

variable {d : ι → ℤ}

lemma Keel.inverts {f : M →ₗ[R] N} {g : N →ₛₗ[toK] E} {i}
    (h : Keel f i) (hg : InvertsP g) : InvertsP (g.comp f) where
  surj y := by
    obtain ⟨n, x, hx⟩ := hg.surj y
    obtain ⟨x, rfl⟩ := h.surj x
    exact ⟨n, x, hx⟩
  ker {x} hx := by
    obtain ⟨n, hn⟩ := hg.ker (x := f x) hx
    let y : f.ker := ⟨p.val^n • x, by rw [LinearMap.mem_ker, map_nsmul, hn]⟩
    have := h.fin
    refine ⟨alog p f.ker + n, ?_⟩
    rw [pow_add, mul_smul, ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]
    exact congrArg Subtype.val (FGP.pow_alog_smul p y)

lemma Around.keel (h : Around p Y c d) (e : M ≃ₗ[R] ∀ i, Y i)
    (t : Y c ≃ₗ[R] N) :
    Keel (t.toLinearMap.comp ((LinearMap.proj c).comp e.toLinearMap)) (-d c + ∑ i, d i) := by
  classical
  let f : (∀ i, Y i) →ₗ[R] Y c := LinearMap.proj c
  suffices hf : Keel f (-d c + ∑ i, d i) from
    add_zero (-d c + ∑ i, d i) ▸ (hf.pull (e := e.toLinearMap) e.bijective).thenMap
      (Keel.bij (f := t.toLinearMap) t.bijective)
  let g : f.ker ≃ (∀ i : {i // i ≠ c}, Y i) :=
    { toFun := fun x i => x.val i
      invFun := fun y => ⟨(fun i => if h : i ≠ c then y ⟨i, h⟩ else 0), _root_.dite_eq_right (not_not.mpr rfl)⟩
      right_inv := fun y => funext fun i => _root_.dite_eq_left i.prop
      left_inv := fun x => Subtype.ext (funext fun i => by
        by_cases h : i = c
        · subst i; exact (_root_.dite_eq_right (not_not.mpr rfl)).trans x.prop.symm
        · exact _root_.dite_eq_left h) }
  have (i : {i // i ≠ c}) := (h.away i i.prop).1
  refine ⟨(fun x => ⟨Pi.single c x, Pi.single_eq_same (M := Y) c x⟩), Finite.of_equiv _ g.symm, ?_⟩
  rw [alog_congr p g, alog_pi, Nat.cast_sum, Fintype.sum_eq_add_sum_subtype_ne d c,
    neg_add_cancel_left]
  exact Finset.sum_congr rfl (fun i _ => (h.away i i.prop).2)

lemma Around.inverts (h : Around p Y c d) (e : M ≃ₗ[R] ∀ i, Y i)
    (t : Y c ≃ₗ[R] N) {f : N →ₛₗ[toK] E} (hf : InvertsP f) :
    InvertsP (focus e t f) :=
  (h.keel e t).inverts hf

lemma Keel.weight_pull {a : M →ₗ[R] N} {i} (ha : Keel a i)
    {f : N →ₛₗ[toK] E} {I : Type} [Finite I] {b : I → E} (hb : Based p f b) :
    Based p (f.comp a) b ∧ weight p (f.comp a) b = weight p f b + i := by
  have := hb.fg
  have le : ambient f ≤ ambient (f.comp a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := ha.surj x
    exact Submodule.subset_span ⟨x, rfl⟩
  have b' : Based p (f.comp a) b :=
    ⟨ha.fg, hb.card.trans ha.rank.symm, hb.indep, fun j => le (hb.spans j)⟩
  have e : weight p f b - weight p (f.comp a) b = -i :=
    (b'.index a LinearMap.id (fun _ => rfl) hb).uniq ha.index
  exact ⟨b', by omega⟩

lemma Around.weigh (h : Around p Y c d) (e : M ≃ₗ[R] ∀ i, Y i)
    (t : Y c ≃ₗ[R] N) {f : N →ₛₗ[toK] E} {I : Type} [Finite I] {b : I → E}
    (hb : Based p f b) :
    Based p (focus e t f) b ∧
    weight p (focus e t f) b = weight p f b - d c + ∑ i, d i := by
  rw [sub_eq_add_neg, add_assoc]
  exact (h.keel e t).weight_pull hb

lemma Around.array (h : Around p Y c d) (e : M ≃ₗ[R] ∀ i, Y i)
    (t : Y c ≃ₗ[R] N) {f : N →ₛₗ[toK] E} (hf : InvertsP f)
    [Module.Finite R M] {I : Type} [Finite I] (b : Module.Basis I K E) :
    weight p (focus e t f) b = weight p f b - d c + ∑ i, d i := by
  have hk := h.keel e t
  have := Module.Finite.of_surjective _ hk.surj
  exact (h.weigh e t (based hf b)).2

end BSD.P4.Strict


/-! ### Contraction on rational bases -/

namespace BSD.P4.Strict
open Common ZWeight Function
open Module hiding Finite
variable {p : Nat.Primes} {ι : Type} [Finite ι] (s : Foredeck p ι)
local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]
variable {I J A : Type} [Finite I] [Finite J] [Finite A]
  {D P : Type}
  [AddCommGroup D] [Module ℚ_[p] D] [AddCommGroup P] [Module ℚ_[p] P]

theorem Foredeck.contraction
    [Finite (s.Kh 2)] [Finite (s.X.Ph 2)]
    (h : Subsingleton (s.X.Dh 3))
    {vd : s.X.Dh 1 →ₛₗ[toK] D} {vp : s.X.Ph 1 →ₛₗ[toK] P}
    (l : D →ₗ[K] P) (hl : ∀ x, vp (s.X.dp 1 x) = l (vd x))
    {y : I → D} {u : J → P} {z : A → D}
    (by' : Based p (vd.comp (s.kd 1)) y)
    (bu : Based p (vp.comp s.F.subtype) u)
    (bd : Based p vd (Sum.elim y z))
    (bp : Based p vp (Sum.elim u (l ∘ z))) :
    weight p vd (Sum.elim y z) - alog p (s.X.Dh 2)
      - weight p (vd.comp (s.kd 1)) y
      + ((alog p (s.Kh 2) : ℤ) - alog p (s.X.Ch 3))
      + weight p (vp.comp s.F.subtype) u =
      weight p vp (Sum.elim u (l ∘ z)) - alog p (s.X.Ph 2) := by
  have := bp.fg
  let S := Submodule.span K (Set.range u)
  let vq : s.Q →ₛₗ[toK] P ⧸ S :=
    s.F.liftQ (S.mkQ.comp vp) fun x hx =>
      (Submodule.Quotient.mk_eq_zero ..).mpr
        (bu.span.ge (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩))
  have bq : Based p vq (S.mkQ ∘ (l ∘ z)) := by
    refine ⟨inferInstance, ?_, ?_, ?_⟩
    · have := bp.card
      rw [Nat.card_sum, bu.card, ← s.F.finrank_quotient_add_finrank] at this
      exact Nat.add_left_cancel ((this.trans (add_comm ..)))
    · exact (independent_sum_iff S.mkQ bu.indep (Submodule.ker_mkQ _)).mp bp.indep
    · exact fun i => map_mem_ambient S.mkQ (a := s.F.mkQ)
        (fun _ => rfl) (bp.spans (.inr i))
  have e : Exact s.F.subtype s.F.mkQ := by
    intro x
    change _ ↔ x ∈ s.F.subtype.range
    rw [Submodule.range_subtype]
    exact Submodule.Quotient.mk_eq_zero ..
  have i := weight_exact_coker s.kd_inj s.exact_gate (s.cok h).1 LinearMap.id (S.mkQ.comp l)
       (fun _ => rfl) (fun x => congrArg S.mkQ (hl x)) by' bd bq
  have j := weight_exact (Submodule.injective_subtype _) e s.F.mkQ_surjective LinearMap.id S.mkQ
       (fun _ => rfl) (fun _ => rfl) bu bp bq
  simp only [LinearMap.id_coe, LinearMap.coe_comp, id_comp, comp_assoc] at i j
  rw [i, j, (s.cok h).2]
  change _ + _ - (alog p s.Cok : ℤ) - _ - _ + _ + _ = _
  abel

end BSD.P4.Strict

end OAI.NumberTheory.BirchSwinnertonDyer
