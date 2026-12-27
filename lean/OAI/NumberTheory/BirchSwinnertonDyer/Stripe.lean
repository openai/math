module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Foredeck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.WeightExact

/-!
# Euler ranks and lengths for the ordinary complexes

Regular compact input gives that strict (K) and non-strict (N)
are supported in degrees one to three, with finite generation
and controlled Euler ranks (`strict`, `both`). Here
we take the **negated** Euler characteristic as in `Stripe.rank`.

Then the archimedean triangle combines split marks (defined by
the boundary on real invariants) and other marks projecting to
rational bases at N, to give rational bases at K (`joint_stamp`).
More precisely we do it with lengths: the *cost* of an integral set
of marks is the length of the quotient by its span; Cost asserts
also independence and finite index. The exponent β is minus this
cost plus alternating lengths in higher degrees.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open Common Function
open Module hiding Finite

variable {p : Nat.Primes}
local notation "R" => ℤ_[p]

section
variable {A B C : Type}
  [AddCommGroup A] [Module ℤ_[p] A]
  [AddCommGroup B] [Module ℤ_[p] B]
  [AddCommGroup C] [Module ℤ_[p] C]
  {f : A →ₗ[ℤ_[p]] B} {g : B →ₗ[ℤ_[p]] C}

lemma inj_of_exact (h : Exact f g) (z : Subsingleton A) : Function.Injective g := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := (h x).mp hx
  rw [z.allEq a 0, map_zero]

lemma surj_of_exact (h : Exact f g) (z : Subsingleton C) : Surjective f :=
  fun x => (h x).mp (z.allEq ..)

lemma zero_of_exact (h : Exact f g) (z : Subsingleton A) (v : Subsingleton C) :
    Subsingleton B := (inj_of_exact h z).subsingleton

lemma rank_split [Module.Finite R B] (h : Exact f g) :
    finrank R f.range + finrank R g.range = finrank R B :=
  ZWeight.finrank_add Subtype.val_injective h.linearMap_rangeRestrict
    g.surjective_rangeRestrict

end

section
variable {A B C D E F : PMod p}

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair.exₗ {f : A ⟶ B} {g : B ⟶ C}
    (h : ExactPair f g) : Exact f.hom g.hom := h.ex

private lemma rank_six {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D} {i : D ⟶ E} {j : E ⟶ F}
    [FG B] [FG C] [FG D] [FG E]
    (a : Function.Injective f.hom) (b : ExactPair f g) (c : ExactPair g h)
    (d : ExactPair h i) (e : ExactPair i j) (s : Surjective j.hom) :
    finrank R A + finrank R C + finrank R E = finrank R B + finrank R D + finrank R F := by
  have hf := LinearMap.finrank_range_of_inj a
  have hj : finrank R j.hom.range = finrank R F := by rw [LinearMap.range_eq_top.mpr s]; simp
  have := rank_split b.exₗ
  have := rank_split c.exₗ
  have := rank_split d.exₗ
  have := rank_split e.exₗ
  omega

end

variable {A B C : CochainComplex (PMod p) ℤ}
  {f : A ⟶ B} {g : B ⟶ C} {x y : ℤ}

structure Stripe (A : CochainComplex (PMod p) ℤ) (x : ℤ) : Prop where
  fg (i : ℤ) : FG (A.homology i)
  outside : ∀ i, i < 1 ∨ 3 < i → Subsingleton (A.homology i)
  rank : (finrank R (A.homology 1) : ℤ) - finrank R (A.homology 2) +
    finrank R (A.homology 3) = x

lemma fixed_three (h : IsSES f g)
    (two : Subsingleton (C.homology 2)) (three : Subsingleton (C.homology 3)) :
    Bijective (homologyMap f 3).hom :=
  ⟨inj_of_exact (h.exact₁' 2 3 rfl).exₗ two, surj_of_exact (h.exact₂ 3).exₗ three⟩

private lemma Stripe.add (s : Stripe A x) (h : IsSES f g)
    (zero : Subsingleton (B.homology 0)) (fg : ∀ i, FG (C.homology i))
    (out : ∀ i, i < 0 ∨ 1 < i → Subsingleton (C.homology i))
    (rank : x + finrank R (C.homology 1) - finrank R (C.homology 0) = y) :
    Stripe B y := by
  have := s.fg
  have fg' (i) : FG (B.homology i) := fg_of_exact (h.exact₂ i).exₗ
  refine ⟨fg', ?_, ?_⟩
  · intro i hi
    by_cases hi' : i = 0
    · rwa [hi']
    exact zero_of_exact (h.exact₂ i).exₗ (s.outside i hi) (out i (by omega))
  · have two := out 2 (by omega)
    rw [← (LinearEquiv.ofBijective _ (fixed_three h two (out 3 (by omega)))).finrank_eq]
    have := s.rank
    have := rank_six (inj_of_exact (h.exact₃' 0 1 rfl).exₗ zero)
      (h.exact₁' 0 1 rfl) (h.exact₂ 1) (h.exact₃' 1 2 rfl)
      (h.exact₁' 1 2 rfl) (surj_of_exact (h.exact₂ 2).exₗ two)
    omega

namespace Clip
variable {P : CochainComplex (PMod p) ℤ}
  (U : Submodule ℤ_[p] (P.homology 1))

abbrev isoZero : ((Clip (sub U)).homology 0) ≃ₗ[R] P.homology 0 :=
  LinearEquiv.ofBijective (homologyMap (leg U) 0).hom (bij_leg _ 0 (by decide))

lemma fg (hp : ∀ i, FG (P.homology i)) (i : ℤ) : FG ((Clip (sub U)).homology i) := by
  rcases lt_trichotomy i 1 with h | rfl | h
  · exact Module.Finite.equiv (LinearEquiv.ofBijective (homologyMap (leg U) i).hom (bij_leg U i h)).symm
  · exact Module.Finite.equiv (isoOne U).symm
  · have := above_one U i h
    exact Module.Finite.of_finite

lemma outside (hp : ∀ i < 0, Subsingleton (P.homology i)) (i)
    (hi : i < 0 ∨ 1 < i) : Subsingleton ((Clip (sub U)).homology i) := by
  rcases hi with h | h
  · have := hp i h
    exact (bij_leg U i (by omega)).1.subsingleton
  · exact above_one U i h

end Clip

variable {ι : Type} [Finite ι]

namespace Plumb

/-- Our compact inputs plus local finiteness. -/
structure Integral (X : Plumb ι (PMod p)) : Prop where
  stripe : Stripe X.C 0
  fgP (i : ℤ) : FG (X.Ph i)
  negP : ∀ i < 0, Subsingleton (X.Ph i)
  fgB (i : ℤ) : FG (X.Bh i)
  negB : ∀ i < 0, Subsingleton (X.Bh i)

structure Regular (X : Plumb ι (PMod p)) : Prop extends X.Integral where
  zeroG : Subsingleton (X.Gh 0)
  zeroP : Subsingleton (X.Ph 0)
  finB : Finite (X.Bh 1)

variable {X : Plumb ι (PMod p)}

lemma Integral.fgD (h : X.Integral) (i : ℤ) : FG (X.Dh i) :=
  letI := h.stripe.fg
  letI := h.fgP
  fg_of_exact (X.exact_cd_dp i)

lemma Regular.zeroD (h : X.Regular) (i) (hi : i ≤ 0) : Subsingleton (X.Dh i) :=
  zero_of_exact (X.exact_cd_dp i) (h.stripe.outside i (by omega))
    (hi.lt_or_eq.elim (h.negP i) (fun e => e.symm ▸ h.zeroP))

end Plumb

namespace Foredeck

variable (s : Foredeck p ι)

abbrev ckThree : s.X.Ch 3 ≃ₗ[R] s.Kh 3 :=
  LinearEquiv.ofBijective _ (fixed_three s.strict.ses
    (Clip.above_one s.F 2 (by decide)) (Clip.above_one s.F 3 (by decide)))

abbrev cnThree : s.X.Ch 3 ≃ₗ[R] s.Nh 3 :=
  s.ckThree.trans (LinearEquiv.ofBijective _ (fixed_three s.ses
    (Clip.above_one s.L 2 (by decide)) (Clip.above_one s.L 3 (by decide))))

abbrev Regular := s.X.Regular

lemma onto_two : Surjective (s.kn 2) :=
  surj_of_exact (s.ses.exact₂ 2).exₗ (Clip.above_one s.L 2 (by decide))

namespace Regular
variable {s} (h : Regular s)
include h

lemma one_real : Finite (s.real.F.homology 1) :=
  letI := h.finB
  Finite.of_equiv _ (Clip.isoOne s.L).toEquiv.symm

lemma thin : Finite (s.Kh 2) ↔ Finite (s.Nh 2) :=
  letI := h.one_real
  ⟨fun _ => Finite.of_surjective _ s.onto_two,
   fun _ => finite_middle (s.ses.exact₁' 1 2 rfl).exₗ⟩

lemma zeroN : Subsingleton (s.Nh 0) :=
  letI := h.zeroG
  (s.ng_bij (i := 0) (by decide)).1.subsingleton

lemma inj_bk : Function.Injective s.bk :=
  inj_of_exact (s.ses.exact₃' 0 1 rfl).exₗ h.zeroN

lemma strict : Stripe s.K (finrank R s.F) := by
  have := h.zeroD 0 le_rfl
  have := h.zeroP
  apply h.stripe.add s.strict.ses ((s.kd_bij (i := 0) (by decide)).1.subsingleton)
    (Clip.fg s.F h.fgP) (Clip.outside s.F h.negP)
  rw [(Clip.isoOne s.F).finrank_eq, (Clip.isoZero s.F).finrank_eq,
    show finrank R (s.X.Ph 0) = 0 from finrank_zero_of_subsingleton, Nat.cast_zero, sub_zero, zero_add]

lemma both : Stripe s.N (finrank R s.F - (finrank R (s.X.Bh 0) : ℤ)) := by
  have := h.one_real
  apply h.strict.add s.ses h.zeroN (Clip.fg s.L h.fgB) (Clip.outside s.L h.negB)
  rw [(Clip.isoZero s.L).finrank_eq, (FGP.finite_iff p _).mp this, Nat.cast_zero, add_zero]

end Regular

variable {I J : Type} [Finite I] [Finite J]

/-- Rational basis in strict degree 1 (expressed by finite cost),
higher cohomology rationally zero, and exponent by lengths. -/
structure Stamp (z : I → s.Kh 1) (beta : ℤ) : Prop where
  two : Finite (s.Kh 2)
  three : Finite (s.Kh 3)
  cost : Cost (nailgun p z) (alog p (s.Kh 2) - alog p (s.Kh 3) - beta)

lemma Stamp.uniq {s : Foredeck p ι} {z : I → s.Kh 1} {a b : ℤ}
    (h : s.Stamp z a) (g : s.Stamp z b) : a = b :=
  sub_right_injective (h.cost.unique g.cost)

variable {s}

private lemma splice {A B : Type}
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    (b : Basis I R A) (u : A →ₗ[R] B)
    (z : I ⊕ J → B) (h : ∀ i, z (.inl i) = u (b i)) :
    ∃ e : (I ⊕ J → R) ≃ₗ[R] (A × (J → R)), nailgun p z =
      (u.coprod (nailgun p (z ∘ Sum.inr))).comp e.toLinearMap := by
  refine ⟨(Pi.basisFun R _).equiv (b.prod (Pi.basisFun R J)) (Equiv.refl _), ?_⟩
  apply (Pi.basisFun R _).ext
  intro k
  rw [pound, LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.equiv_apply, Equiv.refl_apply]
  cases k with
  | inl i =>
    rw [LinearMap.coprod_apply, Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, map_zero, add_zero]
    exact h i
  | inr j =>
    rw [LinearMap.coprod_apply, Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, map_zero, zero_add, pound]
    rfl

private lemma inject {A B C D : Type}
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    [AddCommGroup C] [AddCommGroup D] [Module R C] [Module R D]
    {i : A →ₗ[R] B} {j : B →ₗ[R] C} {k : D →ₗ[R] B}
    (hi : Function.Injective i) (h : Exact i j) (hk : Function.Injective (j.comp k)) :
    Function.Injective (i.coprod k) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ e
  change i x + k y = 0 at e
  have t := congrArg j e
  rw [map_add, h.apply_apply_eq_zero, zero_add, map_zero] at t
  obtain rfl : y = 0 := hk (by rw [map_zero]; exact t)
  rw [map_zero, add_zero] at e
  obtain rfl : x = 0 := hi (e.trans (map_zero _).symm)
  rfl

def Split (s : Foredeck p ι) (z : I → s.Kh 1) : Prop :=
  ∃ b : Basis I R (s.real.F.homology 0), ∀ i, z i = s.bk (b i)

omit [Finite I] in
lemma split_of (z : I → s.Kh 1) (b : Basis I R (s.X.Bh 0))
    (h : ∀ i, s.kd 1 (z i) = -(s.X.bd 0 (b i))) :
    s.Split z := by
  refine ⟨b.map (Clip.isoZero s.L).symm, fun i => s.kd_inj ?_⟩
  rw [h,s.kd_bk,Basis.map_apply]
  exact congrArg (fun t => -(s.X.bd 0 t)) ((Clip.isoZero s.L).apply_symm_apply _).symm

lemma joint_inj (h : s.Regular)
    (z : I ⊕ J → s.Kh 1) (hz : s.Split (z ∘ Sum.inl))
    (hk : Function.Injective ((s.kn 1).comp (nailgun p (z ∘ Sum.inr)))) :
    Function.Injective (nailgun p z) := by
  obtain ⟨b, hb⟩ := hz
  obtain ⟨e, he⟩ := splice b s.bk z hb
  rw [he]
  exact (inject h.inj_bk (s.ses.exact₁' 0 1 rfl).exₗ hk).comp e.injective

lemma joint_stamp (h : s.Regular)
    (z : I ⊕ J → s.Kh 1) (hz : s.Split (z ∘ Sum.inl))
    (two : Finite (s.Nh 2)) (three : Finite (s.Kh 3))
    {d beta : ℤ} (hk : Cost ((s.kn 1).comp (nailgun p (z ∘ Sum.inr))) d)
    (hb : beta = -d + alog p s.L + alog p (s.Nh 2) - alog p (s.Kh 3)) :
    s.Stamp z beta := by
  have := h.one_real
  have hc := Cost.joint h.inj_bk (s.ses.exact₁' 0 1 rfl).exₗ (s.ses.exact₂ 1).exₗ
    (s.ses.exact₃' 1 2 rfl).exₗ (s.ses.exact₁' 1 2 rfl).exₗ s.onto_two _ hk
  refine ⟨h.thin.mpr two, three, ?_⟩
  obtain ⟨b, hzb⟩ := hz
  obtain ⟨e, he⟩ := splice b s.bk z hzb
  rw [he]
  rw [alog_congr p (Clip.isoOne s.L).toEquiv] at hc
  rw [show (alog p (s.Kh 2) : ℤ) - alog p (s.Kh 3) - beta =
    d - alog p s.L + alog p (s.Kh 2) - alog p (s.Nh 2) by rw [hb]; abel]
  exact hc.transport e (.refl ..) (fun _ => rfl)

end Foredeck
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
