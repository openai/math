module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.WeightExact

/-!
# Comparing price with the integral model

General lattice accounting for a pure Music localized at p.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function Common Common.ZWeight
open Module hiding Finite

variable {p : Nat.Primes}
local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]

section

variable {A B C : Type}
  [AddCommGroup A] [Module ℤ_[p] A] [AddCommGroup B] [Module ℤ_[p] B] [AddCommGroup C] [Module ℤ_[p] C]
  {A' B' C' : Type}
  [AddCommGroup A'] [Module ℚ_[p] A'] [AddCommGroup B'] [Module ℚ_[p] B'] [AddCommGroup C'] [Module ℚ_[p] C']
  {f : A →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] A'} {g : B →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] B'} {h : C →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] C'}
  {i : A →ₗ[ℤ_[p]] B} {q : B →ₗ[ℤ_[p]] C}
  {i' : A' →ₗ[ℚ_[p]] B'} {q' : B' →ₗ[ℚ_[p]] C'}
  {ι κ : Type}

namespace InTune
variable {a : Basis ι ℤ_[p] A} {a' : Basis ι ℚ_[p] A'} (ha : InTune a a' f)
include ha

lemma lattice_inj : Injective f :=
  ha.injective (FaithfulSMul.algebraMap_injective ..)

lemma lattice : InvertsP f := by
  apply InvertsP.of_injective ha.lattice_inj
  refine top_unique (a'.span_eq.symm.le.trans <| Submodule.span_mono ?_)
  rintro _ ⟨j,rfl⟩
  exact ⟨_,ha j⟩

lemma lattice_weigh [Fintype ι] [Finite κ] (b : Basis κ K A') :
    LocalEps.weigh p a' b = (weight p f b : ℝ) := by
  classical
  have := Module.Finite.of_basis a
  let e := b.indexEquiv a'
  have u : ha.lattice.basis a = a' := by
    ext j
    rw [InvertsP.basis_apply, ha]
  have v := weight_det_free ha.lattice a (b.reindex e)
  rw [u] at v
  rw [← weigh_reindex p a' b e, weigh_eq_det, pitch_padic, ← v, Basis.coe_reindex,
    (based ha.lattice b).weight_reindex]

end InTune

lemma Interlude.coker
    [Module.Finite R A] [Module.Finite R B] [Module.Finite R C]
    [Finite ι] [Finite κ]
    {a : Basis ι K A'} {b : Basis (ι ⊕ κ) K B'} {c : Basis κ K C'}
    (w : Interlude i' q' a c b)
    (hf : InvertsP f) (hg : InvertsP g) (hh : InvertsP h)
    (hi : Injective i) (he : Exact i q) (hq : Finite (C ⧸ q.range))
    (h₁ : ∀ x, g (i x) = i' (f x)) (h₂ : ∀ x, h (q x) = q' (g x)) :
    weight p g b = weight p f a + weight p h c - alog p (C ⧸ q.range) := by
  have eb : Sum.elim (i' ∘ a) (b ∘ Sum.inr) = ⇑b :=
    funext (Sum.rec w.left (fun _ => rfl))
  have ec : q' ∘ (b ∘ Sum.inr) = ⇑c := funext w.right
  rw [← eb, ← ec]
  exact weight_exact_coker hi he hq i' q' h₁ h₂ (based hf a)
    (eb.symm ▸ based hg b) (ec.symm ▸ based hh c)

/-- On cokernels. -/
private lemma coker_local
    (hf : InvertsP f) (hg : InvertsP g) (he : Exact i q) (hq : Surjective q)
    (he' : Exact i' q') (hq' : Surjective q')
    (h₁ : ∀ x, g (i x) = i' (f x)) (h₂ : ∀ x, h (q x) = q' (g x)) :
    InvertsP h := by
  apply invert_quotient hg q' h₂ hq hq'
  rw [he'.linearMap_ker_eq]
  let i₀ := i.codRestrict q.ker he.apply_apply_eq_zero
  rintro _ ⟨x,rfl⟩
  exact map_mem_ambient (a := i₀) i' h₁ (hf.span.ge (Submodule.mem_top))

end

namespace Music.Map
variable {I : Tracks} {M : Music ℤ_[p] I} {N : Music ℚ_[p] I}
  (f : Map (algebraMap ℤ_[p] ℚ_[p]) M N)

lemma lattice_Z : InvertsP f.m.z where
  surj y := by
    obtain ⟨n,x,hx⟩ := f.b1.lattice.surj y.val
    have hx0 : M.C.d1 x = 0 := f.b2.lattice_inj (by
      rw [← f.m.comm1, hx, map_nsmul, (y.2 : N.C.d1 y.val = 0), smul_zero, map_zero])
    exact ⟨n,⟨x,hx0⟩, Subtype.ext hx⟩
  ker {x} hx := by
    have : x = 0 := f.m.z_injective f.b1.lattice_inj (by rw [hx, map_zero])
    exact ⟨0,by rw [this, smul_zero]⟩

lemma lattice_H1 : InvertsP f.m.h1 :=
  coker_local f.b0.lattice f.lattice_Z
    (fun _ => M.C.q1_eq_zero') M.C.q1_surjective
    (fun _ => N.C.q1_eq_zero') N.C.q1_surjective
    (fun x => (f.m.comm0' x).symm) f.m.h1_q1

lemma lattice_H2 : InvertsP f.m.h2 :=
  coker_local f.b1.lattice f.b2.lattice
    (fun _ => M.C.q2_eq_zero) M.C.q2_surjective
    (fun _ => N.C.q2_eq_zero) N.C.q2_surjective
    (fun x => (f.m.comm1 x).symm) f.m.h2_q2

include f in
lemma lattice_finite (hn : N.C.Pure) : Finite M.C.H2 := by
  have := M.finiteH2
  have := hn.two
  rw [FGP.finite_iff p _, ← f.lattice_H2.finrank]
  exact finrank_zero_of_subsingleton

include f in
lemma lattice_inj (hn : N.C.Pure) : Injective M.C.d0' := fun _ _ e =>
  f.b0.lattice_inj (hn.injective' (by rw [f.m.comm0', f.m.comm0', e]))

/-- Integral normalization of the price. -/
lemma lattice_price {ι : Type} [Fintype ι] (hn : N.C.Pure)
    (x : Basis ι K N.C.H1) :
    N.price p x = (weight p f.m.h1 x : ℝ) - alog p M.C.H2 := by
  obtain ⟨d⟩ := N.exists_dress hn x
  have := M.finite0
  have := M.finite1
  have := M.finite2
  have := M.finiteH1
  have : Subsingleton (M.C.H1 ⧸ M.C.q1.range) := by
    rw [LinearMap.range_eq_top.mpr M.C.q1_surjective]
    infer_instance
  have low := d.low.coker f.b0.lattice f.lattice_Z f.lattice_H1 (f.lattice_inj hn)
    (fun _ => M.C.q1_eq_zero') inferInstance (fun z => (f.m.comm0' z).symm) f.m.h1_q1
  rw [alog_unique, Nat.cast_zero, sub_zero] at low
  have high := d.high.coker f.lattice_Z f.b1.lattice f.b2.lattice M.C.Z.subtype_injective
    (Trio.Pure.exact M.C) (f.lattice_finite hn) (fun _ => rfl) (fun z => (f.m.comm1 z).symm)
  rw [d.price, f.b1.lattice_weigh, f.b2.lattice_weigh, high, low]
  push_cast
  rw [← f.b0.lattice_weigh, weigh_self]
  change _ = _ - (alog p (M.C.X2 ⧸ M.C.d1.range) : ℝ)
  abel

end Music.Map
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
