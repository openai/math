module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Grouping
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Quiet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.RecoveryTheorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.L
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Determinant

/-! # Applying the swap and grouping arguments -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.P8.Recovery
open BSD BSD.Common Abelian CategoryTheory Module
open scoped Classical TensorProduct

variable {m : Mark}
variable {K L : Base} [NumberField K] [NumberField L]
  {M N : Type} [Field M] [Field N] [NumberField M] [NumberField N]
  [Algebra K M] [Algebra L N]

local notation "Letter" => M →ₐ[K] Ω
local notation "H" => K.fixingSubgroup

variable {k : Type} [Field k]

namespace Probe
variable (P : Probe k m.p)
variable (M) (A : AV K)
local notation "Y" => Out M A Variant.full

def scene : Scene (P.rep Y) K M (P.W A.spec) where
  coeff := (P.rep A).comp (galAxis K).toMonoidHom
  proj := P.proj M A .full
  ins := P.oneSlot M A
  detect := (P.frame M A .full).detect
  equiv g i := (P.frame M A .full).equiv i g
  support i u g hg x := P.slot_supported M A u x i g hg
  read := P.slot_proj M A

variable (m) in
structure Lens : Prop where
  dim {K : Base} [NumberField K] (A : AV K) :
    finrank k (P.W A.spec) = 2 * A.dim
  det {K : Base} [NumberField K] (A : AV K) (g τ : G) : m.I τ →
    ∀ d : K.fixingSubgroup, (d : G) = g⁻¹ * τ * g →
      LinearMap.det (P.rep A (galAxis K d)) = 1

end Probe

section
variable {W W' A : Type}
  [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
  [AddCommGroup A] [Module k A]
  {ρ : Representation k G W} {r : Representation k G W'}

def Scene.pull (S : Scene r K M A) (f : ρ.Equiv r) : Scene ρ K M A where
  coeff := S.coeff
  proj i := S.proj i ∘ₗ f.toLinearEquiv.toLinearMap
  ins i := f.toLinearEquiv.symm.toLinearMap ∘ₗ S.ins i
  equiv g i x := by
    change S.proj _ (f _) = _
    rw [f.comm, S.equiv]; rfl
  detect x h := f.toLinearEquiv.injective ((S.detect (f x) (fun i g => by
    rw [← f.comm]; exact h i g)).trans (map_zero _).symm)
  support i u g hg x := by
    change S.proj i (f (ρ g (f.toLinearEquiv.symm (S.ins u x)))) = _
    rw [f.comm, show f _ = _ from f.toLinearEquiv.apply_symm_apply (S.ins u x)]
    exact S.support i u g hg x
  read i u x := by
    change S.proj i (f.toLinearEquiv (f.toLinearEquiv.symm (S.ins u x))) = _
    rw [LinearEquiv.apply_symm_apply, S.read]

end

variable (m K M L N) in
structure Contest (A : AV K) (B : AV L) : Prop where
  base : GoodBase m K
  sym : SymmetricExtension m K M
  good : GoodAt m A.spec
  pos : 0 < A.dim
  pos' : 0 < B.dim
  gap : A.dim < finrank L N

variable {A : AV K} {B : AV L}

namespace Contest

variable (s : Contest m K L M N A B)
local notation "X" => (Out M A Variant.full)
local notation "Y" => (Out N B Variant.full)

include s

omit [NumberField L] [NumberField N] in
lemma pair {R : Type} [CommRing R] (P : Probe R m.p) {C : AV K} (q : Quiet m P C) :
    Nonempty ((P.frame M A .full).Pair m (P.frame M C .full)) := by
  obtain ⟨τ,⟨e⟩⟩ := s.sym.edge
  exact ⟨⟨⟨P.calm _ s.base.le s.good, s.sym⟩, ⟨q.calm _ _, s.sym⟩,
    fun _ => Iff.rfl, τ, e, e⟩⟩

section

variable (j : M →ₐ[K] Ω) {P : Probe k m.p}

lemma diagram (lens : P.Lens m)
    (sharp : (2 : k) = 0 → 2 * A.dim < finrank L N)
    (hf : P.Same (X).spec (Y).spec) :
    Quiet m P B ∧ (∃ d : N →ₐ[ℚ] Ω, Diagram m L j d) := by
  obtain ⟨f,hf⟩ := hf
  let S := P.scene M A
  let U := (P.scene N B).pull (ρ := P.rep X) (.ofLinearEquiv f hf)
  have gap : finrank k (P.W A.spec) < 2 * finrank L N := by
    rw [lens.dim]; exact Nat.mul_lt_mul_of_pos_left s.gap (by decide)
  have hb : 2 ≤ finrank k (P.W B.spec) := by
    rw [lens.dim]; exact Nat.le_mul_of_pos_right _ s.pos'
  have := P.nt A s.pos
  have := P.nt B s.pos'
  have : FiniteDimensional k (P.W A.spec) :=
    Module.finite_of_finrank_pos (by rw [lens.dim]; exact Nat.mul_pos (by decide) s.pos)
  have : FiniteDimensional k (P.W B.spec) :=
    Module.finite_of_finrank_pos (lt_of_lt_of_le (by decide) hb)
  have q := P.quiet s.base.le s.good
  have t : S.frame.Marked m := ⟨⟨s.base.le,q.eq⟩,s.sym⟩
  have calm : U.frame.Calm m :=
    S.calm t U gap hb (by rw [lens.dim]; exact sharp) (lens.det B)
  exact ⟨⟨calm.le,calm.trivial⟩, S.diagram t U calm j⟩

lemma read (lens : P.Lens m)
    (sharp : (2 : k) = 0 → 2 * A.dim < finrank L N)
    (hf : P.Same (X).spec (Y).spec) :
    Quiet m P B ∧ ∃ (d : N →ₐ[ℚ] Ω) (D : Diagram m L j d),
      Quiet m P (D.candidate B) ∧ P.Same A.spec (D.candidate B).spec := by
  obtain ⟨q,d,D⟩ := s.diagram j lens sharp hf
  let := D.alg
  let := D.entry
  have qc : Quiet m P (D.candidate B) := (q.bc Diagram.unram).res s.base.le
  obtain ⟨f,hf⟩ := hf.trans (.of_iso (D.identify B).symm)
  exact ⟨q,d,D,qc,P.same (f := f) hf (s.pair P qc).some⟩
end

end Contest

lemma rational_lens {ℓ : Nat.Primes} (hℓ : ℓ ≠ m.p) : (rationalProbe ℓ hℓ).Lens m where
  dim _ := GS.finrank_Vp _ _
  det A g τ hτ d hd :=
    (polarization_det A ℓ _ (Mark.cyclotomic hℓ g τ hτ d hd)).1

namespace Contest

open Filter
variable (s : Contest m K L M N A B) (j : M →ₐ[K] Ω)
local notation "X" => (Out M A Variant.full)
local notation "Y" => (Out N B Variant.full)

include s

lemma recovery_iso :
    Isomorphic (output M A.spec .full) (output N B.spec .full) ↔
    ∃ d : N →ₐ[ℚ] Ω, Compares m j A.spec B.spec d Isomorphic := by
  rw [output_eq, output_eq]
  constructor
  · intro h
    let e : (X).toGS ≅ (Y).toGS := GS.specIso.symm h.some
    obtain ⟨ℓ,hℓ⟩ := exists_ne m.p
    obtain ⟨_,d,D,qc,_⟩ := s.read j (rational_lens hℓ)
      (fun z => (two_ne_zero z).elim) (.of_iso e)
    have q := (tateProbe ℓ hℓ).quiet s.base.le qc.good
    exact ⟨d,D,iso (s.pair _ q).some (e ≪≫ (D.identify B).symm)⟩
  · rintro ⟨d, D, h⟩
    change Isomorphic A.spec (D.candidate B).spec at h
    let e : A.toGS ≅ (D.candidate B).toGS := GS.specIso.symm h.some
    exact ⟨GS.specIso (Towers.outIso M e ≪≫ D.identify B)⟩

lemma align (h : (X).Isogenous Y) :
    GoodAt m B.spec ∧ ∃ d : N →ₐ[ℚ] Ω, Compares m j A.spec B.spec d Points.Isogenous := by
  have r : ∀ᶠ ℓ in cofinite, ∀ (d : N →ₐ[ℚ] Ω) (D : Diagram m L j d) (hℓ : ℓ ≠ m.p),
      (rationalProbe ℓ hℓ).Same A.spec (D.candidate B).spec → A.Isogenous (D.candidate B) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => rigid _ _
  obtain ⟨ℓ,r,hℓ⟩ := (r.and (eventually_cofinite_ne m.p)).exists
  obtain ⟨q,d,D,_,e⟩ := s.read j (rational_lens hℓ) (fun z => (two_ne_zero z).elim) (same_of_isog hℓ h)
  exact ⟨q.good, d,D,(Points.spec_isogenous_iff _ _).mpr (r d D hℓ e)⟩

lemma recovery_isog :
    (X).Isogenous Y ↔
    ∃ d : N →ₐ[ℚ] Ω, Compares m j A.spec B.spec d Points.Isogenous := by
  constructor
  · exact fun h => (s.align j h).2
  · rintro ⟨d,D,h⟩
    have hr : A.Isogenous (D.candidate B) := (Points.spec_isogenous_iff _ _).mp h
    exact (Towers.out_isog M hr).trans (.of_iso (D.identify B))

lemma recognizes : Recognizes m N j A.spec B.spec where
  iso := s.recovery_iso j
  zeta := by
    rw [← s.recovery_isog j, AV.isogenous_iff_L]
    apply forall_congr' fun z => forall_congr' fun hz => ?_
    rw [← (outputs M A).full _ hz, ← (outputs N B).full _ hz,
      output_eq, output_eq, spec_L, spec_L]
  moreover d h := by
    obtain ⟨D,hr⟩ : Compares m j A.spec B.spec d Points.Isogenous := h.elim id (by
      rintro ⟨D,h⟩
      let e : A.toGS ≅ (D.candidate B).toGS :=
        GS.specIso.symm (show Isomorphic A.spec (D.candidate B).spec from h).some
      exact ⟨D,(Points.spec_isogenous_iff _ _).mpr (.of_iso e)⟩)
    have hi : A.Isogenous (D.candidate B) := (Points.spec_isogenous_iff _ _).mp hr
    exact ⟨(s.align j ((s.recovery_isog j).mpr ⟨d,D,hr⟩)).1, D.grades A s.pos' hi.dim_eq⟩

end Contest

lemma Contest.recovery_torsion
    (s : Contest m K L M N A B) (j : Letter)
    (q : Nat.Primes) (hq : q ≠ m.p) (big : q.val = 2 → 2 * A.dim < finrank L N) :
    SameTorsion q.val (output M A.spec .full) (output N B.spec .full) ↔
    ∃ d : N →ₐ[ℚ] Ω, Compares m j A.spec B.spec d (SameTorsion q.val) := by
  have hp : ¬ m.p.val ∣ q.val := fun h => hq (Subtype.ext
    (((Nat.dvd_prime q.prop).mp h).resolve_left m.p.prop.ne_one).symm)
  let P := torsionProbe q.val q.prop.one_lt hp
  rw [output_eq,output_eq,sameTorsion_iff _ _ _ q.prop.one_lt hp]
  constructor
  · have lens : P.Lens m := {
      dim := by
        intro K _ C
        have : NeZero (q.val : K) := ⟨Nat.cast_ne_zero.mpr q.prop.ne_zero⟩
        exact GS.finrank_short _ _
      det := fun C g τ hτ d hd =>
        (polarization_det C q _ (Mark.cyclotomic hq g τ hτ d hd)).2
    }
    have sharp : (2 : ZMod q.val) = 0 → 2 * A.dim < finrank L N := by
      intro h
      have dvd := (ZMod.natCast_eq_zero_iff 2 q.val).mp (by rw [Nat.cast_ofNat]; exact h)
      exact big ((((Nat.dvd_prime Nat.prime_two).mp dvd).resolve_left q.prop.ne_one))
    intro h
    obtain ⟨_,d,D,_,e⟩ := s.read j lens sharp h
    exact ⟨d,D,(sameTorsion_iff _ _ _ q.prop.one_lt hp).mpr e⟩
  · rintro ⟨d,D,h⟩
    have e : P.Same A.spec (D.candidate B).spec := (sameTorsion_iff _ _ _ q.prop.one_lt hp).mp h
    exact e.push.trans (.of_iso (D.identify B))

end BSDSpec.P8.Recovery

namespace BSDSpec.P8.Recovery
open BSD BSD.Common
lemma contest {m : Mark} {K L : Base} [NumberField K] [NumberField L]
    {M N : Type} [Field M] [Field N] [Algebra K M] [Algebra L N]
    {A : Abelian.Points K} {B : Abelian.Points L}
    (hb : GoodBase m K) (sym : SymmetricExtension m K M)
    (a : A.IsAV) (pos : 0 < A.dim) (good : GoodAt m A)
    (b : B.IsAV) (pos' : 0 < B.dim) (gap : A.dim < Module.finrank L N) :
    Contest m K L M N a.av b.av :=
  ⟨hb,sym,good,
    by rw [← a.av.spec_dim]; exact pos,
    by rw [← b.av.spec_dim]; exact pos',
    by rw [← a.av.spec_dim]; exact gap⟩

theorem recognition : Recognition where
  extension m K _ n hb hn := by
    obtain ⟨M,i,no,a,h,s,_⟩ := Construction.extension hb hn
    exact ⟨M,i,no,a,h,s⟩
  cubic _ _ _ _ _ _ _ _ _ hc := hc.symmetricExtension
  recognition _ _ _ _ _ _ _ j _ _ _ _ _ _ _ _ hb sym a pos good b pos' gap :=
    (contest hb sym a pos good b pos' gap).recognizes j

theorem torsionRecognition : TorsionRecognition :=
  fun _ _ _ _ _ _ _ j _ _ _ _ _ _ _ _ q hb sym a pos good b pos' hq gap sharp =>
    (contest hb sym a pos good b pos' gap).recovery_torsion j q hq
      (by rw [← a.av.spec_dim]; exact sharp)

end BSDSpec.P8.Recovery

end OAI.NumberTheory.BirchSwinnertonDyer
