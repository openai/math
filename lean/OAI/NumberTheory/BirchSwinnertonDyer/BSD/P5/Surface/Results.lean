module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Differential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Local.Apply
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.AnalyticHom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAbsolute


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface
open Common P6.Star Local

variable {K : Type} [Field K] [NumberField K]

namespace BaseField

variable (s : BaseField K)

private lemma er_shape : s.er.W = shape 0 s.b := by
  simp [shape,er]

private lemma dr_shape : s.dr.W = shape 1 s.b := by
  simp [shape,dr]

theorem torsCount_E : s.E.torsCount = 4 := by
  obtain ⟨_⟩ := Places.nonempty K
  exact torsion _ s.er_shape s.primes (.inl ⟨rfl,.inl rfl⟩)

theorem torsCount_D : s.D.torsCount = 4 := by
  obtain ⟨_⟩ := Places.nonempty K
  exact torsion _ s.dr_shape s.primes (.inr ⟨rfl,rfl⟩)

private lemma over_complex (A B : AV K)
    (da : A.dim = 1) (db : B.dim = 1)
    (h : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
      ¬ (A.toGS.bc (algebraMap K L)).Isogenous (B.toGS.bc (algebraMap K L)))
    (i : K →+* ℂ) : ¬ (A.toGS.bc i).Isogenous (B.toGS.bc i) := by
  let := i.toAlgebra
  let a := algebraMap K (AlgebraicClosure K)
  let b : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  rw [← show b.toRingHom.comp a = i from b.comp_algebraMap]
  rintro ⟨u,hu⟩
  have h0 := isogeny_ne_zero (by rw [GS.bc_dim]; exact da) hu
  obtain ⟨f,rfl⟩ := AV.hom_desc_ac (A.bc a) (B.bc a) b.toRingHom u
  obtain ⟨L,_,g,rfl⟩ := GS.exists_hom_finite_base (X := A.toGS) (Y := B.toGS) f
  have := NumberField.of_module_finite K L
  have dg : (A.toGS.bc (algebraMap K L)).dim = 1 := by rw [GS.bc_dim]; exact da
  have dh : (B.toGS.bc (algebraMap K L)).dim = 1 := by rw [GS.bc_dim]; exact db
  have hg : g ≠ 0 := by rintro rfl; exact h0 rfl
  exact h L ⟨g,(g.finiteIsogeny_iff_surj.mpr
    ⟨g.surjective_one dh.le hg,dg.le.trans dh.ge⟩).isIsogeny⟩

private lemma different (σ : K →+* K) (hc : σ s.b = -2 - s.b)
    (L : Type) [Field L] [NumberField L] [Algebra K L] :
    ¬ (s.E.toGS.bc (algebraMap K L)).Isogenous
      ((s.E.toGS.bc σ).bc (algebraMap K L)) := by
  obtain ⟨_⟩ := Places.nonempty K
  obtain ⟨_⟩ := Places.nonempty L
  obtain ⟨v,hp,hq,h7,hb⟩ := s.primes.seven 2 (.inl rfl)
  have hb' : v.toPrime.valuation K (σ s.b - ↑(3:ℕ)) < 1 := by
    rw [hc,show -2-s.b-↑(3:ℕ) = -((s.b - ↑(2:ℕ)) + 7) by ring,Valuation.map_neg]
    apply lt_of_le_of_lt ((v.toPrime.valuation K).map_add _ _)
    rw [h7,max_lt_iff]
    exact ⟨hb,by decide⟩
  obtain ⟨w,hw⟩ := FPlace.below_surjective K L v
  let d := w.inertiaDeg K
  have hd : w.q = 7^d := by rw [w.q_eq_pow K,hw,hq]
  have hw7 : w.p.val = 7 := by rw [← w.p_below K,hw,hp]
  have extend (b : K) (n : ℕ) (h : v.toPrime.valuation K (b-n) < 1) :
      w.toPrime.valuation L (algebraMap K L b - n) < 1 := by
    rw [← w.norm_lt_one_iff]
    change w.abs _ < 1
    rw [← map_natCast (algebraMap K L), ← map_sub,w.abs_algebraMap,hw]
    exact (v.norm_lt_one_iff _).mpr h
  have shape' (i : K →+* L) : (s.er.map i).W = shape 0 (i s.b) := by
    change s.er.W.map i = _
    rw [er_shape,map_shape]
  have t := placeTrace _ (shape' (algebraMap K L)) w
    (.inl rfl) (.inl rfl) hw7 hd (extend _ _ hb)
  have t' := placeTrace _ (shape' ((algebraMap K L).comp σ)) w
    (.inl rfl) (.inr rfl) hw7 hd (extend _ _ hb')
  intro h
  exact traces_differ d (w.inertiaDeg_pos K)
    (t.eq_of_isogenous t' (h.bc (algebraMap L w.Completion)))

theorem not_isogenous (i j : K →+* ℂ) (h : i ≠ j) :
    ¬ (s.E.toGS.bc i).Isogenous (s.E.toGS.bc j) := by
  obtain ⟨σ,hσ,-⟩ := s.norm_conjugation
  let p := σ.toAlgHom.toRingHom
  have he : i.comp p = j := by
    have eqn (f : K →+* ℂ) : f s.b ^ 2 = 1 - 2*f s.b := by
      simpa [map_ofNat] using congrArg f s.eqn
    apply s.embed_ext
    change i (σ s.b) = _
    rw [hσ,map_sub,map_neg,map_ofNat]
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp ?_).resolve_left
      (sub_ne_zero.mpr (mt (s.embed_ext i j) h))
    linear_combination eqn j - eqn i
  rw [← he]
  refine over_complex s.E.toAV (s.E.toAV.bc p)
    s.E.dim_eq_one ?_ (different s p hσ) i
  exact (GS.bc_dim _ _).trans s.E.dim_eq_one

variable [Places K]

theorem tam_E : ∏ᶠ v, s.E.tamagawa v = 2 := tam _ s.er_shape s.primes

theorem tam_D : ∏ᶠ v, s.D.tamagawa v = 2 := tam _ s.dr_shape s.primes

theorem mem_lie_E (x : s.E.Lie) :
    x ∈ s.E.integralLieZ ↔ IsIntegral ℤ (dt s.er.W x) :=
  lattice _ s.er_shape s.primes x

theorem mem_lie_D (x : s.D.Lie) :
    x ∈ s.D.integralLieZ ↔ IsIntegral ℤ (dt s.dr.W x) :=
  lattice _ s.dr_shape s.primes x

end BaseField

namespace Intersection

variable {s : BaseField K} {M : Type} [Field M] [NumberField M] [Algebra K M]

omit [NumberField M] in
private lemma em_shape : (s.emr M).W = shape 0 (algebraMap K M s.b) := by
  change s.er.W.map _ = _
  rw [s.er_shape,map_shape]

variable (t : Intersection s M)
include t

theorem torsCount_EM : (s.EM M).torsCount = 4 := by
  obtain ⟨_⟩ := Places.nonempty M
  exact torsion _ em_shape t.primes (.inl ⟨rfl,.inr rfl⟩)

variable [Places M]

theorem tam_EM : ∏ᶠ v, (s.EM M).tamagawa v = 2 := tam _ em_shape t.primes

theorem mem_lie_EM (x : (s.EM M).Lie) :
    x ∈ (s.EM M).integralLieZ ↔ IsIntegral ℤ (dt (s.emr M).W x) :=
  lattice _ em_shape t.primes x

end Intersection
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface
