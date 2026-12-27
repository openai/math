module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Silent
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Anchors at any vertex
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open ProbeField

namespace VertexLift

/-!
Use as scalars the closure U of the rational line in the completed vertex field.
This is isomorphic to G, but we don't need that identification here.
-/

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
  {s : L} {v : Widget q L}

private def U (v : Widget q L) (s : L) : Subfield v.K :=
  (line ℂ (v.pt s)).topologicalClosure

private lemma rat : line ℂ (v.pt s) ≤ U v s := Subfield.le_topologicalClosure _

private lemma arch (x : ℂ) : algebraMap _ _ x ∈ U v s := rat (line.const _ _)

private lemma cp (x : Cp q) : algebraMap _ _ x ∈ U v s := by
  rw [← to_arch q v.K]; exact arch _

private lemma self : v.pt s ∈ U v s := rat (line.self _ _)

private lemma nt : ∃ x ∈ U v s, 1 < ‖x‖ :=
  let ⟨x,hx⟩ := NormedField.exists_one_lt_norm (Cp q)
  ⟨_,cp x,by rwa [norm_algebraMap']⟩

private lemma rigid (hv : v.Gauss s) : Rigid (U v s) :=
  ⟨(RF.modest hv.fresh.trans_complex modest_complex).topClosure,
   Subfield.isClosed_topologicalClosure _,nt⟩

private local instance : CompleteSpace (U v s) :=
  (Subfield.isClosed_topologicalClosure _).completeSpace_coe

private local instance : NontriviallyNormedField (U v s) where
  non_trivial :=
    let ⟨x,hx,h⟩ := nt (v := v) (s := s)
    ⟨⟨x,hx⟩,h⟩

private local instance : NormedAlgebra (U v s) v.K where
  norm_smul_le x y := (norm_mul (x : v.K) y).le

private local instance : Infinite (Res (U v s)) := by
  let j := (algebraMap (Cp q) v.K).codRestrict (U v s) cp
  exact Infinite.of_injective _ (Res.map j (norm_algebraMap' v.K)).injective

/-! ### Finite span -/

private lemma finite (p : Projects s) :
    Module.Finite (U v s) v.K := by
  obtain ⟨f,hx,hf⟩ := p.2
  have maps (a) : v.pt (f a) ∈ U v s := by
    have h : a ∈ line ℂ RatFunc.X := by rw [RF.top]; trivial
    refine line.maps (v.pt.comp f).toRingHom ?_ ?_ h
    · intro c
      exact ((v.pt.comp f).commutes c).symm ▸ arch c
    · exact hx.symm ▸ self
  let := f.toRingHom.toAlgebra
  have : Module.Finite (RatFunc ℂ) L := hf
  obtain ⟨t,ht⟩ := Module.Finite.fg_top (R := RatFunc ℂ) (M := L)
  let V := Submodule.span (U v s) (v.pt '' (t : Set L))
  have fg : V.FG := Submodule.fg_span (t.finite_toSet.image _)
  have := Module.Finite.of_fg fg
  have hv : V = ⊤ := by
    refine top_unique fun a _ =>
      closure_minimal ?_ V.closed_of_finiteDimensional (v.dense a)
    rintro _ ⟨x,rfl⟩
    have h : x ∈ Submodule.span (RatFunc ℂ) (t : Set L) := by rw [ht]; trivial
    change v.pt x ∈ V
    induction h using Submodule.span_induction with
    | mem _ hy => exact Submodule.subset_span ⟨_,hy,rfl⟩
    | zero => rw [map_zero]; exact V.zero_mem
    | add _ _ _ _ i j => rw [map_add]; exact V.add_mem i j
    | smul r _ _ i => rw [Algebra.smul_def,map_mul]; exact V.smul_mem ⟨_,maps r⟩ i
  exact ⟨hv ▸ fg⟩

/-! ### Extend through the scalar field -/

private lemma scalar (hv : v.Gauss s) (σ : Gq q) {x : ProbeField q} (hx : Fresh q x) :
    ∃ f : U v s →+* ProbeField q,
      (∀ a, ‖f a‖ = ‖a‖) ∧
      (∀ c : ℂ, f ⟨_,arch c⟩ = algebraMap _ _ (atGal q σ c)) ∧
      f ⟨_,self⟩ = x := by
  obtain ⟨g,hg,e⟩ := hx.exists_semi σ
  let t := RF.eval hv.fresh.trans_complex
  obtain ⟨f,hf,u⟩ := extend_dense_K (rigid hv) t.toRingHom g
    (hv.fresh.norm_eval_semi g hg (e.symm ▸ hx))
    (congrArg closure (RF.range hv.fresh.trans_complex))
  exact ⟨f,hf,
    fun c => (u _ _ (t.commutes c).symm).trans (hg c),
    (u _ _ (RF.X _).symm).trans e⟩

lemma anchor (p : Projects s) (hv : v.Gauss s)
    (x : ProbeField q) (hx : Fresh q x) :
    ∃ j : v.K →ₐ[Cp q] ProbeField q, (∀ a, ‖j a‖ = ‖a‖) ∧ j (v.pt s) = x := by
  have : Module.Finite (U v s) v.K := finite p
  obtain ⟨f,hf,c,e⟩ := scalar hv 1 hx
  let := valuedVia f hf
  let j : v.K →ₐ[U v s] ProbeField q := IsAlgClosed.lift
  refine ⟨{ j.toRingHom with commutes' := ?_ }, finite_iso j, (j.commutes _).trans e⟩
  intro a
  change j _ = _
  rw [← to_arch q v.K,← to_arch q (ProbeField q)]
  exact ((j.commutes _).trans (c _)).trans (by simp)

lemma level (p : Projects s) (hv : v.Gauss s) : v.Level := by
  intro a
  have : Module.Finite (U v s) v.K := finite p
  obtain ⟨f,hf,-⟩ := scalar hv 1 (fresh_z q)
  let := valuedVia f hf
  obtain ⟨b,n,hn,h⟩ := finite_value (K := U v s) (ProbeField q) (v.pt a)
  obtain ⟨c,hc⟩ := hv.fresh.value_closure (a := b.val)
    (by rw [← line_place q]; exact b.property)
  obtain ⟨d,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  refine ⟨(atPlace q).symm d,?_⟩
  rw [RingEquiv.apply_symm_apply,← v.norm_pt]
  exact pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn.ne' |>.mp
    ((norm_pow _ _).symm.trans (hc.trans h))

lemma reanchor (p : Projects s) (hv : v.Gauss s)
    {σ : Gq q} (hi : σ ∈ Iq q)
    (r : Res v.K →ₐ[kq q] Res (ProbeField q))
    (x : ProbeField q) (hx : Red x (r (red (v.pt s)))) :
    ∃ j : v.K →+* ProbeField q, Above σ j ∧ (∀ a, ‖j a‖ = ‖a‖) ∧
      j (v.pt s) = x ∧ ∀ a, red (j a) = r (red a) := by
  have fx := (hx.fresh_iff q).mpr (RF.trans_map r hv.fresh.res)
  have : Module.Finite (U v s) v.K := finite p
  obtain ⟨f,hf,c,e⟩ := scalar hv σ fx
  let := valuedVia f hf
  have good (j : v.K →ₐ[U v s] ProbeField q) : Above σ j.toRingHom :=
    fun a => (j.commutes _).trans (c a)
  have at_s (j : v.K →ₐ[U v s] ProbeField q) : j (v.pt s) = x :=
    (j.commutes _).trans e
  -- Any preliminary lift has residue map agreeing with r on the line.
  have agree (b : Res (U v s)) :
      r (algebraMap _ _ b) = algebraMap _ _ b := by
    let j : v.K →ₐ[U v s] ProbeField q := IsAlgClosed.lift
    let k := Res.mapAlg j (finite_iso j)
    rw [← k.commutes]
    refine line.ext r.toRingHom k.toRingHom (k := kq q) (x := red (v.pt s)) ?_ ?_ _ ?_
    · intro a
      exact (r.commutes a).trans ((good j).res_commutes hi (finite_iso j) a).symm
    · change r _ = Res.mapAlg j _ _
      rw [Res.mapAlg_red,at_s,hx.eq]
    · obtain ⟨a,ha⟩ := red_lift b
      rw [← ha.eq, ← red_algebraMap]
      exact hv.fresh.red_closure (by rw [← line_place q]; exact a.property)
  obtain ⟨j,hj⟩ := finite_lift (L := v.K) (F := ProbeField q) (rigid hv).modest
    { r.toRingHom with commutes' := agree }
  exact ⟨j.toRingHom,good j,finite_iso j,at_s j,hj⟩

end VertexLift
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
