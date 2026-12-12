module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Pole
public import OAI.AlgebraicGeometry.ZilberPink.AG.CPFraction
import OAI.AlgebraicGeometry.ZilberPink.Boundary.Vanish
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothAn
import OAI.NumberTheory.Transcendence.Geo.An.Chow

/-!
# Algebraicity after compactification

Clear poles to use smooth Chow. For any smooth open in a smooth
projective compactification, mapping to the scaled space, the
pullback of a homogeneous holomorphic function is regular.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.NumberTheory.Transcendence Set

namespace Coning

open Analytic _root_.AlgebraicGeometry PSpace Topology Filter
open MvPolynomial (aeval)

variable {X Z M : Type} [Var X] [Var Z] [Var M] {I : Type} [Finite I]
variable {C : Coning Z} {i : X → M} {j : X → Z} {k : M → CP I}
variable {f : Z → ℂ} {F : M → ℂ} {b : MvPolynomial I ℂ}

private lemma bounded (hi : OpenImm i) (hj : Morph j) (hk : Morph k)
    (hf : Continuous f) (hw : C.Weighted f)
    (he : ∀ x, F (i x) = f (j x)) (hz : ∀ m ∉ range i, F m = 0)
    (hb : k ⁻¹' cpD b ⊆ range i) :
    ∃ N : ℕ, ∀ m (v : M → I → ℂ), ContinuousAt v m →
      (∀ᶠ p in 𝓝 m, Rep (k p) (v p)) →
      ∃ B, ∀ᶠ p in 𝓝 m, ‖aeval (v p) b ^ N * F p‖ ≤ B := by
  let P : Set (M × (I → ℂ)) := {p | Rep (k p.1) p.2}
  have : Fact (ZLC P) := ⟨zlc_rep.preimage (hk.prodMap Morph.id)⟩
  let U : Set P := (fun p => p.val.1) ⁻¹' range i
  have : Fact (ZLC U) := ⟨(hi.zo_range.preimage morph_val.fst).zlc⟩
  have hl (p : U) : ∃ x, i x = p.val.val.1 := p.prop
  choose l el using hl
  have ml : Morph l := hi.imm.morph_of_comp (by simp_rw [el]; fun_prop)
  have hd : Morph (fun p : P => aeval p.val.2 b) := by fun_prop
  obtain ⟨N,hN⟩ := C.pole imm_val (hj.comp ml) hd (fun p hp =>
    ⟨⟨p,hb ⟨_,p.prop,hp⟩⟩,rfl⟩) hf hw
  refine ⟨N, fun m v hv hrep => ?_⟩
  obtain ⟨L,hL,hn⟩ := exists_compact_mem_nhds (⟨(m,v m), hrep.self_of_nhds⟩ : P)
  obtain ⟨O,ho,hsub⟩ := (mem_nhds_subtype ..).mp hn
  obtain ⟨B,hB⟩ := hN L hL
  have he' (x : U) : F x.val.val.1 = f (j (l x)) := by rw [← el, he]
  refine ⟨max B 0, ?_⟩
  have : ∀ᶠ p in 𝓝 m, (p,v p) ∈ O := (continuousAt_id.prodMk_nhds hv) ho
  filter_upwards [this,hrep] with p hp hr
  by_cases h : p ∈ range i
  · let x : U := ⟨⟨(p,v p),hr⟩,h⟩
    rw [show F p = _ from he' x]
    exact le_max_of_le_left (hB x (hsub hp))
  · simp [hz p h]

private lemma sections [CManifold M] (hi : OpenImm i) (hj : Morph j) (hk : Morph k)
    (hf : ∀ z, HolAt f z) (hw : C.Weighted f)
    (he : ∀ x, F (i x) = f (j x)) (hz : ∀ m ∉ range i, F m = 0)
    {d : ℕ} (hd : b.IsHomogeneous d) (hb : k ⁻¹' cpD b ⊆ range i) :
    ∀ᶠ n : ℕ in atTop,
      CP.HolSection k (d*n) (fun m v => aeval v b ^ n * F m) := by
  have cf := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  obtain ⟨N,hN⟩ := bounded hi hj hk cf hw he hz hb
  have hF : HolOn F (range i) := by
    rintro _ ⟨x,rfl⟩
    apply (hi.holIsoAt x).regAt_comp_iff.mp
    rw [show F ∘ i = f ∘ j from funext he]
    exact (hf _).comp (hj.holAt x)
  filter_upwards [eventually_ge_atTop (2+N)] with n hn
  constructor
  · intro m v _ a _
    rw [homog_aeval_smul hd, mul_pow, pow_mul, mul_assoc]
  intro m v hv hr
  have mb : Morph (fun w : I → ℂ => aeval w b) := by fun_prop
  have hol : HolAt (fun p => aeval (v p) b) m := (mb.holAt _).comp hv
  obtain ⟨B,hB⟩ := hN m v hv.continuousAt hr
  rw [show n = (n-(2+N)) + (2+N) by omega]
  simp only [pow_add, mul_assoc]
  refine (hol.pow _).mul (holAt_vanishing hol ?_ hB)
  filter_upwards [hr,hol.eventually] with p hp hol
  exact fun hn => (hol.pow _).mul (hF (hb ⟨_,hp,hn⟩))
/-- Algebraicity upon pullback to an open with good compactification. -/
lemma clear (hi : OpenImm i) (hj : Morph j) (hk : ClosedImm k)
    (hs : Smooth (model M).π) (hf : ∀ z, HolAt f z) (hw : C.Weighted f) :
    Morph (f ∘ j) := by
  have : CompactSpace M := hk.isClosedEmbedding.compactSpace
  have := cManifold hs
  let F := Function.extend i (f ∘ j) (fun _ => 0)
  have he (x) : F (i x) = f (j x) := hi.imm.injective.extend_apply _ _ _
  have hz (m) (h : m ∉ range i) : F m = 0 := Function.extend_apply' _ _ m h
  have := SmoothChow.assemblyStep
  have chow := SmoothChow.chow (hk.imm.holEmbedding hs)
  refine morph_iff.mpr (fun x => (hk.imm.comp hi.imm).asFraction_iff.mp ?_)
  obtain ⟨b,d,hpos,hd,⟨v,hv,hnv⟩,hb⟩ :=
    hk.imm.cpD_basis hi.zo_range (mem_range_self x)
  have ht : Tendsto (fun n : ℕ => d*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hpos) tendsto_id
  obtain ⟨n,hn,sec,-,-,ex⟩ := ((eventually_gt_atTop 0).and
    ((sections hi hj hk.morph hf hw he hz hd hb).and (ht.eventually chow))).exists
  obtain ⟨p,hp,eq⟩ := ex _ sec
  refine ⟨_,_,_,mul_pos hpos hn,hp,hd.pow n,⟨v,hv,by rw [map_pow]; exact pow_ne_zero n hnv⟩,?_⟩
  intro y w hy
  rw [map_pow, mul_comm, Function.comp_apply, ← he]
  exact (congrFun (MvPolynomial.aeval_eq_eval w) p).trans (eq (i y) w hy).symm

end Coning

end OAI.AlgebraicGeometry.ZilberPink.AG
