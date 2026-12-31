module

public import OAI.AlgebraicGeometry.Langlands.Betti.Z.API
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Lens
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.PowerSpan

/-! # Classifying line classes using lenses -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Z
open EtaleTheory HTheory CategoryTheory NumberTheory.Langlands.AG Space

variable {T B : HTheory ℂ ℂ}
variable {f : Map T B}

lemma Sharp.of_matches {c c' : Classes B} (h : Sharp c') {t} (ht : t ≠ 0)
    (e : Matches c c' t) : Sharp c where
  support hx u hu l hl := by rw [e, map_smul, h.support hx u hu l hl, smul_zero]
  point hp := by rw [e, GAlg.pow_smul]; exact smul_ne_zero (pow_ne_zero _ ht) (h.point hp)

lemma Sharp.matches {c c' : Classes B} (h : Sharp c) {t} (ht : t ≠ 0)
    (e : Matches c c' t) : Sharp c' :=
  h.of_matches (inv_ne_zero ht) fun _ hx l => by rw [e, inv_smul_smul₀ ht]

lemma NaturalClass.scaled {c : Classes B} (h : NaturalClass c) (t : ℂ) :
    NaturalClass (scaled t c) := by
  intro X Y hx hy g l
  rw [scaled_apply, scaled_apply, map_smul, h hx hy]

lemma Natural.via (hf : Natural f) (h : T.Basic) : NaturalClass (via f) := by
  intro X Y hx hy g l
  change B.pull g 2 (f hy 2 (T.c Y l)) = _
  rw [← hf hx hy, h.pull_c hx hy]
  rfl

structure Scope : Prop extends Forms ℂ where
  pb : IsPB 2 (toBase (proj ℂ 2)) (projO ℂ 2)
  lens {X : Over (spec ℂ)} (hx : SP X) (l : Pic X.left) :
    ∃ L : Lens X l, IsPB 2 L.p L.m

namespace Scope

variable (g : Scope) (h : T.Basic) (b : T.Bundles)
include g

lemma sp : SP (proj ℂ 2) := (g.projCSP 2 (by decide)).toSP

include h b

lemma basis : Function.Bijective fun a : ℂ => a • T.c _ (projO ℂ 2) := by
  let A := T.H (proj ℂ 2)
  let t : A 2 := T.c _ (projO ℂ 2)
  have ht : GAlg.Tower 2 t :=
    (b (by decide) g.sp g.spPoint g.pb).tower h.point
  constructor
  · intro x y hxy
    have : t ≠ 0 := by simpa using ht.nonzero (by decide : 1 < 2)
    exact smul_left_injective ℂ this hxy
  · intro x
    let M (i) : Submodule ℂ (A i) := if e : i = 2 then e.symm ▸ (ℂ ∙ t) else ⊤
    suffices x ∈ M 2 from Submodule.mem_span_singleton.mp this
    refine ht.span M ?_ 2 x
    intro i _
    by_cases he : 2 * i = 2
    · obtain rfl : i = 1 := by omega
      rw [show A.pow t 1 = t by simp]
      exact Submodule.mem_span_singleton_self _
    · simp [M, he]

variable {X : Over (spec ℂ)}

lemma test (hx : CSP X) {l : Pic X.left} (L : Lens X l) (hl : IsPB 2 L.p L.m)
    (k : proj ℂ 2 ⟶ L.P) (hk : Pic.pull k.left L.m = projO ℂ 2)
    (x : T.H L.P 2) (hs : T.pull L.s 2 x = 0) (hfib : T.pull k 2 x = 0) :
    x = 0 := by
  have hy : x ∈ ℂ ∙ T.c _ L.m := by
    have : x = x - T.pull L.p 2 (T.pull L.s 2 x) := by rw [hs, map_zero, sub_zero]
    rw [this]
    apply (b (by decide) L.sp hx.toSP hl).reduce (T.pull L.s)
    · intro i y; rw [← pull_comp_apply, L.full, pull_id_apply]
    · rw [h.pull_c hx.toSP L.sp, L.pull_s, map_zero]
    · intro i e y
      obtain rfl : i = 0 := by omega
      obtain ⟨_, rfl⟩ := (h.connected hx.toSP hx.conn).2 y
      simp
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [map_smul, h.pull_c g.sp L.sp, hk] at hfib
  obtain rfl : t = 0 := (g.basis h b).1 (hfib.trans (zero_smul ..).symm)
  exact zero_smul _ _

variable (s : Sink B) (hf : Natural f) (hb : Bijective f)
variable {c c' : Classes B}

include hf hb

lemma unique_csp (hc : NaturalClass c) (hc' : NaturalClass c')
    (e : c g.sp (projO ℂ 2) = c' g.sp (projO ℂ 2))
    (hx : CSP X) (l : Pic X.left) : c hx.toSP l = c' hx.toSP l := by
  obtain ⟨L, hl⟩ := g.lens hx.toSP l
  rw [← L.pull_t, ← hc hx.toSP L.sp, ← hc' hx.toSP L.sp]
  congr 1
  obtain ⟨p⟩ := g.toForms.point hx
  obtain ⟨k, _, hk⟩ := L.fibers p
  apply sub_eq_zero.mp
  obtain ⟨x, ex⟩ := (hb L.sp 2).2 (c L.sp L.m - c' L.sp L.m)
  rw [← ex]
  suffices x = 0 by rw [this, map_zero]
  refine g.test h b hx L hl k hk x ((hb hx.toSP 2).1 ?_) ((hb g.sp 2).1 ?_)
  · rw [hf hx.toSP L.sp, ex, map_sub, hc hx.toSP L.sp, hc' hx.toSP L.sp,
      L.pull_s, map_zero, map_zero, map_zero, sub_self]
  · rw [hf g.sp L.sp, ex, map_sub, hc g.sp L.sp, hc' g.sp L.sp,
      hk, e, map_zero, sub_self]

include s

lemma unique (hc : NaturalClass c) (hc' : NaturalClass c')
    (e : c g.sp (projO ℂ 2) = c' g.sp (projO ℂ 2))
    (hx : SP X) (l : Pic X.left) : c hx l = c' hx l := by
  obtain ⟨C⟩ := g.components hx
  apply (s.disjoint hx C.sp C.pieces 2).1
  funext i
  rw [piecesMap_apply, piecesMap_apply, hc (C.sp i) hx, hc' (C.sp i) hx]
  exact g.unique_csp h b hf hb hc hc' e (C.csp i) _

lemma measure (t : ℂ) (ht : t ≠ 0) : Measure (scaled t (via f)) where
  sp := g.sp
  natural := (hf.via h).scaled t
  unique _ hc' e _ hx l := g.unique h b s hf hb hc' ((hf.via h).scaled t) e hx l
  basis := by
    let m := LinearEquiv.smulOfUnit (M := B.H (proj ℂ 2) 2) (Units.mk0 t ht)
    suffices (fun a : ℂ => a • scaled t (via f) g.sp (projO ℂ 2)) =
        m ∘ ((f g.sp 2) ∘ fun a => a • T.c _ (projO ℂ 2)) by
      rw [this]
      exact m.bijective.comp ((hb g.sp 2).comp (g.basis h b))
    funext a
    rw [Function.comp_apply, Function.comp_apply, map_smul, map_smul]
    rfl

end Scope

lemma Measure.matches {c : Classes B} (hc : Measure c)
    (g : Scope) (h : T.Basic) (b : T.Bundles)
    (hf : Natural f) (hne : f hc.sp 2 ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧ Matches c (via f) t := by
  obtain ⟨a, ha⟩ := hc.basis.2 (f hc.sp 2 (T.c _ (projO ℂ 2)))
  dsimp only at ha
  have a0 : a ≠ 0 := by
    rintro rfl
    apply hne
    refine LinearMap.ext fun x => ?_
    obtain ⟨_, rfl⟩ := (g.basis h b).2 x
    rw [map_smul, ← ha, zero_smul, smul_zero, LinearMap.zero_apply]
  have e : scaled a⁻¹ (via f) hc.sp (projO ℂ 2) = c hc.sp (projO ℂ 2) := by
    change a⁻¹ • f hc.sp 2 _ = _
    rw [← ha, inv_smul_smul₀ a0]
  exact ⟨a⁻¹, inv_ne_zero a0,
    fun _ hx l => (hc.unique _ ((hf.via h).scaled _) e hx l).symm⟩

end OAI.AlgebraicGeometry.Langlands.Betti.Z
