module

public import OAI.NumberTheory.BSD.C06.Split.Trial
public import OAI.NumberTheory.BSD.C06.Match.MatchAPI
import OAI.NumberTheory.BSD.C06.Match.IntegralAct
import OAI.NumberTheory.BSD.C06.Split.Triangle
import OAI.NumberTheory.BSD.C06.Split.Slot
import OAI.NumberTheory.BSD.C08.Slot.CoreProof
import OAI.NumberTheory.BSD.C08.Slot.Pair
import OAI.NumberTheory.BSD.C03.Slope.BundleGrid
import OAI.NumberTheory.BSD.C03.Slope.Crop
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Law.Limits
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Winning edges

We will optimize the trial law's payoff, attaining a maximum at a
trial with rank-one neutral vertices. A trial attaining this maximum
(in particular, across its whole own site), with rank-one neutral
vertices, is called a winning edge.

This file supplies:
* the rectangle criterion with padding, for winning edges;
* `Edge.center`: to approach the supremum it suffices to consider
  trials of rank one whose slopes are near zero;
* `Edge.Wins.hit`: given a winning edge, splitting follows via the
  matching extension criterion.
-/

noncomputable section

/-!
# Padding by spectators

Auxiliary trials can be padded on either side by arbitrary spectators.
Thus the rectangle criterion of energy-winning trials holds also after
adding spectators, independently tested invariant cuts now allowed
to depend on them.
-/

namespace OAI.NumberTheory.BSD.C06.Split
open ShaFiniteness Stage AC HeckeWeil.AR MeasureTheory Set Filter

private theorem len_pair {D : Stage} {X Y : D.Obj} (e : X ≅ₒ Y) (u v : X.Cut) :
    len (e.hom.map u ⊓ e.hom.map v) = len (u ⊓ v) := by
  rw [← Obj.Hom.map_inf_comap, Obj.Hom.len_map_of_injective e.bijective.injective,
    Obj.Hom.comap_map_of_injective e.bijective.injective]

variable {A : AC} [A.Tensor] {K : Type} [Group K] [MeasurableSpace K]
variable {a : Anchor A K} {B C : A.Bundle}
variable {b : Vertex a B} {c : Vertex a C}

private def shuffle (B C P : A.Bundle) :
    ((B ⊗ᵦ C) ⊗ᵦ P) ≅ᵦ ((B ⊗ᵦ P) ⊗ᵦ C) :=
  (B.assoc C P).trans (((Bundle.Iso.refl B).tens (C.braid P)).trans (B.assoc P C).symm)

private theorem shuffle_fiber (B C P : A.Bundle) :
    (shuffle B C P).fiber =
      (B.fiber.assoc C.fiber P.fiber).trans (((Obj.Iso.refl B.fiber).tens
        (C.fiber.braid P.fiber)).trans (B.fiber.assoc P.fiber C.fiber).symm) := rfl

open Slot in
private theorem shuffle_cut (B C P : A.Bundle) (U : (B ⊗ᵦ P).Cut) :
    (shuffle B C P).fiber.hom.map (U.edge13 C.fiber) = U ⊗ₛ ⊤ := by
  rw [← edge13_cut, ← iso_cut, ← comp_cut]
  have h : (iso (shuffle B C P).fiber).comp (edge13 B.fiber C.fiber P.fiber) =
      left _ C.fiber := by
    apply ext_lr <;> rw [shuffle_fiber] <;> simp [Bundle.tens_fiber]
  rw [h, left_cut]

omit [Group K] in
private theorem pad_left_label (x : Label (B ⊗ᵦ C).Cut K) (P : A.Bundle) :
    ((Slot.left B.fiber P.fiber).tens (Slot.id C.fiber)).label x =
      (x.left P.fiber).iso (shuffle B C P).fiber := by
  rw [← Slot.left_label, ← Slot.iso_label, ← Slot.comp_label]
  congr 1
  rw [shuffle_fiber]
  apply Slot.ext_lr <;> simp [Bundle.tens_fiber]

omit [Group K] in
private theorem pad_left_integral {x : Label (B ⊗ᵦ C).Cut K}
    (h : x.Integral (B ⊗ᵦ C)) (P : A.Bundle) :
    (((Slot.left B.fiber P.fiber).tens (Slot.id C.fiber)).label x).Integral
      ((B ⊗ᵦ P) ⊗ᵦ C) := by
  rw [pad_left_label]
  exact (h.left P).iso (shuffle B C P)

section
variable [StandardBorelSpace K] [MeasurableMul₂ K]

private def pad (b : Vertex a B) (P : A.Bundle) : Vertex a (B ⊗ᵦ P) where
  label := ((Slot.left B.fiber P.fiber).tens (Slot.id _)).label b.label
  integral := pad_left_integral b.integral P
  triangle := by
    have h := b.triangle.slot (Slot.left B.fiber P.fiber) (Slot.id _) (Slot.id _)
    rw [Slot.tens_id_id, Slot.id_label] at h
    exact h

namespace Edge
variable (e : Edge b c)

private def left (P : A.Bundle) : Edge (pad b P) c where
  label := ((Slot.left B.fiber P.fiber).tens (Slot.id _)).label e.label
  integral := pad_left_integral e.integral P
  triangle := by
    have h := e.triangle.slot (Slot.left B.fiber P.fiber) (Slot.id _) (Slot.id _)
    rw [Slot.tens_id_id, Slot.id_label] at h
    exact h

private def right (Q : A.Bundle) : Edge b (pad c Q) where
  label := ((Slot.id _).tens (Slot.left C.fiber Q.fiber)).label e.label
  integral := by
    rw [Slot.id_tens_left_label]
    exact (e.integral.left Q).iso (B.assoc C Q)
  triangle := by
    have h := e.triangle.slot (Slot.id _) (Slot.left C.fiber Q.fiber) (Slot.id _)
    rw [Slot.tens_id_id, Slot.id_label] at h
    exact h

private theorem left_label (P : A.Bundle) :
    (e.left P).label = (e.label.left P.fiber).iso (shuffle B C P).fiber :=
  pad_left_label ..

private theorem right_label (Q : A.Bundle) :
    (e.right Q).label = (e.label.left Q.fiber).iso (B.fiber.assoc C.fiber Q.fiber) :=
  Slot.id_tens_left_label ..

private theorem both_label (P Q : A.Bundle) :
    ((e.left P).right Q).label =
      (e.label.left (P.fiber ⊗ₒ Q.fiber)).iso (B.fiber.interchange C.fiber P.fiber Q.fiber) := by
  dsimp only [right, left]
  rw [← Slot.comp_label, ← Slot.tens_comp, Slot.id_comp, Slot.comp_id,
    Slot.left_tens_left_label]

private theorem both_mass (P Q : A.Bundle) :
    ((e.left P).right Q).label.mass = ENNReal.ofReal (P.rank * Q.rank) • e.label.mass := by
  rw [both_label, Label.mass_iso, Label.mass_left, ← P.rank_tens Q]
  rfl

private theorem inflate (P Q : A.Bundle) :
    ∃ d : Vertex a (B ⊗ᵦ P), ∃ j : Vertex a (C ⊗ᵦ Q), ∃ z : Edge d j,
      z.label.mass = ENNReal.ofReal (P.rank * Q.rank) • e.label.mass :=
  ⟨_,_,_, e.both_mass P Q⟩

end Edge
end

variable [TopologicalSpace K] [CompactSpace K] [PolishSpace K] [BorelSpace K]
variable [MeasurableMul₂ K] [MeasurableInv K]

namespace Edge.Wins
variable {s : ℝ} {e : Edge b c} (h : e.Wins s) {P Q : A.Bundle}
variable {U : (B ⊗ᵦ P).Cut} {V : (C ⊗ᵦ Q).Cut}

include h

omit [MeasurableInv K] in
private theorem inv_left (hU : (e.label.left P.fiber).Preserves (U.edge13 C.fiber)) :
    (pad b P).Invariant U := by
  apply (e.left P).invariant_left (by rw [h.rankC]; norm_num)
  rw [e.left_label, ← shuffle_cut]
  exact hU.iso _

private theorem inv_right (hV : (e.label.left Q.fiber).Preserves (V.edge23 B.fiber)) :
    (pad c Q).Invariant V := by
  apply (e.right Q).invariant_right (by rw [h.rankB]; norm_num)
  rw [e.right_label]
  simpa [Obj.Cut.edge23] using hV.iso (B.fiber.assoc C.fiber Q.fiber)

private theorem scale_left
    (hU : (e.label.left P.fiber).Preserves (U.edge13 C.fiber))
    (r : (B ⊗ᵦ P).Good U) (t : Set K) :
    len (U.edge13 C.fiber ⊓ (e.label.left P.fiber).ev t) = len (e.label.ev t) * len U := by
  have hp : Proportional (e.left P).label.mass e.label.mass :=
    ⟨ENNReal.ofReal P.fiber.vol, by rw [e.left_label, Label.mass_iso, Label.mass_left]⟩
  have g := h.rectangle (e.left P) hp (h.inv_left hU) c.invariant_top r C.good_top t
  rw [show len (⊤ : C.Cut) = 1 from h.rankC, mul_one,
    ← shuffle_cut, e.left_label, Label.ev_iso, len_pair] at g
  exact g

private theorem scale_right
    (hV : (e.label.left Q.fiber).Preserves (V.edge23 B.fiber))
    (r : (C ⊗ᵦ Q).Good V) (t : Set K) :
    len (V.edge23 B.fiber ⊓ (e.label.left Q.fiber).ev t) = len (e.label.ev t) * len V := by
  have hp : Proportional (e.right Q).label.mass e.label.mass :=
    ⟨ENNReal.ofReal Q.fiber.vol, by rw [e.right_label, Label.mass_iso, Label.mass_left]⟩
  have g := h.rectangle (e.right Q) hp b.invariant_top (h.inv_right hV) B.good_top r t
  have hv : (B.fiber.assoc C.fiber Q.fiber).hom.map (V.edge23 B.fiber) = ⊤ ⊗ₛ V := by
    simp [Obj.Cut.edge23]
  rw [show len (⊤ : B.Cut) = 1 from h.rankB, one_mul,
    ← hv, e.right_label, Label.ev_iso, len_pair] at g
  exact g

private theorem scale_rect
    (hU : (e.label.left P.fiber).Preserves (U.edge13 C.fiber))
    (hV : (e.label.left Q.fiber).Preserves (V.edge23 B.fiber))
    (r : (B ⊗ᵦ P).Good U) (r' : (C ⊗ᵦ Q).Good V) (t : Set K) :
    len ((U ⊗ₛ V) ⊓ (B.fiber.interchange C.fiber P.fiber Q.fiber).hom.map
      ((e.label.left (P.fiber ⊗ₒ Q.fiber)).ev t)) =
      len (e.label.ev t) * (len U * len V) := by
  have g := h.rectangle ((e.left P).right Q) ⟨_,e.both_mass P Q⟩
    (h.inv_left hU) (h.inv_right hV) r r' t
  rw [both_label, Label.ev_iso] at g
  exact g

end Edge.Wins

end OAI.NumberTheory.BSD.C06.Split

/-!
# Slope concentration of trial vertices

Given a trial with positive surplus, we can make both vertices
nearly neutral, of rank one, with surplus still positive.

This is done by binary slicing and energy subadditivity
in each vertex in turn, then padding to normalize.
-/

namespace OAI.NumberTheory.BSD.C06.Split
open ShaFiniteness Stage AC HeckeWeil.AR MeasureTheory Set Filter

variable {A : AC} [A.Tensor] {K : Type} [Group K] [MeasurableSpace K]
variable {a : Anchor A K} {B C : A.Bundle}
variable {b : Vertex a B} {c : Vertex a C}

public structure Centered (B : A.Bundle) (ε : ℝ) : Prop where
  rank : B.rank = 1
  lower : B.SlopesGE 0
  upper : B.SlopesLE ε

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable [PolishSpace K] [BorelSpace K]

section
variable {s : ℝ}

omit [A.Tensor] [Group K] [IsTopologicalGroup K] in
/-- Generic trimming, used with either varying vertex. -/
private theorem trim
    (P : (B : A.Bundle) → Measure K → Prop)
    (c : ℝ) (hc : 0 < c)
    (hf : ∀ B μ, P B μ → IsFiniteMeasure μ)
    (hm : ∀ B μ, P B μ → μ.real univ = c * B.rank)
    (hs : ∀ B μ, P B μ → ∀ t : ℝ, ∃ ν ξ,
      P (B.sub (B.strict t) (B.good_strict t)) ν ∧
      P (B.quot (B.strict t) (B.good_strict t)) ξ ∧ ν + ξ = μ)
    {μ : Measure K} (hx : P B μ) (hp : 0 < surplus s μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B' ν t, P B' ν ∧ 0 < surplus s ν ∧ B'.SlopesGE t ∧ B'.SlopesLE (t + ε) := by
  let X := Σ B, {μ // P B μ}
  have hbd (x : X) : surplus s x.2.val ≤ (2 + |s|) * c * x.1.law.μ.real univ := by
    have := hf _ _ x.2.property
    refine (surplus_le ..).trans_eq ?_
    rw [hm _ _ x.2.property, mul_assoc]
    rw [show x.1.law.μ.real univ = x.1.rank from x.1.mass_law]
  refine Exists.elim (narrow (X := X) _ _ ((2 + |s|) * c) (by positivity)
    hbd ?_ ⟨B, μ, hx⟩ hp hε) ?_
  swap
  · rintro ⟨D,ν,hν⟩ ⟨t,hp',ht⟩
    exact ⟨D,ν,t,hν,hp', D.lower_law.mp (ht.mono fun _ h => h.1),
      D.upper_law.mp (ht.mono fun _ h => h.2)⟩
  · rintro ⟨E,σ,hσ⟩ _ r
    obtain ⟨ν,ξ,hν,hξ,rfl⟩ := hs E σ hσ r
    have := hf _ _ hν
    have := hf _ _ hξ
    refine ⟨⟨_,ξ,hξ⟩, ⟨_,ν,hν⟩, (surplus_add_le s ν ξ).trans_eq (add_comm ..), ?_⟩
    dsimp only
    rw [E.law_sub, E.law_quot, Bundle.strict, E.closed_D.lawOn_strict,
      E.closed_D.lawBetween_strict_right, Law.μ_restrict, Law.μ_restrict]
    exact ⟨Measure.restrict_le_self, Measure.restrict_le_self, ae_restrict_mem measurableSet_Iic,
      (ae_restrict_mem measurableSet_Ioi).mono fun _ h => le_of_lt h⟩

omit [IsTopologicalGroup K] [BorelSpace K] in
private theorem ranks (e : Edge b c) (hp : 0 < surplus s e.label.mass) :
    0 < B.rank ∧ 0 < C.rank := by
  have h := mass_pos hp
  rw [e.total] at h
  exact ⟨pos_of_mul_pos_left h C.rank_nonneg, pos_of_mul_pos_right h B.rank_nonneg⟩

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [PolishSpace K] [BorelSpace K] in
private theorem inv_prefix [A.Conv] (b : Vertex a B) (t : ℝ) :
    b.Invariant (B.strict t) := by
  have ha : (B ⊗ᵦ a.X).strict t = B.strict t ⊗ₛ ⊤ := by
    simpa only [sub_zero] using Bundle.Semistable.strict_tens_right a.neutral B t
  rw [Vertex.Invariant, ← ha]
  exact Label.preserves_iff_proj.mpr fun s _ => (b.integral.proj s).map_strict_le t

variable [A.Conv] {ε : ℝ}

private theorem trim_left (e : Edge b c) (hp : 0 < surplus s e.label.mass) (hε : 0 < ε) :
    ∃ D, ∃ d : Vertex a D, ∃ x : Edge d c, ∃ t,
      0 < surplus s x.label.mass ∧ D.SlopesGE t ∧ D.SlopesLE (t + ε) := by
  refine Exists.elim (trim
    (fun D μ => ∃ d : Vertex a D, ∃ x : Edge d c, μ = x.label.mass)
    C.rank (ranks e hp).2 ?_ ?_ ?_ ⟨b,e,rfl⟩ hp hε) ?_
  · rintro D _ ⟨d,x,rfl⟩; infer_instance
  · rintro D _ ⟨d,x,rfl⟩; exact x.total.trans (mul_comm ..)
  · rintro D _ ⟨d,x,rfl⟩ t
    obtain ⟨_,_,y,z,_,h⟩ := x.sliceLeft (inv_prefix d t) (D.good_strict t)
    exact ⟨_,_,⟨_,y,rfl⟩,⟨_,z,rfl⟩,h⟩
  · rintro D ⟨_,t,⟨d,x,rfl⟩,h⟩
    exact ⟨_,_,_,_,h⟩

private theorem trim_right (e : Edge b c) (hp : 0 < surplus s e.label.mass) (hε : 0 < ε) :
    ∃ D, ∃ d : Vertex a D, ∃ x : Edge b d, ∃ t,
      0 < surplus s x.label.mass ∧ D.SlopesGE t ∧ D.SlopesLE (t + ε) := by
  refine Exists.elim (trim
    (fun D μ => ∃ d : Vertex a D, ∃ x : Edge b d, μ = x.label.mass)
    B.rank (ranks e hp).1 ?_ ?_ ?_ ⟨c,e,rfl⟩ hp hε) ?_
  · rintro D _ ⟨d,x,rfl⟩; infer_instance
  · rintro D _ ⟨d,x,rfl⟩; exact x.total
  · rintro D _ ⟨d,x,rfl⟩ t
    obtain ⟨_,_,y,z,_,h⟩ := x.sliceRight (inv_prefix d t) (D.good_strict t)
    exact ⟨_,_,⟨_,y,rfl⟩,⟨_,z,rfl⟩,h⟩
  · rintro D ⟨_,t,⟨d,x,rfl⟩,h⟩
    exact ⟨_,_,_,_,h⟩

end

variable {S : Site} {s ε : ℝ}

private theorem spectator {D : S.A.Bundle} (h : 0 < D.rank) {t : ℝ}
    (hl : D.SlopesGE t) (hu : D.SlopesLE (t + ε)) :
    ∃ P : S.A.Bundle, 0 < P.rank ∧ Centered (D ⊗ᵦ P) ε := by
  let r := S.A.scaler D.rank h
  obtain ⟨Q,hQ,hQ'⟩ := S.shifts (-t)
  have hs : (r.V ⊗ᵦ Q).Semistable (-t) := by
    simpa only [zero_add] using Bundle.Semistable.tens_add r.neutral_V hQ'
  refine ⟨r.V ⊗ᵦ Q, ?_, ⟨?_,?_,?_⟩⟩
  · rw [Bundle.rank_tens, r.rank_V, hQ]; positivity
  · rw [Bundle.rank_tens, Bundle.rank_tens, r.rank_V, hQ, mul_one, mul_inv_cancel₀ h.ne']
  · simpa using hl.tens hs.slopesGE
  · simpa using hu.tens hs.slopesLE

variable {a : Anchor S.A K} {B C : S.A.Bundle} {b : Vertex a B} {c : Vertex a C}

public theorem Edge.center (e : Edge b c) (hp : 0 < surplus s e.label.mass) (hε : 0 < ε) :
    ∃ D E, ∃ d : Vertex a D, ∃ j : Vertex a E, ∃ x : Edge d j,
      0 < surplus s x.label.mass ∧ Centered D ε ∧ Centered E ε := by
  obtain ⟨D,d,x,_,hx,hD,hD'⟩ := trim_left e hp hε
  obtain ⟨E,j,y,_,hy,hE,hE'⟩ := trim_right x hx hε
  obtain ⟨P,hP,hP'⟩ := spectator (ranks y hy).1 hD hD'
  obtain ⟨Q,hQ,hQ'⟩ := spectator (ranks y hy).2 hE hE'
  obtain ⟨_,_,z,hz⟩ := y.inflate P Q
  refine ⟨_,_,_,_,z,?_,hP',hQ'⟩
  rw [hz, surplus_smul, ENNReal.toReal_ofReal (by positivity)]
  exact mul_pos (mul_pos hP hQ) hy

open scoped Topology

private theorem law_one {ι : Type*} {F : Filter ι} {L : ι → Law} {r : ι → ℝ}
    (hm : ∀ i, (L i).mass = 1)
    (hl : ∀ i, (L i).Lower 0) (hu : ∀ i, (L i).Upper (r i))
    (hr : Tendsto r F (𝓝 0)) : Tendsto L F (𝓝 1) := by
  have h : Tendsto (fun i => (L i).mean) F (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun i => by simpa using (hl i).le_mean) (fun i => by simpa [hm] using (hu i).mean_le)
  refine Law.tendsto_iff.mpr ⟨by simp [hm, tendsto_const_nhds], by simpa using h, fun s => ?_⟩
  rw [Law.call_one]
  rcases le_or_gt s 0 with hs | hs
  · rw [max_eq_left (neg_nonneg.mpr hs), ← zero_sub]
    refine (h.sub_const s).congr fun i => ?_
    simpa only [(hl i).put hs, sub_zero, hm, mul_one] using ((L i).call_sub_put s).symm
  · rw [max_eq_right (neg_nonpos.mpr hs.le)]
    exact tendsto_const_nhds.congr' ((hr.eventually (gt_mem_nhds hs)).mono fun i hi =>
      ((hu i).call hi.le).symm)

public theorem tendsto_centered {ι : Type*} {F : Filter ι} {D : ι → AC}
    {X : ∀ i, (D i).Bundle} {r : ι → ℝ}
    (h : ∀ i, Centered (X i) (r i)) (hr : Tendsto r F (𝓝 0)) :
    Tendsto (fun i => (X i).law) F (𝓝 1) :=
  law_one (fun i => (X i).mass_law.trans (h i).rank)
    (fun i => (X i).lower_law.mpr (h i).lower)
    (fun i => (X i).upper_law.mpr (h i).upper) hr

end OAI.NumberTheory.BSD.C06.Split

/-!
# Hitting a support point

Given a winning edge, produce splitting after extension, via the
matching theorem (see Match).

## Convergence of mismatch

A compact-group conditioning argument for triangle labels. After conditioning on
the edge label lying near a chosen point in its support, if both marginal laws are
unchanged, then events for one label match events for the second (rotated) label on
the conditioning piece. More precisely, the normalized mismatch tends to zero for
each measurable set. We need no continuity-set assumption: inner regularity of
the two marginals suffices.
-/

open Filter Set MeasureTheory TopologicalSpace
open scoped Topology ENNReal

namespace OAI.NumberTheory.BSD.C06.Split

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MetrizableSpace G]
  [MeasurableSpace G] [BorelSpace G]

private theorem choose_basis (μ : Measure G) [IsFiniteMeasure μ] (h : μ ≠ 0) :
    ∃ (g : G) (s : ℕ → Set G),
      (𝓝 g).HasAntitoneBasis s ∧ (∀ n, MeasurableSet (s n)) ∧ (∀ n, 0 < μ.real (s n)) := by
  obtain ⟨g,hg⟩ := Measure.nonempty_support h
  obtain ⟨s,hs,b⟩ := (nhds_basis_opens g).exists_antitone_subbasis
  refine ⟨g,s,b,fun n => (hs n).2.measurableSet, fun n => ?_⟩
  exact ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hg _ (b.mem n)).ne'
    (measure_ne_top _ _)

variable [Group G] [IsTopologicalGroup G]

private abbrev cylinder (s : ℕ → Set G) (n : ℕ) (t : Set G) : Set (G × G) :=
  Prod.fst ⁻¹' s n ∩ Prod.snd ⁻¹' t

private abbrev diag (s : ℕ → Set G) (n : ℕ) (t : Set G) : Set (G × G) :=
  Prod.fst ⁻¹' s n ∩ (fun p => p.1 * p.2) ⁻¹' t

private theorem one_sided
    {g : G} {s : ℕ → Set G} (hs : (𝓝 g).HasAntitoneBasis s)
    (μ : Measure (G × G)) [IsFiniteMeasure μ]
    {p : ℕ → ℝ} (hp : ∀ n, 0 < p n)
    (ν σ : Measure G) [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (hν : ∀ n t, MeasurableSet t → μ.real (cylinder s n t) = p n * ν.real t)
    (hσ : ∀ n t, MeasurableSet t → μ.real (diag s n t) = p n * σ.real t)
    {r t : Set G} (hr : MeasurableSet r) (ht : MeasurableSet t) (hd : ∀ b ∈ t, g * b ∉ r) :
    Tendsto (fun n => μ.real (diag s n r ∩ cylinder s n t) / p n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall (fun n =>
    ha.trans_le (div_nonneg measureReal_nonneg (hp n).le)), fun ε hε => ?_⟩
  have hδ := (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨A,hAr,hA,hA'⟩ := hr.exists_isCompact_sdiff_lt (measure_ne_top σ _) hδ
  obtain ⟨B,hBt,hB,hB'⟩ := ht.exists_isCompact_sdiff_lt (measure_ne_top ν _) hδ
  let f (p : G × G) := p.1 * p.2⁻¹
  have hg : g ∉ f '' (A ×ˢ B) := by
    rintro ⟨⟨z,y⟩,⟨hz,hy⟩,he⟩
    apply hd y (hBt hy)
    rw [← he]
    simpa [f] using hAr hz
  have hne : (f '' (A ×ˢ B))ᶜ ∈ 𝓝 g :=
    ((hA.prod hB).image (continuous_fst.mul continuous_snd.inv)).isClosed.isOpen_compl.mem_nhds hg
  filter_upwards [hs.eventually_subset hne] with n hn
  have hsub : diag s n r ∩ cylinder s n t ⊆ diag s n (r \ A) ∪ cylinder s n (t \ B) := by
    rintro ⟨x,y⟩ ⟨⟨hx,hr⟩,_,ht⟩
    by_cases ha : x * y ∈ A
    · right
      refine ⟨hx,ht,fun hb => hn hx ⟨(x*y,y),⟨ha,hb⟩,?_⟩⟩
      simp [f]
    · exact Or.inl ⟨hx,hr,ha⟩
  rw [div_lt_iff₀ (hp n), mul_comm]
  refine (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt ?_)
  rw [hσ n _ (hr.diff hA.measurableSet), hν n _ (ht.diff hB.measurableSet),
    ← mul_add, mul_lt_mul_iff_right₀ (hp n)]
  exact lt_of_lt_of_eq (add_lt_add (ENNReal.toReal_lt_of_lt_ofReal hA')
    (ENNReal.toReal_lt_of_lt_ofReal hB')) (add_halves _)

private theorem mismatch
    {g : G} {s : ℕ → Set G} (hs : (𝓝 g).HasAntitoneBasis s)
    (μ : Measure (G × G)) [IsFiniteMeasure μ]
    {p : ℕ → ℝ} (hp : ∀ n, 0 < p n)
    (ν σ : Measure G) [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (hν : ∀ n t, MeasurableSet t → μ.real (cylinder s n t) = p n * ν.real t)
    (hσ : ∀ n t, MeasurableSet t → μ.real (diag s n t) = p n * σ.real t)
    {r : Set G} (hr : MeasurableSet r) :
    Tendsto (fun n =>
      μ.real (symmDiff (diag s n r) (cylinder s n ((g * ·) ⁻¹' r))) / p n)
      atTop (𝓝 0) := by
  let t := (g * ·) ⁻¹' r
  have ht : MeasurableSet t := hr.preimage (continuous_const.mul continuous_id').measurable
  have h₁ := one_sided hs μ hp ν σ hν hσ hr ht.compl (fun _ h => h)
  have h₂ := one_sided hs μ hp ν σ hν hσ hr.compl ht (fun _ h h' => h' h)
  have h := h₁.add h₂
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => div_nonneg measureReal_nonneg (hp n).le) fun n => ?_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (hp n).le
  refine le_trans ?_ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  rintro z (⟨⟨a,b⟩,c⟩|⟨⟨a,b⟩,c⟩)
  · exact Or.inl ⟨⟨a,b⟩,a,fun d => c ⟨a,d⟩⟩
  · exact Or.inr ⟨⟨a,fun d => c ⟨a,d⟩⟩,a,b⟩

open HeckeWeil.AR

private theorem tendsto_mismatch
    {L : Type*} [RankLat L] {x y z : Label L G}
    (j : Label L (G × G))
    (hx : j.map Prod.fst = x) (hy : j.map Prod.snd = y)
    (hz : j.map (fun p => p.1 * p.2) = z)
    {g : G} {s : ℕ → Set G} (hs : (𝓝 g).HasAntitoneBasis s)
    (ms : ∀ n, MeasurableSet (s n))
    {p : ℕ → ℝ} (hp : ∀ n, 0 < p n)
    (ey : ∀ n t, MeasurableSet t → len (y.ev t ⊓ x.ev (s n)) = p n * len (y.ev t))
    (ez : ∀ n t, MeasurableSet t → len (z.ev t ⊓ x.ev (s n)) = p n * len (z.ev t))
    {r : Set G} (hr : MeasurableSet r) :
    Tendsto (fun n =>
      dist (z.ev r ⊓ x.ev (s n)) (y.ev ((g * ·) ⁻¹' r) ⊓ x.ev (s n)) / p n)
      atTop (𝓝 0) := by
  have mm : Measurable (fun p : G × G => p.1 * p.2) :=
    (continuous_fst.mul continuous_snd).measurable
  have yd (n : ℕ) (t : Set G) (ht : MeasurableSet t) :
      j.ev (cylinder s n t) = y.ev t ⊓ x.ev (s n) := by
    rw [← hx, ← hy, j.ev_map measurable_fst (ms n), j.ev_map measurable_snd ht]
    rw [inf_comm]
    exact j.ev_inter (ht.preimage measurable_snd)
  have zd (n : ℕ) (t : Set G) (ht : MeasurableSet t) :
      j.ev (diag s n t) = z.ev t ⊓ x.ev (s n) := by
    rw [← hx, ← hz, j.ev_map measurable_fst (ms n), j.ev_map mm ht, inf_comm]
    exact j.ev_inter (ht.preimage mm)
  have hν (n : ℕ) (t : Set G) (ht : MeasurableSet t) :
      j.mass.real (cylinder s n t) = p n * y.mass.real t := by
    rw [← Label.len_ev, yd n t ht, ey n t ht, Label.len_ev]
  have hσ (n : ℕ) (t : Set G) (ht : MeasurableSet t) :
      j.mass.real (diag s n t) = p n * z.mass.real t := by
    rw [← Label.len_ev, zd n t ht, ez n t ht, Label.len_ev]
  have ht : MeasurableSet ((g * ·) ⁻¹' r) :=
    hr.preimage (continuous_const.mul continuous_id').measurable
  have h := mismatch hs j.mass hp y.mass z.mass hν hσ hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => div_nonneg dist_nonneg (hp n).le) fun n => ?_
  rw [← zd n r hr, ← yd n _ ht]
  exact div_le_div_of_nonneg_right (j.dist_ev_le _ _) (hp n).le

end OAI.NumberTheory.BSD.C06.Split

/-! ## Matching -/

namespace OAI.NumberTheory.BSD.C06.Split
open ShaFiniteness Stage AC HeckeWeil.AR MeasureTheory Set Filter

variable {A : AC} [A.Tensor] {K : Type} [Group K] [MeasurableSpace K]
variable {a : Anchor A K} {B C : A.Bundle}
variable {b : Vertex a B} {c : Vertex a C}
open Match

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable [PolishSpace K] [BorelSpace K]

variable {s : ℝ} {e : Edge b c}

private structure Basis (e : Edge b c) (s : ℝ) where
  wins : e.Wins s
  g : K
  t : ℕ → Set K
  basis : (𝓝 g).HasAntitoneBasis t
  meas : ∀ n, MeasurableSet (t n)
  pos : ∀ n, 0 < e.label.mass.real (t n)

variable (p : Basis e s)

@[implicit_reducible] private def pair : Pair A where
  b := B
  c := C
  neutral_b := p.wins.neutralB
  neutral_c := p.wins.neutralC
  rank_b := p.wins.rankB
  rank_c := p.wins.rankC
  pool := range e.label.cell
  integral := by rintro _ ⟨_, rfl⟩; exact e.integral _
  e n := e.label.cell (p.t n)
  mem_pool n := ⟨_, rfl⟩
  pos n := by rw [Label.yes_cell, Label.len_ev]; exact p.pos n

omit [BorelSpace K] [IsTopologicalGroup K] in
private theorem mask (X : A.Bundle) (n : ℕ) :
    (pair p).mask X n = (e.label.left X.fiber).ev (p.t n) := by
  rw [Label.ev_left]
  rfl

omit [BorelSpace K] [IsTopologicalGroup K] in
private theorem scale (n : ℕ) :
    (pair p).zoom.scale n = len (e.label.ev (p.t n)) := rfl

omit [BorelSpace K] [IsTopologicalGroup K] in
private theorem inv (X : A.Bundle) (U : ((pair p).d ⊗ᵦ X).Cut) :
    (pair p).Inv X U ↔ (e.label.left X.fiber).Preserves U := by
  constructor
  · intro h t
    rw [Label.cell_left]
    exact h _ ⟨_,rfl⟩
  · rintro h _ ⟨t,rfl⟩
    simpa only [Label.cell_left] using! h t

private theorem scales : (pair p).Scales where
  sideB X U h r n := by
    rw [Pair.compress, mask, scale]
    exact p.wins.scale_left ((inv ..).mp h) r (p.t n)
  sideC X V h r n := by
    rw [Pair.compress, mask, scale]
    exact p.wins.scale_right ((inv ..).mp h) r (p.t n)
  rect X Y U V h h' r r' n := by
    rw [Pair.rectMask, mask, scale]
    exact p.wins.scale_rect ((inv ..).mp h) ((inv ..).mp h') r r' (p.t n)

private theorem matched {r : Set K} (hr : MeasurableSet r) :
    (pair p).Matched a.X (b.label.ev r) := by
  have tri := e.triangle.mulRel
  have hb (u) : (pair p).InvB a.X (b.label.ev u) := by
    apply (inv ..).mpr
    simpa only [Label.ev_edge13] using! tri.comm_left.preserves u
  have hc (u) : (pair p).InvC a.X (c.label.ev u) := by
    apply (inv ..).mpr
    simpa only [Label.ev_edge23] using! tri.comm.preserves u
  refine ⟨c.label.ev ((p.g * ·) ⁻¹' r), hb _, hc _, ?_⟩
  unfold Zoom.Near Zoom.Tiny
  have hy (n : ℕ) (u : Set K) (_ : MeasurableSet u) :
      len ((c.label.edge23 B.fiber).ev u ⊓ (e.label.left a.X.fiber).ev (p.t n)) =
        (pair p).zoom.scale n * len ((c.label.edge23 B.fiber).ev u) := by
    rw [Label.len_ev, Label.mass_edge23, show B.fiber.vol = 1 from p.wins.rankB,
      ENNReal.ofReal_one, one_smul, ← Label.len_ev, Label.ev_edge23, ← mask]
    exact (scales p).sideC a.X _ (hc _) (c.integral.good _) n
  have hz (n : ℕ) (u : Set K) (_ : MeasurableSet u) :
      len ((b.label.edge13 C.fiber).ev u ⊓ (e.label.left a.X.fiber).ev (p.t n)) =
        (pair p).zoom.scale n * len ((b.label.edge13 C.fiber).ev u) := by
    rw [Label.len_ev, Label.mass_edge13, show C.fiber.vol = 1 from p.wins.rankC,
      ENNReal.ofReal_one, one_smul, ← Label.len_ev, Label.ev_edge13, ← mask]
    exact (scales p).sideB a.X _ (hb _) (b.integral.good _) n
  simpa only [Pair.compress, mask, Label.ev_edge23, Label.ev_edge13] using!
    tendsto_mismatch _ tri.comm.has_fst.map_eq tri.comm.has_snd.map_eq tri.eq.symm
      p.basis p.meas (pair p).zoom.pos hy hz hr

/-! ## Splitting via reflection -/

private theorem split {D : AC} [D.Tensor] {F : Strong A D}
    (r : (pair p).Reflection F.toMap) :
    ∃ x : Label (F.bundle a.X).Cut K,
      x.Integral (F.bundle a.X) ∧
      ((F.G.root a.X.fiber).tens (F.G.root a.X.fiber)).relLabel a.label x.coboundary := by
  let := r.R.faithful_of_vol
  have hex : ∃ x, (r.see a.X).relLabel x b.label :=
    AddFun.Link.exists_relLabel fun _ hu => (r.mem_range ..).mpr (matched p hu)
  obtain ⟨x,hx⟩ := hex
  refine ⟨x, ?_, ?_⟩
  · exact (Label.relLabel_integral_iff_of_deg _ (r.deg_see a.X) hx).mp b.integral
  · let l := (F.G.root a.X.fiber).tens (F.G.root a.X.fiber)
    have left : (r.pair a.X a.X).relLabel (x.left _) (b.label.edge12 _) := by
      refine .of_ev fun t _ => ?_
      rw [AddFun.Link.relCut, Label.ev_left, Label.ev_edge12, r.left_pair, (hx.ev t).eq]
    have old : (r.pair a.X a.X).relLabel (l.label a.label) (a.label.edge23 B.fiber) := by
      refine .of_ev fun t _ => ?_
      rw [AddFun.Link.relCut, ← ((l.rel_label _).ev t).eq, Label.ev_edge23]
      exact r.old_pair ..
    have right : (r.pair a.X a.X).relLabel (x.right _) (b.label.edge13 _) := by
      refine .of_ev fun t _ => ?_
      rw [AddFun.Link.relCut, Label.ev_right, Label.ev_edge13, r.right_pair, (hx.ev t).eq]
    exact ((Label.coboundary_eq_iff _).mpr ((left.mulRel_iff old right).mp b.triangle)).symm

public theorem Edge.Wins.hit [Match.Api] {S : Site}
    {a : Anchor S.A K} {B C : S.A.Bundle} {b : Vertex a B} {c : Vertex a C}
    {e : Edge b c} (h : e.Wins s) :
    ∃ f : S.Ext, ∃ x : Label (f.F.bundle a.X).Cut K,
      x.Integral (f.F.bundle a.X) ∧
      ((f.F.G.root a.X.fiber).tens (f.F.G.root a.X.fiber)).relLabel a.label x.coboundary := by
  have hm : e.label.mass ≠ 0 := by
    intro k
    have := h.total
    rw [k] at this
    simp at this
  obtain ⟨g,t,hb,ht,hp⟩ := choose_basis e.label.mass hm
  let p : Basis e s := ⟨h,g,t,hb,ht,hp⟩
  obtain ⟨f,⟨r⟩⟩ := Match.Api.reflects S (pair p) (scales p)
  exact ⟨f, split p r⟩

end OAI.NumberTheory.BSD.C06.Split
