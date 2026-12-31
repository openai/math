module

public import OAI.Analysis.AsymptoticField.Step
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.ChangeOfScale.DescendingCalculus
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.Analysis.AsymptoticField.StandardScale.Calculus

/-!
# Ordinary-scale calculus across Zooms; elementary functions

Local ordinary-scale functions always project, with matching jets (not just residues).
No restriction on the basepoint beyond `M` (`Rel.shadow_av`). Also convenience API for
ordinary-scale functions on limited points (`Twin`).
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace ChangeOfScale.Zoom

open Filter Set
open scoped Topology FastNormed FastCol
open FastAv

variable [Zoom]

/-! ## Elementary operations -/

section
variable {x : ↑z[𝓡]} {y : ↓z[𝓡]}

namespace Rel

theorem cpi : cpi ↡ cpi := ⟨_, ↑z[represents_cpi], ↓z[represents_cpi]⟩

theorem csin (h : x ↡ y) : csin x ↡ csin y := by
  obtain ⟨_, hx, hy⟩ := h
  exact ⟨_, ↑z[hx.csin], ↓z[hy.csin]⟩

theorem ccos (h : x ↡ y) : ccos x ↡ ccos y := by
  obtain ⟨_, hx, hy⟩ := h
  exact ⟨_, ↑z[hx.ccos], ↓z[hy.ccos]⟩

theorem cstep (h : x ↡ y) : cstep x ↡ cstep y := by
  obtain ⟨_, hx, hy⟩ := h
  exact ⟨_, ↑z[hx.cstep], ↓z[hy.cstep]⟩

theorem csqrt (h : x ↡ y) : csqrt x ↡ csqrt y := by
  obtain ⟨_, hx, hy⟩ := h
  exact ⟨_, ↑z[hx.csqrt], ↓z[hy.csqrt]⟩

theorem clog (h : x ↡ y) (hy : y ≠ 0) : clog x ↡ clog y := by
  have hx := h.ne_zero hy
  obtain ⟨_, u, v⟩ := h
  exact ⟨_, ↑z[u.clog hx], ↓z[v.clog hy]⟩

theorem cexp (h : x ↡ y) (hx : ↑z[ExpOK x]) (hy : ↓z[ExpOK y]) :
    cexp x ↡ cexp y := by
  obtain ⟨_, u, v⟩ := h
  exact ⟨_, ↑z[u.cexp hx], ↓z[v.cexp hy]⟩

theorem crpow (h : x ↡ y) (hy : y ≠ 0) (r : ℝ) : crpow x r ↡ crpow y r := by
  have hx := h.ne_zero hy
  obtain ⟨_, u, v⟩ := h
  exact ⟨_, ↑z[u.crpow hx r], ↓z[v.crpow hy r]⟩

theorem int (h : x ↡ y) (hx : ↑z[x ∈ cInt]) : ↓z[y ∈ cInt] := by
  obtain ⟨k, hx⟩ := hx
  exact ⟨k, h.descend hx⟩

end Rel

theorem lift_int (hy : ↓z[y ∈ cInt]) : ∃ x, ↑z[x ∈ cInt] ∧ x ↡ y := by
  obtain ⟨k, hy⟩ := hy
  obtain ⟨x, hx⟩ := lift_represents ↑z[𝓡] hy
  exact ⟨x, ⟨k, hx⟩, _, hx, hy⟩

theorem lift_clogN : ∃ x, ↑z[x ≤ clogN] ∧ x ↡ clogN := by
  obtain ⟨x, hx⟩ := lift_represents ↑z[𝓡] ↓z[represents_clogN]
  refine ⟨x, ↑z[hx.le represents_clogN] ?_, _, hx, ↓z[represents_clogN]⟩
  exact smaller.mono fun _ h => Real.log_le_log ↓z[Scale.pos _] h

end

/-! ## Limited points -/

variable {X X' E : Type} [Model X (fun _ => E)] [Model X' (fun _ => E)]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ↑z[𝓡] X] [↑z[MN X E]]
  [NormedAddCommGroup X'] [NormedSpace ↓z[𝓡] X'] [↓z[MN X' E]]
variable {x : X} {x' : X'}

/-- Limited, related pair (`↡ₐ`). -/
structure Both (x : X) (x' : X') : Prop where
  rel : x ↡ x'
  lim : ↑z[Limited x]

scoped macro:50 x:term:51 " ↡ₐ " y:term:51 : term => `(Both ↑z[$x] ↓z[$y])

variable (X) in
lemma both_raise (h : ↓z[Limited x']) : raise X x' ↡ₐ x' :=
  ⟨rel_raise _ _, (rel_raise X x').limited_iff.mpr h⟩

variable (X') in
lemma both_lower (h : ↑z[Limited x]) : x ↡ₐ lower X' x := ⟨(m_of_limited h).rel _, h⟩

namespace Both

lemma wee_lim (h : x ↡ₐ x') : ↓z[Limited x'] := h.rel.limited_iff.mp h.lim

lemma zero : (0 : X) ↡ₐ (0 : X') := ⟨.zero, ↑z[limited_zero]⟩

lemma one : (1 : 𝓡) ↡ₐ (1 : 𝓡) := ⟨.one, ↑z[limited_one]⟩

end Both

/-! ## Local projection -/

theorem Rel.roof_av (hx : x ↡ x') {U : Set X} (h : ↑z[U ∈ aNhd x]) :
    ∃ S : Set X', IsOpen S ∧ ↓z[S ∈ aNhd x'] ∧ Zoom.roof X S ⊆ U := by
  obtain ⟨r, hr, hu⟩ := ↑z[(aNhd_basis x).mem_iff.mp h]
  let := wee
  let B := {y | AsymptoticField.cmag (y - x') < AsymptoticField.fixed r}
  have hb : B ∈ aNhd x' := cmag_mem_aNhd x' hr
  refine ⟨_, (aopen_aInterior B).isOpen, aNhd_eventually hb, ?_⟩
  rintro y ⟨y', hy', hy⟩
  exact hu ((hy.sub hx).cmag.lt (Rel.fixed r) (show y' ∈ B from mem_of_aNhd hy'))

variable {Y Y' F : Type} [Model Y (fun _ => F)] [Model Y' (fun _ => F)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ↑z[𝓡] Y] [↑z[MN Y F]]
  [NormedAddCommGroup Y'] [NormedSpace ↓z[𝓡] Y'] [↓z[MN Y' F]]
variable {S : Set X'} {f : X → Y} {g : X' → Y'}

omit [↓z[MN X' E]] [↓z[MN Y' F]] [NormedAddCommGroup X']
  [NormedSpace ↓z[𝓡] X'] [NormedAddCommGroup Y'] [NormedSpace ↓z[𝓡] Y'] in
lemma Both.prod {z : Y} {z' : Y'} (hx : x ↡ₐ x') (hz : z ↡ₐ z') : (x, z) ↡ₐ (x', z') :=
  ⟨hx.rel.prod hz.rel, ↑z[hx.lim.prod hz.lim]⟩

theorem bounds_av (h : ↑z[AJet f x]) : Bounds f x :=
  bounds_vjet (r := 1) (a := 1) h one_ne_zero (by rw [inv_one]; exact .one) .one

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Locally, `AvRegAt` descends to shadow, with full jet compatibility. -/
theorem Rel.shadow_av (hx : x ↡ x') (h : ↑z[AvRegAt f x]) :
    ↓z[AvRegAt (shadow X' Y' f) x'] ∧ Match f (shadow X' Y' f) x x' := by
  obtain ⟨U, hu, hf, hj⟩ := h
  obtain ⟨V, ho, hv, hsub⟩ := hx.roof_av hu
  have hr := ↑z[hf.mono hsub]
  have hb (z) (hz : z ∈ Zoom.roof X V) := bounds_av (hj z (hsub hz))
  have hreg : MReg V f := ⟨ho, hr, hb⟩
  let := wee
  have := av_finite X'
  have hg := hreg.shadow_over (Y' := Y')
  have hr' := hg.reg hreg
  refine ⟨⟨V, hv, hr', ?_⟩, hg.matchAt ho hr hb hx (mem_of_aNhd hv)⟩
  intro y hy
  refine ⟨hr'.regAt (ho.mem_nhds hy), ?_⟩
  intro ws hw
  have hxy := rel_raise X y
  apply (hg.matchAt ho hr hb hxy hy (forall₂_raise ws)).limited_iff.mp
  refine ↑z[(hj _ (hsub (hxy.roof hy))).bound] _ ?_
  intro v hv
  obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hv
  exact (rel_raise X w).limited_iff.mpr (hw _ hw')

theorem Rel.av (hx : x ↡ x') (h : ↑z[AvRegAt f x])
    (hs : ↓z[S ∈ aNhd x']) (hg : Over S f g) :
    ↓z[AvRegAt g x'] ∧ Match f g x x' := by
  obtain ⟨ha, hm⟩ := hx.shadow_av (Y' := Y') h
  let := wee
  have he : g =ᶠ[aNhd x'] shadow X' Y' f :=
    mem_of_superset hs fun _ hy => (hg hy (rel_raise _ _)).lower_eq.symm
  exact ⟨ha.congr he, hm.congr .rfl (he.filter_mono (nhds_le_aNhd _))⟩

/-! ## Compatibility on the limited points -/

/-- Compatibility on limited points; ordinary-scale regularity upstairs (`↡ₜ`).
Regularity downstairs then follows. -/
structure Twin (f : X → Y) (g : X' → Y') : Prop where
  av : ↑z[AvReg f]
  eqn ⦃x : X⦄ ⦃x' : X'⦄ : Both x x' → f x ↡ g x'

scoped macro:50 x:term:51 " ↡ₜ " y:term:51 : term => `(Twin ↑z[$x] ↓z[$y])

namespace Twin

-- Uniform model hypotheses for convenience.

omit [↓z[MN X' E]] [↓z[MN Y' F]] [NormedAddCommGroup X'] [NormedSpace ↓z[𝓡] X']
  [↑z[MN Y F]] [NormedAddCommGroup Y'] [NormedSpace ↓z[𝓡] Y']
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedSpace ℝ F] in
lemma both (h : f ↡ₜ g) (hx : x ↡ₐ x') : f x ↡ₐ g x' :=
  ⟨h.eqn hx, ↑z[h.av.limited hx.lim]⟩

lemma compare (h : f ↡ₜ g) (hx : x ↡ₐ x') :
    ↓z[AvRegAt g x'] ∧ Match f g x x' :=
  hx.rel.av (h.av hx.lim) (S := ↓z[{x | Limited x}]) ↓z[hx.wee_lim.eventually]
    (fun _ _ hx hr => h.eqn ⟨hr, hr.limited_iff.mpr hx⟩)

lemma wee_av (h : f ↡ₜ g) : ↓z[AvReg g] :=
  fun _ hx => (h.compare (both_raise _ hx)).1

lemma jetNorm (h : f ↡ₜ g) (hx : x ↡ₐ x') : Match f g x x' := (h.compare hx).2

lemma shadow (h : ↑z[AvReg f]) : f ↡ₜ shadow X' Y' f :=
  ⟨h, fun _ _ hx => (hx.rel.shadow_av (h hx.lim)).2.value⟩

variable {Z Z' G : Type} [Model Z (fun _ => G)] [Model Z' (fun _ => G)]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup Z] [NormedSpace ↑z[𝓡] Z] [↑z[MN Z G]]
  [NormedAddCommGroup Z'] [NormedSpace ↓z[𝓡] Z'] [↓z[MN Z' G]]
variable {u : X × Y → Z} {v : X' × Y' → Z'}

omit [↓z[MN Z' G]] [↓z[MN X' E]] [↓z[MN Y' F]] [NormedAddCommGroup Z'] [NormedSpace ↓z[𝓡] Z']
  [NormedAddCommGroup X'] [NormedSpace ↓z[𝓡] X'] [NormedAddCommGroup Y'] [NormedSpace ↓z[𝓡] Y'] in
lemma sec (h : u ↡ₜ v) (hx : x ↡ₐ x') :
    (fun y => u (x, y)) ↡ₜ (fun y => v (x', y)) :=
  ⟨↑z[h.av.comp (.prod (.const hx.lim) .id)], fun _ _ hy => h.eqn (hx.prod hy)⟩

end Twin
end ChangeOfScale.Zoom

end

end OAI.Analysis.AsymptoticField
