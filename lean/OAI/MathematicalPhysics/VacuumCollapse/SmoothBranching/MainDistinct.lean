module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Principal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.MainNewsUnique

/-!
# Disjointness

This uses intrinsic visibility in the two examples. A future-complete null
geodesic and its chronological past map along a local isometry; in particular
we have an isometry-invariant alternative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
public section

open Lor Set
open scoped ContDiff

variable {r : ℕ} {N N' : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N}
  {g' : Lor N'} {M' : Set N'} {σ' : V 3 → N'} {x : N} {f : N → N'}

lemma Visibility.seen (h : Visibility r N g M σ) (x) (hx : x ∈ M) : g.Seen M x := by
  obtain ⟨_, _, _, _, _, _, _, _, feat⟩ := h
  obtain ⟨_, cf, _, _, vis, -⟩ := feat.causal
  exact (cf.intrinsic x hx).mp (vis x hx)

variable [PathCalc]

lemma ThroughCreases.unseen (h : ThroughCreases N g M σ) : ∃ x ∈ M, ¬ g.Seen M x := by
  obtain ⟨_, _, _, _, _, feat⟩ := h
  obtain ⟨_, _, _, _, _, cf, _, _, ⟨T, _, ⟨x, hx⟩, sub, black⟩, -⟩ := feat.causal
  refine ⟨x, sub hx, fun hs => ?_⟩
  obtain ⟨q, hq, hc⟩ := (cf.intrinsic x (sub hx)).mpr hs
  exact black x hx q hq (hc.causal (cf.sky.frame.good.mono cf.sky.sub))

variable [GeoAPI]

lemma Lor.LocalIso.map_seen (hf : g.LocalIso g' 1 M M' f) (hg : g.Regular 2 M)
    (hg' : g'.Regular 2 M') (hx : g.Seen M x) : g'.Seen M' (f x) := by
  obtain ⟨p, h, hc, hn, hnul, ht⟩ := hx
  exact ⟨tangentMap N N' f p, hf.map_chron h, (hf.causal_iff h.right_mem).mpr hc,
    mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr (hf.det _ h.right_mem)) hn,
    (hf.bil h.right_mem _ _).trans hnul, fun _ htime => hf.lives hg hg' (ht htime)⟩

lemma Visibility.not_through (h : Visibility r N g M σ)
    (hmg : g.MG M σ) (hmg' : g'.MG M' σ')
    (hf : g.IsoEmb g' ∞ M M' f) (surj : SurjOn f M M') : ¬ ThroughCreases N' g' M' σ' := by
  intro hc
  obtain ⟨y, hy, notseen⟩ := hc.unseen
  obtain ⟨x, hx, rfl⟩ := surj hy
  exact notseen ((hf.toLocalIso.of_le (by decide)).map_seen hmg.toRegular.two
    hmg'.toRegular.two (h.seen x hx))

theorem distinctFamilies_of_api [Cau.DevAPI] : DistinctFamilies := by
  intro r _
  constructor
  · rintro d ⟨_, _, _, _, hmg, hdata, h⟩ ⟨_, _, _, _, hmg', hdata', h'⟩
    obtain ⟨_, _, hf, hf', _, _, _, inv⟩ := hmg.equiv hmg' (hdata.trans hdata'.symm)
    exact h.not_through hmg hmg' hf (fun _ hy => ⟨_, hf'.mapsTo hy, inv hy⟩) h'
  · rintro f ⟨_, _, _, _, hmg, ⟨_, _, hu, _⟩, h⟩ ⟨_, _, _, _, hmg', ⟨_, _, hu', _⟩, h'⟩
    obtain ⟨_, _, hf, hf', _, inv⟩ := hu.equiv hu'
    exact h.not_through hmg hmg' hf.1 (fun _ hy => ⟨_, hf'.1.mapsTo hy, inv hy⟩) h'

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
