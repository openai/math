module

public import OAI.CategoryTheory.Langlands.Skew.Red
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.ULPlan.Fun
import OAI.NumberTheory.Langlands.AF.LiftsBoth.RoofImage
import OAI.NumberTheory.Langlands.Length.LengthPrecomp

/-!
# Existence of the localization

As for `OAI.NumberTheory.Langlands.GenericClosure`, use an auxiliary abelian category via
a measured ultralimit; keep only the roof image.
Also use this realization to transfer cut calculus
(tensor rectangles in separate file).
-/

noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands

open MeasureTheory Depths
open scoped Ac NNReal

set_option autoImplicit false

open Filter Topology

section
variable {M : Model} [LengthComplete M.C] {D : Ac.{0}} [Abel D] [Measured D]
  {F : AF (Bundle M) D}

private lemma lifts (t : Test F) : F.LiftsBoth where
  ker f := by
    obtain ⟨_, _, hi, x⟩ := t.ker f
    exact ⟨_, _, t.mono hi, x⟩
  coker f := by
    obtain ⟨_, _, hi, x⟩ := t.image f
    obtain ⟨_, _, s⟩ := hi.sequence
    exact ⟨_, _, (t.short s).epic, ExactA.iff_range.mpr
      (x.symm.trans (t.short s).exact.range)⟩

private lemma from_test (t : Test F) : Nonempty (Glance M) := by
  let h := lifts t
  let : Measured h.data.cat := {
    len := (len D).precomp h.incl_exact
    faithful := by
      intro X e
      apply h.incl_faithful
      rw [AF.map_aid, AF.map_zero]
      exact len_faithful D _ e }
  have r : Test h.data.F := ⟨fun f =>
    ((len D).precomp_rk h.incl_exact _).trans (t.rank f)⟩
  refine ⟨⟨h.data, inferInstance, inferInstance, r, ?_⟩⟩
  refine ⟨fun _ _ f => (r.iso f).mpr, ?_, ?_⟩
  · intro A B g
    obtain ⟨X, s, f, hs, e⟩ := h.incl_roof g
    exact ⟨X, s, f, (t.iso s).mp hs, h.incl_faithful (by rw [AF.map_seq]; exact e)⟩
  · intro A B f g e
    exact ⟨A, aid A, (t.iso _).mp (F.map_isIso (Mor.IsIso.aid _)), by rw [r.faithful e]⟩

end

private structure Sample where
  U : UFrame ℝ≥0
  k : U.f ≤ atTop

namespace Sample

variable (s : Sample) (M : Model)

private def l (d : ℝ≥0) : Length M.C ℝ := {
  toFun X := len M.C X / d
  zero := by rw [Length.zero, zero_div]
  add h := by rw [(len M.C).add h, add_div]
  nonneg X := div_nonneg ((len M.C).nonneg _) d.coe_nonneg }

private abbrev P : ULPlan s.U (fun _ => M.C) := s.U.bounded fun d => (l M d).en

private abbrev R : AF (Bundle M) (s.P M).cat :=
  (s.P M).into win fun A => by
    refine ⟨ENNReal.ofReal (bulk A), ENNReal.ofReal_ne_top, ?_⟩
    filter_upwards [s.k (eventually_gt_atTop 0)] with d hd
    refine ENNReal.ofReal_le_ofReal ?_
    show len M.C (win d A) / d ≤ bulk A
    rw [length_win, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.mpr hd.ne')]; rfl

private lemma transfers : (s.P M).Transfers (l M) (len (s.P M).cat) :=
  (s.P M).transfers_real _ (fun _ => rfl)

private lemma test : Test (s.R M) :=
  ⟨fun {A B} f => tendsto_nhds_unique
    ((s.transfers M).rk (s.R M A) (s.R M B) (fun d => (win d).map f))
    ((slope_tends _ f).mono_left s.k)⟩

variable {M} (G : Glance M)

private abbrev H : AF G.cat (s.P M).cat := (s.test M).factor G

private lemma exact : (s.H G).Exact := (s.test M).factor_exact G

private lemma sub_len (X : G.cat) (U : Sb X) :
    (len (s.P M).cat).sb ((s.H G).sub U) = (len G.cat).sb U :=
  ((len _).rk_monic ((s.exact G).map_monic U.incl_monic)).trans
    ((s.test M).factor_len G _)

variable [LengthComplete M.C] {A : Bundle M}

private lemma reduce (U : Sb (G.F A)) :
    (s.P M).sub (s.R M A) (G.red U) = (s.H G).sub U := by
  obtain ⟨X, i, hi, rfl⟩ := G.lift U
  rw [funext (G.red_range hi), (s.exact G).sub_range, (s.test M).factor_map G]
  exact (s.P M).sub_range (s.R M X) (s.R M A) (fun d => (win d).map i)

private lemma distance (U : Sb (G.F A)) (v : ∀ d, Sb (win d A)) :
    Tendsto (fun d => dist (G.red U d) (v d) / d) s.U.f
      (𝓝 (dist ((s.H G).sub U) ((s.P M).sub (s.R M A) v))) := by
  rw [← s.reduce, Sb.dist_eq]
  refine ((s.transfers M).sbDist (s.R M A) (G.red U) v).congr fun d => ?_
  rw [Sb.dist_eq, Length.sbDist, Length.sbDist, sub_div]
  rfl

end Sample

variable {M : Model} [LengthComplete M.C]

public theorem glance_exists : Nonempty (Glance M) :=
  from_test ((⟨⟨Ultrafilter.of atTop⟩, Ultrafilter.of_le _⟩ : Sample).test M)

namespace Glance

variable (G : Glance M) {A B : Bundle M}
variable {U V : Sb (G.F A)} {u v : ∀ d, Sb (win d A)}

/-- The discrepancy, divided by width, goes to zero. Use this as
an invariant for finite predicate calculations. -/
@[expose] public def Matches (U : Sb (G.F A)) (u : ∀ d, Sb (win d A)) : Prop :=
  Tendsto (fun d => dist (G.red U d) (u d) / d) atTop (𝓝 0)

private lemma matches_iff :
    G.Matches U u ↔ ∀ s : Sample, (s.P M).sub (s.R M A) u = (s.H G).sub U := by
  constructor
  · intro h s
    exact (dist_eq_zero.mp (tendsto_nhds_unique (s.distance G U u) (h.mono_left s.k))).symm
  · intro h
    refine (tendsto_iff_ultrafilter ..).mpr fun j hj => ?_
    let s : Sample := ⟨⟨j⟩, hj⟩
    have k := s.distance G U u
    rw [h s, dist_self] at k
    exact k

public theorem matches_red (U : Sb (G.F A)) : G.Matches U (G.red U) :=
  (G.matches_iff).mpr fun s => s.reduce G U

public theorem matches_top : G.Matches (A := A) ⊤ (fun _ => ⊤) := by
  simp [matches_iff]

public theorem matches_bot : G.Matches (A := A) ⊥ (fun _ => ⊥) := by
  simp [matches_iff]

variable {G}

public theorem Matches.rank (h : G.Matches U u) :
    Tendsto (fun d => rk (u d) / d) atTop (𝓝 (rk U)) := by
  refine (tendsto_iff_ultrafilter ..).mpr fun j hj => ?_
  let s : Sample := ⟨⟨j⟩, hj⟩
  have k := (s.transfers M).sb (s.R M A) u
  rw [(G.matches_iff.mp h) s, s.sub_len G] at k
  exact k

public theorem Matches.inf (h : G.Matches U u) (k : G.Matches V v) :
    G.Matches (U ⊓ V) (fun d => u d ⊓ v d) := by
  rw [matches_iff] at h k ⊢
  exact fun s => by rw [(s.P M).sub_inf (s.R M A) u v, h, k, (s.exact G).sub_inf]

public theorem Matches.sup (h : G.Matches U u) (k : G.Matches V v) :
    G.Matches (U ⊔ V) (fun d => u d ⊔ v d) := by
  rw [matches_iff] at h k ⊢
  exact fun s => by rw [(s.P M).sub_sup (s.R M A) u v, h, k, (s.exact G).sub_sup]

public theorem Matches.push (h : G.Matches U u) (f : Mor A B) :
    G.Matches ((G.F.map f).push U) (fun d => ((win d).map f).push (u d)) := by
  rw [matches_iff] at h ⊢
  intro s
  rw [(s.P M).sub_push (s.R M A) (s.R M B) (fun d => (win d).map f) u, h,
    (s.exact G).sub_push, (s.test M).factor_map G]
  rfl

public theorem Matches.pull (h : G.Matches U u) (f : Mor B A) :
    G.Matches ((G.F.map f).pull U) (fun d => ((win d).map f).pull (u d)) := by
  rw [matches_iff] at h ⊢
  intro s
  rw [(s.P M).sub_pull (s.R M B) (s.R M A) (fun d => (win d).map f) u, h,
    (s.exact G).sub_pull, (s.test M).factor_map G]
  rfl

public theorem Matches.distance (h : G.Matches U u) (k : G.Matches V v) :
    Tendsto (fun d => dist (u d) (v d) / d) atTop (𝓝 (dist U V)) := by
  change Tendsto (fun d => rdist (u d) (v d) / d) atTop (𝓝 (rdist U V))
  simp_rw [rdist_eq, sub_div]
  exact (h.sup k).rank.sub (h.inf k).rank

end Glance
end OAI.CategoryTheory.Langlands.Skew
