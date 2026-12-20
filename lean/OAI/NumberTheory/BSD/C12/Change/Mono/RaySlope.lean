module
public import OAI.NumberTheory.BSD.C12.Change.Mono.Ray
public import OAI.NumberTheory.BSD.C12.Change.Mono.Live
public import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
public import OAI.NumberTheory.BSD.C15.Correction.Positive
import OAI.NumberTheory.BSD.C03.Slope.Joint

/-! # Semistability at ray values -/

public section
namespace OAI.NumberTheory.BSD.C12.Change.Triple

open RankCircuits.EC (Geo)
open AG AC
open scoped ComplexOrder

variable [LexSiteAPI] [stage.GradeAPI] [stage.PDDAPI] [LexPSD]

private theorem spread {E : Geo} {A : AC} {J : Scope} {T : BLex (widthChart E J) A}
    {W U V : Width} {s : ℝ} (hd : AllDiv J)
    (h : T.over.Good W)
    (hu : GoodWidthIn J U) (hs : (T.eval U).Semistable s) (hp : (U-W).PD J)
    (hv : GoodWidthIn J V) (hle : U ≤ V) :
    T.Good V ∧ (T.eval V).SlopesGE s := by
  constructor
  · exact h.of_pd hv (hp.mono (hv.sub h.valid).2 (sub_le_sub_right hle W))
  · obtain ⟨ι, _, _, f, _, _, e⟩ := h.witness hd hu hv hp hle
    exact Bundle.slopesGE_of_jointEpi (fun _ => hs.slopesGE)
      (fun i => (T.act U V (f i)).integral)
      (Bundle.jointEpi_fiber (fun i => T.act U V (f i)) e)

open Filter Topology HeckeWeil.AR

variable {E : Geo} {A : AC} {P : Triple}
variable {T : BLex (widthChart E P.scope) A} {σ : ℝ}


private theorem Split.grow (h : P.Split T σ) {c u : ℚ} (hu : 0 < u)
    {V : Width} (hv : GoodWidthIn P.scope V) (hle : P.ray c u ≤ V) :
    T.Good V ∧ (T.eval V).SlopesGE (5 * c * σ) := by
  have bound {ε : ℚ} (hp : 0 < ε) (he : ε ≤ u) :
      T.Good V ∧ (T.eval V).SlopesGE (((5*c-ε : ℚ):ℝ) * σ) := by
    have hd : 0 < (-c + ε/2) + c := by linarith
    obtain ⟨d,a,b,hd',e⟩ := P.diag_prev hd (5*c-ε)
    exact spread P.allDiv (h d _ _ hd').1 (P.diag_valid ..) (h _ _ _ hd).2 e
      hv ((P.ray_prev hp.le he).trans hle)
  refine ⟨(bound hu le_rfl).1, Bundle.slope_lower_iff _ |>.mpr ?_⟩
  intro X hX
  let ε (n : ℕ) : ℚ := u / (n+1)
  have ht : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop
    simpa [ε] using (tendsto_const_nhds (x := (u:ℝ))).div_atTop hn
  have hs : Tendsto (fun n => ((5*c-ε n : ℚ):ℝ)) atTop (𝓝 (5*(c:ℝ))) := by
    simpa using ht.const_sub (5 * (c:ℝ))
  refine le_of_tendsto' ((hs.mul_const σ).mul_const _) (fun n => ?_)
  have hp : 0 < ε n := by unfold ε; positivity
  have hm : ε n ≤ u := div_le_self hu.le (by simp)
  exact (bound hp hm).2.le_mass_sub hX

theorem Split.good (h : P.Split T σ) {c u : ℚ} (hu : 0 < u)
    {V : Width} (hv : GoodWidthIn P.scope V) (hle : P.ray c u ≤ V) :
    T.Good V :=
  (h.grow hu hv hle).1

theorem Live.rank_ray (h : P.Live T σ) (c : ℚ) {u : ℚ} (hu : 0 < u) :
    (T.eval (P.ray c u)).rank = u :=
  h.rank c u hu (h.diag.good hu (P.ray_valid ..) le_rfl)

theorem Live.semi_ray (h : P.Live T σ) (c : ℚ) {u : ℚ} (hu : 0 < u) :
    (T.eval (P.ray c u)).Semistable (5 * c * σ) := by
  obtain ⟨hg,hs⟩ := h.diag.grow hu (P.ray_valid c u) le_rfl
  refine (Bundle.semistable_iff_slopes _).mpr ⟨?_,hs⟩
  have e := hs.put_eq
  rw [Bundle.put_eq, h.mass c u hu hg, h.rank_ray c hu, sub_add_cancel] at e
  exact e

end OAI.NumberTheory.BSD.C12.Change.Triple
