module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check.Loom


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check

open Masks Interp Interp.Propagation BSD.Common Filter
open CategoryTheory
open scoped BSD.Common.Analytic

open scoped Classical in
lemma expand {A B : Type} [Fintype A] (F : (A → ℂ) →ₗ[ℂ] (B → ℂ))
    (v : A → ℂ) (j : B) :
    F v j = ∑ i, F (Pi.single i 1) j * v i := by
  have h : (∑ i, v i • (Pi.single i 1 : A → ℂ)) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  simpa [Finset.sum_apply, mul_comm] using congrArg (fun x => F x j) h.symm

namespace Setpiece

variable {T : Tower} {S : DivTable T} {ι : Type} {U : ι → DivTable T} {Y : Sch ℚ}
  {u : T.O ⟶ Y.bc (algebraMap ℚ (AlgebraicClosure ℚ))}
  {p : Param} {P : Package S U u} {σ : Emb} {n : ℕ+} {k : ℕ}
  {keep : Set (S.Index n)} {A B : Type} [Fintype A] [Fintype B]
  (s : Setpiece p P σ keep k A B) (r : Ready p P σ n k)

local notation "Scol" => S.Col n p.w k
local notation "C" => Backdrop.scene (P.back σ)
local notation "S₀" => Backdrop.source (P.back σ)
local notation "R₀" => P.src σ
local notation "L₀" => P.K * p.J^2

def fromLift (a : S.Index n) := (s.sources a).choose

def pick (a : S.Index n) := (s.sources a).choose_spec.choose

lemma picked (a : S.Index n) : s.allowed (s.fromLift a) (s.pick a) :=
  (s.sources a).choose_spec.choose_spec.1

lemma picked_touch (a : S.Index n) : (S₀).Touches (s.fromLift a) a :=
  (s.sources a).choose_spec.choose_spec.2

open scoped Classical

lemma entry {g M} (h : s.allowed g M) (i : A) (j : B) :
    (C).Bobbin L₀ (k*2 : ℝ) (fun z => M z (Pi.single i 1) j) :=
  ⟨s.hol h _ _, fun z hz =>
    (norm_le_pi_norm _ j).trans ((s.upper h z hz (Pi.single i 1)).trans
      (by simp [Pi.norm_single, e]))⟩

def Covers (i : A) (j : B) (Y : (Scol → ℂ) →ₗ[ℂ] (Scol → ℂ)) : Prop :=
    ∀ x ∈ r.peaks keep, ‖x‖ ≤ 1 →
      ∀ {V : DivTable T} {N : (C).Mark V} {R : Reading S V},
        Available p P σ n k N R → ∀ a : V.Index n,
      ∀ g M, s.allowed g M → N.Touches g a → ∀ z ∈ N.disk,
        ‖R.view a (Y x) z -
          M (N.d a.base z) (Pi.single i 1) j * R.view a x z‖ ≤ e k (-60*p.L)

/-- Glue for one matrix entry, calibrated by the picked probes. -/
lemma single (i : A) (j : B) : ∃ Y, s.Covers r i j Y := by
  obtain ⟨Y, est⟩ := r.twist (keep := keep)
    (fun a z => s.pick a z (Pi.single i 1) j) (fun a _ => s.entry (s.picked a) i j)
  refine ⟨Y, fun x hx hx1 V N R av a g M h t z hz => ?_⟩
  refine est x hx hx1 g (s.lift h) _ (s.entry h i j) ?_ av a t z hz
  intro l hl b touch inb u hu
  exact congrArg (fun M : (A → ℂ) →ₗ[ℂ] (B → ℂ) => M (Pi.single i 1) j)
    (s.align h (s.picked b) l hl b touch (s.picked_touch b) inb hu)

structure Panels where
  send : A → B → (Scol → ℂ) →ₗ[ℂ] (Scol → ℂ)
  covers (i j) : s.Covers r i j (send i j)

lemma panels : Nonempty (s.Panels r) := by
  choose Y h using s.single r
  exact ⟨⟨Y, h⟩⟩

variable (pad : s.Panels r)

/-- Glue, feeding each component into its column and summing. -/
def glue : (Scol × A → ℂ) →ₗ[ℂ] (Scol × B → ℂ) :=
  LinearMap.pi fun ⟨t, j⟩ => (LinearMap.proj t).comp
    (∑ i : A, (pad.send i j).comp (col i))

lemma view_glue {V : DivTable T} (R : Reading S V) (a : V.Index n) (z : ℂ)
    (x : Scol × A → ℂ) (j : B) :
    views R a z (s.glue r pad x) j =
      ∑ i : A, R.view a ((pad.send i j) (col i x)) z := by
  change R.view a ((∑ i : A, (pad.send i j).comp (col i)) x) z = _
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, Finset.sum_apply]

variable (small : (Fintype.card A : ℝ) ≤ e k 1)
include small

lemma unit_error
    {x y} (matchup : s.glue r pad x = y) (hxp : x ∈ cols A (r.peaks keep))
    (hx : ‖x‖ ≤ 1)
    {V : DivTable T} {N : (C).Mark V} {R : Reading S V} (av : Available p P σ n k N R)
    (a : V.Index n) {g M} (h : s.allowed g M) (touch : N.Touches g a) (z : ℂ) (hz : z ∈ N.disk) :
    ‖views R a z y - M (N.d a.base z) (views R a z x)‖ ≤ e k (-50*p.L) := by
  classical
  refine e_pi fun j => ?_
  rw [Pi.sub_apply, expand (M _)]
  rw [← matchup, s.view_glue, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (fun i _ => pad.covers i j _ (col_mem hxp i)
    ((norm_col i x).trans hx) av a g M h touch z hz)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  refine (mul_le_mul_of_nonneg_right small e_pos.le).trans ?_
  rw [e_mul]
  exact e_mono (by linarith only [r.valid.L])

/-! ## Independence with norm control -/

private lemma unit_cost
    {x y} (matchup : s.glue r pad x = y) (hxp : x ∈ cols A (r.peaks keep))
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ e k (-6)) : ‖x‖ < 1 := by
  refine (r.recover_views x (t := -2) ?_).trans_lt ?_
  · intro a z hz
    have step := s.unit_error r pad small matchup hxp hx r.source a
      (s.picked a) (s.picked_touch a) z hz
    rw [norm_sub_rev] at step
    have cheap : ‖s.pick a ((S₀).d a.base z) (views R₀ a z x)‖ ≤ e k (-4) := by
      refine (norm_le_norm_sub_add _ (views R₀ a z y)).trans ?_
      exact (add_le_add (step.trans (e_mono
        (show -50*p.L ≤ 1 + -6 by linarith only [r.valid.L])))
        (r.source.views_le hy a z hz)).trans ((e_add r.hk _).trans (e_mono (by norm_num)))
    exact (s.lower (s.picked a) _ (in_explore _ hz _ (radius_nonneg p P)) _).trans
      ((mul_le_mul_of_nonneg_left cheap e_pos.le).trans (by rw [e_mul]; norm_num))
  · exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg
      (by exact_mod_cast (show 0 < k from r.hk)) (by norm_num))

lemma cost {x y} (matchup : s.glue r pad x = y) (hxp : x ∈ cols A (r.peaks keep)) :
    ‖x‖ ≤ e k 6 * ‖y‖ := by
  by_contra! lt
  have hx : 0 < ‖x‖ := lt.trans_le' (mul_nonneg e_pos.le (norm_nonneg _))
  let c : ℂ := ↑(‖x‖⁻¹)
  have hc : ‖c‖ = ‖x‖⁻¹ := Complex.norm_of_nonneg (by positivity)
  have h : ‖c • x‖ = 1 := by rw [norm_smul, hc, inv_mul_cancel₀ hx.ne']
  refine h.not_lt (s.unit_cost r pad small (y := c • y) (by rw [map_smul, matchup])
    (Submodule.smul_mem _ c hxp) h.le ?_)
  rw [norm_smul, hc, inv_mul_le_iff₀ hx]
  exact (mul_le_mul_of_nonneg_right lt.le e_pos.le).trans' (by
    rw [mul_right_comm, mul_comm _ (e k (-6)), e_neg, one_mul])

/-- Gluable outputs. -/
def outputs : Submodule ℂ (Scol × B → ℂ) :=
  (cols A (r.peaks keep)).map (s.glue r pad)

open Module

lemma glue_dim : let X := cols A (r.peaks keep)
    finrank ℂ (X.map (s.glue r pad)) = finrank ℂ X := by
  intro X
  have hinj : Function.Injective ((s.glue r pad).comp X.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h := s.cost r pad small (y := 0) hx x.property
    exact Subtype.ext (by simpa using h)
  have h := LinearMap.finrank_range_of_inj hinj
  rwa [LinearMap.range_comp, Submodule.range_subtype] at h

variable (full : 1-p.η ≤ mass keep)
  (ab : (Fintype.card A : ℝ) ≤ Fintype.card B) (b : (0:ℝ) < Fintype.card B)

include full ab b

lemma outputs_dim :
    DimGE (s.outputs r pad) ((Fintype.card A : ℝ)/Fintype.card B - 2*p.η) := by
  unfold DimGE outputs
  rw [s.glue_dim r pad small]
  refine (cols_dim (A := A) (r.dim_peaks full)).trans' ?_
  simp only [Fintype.card_prod, Nat.cast_mul]
  have η := r.valid.η
  linarith only [mul_le_mul_of_nonneg_left ab
    (show 0 ≤ 2*p.η*(Fintype.card Scol : ℝ) by positivity),
    congrArg (· * (Fintype.card Scol : ℝ)) (div_mul_cancel₀ (↑(Fintype.card A)) b.ne')]

include r in
theorem localize : s.Localized := by
  obtain ⟨pad⟩ := s.panels r
  refine ⟨s.outputs r pad, s.outputs_dim r pad small full ab b, ?_⟩
  intro y hy hy1 V N R av a g M h touch
  obtain ⟨x, hxp, matchup⟩ := hy
  have hx : ‖x‖ ≤ e k 6 :=
    (s.cost r pad small matchup hxp).trans (mul_le_of_le_one_right e_pos.le hy1)
  refine ⟨fun z => views R a z x, fun i => av.an a (col i x),
    fun z hz => (av.views_le hx a z hz).trans (e_mono (by norm_num)), fun z hz => ?_⟩
  let c : ℂ := ↑(e k (-6))
  have hc : ‖c‖ = e k (-6) := Complex.norm_of_nonneg e_pos.le
  have hx' : ‖c • x‖ ≤ 1 := by
    rw [norm_smul, hc]
    exact (mul_le_mul_of_nonneg_left hx e_pos.le).trans e_neg.le
  have bound := s.unit_error r pad small (y := c • y) (by rw [map_smul, matchup])
    (Submodule.smul_mem _ c hxp) hx' av a h touch z hz
  rw [map_smul, map_smul, map_smul, ← smul_sub, norm_smul, hc] at bound
  refine le_of_mul_le_mul_left (bound.trans ?_) e_pos
  rw [e_mul]
  exact e_mono (by linarith only [r.valid.L])

end Setpiece

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check
