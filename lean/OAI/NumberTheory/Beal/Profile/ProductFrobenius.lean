module
public import OAI.NumberTheory.Beal.Profile.ProductUnary
public import OAI.NumberTheory.ABC.Witt.Shape
public import OAI.NumberTheory.Beal.ProbeCalculus.Push

public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H

open Cone Profile ProbeCalculus G Filter MeasureTheory OAI.NumberTheory.ABC.Witt

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I : Sector} {a d : ℝ} {f : ℝ → ℝ} [Bose]
variable {Ω : World L.series}

omit [Bose] in
@[expose] def Low (a d : ℝ) (f : ℝ → ℝ) : Prop := ∀ r, 0 < r → r * (f r - a) ≤ d

local notation "T" => (Probe.tap (up a) : L.Screen I Shape.id)
local notation "P" => L.raster I Shape.id a f

lemma has_low (hf : Radial a f) {c} (hc : Score L c d) (he : Low a d f)
    {x} (hx : Ω.Has T x) (hd : ∀ᶠ i in U B, ∀ w, L.red i c ∣ x i w) :
    Ω.Has P x := by
  have hl : (P).pull (up a) (sc L .id c) ≤ T := by
    rw [raster_pull hf le_rfl hc]
    exact raster_le_tap (radial_bend hf le_rfl hc.nonneg)
      (fun _ hr => max_le le_rfl (sub_le_comm.mpr ((le_div_iff₀' hr).mpr (he _ hr))))
  refine (World.has_pull.mp ((hx.post_tap (fun i => Function.invFun (sc L .id c i))).mono hl)).2.congr ?_
  exact hd.mono fun _ hi => funext fun w => Function.invFun_eq ((hi w).imp fun _ h => h.symm)

lemma has_low_congr (hf : Radial a f) {c} (hc : Score L c d) (he : Low a d f)
    {x y} (hx : Ω.Has P x) (hy : Ω.Has T y)
    (hd : ∀ᶠ i in U B, ∀ w, L.red i c ∣ y i w - x i w) :
    Ω.Has P y := by
  rw [← sub_add_cancel y x]
  exact (has_low hf hc he (hy.sub (hx.mono (tap_le_raster hf))) hd).add hx

/-! ### Truncation lifts -/

variable {m n : ℕ}

local instance : Fact (Nat.Prime p) := ⟨p.prop⟩

omit [Bose] in
lemma μ_witt_succ :
    L.μShape I (W.shape p (n + 1)) 1 =
      L.μShape I (W.shape p n) 1 + L.μShape I .id (1 / ((p ^ n : ℕ) : ℝ)) := by
  rw [μShape_id]
  change Measure.sum (fun j : Fin (n + 1) => L.μ I (1 / ((p ^ j.val : ℕ) : ℝ))) =
    Measure.sum (fun j : Fin n => L.μ I (1 / ((p ^ j.val : ℕ) : ℝ))) + _
  rw [Measure.sum_fintype, Measure.sum_fintype, Fin.sum_univ_castSucc]
  rfl

lemma integral_scale (hf : Radial a f) {b : ℝ} (hb : 0 < b) :
    ∫ r, f r - a ∂L.μShape I .id b =
      ∫ r, f (b * r) - a ∂L.μShape I .id 1 := by
  rw [μShape_id, μShape_id]
  have e := L.bose.μ_mul I 1 hb
  rw [one_mul] at e
  rw [e, integral_map (by fun_prop)]
  exact (hf.measurable.sub measurable_const).aestronglyMeasurable

lemma raster_pull_final (hf : Radial a f) :
    (L.raster I (W.shape p (n + 1)) a f).pull (up a) (fun _ => W.final) =
      L.raster I .id a (fun r => f (((p : ℝ) ^ n)⁻¹ * r)) := by
  have hp : 0 < p.val := p.prop.pos
  simpa only [Nat.cast_one, Nat.cast_pow, one_div] using
    (raster_pull_unary (L := L) (I := I) (by positivity) one_pos hf (W.final_op p n)
      (W.reflects_final p n))

lemma raster_pull_trunc_le (hf : Radial a f) (h : m ≤ n) :
    (L.raster I (W.shape p m) a f).pull (up a) (fun _ => (W.trunc h).toAddMonoidHom) ≤
      L.raster I (W.shape p n) a f := by
  simpa only [Nat.cast_one, div_one, one_mul] using
    (raster_pull_unary_le (L := L) (I := I) one_pos one_pos hf (W.trunc_op p h))

lemma raster_push_trunc_succ (hf : Radial a f) :
    (L.raster I (W.shape p (n + 1)) a f).push (fun _ => (W.trunc n.le_succ).toAddMonoidHom) =
      L.raster I (W.shape p n) a f := by
  apply Probe.push_eq_of_exact (fun _ => W.final)
    (fun _ => W.trunc_surjective _) (fun _ => W.exact_final)
    (tap_le_raster hf) (raster_pull_trunc_le hf _)
  have hp : 0 < p.val := p.prop.pos
  have ht : 0 < ((p : ℝ) ^ n)⁻¹ := by positivity
  rw [raster_pull_final hf, raster_cap hf, raster_cap hf, raster_cap (hf.dilate ht), μ_witt_succ,
    integral_add_measure (integrable_base _ hf) (integrable_base _ hf),
    Nat.cast_pow, one_div, integral_scale hf ht, map_add]

lemma has_trunc_lift (hf : Radial a f)
    {x} (hx : Ω.Has (L.raster I (W.shape p m) a f) x) (h : m ≤ n) :
    ∃ y, Ω.Has (L.raster I (W.shape p n) a f) y ∧ (fun j ω => W.trunc h (y j ω)) = x := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨x, hx, rfl⟩
  | succ n h ih =>
    obtain ⟨z, hz, rfl⟩ := ih
    rw [← raster_push_trunc_succ hf,
      World.has_push (fun _ => W.trunc_surjective _)] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨y, hy, rfl⟩

lemma has_base_lift (n : ℕ)
    (hf : Radial a f)
    {x} (hx : Ω.Has (L.raster I .id a f) x) :
    ∃ y, Ω.Has (L.raster I (W.shape p (n + 1)) a f) y ∧ (fun j ω => W.base (y j ω)) = x := by
  have hh : Ω.Has ((L.raster I (W.shape p 1) a f).pull (up a) (fun _ => W.final)) x := by
    rw [raster_pull_final hf]
    simpa only [pow_zero, inv_one, one_mul] using hx
  obtain ⟨y, hy, e⟩ := has_trunc_lift hf (World.has_pull.mp hh).2 (Nat.succ_pos n)
  refine ⟨y, hy, ?_⟩
  funext j ω
  exact congrArg W.base (congrFun (congrFun e j) ω)

lemma has_raster_ghost (hf : Radial a f)
    {x} (hx : Ω.Has (L.raster I (W.shape p (n + 1)) a (fun r => f (((p ^ n : ℕ) : ℝ) * r))) x) :
    Ω.Has (L.raster I .id a f) (fun j ω => W.ghost (x j ω)) := by
  have hp : 0 < p.val := p.prop.pos
  have h := raster_pull_unary_le (L := L) (I := I) one_pos (by positivity) hf (W.ghost_op p n)
  simp only [Nat.cast_one, div_one] at h
  exact (World.has_pull.mp (hx.mono h)).2

omit [Bose] in
lemma score_p : Score L p.val (-Real.log (L.av p.val)) :=
  ⟨natCast_mem _ _, by rw [neg_neg, Real.exp_log L.av_p_pos]⟩

theorem has_raster_frob (hf : Radial a f) (he : Low a (-Real.log (L.av p.val)) f)
    (q : ℕ) (hq : ∃ n : ℕ, q = p.val ^ n)
    {x} (hx : Ω.Has (L.raster I .id a (fun r => f (q * r))) x) :
    Ω.Has P (fun i w => x i w ^ q) := by
  obtain ⟨n, rfl⟩ := hq
  have ht : 0 < ((p ^ n : ℕ) : ℝ) := by exact_mod_cast pow_pos p.prop.pos n
  obtain ⟨y, hy, rfl⟩ := has_base_lift n (hf.dilate ht) hx
  refine has_low_congr hf score_p he (has_raster_ghost hf hy)
    ((hx.mono (tap_le_raster (hf.dilate ht))).post_tap (fun _ x => x ^ (p ^ n : ℕ))) ?_
  simp only [red_natCast]
  exact Eventually.of_forall fun _ _ => W.ghost_dvd _

end OAI.NumberTheory.Beal.LocalModel.H
