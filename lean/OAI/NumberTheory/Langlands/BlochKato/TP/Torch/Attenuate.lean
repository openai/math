module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.SimultaneousDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Laws

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Slip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WordRefine
import OAI.NumberTheory.Langlands.Profile.Step.RefineStep
import OAI.NumberTheory.Langlands.AR.Maps

/-!
# Matrix attenuation read by a coarse slot

At an identity-color band the slot ideal at duration `H` absorbs
coefficients of norm exponentially small at rate exceeding `H` by a
thickness cost. Use this even after refining fields: extend the
coefficient test `Steers` itself.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open ArithmeticIntersections Toric Axis Deck First Mixed
open _root_.NumberField Filter
open scoped Ac

variable {F K : GField}

private lemma steer_refine [BoxBranchAPI] {o : OrdFrame} {m l : o.Axes} {p : Nat.Primes}
    {σ : F →+* Cp p} {τ : K →+* Cp p} {A : Mat F m l}
    {f g : Profile F.G} {H : ℝ}
    (le : F ≤ K) (ext : τ.comp (GField.incl le) = σ)
    (h : Steers σ A f g H) :
    Steers τ (extend le A) (refineSlot le f) (refineSlot le g) H := by
  filter_upwards [h] with n hn u hu i j x hx
  rw [slotIdeal_extension le ext] at hx ⊢
  simp only [extend, Matrix.map_apply, ← AinfOrder.map_right]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x,hx,rfl⟩ := hx
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ (hn _ hu i j x hx)
  | zero => rw [mul_zero]; exact Ideal.zero_mem _
  | add _ _ _ _ hx hy => rw [mul_add]; exact Ideal.add_mem _ hx hy
  | smul _ _ _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx



@[expose] public noncomputable section

def ashBand : Band := ⟨0, 1/2, by norm_num, by norm_num⟩

/-- A band of small positive times, at the identity. -/
def ash (F : GField) (h : ℝ) : Profile F.G :=
  profile 1 ashBand h

lemma ash_step (h : ℝ) : (ash F h).Step := profile_step

lemma ash_mass (h : ℝ) : (ash F h).mass = max h 0 * ashBand.len / F.d :=
  profile_mass

lemma ash_value {h x : ℝ} (hh : 0 ≤ h) (hx : 0 < x) (hx' : x ≤ 1/2) :
    ash F h (Multiplicative.ofAdd x, 1) = h := by
  unfold ash profile Profile.colored
  rw [Profile.bar_mem, max_eq_left hh]
  exact ⟨⟨hx,hx'⟩,rfl⟩

lemma exists_ash {w : ℝ} (hw : 0 < w) (v : FinPlace F) {D H : ℝ} (slack : H < D) :
    ∃ h, 0 < h ∧ (ash F h).mass ≤ w ∧ H < D - h * Digit.logP v.p := by
  open scoped _root_.Topology in
  have ev : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ (ash F h).mass ≤ w ∧ H < D - h * Digit.logP v.p := by
    simp only [ash_mass]
    have cm : Continuous (fun h : ℝ => max h 0 * ashBand.len / F.d) := by fun_prop
    have cs : Continuous (fun h : ℝ => D - h * Digit.logP v.p) := by fun_prop
    refine Eventually.and self_mem_nhdsWithin (Eventually.and ?_ ?_)
    · exact cm.continuousWithinAt.tendsto.eventually (ge_mem_nhds (by simpa using hw))
    · exact cs.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by simpa using slack))
  exact ev.exists

variable {g : ℕ} {τ : PlaceTower} {M : Press g τ} {W V : Width g} {a b : Vec g}

lemma attenuate [BoxBranchAPI] (full : M.Full)
    {k} (le : F ≤ τ.K k) (v : FinPlace F)
    (p : FinPlace (τ.K k)) (hp : p.restrict (GField.incl le) = v)
    {h : ℝ} (hh : 0 ≤ h) (hw : (ash F h).mass ≤ W.w)
    {H D : ℝ} (lo : 0 ≤ H) (slack : H < D - h * Digit.logP v.p)
    (A : Coeff F a b) (bound : Bound (extend le A) (W.w - V.w))
    (damp : ∀ᶠ n in U.f, ∀ i j, v.toPlace.abv (A n i j) ≤ Real.exp (n.factorial * -D)) :
    M.sp k p (M.slot _ (axes a) W (refineSlot le (ash F h))) 0 H ≤
      M.sp k p (M.gen.map (row W V (extend le A))).ker 0 H := by
  let r : Port τ F := ⟨k,le,p⟩
  change r.place = v at hp
  have hue (z : F) : r.hue 1 z = v.toPlace.abv z := by
    rw [Port.hue, Port.tinted, FinPlace.abv_restrict, hp, inv_one]
    rfl
  have steer : Steers r.cast A (ash F h) (ash F 0) H := by
    refine r.steer_real (show (0:ℝ) ≤ 1 by norm_num) (Real.exp_pos (-D))
      ?_ le_rfl hh lo ?_
    · filter_upwards [damp] with n e i j
      simpa [hue, tick, scaledNat_one, ← Real.exp_nat_mul] using e i j
    · simpa [ashBand, Port.log, ← r.p_place, hp]
  let vp : AbovePrime (τ.K k) p.p := ⟨p,rfl⟩
  have cast : (through τ le_rfl vp).comp (GField.incl le) = r.cast := by
    simp [Port.cast, through, GField.incl]
    rfl
  have low : (refineSlot le (ash F 0)).mass = 0 := by simp [refineSlot_mass, ash_mass]
  have slot : M.slot _ (axes b) V (refineSlot le (ash F 0)) = ⊥ := by
    refine (eq_of_le_of_rk_ge bot_le ?_).symm
    rw [full.slot_rank ((ash_step 0).by_refine le), low, min_eq_right V.nonneg,
      mul_zero, rk_bot]
  have send := (full.rowTests le_rfl vp).sends bound
    ((ash_step h).by_refine le) ((ash_step 0).by_refine le)
    (by rwa [refineSlot_mass]) (by rw [low]; exact V.nonneg) lo
    (by rw [sub_zero]; exact steer_refine le cast steer)
  rw [slot, show M.sp k p (⊥ : Cut M V b _) 0 H = ⊥ from (M.ar k).sp_bot ..,
    Mor.push_le_iff, Mor.pull_bot] at send
  exact send.trans (((M.flat k).strict _).sp_ker p 0 H).ge

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
