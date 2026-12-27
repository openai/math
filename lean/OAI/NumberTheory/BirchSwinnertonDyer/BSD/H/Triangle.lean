module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Dynamic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Facts

/-!
# Vanishing triangle excess in lex limits

On a wire with both endpoints holding a symbol, a record very nearly in
between costs asymptotically nothing. Geometry for the splitting operations;
also the free-direction consequence `Stock.free_opposite` at the end.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

open scoped RealInnerProductSpace

/-- Asymptotically straight along d: Euclidean length minus axial
projection tends to zero (scaled by the length of d). -/
def Straight (d : Base) (x : Scales → Base) : Prop :=
  Tendsto (fun s => ‖d‖ * ‖x s‖ - ⟪d,x s⟫) Scales.lex (𝓝 0)

namespace Straight
variable {d : Base}

lemma self (d : Base) : Straight d (fun _ => d) := by
  simp [Straight, sq]

lemma neg {x : Scales → Base} (h : Straight d x) : Straight (-d) (fun s => -x s) := by
  simpa [Straight] using h

private lemma slide {d : Base} (hd : d ≠ 0) (v : Base) :
    Tendsto (fun r : ℝ => ‖d‖ * ‖r • d + v‖ - ⟪d,r • d + v⟫) atTop (𝓝 0) := by
  let bot (r : ℝ) := ‖d‖ * ‖r • d + v‖ + ⟪d,r • d + v⟫

  have lim : Tendsto bot atTop atTop := by
    refine tendsto_atTop_mono (fun r => le_add_of_nonneg_left
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))) ?_
    simp_rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact tendsto_atTop_add_const_right _ _
      (tendsto_id.atTop_mul_const (sq_pos_of_pos (norm_pos_iff.mpr hd)))
  apply (lim.const_div_atTop (‖d‖^2 * ‖v‖^2 - ⟪d,v⟫^2)).congr'
  filter_upwards [lim.eventually (eventually_gt_atTop 0)] with r hr
  refine (div_eq_iff hr.ne').mpr ?_
  rw [mul_comm _ (bot r)]
  unfold bot
  rw [← sq_sub_sq, mul_pow, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_smul_left]
  ring

lemma ray (hd : d ≠ 0) (i : ℕ) (v : Base) :
    Straight d (fun s => (s i : ℝ) • d + v) :=
  (slide hd v).comp (NNReal.tendsto_coe_atTop.mpr (Scales.lex_atTop i))

open Scales in
/-- Leading slot parallel to d. -/
lemma lead_mul (hd : d ≠ 0) (u : Coeff Base) (b : ℕ) (hs : u.Supp (Set.Ici b))
    {a : ℝ} (ha : 0 < a) (hu : u b = a • d) (v : Base) :
    Straight d (fun s => u.eval s + v) := by
  refine (lex_splice (b+1)).combine (.of_forall fun t => ?_) tendsto_const_nhds
  refine ((slide hd (u.eval (pad (b+1) (drop (b+1) t)) + v)).comp
    ((NNReal.tendsto_coe_atTop.mpr (lex_atTop b)).atTop_mul_const ha)).congr fun s => ?_
  have hu' : u.eval (clip (b+1) s) = u.eval (s b • Pi.single b 1) :=
    hs.dep fun i hi => by
      change b ≤ i at hi
      rcases eq_or_lt_of_le hi with rfl|g
      · simp [clip,splice]
      simp [clip,splice, show ¬ i < b+1 by omega, g.ne']
  simp only [Function.comp_apply, splice_eq, Coeff.eval_plus, hu', Coeff.eval_times,
    Coeff.eval_unit, hu, NNReal.smul_def, smul_smul, add_assoc]

lemma lead (hd : d ≠ 0) (u : Coeff Base) (b : ℕ) (hs : u.Supp (Set.Ici b))
    (hu : u b = d) (v : Base) :
    Straight d (fun s => u.eval s + v) :=
  lead_mul hd u b hs zero_lt_one (by simpa) v

/-- Excess of a nearly straight triangle vanishes. -/
lemma excess (hd : d ≠ 0) {x y : Scales → Base}
    (hx : Straight d x) (hy : Straight d y) :
    Tendsto (fun s => ‖x s‖ + ‖y s‖ - ‖x s + y s‖) Scales.lex (𝓝 0) := by
  have h := ((show Tendsto _ _ _ from hx).add hy).div_const ‖d‖
  rw [zero_add, zero_div] at h
  refine squeeze_zero (fun _ => sub_nonneg.mpr (norm_add_le ..)) (fun s => ?_) h
  apply (le_div_iff₀ (norm_pos_iff.mpr hd)).mpr
  have := real_inner_le_norm d (x s + y s)
  rw [inner_add_right] at this
  linarith

lemma price [Finite Λ] [Nonempty Λ] (c : Channel F) (W : Scales → Config F Λ)
    (f : Λ → A) (x y z : Scales → Base)
    (hx : ∀ s, (W s).Holds (x s).place f) (hy : ∀ s, (W s).Holds (y s).place f)
    (hd : d ≠ 0) (h₁ : Straight d (fun s => z s - x s)) (h₂ : Straight d (fun s => y s - z s)) :
    Tendsto (fun s => price c (Obs.record (z s).place f ::ₘ W s) - price c (W s))
      Scales.lex (𝓝 0) := by
  have h := ((excess hd h₁ h₂).div_const 2).mul_const (Real.log (Nat.card (Set.range f)))
  rw [zero_div,zero_mul] at h
  refine squeeze_zero (fun _ => sub_nonneg.mpr (price_le_record ..)) (fun s => ?_) h

  have place (v : Base) : (default : Page).place (Base.plane v) = v.place := by
    simp [Base.place,Base.plane]
  have g := price_triangle c (P := default) (x := Base.plane (x s)) (y := Base.plane (y s))
    ((place _).symm ▸ hx s) ((place _).symm ▸ hy s) (Base.plane (z s))
  simp only [place, Base.plane.dist_map] at g
  rw [dist_comm (x s) (z s), dist_comm (x s) (y s), dist_eq_norm, dist_eq_norm,
    dist_eq_norm] at g
  rwa [show z s - x s + (y s - z s) = y s - x s by abel]

end Straight

/-- Two opposite free directions make all directions free. -/
lemma Stock.free_opposite (X : Stock F A) (d v : Base) (hd : d ≠ 0)
    (h : X.entropy d = 0) (h' : X.entropy (-d) = 0) : X.entropy v = 0 := by
  obtain ⟨Y,-,he,-,-,g⟩ := X.enforce_all (fun b : Bool => if b then d else -d)
    (by rintro (_|_); exact h'; exact h)
  obtain ⟨i,hi⟩ := (show Y.Also (-d) from g false)
  obtain ⟨j,hj⟩ := (show Y.Also d from g true)
  rw [← he]
  apply tendsto_nhds_unique (Y.tendsto_through _ _)
  have p := Straight.price none Y.state.eval Y.sym
    (fun s => (s i : ℝ) • -d) (fun s => (s j : ℝ) • d) (fun _ => v)
    ?_ ?_ hd ?_ ?_

  · have E (W : Config F Y.Label) (o) : W + {o} = o ::ₘ W := by rw [add_comm,Multiset.singleton_add]
    simpa [E] using p
  · intro s
    specialize hi s
    have g (w : Base) : (default : Page).place (Base.plane w) = w.place := by simp [Base.place,Base.plane]
    rwa [← g, map_smul]
  · intro s
    specialize hj s
    have g (w : Base) : (default : Page).place (Base.plane w) = w.place := by simp [Base.place,Base.plane]
    rwa [← g, map_smul]
  · simpa [add_comm] using Straight.ray hd i v
  · simpa [sub_eq_add_neg] using Straight.ray hd j (-v)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
