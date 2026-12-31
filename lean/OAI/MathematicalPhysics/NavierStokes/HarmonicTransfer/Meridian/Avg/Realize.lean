module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Avg.Statement
public import OAI.Analysis.AsymptoticField.GrowthTac.Col.Av.MagnitudeTactic
public import OAI.Analysis.AsymptoticField.StandardScale.Calculus
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
public import OAI.Analysis.AsymptoticField.StandardScale.Definition

/-!
# Estimates for the averaging coordinate changes

Consequences of `Avg.Works` (Paper II §A3.1 mechanism) used in designing
and patching loops. Main ones:

* `motion_rule`: how the motion in effective coordinates gives the desired one;
* `av_F`, `av_G`: time slices are regular with ordinary bounds, in both directions;
* `near_F`, `range_scale`, `error_dirDerivWithin_F`: the change looks like a diagonal stretch.
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Meridian.Avg
open Analysis.AsymptoticField Set
open scoped FastNormed FastCol FastAv

variable [Scale]

open Function Filter
open scoped Topology

lemma tube_open : IsOpen tube :=
  aopen_limited.isOpen.preimage continuous_snd

lemma zero_step (N : 𝓡) : 0 ∈ steps N := by
  show 0 * N ≼ₐ 1; ctrop

variable {N : 𝓡}

/-! Spatial slice of a frame estimate. -/
section
variable {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [ModelNorm Y (fun _ => Y₀)]

lemma slice_frame {f : 𝓡 × Pair → Y} {t x A}
    (h : VJet .arch (frame N) f (t, x) A) :
    VJet .arch {d | Limited d} (fun y => f (t, y)) x A :=
  h.comp (f := fun y => (t, y)) ((PositiveOrderJetBound.const _ (zero_step _)).prod
    (PositiveOrderJetBound.id (P' := {d | Limited d}) limited_zero Subset.rfl))

lemma av_slice [FiniteDimensional ℝ Y₀] {f : 𝓡 × Pair → Y} (hf : RegularOn f tube)
    (h : ∀ q ∈ tube, VJet .arch (frame N) f q 1) (t) :
    AvReg (fun y => f (t, y)) :=
  fun _ hx => ⟨_, hx.eventually,
    hf.comp (f := fun y => (t, y)) (by fun_prop) (fun _ hl => hl),
    fun y hy => slice_frame (h (t, y) hy)⟩
end

private lemma space {q} (hq : q ∈ tube) :
    VJet .arch (frame N) Prod.snd q 1 :=
  vJet_snd hq fun _ h => h.2

namespace Works

variable {b : ℕ} {p : Program b} {σ : 𝓡} {M : 𝓡 → PolyB b 𝓡} (h : Works p N σ M)
include h

/-- Mapping an effective trajectory to a physical one. -/
lemma motion_rule {X : 𝓡 → Pair} {t : 𝓡} (hx : Limited (X t))
    (hd : HasDerivAt X (p.drift t (X t)) t) :
    HasDerivAt (fun s => p.F s (X s)) (p.velocity t (p.F t (X t))) t := by
  have r := h.reg_F.regAt (x := (t, X t)) (tube_open.mem_nhds hx)
  have d := r.diff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hd)
  exact d.congr_deriv (h.intertwine _ _ hx)

lemma d_lo (t) : 1 ≼ₐ p.d t := by ctrop [(h.range_d t).1]

lemma d_hi (t) : p.d t ≼ₐ 1 := by ctrop [(h.range_d t).1, (h.range_d t).2]

lemma d_pos (t) : 0 < p.d t := by ctrop [(h.range_d t).1]

lemma inv_d_half (t) : 1 / 2 ≤ (p.d t)⁻¹ :=
  one_div_le_one_div_of_le (h.d_pos t) (h.range_d t).2 |>.trans_eq (one_div _)

lemma inv_d_two (t) : (p.d t)⁻¹ ≤ 2 :=
  (inv_anti₀ (by norm_num : (0 : 𝓡) < 1 / 2) (h.range_d t).1).trans (by norm_num)

lemma jet_d (q) : VJet .arch (frame N) (fun z => p.d z.1) q 1 :=
  (h.bound_d _).comp (positiveOrderJetBound_fst (zero_step _) fun _ h => h.1)

lemma jet_d_inv (q) : VJet .arch (frame N) (fun z => (p.d z.1)⁻¹) q 1 := by
  simpa only [inv_one] using (h.jet_d q).inv (h.d_pos q.1).ne' (h.d_lo q.1)

lemma error_F (q) (hq : q ∈ tube) :
    VJet .arch (frame N)
      (fun z => p.F z.1 z.2 - ((p.d z.1)⁻¹ * z.2.1, p.d z.1 * z.2.2)) q N⁻¹ := by
  have ha := (h.error_scale q hq).mul (space hq).fst
  rw [mul_one] at ha
  apply (ha.prod (h.error_axial q hq)).congr
  filter_upwards [tube_open.mem_nhds hq] with z hz
  refine Prod.ext ?_ rfl
  dsimp only [Prod.fst_sub]
  rw [h.scale_F _ _ hz]
  ring

variable (hn : N⁻¹ ≺ₐ 1)
include hn

lemma jet_F (q) (hq : q ∈ tube) :
    VJet .arch (frame N) (uncurry p.F) q 1 := by
  have hm := ((h.jet_d_inv q).mul (space hq).fst).prod ((h.jet_d q).mul (space hq).snd)
  rw [mul_one] at hm
  simpa only [sub_add_cancel] using! ((h.error_F q hq).mono (by ctrop [hn])).add hm

lemma jet_scale (q) (hq : q ∈ tube) :
    VJet .arch (frame N) (uncurry p.scale) q 1 := by
  simpa only [sub_add_cancel] using! ((h.error_scale q hq).mono (by ctrop [hn])).add (h.jet_d_inv q)

lemma jet_G (q) (hq : q ∈ tube) :
    VJet .arch (frame N) (uncurry p.G) q 1 := by
  have hm := ((h.jet_d q).mul (space hq).fst).prod ((h.jet_d_inv q).mul (space hq).snd)
  rw [mul_one] at hm
  simpa only [sub_add_cancel] using! ((h.error_G q hq).mono (by ctrop [hn])).add hm

lemma av_F (t) : AvReg (p.F t) := av_slice h.reg_F (h.jet_F hn) t
lemma av_scale (t) : AvReg (p.scale t) := av_slice h.reg_scale (h.jet_scale hn) t
lemma av_G (t) : AvReg (p.G t) := av_slice h.reg_G (h.jet_G hn) t

variable {x : Pair}

lemma near_F (t) (hx : Limited x) :
    p.F t x ≈ₛ ((p.d t)⁻¹ * x.1, p.d t * x.2) := by
  have he : cmag (p.F t x - ((p.d t)⁻¹ * x.1, p.d t * x.2)) ≼ₐ N⁻¹ := (h.error_F (t, x) hx).eval
  actrop [he, hn]

lemma near_scale (t) (hx : Limited x) : p.scale t x ≈ₛ (p.d t)⁻¹ := by
  have he : p.scale t x - (p.d t)⁻¹ ≼ₐ N⁻¹ := (h.error_scale (t, x) hx).scalar
  actrop [he, hn]

lemma range_scale (t) (hx : Limited x) : p.scale t x ∈ Ioo (1 / 4) 3 := by
  have hv : |p.scale t x - (p.d t)⁻¹| < 1 / 4 := by actrop [h.near_scale hn t hx]
  obtain ⟨l, r⟩ := abs_lt.mp hv
  constructor
  · calc 1 / 4 ≤ -(1 / 4) + 1 / 2 := by norm_num
         _ < _ := lt_of_le_of_lt (by gcongr; exact h.inv_d_half t) (lt_sub_iff_add_lt.mp l)
  · calc _ < _ := sub_lt_iff_lt_add.mp r
         _ ≤ 1 / 4 + 2 := by gcongr; exact h.inv_d_two t
         _ ≤ 3 := by norm_num

lemma scale_pos (t) (hx : Limited x) : 0 < p.scale t x := by
  ctrop [(h.range_scale hn t hx).1]

lemma F_pos (t) (hx : Limited x) (hp : 0 < x.1) : 0 < (p.F t x).1 := by
  rw [h.scale_F t x hx]; exact mul_pos hp (h.scale_pos hn t hx)

lemma F_lo (t) (hx : Limited x) : x.1 ≼ₐ (p.F t x).1 := by
  rw [h.scale_F t x hx]; ctrop [(h.range_scale hn t hx).1]

lemma F_hi (t) (hx : Limited x) : (p.F t x).1 ≼ₐ x.1 := by
  rw [h.scale_F t x hx]
  ctrop [h.scale_pos hn t hx, (h.range_scale hn t hx).2]

lemma error_dirDerivWithin_F (t) (hx : Limited x) (v) :
    cmag (dirDerivWithin univ v (p.F t) x - ((p.d t)⁻¹ * v.1, p.d t * v.2)) ≼ₐ cmag v * N⁻¹ := by
  have he := slice_frame (h.error_F (t, x) hx)
  have sp : VSpan .arch {d | Limited d} (cmag v) v :=
    VSpan.of_unit (VScale.arch.refl _) (fun _ => limited_unit)
  have e : dirDerivWithin univ v (fun y => p.F t y - ((p.d t)⁻¹ * y.1, p.d t * y.2)) x =
      dirDerivWithin univ v (p.F t) x - ((p.d t)⁻¹ * v.1, p.d t * v.2) := by
    chain_cd [(h.av_F hn t hx).reg]
    simp
  rw [← e]
  exact (he.offset.dirDerivWithin_span sp).eval

end Works
end HarmonicTransfer.Meridian.Avg

end

end OAI.MathematicalPhysics.NavierStokes
