module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Mesh
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Polarized bound on the line
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter MeasureTheory Topology
open scoped ENNReal

open intervalIntegral

namespace Call

variable {r : ℝ} (C : Call r)

/-- Velocity convention: line (t+c,l*(t-c)), so over dt the
increment in H is bounded by call A_(l*h+v)(2*l*t) dt. -/
def Pace (l : ℝ) (F : ℝ → ℝ≥0∞) :=
  ∀ (t d : ℝ), 0 < d → F t ≤ F (t-d) + ENNReal.ofReal (d * C.A (2*l*t))

/-- Steps + lower-end vanishing input.
To bound sections at nonpositive time one may test finite pieces,
paying the same step rate, that started at size zero. -/
structure Driven (l : ℝ) (F : ℝ → ℝ≥0∞) : Prop where
  speed : 0 < l
  pace : C.Pace l F
  birth (t : ℝ) (B : ℝ≥0∞) :
    (∀ u : ℝ, u ≤ t → ∀ G, C.Pace l G → G u = 0 → G t ≤ B) → F t ≤ B

def residue (l : ℝ) (F : ℝ → ℝ≥0∞) (t : ℝ) :=
    (F t).toReal - (r*l*t^2 + C.total*t)

def adj (l : ℝ) (F : ℝ → ℝ≥0∞) (t : ℝ) :=
  C.residue l F t - C.P (2*l*t) / (2*l)

variable {C} {l : ℝ} {F : ℝ → ℝ≥0∞}

lemma Pace.next (p : C.Pace l F) {u t : ℝ} (f : F u ≠ ∞) (ut : u ≤ t) :
    F t ≠ ∞ := by
  obtain rfl|ut := ut.eq_or_lt
  · exact f
  exact ne_top_of_le_ne_top (by simp [f]) (p t _ (sub_pos.mpr ut))

lemma Pace.step (p : C.Pace l F) (t d : ℝ) (hd : 0 < d) (f : F (t-d) ≠ ∞) :
    (F t).toReal - (F (t-d)).toReal ≤ d * C.A (2*l*t) := by
  have := ENNReal.toReal_mono (by simp [f]) (p t d hd)
  rwa [ENNReal.toReal_add f ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal
    (mul_nonneg hd.le (C.nonneg _)), ← sub_le_iff_le_add'] at this


private lemma Driven.negative (p : C.Driven l F) (t : ℝ)
    {M : ℝ} (upper : ∀ w, C.N w ≤ M) :
    F t ≤ ENNReal.ofReal ((M - C.N (-(2*l*t))) / (2*l)) := by
  have l2 : 0 < 2*l := mul_pos (by norm_num) p.speed
  apply p.birth
  intro u ut G g e
  have f : G u ≠ ∞ := by simp [e]
  rw [← ENNReal.ofReal_toReal (g.next f ut)]
  apply ENNReal.ofReal_le_ofReal
  have c : Continuous (fun t => C.A (2*l*t)) :=
    C.continuous.comp (continuous_const.mul continuous_id)
  have := mesh_simple (H := fun t => (G t).toReal) ut c
    (fun v d hd h _ => g.step v d hd (g.next f h))
  rw [e, ENNReal.toReal_zero, sub_zero, integral_comp_mul_left _ l2.ne',
    smul_eq_mul, ← div_eq_inv_mul] at this
  refine this.trans (div_le_div_of_nonneg_right ?_ l2.le)
  rw [le_sub_iff_add_le, Call.N, neg_neg, integral_add_adjacent_intervals
    (C.continuous.intervalIntegrable ..) (C.continuous.intervalIntegrable ..)]
  simpa [Call.N] using upper (-(2*l*u))

theorem Driven.finite (p : C.Driven l F) (h : C.Finite) (t : ℝ) : F t ≠ ∞ :=
  ((p.negative t h.N).trans_lt ENNReal.ofReal_lt_top).ne

theorem Driven.vanish (p : C.Driven l F) (h : C.Finite) :
    Tendsto F atBot (𝓝 0) := by
  have b : BddAbove (Set.range C.N) := ⟨_,Set.forall_mem_range.mpr h.N⟩
  have t : Tendsto (fun s => -(2*l*s)) atBot atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot (mul_pos (by norm_num) p.speed))
  have t' := ENNReal.tendsto_ofReal
    ((((tendsto_atTop_ciSup C.N_mono b).comp t).const_sub (⨆ t, C.N t)).div_const (2*l))
  rw [sub_self,zero_div,ENNReal.ofReal_zero] at t'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t' (fun _ => bot_le)
    (fun t => p.negative t (le_ciSup b))

lemma Driven.anti (p : C.Driven l F) (h : C.Finite) :
    Antitone (C.adj l F) := by
  have l2 : 0 < 2*l := mul_pos (by norm_num) p.speed
  intro u v uv
  unfold adj
  rw [sub_le_comm, sub_sub_eq_add_sub, add_comm, add_sub_assoc, ← le_sub_iff_add_le',
    ← sub_div, P_slice, div_eq_inv_mul, ← smul_eq_mul, ← integral_comp_mul_left _ l2.ne']
  have c : Continuous (fun t => C.L (2*l*t)) :=
    C.L_cont.comp (continuous_const.mul continuous_id)
  simpa using mesh (H := C.residue l F) uv c (fun _ _ => 0) (fun _ => continuous_const) (r*l)
    (fun t d hd _ _ => by
      unfold residue L
      linarith only [p.pace.step t d hd (p.finite h _)])

lemma Driven.upper (p : C.Driven l F) (h : C.Finite) {t : ℝ} (ht : 0 ≤ t) :
    C.residue l F t ≤ C.E / (4*l) := by
  let v := 2*l*t
  have k := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (p.negative 0 (M := C.E / 2 - C.P v) (fun w => le_sub_iff_add_le.mpr (h.sum w _)))
  have l2 : 0 < 2*l := mul_pos (by norm_num) p.speed
  rw [mul_zero,neg_zero,N0,sub_zero,
    ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr (h.P _)) l2.le)] at k
  have u := p.anti h ht
  rw [show C.adj l F 0 = (F 0).toReal by simp [adj,residue], adj] at u
  refine (sub_le_iff_le_add.mp (u.trans k)).trans_eq ?_
  rw [← add_div, sub_add_cancel, div_div]
  ring

theorem Driven.converges (p : C.Driven l F) (h : C.Finite) :
    ∃ x : EReal, x ≤ ↑(C.E / (4*l)) ∧
      Tendsto (fun t => (C.residue l F t : EReal)) atTop (𝓝 x) := by
  have ant : Antitone (fun t => (C.adj l F t : EReal)) :=
    fun _ _ uv => EReal.coe_le_coe_iff.mpr (p.anti h uv)
  obtain ⟨a,-,la⟩ := h.limit
  have m := la.comp (tendsto_id.const_mul_atTop (mul_pos (by norm_num : (0:ℝ)<2) p.speed))
  have t := (tendsto_atTop_iInf ant).prodMk_nhds (EReal.tendsto_coe.mpr (m.div_const (2*l)))
  have lim : Tendsto (fun t => (C.residue l F t : EReal)) atTop _ :=
    ((EReal.continuousAt_add (by simp) (by simp)).tendsto.comp t).congr
      (fun t => by dsimp; rw [← EReal.coe_add,adj,sub_add_cancel])
  exact ⟨_,le_of_tendsto lim ((eventually_ge_atTop 0).mono fun t ht =>
    EReal.coe_le_coe_iff.mpr (p.upper h ht)),lim⟩

lemma Driven.lower (p : C.Driven l F) (h : C.Finite) {x : ℝ}
    (lim : Tendsto (C.residue l F) atTop (𝓝 x)) {t} (ht : 0 ≤ t) :
    x - C.E / (4*l) ≤ C.residue l F t := by
  rw [show C.E / (4*l) = C.E/2/(2*l) by rw [div_div]; ring]
  apply sub_le_iff_le_add.mpr
  have l2 : 0 < 2*l := mul_pos (by norm_num) p.speed
  apply le_of_tendsto lim
  filter_upwards [eventually_ge_atTop t] with s hs
  have u := p.anti h hs
  unfold adj at u
  refine (sub_le_iff_le_add.mp u).trans (add_le_add (sub_le_self _ ?_)
    (div_le_div_of_nonneg_right (h.P _) l2.le))
  exact div_nonneg (C.P0.ge.trans (C.P_mono (mul_nonneg l2.le ht))) l2.le

/-- Envelope from positive scaling of calls gives a finite energy bound.
Coefficients a,b in density; shrunken arguments u*x,v*x. -/
lemma by_comparison {C D E : Call r} (d : D.Finite) (e : E.Finite)
    {a b u v : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (u0 : 0 < u) (v0 : 0 < v)
    (cmp : ∀ t, C.density t ≤ a * D.density (u*t) + b * E.density (v*t)) :
    C.Finite := by
  apply (C.of_bound (B := 2 * (a * (u⁻¹*(D.E/2)) + b * (v⁻¹*(E.E/2)))) ?_).1
  intro t ht
  rw [C.cap t]
  have c1 : Continuous (fun t => a * D.density (u*t)) :=
    continuous_const.mul (D.density_cont.comp (continuous_const.mul continuous_id))
  have c2 : Continuous (fun t => b * E.density (v*t)) :=
    continuous_const.mul (E.density_cont.comp (continuous_const.mul continuous_id))
  refine mul_le_mul_of_nonneg_left ((integral_mono_on ht
    (C.density_cont.intervalIntegrable ..) ((c1.add c2).intervalIntegrable ..)
    (fun t _ => cmp t)).trans ?_) (by norm_num)
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (c1.intervalIntegrable ..) (c2.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_comp_mul_left _ u0.ne', integral_comp_mul_left _ v0.ne',
    mul_zero, mul_zero, ← cap, ← cap, smul_eq_mul, smul_eq_mul]
  gcongr
  · exact d.sum ..
  · exact e.sum ..

lemma combine {C D E : Call r} (d : D.Finite) (e : E.Finite)
    {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b)
    (tot : C.total = a * D.total + b * E.total)
    (cmp : ∀ t, C.A ((a+b)*t) ≤ a * D.A t + b * E.A t) :
    C.Finite := by
  let u := (a+b)⁻¹
  have u0 := inv_pos.mpr (add_pos a0 b0)
  apply by_comparison d e a0.le b0.le u0 u0
  intro t
  let s := u * t
  have eq : (a+b)*s = t := mul_inv_cancel_left₀ (add_pos a0 b0).ne' _
  change _ ≤ a * D.density s + b * E.density s
  rw [← eq]
  unfold density L
  rw [tot, ← mul_neg]
  linarith only [cmp s, cmp (-s)]

end Call
end OAI.NumberTheory.Langlands.BlochKato.Joint
