module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.StripRealize

/-!
# Strip-intercept limit

One width at a time, the intercept tends to its supremum as width grows.
The scalar-overlap identity in D6 uses ordinary *differences* of this limit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section.Fam

open Filter Topology
variable {D : DivSys} {F : Fam D} {i : Bool} {M : F.Model}

/-- Negative Hilbert residual in the nonnegative quadrant. -/
def debt (M : F.Model) (w : Width) : ℝ :=
  coSlot w M.val + polar M.charges w

/-- Let the width along i tend to infinity first, with other width a. -/
def day (M : F.Model) (i : Bool) (a : ℝ) : ℝ :=
  limUnder atTop fun b => debt M (wp i b a)

structure Fort (d : D) (M : F.Model) : Prop where
  nonneg : 0 ≤ d
  lower : F.line (-d) ≤ M
  upper : M ≤ F.free
  alive : M.FiniteChi

variable [F.Sound] [AxisAPI]

theorem debt_eq {w} (hw : 0 ≤ w) :
    (debt M w : EReal) = -M.resid ⊥ ⊤ w := by
  rw [debt, coSlot, F.ax.resid_all, ← EReal.coe_neg]
  have p : ∀ j, 0 ≤ w j := hw
  rw [vol, max_eq_left (p _), max_eq_left (p _), quad]
  congr 1; ring

theorem tendsto_debt (hm : M.FiniteChi) :
    Tendsto (debt M) atTop (𝓝 (-M.chi.toReal)) := by
  have t := ((EReal.tendsto_toReal (F.ax.chi_ne_top M) hm).comp (F.ax.chi_limit M)).neg
  apply t.congr'
  filter_upwards [eventually_ge_atTop 0] with w hw
  simpa [Function.comp] using congrArg EReal.toReal (debt_eq (M := M) hw).symm

namespace Fort

variable {d : D}

theorem mono (h : Fort d M) {u v} (hu : D.deg d ≤ u) (hv : u ≤ v) :
    debt M u ≤ debt M v := by
  have pos := (D.deg_nonneg h.nonneg).trans hu
  rw [← EReal.coe_le_coe_iff, debt_eq pos, debt_eq (pos.trans hv), EReal.neg_le_neg_iff]
  exact F.ax.resid_anti h.lower (by simpa using hu) hv

theorem debt_le (h : Fort d M) {w} (hw : D.deg d ≤ w) :
    debt M w ≤ -M.chi.toReal :=
  ge_of_tendsto (tendsto_debt h.alive) ((eventually_ge_atTop w).mono fun _ hv => h.mono hw hv)

theorem today (h : Fort d M) {a} (ha : D.deg d (!i) ≤ a) :
    Tendsto (fun b : ℝ => debt M (wp i b a)) atTop (𝓝 (day M i a)) := by
  let w (b : ℝ) := wp i (max b (D.deg d i)) a
  have wide b : D.deg d ≤ w b := width_le i (by simp [w]) (by simpa [w])
  have m : Monotone (fun b => debt M (w b)) := fun b _ k =>
    h.mono (wide b) ((wp_le_wp ..).mpr ⟨max_le_max k le_rfl,le_rfl⟩)
  have l := tendsto_atTop_ciSup m
    ⟨_, Set.forall_mem_range.mpr (fun b => h.debt_le (wide b))⟩
  have e : (fun b => debt M (w b)) =ᶠ[atTop] (fun b => debt M (wp i b a)) := by
    filter_upwards [eventually_ge_atTop (D.deg d i)] with b hb
    simp [w,max_eq_left hb]
  rw [day, (l.congr' e).limUnder_eq]
  exact l.congr' e

theorem tendsto_day (h : Fort d M) (i : Bool) :
    Tendsto (day M i) atTop (𝓝 (-M.chi.toReal)) := by
  have co : Tendsto (fun a => wp i a a) atTop atTop := by
    apply tendsto_atTop.2
    intro w
    filter_upwards [eventually_ge_atTop (w i), eventually_ge_atTop (w (!i))] with a h1 h2
    exact width_le i (by simpa) (by simpa)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_debt h.alive).comp co) tendsto_const_nhds ?_ ?_
  · filter_upwards [tendsto_atTop.mp co (D.deg d),
      eventually_ge_atTop (D.deg d (!i))] with a ha hb
    exact ge_of_tendsto (h.today hb) ((eventually_ge_atTop a).mono
      fun b k => h.mono ha ((wp_le_wp ..).mpr ⟨k,le_rfl⟩))
  · filter_upwards [eventually_ge_atTop (D.deg d (!i))] with a ha
    apply le_of_tendsto (h.today ha)
    filter_upwards [eventually_ge_atTop (D.deg d i)] with b hb
    exact h.debt_le (width_le i (by simpa) (by simpa))

theorem intercept (h : Fort d M) {a} (ha : D.deg d (!i) ≤ a) :
    Tendsto (fun b => coSlot (wp i b a) M.val + b * M.charges (!i)) atTop
      (𝓝 (day M i a - a * M.charges i)) := by
  apply ((h.today ha).sub_const _).congr
  intro b
  cases i <;> simp [debt, polar, wp] <;> ring

end Fort
end Section.Fam
end OAI.NumberTheory.Langlands.BlochKato
