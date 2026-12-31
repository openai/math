module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu.MilieuFront
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.FrameMasks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd

/-!
# Tail fronts (EOpt.2): optical estimates

Finishes the chart in `MilieuFlow`/`MilieuFront`:

* high estimates through the chart (in particular, on the hem)
* basis in normalized coordinates: leading term and error,
  low and high estimates
* assembly: straight, builds, matching.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu

set_option autoImplicit false
set_option synthInstance.maxSize 512

noncomputable section
open scoped Dominance

open Function Set Filter Topology Gauge
open Opt.Frame (oneU)
open Ep (K rates shutter)
open scoped Accelerate

variable [Epoch]

/-! ## High estimates

As at low orders, estimate the seed and apply the `Course` results.
Now the seed composition is slightly different: additionally its
angular motion (even along the label) pays the widths in the quick
case; no special mask or label cost (`ν` only costs subpower);
we can allow unit cost for every derivative and we use ledger fees.
We don't need smallness for longitudinal errors here.
-/

open Ledger Clamp

omit [Epoch] in
theorem stroke_linear {x : ℋ (X 4)} {B : Ledger} {a d : ℋ ℝ} {n i : ℕ} (k : Fin 4)
    (h : B.g.Dom a d) :
    B.Stroke n i (fun z => a * z k) x 1 d :=
  fun t => scale_coord k (by simp only [Pi.one_apply, mul_one]; dominance only [h, B.paid t i])

variable {j : Task} {o : Office .interior j} {v : ℋ Site} {V : ℋ (Set (X 4))}
  {S : ℋ Shape} {I : ℋ (Set ℝ)} {m e w : ℋ ℝ}
  {x : ℋ (X 4)}

namespace Lane

variable (h : Lane o v V S I m e w)
include h

theorem ink_axis {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (ℝ → E)} {u d : ℋ ℝ}
    (hf : K.g.Sym ⊤ f u (fun _ => light .interior) d) :
    o.B.Ink 60 1 f u 1 d := by
  refine (Ink.of_sym (B := o.B) (i := 0) hf).pay_cost ?_
  intro i
  rw [Pi.one_apply]
  dominance only [h.valid.sharp]

variable [Climate]

theorem clamp_high (x : ℋ (X 4)) :
    o.B.Ink 60 2 (fun z => clamp (v.ν * z 0)) x 1 1 := by
  have hb : ordinary.Dom shutter 1 := by
    dominance only [show 0 < Ep.dr from Epoch.tiny_pos _]
  have hc := h.ink_axis (((clamp_sym (v.ν * x 0)).mono hb).of_ordinary.cost
    fun _ => Climate.shade)
  have hu : K.g.Dom v.ν 1 := by dominance only [h.label.1]
  exact hc.comp (x := x) (f := fun z : X 4 => v.ν * z 0)
    (Route.of_stroke (stroke_linear (i := 0) _ hu) (fun _ => by dominance +defeq only))

theorem clamp_route (x : ℋ (X 4)) :
    o.B.Route 60 2 (fun z => clamp (v.ν * z 0)) x 1 1 :=
  (h.clamp_high x).route (fun _ => by simp only [Pi.one_apply, mul_one]; exact .refl)

theorem root_high (x : ℋ (X 4)) :
    o.B.Ink 60 3 (fun z => root v m (v.ν * z 0)) x 1 1 :=
  (h.ink_axis (h.high _ _ (.all (clamp_range _)) (h.toI h.launch))).comp
    (x := x) (f := fun z : X 4 => clamp (v.ν * z 0)) (h.clamp_route x)

theorem driftY_high (x : ℋ (X 4)) :
    o.B.Ink 60 3 (fun z => driftY v m (v.ν * z 0)) x 1
      (j.d v.a m ^ (0.67 : ℝ)) :=
  (h.ink_axis (h.angular _ _ (.all (clamp_range _)) (h.toI h.launch)).2).comp
    (x := x) (f := fun z : X 4 => clamp (v.ν * z 0)) (h.clamp_route x)

theorem intercept_high (x : ℋ (X 4)) :
    o.B.Ink 60 5 (fun z => intercept j v m (v.ν * z 0)) x 1 1 := by
  unfold intercept
  stain [h.root_high x, h.clamp_high x] using [h.ratio_bd, h.label.2]

theorem slope_high (x : ℋ (X 4)) :
    o.B.Ink 60 5 (fun z => slope v m (v.ν * z 0)) x 1 1 := by
  have hq := (h.root_high x).snd
  have hd := h.root_dive (v.ν * x 0)
  refine (((hq.apply 0).inv hd.lower.of_ordinary (hd.sign.mono fun h => h.ne)).smul
    (hq.clm (X.tailL _))).mono ?_
  dominance only [hd.lower]

omit h [Climate] in
theorem side_stroke (x : ℋ (X 4)) (i : Fin 2) {n k : ℕ} :
    o.B.Stroke n k (fun z => side j v S z i) x 1 (j.χ v.a S i) :=
  fun t => side_drift i (by simp only [Pi.one_apply]; dominance +defeq only [o.B.paid t k])

theorem side_ink (hx : Ev (x ∈ patch j v S m e w)) :
    o.B.Ink 60 5 (side j v S) x 1 1 := by
  apply Stroke.ink
  · exact fun t => .pi fun i =>
      (side_stroke x i).mono (h.chi_bound i).of_ordinary t
  dominance only [h.small_side hx, o.B.paid .sharp 5]

theorem offset_high (hx : Ev (x ∈ patch j v S m e w)) :
    o.B.Ink 60 6 (offset j v S m) x 1 1 := by
  unfold offset dotProduct
  stain [h.intercept_high x, h.slope_high x, h.side_ink hx]

theorem seed_z_high (hx : Ev (x ∈ patch j v S m e w)) :
    o.B.Stroke 60 6 (fun z => (seed j v S m z).1 0) x 1 1 := by
  simp only [seed, X.cons_zero]
  have hn : K.g.Dom j.N 1 := by dominance only [width_mag j]
  exact (stroke_linear 0 hn).add (h.offset_high hx).stroke

theorem paid_y {t : ℋ ℝ} (ht : Ev (t ∈ Icc m e)) (i) :
    ordinary.Dom (j.d v.a t ^ (0.67 : ℝ)) (j.ti v.a t i) :=
  Dom.trans (by dominance only [(h.dusk ht).small]) ((h.dusk ht).ti i).2

theorem seed_y_high (x : ℋ (X 4)) (i : Fin 2) :
    o.B.Stroke 60 6 (fun z => (seed j v S m z).1 i.succ) x 1 (j.χ v.a S i) := by
  simp only [seed, X.cons_succ, Pi.add_apply]
  refine Stroke.add (.add (fun _ => .const _) (side_stroke x i))
    ((((h.driftY_high x).apply i).stroke.tick (by decide)).mono ?_)
  exact ((h.paid_y h.launch i).trans (h.ti_chi h.launch i)).of_ordinary

variable (hx : Ev (x ∈ patch j v S m e w))
include hx

/-- Through the seed. The quick case uses comparability of widths. -/
theorem seed_route :
    o.B.Route 60 6 (initial j v S m) x 1 (pre j v.a m) := by
  have hh : o.B.g.Dom (1 * 1 : ℋ ℝ) 1 := by simp only [mul_one]; exact .refl
  rintro ((i|i)|i)
  · cases i using Fin.cases with
    | zero =>
      refine ⟨1, h.seed_z_high hx, ?_⟩
      simpa only [pre, Sum.elim_inl, phase_long] using hh
    | succ i =>
      refine ⟨_, h.seed_y_high x i, ?_⟩
      simp only [pre, Sum.elim_inl, phase_ang]
      split
      · rename_i hj
        dominance only [h.chi_short h.launch hj i]
      · simp only [one_mul]
        exact (h.chi_bound i).of_ordinary
  · refine ⟨1, ((h.root_high x).snd.apply i).stroke.tick (by decide), hh⟩
  · refine ⟨1, ?_, hh⟩
    change o.B.Stroke 60 6 (fun z => S.lag + z 1) x 1 1
    refine Stroke.add (fun _ => .const _) (.coord_self 1 ?_)
    simpa using o.B.paid .sharp 6

theorem high_z :
    o.B.Ink 60 102 (errZ j v S m) x 1 1 := by
  simp only [rise]
  have hc := h.course hx
  exact ((h.offset_high hx).tick (by decide)).add
    ((hc.long.2.comp (f := initial j v S m) (x := x) (h.seed_route hx)).mono
      hc.gain_bound.of_ordinary)

theorem high_y :
    o.B.Ink 60 102 (errY j v S m) x 1
      (j.d v.a (S.lag + x 1) ^ (0.67 : ℝ)) := by
  simp only [slide]
  have hc := h.course hx
  exact (((h.driftY_high x).tick (by decide)).mono hc.gain_order.of_ordinary).add
    (hc.transverse.2.comp (f := initial j v S m) (x := x) (h.seed_route hx))

theorem residual_high (i) :
    o.B.Stroke 60 102 (residue j v S m i) x 1 (j.V v.a (S.lag + x 1) i) := by
  cases i using four with
  | zero =>
    simp only [res_time]
    exact fun _ => .const _
  | one =>
    change o.B.Stroke _ _ _ _ _ j.N
    exact (h.high_z hx).stroke.mono (by dominance only [width_ge j])
  | angle i =>
    simp only [res_angle, Task.V, X.cons_succ]
    exact .add (((h.high_y hx).apply i).stroke.mono
      (h.paid_y (in_time hx) i).of_ordinary) (fun _ => .const _)

theorem path_high (i) :
    o.B.Stroke 60 102 (fun z => q j v S m z i) x 1 (diag j v S (swap i)) := by
  refine (((h.residual_high hx i).mono (s' := diag j v S (swap i)) ?_).add
    (stroke_linear (swap i) .refl)).congr ?_
  · cases i using four with
    | zero | one => exact .refl
    | angle i =>
      simp only [Task.V, swap_angle, diag, X.cons_succ]
      exact (h.ti_chi (in_time hx) i).of_ordinary
  · evt []
    exact .of_forall fun z => (sub_add_cancel _ _).symm

theorem lead_cap (i) :
    K.g.Dom (diag j v S (swap i)) (j.cap v.a (S.lag + x 1) i)⁻¹ := by
  unfold Task.cap
  split
  · rename_i hj
    cases i using four with
    | zero | one =>
      change K.g.Dom _ 1⁻¹
      simp only [inv_one]
      exact h.diag_bd _
    | angle i =>
      simp only [swap_angle, diag, X.cons_succ, Pi.inv_apply, inv_inv]
      exact (h.chi_short (in_time hx) hj i).1.of_ordinary
  · simpa only [Pi.one_apply, inv_one] using h.diag_bd (swap i)

theorem sewn :
    Sewn j v (draw j v S m) o.B x where
  jac := h.jac_bd hx
  first := h.first_bd hx
  second := h.second_bd hx
  path := fun t => .pi fun i =>
    ((((h.path_high hx i).lower (by decide)).tick (by decide)).mono (h.diag_bd (swap i))) t
  tail := by
    simp only [error_eq]
    refine .add (fun _ => .const _) ((((h.high_y hx).lower (by decide)).tick
      (by decide)).stroke.mono ?_)
    change K.g.Dom _ (j.d v.a (S.lag + x 1) ^ (0.6 : ℝ))
    dominance only [(h.dusk (in_time hx)).small]
  tail_first := h.tail_first hx

end Lane

/-! ## Basis: prices and principal part

Right column units are `Task.scales`, left row units `Task.V`.
Each is symbolic at unit cost. In these units the derivative of
the leading map (`major`) is swap times a diagonal with positive
entries of order one. The residual estimates translate to smallness
of this approximation's error, including at late times where units
may have changed substantially since the seed.
-/

section
variable [Cur] (j : Task) (v : Site) (S : Shape) (m : ℝ)

def row (x : X 4) := j.V v.a (S.lag + x 1)
def col := j.scales v.a S

def charge (x : X 4) (i k : Fin 4) := col j v S x k / row j v S x i

def diagonal (x : X 4) (i : Fin 4) := diag j v S (swap i) * charge j v S x i (swap i)

def major (x : X 4) : Mat 4 := fun i k =>
  if swap i = k then diagonal j v S x i else 0

def minor (x : X 4) : Mat 4 :=
  j.basis v.a (draw j v S m) x - major j v S x

end

section
variable (j : Task) (v : ℋ Site) (S : ℋ Shape) (x : ℋ (X 4))

theorem d_sym :
    ordinary.Sym ⊤ (fun z => j.d v.a (S.lag + z 1)) x 1 (j.d v.a (S.lag + x 1)) := by
  have hl : ordinary.Drift ⊤ (fun z => S.lag + z 1 - v.a) x 1 1 :=
    .sub (.add (.const _) (.coord_self 1 (by simp only [one_mul]; exact .refl))) (.const _)
  unfold Task.d
  split
  · exact (hl.clm (ContinuousLinearMap.mul ℝ ℝ rates.κ)).exp .refl
  · exact .const .refl

theorem ti_sym (i) :
    ordinary.Sym ⊤ (fun z => j.ti v.a (S.lag + z 1) i) x 1 (j.ti v.a (S.lag + x 1) i) := by
  unfold Task.ti
  split
  · exact .mul (.const .refl) ((d_sym j v S x).drift.rpow .refl (d_pos ..) _)
  · exact .const .refl

theorem row_sym (i) :
    ordinary.Sym ⊤ (fun z => row j v S z i) x 1 (row j v S x i) := by
  cases i using four with
  | zero | one => exact .const .refl
  | angle i =>
    simp only [row, Task.V, X.cons_succ]; exact ti_sym ..

theorem col_sym (i) :
    ordinary.Sym ⊤ (fun z => col j v S z i) x 1 (col j v S x i) := by
  cases i using four with
  | zero | one => exact .const .refl
  | angle i =>
    simp only [col, Task.scales, X.cons_succ]
    unfold Task.T
    split
    · exact .const .refl
    · exact ti_sym ..

variable [Climate]

theorem row_pos (i) : Ev (0 < row j v S x i) := by
  cases i using four with
  | zero => exact .all zero_lt_one
  | one => exact (width_ge j).mono fun h => zero_lt_one.trans_le h
  | angle i =>
    simp only [row, Task.V, X.cons_succ]; exact ti_pos ..

theorem col_pos (i) : Ev (0 < col j v S x i) := by
  cases i using four with
  | zero | one => exact .all zero_lt_one
  | angle i =>
    simp only [col, Task.scales, X.cons_succ]; exact T_pos ..

theorem charge_sym (i k) :
    ordinary.Sym ⊤ (fun z => charge j v S z i k) x 1 (charge j v S x i k) :=
  (col_sym ..).div (row_sym ..) .self_norm ((row_pos ..).mono fun h => h.ne')

end

variable [Climate]

theorem diagonal_exact (j : Task) (hj : ¬j.quick)
    (v : ℋ Site) (S : ℋ Shape) (x : ℋ (X 4)) (i) :
    Ev (diagonal j v S x i = 1) := by
  evt [row_pos j v S x i] with hp
  rw [diagonal, charge, ← mul_div_assoc, div_eq_one_iff_eq hp.ne']
  cases i using four with
  | zero | one => exact mul_one _
  | angle i =>
    simp only [diag, col, row, Task.scales, swap_angle, Task.V, X.cons_succ, Task.T, Task.χ,
      ite_eq_right hj, Pi.one_apply, one_mul]

namespace Lane

variable (h : Lane o v V S I m e w)
include h

variable (hx : Ev (x ∈ patch j v S m e w))
include hx

theorem col_bound (i) :
    ordinary.Dom (col j v S x i) 1 := by
  cases i using four with
  | zero | one => exact .refl
  | angle i =>
    simp only [col, Task.scales, X.cons_succ]
    exact h.T_bound hx i

theorem uc_lower (i) :
    ordinary.Dom (1 : ℋ ℝ) (j.uc v.a S x i) := by
  change ordinary.Dom _ (col j v S x i)⁻¹
  dominance only [h.col_bound hx i, col_pos j v S x i]

theorem lead_col (i) :
    ordinary.Dom (diag j v S (swap i) * col j v S x (swap i)) (row j v S x i) ∧
    ordinary.Dom (row j v S x i) (diag j v S (swap i) * col j v S x (swap i)) := by
  cases i using four with
  | zero | one =>
    exact (show ∀ b : ℋ ℝ, ordinary.Dom (b*1) b ∧ ordinary.Dom b (b*1) from
      fun b => by simp only [mul_one]; exact ⟨.refl, .refl⟩) _
  | angle i =>
    simp only [diag, col, row, Task.scales, swap_angle, Task.V, X.cons_succ]
    exact h.chi_scale hx i

theorem diagonal_compare (i) :
    ordinary.Dom (diagonal j v S x i) 1 ∧ ordinary.Dom (1 : ℋ ℝ) (diagonal j v S x i) := by
  unfold diagonal charge
  constructor <;> dominance only [h.lead_col hx i, row_pos j v S x i]

theorem major_sym (i k) :
    ordinary.Sym ⊤ (fun z => major j v S z i k) x 1 1 := by
  unfold major
  split
  · exact (Sym.mul (.const .refl) (charge_sym ..)).mono (h.diagonal_compare hx i).1
  · exact .const .zero

end Lane

/-! ## Basis: residual part and bounds

Residual basis = derivative of residual, times unit conversion.
Use the one-label mask: taking the label derivative leaves only
tangential derivatives, while taking any other still allows a label.
Both claims give smallness including derivatives. They also give
the basis bounds because the major term satisfies even stronger
bounds. Alternatively, use this formula with the high bounds:
no smallness or special mask; through higher tiers.
-/

omit [Climate] in
theorem minor_eq [Cur] {v : Site} {S : Shape} {m : ℝ} {z : X 4}
    (hd : DifferentiableAt ℝ (q j v S m) z) (i k) :
    minor j v S m z i k = pd k (residue j v S m i) z * charge j v S z i k := by
  change pd k (q j v S m) z i * col j v S z k / row j v S z i - major j v S z i k = _
  rw [mul_div_assoc, pd_residue hd]
  unfold major
  split
  · subst k; simp [diagonal, sub_mul, charge]
  · simp [charge]

/-- Mask allowed on this column (already took one derivative). -/
def column (k : Fin 4) := oneU.after [k] (single k)

section
omit [Epoch] [Climate]

theorem tang_column (k) : tang ≤ column k :=
  fun _ hl => Frame.oneU.afterTang k _ hl

theorem column_more (k : Fin 3) : oneU ≤ column k.succ :=
  fun _ hl => Frame.oneU.afterNe (Fin.succ_ne_zero k) _ hl

end

namespace Lane

variable (h : Lane o v V S I m e w)
include h

section
variable (hx : Ev (x ∈ patch j v S m e w))
include hx

theorem minor_local (i k) :
    Ev ((fun z => minor j v S m z i k) =ᶠ[𝓝 x]
      (fun z => pd k (residue j v S m i) z * charge j v S z i k)) := by
  evt [h.rule hx] with hg
  have hd : CAt 1 (q j v S m) x := hg.reg.lower le_top
  exact (hd.ev (by simp)).mono fun z hz => minor_eq hz.diff1 i k

theorem minor_low (i k)
    {ε : ℋ ℝ} (hr : ordinary.Drift 64 (residue j v S m i) x (j.uc v.a S x)
      (ε * row j v S x i) oneU) :
    ordinary.Sym 26 (fun z => minor j v S m z i k) x (j.uc v.a S x) ε (column k) := by
  have hd := hr.pd_mask (l := 26) (m' := column k) k (by decide) (fun _ h => h)
  have hc := ((charge_sym j v S x i k).cost (h.uc_lower hx))
  refine ((hd.mul ((hc.lower le_top).mask le_top)).mono ?_).congr (h.minor_local hx i k)
  change ordinary.Dom (ε * row j v S x i * (col j v S x k)⁻¹ * _) ε
  unfold charge
  dominance only

theorem minor_small :
    ∃ ε : ℋ ℝ, Tiny ε ∧ ∀ i k,
      ordinary.Sym 26 (fun z => minor j v S m z i k) x (j.uc v.a S x) ε (column k) := by
  obtain ⟨ε, hε, hr⟩ := h.residual_low hx
  exact ⟨ε, hε, fun i k => h.minor_low hx i k (hr i)⟩

theorem minor_high (i k) :
    o.B.Ink 59 104 (fun z => minor j v S m z i k) x 1 1 := by
  have hd := (h.residual_high hx i).pd (n := 59) k
  have hc := Ink.of_sym (B := o.B) (n := 59) (i := 0) (charge_sym j v S x i k).of_ordinary
  refine ((hd.mul hc).mono ?_).congr (h.minor_local hx i k)
  change K.g.Dom (row j v S x i * 1 * _) 1
  unfold charge
  dominance only [h.col_bound hx k]

omit h hx [Climate] in
theorem basis_eq [Cur] (j : Task) (v : Site) (S : Shape) (m : ℝ) (z : X 4) (i k) :
    j.basis v.a (draw j v S m) z i k = minor j v S m z i k + major j v S z i k :=
  (sub_add_cancel _ _).symm

theorem basis_low (i k) :
    ordinary.Sym 26 (fun z => j.basis v.a (draw j v S m) z i k)
      x (j.uc v.a S x) 1 (column k) := by
  obtain ⟨ε, hε, hm⟩ := h.minor_small hx
  simp only [basis_eq]
  exact ((hm i k).mono (by dominance only [hε])).add
    ((((h.major_sym hx i k).cost (h.uc_lower hx)).lower le_top).mask le_top)

theorem basis_high :
    o.B.Ink 35 500 (j.basis v.a (draw j v S m)) x 1 1 := by
  refine Ink.pi fun i => Ink.pi fun k => ?_
  simp only [basis_eq]
  exact (((h.minor_high hx i k).lower (by decide)).tick (by decide)).add
    (.of_sym (h.major_sym hx i k).of_ordinary)

/-! ### Extras

In long wide corridors (`settled`), major term is exactly swap.
In short wide ones (`steep`), a depth gain in screen entries
of the label column (they come from the angular residual).
-/

omit h hx [Climate] in
def permuted : Mat 4 :=
  fun i k => if i = swap k then 1 else 0

omit h hx in
theorem major_exact (hj : ¬j.quick) (v : ℋ Site) (S : ℋ Shape) :
    Ev (∀ z, major j v S z = permuted) := by
  refine Ev.forall_iff.mpr fun z => ?_
  have hd : Ev (∀ i, diagonal j v S z i = 1) :=
    Filter.eventually_all.mpr (diagonal_exact j hj v S z)
  evt [hd]
  ext i k
  have he : swap i = k ↔ i = swap k := swap.eq_symm_apply.symm
  simp only [major, permuted, hd, he]

theorem settled (hj : j = .wide) :
    Settled v.a (draw j v S m) x := by
  have hq : ¬j.quick := by rw [hj]; decide
  obtain ⟨ε, hε, hm⟩ := h.minor_small hx
  have hs (i k) : ordinary.Sym 26
      (fun z => (j.basis v.a (draw j v S m) z - permuted) i k)
      x (j.uc v.a S x) ε (column k) := by
    refine (hm i k).congr ?_
    evt [major_exact hq v S] with he
    refine Eventually.of_forall fun z => ?_
    change _ = minor j v S m z i k
    rw [minor, he]
  subst j
  exact ⟨ε, cv_zero_iff.mpr hε,
    Sym.pi (fun i => Sym.pi fun k => (hs i k).mask (tang_column k)),
    fun i k => (hs i k.succ).mask (column_more k)⟩

omit h hx [Climate] in
theorem uc_fast (j : Task) (hj : j.quick) [Cur] (v : Site) (S : Shape) (x : X 4) :
    j.uc v.a S x = 1 := by
  ext i
  cases i using four with
  | zero | one => exact inv_one
  | angle i => simp [Task.uc, Task.scales, Task.T, hj]

theorem steep_fast (hj : j.quick) (i) :
    ordinary.Sym 4 (fun z => j.basis v.a (draw j v S m) z (screen i) 0)
      x 1 (j.d v.a S.lag ^ (0.1 : ℝ)) tang := by
  have ht := h.d_lag (in_time hx) hj
  have hm := h.minor_low hx _ 0 (h.transverse_low hx i)
  simp only [uc_fast, hj] at hm
  simp only [basis_eq, major, screen.eq_succ, swap_angle, ite_eq_right (Fin.succ_ne_zero _), add_zero]
  exact ((hm.lower (by decide)).mask (tang_column 0)).mono
    (by dominance only [ht, d_pos j v.a (S.lag + x 1), d_pos j v.a S.lag])

theorem steep (hj : j = .short) :
    Steep v.a (draw j v S m) x := by
  subst j
  exact h.steep_fast hx rfl

omit h hx [Climate] in
theorem major_det [Cur] (j : Task) (v : Site) (S : Shape) (x : X 4) :
    (major j v S x).det = - ∏ i, diagonal j v S x i := by
  have he : (major j v S x).toMatrix =
      (Matrix.diagonal (diagonal j v S x)).submatrix id swap := by
    ext i k
    have eq : swap i = k ↔ i = swap k := swap.eq_symm_apply.symm
    change major j v S x i k = Matrix.diagonal _ i (swap k)
    simp only [major, Matrix.diagonal_apply, eq]
  rw [Mat.det, he, Matrix.det_permute', Matrix.det_diagonal,
    Equiv.Perm.sign_swap zero_ne_one]
  simp

/-- Uniform nondegeneracy by small perturbation. -/
theorem tight :
    ordinary.Dom (1 : ℋ ℝ) (j.basis v.a (draw j v S m) x).det := by
  have hd : ordinary.Dom (1 : ℋ ℝ) (major j v S x).det := by
    simp only [major_det, Fin.prod_univ_four]
    have r := fun i => (h.diagonal_compare hx i).2
    dominance only [r 0, r 1, r 2, r 3]
  obtain ⟨ε, he, hm⟩ := h.minor_small hx
  have hb : ordinary.Dom (j.basis v.a (draw j v S m) x) 1 :=
    .pi fun i => .pi fun k => (h.basis_low hx i k).val
  have ha : ordinary.Dom (major j v S x) 1 :=
    .pi fun i => .pi fun k => (h.major_sym hx i k).val
  have hs := hb.det_sub ha (b := ε) (.pi fun i => .pi fun k => (hm i k).val)
  dominance only [hd, hs, he]

/-! ## Assembly -/

theorem builds :
    Builds j v.a (draw j v S m) o.B x where
  low := Sym.pi fun i => Sym.pi fun k =>
    ((h.basis_low hx i k).mask (tang_column k)).of_ordinary
  more i k := ((h.basis_low hx i k.succ).mask (column_more k)).of_ordinary
  tight := (h.tight hx).of_ordinary
  future := Dom.refl.congr_right ((h.future hx).mono fun h => h.symm)
  basis := h.basis_high hx
  path i := (((h.path_high hx i).lower (by decide)).tick (by decide)).mono (h.lead_cap hx i)
  growth := h.growth _ (in_time hx)
  quick hj := (h.quick _ (in_time hx) (by rw [hj]; rfl)).congr (.all (by intro; abel))

end

omit [Climate] in
theorem of_dom (hx : Ev (x ∈ (draw j v S m).dom)) : Ev (x ∈ patch j v S m e w) :=
  h.enter (hx.mono fun hx => hem_dom _ _ _ hx)

theorem hemmed (ha : Ev (v.active = true)) : Hemmed o v V (draw j v S m) where
  venue := h.map_hem
  clock _ := .all fun _ _ => rfl
  sewn _ hx := h.sewn (h.enter hx)
  middle _ hx := h.middle (h.enter hx) ha
  compare _ _ hx hu := h.compare ha (h.of_dom hx) hu

theorem done (he : Extended (o.panel v (draw j v S m))) :
    Done o v V (draw j v S m) where
  toExtended := he
  shape := h.straight
  venue := h.map_hem.mono fun hm _ hx => hm (hem_dom _ _ _ hx)
  builds _ hx := h.builds (h.of_dom hx)
  active := h.hemmed
  settled _ hx := h.settled (h.of_dom hx)
  steep _ hx := h.steep (h.of_dom hx)
  close _ hx := ⟨(h.low_z (h.of_dom hx)).val, (h.low_y (h.of_dom hx)).val⟩
  dusk _ hx := h.dusk (in_time (h.of_dom hx))

end Lane

/-- Tail front construction. -/
public theorem writes : writer.OK := by
  intro _ _ _ _ _ _ _ _ _ h he
  exact h.done he

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu
