module
public import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Farm
public import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Wheel
import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Support
import OAI.NumberTheory.BSD.RADCOM.C05.Post.BorderBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Post.CarrierBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult

namespace Wheel

variable (w : Wheel)

/-- Dial for stabilizing the target. -/
def td (q : QCol ℕ) (L : ℝ) : Dial :=
  ⟨q, w.N - L⟩

/-- Dial for stabilizing the source. -/
def sd (q : QCol ℕ) (L : ℝ) : Dial :=
  ⟨(w.N : ℝ) • (L⁻¹ • q), (w.N : ℝ)^2 * L⁻¹ - w.N⟩

variable {L : ℝ}

theorem sd_bound (pos : 0 < L) (lt : L < 1) (b : Border) :
    0 < (w.sd 0 L).K b ∧ ((w.sd 0 L).K b)⁻¹ ≤ w.d := by
  have ed : w.d⁻¹ = w.N * ((w.N : ℝ) - 1) := by
    rw [d, inv_div, H, div_inv_eq_mul, mul_comm]
  have le : w.d⁻¹ ≤ (w.sd 0 L).K b := by
    simp only [ed, sd, Dial.K, smul_zero, HMat.quad_zero, sub_zero]
    rw [mul_sub, mul_one, ← sq]
    exact sub_le_sub (le_mul_of_one_le_right (sq_nonneg _) (by
      simpa using one_div_le_one_div_of_le pos lt.le)) le_rfl
  have pos' := (inv_pos_of_pos w.d_pos).trans_le le
  exact ⟨pos', (inv_le_comm₀ pos' w.d_pos).mpr le⟩

private theorem width_aux (x y z : QCol ℕ) (n h r s : ℝ)
    (pn : 0 < n) (ph : 0 < h) (pr : 0 < r) (ps : 0 < s)
    (er : r = n - h) (es : h * s = n * r) (ey : h • y = n • x) :
    h⁻¹ • x.cov + r⁻¹ • (x + z).cov = s⁻¹ • (y + z).cov + n⁻¹ • z.cov := by
  have iy : y = (n * h⁻¹) • x := by qmat [ey, ph]
  have ixy : s⁻¹ * (n * h⁻¹) = r⁻¹ := by qmat [es, ph, ps, pr]
  have ix : h⁻¹ + r⁻¹ = r⁻¹ * n * h⁻¹ := by qmat [er, ph, pr]
  have iz : r⁻¹ = s⁻¹ + n⁻¹ := by qmat [er, es, pn, pr, ps]
  rw [iy]
  hmat [ixy, ix, iz]

theorem compare {i j : Stage} {q : QCol ℕ} (pos : 0 < L)
    (e : i.border.Update j.border q L⁻¹)
    (kt : 0 < (w.td q L).K i.border) :
    0 < (w.sd q L).K j.border ∧
      ((w.td q L).stage i w.e 0).border.A =
        ((w.sd q L).stage j w.e 0).border.A + w.gap ∧
      w.N * ((w.td q L).stage i w.e 0).border.μ =
        L * ((w.sd q L).stage j w.e 0).border.μ := by
  let t := 1 + L⁻¹ * i.border.D.quad q
  have pt : 0 < t := e.pos
  have ek : (w.td q L).K i.border = w.N - L * t := by
    simp only [td, Dial.K, t]
    qmat [pos]
  have sk : (L * t) * (w.sd q L).K j.border = w.N * (w.td q L).K i.border := by
    simp only [td, sd, Dial.K, t]
    hmat [e.Dq, pos]
  have ks : 0 < (w.sd q L).K j.border :=
    (mul_pos_iff_of_pos_left (mul_pos pos pt)).mp (sk.symm ▸ mul_pos w.pos kt)
  refine ⟨ks, ?_, ?_⟩
  · rw [Dial.stage_A, Dial.stage_A, e.A, add_assoc (_ - _), sub_add_eq_add_sub,
      add_sub_assoc, add_right_inj, eq_sub_iff_add_eq', ← QMat.cov_neg,
      show L⁻¹ / (1 + L⁻¹ * i.border.D.quad q) = (L * t)⁻¹ by rw [mul_inv, div_eq_mul_inv]]
    refine width_aux _ (-(j.border.C * (w.sd q L).z)) _ _ _ _ _
      w.pos (mul_pos pos pt) kt ks ek sk ?_
    simp only [sd, t]
    qmat [pos, e.Cq]
  · rw [Dial.stage_μ, Dial.stage_μ, e.μ]
    dsimp only [t] at sk
    qmat [sk]

end Wheel

open Energy Orchard

variable {T : Tower} {C : Sheet} {W : World T C} {v : Dims kindBlocks} {G : Grove C v}
variable [C.Tensor] [C.Length]

/-- Wheel chosen per shot range. -/
structure Rig (F : Farm W G) (i : G.Tree W) (b : kindBlocks) (R : ℝ) where
  w : Wheel
  kit : w.Kit W G.carrier
  fresh : w.e ∉ i.axes
  mem : w.e ∈ G.work
  kind : W.k w.e = b
  bound : ∀ u : v b → ℝ, ‖u‖ ≤ R → i.border.D.quad (G.coords.col b u) ≤ w.N - (1:ℝ)

namespace Rig

theorem nonempty (F : Farm W G) (kits : ∀ w : Wheel, Nonempty (w.Kit W G.carrier))
    (i : G.Tree W) (b : kindBlocks) (R : ℝ) : Nonempty (Rig F i b R) := by
  obtain ⟨e, ⟨he, hb⟩, hn⟩ := (F.ok.infinite b).exists_notMem_finset i.axes
  have hc : Continuous (fun u => i.border.D.quad (G.coords.col b u)) := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_closedBall 0 R).bddAbove_image hc.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (M + 1))
  rw [max_lt_iff] at hN
  let w : Wheel := ⟨e, N, by exact_mod_cast hN.1⟩
  exact ⟨w, (kits w).some, hn, he, hb, fun u hu =>
    le_trans (hM ⟨u, by simpa [Metric.mem_closedBall] using hu, rfl⟩)
      (le_sub_iff_add_le.mpr hN.2.le)⟩

variable {F : Farm W G} {i : G.Tree W} {b : kindBlocks} {R : ℝ}
variable (g : Rig F i b R)

def s : Finset ℕ := insert g.w.e i.axes

theorem mem_s : g.w.e ∈ g.s := Finset.mem_insert_self ..

theorem pool : g.w.e ∈ W.pool := F.ok.sub g.mem

theorem above : W.Above i.axes g.s :=
  ⟨by
    rw [World.Has, s, Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨g.pool, F.has i⟩,
  Finset.subset_insert ..⟩

theorem carrier : G.carrier.Valid W g.s :=
  (F.carrier i).mono g.above

theorem pin (u) : W.k.Pin G.coords.axes (W.k g.w.e) (G.coords.col b u) := by
  rw [g.kind]
  exact F.ok.coords.pin b u

/-- Stabilization of a shifted stage, using no shear. -/
def tune (X : Form v) (d : Dial) : Border :=
  (d.stage (weather i X) g.w.e 0).border

/-- Stabilized target of a shot. -/
def tgt (c : Shot v b) : Border :=
  g.tune c.X (g.w.td (G.coords.col b c.u) c.L)

/-- Stabilized source of a shot. -/
def src (c : Shot v b) : Border :=
  g.tune c.src (g.w.sd (G.coords.col b c.u) c.L)

def Reached (X : Form v) (B : Border) : Prop :=
  (weather i X).To W.k G.work G.coords.axes ⟨g.s, B⟩

structure Pair (c : Shot v b) : Prop where
  range : F.shift.Range R c
  tgt : g.Reached c.X (g.tgt c)
  src : g.Reached c.src (g.src c)
  width : (g.tgt c).A = (g.src c).A + g.w.gap
  ratio : g.w.N * (g.tgt c).μ = c.L * (g.src c).μ

variable {u : v b → ℝ} {L : ℝ} {X : Form v} {c : Shot v b}

theorem td_base (hu : ‖u‖ ≤ R) (lt : L < 1) :
    0 < (g.w.td (G.coords.col b u) L).K i.border :=
  sub_pos.mpr ((g.bound u hu).trans_lt (by change _ < _ - L; gcongr))

variable [HMat.RegionTheory]

theorem td_shift (hu : ‖u‖ ≤ R) (lt : L < 1) (hx : 0 ≤ X) :
    0 < (g.w.td (G.coords.col b u) L).K (weather i X).border := by
  have h := (F.stage i).flowable
  have hle := h.D_anti (.zero _) (F.push hx).nonneg
  rw [h.flow_zero] at hle
  exact sub_pos.mpr <| (HMat.quad_le hle _).trans_lt (sub_pos.mp (g.td_base hu lt))

theorem pair (h : F.shift.Range R c) : g.Pair c := by
  have kt := g.td_shift h.le h.lt h.tgt.1
  have hz := g.pin c.u
  have e : (weather i c.X).border.Update (weather i c.src).border
      (G.coords.col b c.u) c.L⁻¹ :=
    (F.stage i).flowable.update (F.push h.tgt.1).input (F.push h.src.1).input hz.rows
      (by rw [Shot.src, map_add, map_smul, G.coords.lift_sq])
  obtain ⟨ks, width, ratio⟩ := g.w.compare h.pos e kt
  refine ⟨h, ?_, ?_, width, ratio⟩
  · exact (g.w.td _ _).to_stage (F.weather_valid i h.tgt.1) g.mem g.fresh hz kt .zero
  · exact (g.w.sd _ _).to_stage (F.weather_valid i h.src.1) g.mem g.fresh
      ((hz.smul _).smul _) ks .zero

/-! ### Realization in a common extended stage -/

/-- Extend with given shear: effect on center at zero, and mass formula
at any shift. -/
theorem tree (d : Dial) (hz : W.k.Pin G.coords.axes (W.k g.w.e) d.z)
    (hd : 0 < d.K i.border)
    {a} (ha : W.k.Pin G.coords.axes (W.k g.w.e) a) :
    ∃ j : G.Tree W, i ≤ j ∧ j.axes = g.s ∧
      j.border.A = i.border.A +
        (d.K i.border)⁻¹ • (-(i.border.C * d.z) + QMat.unitCol g.w.e).cov ∧
      ∀ X, 0 ≤ X → ∀ U, F.shift.r X j U =
        (g.tune X (d.move a (G.coords.lift X))).mass g.s U.val := by
  have step := d.to_stage (F.stage i) g.mem g.fresh hz hd ha
  refine ⟨i.advance step, Grove.Tree.le_advance step, rfl, d.stage_A .., ?_⟩
  intro X hx U
  have eq : weather (i.advance step) X =
      (d.move a (G.coords.lift X)).stage (weather i X) g.w.e a :=
    d.flow (F.stage i).flowable (F.push hx).input hz.rows hd ha.rows _
  rw [Farm.r_eq, eq]
  rfl

open scoped Matrix

theorem target (hu : ‖u‖ ≤ R) (lt : L < 1) (a : v b → ℝ) :
    ∃ j : G.Tree W, i ≤ j ∧ j.axes = g.s ∧
      ∀ c : Shot v b, 0 ≤ c.X →
        c.u - u = (c.X b).mat *ᵥ a → L - c.L = c.X.ev b a a →
        ∀ U, F.shift.r c.X j U = (g.tgt c).mass g.s U.val := by
  obtain ⟨j, le, ej, _, hm⟩ := g.tree (g.w.td (G.coords.col b u) L)
    (g.pin u) (g.td_base hu lt) (g.pin a)
  refine ⟨j, le, ej, fun c hx eu eL U => ?_⟩
  have ed : (g.w.td (G.coords.col b u) L).move (G.coords.col b a) (G.coords.lift c.X) =
      g.w.td (G.coords.col b c.u) c.L := by
    simp only [Wheel.td, Dial.move, G.coords.lift_mul_col, G.coords.lift_quad_col,
      ← eu, ← eL, map_sub, add_sub_cancel, sub_add_sub_cancel]
  rw [hm _ hx, ed, tgt]

theorem source (hx : 0 ≤ c.src)
    {a} (pos : 0 < L) (lt : L < 1)
    (eu : c.L⁻¹ • c.u = (c.src b).mat *ᵥ a)
    (eL : c.L⁻¹ - L⁻¹ = c.src.ev b a a) :
    ∃ j : G.Tree W, i ≤ j ∧ j.axes = g.s ∧
      (∃ t, 0 < t ∧ t ≤ g.w.d ∧ j.border.A = i.border.A + t • g.w.axis) ∧
      ∀ U, F.shift.r c.src j U = (g.src c).mass g.s U.val := by
  have ez : (g.w.sd 0 L).z = 0 := by simp [Wheel.sd]
  obtain ⟨hk, hd⟩ := g.w.sd_bound pos lt i.border
  obtain ⟨j, le, ej, ea, hm⟩ := g.tree (g.w.sd 0 L) (by rw [ez]; exact .zero) hk
    ((g.pin a).smul (g.w.N : ℝ))
  refine ⟨j, le, ej, ⟨_, inv_pos_of_pos hk, hd, ?_⟩, fun U => ?_⟩
  · simpa only [ez, QMat.mul_zero, neg_zero, zero_add, Wheel.axis] using ea
  have ed : (g.w.sd 0 L).move ((g.w.N : ℝ) • G.coords.col b a) (G.coords.lift c.src) =
      g.w.sd (G.coords.col b c.u) c.L := by
    apply Dial.ext
    · rw [Dial.move_z, ez, zero_add, QMat.mul_smul, G.coords.lift_mul_col, ← eu, map_smul]
      rfl
    · simp only [Dial.move_k, Wheel.sd]
      hmat [eL, G.coords.lift_quad_col c.src b a]
  rw [hm _ hx, ed, src]

end Rig
end OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult
