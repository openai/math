module
public import OAI.MathematicalPhysics.NewtonianGravity.Scalar
public import OAI.MathematicalPhysics.NewtonianGravity.Mismatch
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Leg clearance tests

Paper I §B. The tests are open, and invariant under time reversal,
change of units, row rescaling (positive for the first row) and
adding a multiple of the first row to the second. As usual we
consider positive masses and durations.
-/

public section

open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
open Filter

namespace OAI.MathematicalPhysics.NewtonianGravity.One
open SiteRow

variable {p : ℕ} {l : Leg p}

local notation "Row" => SiteRow (Fin p)
local notation "Fields" => SiteRow (StationIx p)

/-! ### Invariances -/

private lemma det_scale {x y z w a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : x*w - y*z ≠ 0) :
    a*x * (b*w) - a*y * (b*z) ≠ 0 := by
  rw [show a*x * (b*w) - a*y * (b*z) = a*b * (x*w - y*z) by ring]
  exact mul_ne_zero (mul_ne_zero ha hb) h

private lemma det_row {x y z w b : ℝ} (hb : b ≠ 0) (c : ℝ)
    (h : x*w - y*z ≠ 0) :
    x * (b*w + c*z) - (b*y + c*x) * z ≠ 0 := by
  rw [show x * (b*w + c*z) - (b*y + c*x) * z = b * (x*w - y*z) by ring]
  exact mul_ne_zero hb h

namespace VisitTest

lemma scale {m : Mass (StationIx p)} {i} {R T : Row}
    (h : VisitTest m i R T) {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    VisitTest m i (SiteRow.scale a b R) (SiteRow.scale a b T) where
  gap_pos j := mul_pos ha (h.gap_pos j)
  gap_det hjk := det_scale ha.ne' ha.ne' (h.gap_det hjk)
  mom_ne j := mul_ne_zero hb (h.mom_ne j)
  rel_ne j := by rw [relPos_scale]; exact mul_ne_zero ha.ne' (h.rel_ne j)
  rel_dist := by
    simp only [relPos_scale, abs_mul, abs_of_pos ha]
    exact fun _ _ e => h.rel_dist (mul_left_cancel₀ ha.ne' e)
  rel_det j := by
    simp only [relPos_scale, relVel_scale]
    exact det_scale ha.ne' hb (h.rel_det j)

lemma row {m : Mass (StationIx p)} {i} {R T : Row}
    (h : VisitTest m i R T) {b : ℝ} (hb : b ≠ 0) (c : ℝ) :
    VisitTest m i R (b • T + c • R) where
  gap_pos := h.gap_pos
  gap_det hjk := det_row hb c (h.gap_det hjk)
  mom_ne := h.mom_ne
  rel_ne := h.rel_ne
  rel_dist := h.rel_dist
  rel_det j := by
    simp only [map_add, map_smul, smul_eq_mul]
    exact det_row hb c (h.rel_det j)

lemma reverse {m : Mass (StationIx p)} {i} {R T : Row}
    (h : VisitTest m i R T) : VisitTest m i (rev R) (rev T) :=
  h.scale zero_lt_one (neg_ne_zero.mpr one_ne_zero)

end VisitTest

namespace Leg
variable {m : Mass (SplitIx p)}

lemma apart_reverse (i j) : l.reverse.Apart i j ↔ l.Apart i j := by
  rw [Apart, reverse_src, reverse_dst, and_comm, Apart]

namespace Safe

lemma scale {R T : Fields} (h : l.Safe m R T)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    l.Safe m (SiteRow.scale a b R) (SiteRow.scale a b T) where
  velocities := by
    simp only [vel_scale]
    exact fun _ _ e => h.velocities (mul_left_cancel₀ hb e)
  velocity_ne i := by rw [vel_scale]; exact mul_ne_zero hb (h.velocity_ne i)
  origin i := by
    simp only [pos_scale, vel_scale]
    exact det_scale ha hb (h.origin i)
  det ij := by
    simp only [gap_scale, vel_scale, ← mul_sub]
    exact det_scale ha hb (h.det ij)

private lemma row_sub (x y z w b c : ℝ) :
    (b*x + c*y) - (b*z + c*w) = b*(x-z) + c*(y-w) := by ring

lemma row {R T : Fields} (h : l.Safe m R T)
    {b : ℝ} (hb : b ≠ 0) (c : ℝ) :
    l.Safe m R (b • T + c • R) where
  velocities := h.velocities
  velocity_ne := h.velocity_ne
  origin i := by
    simp only [map_add, map_smul, smul_eq_mul]
    exact det_row hb c (h.origin i)
  det ij := by
    simp only [map_add, map_smul, smul_eq_mul, row_sub]
    exact det_row hb c (h.det ij)

lemma reverse {R T : Fields} (h : l.Safe m R T) :
    l.reverse.Safe m (rev R) (rev T) :=
  let h' := h.scale one_ne_zero (neg_ne_zero.mpr one_ne_zero)
  ⟨h'.velocities, h'.velocity_ne, h'.origin,
    fun ij => h'.det ((apart_reverse ..).mp ij)⟩

private lemma det_motion {x y z w : ℝ} (t : ℝ) (h : x*w - y*z ≠ 0) :
    (x + t*z) * w - (y + t*w) * z ≠ 0 := by
  rw [show (x + t*z) * w - (y + t*w) * z = x*w - y*z by ring]
  exact h

private lemma gap_motion_sub (x y z w u t : ℝ) :
    (x + t*(z-u)) - (y + t*(w-u)) = x-y + t*(z-w) := by ring

lemma arrive {R T : Row} {t : ℝ}
    (h : l.Safe m (l.departS m t R) (l.departS m t T)) (hm : m.Pos) :
    l.Safe m (l.arriveS m t R) (l.arriveS m t T) where
  velocities := by simp only [vel_motion]; exact h.velocities
  velocity_ne i := by rw [vel_motion]; exact h.velocity_ne i
  origin i := by
    simp only [l.pos_motion hm, vel_motion]
    exact det_motion _ (h.origin i)
  det ij := by
    simp only [gap_motion, vel_motion, gap_motion_sub]
    exact det_motion _ (h.det ij)

end Safe

namespace GoodTest

variable {t : ℝ} {R T : SiteRow (Fin p)}

lemma time_pos (h : l.GoodTest m t R T) : 0 < t :=
  h.regular.time_pos

lemma scale (h : l.GoodTest m t R T) (hm : m.Pos)
    {a b s : ℝ} (hs : Gain.Rescale a b t s) :
    l.GoodTest m s (SiteRow.scale a b R) (SiteRow.scale a b T) where
  src := h.src.scale hs.left_pos hs.right_pos.ne'
  dst := by
    rw [l.S_scale hm hs, l.S_scale hm hs]
    exact h.dst.scale hs.left_pos hs.right_pos.ne'
  safe := by
    rw [l.departS_scale hm hs, l.departS_scale hm hs]
    exact h.safe.scale hs.left_pos.ne' hs.right_pos.ne'
  regular := by
    rw [oneDim_scale]
    simpa only [mul_zero] using h.regular.scale hm hs

lemma row (h : l.GoodTest m t R T) {b : ℝ} (hb : b ≠ 0) (c : ℝ) :
    l.GoodTest m t R (b • T + c • R) where
  src := h.src.row hb c
  dst := by simp only [map_add, map_smul]; exact h.dst.row hb c
  safe := by simp only [map_add, map_smul]; exact h.safe.row hb c
  regular := h.regular

lemma rows (h : l.GoodTest m t R T) (hm : m.Pos)
    {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) (c : ℝ) :
    l.GoodTest m t (a • R) (b • T + c • R) := by
  have hs : Gain.Rescale a a t t := ⟨ha, ha, mul_comm t a⟩
  simpa only [scale_same, smul_smul, div_mul_cancel₀ _ ha.ne'] using
    (h.scale hm hs).row (div_ne_zero hb ha.ne') (c/a)

lemma smul (h : l.GoodTest m t R T) (hm : m.Pos)
    {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    l.GoodTest m t (a • R) (b • T) := by
  simpa only [zero_smul, add_zero] using h.rows hm ha hb 0

lemma reverse (h : l.GoodTest m t R T) (hm : m.Pos) :
    l.reverse.GoodTest m t (rev (l.S m t R)) (rev (l.S m t T)) where
  src := by rw [reverse_src]; exact h.dst.reverse
  dst := by
    rw [reverse_dst, l.S_reverse hm h.time_pos, l.S_reverse hm h.time_pos]
    exact h.src.reverse
  safe := by
    rw [l.departS_reverse hm h.time_pos, l.departS_reverse hm h.time_pos]
    exact (h.safe.arrive hm).reverse
  regular := by
    rw [oneDim_rev, ← transfer_oneDim]
    exact h.regular.reverse hm

lemma reverse_step (h : l.GoodTest m t R T) (hm : m.Pos) {g : Gain} (hg : g.Pos) :
    l.reverse.GoodTest m (t/g.time)
      (rev (l.stepS m g t R)) (rev (l.stepS m g t T)) := by
  rw [stepS_apply, stepS_apply, rev_scale, rev_scale]
  exact (h.reverse hm).scale hm (hg.rescale_inv t)

/-! ### Velocity tests -/

lemma endVS_pos (h : l.GoodTest m t R T) :
    0 < l.sign * l.endVS t R := by
  rw [endVS_apply, ← mul_assoc, ← mul_div_assoc, sign_mul_self]
  exact mul_pos (one_div_pos.mpr h.time_pos) (h.src.gap_pos _)

lemma splitVS_pos (h : l.GoodTest m t R T) (hm : m.Pos) :
    0 < l.sign * l.splitVS m t R := by
  rw [l.splitVS_eq hm h.time_pos, ← mul_assoc, ← mul_div_assoc, sign_mul_self]
  exact mul_pos (one_div_pos.mpr h.time_pos) (h.dst.gap_pos _)

lemma endVS_ne (h : l.GoodTest m t R T) : l.endVS t R ≠ 0 :=
  right_ne_zero_of_mul h.endVS_pos.ne'

lemma splitVS_ne (h : l.GoodTest m t R T) (hm : m.Pos) : l.splitVS m t R ≠ 0 :=
  right_ne_zero_of_mul (h.splitVS_pos hm).ne'

private lemma endVS_gap (x : Row) :
    l.endVS t x = t⁻¹ * (gap l.dst x - gap l.src x) :=
  rfl

private lemma det_split {x y z w a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : x*w - y*z ≠ 0) :
    a*(b*x + z) * (b*y) - a*(b*y + w) * (b*x) ≠ 0 := by
  rw [show a*(b*x + z)*(b*y) - a*(b*y + w)*(b*x) = -(a*b*(x*w-y*z)) by ring]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha hb) h)

lemma det_ne (h : l.GoodTest m t R T) (hm : m.Pos) :
    l.splitVS m t R * l.endVS t T - l.splitVS m t T * l.endVS t R ≠ 0 := by
  obtain ⟨j, hj⟩ := Y.exists_other _ l.dst_ne_src
  have d := h.src.rel_det j
  simp only [relPos_apply, relVel_apply, hj] at d
  rw [splitVS_apply, splitVS_apply, endVS_gap, endVS_gap]
  exact det_split (l.recoil_pos hm).ne' (inv_ne_zero h.time_pos.ne') d

end GoodTest
end Leg

/-! ### Stability -/

mk_iff_of_inductive_prop OAI.MathematicalPhysics.NewtonianGravity.One.VisitTest
    OAI.MathematicalPhysics.NewtonianGravity.One.visitTest_iff
mk_iff_of_inductive_prop OAI.MathematicalPhysics.NewtonianGravity.One.Leg.Safe
    OAI.MathematicalPhysics.NewtonianGravity.One.Leg.safe_iff

variable {A : Type*} {F : Filter A}
local notation:50 f " →ₜ " x:51 => Tendsto f F (𝓝 x)

private lemma tendsto_map {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y)
    {f : A → X} {x : X} (hf : f →ₜ x) :
    (fun a => L (f a)) →ₜ L x :=
  (L.continuous.tendsto _).comp hf

private lemma eventually_injective {ι : Type} [Finite ι] {f : A → ι → ℝ} {x : ι → ℝ}
    (h : Function.Injective x) (hf : ∀ i, (fun a => f a i) →ₜ x i) :
    ∀ᶠ a in F, Function.Injective (f a) := by
  have aux (g : ι → ℝ) :
      Function.Injective g ↔ ∀ i j, i ≠ j → g i ≠ g j :=
    ⟨fun hg _ _ => hg.ne, fun hg _ _ e => of_not_not fun n => hg _ _ n e⟩
  simp only [aux, eventually_all]
  intro i j hij
  simpa only [sub_ne_zero] using
    ((hf i).sub (hf j)).eventually_ne (sub_ne_zero.mpr (h.ne hij))

private lemma eventually_det {f g h k : A → ℝ} {x y z w : ℝ}
    (hf : f →ₜ x) (hg : g →ₜ y) (hh : h →ₜ z) (hk : k →ₜ w) (d : x*w - y*z ≠ 0) :
    ∀ᶠ a in F, f a * k a - g a * h a ≠ 0 :=
  ((hf.mul hk).sub (hg.mul hh)).eventually_ne d

lemma VisitTest.eventually {m : A → Mass (StationIx p)} {i} {R T : A → Row}
    {m₀ : Mass (StationIx p)} {R₀ T₀ : Row}
    (h : VisitTest m₀ i R₀ T₀) (hp : m₀.Pos)
    (hm : m →ₜ m₀) (hR : R →ₜ R₀) (hT : T →ₜ T₀) :
    ∀ᶠ a in F, VisitTest (m a) i (R a) (T a) := by
  have hv {r : A → Row} {x : Row} (hr : r →ₜ x) (j) :
      (fun a => relVel (m a) i j (r a)) →ₜ relVel m₀ i j x :=
    tendsto_of_cd (hm.prodMk_nhds hr) (fun y => relVel y.1 i j y.2)
      (cd_relVel i j contDiffAt_fst contDiffAt_snd hp)
  have hq {r : A → Row} {x : Row} (hr : r →ₜ x) (j) :
      (fun a => (r a).1 j) →ₜ x.1 j :=
    tendsto_map (gap (some j)) hr
  simp only [visitTest_iff, eventually_and, eventually_all]
  exact ⟨fun j => (hq hR j).eventually (lt_mem_nhds (h.gap_pos j)),
    fun {j k} hjk => eventually_det (hq hR j) (hq hT j) (hq hR k) (hq hT k) (h.gap_det hjk),
    fun j => (tendsto_map (mom (some j)) hR).eventually_ne (h.mom_ne j),
    fun j => (tendsto_map (relPos i j) hR).eventually_ne (h.rel_ne j),
    eventually_injective h.rel_dist (fun j => (tendsto_map (relPos i j) hR).abs),
    fun j => eventually_det (tendsto_map (relPos i j) hR) (tendsto_map (relPos i j) hT)
      (hv hR j) (hv hT j) (h.rel_det j)⟩

namespace Leg

variable {m : A → Mass (SplitIx p)} {m₀ : Mass (SplitIx p)}

lemma Safe.eventually {R T : A → Fields} {R₀ T₀ : Fields}
    (h : l.Safe m₀ R₀ T₀) (hp : m₀.Pos)
    (hm : m →ₜ m₀) (hR : R →ₜ R₀) (hT : T →ₜ T₀) :
    ∀ᶠ a in F, l.Safe (m a) (R a) (T a) := by
  have hv {r : A → Fields} {x : Fields} (hr : r →ₜ x) (i) :
      (fun a => vel (m a) i (r a)) →ₜ vel m₀ i x :=
    tendsto_of_cd (hm.prodMk_nhds hr) (fun y => vel y.1 i y.2)
      (cd_vel i contDiffAt_fst contDiffAt_snd hp)
  have hp' {r : A → Fields} {x : Fields} (hr : r →ₜ x) (i) :
      (fun a => pos (m a) i (r a)) →ₜ pos m₀ i x :=
    tendsto_of_cd (hm.prodMk_nhds hr) (fun y => pos y.1 i y.2)
      (cd_pos i contDiffAt_fst contDiffAt_snd hp)
  simp only [safe_iff, eventually_and, eventually_all]
  exact ⟨eventually_injective h.velocities (hv hR),
    fun i => (hv hR i).eventually_ne (h.velocity_ne i),
    fun i => eventually_det (hp' hR i) (hp' hT i) (hv hR i) (hv hT i) (h.origin i),
    fun {i j} hij => eventually_det
      ((tendsto_map (gap i) hR).sub (tendsto_map (gap j) hR))
      ((tendsto_map (gap i) hT).sub (tendsto_map (gap j) hT))
      ((hv hR i).sub (hv hR j)) ((hv hT i).sub (hv hT j)) (h.det hij)⟩

private lemma tendsto_of_cd3 {X Y Z W : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {x : X} {y : Y} {z : Z} {f : A → X} {g : A → Y} {h : A → Z}
    (hf : f →ₜ x) (hg : g →ₜ y) (hh : h →ₜ z) (k : X → Y → Z → W)
    (hk : ContDiffAt ℝ 1 (fun a => k a.1 a.2.1 a.2.2) (x,y,z)) :
    (fun a => k (f a) (g a) (h a)) →ₜ k x y z :=
  tendsto_of_cd (hf.prodMk_nhds (hg.prodMk_nhds hh)) (fun a => k a.1 a.2.1 a.2.2) hk

lemma GoodTest.eventually {t : A → ℝ} {R T : A → Row} {t₀ : ℝ} {R₀ T₀ : Row}
    (h : l.GoodTest m₀ t₀ R₀ T₀) (hp : m₀.Pos)
    (hm : m →ₜ m₀) (ht : t →ₜ t₀) (hR : R →ₜ R₀) (hT : T →ₜ T₀) :
    ∀ᶠ a in F, l.GoodTest (m a) (t a) (R a) (T a) := by
  have hS {r : A → Row} {x : Row} (hr : r →ₜ x) :
      (fun a => l.S (m a) (t a) (r a)) →ₜ l.S m₀ t₀ x :=
    tendsto_of_cd3 hm ht hr (fun μ s x => l.S μ s x)
      (l.cd_S contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd hp h.time_pos)
  have hd {r : A → Row} {x : Row} (hr : r →ₜ x) :
      (fun a => l.departS (m a) (t a) (r a)) →ₜ l.departS m₀ t₀ x :=
    tendsto_of_cd3 hm ht hr (fun μ s x => l.departS μ s x)
      (l.cd_departS contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd hp h.time_pos)
  have hj (i) : (fun a => Y.joined (m a) i) →ₜ Y.joined m₀ i :=
    tendsto_of_cd hm (fun m => Y.joined m i) (Y.cd_joined i contDiffAt_id)
  filter_upwards [
    h.src.eventually (Y.joined_pos hp _) (hj l.src) hR hT,
    h.dst.eventually (Y.joined_pos hp _) (hj l.dst) (hS hR) (hS hT),
    h.safe.eventually hp hm (hd hR) (hd hT),
    h.regular.eventually hp hm tendsto_const_nhds ht (tendsto_map oneDim hR)]
      with a hs he hf hg
  exact ⟨hs, he, hf, hg⟩

end Leg
end OAI.MathematicalPhysics.NewtonianGravity.One
