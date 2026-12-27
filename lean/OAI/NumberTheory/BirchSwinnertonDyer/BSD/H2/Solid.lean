module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Near
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Solar.Radial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Mix
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Layer reconstruction in loose shifted lattices

A bounded positive element records a solid below antitone levels
if it contains the levels clipped below their time, and sits under
the levels padded up to their time. Then these lower (resp. upper)
conditions say exactly that another positive bounded element contains
the solid (resp. is contained in the solid). See `Solid.le_iff`,
`Solid.ge_iff` below.

We argue with finite meshes and modularity rather than layer integrals.
We also export a mesh induction principle for closed predicates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H2
open Set _root_.Filter Filter Topology

variable {X : Type*} [Lattice X] [Shifted X] [Zero X]

/-- The solid under the levels `g`, for duration `D`. -/
structure Solid (D : ℝ) (g : ℝ → X) (x : X) : Prop where
  dur : 0 ≤ D
  anti : Antitone g
  nonneg (s : ℝ) : 0 ≤ g s
  mem : x ∈ Icc 0 (shift D 0)
  under (s : ℝ) (hs : s ∈ Icc 0 1) : g s ⊓ shift (D*s) 0 ≤ x
  over (s : ℝ) (hs : s ∈ Icc 0 1) : x ≤ g s ⊔ shift (D*s) 0

namespace Solid
variable {D : ℝ} {g : ℝ → X} {x y : X}

def Steps (D : ℝ) (g : ℝ → X) (P : X → Prop) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
    ∀ z, z ⊓ (g s ⊓ shift (D*t) 0) = g s ⊓ shift (D*s) 0 →
      P z → P (z ⊔ (g s ⊓ shift (D*t) 0))

private def Seat (D : ℝ) (g : ℝ → X) (s : ℝ) (z : X) : Prop :=
  z ≤ shift (D*s) 0 ∧ ∀ a, 0 ≤ a → a < s → z ≤ g a ⊔ shift (D*a) 0

variable [MetricSpace X] [Loose X]

private lemma mesh_step {s t : ℝ} {z : X}
    (hD : 0 ≤ D) (hs : 0 ≤ s) (hst : s < t)
    (anti : Antitone g) (nn : 0 ≤ g s)
    (ih : ∀ w, Seat D g s w → w ≤ z) :
    ∀ w, Seat D g t w → w ≤ z ⊔ (g s ⊓ shift (D*t) 0) := by
  let u : X := shift (D*s) 0
  let v : X := shift (D*t) 0
  let k : X := g s ⊓ v
  have huv : u ≤ v := shift_mono (mul_le_mul_of_nonneg_left hst.le hD) le_rfl
  have hv := (bound_shift (0:X) (D*t)).near
  have nearUV : Near u v := (bound_shift _ _).near.symm.trans hv
  intro w hw
  have wu : w ≤ k ⊔ u := by
    rw [sup_comm, show k = g s ⊓ v from rfl, ← nearUV.modular huv (g s), sup_comm u]
    exact le_inf (hw.2 s hs hst) hw.1
  have kl : 0 ≤ k := le_inf nn (le_shift_self (mul_nonneg hD (hs.trans hst.le)) _)
  have kr : k ⊔ w ≤ v := sup_le inf_le_right hw.1
  have hk := (Near.refl _).of_between hv kl (le_sup_left.trans kr)
  have hkw := hk.symm.trans ((Near.refl _).of_between hv (kl.trans le_sup_left) kr)
  rw [sup_comm]
  refine (le_inf wu (le_sup_right (a := k))).trans ?_  -- w ≤ (k ⊔ u) ⊓ (k ⊔ w)
  rw [hkw.modular le_sup_left]
  refine sup_le_sup le_rfl (ih _ ⟨inf_le_left, fun a ha has => inf_le_right.trans ?_⟩)
  exact sup_le (inf_le_left.trans ((anti has.le).trans le_sup_left)) (hw.2 a ha (has.trans hst))

private lemma mesh_aux {P : X → Prop} (p0 : P 0) (step : Steps D g P)
    (hD : 0 ≤ D) (anti : Antitone g) (nn : ∀ s, 0 ≤ g s)
    (hy : ∀ s ∈ Icc (0:ℝ) 1, g s ⊓ shift (D*s) 0 ≤ y)
    {δ : ℝ} (hd : 0 < δ) (n : ℕ) (hle : n * δ ≤ 1) :
    ∃ z, P z ∧ z ≤ shift (D * δ) y ∧ z ≤ shift (D * (n * δ)) 0 ∧
      ∀ w, Seat D g (n * δ) w → w ≤ z := by
  have hd' := mul_nonneg hD hd.le
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, mul_zero, shift_zero]
    have hy0 : 0 ≤ y := by simpa [nn] using hy 0 (left_mem_Icc.mpr zero_le_one)
    exact ⟨0, p0, hy0.trans (le_shift_self hd' _), le_rfl, fun _ hw => by simpa using hw.1⟩
  | succ n ih =>
    let s : ℝ := n * δ
    let t : ℝ := n.succ * δ
    have hs : 0 ≤ s := mul_nonneg n.cast_nonneg hd.le
    have hst : s < t := mul_lt_mul_of_pos_right (by norm_cast; exact Nat.lt_succ_self n) hd
    have hq := monotone_shift_left (0 : X) (mul_le_mul_of_nonneg_left hst.le hD)
    have hs1 := hst.le.trans hle
    obtain ⟨z, hp, hyz, hz, hzlo⟩ := ih hs1
    refine ⟨_, step s t hs hst.le hle z ?_ hp, sup_le hyz ?_,
      sup_le (hz.trans hq) inf_le_right, mesh_step hD hs hst anti (nn s) hzlo⟩
    · apply le_antisymm
      · exact le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans hz)
      · refine le_inf (hzlo _ ⟨inf_le_right, ?_⟩) (inf_le_inf le_rfl hq)
        intro a _ has
        exact inf_le_left.trans ((anti has.le).trans le_sup_left)
    · refine le_trans ?_ (monotone_shift _ (hy s ⟨hs, hs1⟩))
      have hts : D * δ + D * s = D * t := by dsimp [s,t]; push_cast; ring
      rw [shift_inf, shift_shift, hts]
      exact inf_le_inf (le_shift_self hd' _) le_rfl

private lemma mesh {P : X → Prop} (p0 : P 0) (step : Steps D g P)
    (hD : 0 ≤ D) (anti : Antitone g) (nn : ∀ s, 0 ≤ g s)
    (h : x ≤ shift D 0)
    (hx : ∀ s ∈ Icc (0:ℝ) 1, x ≤ g s ⊔ shift (D*s) 0)
    (hy : ∀ s ∈ Icc (0:ℝ) 1, g s ⊓ shift (D*s) 0 ≤ y) :
    ∃ f : ℕ → X, Tendsto f atTop (𝓝 y) ∧ ∀ n, ∃ z, P z ∧ x ≤ z ∧ z ≤ f n := by
  refine ⟨(fun n => shift (D * (1 / (n+1))) y), ?_, fun n => ?_⟩
  · simpa using (tendsto_const_nhds (x := y)).h2Shift
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D)
  · have e : (n+1 : ℕ) * (1 / (n+1 : ℝ)) = 1 := by
      push_cast
      rw [one_div, mul_inv_cancel₀ (by positivity)]
    have m := mesh_aux p0 step hD anti nn hy (by positivity) _ e.le
    rw [e] at m
    obtain ⟨z, p, hi, -, lo⟩ := m
    refine ⟨z, p, lo _ ⟨by simpa using h, fun _ hs hs1 => hx _ ⟨hs, hs1.le⟩⟩, hi⟩

theorem order (hD : 0 ≤ D) (anti : Antitone g) (nn : ∀ s, 0 ≤ g s)
    (h : x ≤ shift D 0)
    (hx : ∀ s ∈ Icc (0:ℝ) 1, x ≤ g s ⊔ shift (D*s) 0)
    (hy : ∀ s ∈ Icc (0:ℝ) 1, g s ⊓ shift (D*s) 0 ≤ y) :
    x ≤ y := by
  obtain ⟨f, tend, m⟩ :=
    mesh (P := fun _ => True) trivial (by simp [Steps]) hD anti nn h hx hy
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds tend fun n => ?_
  obtain ⟨_, -, lo, hi⟩ := m n
  exact lo.trans hi

theorem le_iff (h : Solid D g x) :
    x ≤ y ↔ ∀ s ∈ Icc (0:ℝ) 1, g s ⊓ shift (D*s) 0 ≤ y :=
  ⟨fun e s hs => (h.under s hs).trans e, order h.dur h.anti h.nonneg h.mem.2 h.over⟩

theorem ge_iff (h : Solid D g x) (hy : y ≤ shift D 0) :
    y ≤ x ↔ ∀ s ∈ Icc (0:ℝ) 1, y ≤ g s ⊔ shift (D*s) 0 :=
  ⟨fun e s hs => e.trans (h.over s hs), fun p => order h.dur h.anti h.nonneg hy p h.under⟩

theorem closed (h : Solid D g x) {P : X → Prop} (hc : IsClosed {z | P z})
    (p0 : P 0) (step : Steps D g P) : P x := by
  obtain ⟨f, tend, m⟩ := mesh p0 step h.dur h.anti h.nonneg h.mem.2 h.over h.under
  choose z p lo hi using m
  refine hc.mem_of_tendsto (f := z) (b := atTop) ?_ (Eventually.of_forall p)
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_
    (tendsto_iff_dist_tendsto_zero.mp tend))
  intro n
  simpa only [dist_comm x] using dist_le_of_le (lo n) (hi n)

theorem compare {f : ℝ → X} (hx : Solid D f x) (hy : Solid D g y)
    (h : ∀ s t : ℝ, 0 ≤ t → t < s → s ≤ 1 →
      f s ⊓ shift (D*s) 0 ≤ g t ⊔ shift (D*t) 0) :
    x ≤ y := by
  refine hx.le_iff.mpr fun s hs =>
    (hy.ge_iff ((hx.under s hs).trans hx.mem.2)).mpr fun t ht => ?_
  rcases le_or_gt s t with hst | hts
  · have := mul_le_mul_of_nonneg_left hst hx.dur
    exact inf_le_right.trans ((shift_mono this le_rfl).trans le_sup_right)
  · exact h s t ht.1 hts hs.2

end Solid
end BSD.H2

namespace BSD.H2.Solid
open Set CAT

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X]
    [Loose X] [Based X] [CAT0 X] [IsCone X]

/-- A cost bound proportional to volume passes from the levels to
the entire solid. Require vertical levels (clipping = scaling). -/
theorem cost_le {x : X} {g : ℝ → X} (h : Solid 1 g x)
    (clip : ∀ s t, t ∈ Icc (0:ℝ) 1 → g s ⊓ shift t 0 = scale t (g s))
    {f : X → WithTop ℝ} {slope : ℝ} (hf : IsExpense f slope)
    {C : ℝ} (bound : ∀ s ∈ Icc (0:ℝ) 1, f (g s) ≤ ↑(vol (g s) * C)) :
    f x ≤ ↑(vol x * C) := by
  refine h.closed (P := fun z => f z ≤ ↑(vol z * C)) ?_ ?_ ?_
  · exact (lowerSemicontinuous_iff_isClosed_epigraph.mp hf.lsc).preimage
      (continuous_id.prodMk
        (WithTop.continuous_coe.comp (continuous_vol.mul (continuous_const (y := C)))))
  · simp [hf.zero]
  · intro s t hs hst ht z he hz
    have hs1 := hst.trans ht
    have ht0 := hs.trans hst
    rw [one_mul, one_mul, clip _ _ ⟨hs,hs1⟩, clip _ _ ⟨ht0,ht⟩] at he
    rw [one_mul, clip _ _ ⟨ht0,ht⟩]
    have hb := bound s ⟨hs,hs1⟩
    obtain ⟨r, hr⟩ := Cost.get (ne_top_of_le_ne_top WithTop.coe_ne_top hb)
    rw [hr, WithTop.coe_le_coe] at hb
    have v := vol_modular z (scale t (g s))
    rw [he, vol_scale hs, vol_scale ht0] at v
    have k := (hf.submod z (scale t (g s))).trans (add_le_add hz le_rfl)
    rw [he, hf.map_scale hs, hf.map_scale ht0, hr, Cost.nn_smul_coe hs,
      Cost.nn_smul_coe ht0] at k
    refine (WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp (k.trans ?_)
    rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
    linarith only [congrArg (· * C) v, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hst)]


omit [Based X]
variable [Tight X]
variable {Y : Type*} [Lattice Y] [Shifted Y] [MetricSpace Y] [Zero Y] [Loose Y]

/-- The solid-under-levels description survives scaling and specialization. -/
theorem spec {x : X} {g : ℝ → X} (h : Solid 1 g x)
    (R : Solar X Y) {D : ℝ} (hd : 0 ≤ D) :
    Solid D (fun s => R (scale D (g s))) (R (scale D x)) := by
  have nn {y : X} (hy : 0 ≤ y) : 0 ≤ R (scale D y) := by
    simpa using R.monotone (scale_nonneg D hy)
  refine ⟨hd, fun _ _ hst => R.monotone (scale_mono D (h.anti hst)),
    fun s => nn (h.nonneg s), ⟨nn h.mem.1, ?_⟩, ?_, ?_⟩
  · simpa [scale_shift hd] using R.monotone (scale_mono D h.mem.2)
  · intro s hs
    simpa [scale_inf, scale_shift hd] using R.monotone (scale_mono D (h.under s hs))
  · intro s hs
    simpa [scale_sup, scale_shift hd] using R.monotone (scale_mono D (h.over s hs))

end BSD.H2.Solid

end OAI.NumberTheory.BirchSwinnertonDyer
