module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Positivity and bounds. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Function TopologicalSpace Module MeasureTheory
open scoped Topology ContDiff ComplexOrder ComplexConjugate

namespace BSD.Plate

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

namespace Stage

variable {M : Stage X} {N : Stage Y} {P : Stage Z} {Q : Stage W}
variable {x : X} {y : Y} {z : Z}

namespace Orientation

variable (o : M.Orientation) {a b : M.Form}

private theorem integral_cone (ha : M.Test a) (hn : ∀ x, o.Nonneg x (a x)) :
    0 ≤ o.integral a ∧ (o.integral a = 0 → M.topPart a = 0) := by
  apply localize_weight ha.compact (fun b =>
    0 ≤ o.integral b ∧ (o.integral b = 0 → M.topPart b = 0))
  · simp
  · intro b c hb hc
    rw [map_add,map_add,add_eq_zero_iff_of_nonneg hb.1 hc.1]
    exact ⟨add_nonneg hb.1 hc.1,fun h => by rw [hb.2 h.1,hc.2 h.2,add_zero]⟩
  intro x _
  obtain ⟨f,w,hf,h0,_⟩ := o.exists_tuple (x := x) univ_mem
  refine ⟨_, w.isOpen_range.mem_nhds ⟨_,h0⟩,fun u hu hu0 hs => ?_⟩
  let c := u • a
  have hc := ha.weight hu
  have hcn (y) : o.Nonneg y (c y) := (hn y).real_smul (hu0 y)
  have hsub : M.supp c ⊆ range f := fun _ h => hs (M.supp_weight _ _ h).1
  let e := Pi.basisFun ℝ (Fin (M.dim x))
  have frame := Axis.frame_tuple (M.dim x)
  let d := (Room _).pull M f c
  let g := fun z => Blade.eval (List.ofFn e) (d z)
  rw [o.integral_tuple w hf hc hsub]
  change 0 ≤ (∫ z, g z ∂e.addHaar) ∧ _
  have hg (z) : 0 ≤ g z := (frame.nonneg_iff _).mp (((hf z).nonneg_iff _).mp (hcn _))
  refine ⟨integral_nonneg hg,fun hz => ?_⟩
  change ∫ z, g z ∂e.addHaar = 0 at hz
  funext y
  rw [topPart_apply,Pi.zero_apply]
  by_contra h
  have hp := (hcn y).pos h
  obtain ⟨z,rfl⟩ := hsub (subset_closure hp.ne_zero)
  have hgz : 0 < g z := (frame.pos_iff _).mp (((hf z).pos_iff _).mp hp)
  have hd := w.test_pull hc hsub
  have hgc : Continuous g :=
    continuous_iff_continuousAt.mpr fun z => ((hd.good z).eval _).continuousAt
  have hgi : Integrable g e.addHaar := hd.integrable_eval _ _
  have hpos : 0 < ∫ z, (g z).re ∂e.addHaar :=
    integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp hgc)
      hgi.re (fun z => (hg z).1) hgz.1.ne'
  have eq := integral_re hgi
  rw [hz,map_zero] at eq
  exact hpos.ne' eq

theorem integral_nonneg (ha : M.Test a) (hn : ∀ x, o.Nonneg x (a x)) :
    0 ≤ o.integral a :=
  (o.integral_cone ha hn).1

theorem topPart_eq_zero (ha : M.Test a) (hn : ∀ x, o.Nonneg x (a x))
    (hz : o.integral a = 0) : M.topPart a = 0 :=
  (o.integral_cone ha hn).2 hz

theorem integral_pos (ha : M.Test a) (hn : ∀ x, o.Nonneg x (a x))
    (hp : o.Pos x (a x)) : 0 < o.integral a :=
  (o.integral_nonneg ha hn).lt_of_ne' fun hz =>
    hp.part_ne_zero (congrFun (o.topPart_eq_zero ha hn hz) x)

theorem integral_mono (ha : M.Test a) (hb : M.Test b)
    (hn : ∀ x, o.Nonneg x (b x - a x)) : o.integral a ≤ o.integral b :=
  sub_nonneg.mp ((o.integral.map_sub b a) ▸ o.integral_nonneg (hb.sub ha) hn)

/-- Order-zero bound with test multiplier, even when multiplier itself
is not smooth. -/
theorem integral_bound (ha : M.Test a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : X → ℂ) (B : ℝ), 0 ≤ B → (∀ x ∈ M.supp a, ‖v x‖ ≤ B) →
      (∀ x, M.Good (v • a) x) → ‖o.integral (v • a)‖ ≤ C * B := by
  apply localize_weight ha.compact (fun b => ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : X → ℂ) (B : ℝ), 0 ≤ B →
    (∀ x ∈ M.supp a, ‖v x‖ ≤ B) → (∀ x, M.Good (v • a) x) → ‖o.integral (v • b)‖ ≤ C * B)
  · exact ⟨0,le_rfl,by simp⟩
  · rintro b d ⟨C,hc,h⟩ ⟨D,hd,k⟩
    refine ⟨C+D,add_nonneg hc hd,fun v B hB he hg => ?_⟩
    rw [smul_add,map_add,add_mul]
    exact (norm_add_le ..).trans (add_le_add (h v B hB he hg) (k v B hB he hg))
  intro x _
  obtain ⟨f,w,hf,h0,_⟩ := o.exists_tuple (x := x) univ_mem
  refine ⟨_, w.isOpen_range.mem_nhds ⟨_,h0⟩,fun u hu _ hs => ?_⟩
  let c := u • a
  have hc : M.Test c := ha.weight hu
  have hsub : M.supp c ⊆ range f := fun _ h => hs (M.supp_weight _ _ h).1
  let e := Pi.basisFun ℝ (Fin (M.dim x))
  let d := (Room _).pull M f c
  let g := fun z => Blade.eval (List.ofFn e) (d z)
  have hgi : Integrable g e.addHaar := (w.test_pull hc hsub).integrable_eval _ _
  refine ⟨∫ z, ‖g z‖ ∂e.addHaar, MeasureTheory.integral_nonneg (fun _ => norm_nonneg _),
    fun v B _ he hg => ?_⟩
  have hs' : M.supp (v • c) ⊆ M.supp c :=
    (M.supp_smul_fn ..).trans inter_subset_right
  have ht : M.Test (v • c) :=
    test_of_subset hc.compact hs' fun y _ => by
      dsimp [c]
      rw [smul_comm]
      exact (hg y).weight (hu y)
  rw [o.integral_tuple w hf ht (hs'.trans hsub),pull_smul_fn, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hgi.norm.mul_const B)
  filter_upwards with z
  change ‖Blade.eval _ (v (f z) • d z)‖ ≤ ‖g z‖ * B
  rw [map_smul,norm_smul,mul_comm]
  by_cases h : f z ∈ M.supp a
  · exact mul_le_mul_of_nonneg_left (he _ h) (norm_nonneg _)
  have hd : d z = 0 := by
    unfold d c
    rw [pull_apply,weight_apply,M.eq_zero_of_notMem_supp h,smul_zero,map_zero]
  simp [g,hd]

/-- Warm point can be detected on small test weights. -/
theorem exists_integral_weight (ha : M.Good a x) (hx : o.Warm x (a x)) {U : Set X}
    (hu : U ∈ 𝓝 x) :
    ∃ u : X → ℝ, M.Smooth (Room ℝ) u ∧ HasCompactSupport u ∧ tsupport u ⊆ U ∧
      (∀ y, u y ∈ Icc 0 1) ∧ M.Test (u • a) ∧ 0 < (o.integral (u • a)).re := by
  obtain ⟨u,hs,hb,hc,ht,he⟩ := M.bump
    (inter_mem hu (inter_mem ha.eventually (hx.eventually ha)))
  have hv : M.Test (u • a) := test_weight hc hs (fun _ h => (ht h).2.1)
  refine ⟨_,hs,hc,ht.trans inter_subset_left,hb,hv,?_⟩
  have hp : 0 < o.integral (u • a + M.bar (u • a)) := by
    apply o.integral_pos (x := x) (hv.add hv.bar)
    · intro y
      rw [Pi.add_apply,bar_weight,weight_apply,weight_apply,bar_apply, ← smul_add]
      by_cases hz : u y = 0
      · rw [hz,zero_smul]; exact Axis.nonneg_zero _
      have hy := (ht (subset_closure hz)).2.2
      exact (((o.axis y).warm_iff _).mp hy).nonneg.real_smul (hb y).1
    · rw [Pi.add_apply,bar_apply,weight_apply,he.self_of_nhds,one_smul]
      exact ((o.axis x).warm_iff _).mp hx
  rw [map_add,o.integral_bar,Complex.pos_iff,Complex.add_re,Complex.conj_re] at hp
  linarith [hp.1]

theorem part_zero_of_integral_weight (ha : M.Good a x) {U : Set X}
    (hu : U ∈ 𝓝 x)
    (h : ∀ u : X → ℝ, M.Smooth (Room ℝ) u → HasCompactSupport u →
      tsupport u ⊆ U → (∀ y, u y ∈ Icc 0 1) → o.integral (u • a) = 0) :
    Blade.part (M.dim x) (a x) = 0 := by
  obtain ⟨vs,fr⟩ := (o.axis x).exists_frame
  refine fr.part_eq_zero.mpr ?_
  by_contra hz
  let c := (Blade.eval vs (a x))⁻¹
  have hp : o.Warm x ((c • a) x) := by
    apply Axis.Pos.warm
    rw [fr.pos_iff,Pi.smul_apply,map_smul,smul_eq_mul]
    simp [c,hz]
  obtain ⟨u,hs,hc,ht,hb,_,he⟩ := o.exists_integral_weight (ha.smul c) hp hu
  rw [smul_comm u c,map_smul,h u hs hc ht hb,smul_zero] at he
  exact lt_irrefl _ he

theorem zero_of_integral_mul (ha : M.Good a x) {U : Set X} (hu : U ∈ 𝓝 x)
    (h : ∀ b, M.Test b → M.supp b ⊆ U → o.integral (b * a) = 0) :
    a x = 0 := by
  obtain ⟨e,fr⟩ := (o.axis x).basis
  apply Blade.eq_zero_of_alt_mul e
  intro v
  obtain ⟨b,hb,rfl,_⟩ := M.exists_test_value hu v
  rw [Blade.alt_apply, ← fr.part_eq_zero]
  apply o.part_zero_of_integral_weight ((hb.good x).mul ha) hu
  intro u hs _ ht _
  rw [show u • (b*a) = (u • b)*a by
    funext y
    rw [weight_apply,Pi.mul_apply,Pi.mul_apply,weight_apply,smul_mul_assoc]]
  exact h _ (hb.weight hs) ((M.supp_weight ..).trans (inter_subset_left.trans ht))

theorem exists_test_integral_one {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ a, M.Test a ∧ M.supp a ⊆ U ∧ o.integral a = 1 := by
  have hn : ∃ a, M.Test a ∧ M.supp a ⊆ U ∧ o.integral a ≠ 0 := by
    by_contra! h
    have hz := o.zero_of_integral_mul M.good_one hu (fun b hb hs => by simpa using h b hb hs)
    exact one_ne_zero hz
  obtain ⟨a,ha,hs,h⟩ := hn
  refine ⟨_,ha.smul (o.integral a)⁻¹,(M.supp_smul ..).trans hs,?_⟩
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h]

end Orientation
end Stage

namespace Scene

theorem integral_square (M : Scene X) (n : ℕ) (hd : ∀ x, M.cdim x = n) {a : M.Form}
    (ha : M.Test a) (hr : ∀ x, (M.J x).Right 0 (a x)) :
    0 ≤ Complex.I ^ (n^2) * M.integral (a * M.bar a) ∧
    (M.integral (a * M.bar a) = 0 → M.part n a = 0) := by
  have ht := (ha.mul ha.bar).smul (Complex.I ^ (n^2))
  have hn : ∀ x, M.orientation.Nonneg x ((Complex.I ^ (n^2) • (a * M.bar a)) x) := by
    intro x
    rw [← hd x]
    exact (M.J x).axis_nonneg_sq (hr x)
  constructor
  · have h := M.orientation.integral_nonneg ht hn
    rw [map_smul] at h
    exact h
  · intro hz
    funext x
    rw [← hd x]
    by_contra h
    have hp := M.orientation.integral_pos (x := x) ht hn (by
      rw [← hd x]
      exact ((M.J x).axis_pos_sq (hr x)).mpr h)
    change M.orientation.integral _ = 0 at hz
    rw [map_smul,hz,smul_zero] at hp
    exact lt_irrefl _ hp

end Scene
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
