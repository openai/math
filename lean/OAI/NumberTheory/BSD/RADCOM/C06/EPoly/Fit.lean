module
public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Subst
public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Interp
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Tint
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.TintChart
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.TintDensity

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Eul
open Filter Topology
open scoped RealInnerProductSpace

/-- Nonempty upper domain of widths. -/
structure IsCone (s : Finset ℕ) (D : Set (HMat ℕ)) : Prop where
  width {W} : W ∈ D → W.Width s
  upper {W V} : W ∈ D → V.Width s → W ≤ V → V ∈ D
  nonempty : D.Nonempty

/-- Step midpoint relations. -/
def StepMid (s : Finset ℕ) (D : Set (HMat ℕ)) (f : HMat ℕ → ℝ) : Prop :=
  ∀ ⦃W X⦄, W ∈ D → X.Step → X.On s →
    f (W+X) + f (W+X) = f W + f (W+X+X)

variable {s t : Finset ℕ} {D E : Set (HMat ℕ)}
variable {W U X : HMat ℕ} {x : QRow ℕ} {c : Color}
variable {p q : Poly (HMat ℕ)} {f g : HMat ℕ → ℝ}

namespace Poly

lemma Pins.apply_tintProj (h : p.Pins s) (W : HMat ℕ) : p (HMat.tintProj s W) = p W :=
  h.same fun X hx hon => by rw [HMat.inner_tintProj, HMat.tintProj_eq_self hx hon]

lemma Pins.depends (h : p.Pins s) : p.Depends (HMat.tintProj s) := by
  intro W U he
  rw [← h.apply_tintProj W, he, h.apply_tintProj]

lemma pins_iff_depends : p.Pins s ↔ p.Depends (HMat.tintProj s) := by
  refine ⟨Pins.depends, fun h => ⟨fun he => h ?_⟩⟩
  apply ext_inner_right ℝ
  intro X
  rw [HMat.inner_tintProj, HMat.inner_tintProj]
  exact he _ (HMat.tint_tintProj ..) (HMat.on_tintProj ..)

lemma Shell.along_step (hp : p.Shell s) (hx : X.Step) : p.Along X := by
  obtain ⟨_, _, r, hr, _, rfl⟩ := hx
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact (hp.along hr.tint).smul_dir _

lemma Shell.stepMid (hp : p.Shell s) (D : Set (HMat ℕ)) :
    StepMid s D p := by
  intro W X hW hX _
  simpa using (hp.along_step hX).rayMid D hW zero_lt_one

end Poly

lemma StepMid.rayMid (hf : StepMid s D f) (hx : X.Step) (hon : X.On s) :
    RayMid D f X := by
  intro W hw t ht
  rw [Rat.cast_smul_eq_qsmul]
  exact hf hw (hx.rat_smul ht.le) (hon.rat_smul t)

lemma eventually_le_diagId (hw : W.On s) :
    ∀ᶠ r : ℚ in atTop, W ≤ r • HMat.diagId s := by
  obtain ⟨q, hq⟩ := exists_rat_gt ‖W‖
  filter_upwards [eventually_ge_atTop q] with r hr
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact hw.le_norm_smul_diagId.trans
    (smul_le_smul_of_nonneg_right (hq.le.trans (by exact_mod_cast hr)) (HMat.diagId_nonneg s))

namespace IsCone

lemma all (s : Finset ℕ) : IsCone s {W | W.Width s} :=
  ⟨id, fun _ h _ => h, 0, HMat.Width.zero⟩

lemma above (hw : W.On s) : IsCone s {V | V.Width s ∧ W ≤ V} := by
  obtain ⟨r, hr⟩ := (eventually_le_diagId hw).exists
  exact ⟨fun h => h.1, fun h k l => ⟨k, h.2.trans l⟩, _,
    (HMat.Width.diagId s).rat_smul r, hr⟩

variable (hD : IsCone s D)
include hD

lemma «on» (hw : W ∈ D) : W.On s := (hD.width hw).on

lemma proj (hw : W ∈ D) : HMat.tintProj s W = W :=
  HMat.tintProj_eq_self (hD.width hw).allowed.tint (hD.on hw)

lemma add (hw : W ∈ D) (hx : X.Width s) (hn : 0 ≤ X) : W + X ∈ D :=
  hD.upper hw ((hD.width hw).add hx) (le_add_of_nonneg_right hn)

lemma rayUpper (hx : X.Width s) (hn : 0 ≤ X) : RayUpper D X := by
  intro W hw r hr
  rw [Rat.cast_smul_eq_qsmul]
  exact hD.add hw (hx.rat_smul _) (smul_nonneg hr hn)

lemma rayUpper_sq (hx : x.Ray c) (hon : x.Cols s) : RayUpper D x.sq :=
  hD.rayUpper (hx.width hon) x.sq_nonneg

lemma eventually_diagId :
    ∀ᶠ r : ℚ in atTop, r • HMat.diagId s ∈ D := by
  obtain ⟨_, hw⟩ := hD.nonempty
  filter_upwards [eventually_le_diagId (hD.on hw)] with r hr
  exact hD.upper hw ((HMat.Width.diagId s).rat_smul _) hr

lemma inter (hE : IsCone s E) : IsCone s (D ∩ E) := by
  obtain ⟨_, h⟩ := (hD.eventually_diagId.and hE.eventually_diagId).exists
  exact ⟨fun h => hD.width h.1, fun h k l => ⟨hD.upper h.1 k l, hE.upper h.2 k l⟩, _, h⟩

lemma ext (hp : p.Pins s) (hq : q.Pins s) (h : Set.EqOn p q D) : p = q := by
  obtain ⟨_, _, v, f, hs, hx, _, hf⟩ := HMat.exists_chart s
  refine Poly.ext_ray hD.nonempty (HMat.tintProj_idem s) ?_
    (fun W => ⟨fun i => f i W, hf W⟩) hp.depends hq.depends h
  exact fun i => hD.rayUpper_sq (hx i).choose_spec (hs i)

lemma shell (hp : p.Pins s) (hf : StepMid s D f) (he : Set.EqOn p f D) :
    p.Shell s := by
  have ha {x : QRow ℕ} {c} (hx : x.Ray c) (hon : x.Cols s) : p.Along x.sq :=
    (hf.rayMid hx.step (hx.width hon).on).along (hD.rayUpper_sq hx hon) hp.depends he
      (fun _ _ h k => hD.ext (Poly.pins_iff_depends.mpr h) (Poly.pins_iff_depends.mpr k))
  have hb {x : QRow ℕ} {c} (hx : x.TintRay c) (hon : x.Cols s) : p.Along x.sq := by
    have hc : IsClosed {y : QRow ℕ | p.Along y.sq} :=
      p.isClosed_along.preimage (by fun_prop : Continuous (fun y : QRow ℕ => y.sq))
    exact closure_minimal (fun _ h => ha h.1 h.2) hc (hx.mem_closure_ray hon)
  refine ⟨hp, ?_⟩
  intro x c hx
  rw [← hp.pull_diagId, Poly.pull]
  apply Poly.Along.comp
  rw [HMat.pullL_apply, ← QMat.sq_mul]
  exact hb (hx.mul (.diagId s)) ((QMat.cols_diagId s).mul x)

private lemma sample :
    ∃ (J : Type) (_ : Fintype J) (a : J → HMat ℕ) (w : J → Poly (HMat ℕ)),
      (∀ j, a j ∈ D) ∧ (∀ j, (w j).Shell s) ∧
      ∀ f, StepMid s D f → Set.EqOn (∑ j, f (a j) • w j : Poly _) f D := by
  obtain ⟨_, _, v, c, hs, hx, hrat, hv⟩ := HMat.exists_chart s
  obtain ⟨J, hJ, a, w, ha, hw, hf⟩ :=
    sample_interp hD.nonempty (fun _ h => hD.proj h)
      (fun i => hD.rayUpper_sq (hx i).choose_spec (hs i)) c
      (fun W h => (hD.proj h).symm.trans (hv W))
      (fun W h => hrat W (hD.width h).allowed)
  obtain ⟨Q, hQ⟩ := (subspace s).exists_isCompl
  refine ⟨J, hJ, a, fun j => (subspace s).projection Q hQ (w j), ha, fun j => ?_, ?_⟩
  · exact Submodule.projection_apply_mem hQ _
  intro f hm
  have he := hf f (fun i => hm.rayMid (hx i).choose_spec.step
    ((hx i).choose_spec.width (hs i)).on)
  have hp := hD.shell (Poly.Pins.sum (fun j _ =>
    (Poly.pins_iff_depends.mpr (hw j)).smul _)) hm he
  simp_rw [← map_smul, ← map_sum]
  rw [Submodule.projection_apply_left hQ ⟨_, hp⟩]
  exact he

/-- Interpolation theorem. -/
lemma fit_spec (hf : StepMid s D f) :
    (fit s D f).Shell s ∧ Set.EqOn (fit s D f) f D := by
  obtain ⟨_, _, a, w, _, hw, he⟩ := hD.sample
  exact Classical.epsilon_spec
    (p := fun p : Poly _ => p.Shell s ∧ Set.EqOn p f D)
    ⟨_, Poly.Shell.sum (fun j _ => (hw j).smul _), he f hf⟩

lemma quadrature :
    ∃ (J : Type) (_ : Fintype J) (a : J → HMat ℕ) (w : J → Poly (HMat ℕ)),
      (∀ j, a j ∈ D) ∧ (∀ j, (w j).Shell s) ∧
      ∀ p, p.Shell s → p = ∑ j, p (a j) • w j := by
  obtain ⟨J, hJ, a, w, ha, hw, he⟩ := hD.sample
  exact ⟨J, hJ, a, w, ha, hw, fun p hp => hD.ext hp.pins
    (Poly.Pins.sum fun j _ => (hw j).pins.smul _) (he p (hp.stepMid D)).symm⟩

variable {α : Type*} {l : Filter α} {P : α → Poly (HMat ℕ)}

lemma tendsto_op (hp : p.Shell s) (hP : ∀ᶠ i in l, (P i).Shell s)
    (h : ∀ W ∈ D, Tendsto (fun i => P i W) l (𝓝 (p W)))
    (A : DiffOp (HMat ℕ)) {w : α → HMat ℕ} (hw : Tendsto w l (𝓝 W)) :
    Tendsto (fun i => (A • P i) (w i)) l (𝓝 ((A • p) W)) := by
  obtain ⟨_, _, a, v, ha, _, he⟩ := hD.quadrature
  have he' (q : Poly (HMat ℕ)) (hq : q.Shell s) (U : HMat ℕ) :
      (A • q) U = ∑ j, q (a j) * (A • v j) U := by
    nth_rw 1 [he q hq]
    rw [Finset.smul_sum, Poly.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_comm A, Poly.smul_apply]
  rw [he' p hp]
  refine (tendsto_finsetSum _ fun j _ =>
    (h _ (ha j)).mul (((A • v j).continuous.tendsto _).comp hw)).congr' ?_
  exact hP.mono fun i hi => (he' _ hi _).symm

lemma tendsto (hp : p.Shell s) (hP : ∀ᶠ i in l, (P i).Shell s)
    (h : ∀ W ∈ D, Tendsto (fun i => P i W) l (𝓝 (p W)))
    {w : α → HMat ℕ} (hw : Tendsto w l (𝓝 W)) :
    Tendsto (fun i => P i (w i)) l (𝓝 (p W)) := by
  simpa using hD.tendsto_op hp hP h 1 hw

lemma exists_limit (hP : ∀ᶠ i in l, (P i).Shell s)
    (h : ∀ W ∈ D, ∃ x, Tendsto (fun i => P i W) l (𝓝 x)) :
    ∃ p : Poly (HMat ℕ), p.Shell s ∧ ∀ W, Tendsto (fun i => P i W) l (𝓝 (p W)) := by
  obtain ⟨_, _, a, v, ha, hv, he⟩ := hD.quadrature
  choose x hx using fun j => h _ (ha j)
  refine ⟨∑ j, x j • v j, .sum (fun j _ => (hv j).smul _), fun W => ?_⟩
  simp only [Poly.sum_apply, Poly.smul_apply]
  refine (tendsto_finsetSum _ fun j _ =>
    (hx j).mul tendsto_const_nhds).congr' ?_
  filter_upwards [hP] with i hi
  simpa using congrArg (fun p : Poly _ => p W) (he _ hi).symm

end IsCone

instance (s : Finset ℕ) : FiniteDimensional ℝ (subspace s) := by
  obtain ⟨_, _, a, w, _, hw, he⟩ := (IsCone.all s).quadrature
  have h : subspace s = Submodule.span ℝ (Set.range w) := by
    apply le_antisymm
    · intro p hp
      rw [he p hp]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
    · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hw)
  rw [h]
  exact Module.Finite.of_fg (Submodule.fg_span (Set.finite_range _))

/-- Function on widths given by a pinned polynomial. Useful for
continuation in one variable at a time, e.g. split identities. -/
def IsInk (f : HMat ℕ → ℝ) : Prop :=
  ∃ (p : Poly (HMat ℕ)) (s : Finset ℕ), p.Pins s ∧ f = p

lemma Poly.Pins.ink (hp : p.Pins s) : IsInk p := ⟨p, s, hp, rfl⟩

namespace IsInk

lemma const (r : ℝ) : IsInk (fun _ => r) :=
  ⟨_, ∅, .algebraMap r, by ext; simp⟩

lemma add (hf : IsInk f) (hg : IsInk g) : IsInk (fun W => f W + g W) := by
  obtain ⟨p, s, hp, rfl⟩ := hf
  obtain ⟨q, t, hq, rfl⟩ := hg
  exact ⟨_, s ∪ t, (hp.mono Finset.subset_union_left).add (hq.mono Finset.subset_union_right),
    by ext; simp⟩

lemma mul (hf : IsInk f) (hg : IsInk g) : IsInk (fun W => f W * g W) := by
  obtain ⟨p, s, hp, rfl⟩ := hf
  obtain ⟨q, t, hq, rfl⟩ := hg
  exact ⟨_, s ∪ t, (hp.mono Finset.subset_union_left).mul (hq.mono Finset.subset_union_right),
    by ext; simp⟩

lemma neg (hf : IsInk f) : IsInk (fun W => -f W) := by simpa using (const (-1)).mul hf

lemma sub (hf : IsInk f) (hg : IsInk g) : IsInk (fun W => f W - g W) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma div_const (hf : IsInk f) (r : ℝ) : IsInk (fun W => f W / r) := by
  simpa only [div_eq_mul_inv] using hf.mul (const r⁻¹)

lemma shift (hf : IsInk f) (U : HMat ℕ) : IsInk (fun W => f (W+U)) := by
  obtain ⟨p, s, hp, rfl⟩ := hf
  exact ⟨_, s, hp.shift U, by ext; simp⟩

lemma lshift (hf : IsInk f) (U : HMat ℕ) : IsInk (fun W => f (U+W)) := by
  simpa only [add_comm _ U] using hf.shift U

lemma pull (hf : IsInk f) {P : QMat ℕ ℕ} (hc : P.Tint) :
    IsInk (fun W => f (W.pull P)) := by
  obtain ⟨p, s, hp, rfl⟩ := hf
  obtain ⟨t, ht⟩ := P.exists_rows
  exact ⟨_, t, hp.pull hc ht, by ext; simp⟩

variable {ι : Type*} {I : Finset ι} {f : ι → HMat ℕ → ℝ}

lemma sum (hf : ∀ i ∈ I, IsInk (f i)) : IsInk (fun W => ∑ i ∈ I, f i W) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i I hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma prod (hf : ∀ i ∈ I, IsInk (f i)) : IsInk (fun W => ∏ i ∈ I, f i W) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i I hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end IsInk

namespace IsCone
variable (hD : IsCone s D)
include hD

/-- Continuation from the width cone to supported matrices. -/
lemma eq_on (hf : IsInk f) (hg : IsInk g) (h : ∀ W ∈ D, f W = g W) :
    ∀ W, W.On s → f W = g W := by
  obtain ⟨p, _, hp, rfl⟩ := hf
  obtain ⟨q, _, hq, rfl⟩ := hg
  have he := hD.ext
    (hp.pull (.diagId s) (QMat.rows_diagId s))
    (hq.pull (.diagId s) (QMat.rows_diagId s))
    (fun W hw => by
      rw [Poly.pull_apply, Poly.pull_apply, (hD.on hw).pull_diagId]
      exact h W hw)
  intro W hw
  simpa only [Poly.pull_apply, hw.pull_diagId] using DFunLike.congr_fun he W

lemma eq_on₂ (hE : IsCone t E)
    {f g : HMat ℕ → HMat ℕ → ℝ}
    (hf : ∀ U, IsInk (fun W => f W U)) (hf' : ∀ W, IsInk (f W))
    (hg : ∀ U, IsInk (fun W => g W U)) (hg' : ∀ W, IsInk (g W))
    (h : ∀ W U, W ∈ D → U ∈ E → f W U = g W U) :
    ∀ W U, W.On s → U.On t → f W U = g W U :=
  fun W U hw hu => hD.eq_on (hf U) (hg U)
    (fun W hW => hE.eq_on (hf' W) (hg' W) (fun U => h W U hW) U hu)
    W hw

lemma split (hE : IsCone t E)
    {l r : HMat ℕ → ℝ} (hf : IsInk f) (hl : IsInk l) (hr : IsInk r)
    (h : ∀ W U, W ∈ D → U ∈ E → f (W+U) = l W * r U) :
    ∀ W U, W.On s → U.On t → f (W+U) = l W * r U :=
  hD.eq_on₂ hE hf.shift hf.lshift
    (fun _ => hl.mul (.const _)) (fun _ => (IsInk.const _).mul hr) h

end IsCone
end OAI.NumberTheory.BSD.RADCOM.Eul
