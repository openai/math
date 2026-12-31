module

public import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem
public import Mathlib.Analysis.Normed.Operator.Prod
public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.FlowPhys
import OAI.MathematicalPhysics.NewtonianGravity.Canonical
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegMap
import OAI.MathematicalPhysics.NewtonianGravity.RegNC
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
/-!
# Triple: regularized points and passages

* Ordinary and regularized passage relations, angular momentum conservation
  and change of split.
* Rotations, embeddings into higher dimension, time reversal, and their
  compatibility with the regularized charts (for instance, `mapR_write`).

The proofs proceed in layers:

* The regularization library handles the general flow theory. We check
  identities on ordinary states and on binary mode projections and
  injections.
* These feed into a single criterion (`RegEmbedding`) for the action on the
  charts and on regularized passages. In particular this handles the
  converse direction: a passage in higher dimension starting in the
  image already comes from the lower dimension.
* For the vector field identity `XK_mapPt` there's a small extra step.
  Differentiating the Hamiltonian identity alone gives the right pairing
  against vectors in the image, not all vectors. We use reflection in
  the image.

Angular momentum is handled separately: the momentum-inversion chart
preserves its formula. This is why we can extend it as `regJ` and get
conservation on the whole passage.

See also `TripleScale` for unit conversion.
-/

@[expose] public section

noncomputable section

/-!
### Regularized embedding criterion

For symmetries of the triple, we need fairly detailed formulas, not only the
transport of ordinary-endpoint passage. We give a criterion once, to cover
rotations, inclusion in higher dimension, time reversal, and scaling.

An embedding here has the same labels in the source and target. It acts
linearly on each chart and on the whole ambient space, preserving chart
membership. We start from the morphism conditions of `Kepler.RegMap`, which
give exact control of chart coordinates in the image and lifting of passages.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.RegSys

open ContinuousLinearMap

variable {ι Z W : Type} {d e : ℕ}
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {R : RegSys ι d Z} {S : RegSys ι e W}

/-- Criterion for mapping physical readout. Also works on ambient points
which needn't be genuine regularized points. -/
lemma phys_eq_of_read (f : Z → W)
    {x : RegPoint ι Z} {y : RegPoint ι W}
    (hh : ∀ c, y.Has c ↔ x.Has c)
    (ho : y.read none = f (x.read none))
    (hr : ∀ i, S.rest i (y.read (some i)) = f (R.rest i (x.read (some i)))) :
    S.phys y = f (R.phys x) := by
  have he : (fun i => y.Contact i) = (fun i => x.Contact i) := by
    simp only [RegPoint.Contact, RegPoint.Ordinary, hh]
  unfold phys
  rw [he]
  split
  · exact hr _
  · exact ho

private lemma Valid.base_put_invert (hR : R.Valid) (i : ι) (z : Z) :
    R.base i z = R.put i (R.invert i z) (R.q i (R.invert i z), 0) := by
  rw [q, hR.proj_invert, invert, hR.put_put]
  rfl

variable [Fintype ι]

/-- Linear embedding criterion, with maps on ordinary states (`f`), individual
chart coordinates (`g`), and global regularized coordinates (`F`). -/
structure RegEmbedding (R : RegSys ι d Z) (S : RegSys ι e W)
    (a b : ℝ) (f : Z →L[ℝ] W) (g : Option ι → Z →L[ℝ] W)
    (F : RegPoint ι Z → RegPoint ι W) : Prop
    extends R.Morphism S id a b f where
  dom : ∀ z, f z ∈ S.dom ↔ z ∈ R.dom
  eng : ∀ z, S.H (f z) = b ^ 2 * R.H z
  chart : ∀ c z, g c z = f (R.adjust b c z)
  slot : ∀ x c, F x c = weightFactor a b c • ((x c).1, g c (x c).2)
  chart_inj : ∀ c, Function.Injective (g c)

variable {a b h t : ℝ} {f : Z →L[ℝ] W} {g : Option ι → Z →L[ℝ] W}
variable {F : RegPoint ι Z → RegPoint ι W}
variable {c : Option ι} {z : Z} {x y : RegPoint ι Z}

namespace RegEmbedding

variable (H : R.RegEmbedding S a b f g F)
include H

lemma chart_none : g none = f := ContinuousLinearMap.ext (H.chart none)

lemma inj_f : Function.Injective f := H.chart_none ▸ H.chart_inj none

lemma wf_pos (c : Option ι) : 0 < weightFactor a b c := by
  have ha := H.pos
  have hb := H.ne
  cases c <;> unfold weightFactor <;> positivity

lemma injective : Function.Injective F := by
  intro x y he
  funext c
  have h := congrFun he c
  rw [H.slot, H.slot] at h
  have h' := smul_right_injective _ (H.wf_pos c).ne' h
  exact Prod.ext (Prod.mk.inj h').1 (H.chart_inj c (Prod.mk.inj h').2)

lemma read (x : RegPoint ι Z) (c : Option ι) : (F x).read c = g c (x.read c) := by
  simp only [RegPoint.read, RegPoint.wt, H.slot, Prod.smul_fst, smul_eq_mul,
    Prod.smul_snd, mul_inv_rev, mul_smul, inv_smul_smul₀ (H.wf_pos c).ne', map_smul]

lemma write (c : Option ι) (z : Z) : F (R.write c z) = S.write c (g c z) := by
  funext i
  have he := H.write_slot Function.surjective_id c z i
  simp only [Option.map_id_fun, id_eq] at he
  rw [H.slot, H.chart, H.chart, he]

lemma push_eq (hx : R.Good h x) : R.push S id b f x = F x := by
  obtain ⟨c, z, hz, _, rfl⟩ := hx
  rw [H.push_write hz, H.write, H.chart, Option.map_id_fun, id_eq]

private lemma norm_q' (i : ι) (z : Z) :
    ‖S.q i (f z)‖ = a * ‖R.q i z‖ :=
  H.norm_q i z

private lemma norm_q_chart (i : ι) (z : Z) :
    ‖S.q i (g (some i) z)‖ = a * b ^ 2 * ‖R.q i z‖ := by
  rw [H.chart]
  exact H.norm_q_adjust i z

private lemma invert_chart (i : ι) (z : Z) :
    S.invert i (g (some i) z) = f (R.invert i z) := by
  rw [H.chart]
  exact H.invert_adjust i z

private lemma base_chart (i : ι) (z : Z) :
    S.base i (g (some i) z) = f (R.base i z) := by
  obtain ⟨u, _, hu⟩ := H.put i
  simp only [id_eq] at hu
  suffices hq : ∀ w, S.q i (f w) = a • u (R.q i w) by
    rw [H.target.base_put_invert, H.source.base_put_invert, H.invert_chart, hu, map_zero,
      smul_zero, hq]
  intro w
  have he := hu w (R.proj i w).1 (R.proj i w).2
  rw [Prod.mk.eta, R.put_proj] at he
  rw [he, q, H.target.proj_put]
  rfl

private lemma clock_chart (i : ι) (z : Z) :
    S.clock (some i) (g (some i) z) = a * R.clock (some i) z := by
  rw [← H.source.norm_q_invert, ← H.target.norm_q_invert, H.invert_chart, H.norm_q']

lemma mem : g c z ∈ S.chartDom c ↔ z ∈ R.chartDom c := by
  simpa only [Option.map_id_fun, id_eq, ← H.chart] using
    H.chartDom_iff (c := c) (z := z) (fun _ => (H.dom _).mp)

private lemma k_id (i : ι) : S.k i = a * b ^ 2 * R.k i := H.k i

private lemma rest_energy (i : ι) (z : Z) :
    S.Hrest i (f z) = b ^ 2 * R.Hrest i z := by
  have h := H.eng z
  rw [S.H_eq i, R.H_eq i, H.norm_q', H.k_id] at h
  vector [h, H.pos]

lemma K_none (h : ℝ) (z : Z) :
    S.K none (b ^ 2 * h) (g none z) = b ^ 2 * R.K none h z := by
  rw [H.chart_none, K, K, H.eng, mul_sub]

lemma K_some (i : ι) (h : ℝ) (z : Z) :
    S.K (some i) (b ^ 2 * h) (g (some i) z) = a * b ^ 2 * R.K (some i) h z := by
  rw [K, K, H.k_id, H.clock_chart, H.norm_q_chart, H.base_chart, H.rest_energy]
  vector

lemma K_zero : S.K c (b ^ 2 * h) (g c z) = 0 ↔ R.K c h z = 0 := by
  have hb := pow_ne_zero 2 H.ne
  cases c with
  | none => rw [H.K_none, mul_eq_zero_iff_left hb]
  | some i => rw [H.K_some, mul_eq_zero_iff_left (mul_ne_zero H.pos.ne' hb)]

lemma good : S.Good (b ^ 2 * h) (F x) ↔ R.Good h x := by
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := hx.exists_has H.target
    refine ⟨c, x.read c, H.mem.mp (by rw [← H.read]; exact hx.mem H.target hc),
      H.K_zero.mp (by rw [← H.read]; exact hx.zero H.target hc), H.injective ?_⟩
    rw [H.write, ← H.read, hx.write_read H.target hc]
  · intro hx
    rw [← H.push_eq hx]
    exact H.good_push hx

lemma K_sign (ha : a = 1) (hb : b ^ 2 = 1) (c : Option ι) (h : ℝ) (z : Z) :
    S.K c h (g c z) = R.K c h z := by
  cases c with
  | none => simpa only [hb, one_mul] using H.K_none h z
  | some i => simpa only [ha, hb, one_mul] using H.K_some i h z

lemma dK_sign (ha : a = 1) (hb : b ^ 2 = 1) (hz : z ∈ R.chartDom c) (h : ℝ) (u : Z) :
    fderiv ℝ (S.K c h) (g c z) (g c u) = fderiv ℝ (R.K c h) z u := by
  have he : S.K c h ∘ g c = R.K c h := funext (H.K_sign ha hb c h)
  have hd := (H.target.analyticAt_K h (H.mem.mpr hz)).differentiableAt
  rw [← he, fderiv_comp z hd (g c).differentiableAt, (g c).fderiv, comp_apply]

variable [FiniteDimensional ℝ Z] [FiniteDimensional ℝ W]

lemma lift {v : RegPoint ι W} (hp : S.Pass (b ^ 2 * h) (F x) v (a / b * t)) :
    ∃ y, R.Pass h x y t ∧ F y = v := by
  have hx := H.good.mp hp.good_left
  rw [← H.push_eq hx] at hp
  obtain ⟨y, hy, he⟩ := H.lift_pass Function.surjective_id H.inj_f
    (fun _ => (H.dom _).mp) hx hp
  exact ⟨y, hy, by rwa [← H.push_eq hy.good_right]⟩

lemma pass_iff_full : S.Pass (b ^ 2 * h) (F x) (F y) (a / b * t) ↔ R.Pass h x y t := by
  constructor
  · intro hp
    obtain ⟨y', hy, he⟩ := H.lift hp
    rw [← H.injective he]
    exact hy
  · intro hp
    rw [← H.push_eq hp.good_left, ← H.push_eq hp.good_right]
    exact H.pass hp

end RegEmbedding
end OAI.MathematicalPhysics.NewtonianGravity.RegSys

namespace OAI.MathematicalPhysics.NewtonianGravity.Triple

open scoped FastNormed FastBox FastBoxCLM FastCoord

open NC ContinuousLinearMap

variable {d d' d'' : ℕ}
section
variable {m : M} {h r t : ℝ} {c : Option Split} {x y : RPt d} {z w : Pt d}

private lemma analytic_slice {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → F → G) {e : E} {x : F}
    (hf : AnalyticAt ℝ (fun p => f p.1 p.2) (e, x)) :
    AnalyticAt ℝ (f e) x :=
  hf.comp (analyticAt_const.prod analyticAt_id)

/-! ### Regularized system, points and passage -/

lemma J_smul (t : ℝ) (z : Pt d) : J (t • z) = t ^ 2 • J z := by
  unfold J
  vector

private lemma sum_wt_sq_ne_zero (hc : x.Has c) : ∑ c, x.wt c ^ 2 ≠ 0 :=
  (Finset.sum_pos' (fun c _ => sq_nonneg (x.wt c)) ⟨c, Finset.mem_univ _, pow_pos hc _⟩).ne'

private lemma regJ_of_slots (hc : x.Has c) (J₀ : Biv d)
    (he : ∀ c, J (x c).2 = (x.wt c) ^ 2 • J₀) :
    regJ x = J₀ := by
  simp only [regJ, he, ← Finset.sum_smul, inv_smul_smul₀ (sum_wt_sq_ne_zero hc)]

section
variable (hm : m.Pos)
include hm

lemma sys_valid (d : ℕ) : (sys m d).Valid := Split.A.valid hm d

lemma XK_ne_zero (hz : z ∈ (sys m d).chartDom c) (hk : (sys m d).K c h z = 0) :
    (sys m d).XK c h z ≠ 0 := by
  apply (sys_valid hm d).XK_ne_zero _ hz hk
  intro v hv _
  rw [sys, Split.A.reg_ordinary] at hv
  rw [sys, Split.A.reg_vec hm hv]
  exact Split.A.vec_ne_zero hm hv

lemma fderiv_K_ne_zero (hz : z ∈ (sys m d).chartDom c) (hk : (sys m d).K c h z = 0) :
    fderiv ℝ ((sys m d).K c h) z ≠ 0 := by
  intro he
  apply XK_ne_zero hm hz hk
  rw [RegSys.XK, he, map_zero]

open Split in
lemma J_invert (i : Split) (z : Pt d) : J ((sys m d).invert i z) = J z := by
  rw [← A.J_change i hm z, ← A.J_change i hm]
  simp only [RegSys.invert, RegSys.put, RegSys.rest, sys, reg_proj, comp_apply,
    map_add, map_sub, A.change_inj i hm, J, binaryInj_apply, binary_apply]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_self,
    zero_add, add_zero, RegSys.wedge_invert]

lemma regJ_ofOrd (hz : z ∈ (sys m d).ordinary) :
    regJ ((sys m d).ofOrd z) = J z := by
  refine regJ_of_slots (RegSys.ordinary_ofOrd hz) _ ?_
  intro c
  cases c with
  | none => simp only [RegPoint.wt, RegSys.ofOrd_none, J_smul]
  | some i => simp only [RegPoint.wt, RegSys.ofOrd_some, J_smul, J_invert hm]

lemma regJ_write (hz : z ∈ (sys m d).chartDom c) :
    regJ ((sys m d).write c z) = J z := by
  cases c with
  | none => exact regJ_ofOrd hm hz
  | some i =>
    by_cases hp : (sys m d).p i z = 0
    · refine regJ_of_slots ((sys_valid hm d).has_write hz) _ ?_
      rw [RegSys.write_some_zero _ _ _ hp]
      intro c
      dsimp only [RegPoint.wt]
      split
      · exact J_smul ..
      · simp [J]
    · rw [RegSys.write_some_ne _ _ _ hp,
        regJ_ofOrd hm ((sys_valid hm d).ordinary_invert hz hp), J_invert hm]

lemma regJ_eq (hx : (sys m d).Good h x) (hc : x.Has c) :
    regJ x = J (x.read c) := by
  have hv := sys_valid hm d
  simpa only [hx.write_read hv hc] using regJ_write hm (hx.mem hv hc)

lemma regJ_eq_phys (hx : (sys m d).Good h x) :
    regJ x = J ((sys m d).phys x) := by
  obtain ⟨c, hc⟩ := hx.exists_has (sys_valid hm d)
  rw [regJ_eq hm hx hc, hx.eq_of_invariant (sys_valid hm d) hc (J_invert hm)]

lemma ncAt_regJ (hx : (sys m d).Good h x) : NCAt regJ x := by
  obtain ⟨c, hc⟩ := hx.exists_has (sys_valid hm d)
  have h := sum_wt_sq_ne_zero hc
  unfold RegPoint.wt at h
  unfold regJ RegPoint.wt
  apply NCAt.smul
  · nc
  · apply NCAt.sum; intro i _
    nc [ncAt_J (x i).2]

end

namespace Pass

lemma good_left (hp : Pass m h x y t) : (sys m d).Good h x := RegSys.Pass.good_left hp

lemma good_right (hp : Pass m h x y t) : (sys m d).Good h y := RegSys.Pass.good_right hp

lemma refl (hx : (sys m d).Good h x) : Pass m h x x 0 := RegSys.Pass.refl hx

lemma symm (hp : Pass m h x y t) : Pass m h y x (-t) := RegSys.Pass.symm hp

lemma trans (hp : Pass m h x y t) {u : RPt d} (hp' : Pass m h y u r) (hm : m.Pos) :
    Pass m h x u (t + r) :=
  RegSys.Pass.trans hp hp' (sys_valid hm d)

lemma unique (hp : Pass m h x y t) {u : RPt d} (hp' : Pass m h x u t) (hm : m.Pos) :
    y = u :=
  RegSys.Pass.unique hp hp' (sys_valid hm d)

lemma angular (hp : Pass m h x y t) (hm : m.Pos) :
    regJ y = regJ x := by
  rw [regJ_eq_phys hm hp.good_right, regJ_eq_phys hm hp.good_left]
  refine RegSys.Pass.invariant hp (sys_valid hm d) (J_invert hm)
    (fun z => (ncAt_J z).analyticAt.differentiableAt) ?_
  intro z hz
  rw [sys, Split.A.reg_ordinary] at hz
  rw [sys, Split.A.reg_vec hm hz, Split.A.fderiv_J_vec hm]

end Pass

/-! ### Ordinary chart in arbitrary split -/

namespace Split

variable (s s' : Split)

section
variable (hm : m.Pos)
include hm

lemma ord_A (z : Pt d) : A.ord m z = (sys m d).ofOrd z := by
  rw [ord, A.change_self hm]

lemma ord_change (z : Pt d) : s'.ord m (s.change s' m z) = s.ord m z := by
  rw [ord, change_change _ _ _ hm, ord]

private lemma change_mem (z : Pt d) : s.change A m z ∈ (sys m d).ordinary ↔ z ∈ s.dom m := by
  rw [sys, reg_ordinary, change_mem_dom _ _ hm]

private lemma mem_of_has_ord (ho : (s.ord m z).Has c) : z ∈ s.dom m := by
  rw [← s.change_mem hm]
  refine ⟨Set.mem_univ _, fun i hi => ?_⟩
  unfold ord RegPoint.Has RegPoint.wt at ho
  apply ho.ne'
  cases c with
  | none =>
    simp only [RegSys.ofOrd_none]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, norm_zero])
  | some j =>
    simp only [RegSys.ofOrd_some]
    by_cases hij : i = j
    · subst j
      rw [hi, norm_zero, zero_mul, zero_mul]
    · have h : (sys m d).prodRest j (s.change A m z) = 0 := by
        unfold RegSys.prodRest
        let : DecidableEq Split := fun _ _ => Classical.propDecidable _
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
        rw [hi, norm_zero]
      rw [h, zero_pow (by decide), mul_zero]

lemma read_ord (hz : z ∈ s.dom m) :
    (s.ord m z).read none = s.change A m z :=
  RegSys.read_ofOrd ((s.change_mem hm z).mpr hz)

lemma ordinary_ord : (s.ord m z).Ordinary ↔ z ∈ s.dom m :=
  ⟨s.mem_of_has_ord hm, fun hz => RegSys.ordinary_ofOrd ((s.change_mem hm z).mpr hz)⟩

lemma good_ord : (sys m d).Good h (s.ord m z) ↔ z ∈ s.dom m ∧ s.H m z = h := by
  have hv := sys_valid hm d
  by_cases hz : z ∈ s.dom m
  · rw [and_iff_right hz, ord, hv.good_ofOrd_iff ((s.change_mem hm z).mpr hz),
      sys, A.reg_H, s.H_change _ hm]
  · refine ⟨fun h => ?_, fun h => (hz h.1).elim⟩
    obtain ⟨_, hc⟩ := h.exists_has hv
    exact (hz (s.mem_of_has_ord hm hc)).elim

lemma regJ_ord (hz : z ∈ s.dom m) : regJ (s.ord m z) = J z := by
  rw [ord, regJ_ofOrd hm ((s.change_mem hm z).mpr hz), J_change _ _ hm]

lemma injOn_ord (d : ℕ) : Set.InjOn (s.ord m) (s.dom m (d := d)) := by
  intro z hz w hw he
  have h := congrArg (RegPoint.read none) he
  rw [s.read_ord hm hz, s.read_ord hm hw] at h
  simpa only [change_change _ _ _ hm, change_self _ hm] using congrArg (A.change s m) h

lemma ord_read (hx : (sys m d).Good h x) (ho : x.Ordinary) :
    s.ord m (A.change s m (x.read none)) = x := by
  rw [ord_change _ _ hm, ord_A hm, hx.ofOrd_read (sys_valid hm d) ho]

lemma ncAt_ord (hz : z ∈ s.dom m) :
    NCAt (fun p : M × Pt d => s.ord p.1 p.2) (m, z) := by
  have h₁ : NCAt (fun p : M × Pt d => (p.1, s.change A p.1 p.2)) (m, z) := by
    nc [s.ncAt_change A hm d]
  exact ((A.ncFamilyOn d).ncAt_ofOrd hm ((s.change_mem hm z).mpr hz)).fun_comp
    (f := fun p : M × Pt d => (p.1, s.change A p.1 p.2)) h₁

lemma analyticAt_ord (hz : z ∈ s.dom m) :
    AnalyticAt ℝ (s.ord m) z :=
  analytic_slice s.ord (s.ncAt_ord hm hz).analyticAt

lemma pull2_ord (hz : z ∈ s.dom m) :
    Symp.pull2 (regForm d) (s.ord m) z = form d := by
  have hv := sys_valid hm d
  have h := (s.change_mem hm z).mpr hz
  change Symp.pull2 _ ((sys m d).ofOrd ∘ _) z = _
  rw [Symp.pull2,
    fderiv_comp z (hv.analyticAt_ofOrd h).differentiableAt (s.change A m).differentiableAt,
    (s.change A m).fderiv, Symp.pull_comp]
  change Symp.pull (Symp.pull2 (RegPoint.form _) (sys m d).ofOrd _) _ = _
  rw [hv.pull2_ofOrd (A.compatible m d) h]
  exact ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => s.form_change A hm x y

lemma morphism_change (d : ℕ) :
    (s.reg m d).Morphism (s'.reg m d) id 1 1 (s.change s' m) :=
  (s.canonical_change s' hm d).morphism

lemma pass_change_iff :
    s'.Pass m r (s.change s' m z) (s.change s' m w) ↔ s.Pass m r z w := by
  simpa only [div_one, one_mul, Pass] using
    (s.canonical_change s' hm d).passOrd_iff (t := r) (z := z) (w := w) Function.surjective_id

lemma pass_ord_iff :
    Triple.Pass m h (s.ord m z) (s.ord m w) r ↔ s.Pass m r z w ∧ s.H m z = h := by
  rw [← s.pass_change_iff A hm]
  have he : (sys m d).H (s.change A m z) = s.H m z := s.H_change A hm _
  constructor
  · intro hp
    obtain ⟨hz, he'⟩ := (s.good_ord hm).mp hp.good_left
    have hw := ((s.good_ord hm).mp hp.good_right).1
    exact ⟨⟨(s.change_mem hm z).mpr hz, (s.change_mem hm w).mpr hw,
      show (sys m d).Pass _ _ _ _ from by rw [he, he']; exact hp⟩, he'⟩
  · rintro ⟨hp, he'⟩
    rw [← he', ← he]
    exact hp.2.2

end

namespace Pass

variable {s}

lemma left_mem (hp : s.Pass m r z w) : z ∈ s.dom m := by
  rw [← s.reg_ordinary]
  exact hp.1

lemma right_mem (hp : s.Pass m r z w) : w ∈ s.dom m := by
  rw [← s.reg_ordinary]
  exact hp.2.1

lemma energy (hp : s.Pass m r z w) (hm : m.Pos) : s.H m w = s.H m z := by
  rw [← s.reg_H]
  exact RegSys.PassOrd.energy hp (s.valid hm d)

lemma angular (hp : s.Pass m r z w) (hm : m.Pos) : J w = J z := by
  have h := ((s.pass_ord_iff hm).mpr ⟨hp, rfl⟩).angular hm
  rwa [s.regJ_ord hm hp.left_mem, s.regJ_ord hm hp.right_mem] at h

lemma refl (hz : z ∈ s.dom m) : s.Pass m 0 z z := RegSys.PassOrd.refl (by rwa [s.reg_ordinary])

lemma symm (hp : s.Pass m r z w) (hm : m.Pos) : s.Pass m (-r) w z :=
  RegSys.PassOrd.symm hp (s.valid hm d)

lemma trans (hp : s.Pass m r z w) {v : Pt d} (hp' : s.Pass m t w v) (hm : m.Pos) :
    s.Pass m (r + t) z v :=
  RegSys.PassOrd.trans hp hp' (s.valid hm d)

lemma unique (hp : s.Pass m r z w) {v : Pt d} (hp' : s.Pass m r z v) (hm : m.Pos) :
    w = v :=
  RegSys.PassOrd.unique hp hp' (s.valid hm d)

end Pass
end Split

/-! ### Slotwise actions (keeping weights) -/

lemma mapCharts_apply (f : Pt d →L[ℝ] Pt d') (x : RPt d) (c : Option Split) :
    mapCharts f x c = ((x c).1, f (x c).2) := rfl

private lemma ncAt_mapCharts (f : Pt d →L[ℝ] Pt d') : NCAt mapCharts f := by
  unfold mapCharts
  nc

private lemma read_mapCharts (f : Pt d →L[ℝ] Pt d') (x : RPt d) (c : Option Split) :
    (mapCharts f x).read c = f (x.read c) := by
  simp only [RegPoint.read, RegPoint.wt, mapCharts_apply, map_smul]

private lemma readNum_mapCharts (f : Pt d →L[ℝ] Pt d') (x u : RPt d) (c : Option Split) :
    RegPoint.readNum c (mapCharts f x) (mapCharts f u) = f (RegPoint.readNum c x u) := by
  simp only [RegPoint.readNum, comp_apply, sub_apply, smulRight_apply,
    smul_apply, proj_apply, mapCharts_apply, map_sub, map_smul]
  rfl

private lemma regForm_mapCharts (f : Pt d →L[ℝ] Pt d') {b : ℝ}
    (hf : ∀ z w, form d' (f z) (f w) = b * form d z w)
    (x u v : RPt d) :
    regForm d' (mapCharts f x) (mapCharts f u) (mapCharts f v) =
      b * regForm d x u v := by
  simp only [regForm, RegPoint.form, smul_apply, sum_apply, Symp.pull_apply, readNum_mapCharts, hf,
    ← Finset.mul_sum, smul_eq_mul, RegPoint.wt, mapCharts_apply]
  rw [mul_left_comm]

/-! ### Orthogonal embeddings -/

section

variable (R : V d →L[ℝ] V d')

lemma mapR_apply (x : RPt d) (c : Option Split) :
    mapR R x c = ((x c).1, mapPt R (x c).2) := rfl

lemma ncAt_mapR : NCAt mapR R := (ncAt_mapCharts _).fun_comp (ncAt_mapPt R)

lemma wt_mapR (c : Option Split) (x : RPt d) :
    (mapR R x).wt c = x.wt c := rfl

lemma has_mapR : (mapR R x).Has c ↔ x.Has c := Iff.rfl

lemma ordinary_mapR : (mapR R x).Ordinary ↔ x.Ordinary := Iff.rfl

lemma read_mapR (c : Option Split) (x : RPt d) :
    (mapR R x).read c = mapPt R (x.read c) :=
  read_mapCharts ..

lemma mapR_mapR (S : V d' →L[ℝ] V d'') (x : RPt d) :
    mapR S (mapR R x) = mapR (S.comp R) x := rfl

lemma mapR_one (x : RPt d) : mapR 1 x = x := rfl

lemma regJ_mapR (S : V d →L[ℝ] V d) (x : RPt d) :
    regJ (mapR S x) = wedgeMap S (regJ x) := by
  simp only [regJ, wt_mapR, mapR_apply, J_mapPt, map_smul, map_sum]

variable {R}

lemma norm_mapR (hR : ∀ v, ‖R v‖ = ‖v‖) (x : RPt d) :
    ‖mapR R x‖ = ‖x‖ := by
  rw [Pi.norm_def, Pi.norm_def]
  apply congrArg
  refine Finset.sup_congr rfl fun c _ => ?_
  apply Subtype.ext
  change ‖mapR R x c‖ = ‖x c‖
  rw [Prod.norm_def, Prod.norm_def (x c), mapR_apply, norm_mapPt hR]

lemma injective_mapR (hR : ∀ v, ‖R v‖ = ‖v‖) :
    Function.Injective (mapR R) :=
  LinearIsometry.injective (show RPt d →ₗᵢ[ℝ] RPt d' from ⟨(mapR R).toLinearMap, norm_mapR hR⟩)

lemma regForm_mapR (hR : ∀ v, ‖R v‖ = ‖v‖) (x u v : RPt d) :
    regForm d' (mapR R x) (mapR R u) (mapR R v) = regForm d x u v := by
  rw [mapR, regForm_mapCharts _ (b := 1) (fun _ _ => by rw [form_mapPt hR, one_mul]), one_mul]

namespace Split

variable (s : Split) (hm : m.Pos) (hR : ∀ v, ‖R v‖ = ‖v‖)
include hm hR

omit hm hR in
lemma reg_inj_mapPt (R : V d →L[ℝ] V d') (m : M) (i : Split) (u : V d × V d) :
    mapPt R ((s.reg m d).inj i u) = (s.reg m d').inj i (R u.1, R u.2) := by
  rw [reg_inj, reg_inj, comp_apply, comp_apply, ← change_mapPt]
  simp only [binaryInj_apply, mapPt_apply, mapQ_apply, map_zero]

private lemma embedding_mapPt :
    (s.reg m d).RegEmbedding (s.reg m d') 1 1 (mapPt R) (fun _ => mapPt R) (mapR R) where
  source := s.valid hm d
  target := s.valid hm d'
  inj := Function.injective_id
  pos := one_pos
  ne := one_ne_zero
  put i := ⟨R, hR, RegSys.put_map_of_linear
    (fun z => by rw [id_eq, reg_proj_mapPt, one_smul, one_smul])
    (fun _ _ => by rw [id_eq, reg_inj_mapPt, one_smul, one_smul])⟩
  k i := by simp [reg_k]
  clear z _ := (RegSys.clearFor_of_surjective Function.surjective_id _).mpr (Set.mem_univ _)
  energy z _ := by rw [reg_H, reg_H, H_mapPt _ _ hR, one_pow, one_mul]
  vec z hz := by
    rw [reg_ordinary] at hz
    rw [reg_vec _ hm hz, reg_vec _ hm ((s.mapPt_mem_dom _ hR).mpr hz),
      vec_mapPt _ _ hR, div_one, one_smul]
  dom _ := by simp [reg_dom]
  eng z := by rw [reg_H, reg_H, H_mapPt _ _ hR, one_pow, one_mul]
  chart _ _ := by rw [RegSys.adjust_of_sq_one _ (one_pow _), id_eq]
  slot _ _ := by rw [RegSys.weightFactor_of_sq_one (one_pow _), one_smul, mapR_apply]
  chart_inj _ := LinearIsometry.injective
    (show Pt d →ₗᵢ[ℝ] Pt d' from ⟨(mapPt R).toLinearMap, norm_mapPt hR⟩)

lemma morphism_mapPt :
    (s.reg m d).Morphism (s.reg m d') id 1 1 (mapPt R) :=
  (s.embedding_mapPt hm hR).toMorphism

lemma pass_map_iff :
    s.Pass m r (mapPt R z) (mapPt R w) ↔ s.Pass m r z w := by
  have e := s.embedding_mapPt hm hR
  simpa only [div_one, one_mul, Pass] using
    e.passOrd_iff (t := r) (z := z) (z' := w) Function.surjective_id
      e.inj_f (fun _ => (e.dom _).mp)

lemma lift_pass_map {w' : Pt d'} (hp : s.Pass m r (mapPt R z) w') :
    ∃ w, s.Pass m r z w ∧ mapPt R w = w' := by
  have e := s.embedding_mapPt hm hR
  exact e.lift_passOrd Function.surjective_id e.inj_f (fun _ => (e.dom _).mp)
    (by rw [div_one, one_mul]; exact hp)

lemma mapR_ord (z : Pt d) :
    mapR R (s.ord m z) = s.ord m (mapPt R z) := by
  rw [ord, ord, change_mapPt]
  exact (A.embedding_mapPt hm hR).write none _

end Split

variable (hm : m.Pos) (hR : ∀ v, ‖R v‖ = ‖v‖)
include hm hR

lemma mapR_write (c : Option Split) (z : Pt d) :
    mapR R ((sys m d).write c z) = (sys m d').write c (mapPt R z) :=
  (Split.A.embedding_mapPt hm hR).write c z

lemma mapPt_mem_chartDom :
    mapPt R z ∈ (sys m d').chartDom c ↔ z ∈ (sys m d).chartDom c :=
  (Split.A.embedding_mapPt hm hR).mem

lemma sys_K_mapPt (c : Option Split) (h : ℝ) (z : Pt d) :
    (sys m d').K c h (mapPt R z) = (sys m d).K c h z :=
  (Split.A.embedding_mapPt hm hR).K_sign rfl (one_pow _) c h z

private lemma XK_mapPt_pair (hz : z ∈ (sys m d).chartDom c) (h : ℝ) (u : Pt d) :
    form d' ((sys m d').XK c h (mapPt R z)) (mapPt R u) =
      form d ((sys m d).XK c h z) u := by
  rw [sys, sys, (Split.A.compatible m d').apply_XK, (Split.A.compatible m d).apply_XK]
  exact (Split.A.embedding_mapPt hm hR).dK_sign rfl (one_pow _) hz h u

omit hR in
private lemma XK_ortho {U : V d →L[ℝ] V d} (hU : ∀ v, ‖U v‖ = ‖v‖)
    (hz : z ∈ (sys m d).chartDom c) (h : ℝ) :
    (sys m d).XK c h (mapPt U z) = mapPt U ((sys m d).XK c h z) := by
  apply (isSymp_form d).ext_right
  intro u
  obtain ⟨v, rfl⟩ := (tensorMap_mapPt hU).bij.surjective u
  rw [XK_mapPt_pair hm hU hz, form_mapPt hU]

omit hm hR in
private lemma exists_reflection (R : V d →L[ℝ] V d') :
    ∃ U : V d' →L[ℝ] V d', (∀ v, ‖U v‖ = ‖v‖) ∧
      ∀ w, mapPt U w = w ↔ w ∈ Set.range (mapPt R) := by
  let U := R.range.reflection.toContinuousLinearEquiv.toContinuousLinearMap
  have he (v) : U v = v ↔ ∃ u, R u = v := Submodule.reflection_eq_self_iff v
  refine ⟨U, R.range.reflection.norm_map, ?_⟩
  rintro ⟨⟨x, y⟩, ⟨p, q⟩⟩
  simp only [Set.mem_range, Prod.exists, mapPt_apply, mapQ_apply, Prod.mk.injEq, he,
    exists_and_left, exists_and_right]

lemma XK_mapPt (hz : z ∈ (sys m d).chartDom c) (h : ℝ) :
    (sys m d').XK c h (mapPt R z) = mapPt R ((sys m d).XK c h z) := by
  -- The vector field at the image lies in the image too, by reflection symmetry.
  obtain ⟨U, hU, he⟩ := exists_reflection R
  have hw := XK_ortho hm hU ((mapPt_mem_chartDom hm hR).mpr hz) h
  rw [(he _).mpr ⟨_, rfl⟩] at hw
  obtain ⟨v, hv⟩ := (he _).mp hw.symm
  rw [← hv]
  apply congrArg
  apply (isSymp_form d).ext_right
  intro u
  rw [← form_mapPt hR, hv, XK_mapPt_pair hm hR hz]

lemma good_mapR : (sys m d').Good h (mapR R x) ↔ (sys m d).Good h x := by
  simpa only [one_pow, one_mul] using (Split.A.embedding_mapPt hm hR).good (h := h) (x := x)

omit hm hR in
lemma phys_mapR (m : M) (R : V d →L[ℝ] V d') (x : RPt d) :
    (sys m d').phys (mapR R x) = mapPt R ((sys m d).phys x) := by
  apply RegSys.phys_eq_of_read (mapPt R) (fun _ => has_mapR R) (read_mapR ..)
  intro i
  rw [sys, sys, read_mapR, RegSys.rest, RegSys.rest, map_sub, Split.reg_proj_mapPt,
    Split.reg_inj_mapPt]
  rfl

lemma pass_map_iff :
    Pass m h (mapR R x) (mapR R y) t ↔ Pass m h x y t := by
  simpa only [one_pow, div_one, one_mul, Pass] using
    (Split.A.embedding_mapPt hm hR).pass_iff_full (h := h) (t := t) (x := x) (y := y)

lemma lift_pass_map {y' : RPt d'} (hp : Pass m h (mapR R x) y' t) :
    ∃ y, Pass m h x y t ∧ mapR R y = y' :=
  (Split.A.embedding_mapPt hm hR).lift (by rw [one_pow, div_one, one_mul, one_mul]; exact hp)

end

/-! ### Time reversal -/

section

lemma revR_apply (x : RPt d) (c : Option Split) :
    revR d x c = ((x c).1, rev d (x c).2) := rfl

lemma ncConst_revR (d : ℕ) : NCConst (revR d) := (ncAt_mapCharts _).ncConst (ncConst_rev d)

lemma wt_revR (c : Option Split) (x : RPt d) :
    (revR d x).wt c = x.wt c := rfl

lemma has_revR : (revR d x).Has c ↔ x.Has c := Iff.rfl

lemma ordinary_revR : (revR d x).Ordinary ↔ x.Ordinary := Iff.rfl

lemma read_revR (c : Option Split) (x : RPt d) :
    (revR d x).read c = rev d (x.read c) :=
  read_mapCharts ..

lemma revR_revR (x : RPt d) : revR d (revR d x) = x := by
  funext c; simp only [revR_apply, rev_rev]

lemma revR_mapR (R : V d →L[ℝ] V d') (x : RPt d) :
    revR d' (mapR R x) = mapR R (revR d x) := by
  funext c; simp only [revR_apply, mapR_apply, rev_mapPt]

lemma regJ_revR (x : RPt d) : regJ (revR d x) = -regJ x := by
  simp only [regJ, wt_revR, revR_apply, J_rev, Finset.sum_neg_distrib, smul_neg]

lemma regForm_revR (x u v : RPt d) :
    regForm d (revR d x) (revR d u) (revR d v) = -regForm d x u v := by
  rw [revR, regForm_mapCharts _ (b := -1) (by simp [form_rev]), neg_one_mul]

namespace Split

variable (s : Split) (hm : m.Pos)
include hm

omit hm in
lemma reg_proj_rev (m : M) (i : Split) (z : Pt d) :
    (s.reg m d).proj i (rev d z) = ((s.reg m d).q i z, -(s.reg m d).p i z) := by
  rw [RegSys.q, RegSys.p, reg_proj, comp_apply, change_rev]
  rfl

omit hm in
lemma reg_inj_rev (m : M) (i : Split) (x : V d × V d) :
    rev d ((s.reg m d).inj i x) = (s.reg m d).inj i (x.1, -x.2) := by
  rw [reg_inj, comp_apply, comp_apply, ← change_rev]
  simp only [binaryInj_apply, rev_apply, Prod.neg_mk, neg_zero]

private lemma embedding_rev (d : ℕ) :
    (s.reg m d).RegEmbedding (s.reg m d) 1 (-1) (rev d) (fun _ => rev d) (revR d) where
  source := s.valid hm d
  target := s.valid hm d
  inj := Function.injective_id
  pos := one_pos
  ne := neg_ne_zero.mpr one_ne_zero
  put i := ⟨1, fun _ => rfl, RegSys.put_map_of_linear
    (by simp [reg_proj_rev]) (by simp [reg_inj_rev])⟩
  k _ := by simp
  clear z _ := (RegSys.clearFor_of_surjective Function.surjective_id _).mpr (Set.mem_univ _)
  energy z _ := by simp [reg_H, H_rev]
  vec z hz := by
    rw [reg_ordinary] at hz
    rw [reg_vec _ hm hz, reg_vec _ hm ((s.rev_mem_dom _).mpr hz), vec_rev]
    simp
  dom _ := by simp [reg_dom]
  eng z := by simp [reg_H, H_rev]
  chart _ _ := by rw [RegSys.adjust_of_sq_one _ (by simp), id_eq]
  slot _ _ := by rw [RegSys.weightFactor_of_sq_one (by simp), one_smul, revR_apply]
  chart_inj _ := Function.LeftInverse.injective rev_rev

lemma morphism_rev (d : ℕ) :
    (s.reg m d).Morphism (s.reg m d) id 1 (-1) (rev d) :=
  (s.embedding_rev hm d).toMorphism

lemma pass_rev_iff :
    s.Pass m (-r) (rev d z) (rev d w) ↔ s.Pass m r z w := by
  have e := s.embedding_rev hm d
  simpa [Pass] using e.passOrd_iff (z := z) (z' := w) (t := r)
    Function.surjective_id e.inj_f (fun _ => (e.dom _).mp)

lemma revR_ord (z : Pt d) :
    revR d (s.ord m z) = s.ord m (rev d z) := by
  rw [ord, ord, change_rev]
  exact (A.embedding_rev hm d).write none _

end Split

variable (hm : m.Pos)
include hm

lemma revR_write (c : Option Split) (z : Pt d) :
    revR d ((sys m d).write c z) = (sys m d).write c (rev d z) :=
  (Split.A.embedding_rev hm d).write c z

lemma rev_mem_chartDom :
    rev d z ∈ (sys m d).chartDom c ↔ z ∈ (sys m d).chartDom c :=
  (Split.A.embedding_rev hm d).mem

lemma sys_K_rev (c : Option Split) (h : ℝ) (z : Pt d) :
    (sys m d).K c h (rev d z) = (sys m d).K c h z :=
  (Split.A.embedding_rev hm d).K_sign rfl (by simp) c h z

lemma XK_rev (hz : z ∈ (sys m d).chartDom c) (h : ℝ) :
    (sys m d).XK c h (rev d z) = -rev d ((sys m d).XK c h z) := by
  apply (isSymp_form d).ext_right
  intro u
  obtain ⟨v, rfl⟩ : ∃ v, rev d v = u := ⟨_, rev_rev u⟩
  rw [map_neg (form d), neg_apply (form d _), form_rev, neg_neg, sys,
    (Split.A.compatible m d).apply_XK, (Split.A.compatible m d).apply_XK]
  exact (Split.A.embedding_rev hm d).dK_sign rfl (by simp) hz h v

lemma good_revR : (sys m d).Good h (revR d x) ↔ (sys m d).Good h x := by
  simpa using (Split.A.embedding_rev hm d).good (h := h) (x := x)

omit hm in
lemma phys_revR (m : M) (x : RPt d) :
    (sys m d).phys (revR d x) = rev d ((sys m d).phys x) := by
  apply RegSys.phys_eq_of_read (rev d) (fun _ => has_revR) (read_revR ..)
  intro i
  rw [sys, read_revR, RegSys.rest, RegSys.rest, map_sub, Split.reg_proj_rev, Split.reg_inj_rev]
  rfl

lemma pass_rev_iff :
    Pass m h (revR d x) (revR d y) (-t) ↔ Pass m h x y t := by
  simpa [Pass] using
    (Split.A.embedding_rev hm d).pass_iff_full (h := h) (t := t) (x := x) (y := y)

end

/-! ### Additional differential formulas -/

def mapQL (d d' : ℕ) : (V d →L[ℝ] V d') →L[ℝ] Q d →L[ℝ] Q d' :=
  (prodMapL ℝ _ _ _ _).comp (ContinuousLinearMap.prod 1 1)

def mapPtL (d d' : ℕ) : (V d →L[ℝ] V d') →L[ℝ] Pt d →L[ℝ] Pt d' :=
  (prodMapL ℝ _ _ _ _).comp ((mapQL d d').prod (mapQL d d'))

lemma mapQL_apply (R : V d →L[ℝ] V d') : mapQL d d' R = mapQ R := rfl

lemma mapPtL_apply (R : V d →L[ℝ] V d') : mapPtL d d' R = mapPt R := rfl

lemma fderiv_J_spin (w : Biv 3) (z : Pt 3) :
    fderiv ℝ J z (mapPt (spin w) z) = wedge w (J z) := by
  have h (x y : V 3) :
      wedge x (spin w y) + wedge (spin w x) y = wedge w (wedge x y) := by
    rw [spin_three, wedge_wedge', wedge_wedge, wedge_wedge']
    vector
  simp only [fderiv_J, mapPt_apply, mapQ_apply, J, map_add]
  rw [add_add_add_comm, h, h]

lemma Split.accel_smul (s : Split) (m : M) {a : ℝ} (ha : 0 < a) (q : Q d) :
    s.accel m (a • q) = (a ^ 2)⁻¹ • s.accel m q := by
  rw [accel, accel, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [map_smul, Prod.smul_snd, norm_smul, Real.norm_of_nonneg ha.le]
  rw [← map_smul]
  apply congrArg
  vector [ha]

lemma Split.pairing_fderiv_accel (s : Split) (hm : m.Pos) {q : Q d} (hq : q ∈ s.domQ m)
    (u v : Q d) :
    pairing d (fderiv ℝ (s.accel m) q u) v =
      pairing d u (fderiv ℝ (s.accel m) q v) := by
  have hU : AnalyticAt ℝ (s.U m) q :=
    analytic_slice s.U (s.ncAt_U hm hq).analyticAt
  have ha : AnalyticAt ℝ (s.accel m) q :=
    analytic_slice s.accel (s.ncAt_accel hm hq).analyticAt
  have he : Filter.EventuallyEq (nhds q) (fderiv ℝ (s.U m)) (pairing d ∘ s.accel m) :=
    ((s.isOpen_domQ m d).eventually_mem hq).mono fun _ hx => (s.hasFDerivAt_U hm hx).fderiv
  have h := hU.contDiffAt.isSymmSndFDerivAt_of_omega u v
  rw [he.fderiv_eq, fderiv_comp q (pairing d).differentiableAt ha.differentiableAt,
    (pairing d).fderiv] at h
  rw [pairing_comm u]
  exact h

lemma Split.fst_add_inj (s : Split) (m : M) (i : Split) (z : Pt d) (v : V d) :
    (z + (s.reg m d).inj i (0, v)).1 = z.1 := by
  simp only [Prod.fst_add, reg_inj, comp_apply, change_apply, binaryInj_apply, Prod.mk_zero_zero,
    map_zero, add_zero]

lemma analyticWithinAt_position (hm : m.Pos) (hx : (sys m d).Good h x) :
    AnalyticWithinAt ℝ (fun p : M × RPt d => ((sys p.1 d).phys p.2).1)
      {p | ∃ h, (sys p.1 d).Good h p.2} (m, x) := by
  exact (Split.A.familyOn d).analyticWithinAt_phys (g := fun _ => Prod.fst) hm
    (fun m _ => Split.A.fst_add_inj m)
    (fun _ _ _ _ => analyticAt_fst.comp analyticAt_snd) hx

lemma continuousOn_position (hm : m.Pos) (d : ℕ) (h : ℝ) :
    ContinuousOn (fun x => ((sys m d).phys x).1) {x | (sys m d).Good h x} := by
  intro x hx
  have hc := (analyticWithinAt_position hm (h := h) (x := x) hx).continuousWithinAt
  exact hc.comp (f := fun y => (m, y))
    (continuousWithinAt_const.prodMk continuousWithinAt_id) (fun _ hy => ⟨_, hy⟩)

end

/-! ### Physical readout along a triple passage -/

namespace Split

variable (s : Split) {m : M} (hm : m.Pos)
variable {t r : ℝ} {z w : Pt d} (hp : s.Pass m t z w)
include hm hp

lemma continuousAt_flowPhys_fst (hr : r ∈ Set.uIcc 0 t) :
    ContinuousAt (fun p : M × ℝ × Pt d => ((s.reg p.1 d).flowPhys p.2.1 p.2.2).1) (m, r, z) := by
  exact (s.familyOn d).continuousAt_flowPhys (g := fun _ => Prod.fst) hm
    (fun m _ => s.fst_add_inj m) (fun _ _ _ _ => continuousAt_snd.fst) hp hr

lemma continuousOn_flowPhys_fst :
    ContinuousOn (fun r => ((s.reg m d).flowPhys r z).1) (Set.uIcc 0 t) := by
  exact RegSys.PassOrd.continuousOn_flowPhys hp (s.valid hm d) (s.fst_add_inj m)
    continuous_fst.continuousOn

lemma flowPhys_mapPt {L : V d →L[ℝ] V d'} (hL : ∀ v, ‖L v‖ = ‖v‖)
    (hr : r ∈ Set.uIcc 0 t) :
    (s.reg m d').flowPhys r (mapPt L z) = mapPt L ((s.reg m d).flowPhys r z) := by
  simpa only [div_one, one_mul] using (s.morphism_mapPt hm hL).flowPhys hp hr

lemma flowPhys_pt {u : Scale} (hu : u.Pos) (hr : r ∈ Set.uIcc 0 t) :
    (s.reg (u.mass • m) d).flowPhys (u.time * r) (u.pt z) =
      u.pt ((s.reg m d).flowPhys r z) := by
  rw [← hu.pos_div_vel]
  exact (s.morphism_pt hm hu d).flowPhys hp hr

end Split

end OAI.MathematicalPhysics.NewtonianGravity.Triple
