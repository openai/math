module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCkMarker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCalClock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Gluing into spots

Calculus of the linear spot mask on valid copies. Also records directional
exclusion tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

public section

noncomputable section

open scoped FilterAll Ultra.Grow

open Code Ultra Ultra.Budget Param Cal
open Ribbons (mark)
open scoped ContDiff

open scoped Topology

/-! ## The position mask is typed -/

variable {p q : Hy ℝ} {x y : Hy (V 4)}

section
variable [Scale]

private lemma typed_chi_unit [Fact Scale.Ok] :
    Typed 0 0 (chi 1 0 0) x := by
  by_cases hx : Lim ‖x‖
  · exact (Warm.of_lim hx).typed (.const _) (.of_forall (fun _ _ => (chi_smooth ..).contDiffAt))
  have hx : Ev (2 < ‖x‖) := by
    by_contra e
    have : Ev (‖x‖ ≤ 2) := (ev_not.mpr e).mono le_of_not_gt
    exact hx (by unfold Lim; ugrow [this])
  refine Typed.zero.congr (hx.mono ?_)
  intro _ hh
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hh)] with y hy
  exact not_ne_iff.mp fun ne =>
    hy.not_ge (by simpa using chi_support zero_lt_one ne)

lemma typed_chi [Fact Scale.Ok] {h : Hy ℝ} (hp : Std YY p)
    (same : h ≐[sub] hh) (pos : Ev (0 < h)) (y : Hy (V 4)) :
    Typed p 0 (chi h p y) x := by
  have hi : (h ^ p)⁻¹ ≲[sub] hh ^ (-p) := by
    have e := same.rpow sub_powers hp pos scaleOk.pos
    ugrow [e, scaleOk.pos]
  let f : Hy (V 4 → V 4) := fun z => (h ^ p)⁻¹ • (z - y)
  have hf : Typed p 0 (fun z => f z - f x) x := by
    simp only [f, ← smul_sub, sub_sub_sub_cancel_right]
    exact (Typed.id_sub.const_smul_cost hi).congr_cost (.of_forall (neg_add_cancel _))
  refine (typed_chi_unit.comp_centered (f := f) hf).congr (.of_forall ?_)
  intro
  apply Filter.Eventually.of_forall
  intro z
  simp only [chi, f, Pi.smul_apply, Pi.zero_apply, Pi.sub_apply, sub_zero,
    Real.rpow_zero, inv_one, one_mul, div_eq_inv_mul, smul_eq_mul]
end

/-! ## Signed face separation -/

lemma Beam.polar_pos (b : Beam) (u) : (b.polar u).x = b.x := by
  cases u <;> rfl

section
open scoped Ultra.UPar
variable [Scale] {f : Hy Face} {b : Hy Beam}

lemma Hot.as_matches [Fact Scale.Ok] (h : Hot f b) : Matches f b :=
  ⟨(scaleOk.rpow_le (by upar)).trans h.1, h.2.1.mono (by upar),
   h.2.2.trans (scaleOk.rpow_le (by upar))⟩

lemma Matches.angle_small [Fact Scale.Ok] (h : Matches f b) :
    dirErr b.k f.stamp.k ≺[level YY] 1 := by
  have d := scaleOk.strict_rpow (a := 0.05 * σ0) (by upar) (by upar)
  exact fun ge => d ((ge.mono level_le_sub).trans h.2.2)

lemma Matches.angle_polar [Fact Scale.Ok] {u : Bool} (h : Matches f (b.polar u)) :
    dirErr b.k (f.stamp.polar u).k ≺[level YY] 1 := by
  cases u
  · have e (b : Beam) (f : Face) : dirErr b.k (f.stamp.polar false).k =
        dirErr (b.polar false).k f.stamp.k := by
      change dirErr _ (-_) = dirErr (-_) _
      rw [← dirErr_neg_neg, neg_neg]
    simp only [e]
    exact h.angle_small
  · exact h.angle_small
end

variable [Device] [Built] [Ribbons] {g g' : Hy Gate} {i i' : Hy ℤ}

section
variable [StampOK] [Scale] {b : Hy Beam} {u v : Bool}

lemma Stamp.by_match (s : Stamp g i) {j : Hy (Fin 4)}
    (h : Matches (inFace g i j) (b.polar u)) :
    Mic (0.05 * σ0) (mark g i) b.x :=
  (Mic.of_eq (s.inCenter j)).symm.trans (by simpa only [Beam.polar_pos] using h.2.1)

lemma Stamp.match_unique (s : Stamp g i) (s' : Stamp g' i') {j k : Fin 4}
    (h : Matches (inFace g i j) (b.polar u))
    (h' : Matches (inFace g' i' k) (b.polar v)) :
    Ev (g = g' ∧ i = i') ∧ j = k ∧ u = v := by
  have := s.ok.fact
  have e := s.apart s' ((s.by_match h).trans (s'.by_match h').symm).zero
  refine ⟨e, s.direction ?_⟩
  let w : Hy (V 4) := ((inFace g i j).stamp.polar u).k
  let z : Hy (V 4) := ((inFace g i k).stamp.polar v).k
  let z' : Hy (V 4) := ((inFace g' i' k).stamp.polar v).k
  have tri : Ev (|dirErr w z| ≤ dirErr b.k w + dirErr b.k z') := by
    filter_upwards [e] with _ e
    have : z = z' := by simp only [z, z', e.1, e.2]
    rw [this, abs_of_nonneg (dirErr_nonneg ..), dirErr_symm _ w]
    exact dirErr_triangle ..
  ugrow [tri, h.angle_polar, h'.angle_polar]

lemma Stamp.ch [DeviceOK] (s : Stamp g i) : InCh (mark g i) :=
  ⟨aliveYear_iff_alive.mp
    (s.alive.congr_cycle ((s.here (.refl _)).mono Eq.symm)), s.inner⟩

end

/-! ## Center cutoffs -/

variable [Program] [Annual] [AnnualOK]

section
variable [Scale]

omit [Ribbons] in
lemma Stamp.radius (s : Stamp g i) (hp : Std YY p) :
    gateH g i ^ p ≐[level YY] hh ^ p :=
  (s.alive.gateH_same g).rpow (level_powers _) hp (s.alive.gateH_pos _) s.ok.pos

lemma Stamp.cut (s : Stamp g i) (hp : Std YY p) (x : Hy (V 4)) :
    Typed p 0 (stampCut p g i) x := by
  have := s.ok.fact
  have r := s.alive.gateH_same g
  exact typed_chi hp ⟨r.1.mono level_le_sub, r.2.mono level_le_sub⟩ (s.alive.gateH_pos g) _

lemma Stamp.cut_ball (s : Stamp g i) (hp : Std YY p) (pos : Ev (0 < p))
    (h : Ev (‖x - mark g i‖ ≤ 2 * gateH g i ^ p)) : Mic p (mark g i) x := by
  have := s.ok.fact
  apply Mic.of_pos hp pos
  ugrow [h, (s.radius hp).1.mono level_le_sub]

lemma Stamp.cut_mic (s : Stamp g i) (hp : Std YY p) (pos : Ev (0 < p))
    (h : Ev (stampCut p g i x ≠ 0)) : Mic p (mark g i) x :=
  s.cut_ball hp pos (filter_all _ => chi_support (¡(s.alive.gateH_pos g)) (¡h))

lemma Stamp.cut_one (s : Stamp g i) (hp : Std YY p) (hq : Std YY q)
    (hlt : Ev (p < q)) (h : Mic q (mark g i) x) : Ev (stampCut p g i x = 1) := by
  have d : ‖x - mark g i‖ ≺[sub] gateH g i ^ p := by
    ugrow [h.bound, (s.radius hp).2.mono level_le_sub, (s.ok.rpow_lt_rpow hq hp).mpr hlt]
  filter_upwards [s.alive.gateH_pos g, d.strict.lt] with _ pos lt
  rw [abs_norm, abs_of_pos (Real.rpow_pos_of_pos pos _)] at lt
  exact chi_one pos lt.le

end

/-! ## Locality of gluing -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Hy (Gate → ℤ → V 4 → E)}

section
variable [Scale]

lemma spot_support [DeviceOK] (hp : Std YY p) (pos : Ev (0 < p))
    (hx : InCh x) (hne : Ev (spot p f x ≠ 0)) :
    ∃ (g : Hy Gate) (i : Hy ℤ), Stamp g i ∧ Mic p (mark g i) x := by
  let i : Hy ℤ := cal.cycle (x 0)
  have ex : Ev (∃ g ∈ layout.gates, stampCut p g i x ≠ 0) := by
    filter_upwards [hne] with _ h
    obtain ⟨g, hg, hg'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨g, hg, (spotPiece_active _ _ _ _ hg').2⟩
  obtain ⟨g, hg⟩ := ev_exists.mp ex
  have s : Stamp g i := ⟨hg.mono And.left, hx.alive.year⟩
  exact ⟨g, i, s, s.cut_mic hp pos (hg.mono And.right)⟩

variable [StampOK]

lemma Stamp.spot_piece (s : Stamp g i) (hp : Std YY p) (pos : Ev (0 < p))
    (hx : Mic 0 (mark g i) x) :
    Ev (spot p f x = spotPiece p g i (f g i) x) := by
  have off : Ev (∀ k ∈ layout.gates, k ≠ g → spotPiece p k i (f k i) x = 0) := by
    refine ev_forall.mpr fun k => ev_imp.mpr fun hk => ev_imp.mpr fun ne => ?_
    by_contra neq
    have sk : Stamp k i := ⟨hk, s.alive⟩
    have near := sk.cut_mic hp pos ((ev_not.mpr neq).mono fun h =>
      (spotPiece_active _ _ _ _ h).2)
    exact ev_not.mp ne ((sk.apart s (near.zero.trans hx.symm)).mono And.left)
  filter_upwards [off, s.here hx.time, s.mem] with _ off hit mem
  simp only [spot, hit]
  exact Finset.sum_eq_single_of_mem _ mem off

lemma Stamp.piece_eq (s : Stamp g i) (hp : Std YY p) (pos : Ev (0 < p))
    {u : Hy (V 4 → E)}
    (hu : ∀ y : Hy (V 4), Mic p (mark g i) y → Ev (ContDiffAt ℝ ∞ u y)) :
    Ev (spotPiece p g i u = fun x => stampCut p g i x • u x) := by
  have hs : Ev (∀ y : V 4, ‖y - mark g i‖ ≤ 2 * gateH g i ^ p →
      cal.cycle (y 0) = i ∧ ContDiffAt ℝ ∞ u y) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun h => ?_
    have near := s.cut_ball hp pos h
    exact (s.here near.zero.time).and (hu y near)
  exact filter_all _ => spotPiece_eq _ _ _ _ (¡(s.alive.gateH_pos g)) (¡hs)

lemma Stamp.spot_eq (s : Stamp g i) (hp : Std YY p) (pos : Ev (0 < p))
    (hf : ∀ y : Hy (V 4), Mic p (mark g i) y → Ev (ContDiffAt ℝ ∞ (f g i) y))
    (hx : Mic 0 (mark g i) x) :
    Ev (spot p f x = stampCut p g i x • f g i x) := by
  filter_upwards [s.spot_piece (f := f) hp pos hx, s.piece_eq hp pos hf] with _ h₁ h₂
  rw [h₁, h₂]

lemma Stamp.spot_one (s : Stamp g i) (hp : Std YY p) (pos : Ev (0 < p))
    (hf : ∀ y : Hy (V 4), Mic p (mark g i) y → Ev (ContDiffAt ℝ ∞ (f g i) y))
    (hq : Std YY q) (hlt : Ev (p < q)) (hx : Mic q (mark g i) x) :
    Ev (spot p f x = f g i x) := by
  filter_upwards [s.spot_eq hp pos hf hx.zero, s.cut_one hp hq hlt hx] with _ h₁ h₂
  rw [h₁, h₂, one_smul]

end

/-! ## Fields and paths -/

variable [DeviceOK] {a : Hy ℝ}

lemma spot_far [Scale] (hp : Std YY p) (pos : Ev (0 < p)) (hx : InCh x)
    (far : ¬∃ (g : Hy Gate) (i : Hy ℤ), Stamp g i ∧ Mic p (mark g i) x)
    (hy : Mic p x y) : Ev (spot p f y = 0) := by
  by_contra h
  obtain ⟨g, i, s, hgi⟩ := spot_support hp pos (hx.mic hy) (ev_not.mpr h)
  exact far ⟨g, i, s, hgi.trans hy.symm⟩

variable [StampOK]

lemma Stamp.typed_spot [Scale] (s : Stamp g i) (hp : Std YY p) (pos : Ev (0 < p))
    (le : Ev (p ≤ q))
    (cd : ∀ y : Hy (V 4), Mic p (mark g i) y → Ev (ContDiffAt ℝ ∞ (f g i) y))
    (hx : Mic 0 (mark g i) x)
    (typed : Mic p (mark g i) x → Typed q a (f g i) x) :
    Typed q a (spot p f) x := by
  have := s.ok.fact
  by_cases near : Mic p (mark g i) x
  · refine ((((s.cut hp x).mono_p le).smul (typed near)).congr_cost
      (.of_forall (zero_add _))).congr ?_
    exact Mic.eventuallyEq (p := 0) fun _ hy => s.spot_eq hp pos cd (hx.trans hy)
  · have far : ¬∃ (g : Hy Gate) (i : Hy ℤ), Stamp g i ∧ Mic p (mark g i) x := by
      rintro ⟨g', i', s', near'⟩
      have e := s.apart s' (hx.trans near'.zero.symm)
      exact near ((Mic.of_eq (filter_all _ => by rw [(¡e).1, (¡e).2])).trans near')
    refine Typed.zero.congr (Mic.eventuallyEq (p := p) fun y hy => ?_)
    exact spot_far hp pos (s.ch.mic hx) far hy

lemma ch_spot (hp : Std YY p) (pos : Ev (0 < p)) (le : Ev (p ≤ q))
    (hf : ∀ [Scale] (g : Hy Gate) (i : Hy ℤ), Stamp g i →
      ∀ y : Hy (V 4), Mic p (mark g i) y →
        Ev (ContDiffAt ℝ ∞ (f g i) y) ∧ Typed q a (f g i) y) :
    Ch q a (spot p f) := by
  refine ⟨.of_forall (spot_smooth ..), .mk ?_⟩
  intro _ x hx
  by_cases e : ∃ (g : Hy Gate) (i : Hy ℤ), Stamp g i ∧ Mic p (mark g i) x
  · obtain ⟨g, i, s, near⟩ := e
    exact s.typed_spot hp pos le (fun y hy => (hf g i s y hy).1) near.zero
      (fun _ => (hf g i s x near).2)
  · have := hx.ok.fact
    exact Typed.zero.congr (Mic.eventuallyEq fun _ => spot_far hp pos hx e)

lemma path_spot [Scale] {z : Hy (ℝ → Gate → ℤ → V 4 → E)} {c : Hy ℝ}
    (hp : Std YY p) (pos : Ev (0 < p))
    (hz : ∀ (g : Hy Gate) (i : Hy ℤ), Stamp g i →
      ∀ y : Hy (V 4), Mic p (mark g i) y → Zone c (y 0) →
        (∀ t : Hy ℝ, Lim t → Ev (ContDiffAt ℝ ∞ (z t g i) y)) ∧
          Regular (fun t => z t g i y)) :
    ChPath c (fun t => spot p (z t)) := by
  intro x hx zone
  have := hx.ok.fact
  by_cases e : ∃ (g : Hy Gate) (i : Hy ℤ), Stamp g i ∧ Mic p (mark g i) x
  · obtain ⟨g, i, s, near⟩ := e
    have reg : Regular (fun _ => stampCut p g i x) :=
      .const (by simpa only [Real.rpow_zero] using (s.cut hp x).val.mono sub_le_powb)
    refine (reg.smul (hz g i s x near zone).2).congr fun t ht => ?_
    refine (s.spot_eq hp pos (f := z t) ?_ near.zero).mono Eq.symm
    intro y my
    exact (hz g i s y my (zone.mic hx.ok (near.symm.trans my).time)).1 t ht
  · exact Regular.zero.congr fun _ _ =>
      (spot_far hp pos hx e (.refl _)).mono Eq.symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
