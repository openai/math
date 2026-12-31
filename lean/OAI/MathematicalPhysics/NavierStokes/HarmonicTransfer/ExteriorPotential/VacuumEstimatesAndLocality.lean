module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.WSharp
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LowRatesAndSpan
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DomainExtensionAndAgreement
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.VacuumOperatorEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Vacuum estimates and locality; assembly

Construction from the multiplier hypotheses and qualitative,
coarse and fine estimates. We finish two applications of the
patchwise graph iteration estimates:

* sharp bore estimates: use smoothing locally, including on fast
  carriers; retain carrier refinements in the leading estimates;
* low-frequency estimates: both sides, whole axial line, at a fixed
  time in a general span (no derivative loss).

We also verify exact agreement on slices, and agreement on columns
(with unit margins) for inner outputs. Finally we assemble all
the vacuum interfaces.
-/

open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.ExteriorPotential

open Analysis.AsymptoticField Filter Set Topology Packet
open scoped FastPack

section
variable [Scale]

/-! ## Local sharp bounds -/

namespace Local

def gain : Cost := ⟨1, ‖kd‖⁻¹, ‖K‖⁻¹⟩

theorem eval (i : Label) : gain.eval i = (zCost.eval i)⁻¹ := by
  rcases Label.cases i with h | h | h
  · rw [Cost.eval_k _ h, Cost.eval_k _ h]; rfl
  · rw [Cost.eval_d _ h, Cost.eval_d _ h]; rfl
  · rw [Cost.eval_low _ h, Cost.eval_low _ h]; exact inv_one.symm

theorem le_loss {b : ℝ} (hb : 0 ≤ b) :
    Cost.const b ≤ zCost.had (.const b) :=
  ⟨(one_mul b).ge, le_mul_of_one_le_left hb (by tfast), le_mul_of_one_le_left hb (by tfast)⟩

theorem loss_le {b : ℝ} (hb : 0 ≤ b) :
    zCost.had (.const b) ≤ Cost.const (‖K‖ * b) :=
  ⟨mul_le_mul_of_nonneg_right (show 1 ≤ ‖K‖ by tfast) hb,
    mul_le_mul_of_nonneg_right (show ‖kd‖ ≤ ‖K‖ by tfast) hb, le_rfl⟩

theorem cancel (b) : gain.had (zCost.had (.const b)) = Cost.const b := by
  have hk : 0 < ‖K‖ := by tfast
  have hd : 0 < ‖kd‖ := by tfast
  exact Cost.ext (show 1 * (1 * b) = b by simp) (inv_mul_cancel_left₀ hd.ne' _)
    (inv_mul_cancel_left₀ hk.ne' _)

theorem le_gain {h b} (hh : h ≤ Real.exp (-0.30)) (hb : 0 ≤ b) :
    Cost.const (h * b) ≤ gain.had (.const b) :=
  ⟨mul_le_mul_of_nonneg_right (show h ≤ 1 from hh.trans (by tfast)) hb,
    mul_le_mul_of_nonneg_right (show h ≤ ‖kd‖⁻¹ from hh.trans (by tfast)) hb,
    mul_le_mul_of_nonneg_right (show h ≤ ‖K‖⁻¹ from hh.trans (by tfast)) hb⟩

variable {w : Width} {v : 𝓡 × 𝓡 → Wt} {R : Set (𝓡 × 𝓡)} {f : Skt} {c : Cost}
  [PatchWeight v] [PatchSet R] [Vacuum] [ExRad] [MulAPI]

theorem phi (hf : Macro w f) (hb : WOver f v R c) :
    WOver (flatPot .inner f) v R (gain.had c) := by
  rintro ⟨t, z⟩ hx hr i
  rw [Cost.eval_had, eval, mul_left_comm]
  refine Carrier.phi hx.1 hf fun u hu => ?_
  have h : ZNear .narrow (Frame.z (t, z)) u := .of_one hu
  rw [← PatchWeight.axial (u := v) hx.1 h, ← Frame.setZ_base (x := (t, z))]
  exact hb _ (Panel.setZ_dom hx) (PatchSet.axial hr h) i

theorem flat (hf : Macro w f) (hb : WOver f v R c) (d) :
    WOver (flatVel .inner f d) v R c := by
  have hp := phi hf hb
  cases d with
  | z =>
    have hz := hp.gz (Carrier.map_macro hf _).z
    intro x hx hr i
    simpa only [flatVel_z, Cost.eval_had, eval,
      mul_inv_cancel_left₀ (zero_lt_one.trans_le (one_le_zCost_eval i)).ne']
      using hz x hx hr i
  | a =>
    intro x hx hr i
    refine (hp.da x hx hr i).trans ?_
    rw [Cost.eval_had, eval, mul_left_comm]
    exact mul_le_of_le_one_left ((norm_nonneg _).trans (hb x hx hr i))
      (inv_le_one_of_one_le₀ (one_le_zCost_eval i))
  | w => exact hb.red hf.z

abbrev macroScope (w : Width) (v : 𝓡 × 𝓡 → Wt) (R : Set (𝓡 × 𝓡)) : Scope timeTile where
  R := R
  w := v
  admits := Macro w
  closure := (invariant_macro w).toTaylorInvariant

theorem control (w : Width) : (macroScope w v R).Control .inner ‖K‖ 1 where
  k1 := by tfast
  kup := le_rfl
  m1 := le_rfl
  mup := by tfast
  axial hf :=
    ⟨Macro.dz hf.ok, mul_nonneg (norm_nonneg _) hf.nonneg,
      (hf.bound.dz (Macro.z hf.ok)).mono (loss_le hf.nonneg)⟩
  gz hf :=
    ⟨Macro.gz hf.ok, mul_nonneg (norm_nonneg _) hf.nonneg,
      (hf.bound.gz (Macro.z hf.ok)).mono (loss_le hf.nonneg)⟩
  flat {f A} hf d := by
    rw [one_mul]
    exact ⟨(invariant_macro w).flatVel (f := fun _ => f) ((invariant_macro w).flatPot .inner)
      hf.ok d,
      hf.nonneg, flat hf.ok hf.bound d⟩

theorem sharp [WallLaws] {y : Skt} {h M : ℝ} (a : Valid y) (hy : Macro w y) (hf : Macro w f)
    (hn : 0 ≤ h) (hb : h ≤ Real.exp (-0.30)) (mn : 0 ≤ M)
    (yb : WOver (y - half) v R (.const h)) (fb : WOver f v R (.const M)) :
    WSharpBounds v R y f h M := by
  let q := macroScope w v R
  have hh : q.Height y h := ⟨a, hb, q.displacement_ok hy, hn, yb⟩
  have hf' : q.Bnd f M := ⟨hf, mn, fb⟩
  have c := control (v := v) (R := R) w
  have sp := c.sharp_flat hf'
  have hi := c.intVel hh sp

  have cv : WOver (cvt .inner y f - f) v R (zCost.had (.const (h * M))) := by
    rw [cvt_eq _ a, add_assoc, add_sub_cancel_left]
    exact ((hi .z).bound.gz (Macro.z (hi .z).ok)).add_same
      ((hi .a).bound.da.mono (le_loss (mul_nonneg hn mn)))
  have ps : WOver (pot .inner y f - flatPot .inner f) v R (.const (h * M)) := by
    rw [pot_eq, add_sub_right_comm, ← map_sub]
    have h' := phi (c.cvt_sub hh sp).ok cv
    rw [cancel] at h'
    exact h'.add_same ((hi .w).bound.red (Macro.z (hi .w).ok))

  exact {
    cvt := (c.cvt hh hf').bound
    vel d := (c.vel hh sp d).bound
    intVel d := (hi d).bound
    cvt_sub := cv.mono ⟨(one_mul _).le, (mul_assoc ..).ge, (mul_assoc ..).ge⟩
    pot_sub := ps
    pot := by
      rw [← sub_add_cancel (pot .inner y f) (flatPot .inner f)]
      exact ((ps.mono (le_gain hb mn)).add_same (phi hf fb)).mono
        ⟨(one_mul _).le, le_rfl, le_rfl⟩
    vel_sub d := (Scope.vel_sub c hh sp d).bound
    vel_error d := (Scope.vel_error c hh sp d).bound
    intVel_sub d := (Scope.intVel_sub c hh sp d).bound
  }

end Local

theorem sharpAPI [Vacuum] [ExRad] [MulAPI] [WallLaws] :
    WSharpAPI where
  wsharp := Local.sharp
  wover_flatPot := Local.phi
  wover_flatVel := Local.flat
  flat_local_le {w f t z i M} hf ht h :=
    (Carrier.phi ht hf h).trans (mul_le_of_le_one_left ((norm_nonneg _).trans (h z (by simp)))
      (inv_le_one_of_one_le₀ (one_le_zCost_eval i)))
  flatPot_dt s f := Coarse.commute s f _
  flatPot_dz s f := Coarse.commute s f _
  all_wcost hv hm hy hf := by
    simp only [sq]; exact Coarse.global (Coarse.standard hv) hm le_rfl hy hf
  inc_wcost hv := Coarse.incidents (Coarse.standard hv)
  inc_macro a hy hp hw := (invariant_macro _).carries.inc a hy hp hw

/-! ## Low-frequency bounds

Apply the iteration estimates on any time slice with cheap spatial
derivatives and low labels only. We control all velocity and potential
outputs at cost one even if the exterior mean input primitive is large
(on this mode we can afford its derivative, i.e. actual flux).
-/

section
variable {τ : Tile 𝓡} {s : Side}

theorem invariant_and [Vacuum] {ι : Type} {L M : (ι → Sheet τ) → Prop} {S : Set ι}
    (l : Invariant L S) (m : Invariant M S) : Invariant (fun f => L f ∧ M f) S where
  one := ⟨l.one, m.one⟩
  add hf hg := ⟨l.add hf.1 hg.1, m.add hf.2 hg.2⟩
  mul hf hg := ⟨l.mul hf.1 hg.1, m.mul hf.2 hg.2⟩
  smul r hr hf := ⟨l.smul r hr hf.1, m.smul r hr hf.2⟩
  dt _ hf := ⟨l.dt hf.1, m.dt hf.2⟩
  dz hf := ⟨l.dz hf.1, m.dz hf.2⟩
  da hf := ⟨l.da hf.1, m.da hf.2⟩
  lim f _ hf hg := ⟨l.lim f (fun n => (hf n).1) hg, m.lim f (fun n => (hf n).2) hg⟩
  gz hf := ⟨l.gz hf.1, m.gz hf.2⟩
  red hf := ⟨l.red hf.1, m.red hf.2⟩
  flatPot s _ hf := ⟨l.flatPot s hf.1, m.flatPot s hf.2⟩
  flatPotOut hf := ⟨l.flatPotOut hf.1, m.flatPotOut hf.2⟩

namespace Thin

variable {t : 𝓡} {k : 𝓡 × 𝓡 → ℝ} {σ A δ : ℝ} (a : Thin τ t k σ)
  {f g y y' : Sheet τ}

include a

theorem pos : 0 < σ :=
  (a.space.rate.pos (t, 0) ⟨a.dom, trivial⟩).trans_le (a.bound _)

/-- Axial derivative at thin rate. -/
theorem dz_at (hf : Light k f) {i} (hb : ∀ z, ‖f i (t, z)‖ ≤ A) (z) :
    ‖dz f i (t, z)‖ ≤ σ * A := by
  have hp : TrigonometricField.RateAt Frame.ez (k (t, z)) (f i) (t, z) A := by
    refine (hf.2 i).promote a.space.rate ⟨a.dom, trivial⟩ fun u _ _ => ?_
    rw [Frame.ez_base, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
    exact hb _
  have h := hp 1
  rw [TrigonometricField.pdn_one, pow_one, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (a.bound _) ((norm_nonneg _).trans (hb z)))

theorem red_mean (hf : Light k f) {i} (hm : Label.m i = 0)
    (hb : ∀ z, ‖f i (t, z)‖ ≤ A) (z) : ‖red f i (t, z)‖ ≤ σ * A := by
  rw [red_apply, ite_eq_left hm, TrigonometricField.smul_apply, norm_smul, norm_inv]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (Label.one_le_norm_cr i))).trans (a.dz_at hf hb z)

variable [ExRad] [Vacuum] [MulAPI]

theorem inv : ClosedOver (τ := τ) (Light k) :=
  invariant_and (invariant_labels Label.low_zero (fun _ _ => Label.low.add))
    (invariant_space a.space)

def lens (a : Thin τ t k σ) : Scope τ where
  R := {x | x.1 = t}
  w := 1
  admits := Light k
  closure := a.inv.toTaylorInvariant

theorem bnd (hf : Light k f) (h : OnSlice t f A) : a.lens.Bnd f A := by
  refine ⟨hf, (norm_nonneg _).trans (h 0 0), WOver.one_iff.mpr ?_⟩
  rintro ⟨t', z⟩ _ (hr : t' = t) i
  rw [hr, Cost.eval_const]
  exact h i z

theorem slice (hf : a.lens.Bnd f A) : OnSlice t f A := fun i z => by
  have h := hf.bound.plain (t, z) ⟨a.dom, trivial⟩ rfl i
  rwa [Cost.eval_const] at h

theorem flux (s) (hf : a.lens.Bnd f A) : SliceFlux s t σ f A := by
  intro i z
  refine (a.slice hf i z).trans ?_
  split
  · exact le_mul_of_one_le_left hf.nonneg ((one_le_inv₀ a.pos).mpr a.small.le)
  · exact le_rfl

theorem axial (hf : a.lens.Bnd f A) : a.lens.Bnd (dz f) A :=
  a.bnd (a.inv.dz (f := fun _ => f) hf.ok)
    (fun i z => (a.dz_at hf.ok (a.slice hf i) z).trans (mul_le_of_le_one_left hf.nonneg a.small.le))

theorem gz_bound (hf : a.lens.Bnd f A) : a.lens.Bnd (gz f) A := by
  refine a.bnd (a.inv.gz (f := fun _ => f) hf.ok) fun i z => ?_
  rw [gz_apply]
  split
  · by_cases hi : Label.low i
    · rw [Label.low.cr_eq hi, one_smul]; exact a.slice hf i z
    · have hl : Light k f := hf.ok
      rw [hl.1 i hi, smul_zero, TrigonometricField.zero_apply, norm_zero]; exact hf.nonneg
  · exact a.slice (a.axial hf) i z

theorem flux_red (hf : Light k f) (h : SliceFlux s t σ f A) :
    a.lens.Bnd (red f) A := by
  refine a.bnd (a.inv.red (f := fun _ => f) hf) fun i z => ?_
  by_cases hm : Label.m i = 0
  · refine (a.red_mean hf hm (h i) z).trans ?_
    have h₀ := (norm_nonneg _).trans (h i z)
    split
    · exact (mul_inv_cancel_left₀ a.pos.ne' A).le
    · rw [ite_eq_right ‹_›] at h₀; exact mul_le_of_le_one_left h₀ a.small.le
  · rw [red_apply, ite_eq_right hm]
    simpa only [hm, and_false, ite_false] using h i z

theorem reduce (hf : a.lens.Bnd f A) : a.lens.Bnd (red f) A :=
  a.flux_red hf.ok (a.flux .inner hf)

theorem raw (hf : Light k f) (h : SliceFlux .outer t σ f A) :
    a.lens.Bnd (flatPotOut f) A := by
  refine a.bnd (a.inv.flatPotOut (f := fun _ => f) hf) fun i z => ?_
  rw [flatPotOut_apply _ _ a.dom]

  exact (norm_cmul_le (Op.raw_order i).test (Axial.regular_line a.dom _) (Op.raw_order i).jet
    (a.slice (a.flux_red hf h) i) z).trans (one_mul A).le

variable [FrameCap (τ.prod zTile)] [WallLaws]

theorem error (hf : Light k f) (h : SliceFlux s t σ f A) (i z) :
    ‖flatPot s f i (t, z) - lead s (Label.m i) * f i (t, z)‖ ≤ leadRate s σ * A := by
  have hσ : σ ≤ leadRate s σ := by unfold leadRate; split; exact le_rfl; exact le_max_left ..
  have hA := (a.flux_red hf h).nonneg
  by_cases hm : s = .outer ∧ Label.m i = 0
  · obtain ⟨rfl, hm⟩ := hm
    rw [lead, ite_eq_left hm, zero_mul, sub_zero, ← red_flatPotOut]
    have hp := a.raw hf h
    exact (a.red_mean hp.ok hm (a.slice hp i) z).trans (mul_le_mul_of_nonneg_right hσ hA)
  by_cases hi : Label.low i
  · have hb := h i; simp only [ite_eq_right hm] at hb
    exact Moment.error (Label.low.cr_eq hi) a.dom a.pos hb
      (fun u _ => a.dz_at hf hb u) s
  rw [Op.flatPot_eq, hf.1 i hi, map_zero,
    TrigonometricField.zero_apply, mul_zero, sub_zero, norm_zero]
  exact mul_nonneg (a.pos.le.trans hσ) hA

theorem phi (hf : Light k f) (h : SliceFlux s t σ f A) :
    a.lens.Bnd (flatPot s f) A := by
  cases s with
  | outer => rw [← red_flatPotOut]; exact a.reduce (a.raw hf h)
  | inner =>
    refine a.bnd (a.inv.flatPot .inner (f := fun _ => f) hf) fun i z => ?_
    exact um_pass ((a.error hf h i z).trans
      (mul_le_of_le_one_left (a.flux_red hf h).nonneg a.small.le))
      (um_mul_left (Moment.lead_bound ..) (by simpa using h i z))

theorem speed (hf : Light k f) (h : SliceFlux s t σ f A) :
    a.lens.Speed (flatVel s f) A := by
  intro d
  cases d
  · exact a.gz_bound (a.phi hf h)
  · exact (a.phi hf h).da
  · exact a.flux_red hf h

theorem control (s) : a.lens.Control s 1 1 where
  k1 := le_rfl
  kup := by tfast
  m1 := le_rfl
  mup := by tfast
  axial hf := by rw [one_mul]; exact a.axial hf
  gz hf := by rw [one_mul]; exact a.gz_bound hf
  flat hf := by rw [one_mul]; exact a.speed hf.ok (a.flux s hf)

omit [FrameCap (τ.prod zTile)] [WallLaws] in
theorem height (v : Valid y) (hy : Light k y) :
    a.lens.Height y (Real.exp (-0.30)) :=
  ⟨v, le_rfl, a.bnd (a.lens.displacement_ok hy) fun i _ =>
    (((y - half : Sheet τ) i).norm_apply_le _).trans (((y - half : Sheet τ).norm_apply_le _).trans v)⟩

theorem result {h : ℝ} (v : Valid y) (hy : Light k y) (hf : Light k f)
    (bh : OnSlice t (y - half) h) (b : SliceFlux s t σ f A) :
    ThinBounds s t σ h A y f := by
  obtain ⟨h', aY, le⟩ : ∃ h', a.lens.Height y h' ∧ h' ≤ h := by
    rcases le_total (Real.exp (-0.30)) h with le|le
    · exact ⟨_, a.height v hy, le⟩
    · exact ⟨_, ⟨v, le, a.bnd (a.lens.displacement_ok hy) bh⟩, le_rfl⟩

  have c := a.control s
  have hv := a.speed hf b
  have hA := (hv .z).nonneg
  have leA := mul_le_of_le_one_left hA aY.le_one
  have le' := mul_le_mul_of_nonneg_right le hA
  have hg := c.cvt_sub aY hv
  rw [one_mul] at hg
  have hi := c.intVel aY hv
  have hp : a.lens.Bnd (pot s y f - flatPot s f) (h' * A) := by
    rw [pot_eq, add_sub_right_comm, ← map_sub]
    exact (a.phi hg.ok (a.flux s hg)).add (a.reduce (hi .w))

  have ho (hs : s = .outer) : a.lens.Bnd (potOut y f) A := by
    subst s
    rw [potOut_eq, ← sub_add_cancel (flatPotOut (cvt .outer y f)) (flatPotOut f), ← map_sub]
    exact (((a.raw hg.ok (a.flux _ hg)).mono leA).add (a.raw hf b)).add ((hi .w).mono leA)

  exact {
    vel d := a.slice (c.vel aY hv d)
    intVel d := a.slice ((hi d).mono le')
    cvt_sub := a.slice (hg.mono le')
    pot := by
      rw [← sub_add_cancel (pot s y f) (flatPot s f)]
      exact a.slice ((hp.mono leA).add (a.phi hf b))
    potOut hs := a.slice (ho hs)
    pot_mean_outer hs {i} hm z := by
      subst s
      rw [← red_potOut]
      exact a.red_mean (ho rfl).ok hm (a.slice (ho rfl) i) z
    pot_lead i z := by
      exact um_trans
        ((a.slice hp i z).trans (mul_le_mul_of_nonneg_right (le.trans (le_max_left ..)) hA))
        ((a.error hf b i z).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hA))
  }

theorem result_sub (v : Valid y) (v' : Valid y')
    (hy : Light k y) (hy' : Light k y') (hf : Light k f)
    (bh : OnSlice t (y - y') δ) (b : SliceFlux s t σ f A) :
    ThinSub s t (δ * A) y y' f := by
  have c := a.control s
  have aY := a.height v hy
  have aY' := a.height v' hy'
  have hd := a.bnd (a.lens.sub_ok hy hy') bh

  have hv := a.speed hf b
  have hg := c.cvt_y aY aY' hd hv
  have hi := c.intVel_y aY aY' hd hv
  exact {
    vel d := a.slice (c.vel_y aY aY' hd hv d)
    pot := by
      rw [pot_eq, pot_eq, add_sub_add_comm, ← map_sub, ← map_sub]
      exact a.slice ((a.phi hg.ok (a.flux s hg)).add (a.reduce (hi .w)))
  }

omit [FrameCap (τ.prod zTile)] [WallLaws] in
theorem inc_speed {p w : Sheet τ} (hp : a.lens.Bnd p A) (hw : a.lens.Bnd w A) :
    a.lens.Speed (inc p w) A := by
  intro d
  cases d
  · exact a.gz_bound hp
  · exact hp.da
  · exact hw

end Thin

variable [ExRad] [Vacuum] [MulAPI] [WallLaws]

theorem lowSize : LowSize where
  thin a _ _ v hy hf := a.result v hy hf
  thin_sub a _ _ _ v v' hy hy' hf := a.result_sub v v' hy hy' hf
  thin_inc := by
    intro τ _ t k σ A a y p w v hy hp hw bp bw
    have c := a.control .inner
    have aY := a.height v hy
    have hp' := a.bnd hp bp
    have hv := a.inc_speed hp' (a.bnd hw bw)
    have hi : a.lens.Speed (incInt y p w) A := fun d =>
      (c.prim aY hv d).mono (mul_le_of_le_one_left hp'.nonneg aY.le_one)

    exact {
      incVel d := a.slice (c.val aY hv d)
      incInt d := a.slice (hi d)
      incPot := a.slice (hp'.add (a.reduce (hi .w)))
      incCorr := a.slice ((a.gz_bound (hi .z)).add (hi .a).da)
    }

end

/-! ## Locality -/

theorem sliceAPI [ExRad] [Vacuum] [MulAPI] [WallLaws] : SliceAPI where
  operators := inferInstance
  flatPot {_ _ _ _ s f f'} hf e i := by
    rintro ⟨t, z⟩ ht ht' h
    have he : (fun u => f i (t, u)) = fun u => f' i (t, u) :=
      funext fun _ => hf i _ ⟨ht.1, trivial⟩ ⟨ht'.1, trivial⟩ h
    rw [flatPot_apply _ _ _ ht.1, flatPot_apply _ _ _ ht'.1, he]
  flatPotOut {_ _ _ _ s f f'} hf i := by
    rintro ⟨t, z⟩ ht ht' h
    have he : (fun u => red f i (t, u)) = fun u => red f' i (t, u) :=
      funext fun _ => hf.red i _ ⟨ht.1, trivial⟩ ⟨ht'.1, trivial⟩ h
    rw [flatPotOut_apply _ _ ht.1, flatPotOut_apply _ _ ht'.1, he]

section
variable {Z : Set 𝓡}

def Together (Z : Set 𝓡) (f : Bool → Skt) : Prop :=
  Agree (Column Z) (f false) (f true)

theorem preserve (h : ZStable Z) : TaylorInvariant (Together Z) univ where
  one := Agree.refl _ _
  add := Agree.add
  smul c _ hf i x hx hs := congrArg (c • ·) (hf i x hx hs)
  mul := Agree.mul
  da := Agree.da
  dz hf := Agree.dz hf h.column
  gz hf := Agree.gz hf h.column
  red hf := Agree.red hf h.column
  lim _ _ hf hg := Agree.limit (hg false trivial) (hg true trivial) hf

variable [ExRad] [Vacuum] [MulAPI]

theorem inside (h : ZStable Z) : PreservedBy (Together Z) (fun _ => flatPot .inner) := by
  rintro f hf i ⟨t, z⟩ hx (hz : z ∈ Z)
  rw [flatPot_apply _ _ _ hx.1, flatPot_apply _ _ _ hx.1]
  refine congrArg (_ * ·) (cmul_congr_ball (Flat.test_wall good ..)
    (Flat.band_wall_inner good _) zero_le_one _ (fun u hu => hf i _ ⟨hx.1, trivial⟩ ?_))
  show u ∈ Z
  simpa using h z hz (u - z) (by rwa [norm_sub_rev])

theorem join [WallLaws] : Join where
  pair h y y' f f' v v' hy hf := by
    have ok : ∀ i ∈ univ, Valid (cond i y' y) := by rintro (_ | _) _ <;> assumption
    exact ⟨(preserve h).cvt (inside h) ok hy (f := fun i => cond i f' f) hf,
      (preserve h).pressure (inside h) ok hy (f := fun i => cond i f' f) hf
        (fun _ k => Agree.dt k h.column)⟩

end

end

@[expose] public section

/-! ## Assembly -/

theorem make :
    WStep (ExRad)
      (Vacuum MulAPI Global SliceAPI API LowQual LowSize FarAPI FrozenAPI WSharpAPI : Join) := by
  filter_upwards
  intros
  obtain ⟨V, M⟩ := Op.build
  have G := Op.properties
  have S := sliceAPI
  exact ⟨V, M, G, S, api, lowQual, lowSize, Carrier.far, Carrier.frozenAPI, sharpAPI, join⟩

/-- A possible fixed choice of exterior radius. In the through
construction the global exterior field comes from the jump solver,
so we run cylinder calculations using just this radius (no need
to take a large-radius limit here). -/
class DefaultRadius [Scale] [ExRad] : Prop where
  eq : ExRad.R = cpowN 1e100

theorem chooseRadius : WStep () (ExRad : DefaultRadius) := by
  filter_upwards with p
  intro _
  let r : ExRad := ⟨cpowN 1e100, cpowN_pos _, (norm_cpowN _).ge⟩
  exact ⟨r, ⟨rfl⟩⟩

end
end HarmonicTransfer.ExteriorPotential

end

end OAI.MathematicalPhysics.NavierStokes
