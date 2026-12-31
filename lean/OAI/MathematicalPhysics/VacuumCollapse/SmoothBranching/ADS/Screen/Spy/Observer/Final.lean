module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer.Barrier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorGGeoTideFlat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Balance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Rows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSPoseEar

/-!
# Closing the stationary detection argument

Our elementary peeling step removes one growth degree for a pilot-dependent
but fixed price gain. Screen rows are controlled throughout. This leads
to an induction on growth, together with a finite iteration in price,
with the decaying stationary estimate as base case. The result here,
`spy`, supplies the `SpyTheory` interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd

/-!
### Peeling the top growth coefficient

Reduce to Schwarzschild; split off a flat gauge at the top and a
small remainder. In the radial gauge, use the low rotation filter
and the propagation estimate from the wall. This leaves a
lower-growth problem (not a full radial continuation).
-/

section Peel

variable [Zoom] {w v q t e r : ℝ} {k l : ℤ} {f h : Ten} {X : Vec} {x : KV 4}
  {P : Pilot} {J : Tests}

/-- The through-two-derivative version of Form. -/
structure Sharp (w : ℝ) (k : ℤ) (t : ℝ) (h : Ten) : Prop extends Form w k t h where
  two : BoundAF w 2 (-(k : ℝ)) t h

/-- Errors of interest here. `v` is the Gaussian width; normally `v=w`. -/
structure Echo (J : Tests) (P : Pilot) (w v : ℝ) (k : ℤ) (t : ℝ) (h : Ten) : Prop where
  bulk : BoundAF w 0 (-(k : ℝ)+2) t (A P h)
  hush : Hush J v P h t

section
variable [AFTheory]

theorem Form.sharp (H : Form w k q h) (hd : BoundAF w 2 (-(k : ℝ)) t h) :
    Sharp w k t h where
  width := H.width
  ear := H.ear
  bound := hd.order (by decide)
  symm := H.symm
  even := H.even
  two := hd

theorem Form.rough (H : Form w k q h) : Sharp w k (q-2*w) h :=
  H.sharp (by simpa using H.more 2)

namespace Sharp

theorem mono (H : Sharp w k t h) (he : e ≤ t) : Sharp w k e h :=
  H.sharp (H.two.mono he)

theorem mild [AxK.Theory] (H : Sharp w k t h) (hw : 0 < w) : Mild w t h :=
  Mild.of_af hw H.ear.reg H.symm H.two

variable [Tip.EarTheory]

theorem add (H : Sharp w k t h) (F : Sharp w k t f) : Sharp w k t (h + f) :=
  ⟨H.toForm.add F.toForm, H.two.add F.two H.ear.reg F.ear.reg⟩

theorem sub (H : Sharp w k t h) (F : Sharp w k t f) : Sharp w k t (h - f) :=
  ⟨H.toForm.sub F.toForm, H.two.sub F.two H.ear.reg F.ear.reg⟩

end Sharp

namespace Echo

theorem mono (hh : Echo J P w v k t h) (he : e ≤ t) : Echo J P w v k e h :=
  ⟨hh.bulk.mono he, hh.hush.mono he⟩

variable [ArcTheory] [AxK.Theory] [GaussTheory]

theorem sub [LinearTheory] (hw : 0 < w) (hp : Okay P w) (hv : w ≤ v)
    (H : Form w k q h) (F : Form w k r f)
    (hh : Echo J P w v k t h) (hf : Echo J P w v k t f) : Echo J P w v k t (h - f) where
  bulk := by
    let a := hp.linear.A
    refine BoundAF.of_val (fun x hx s hs => ?_)
    rw [a.sub H.ear.reg F.ear.reg hx]
    exact (hh.bulk.val hx hs).sub (hf.bulk.val hx hs)
  hush := Hush.sub hw hp hv H F hh.hush hf.hush

variable [Cal.ZoomTheory] [ToolsTheory]

theorem lie [LinearTheory] [KCartDiff] (hw : 0 < w) (hp : Okay P w) (hv : w ≤ v)
    (H : Spar w (k+1) q X) : Echo J P w v k t (L P X) where
  bulk := BoundAF.of_val fun _ hx _ _ => by rw [hp.linear.A_L_zero H.ear.reg hx]; exact .zero
  hush := Hush.lie hw hp hv H

variable [KAreaRender] [GenericTheory] [IntegrationTheory] [ElemTheory]

theorem sharp (hw : 0 < w) (hp : Okay P w) (hv : w ≤ v) (H : Sharp w k t h) :
    Echo J P w v k t h :=
  ⟨hp.facts.A_bound H.ear.reg H.two, Hush.small hw hp hv H.toForm (H.mild hw)⟩

theorem transfer (hw : 0 < w) (hp : Okay P w)
    (hr : 0 < r) (hrw : r ≤ w) (hb : BoundAF w 2 0 r (P.g - schwarzPilot.g)) (hv : w ≤ v)
    (H : Sharp w k e h) (ht : t ≤ e + r) (hh : Echo J P w w k t h) :
    Echo J schwarzPilot w v k t h := by
  have s := schwarz_okay hw.le
  have d := ((hp.compare s hb).A_diff H.ear.reg H.two).mono ht
  rw [add_zero] at d
  have m := Mild.of_af hw (hp.facts.reg.sub s.facts.reg)
    (fun _ hx => (hp.facts.metric hx).isSymm.sub (s.facts.metric hx).isSymm) hb
  refine ⟨BoundAF.of_val (fun x hx s hs => ?_),
    Hush.switch hw hp H.toForm (H.mild hw) hr hrw m ht hv hh.hush⟩
  have c := (hh.bulk.val hx hs).sub (d.val hx hs)
  rwa [Pi.sub_apply, sub_sub_cancel] at c

end Echo
end

section
variable [AFTheory] [Tip.EarTheory]

theorem sieve_lower [KAreaRender] [GenericTheory] {Kf : KS3 → K} {d : ℕ}
    (hw : 0 ≤ w) (hk : Comb d Kf)
    (hh : Ear w w 1 k (h-f)) (he : Set.EqOn (sieve Kf f) f (extAF w)) :
    Ear w w 1 k (h - sieve Kf h) := by
  obtain ⟨q, hq⟩ := hh.bounded
  have g := (Mark.mk hw hh hq).sieve hk
  refine (hh.sub g.ear).congr (tuned hw) (fun x hx => ?_)
  beta_reduce
  rw [sieve_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, he hx]
  abel

variable [Tip.PoissonTheory]

/-- Harmonic indicial terms of nonnegative order are polynomial. -/
theorem harmonic_low (hw : 0 ≤ w) (n : ℕ) (hh : Note w n h) (ha : Tip.Harmonic h) :
    TOrbit w n h := by
  induction n generalizing h with
  | zero =>
    rw [Nat.cast_zero] at hh
    obtain ⟨c, hc⟩ := ha.degree_zero hh hw
    exact fun i j x hx => (Band.const (c i j)).congr fun q => by
      beta_reduce
      rw [hc _ (srad_pos hw (R_ext q hx))]
  | succ n ih =>
    intro i j x hx
    have hd (a) := ih (by simpa using hh.D hw a) (ha.D hh hw a) i j x hx
    have hb (a) : Band 1 (fun q => (R q *ᵥ x) a) :=
      Band.sum (s := Finset.univ) fun b _ => (R_band a b).mul_const (x b)

    have e : Band (n+1) (fun q => Tip.euler h (R q *ᵥ x) i j) := by
      rw [Nat.add_comm]
      simp only [Tip.euler, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Band.sum fun a _ => (hb _).mul (hd _)
    refine (e.const_mul (((n.succ:ℤ):K)⁻¹)).congr fun q => ?_
    rw [ha.euler_eq hh hw _ (srad_pos hw (R_ext q hx)), Matrix.smul_apply, smul_eq_mul,
      inv_mul_cancel_left₀ (by positivity)]

theorem reproduce {Kf} (hw : 0 ≤ w) (hk : Comb 6 Kf)
    (ha : 0 ≤ k) (hb : k ≤ 4) (hn : Note w k h) (hh : Tip.Harmonic h) :
    Set.EqOn (sieve Kf h) h (extAF w) :=
  have t := harmonic_low hw k.toNat (by rw [Int.toNat_of_nonneg ha]; exact hn) hh
  fun x hx => Comb.retain (d := 4) hk (fun i j => (t i j x hx).up (by omega))

end

section
variable [AFTheory] [Tip.EarTheory] [AxK.Theory] [ToolsTheory] [EarOpsTheory] [LinearTheory]

theorem taper (hp : Okay P w) (H : Mark w (k+1) q X)
    (he : ∀ x ∈ punctured, X (parity x) = parity (X x)) :
    ∃ Y, Spar w (k+1) q Y ∧ Ear w w 1 (k-1) (L P Y - LFlat X) := by
  let d := fun x => (3 * (srad x)⁻¹) • X x
  have hd : Mark w k q d := by
    have h := ((Mark.const H.width (Price.ofNat 3)).mul (Mark.inv_rad H.width)).smul H
    rw [show 0 + -1 + (k + 1) = k by omega, zero_add, zero_add] at h
    exact h
  refine ⟨X-d, ⟨H.sub (hd.up (by omega)), ?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [Pi.sub_apply, d, srad_parity, he x (srad_pos H.width hx), parity_sub, parity_smul]
  · intro T n
    simp only [Pi.sub_apply, d, face_srad]
    norm_num
  have a := ((earOps hp).L_ear H.ear).2
  rw [show k+1-2=k-1 by ring] at a
  refine (a.sub ((earOps hp).L_ear hd.ear).1).congr (tuned H.width) (fun x hx => ?_)
  beta_reduce
  rw [Pi.sub_apply, Pi.sub_apply, hp.linear.L.sub H.ear.reg hd.ear.reg hx, Pi.sub_apply]
  abel

variable [FlatRemainderTheory] [Tip.NoteElliptic]

theorem split_top (hp : Okay P w) (H : Form w k e h) (he : Echo J P w v k t h) :
    ∃ Y r d, Spar w (k+1) (e-w) Y ∧ Sharp w k t r ∧ Note w k d ∧ Tip.Harmonic d ∧
      Ear w w 1 (k-1) (h - L P Y - r - d) := by
  let ht := tuned H.width
  obtain ⟨X, r, d, R⟩ := FlatRemainderTheory.split H.width (H.ear.note_top ht)
    (H.ear.top_symm ht H.symm) (H.ear.top_even ht H.even)
  have bx := R.price_X (H.ear.price_top ht H.bound)
  have mx : Mark w (k+1) (e-w) X := ⟨H.width, R.note_X.ear ht, bx.bound H.width⟩
  obtain ⟨Y, s, D⟩ := taper hp mx R.even_X
  refine ⟨Y, r, d, s, ?_, R.note_d, R.harmonic, ?_⟩
  · have b := he.bulk
    rw [show -(k:ℝ)+2 = -((k-2:ℤ):ℝ) by push_cast; ring] at b
    have a := (((earOps hp).A_ear H.ear).1.price_top ht b).congr (H.ear.top_A ht hp)
    obtain ⟨br, bl⟩ := R.price_r a
    exact {
      width := H.width
      ear := R.note_r.ear ht
      bound := br.bound H.width
      symm := fun x hx => R.symm_r x (srad_pos H.width hx)
      even := fun x hx => R.even_r x (srad_pos H.width hx)
      two := fun x hx => R.note_r.jet H.width br bl x (srad_pos H.width hx) }
  · refine ((H.ear.remainder ht).sub D).congr ht (fun x hx => ?_)
    simp only [Pi.sub_apply, R.eqn (srad_pos H.width hx), Pi.add_apply]
    abel

end

section
variable [ArcTheory] [AFTheory] [AxK.Theory] [Tip.EarTheory]
  [LinearTheory] [ToolsTheory] [Cal.ZoomTheory]
  [ElemTheory] [IntegrationTheory] [GenericTheory]
  [KAreaRender] [KAreaSym] [KCartDiff] [GaussTheory]

def Fades (J : Tests) (w : ℝ) (k : ℤ) (t : ℝ) (h : Ten) : Prop :=
  ∀ v : ℝ, w ≤ v → Echo J schwarzPilot w v k t h

theorem sieve_sharp (hw : 0 < w) (hk : 0 ≤ k)
    (H : Form w k e h) (hn : Normal w h) (he : Fades J w k t h)
    (hj : Sees J 6) {Kf} (hc : Comb 6 Kf) : Sharp w k t (sieve Kf h) := by
  have weak := Hush.to_cauchy hw H hn (fun v hv => (he v hv).hush)
  have wall := hj.wall hc H weak
  have b := H.sieve hc
  have u : Radial w (6+2) (sieve Kf h) :=
    ⟨b.width, b.ok, sieve_normal hn, sieve_low hc.band H.ear.reg.lifts⟩
  refine b.sharp (u.propagate b.ear hk ?_ wall)
  have a := hc.sieve_bound ((schwarz_okay H.width).linear.A.reg H.ear.reg).lifts
    (he w le_rfl).bulk
  exact BoundAF.of_val fun _ hx _ hs => by
    rw [A_sieve hc H hx]
    exact a.val hx hs

variable [KAreaDetect] [Tip.PoissonTheory] [EarOpsTheory]
  [Neck.ExpansionTheory] [Neck.FamilyTheory] [Neck.TateTheory] [Neck.NeckTheory]

theorem ring_step (hw : 0 < w) (hk : 0 ≤ k) (hb : k ≤ 4)
    (H : Form w k e h) (he : Fades J w k t h) (hj : Sees J 6)
    (hf : Note w k f) (ha : Tip.Harmonic f) (hd : Ear w w 1 (k-1) (h - f)) :
    ∃ X r, Spar w (k+1) (e-w) X ∧ Sharp w k t r ∧
      Ear w w 1 (k-1) (h - L schwarzPilot X - r) := by
  have s := schwarz_okay H.width
  obtain ⟨Z, g, n⟩ := normal_form (fun hx hy => s.linear.L.add hx.toRegAF hy.toRegAF) H hk
  have b := g.form s
  have u := (H.mono (by linarith : e-w-w ≤ e)).sub b
  obtain ⟨Kf, hc⟩ := comb_exists 6
  refine ⟨_, _, g.sift hc, sieve_sharp hw hk u n
    (fun v hv => Echo.sub hw s hv H b (he v hv) (Echo.lie hw s hv g)) hj hc, ?_⟩
  have m := sieve_lower H.width hc hd (reproduce H.width hc hk hb hf ha)
  rw [sieve_sub]
  refine m.congr (tuned H.width) (fun x hx => ?_)
  simp only [Pi.sub_apply, L_sift hc g hx]
  abel

variable [FlatRemainderTheory] [Tip.NoteElliptic]

theorem peel (hw : 0 < w) (hp : Okay P w)
    (hr : 0 < r) (hrw : r ≤ w) (hc : BoundAF w 2 0 r (P.g - schwarzPilot.g))
    (hj : Sees J 6) (hk : 0 ≤ k) (hb : k ≤ 4) (H : Sharp w k e h)
    (he : Echo J P w w k t h) (het : e ≤ t) (hte : t ≤ e + r) :
    ∃ X g, Spar w (k+1) (e-3*w) X ∧ Sharp w k t g ∧
      Ear w w 1 (k-1) (h - L P X - g) := by
  have s := schwarz_okay H.width
  have ha : Fades J w k t h := fun _ hv => Echo.transfer hw hp hr hrw hc hv H hte he
  obtain ⟨Y, f, d, y, F, n, m, d0⟩ := split_top s H.toForm (ha w le_rfl)
  have b := y.form s
  have u := (H.toForm.mono (by linarith : e-w-w ≤ e)).sub b
  have v := u.sub (F.toForm.mono (by linarith))
  have a : Fades J w k t (h - L schwarzPilot Y - f) :=
    fun v hv => Echo.sub hw s hv u F.toForm
      (Echo.sub hw s hv H.toForm b (ha v hv) (Echo.lie hw s hv y))
      (Echo.sharp hw s hv F)
  obtain ⟨Z, g, z, G, U⟩ := ring_step hw hk hb v a hj n m d0
  have sum := (y.mono (by linarith : e-3*w ≤ e-w)).add (z.mono (by linarith))
  refine ⟨_, _, sum, F.add G, ?_⟩
  have diff := (((earOps s).L_ear sum.ear).2).sub ((earOps hp).L_ear sum.ear).2
  rw [show k+1-2=k-1 by ring] at diff
  refine (U.add diff).congr (tuned H.width) (fun x hx => ?_)
  simp only [Pi.sub_apply, s.linear.L.add y.ear.reg z.ear.reg hx, Pi.add_apply]
  abel

end

end Peel

variable [Zoom] {p : Pilot} {J : Tests} {w e t q d r : ℝ} {k l : ℤ}
  {h f : Ten} {b : Knob} {X Y : Vec}

/-! ### The sentinel principle, in convenient form -/

section
variable [AFTheory] [Tip.EarTheory]
variable [AxK.Theory]

omit [Zoom] [AFTheory] [Tip.EarTheory] [AxK.Theory] in
private theorem squeezed {a : ℝ} (hw : 0 < w) (hq : q < t) :
    ∃ δ ∈ Set.Ioo 0 w, ∀ s ∈ Set.Icc (0:ℝ) δ, q ≤ t + a*s := by
  have : ∀ᶠ s in nhds (0:ℝ), q < t + a*s ∧ s < w :=
    ((continuous_const.add (continuous_const.mul continuous_id')).continuousAt.eventually
      (lt_mem_nhds (by simpa))).and (gt_mem_nhds hw)
  obtain ⟨δ, hd, h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (this.filter_mono nhdsWithin_le_nhds)
  exact ⟨δ, ⟨hd, (h ⟨hd.le, le_rfl⟩).2⟩, fun _ hs => (h hs).1.le⟩

/-- A power bound with any weight, even just in the short overlap
region and just at time zero, implies the power bound with the
intrinsic weight. Use the neck principle on arbitrarily short necks. -/
theorem tighten (d : ℝ) (hw : 0 < w) (H : Ear w w 1 k h)
    (hb : ∀ x ∈ nook w, x 0 = 0 → ∀ s, ExactPrice (-s) (srad x) → Price (t + d*s) (h x)) :
    BoundAF w 0 (-(k:ℝ)) t h := by
  refine H.sentinel (tuned hw.le) (fun q hq => ?_)
  obtain ⟨δ, ⟨hd, hdw⟩, hp⟩ := squeezed (a := k + d) hw hq
  refine ⟨δ, hd, fun x hx hr => ?_⟩
  rw [div_one] at hr
  obtain ⟨s, hs, he⟩ := exists_cost hw.le hx
  have hsd : s ≤ δ := by zprice [he, hr]
  let y := shiftT (-(x 0)) x
  have r : srad y = srad x := srad_shiftT ..
  have hy : y ∈ extAF w := by simpa only [extAF, Set.mem_ofPred_eq, r] using hx
  have hy' : High (-w) y := by
    have hl : Price (-δ) (ksp x) := by
      obtain ⟨n, _, e⟩ := as_place hw.le hx
      rw [← e, place_eq, ksp_ktx]
      simpa using hr.smul (show Price 0 n.val from KSph.price_zero n)
    unfold y shiftT
    rw [add_neg_cancel]
    exact High.ktx .zero (hl.high (by linarith))
  have b := hb y ⟨hy, hy'⟩ (by simp [y, shiftT]) s (by rw [r]; exact he)
  rw [H.sta x hx] at b
  refine ((exact_zpow he _).price.smul b).mono ?_
  push_cast
  linarith [hp s ⟨hs, hsd⟩]

theorem Form.lower (F : Form w k t h) (hw : 0 < w) (hh : Ear w w 1 l h) :
    Form w l t h where
  width := F.width
  ear := hh
  bound := tighten (-(k:ℝ)) hw hh (fun _ hx _ _ hs => F.bound.val hx.1 hs)
  symm := F.symm
  even := F.even

theorem tighten_bulk (d : ℝ) (hw : 0 < w) (hA : Ear w w 1 (k-2) (A p h))
    (hb : ∀ x ∈ nook w, x 0 = 0 → ∀ s, ExactPrice (-s) (srad x) → Price (t + d*s) (A p h x)) :
    BoundAF w 0 (-(k:ℝ)+2) t (A p h) := by
  rw [show -(k:ℝ)+2 = -((k-2:ℤ):ℝ) by push_cast; ring]
  exact tighten d hw hA hb

end

/-! ### Sharp error bounds -/

/-- Through-order errors including the screen rows. -/
structure Noise (J : Tests) (p : Pilot) (k : ℤ) (t : ℝ) (h : Ten) (b : Knob) : Prop
    extends Echo J p p.width p.width k t h where
  knob : KnobOK p.width b
  gap : BoundS 2 t (Kin.clin p h b 0)
  reply : BoundK 1 t (Kin.reply p h b 0)

namespace Noise

theorem zero_ok (w : ℝ) : KnobOK w 0 :=
  ⟨.const _, fun _ => rfl⟩

variable [AFTheory]

theorem mono (H : Noise J p k t h b) (hq : q ≤ t) : Noise J p k q h b where
  toEcho := H.toEcho.mono hq
  knob := H.knob
  gap := fun x n hn v hv => (H.gap x n hn v hv).mono hq
  reply := ⟨fun x n hn v hv => (H.reply.1 x n hn v hv).mono hq, H.reply.2.mono hq⟩

variable [Tip.EarTheory] [AxK.Theory] [EarOpsTheory]
variable [ToolsTheory]

theorem lower (hw : 0 < p.width) (hp : Okay p p.width)
    (H : Noise J p k t h b) (hh : Ear p.width p.width 1 l h) : Noise J p l t h b where
  bulk := tighten_bulk (-(k:ℝ) + 2) hw ((earOps hp).A_ear hh).1
    (fun _ hx _ _ hs => H.bulk.val hx.1 hs)
  hush := H.hush
  knob := H.knob
  gap := H.gap
  reply := H.reply

variable [GaussTheory] [KAreaRender] [IntegrationTheory] [KinToolsTheory] [RowsTheory]

/-- Convert weak hypotheses to the sharp errors once (one small price
loss, not to be paid on each iteration). -/
theorem quiet (hw : 0 < p.width) (hp : Okay p p.width)
    (F : Form p.width k e h) (hb : KnobOK p.width b)
    (hs : QuietAt J p h b 0 q) (ht : t ≤ q - 2*p.width) :
    Noise J p k t h b := by
  have hl : t ≤ q := by linarith
  obtain ⟨reg, reg'⟩ := hp.kin_reg F.ear.reg hb.reg 0
  refine {
    bulk := tighten_bulk 0 hw ((earOps hp).A_ear F.ear).1
      (fun x hx hx0 s _ => (hs.bulk x hx hx0).mono (by simpa))
    hush := ⟨F.lifts hw hp le_rfl, fun i j => (hs.listen i j).mono hl⟩
    knob := hb
    gap := fun x n hn v hv =>
      ((BoundS.more (BoundS.of_val hs.gap) reg hw.le 2) x n hn v hv).mono (by simpa)
    reply := ⟨fun x n hn v hv => ?_, (hs.reply pole).snd.mono hl⟩ }
  have h := BoundS.more (BoundS.of_val (fun x => (hs.reply x).fst)) reg' hw.le 1
  exact (h x n hn v hv).mono (by push_cast; linarith)

variable [ArcTheory] [Cal.ZoomTheory] [ElemTheory] [GenericTheory]

theorem gauge [Kin.CovTheory] [EE.Theory] [KCartDiff]
    (hw : 0 < p.width) (hp : Okay p p.width)
    (G : Spar p.width (k+1) e X) : Noise J p k t (L p X) 0 :=
  have a := audible J hp.good hw
  have quietAt := ((G.staff le_rfl).soft hp.good hw a (t + 2*p.width)).quietAt a rfl
    (face_mem hw .zero pole) pole
  quiet hw hp (G.form hp) (zero_ok _) quietAt (by linarith)

omit [RowsTheory] [EarOpsTheory] [Tip.EarTheory] in
theorem small (hw : 0 < p.width) (hp : Okay p p.width)
    (F : Sharp p.width k t h) : Noise J p k t h 0 := by
  have o := zero_ok p.width
  have b : BoundK 2 t 0 := by
    refine ⟨?_, Price.zero⟩
    have h := BoundS.more (q := t + 2*p.width) (BoundS.of_val fun _ => Price.zero)
      o.reg hw.le 2
    norm_num at h
    exact h
  obtain ⟨h, h'⟩ := hp.kin F.ear.reg o.reg F.two b 0
  exact ⟨Echo.sharp hw hp le_rfl F, o, h, h'⟩

end Noise

theorem Noise.sub [AFTheory] [ArcTheory] [AxK.Theory] [GaussTheory]
    [LinearTheory] [RowsTheory] [KinToolsTheory]
    (hw : 0 < p.width) (hp : Okay p p.width)
    (F : Form p.width k e h) (G : Form p.width k q f)
    (H : Noise J p k t h b) (I : Noise J p k t f 0) : Noise J p k t (h-f) b := by
  have hf := hp.kin_reg F.ear.reg H.knob.reg 0
  have hg := hp.kin_reg G.ear.reg I.knob.reg 0
  have add := hp.kin_add (F.ear.reg.sub G.ear.reg) H.knob.reg G.ear.reg I.knob.reg 0
  rw [sub_add_cancel, add_zero] at add
  refine ⟨Echo.sub hw hp le_rfl F G H.toEcho I.toEcho, H.knob, ?_, ?_⟩
  · rw [← sub_eq_of_eq_add add.1]
    exact BoundS.sub H.gap I.gap hf.1 hg.1
  · rw [← sub_eq_of_eq_add add.2]
    exact ⟨BoundS.sub H.reply.1 I.reply.1 hf.2 hg.2, H.reply.2.sub I.reply.2⟩

/-! ### Gauge plus precisely controlled remainder -/

/-- Split result at degree `k`, gauge price `q`, target `t`. -/
def Resolves (p : Pilot) (k : ℤ) (q t : ℝ) (h : Ten) (b : Knob) : Prop :=
  BoundK 2 t b ∧ ∃ X, Spar p.width (k+1) q X ∧ Sharp p.width k t (h - L p X)

section
variable [AFTheory] [Tip.EarTheory]

theorem Sharp.up (H : Sharp w k t h) (hl : k ≤ l) : Sharp w l t h :=
  ⟨H.toForm.up hl, H.two.decay H.width (by simpa)⟩

theorem Resolves.up (H : Resolves p k e t h b) (hl : k ≤ l) (hq : q ≤ e) :
    Resolves p l q t h b :=
  let ⟨hb, X, g, r⟩ := H
  ⟨hb, X, (g.mono hq).up (by omega), r.up hl⟩

theorem Resolves.rem (G : Sharp p.width k t f) (H : Resolves p k q t (h-f) b) :
    Resolves p k q t h b :=
  let ⟨hb, X, g, r⟩ := H
  ⟨hb, X, g, by rw [show h - L p X = h - f - L p X + f by abel]; exact r.add G⟩

variable [AxK.Theory]

theorem Sharp.congr (H : Sharp w k t h) (he : Set.EqOn h f (extAF w)) :
    Sharp w k t f where
  width := H.width
  ear := H.ear.congr (tuned H.width) he
  symm x hx := he hx ▸ H.symm x hx
  even x hx := by rw [EvenAt, ← he (parity_ext hx), ← he hx, H.even x hx]
  bound := H.bound.congr H.ear.reg H.width he
  two := H.two.congr H.ear.reg H.width he

theorem Resolves.gauge [LinearTheory] (hp : Okay p p.width)
    (G : Spar p.width (k+1) q X) (H : Resolves p k q t (h - L p X) b) :
    Resolves p k q t h b := by
  obtain ⟨hb, Y, g, R⟩ := H
  refine ⟨hb, X+Y, G.add g, R.congr (fun x hx => ?_)⟩
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
    hp.linear.L.add G.ear.reg g.ear.reg hx, Pi.add_apply, sub_add_eq_sub_sub]

theorem Spar.neg (G : Spar w k e X) : Spar w k e (-X) where
  width := G.width
  ear := G.ear.neg
  bound := G.bound.neg G.ear.reg
  even x hx := by rw [Pi.neg_apply, G.even x hx, Pi.neg_apply]; simpa using
    (parity_smul (-1) (X x)).symm
  screen t n := by rw [Pi.neg_apply, G.screen, neg_zero]

end

/-! ### Two inductions -/

/-- Gauge budget: we pay a fee per degree but not per price iteration. -/
def budget (w : ℝ) (k : ℤ) (e : ℝ) := e - (k+2:ℝ)*10*w

def Improves (J : Tests) (p : Pilot) (k : ℤ) (e t : ℝ) : Prop :=
  ∀ ⦃h : Ten⦄ ⦃b : Knob⦄, Sharp p.width k e h → Noise J p k t h b →
    Resolves p (max k 0) (budget p.width k e) t h b

section
variable [AFTheory] [Tip.EarTheory] [AxK.Theory]
  [ToolsTheory] [LinearTheory] [EarOpsTheory]

/-- Start at degree `-1`, using the decaying estimate. Here the result
is allowed at degree zero. -/
theorem start [PoseOp] [PoseTheory] [PoseEarTheory] (hp : Okay p p.width) :
    Improves J p (-1) e t := by
  intro h b F H
  have hw := hp.facts.width
  let X := pose p p.width h
  let s := PoseTheory.works hp
  have d : Decays p.width h := ⟨F.ok, F.ear⟩
  have G : Spar p.width (0+1) (e - 5*p.width) X := {
    width := hw
    ear := PoseEarTheory.ear hp d
    bound := by simpa using s.bound d (q := e) (by simpa using F.bound)
    even := (s.valid d).even
    screen := s.trace d }
  obtain ⟨bnd, hb⟩ := s.estimate d H.knob (H.bulk.decay hw (by norm_num)) H.gap H.reply
  have L := G.form hp
  have S := (((F.toForm.up (j := 0) (by decide)).mono
    (by linarith : e - 5*p.width - p.width ≤ e)).add L).sharp (bnd.decay hw (by norm_num))
  refine ⟨hb, -X, G.neg.mono (by unfold budget; push_cast; linarith), S.congr (fun x hx => ?_)⟩
  rw [Pi.add_apply, Pi.sub_apply, hp.linear.L.neg G.ear.reg hx, Pi.neg_apply, sub_neg_eq_add]

variable [ArcTheory] [RowsTheory] [KinToolsTheory] [Cal.ZoomTheory] [EE.Theory]
  [KCartDiff] [ElemTheory] [IntegrationTheory] [GenericTheory]
  [KAreaRender] [GaussTheory] [Kin.CovTheory]

/-- Compose two improvements at a nondecaying degree. Crucially, the
full target noise persists for the remainder after subtracting a
gauge term; there is also no loss in gauge budget. -/
theorem Improves.trans (hw : 0 < p.width) (hp : Okay p p.width) (hk : 0 ≤ k)
    (he : e ≤ q) (ht : q ≤ t)
    (u : Improves J p k e q) (v : Improves J p k q t) : Improves J p k e t := by
  unfold Improves at *
  rw [max_eq_left hk] at *
  intro h b F H
  obtain ⟨_, X, g, S⟩ := u F (H.mono ht)
  have n := H.sub hw hp F.toForm (g.form hp) (Noise.gauge hw hp g)
  have le : budget p.width k e ≤ budget p.width k q := sub_le_sub_right he _
  exact Resolves.gauge hp g ((v S n).up le_rfl le)

theorem repeat_improvement (hw : 0 < p.width) (hp : Okay p p.width)
    (hk : 0 ≤ k) (hr : 0 < r) (h : ∀ {a b}, a ≤ b → b ≤ a+r → Improves J p k a b)
    (het : e ≤ t) : Improves J p k e t := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((t-e)/r)
  rw [div_lt_iff₀ hr] at hn
  induction n generalizing e with
  | zero => push_cast at hn; linarith
  | succ n ih =>
    rcases le_total t (e+r) with ht|ht
    · exact h het ht
    push_cast at hn
    have he := le_add_of_nonneg_right (a := e) hr.le
    exact Improves.trans hw hp hk he ht (h he le_rfl) (ih ht (by linarith))

variable [KAreaSym] [KAreaDetect] [Tip.PoissonTheory] [Neck.ExpansionTheory]
  [Neck.FamilyTheory] [Neck.TateTheory] [Neck.NeckTheory]
  [FlatRemainderTheory] [Tip.NoteElliptic]

/-- Degree induction step: peel to a slightly better price (the gain
depending on closeness to Schwarzschild), apply induction one degree
down, then iterate. -/
theorem higher (hw : 0 < p.width) (hp : Okay p p.width) (hj : Sees J 6)
    (hk : 0 ≤ k) (hl : k ≤ 4)
    (ih : ∀ {a b}, a ≤ b → Improves J p (k-1) a b) (het : e ≤ t) :
    Improves J p k e t := by
  obtain ⟨r, hr, close⟩ := hp.good.close
  have c : BoundAF p.width 2 0 (min r p.width) (p.g - schwarzPilot.g) :=
    (close.decay hw.le (by norm_num : (0:ℝ) ≤ 1)).mono (min_le_left ..)
  have rpos := lt_min hr hw
  refine repeat_improvement hw hp hk rpos ?_ het
  intro e t het hte h b F H
  obtain ⟨X, f, g, S, lower⟩ := peel hw hp rpos (min_le_right ..) c hj hk hl F H.toEcho het hte
  have L := g.form hp
  have M := (F.toForm.mono (show e - 3*p.width - p.width ≤ e by linarith)).sub L
  have D := ((M.sub (S.toForm.mono (by linarith))).lower hw lower).rough
  have n := (H.sub hw hp F.toForm L (Noise.gauge hw hp g)).sub hw hp M S.toForm (Noise.small hw hp S)
  have d := ih (by linarith) D (n.lower hw hp lower)
  rw [max_eq_left hk]
  have hk' : (0:ℝ) ≤ ↑k := by exact_mod_cast hk
  have le : budget p.width k e ≤ e - 3*p.width := by
    unfold budget
    linarith [mul_nonneg hk' hw.le]
  exact Resolves.gauge hp (g.mono le) <| Resolves.rem S <|
    d.up (by omega) (by unfold budget; push_cast; linarith)

variable [PoseOp] [PoseTheory] [PoseEarTheory]

theorem improvement (hw : 0 < p.width) (hp : Okay p p.width) (hj : Sees J 6)
    (hk : -1 ≤ k) (hl : k ≤ 4) :
    ∀ {a b}, a ≤ b → Improves J p k a b := by
  induction k, hk using Int.leInduction with
  | base => exact fun _ => start hp
  | succ k _ ih =>
    intro a b hab
    refine higher hw hp hj (by omega) hl ?_ hab
    rw [add_sub_cancel_right]; exact ih (by omega)

theorem detects (hw : 0 < p.width) (hp : Okay p p.width) (hj : Sees J 6) :
    Detects J p := by
  intro k h b e q hk hl he hh hb hs
  have F : Form p.width k e h := {
    width := hw.le
    ear := hh.ear
    symm := hh.symm
    even := hh.even
    bound := tighten 0 hw hh.ear fun x hx _ s _ => by simpa using hb x hx }
  have d := improvement hw hp hj (by omega) hl (sub_le_sub_right he (2*p.width)) F.rough
    (Noise.quiet hw hp F ⟨hh.reg, hh.parity⟩ hs le_rfl)
  rw [max_eq_left hk] at d
  obtain ⟨bnd, X, g, S⟩ := d
  have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
  have hl' := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ 4 by exact_mod_cast hl) hw.le
  refine ⟨fun n => ?_, X, (g.mono ?_).rod, fun x hx => ?_⟩
  · have t : Price (q - 2*p.width) (b.point n) :=
      ⟨BoundS.val bnd.1 n, bnd.2⟩
    exact t.mono (by unfold toll; linarith)
  · unfold budget toll
    linarith
  · exact (S.nook_price le_rfl hx).mono (by unfold toll; rw [abs_of_nonneg hk']; linarith)

omit [Zoom] [KAreaRender] [KAreaDetect] [KAreaSym] [KCartDiff] in
theorem spy [KmanTheory] [KBridgeTheory] : SpyTheory where
  detection hp hw := by
    obtain ⟨J, hj⟩ := tests 6
    exact ⟨J, detects hw ⟨hp, le_rfl⟩ hj⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Spy.Observer.spy

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer
